/-
Copyright (c) 2020 Marc Huisinga. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga, Wojciech Nawrocki
-/
module

prelude

public import Lean.Server.Requests
public import Lean.Server.ReferenceIndex
public import Lean.Server.Completion.CompletionUtils
public import Init.Data.List.Sort
public import Std.Sync.Channel
public import Lean.Server.Logging
import Lean.Elab.ErrorUtils
import Init.Data.List.Impl

public section

/-!
For general server architecture, see `README.md`. This module implements the watchdog process.

## Watchdog state

Most LSP clients only send us file diffs, so to facilitate sending entire file contents to freshly
restarted workers, the watchdog needs to maintain the current state of each file. It can also use
this state to detect changes to the header and thus restart the corresponding worker, freeing its
public imports.

TODO(WN):
We may eventually want to keep track of approximately (since this isn't knowable exactly) where in
the file a worker crashed. Then on restart, we tell said worker to only parse up to that point and
query the user about how to proceed (continue OR allow the user to fix the bug and then continue OR
..). Without this, if the crash is deterministic, users may be confused about why the server
seemingly stopped working for a single file.

## Watchdog <-> worker communication

The watchdog process and its file worker processes communicate via LSP. If the necessity arises, we
might add non-standard commands similarly based on JSON-RPC. Most requests and notifications are
forwarded to the corresponding file worker process, with the exception of these notifications:

- textDocument/didOpen: Launch the file worker, create the associated watchdog state and launch a
                        task to asynchronously receive LSP packets from the worker (e.g. request
                        responses).
- textDocument/didChange: Update the local file state so that it can be resent to restarted workers.
                          Then forward the `didChange` notification.
- textDocument/didClose: Signal a shutdown to the file worker and remove the associated watchdog
  state.

Moreover, we don't implement the full protocol at this level:

- Upon starting, the `initialize` request is forwarded to the worker, but it must not respond with
  its server capabilities. Consequently, the watchdog will not send an `initialized` notification to
  the worker.
- After `initialize`, the watchdog sends the corresponding `didOpen` notification with the full
  current state of the file. No additional `didOpen` notifications will be forwarded to the worker
  process.
- File workers are always terminated with an `exit` notification, without previously receiving a
  `shutdown` request. Similarly, they never receive a `didClose` notification.

## Watchdog <-> client communication

The watchdog itself should implement the LSP standard as closely as possible. However we reserve the
right to add non-standard extensions in case they're needed, for example to communicate tactic
state.
-/

open IO

namespace Lean.Server.Watchdog

open Lean Lean.IO Internal.ErrorUtils
open Lsp
open JsonRpc
open System.Uri

section Utils
  def workerCfg : Process.StdioConfig := {
    stdin  := Process.Stdio.piped
    stdout := Process.Stdio.piped
    -- We pass workers' stderr through to the editor.
    stderr := Process.Stdio.inherit
  }

  /-- Events that worker-specific tasks signal to the main thread. -/
  inductive WorkerEvent where
    | terminated
    | importsChanged
    | crashed (exitCode : UInt32)
    | ioError (e : IO.Error)

  inductive WorkerState where
    | crashed (exitCode : UInt32)
    | cannotWrite
    | terminating
    | running

  /-- Error message for requests to the worker for `uri` that crashed with `exitCode`. -/
  def workerCrashedMessage (uri : DocumentUri) (exitCode : UInt32) : String :=
    match exitCode with
    | 0 => s!"Server process for {uri} exited unexpectedly."
    | 1 => s!"Server process for {uri} crashed, see stderr for exception."
    | _ => s!"Server process for {uri} crashed, likely due to a stack overflow or a bug."

  def parseParams (paramType : Type) [FromJson paramType] (params : Json) : IO paramType :=
    match fromJson? params with
    | Except.ok parsed =>
      pure parsed
    | Except.error inner =>
      throwServerError s!"Got param with wrong structure: {params.compress}\n{inner}"

  structure RequestQueueMap where
    i     : Nat
    reqs  : Std.TreeMap RequestID (Nat × JsonRpc.Request Json)
    queue : Std.TreeMap Nat (RequestID × JsonRpc.Request Json)
    deriving Inhabited

  namespace RequestQueueMap
    def empty : RequestQueueMap where
      i     := 0
      reqs  := ∅
      queue := ∅

    instance : EmptyCollection RequestQueueMap where
      emptyCollection := .empty

    def enqueue (m : RequestQueueMap) (req : JsonRpc.Request Json) : RequestQueueMap := {
      i     := m.i + 1
      reqs  := m.reqs.insert req.id (m.i, req)
      queue := m.queue.insert m.i (req.id, req)
    }

    def erase (m : RequestQueueMap) (id : RequestID) : RequestQueueMap := Id.run do
      let some (i, _) := m.reqs.get? id
        | return m
      return { m with
        reqs  := m.reqs.erase id
        queue := m.queue.erase i
      }

    def get? (m : RequestQueueMap) (id : RequestID) : Option (JsonRpc.Request Json) := do
      let (_, msg) ← m.reqs.get? id
      return msg

    def contains (m : RequestQueueMap) (id : RequestID) : Bool :=
      m.reqs.contains id

    instance [Monad m] : ForIn m RequestQueueMap (RequestID × JsonRpc.Request Json) where
      forIn map init f := map.queue.forIn (fun _ a b => f a b) init
  end RequestQueueMap

  structure RequestData where
    requestQueues : Std.TreeMap DocumentUri RequestQueueMap
    uriByRequest  : Std.TreeMap RequestID DocumentUri
    deriving Inhabited

  namespace RequestData

    def empty : RequestData := {
      requestQueues := ∅
      uriByRequest := ∅
    }

    def clearWorkerRequestData (d : RequestData) (uri : DocumentUri) : RequestData := Id.run do
      let some requestQueue := d.requestQueues.get? uri
        | return d
      let mut uriByRequest := d.uriByRequest
      for (id, _) in requestQueue do
        uriByRequest := uriByRequest.erase id
      let requestQueues := d.requestQueues.erase uri
      return {
        requestQueues,
        uriByRequest
        : RequestData
      }

    def enqueue (d : RequestData) (uri : DocumentUri) (req : JsonRpc.Request Json) : RequestData := {
      requestQueues := d.requestQueues.insertIfNew uri ∅ |>.modify uri (·.enqueue req)
      uriByRequest := d.uriByRequest.insert req.id uri
    }

    def erase (d : RequestData) (uri : DocumentUri) (id : RequestID) : RequestData where
      requestQueues := d.requestQueues.modify uri (·.erase id)
      uriByRequest := d.uriByRequest.erase id

    def contains (d : RequestData) (uri : DocumentUri) (id : RequestID) : Bool := Id.run do
      let some uri' := d.uriByRequest.get? id
        | return false
      return uri == uri'

    def getUri? (d : RequestData) (id : RequestID) : Option DocumentUri :=
      d.uriByRequest.get? id

    def getRequest? (d : RequestData) (uri : DocumentUri) (id : RequestID) : Option (JsonRpc.Request Json) := do
      let q ← d.requestQueues.get? uri
      q.get? id

    def getRequestQueue (d : RequestData) (uri : DocumentUri) : RequestQueueMap :=
      d.requestQueues.get? uri |>.getD ∅

  end RequestData

  abbrev RequestDataMutex := Std.Mutex RequestData

  namespace RequestDataMutex

    def new : BaseIO RequestDataMutex :=
      Std.Mutex.new .empty

    def clearWorkerRequestData (m : RequestDataMutex) (uri : DocumentUri) : BaseIO Unit :=
      m.atomically do modify (·.clearWorkerRequestData uri)

    def enqueue (m : RequestDataMutex) (uri : DocumentUri) (req : JsonRpc.Request Json) : BaseIO Unit :=
      m.atomically do modify (·.enqueue uri req)

    def erase (m : RequestDataMutex) (uri : DocumentUri) (id : RequestID) : BaseIO Unit :=
      m.atomically do modify (·.erase uri id)

    def contains (m : RequestDataMutex) (uri : DocumentUri) (id : RequestID) : BaseIO Bool :=
      m.atomically do return (← get).contains uri id

    def getUri? (m : RequestDataMutex) (id : RequestID) : BaseIO (Option DocumentUri) :=
      m.atomically do return (← get).getUri? id

    def getRequestQueue (m : RequestDataMutex) (uri : DocumentUri) : BaseIO RequestQueueMap :=
      m.atomically do return (← get).getRequestQueue uri

  end RequestDataMutex

end Utils

section FileWorker

  structure FileWorker where
    /-- Unique among all file worker processes that the watchdog starts. -/
    id        : Nat
    doc       : DocumentMeta
    proc      : Process.Child workerCfg
    /--
    Set when the process is reaped. Hold the mutex while reaping or killing the process, so that
    the process is only reaped once and never killed after its process ID may have been reused.
    Never hold it while blocking.
    -/
    exitCode  : Std.Mutex (Option UInt32)
    commTask? : Option (ServerTask WorkerEvent)
    state     : Std.Mutex WorkerState

  namespace FileWorker

  def stdin (fw : FileWorker) : FS.Stream :=
    FS.Stream.ofHandle fw.proc.stdin

  def stdout (fw : FileWorker) : FS.Stream :=
    FS.Stream.ofHandle fw.proc.stdout

  /-- Reaps the process if it has exited. Does not block. -/
  def tryReapProc (fw : FileWorker) : IO (Option UInt32) :=
    fw.exitCode.atomically do
      if let some exitCode ← get then
        return some exitCode
      let exitCode? ← fw.proc.tryWait
      if let some exitCode := exitCode? then
        set <| some exitCode
      return exitCode?

  /-- Waits until the process has exited. Polls so that `killProcAndWait` can kill it meanwhile. -/
  partial def waitForProc (fw : FileWorker) : IO UInt32 := do
    if let some exitCode ← fw.tryReapProc then
      return exitCode
    IO.sleep 50
    fw.waitForProc

  def killProcAndWait (fw : FileWorker) : IO UInt32 := do
    fw.exitCode.atomically do
      if (← get).isNone then
        fw.proc.kill
    fw.waitForProc

  end FileWorker
end FileWorker

section ServerM
  abbrev ImportMap := Std.TreeMap DocumentUri (Std.TreeSet DocumentUri)

  /-- Global import data for all open files managed by this watchdog. -/
  structure ImportData where
    /-- For every open file, the files that it imports (transitively). -/
    imports    : ImportMap
    /-- For every open file, the open files that it is imported by (transitively). -/
    importedBy : ImportMap

  /-- Updates `d` with the new set of `imports` for the file `uri`. -/
  def ImportData.update (d : ImportData) (uri : DocumentUri) (imports : Std.TreeSet DocumentUri)
      : ImportData := Id.run do
    let oldImports     := d.imports.getD uri ∅
    let removedImports := oldImports.eraseMany imports
    let addedImports   := imports.eraseMany oldImports
    let mut importedBy := d.importedBy

    for removedImport in removedImports do
      let importedByRemovedImport' := importedBy.get! removedImport |>.erase uri
      if importedByRemovedImport'.isEmpty then
        importedBy := importedBy.erase removedImport
      else
        importedBy := importedBy.insert removedImport importedByRemovedImport'

    for addedImport in addedImports do
      importedBy :=
        importedBy.getD addedImport ∅
          |>.insert uri
          |> importedBy.insert addedImport

    let imports :=
      if imports.isEmpty then
        d.imports.erase uri
      else
        d.imports.insert uri imports

    return { imports, importedBy }

  /--
  Sets the imports of `uri` in `d` to the empty set.
  -/
  def ImportData.eraseImportsOf (d : ImportData) (uri : DocumentUri) : ImportData :=
    d.update uri ∅

  structure RequestIDTranslation where
    sourceUri : DocumentUri
    /-- `FileWorker.id` of the worker that sent the request. -/
    workerID  : Nat
    localID   : RequestID

  abbrev PendingServerRequestMap := Std.TreeMap RequestID RequestIDTranslation

  structure ServerRequestData where
    pendingServerRequests : PendingServerRequestMap
    freshServerRequestID  : Nat

  def ServerRequestData.trackOutboundRequest
      (data      : ServerRequestData)
      (sourceUri : DocumentUri)
      (workerID  : Nat)
      (localID   : RequestID)
      : RequestID × ServerRequestData :=
    let globalID := data.freshServerRequestID
    let data := {
      pendingServerRequests := data.pendingServerRequests.insert globalID ⟨sourceUri, workerID, localID⟩
      freshServerRequestID  := globalID + 1
    }
    (globalID, data)

  /-- Erases the translations for the requests of the file worker with the ID `workerID`. -/
  def ServerRequestData.eraseWorkerRequests (data : ServerRequestData) (workerID : Nat)
      : ServerRequestData :=
    { data with
      pendingServerRequests := data.pendingServerRequests.filter fun _ t => t.workerID != workerID }

  def ServerRequestData.translateInboundResponse
      (data     : ServerRequestData)
      (globalID : RequestID)
      : Option RequestIDTranslation × ServerRequestData :=
    let translation? := data.pendingServerRequests.get? globalID
    let data := { data with pendingServerRequests := data.pendingServerRequests.erase globalID }
    (translation?, data)

  /-- The reference index of this watchdog. -/
  structure WaitForILeanRequest where
    uri     : DocumentUri
    id      : RequestID
    version : Nat

  /-- The cache of `uriOf?`. -/
  structure UriCache where
    /--
    URIs of modules. A module without a source file has no URI. A tree map, because the request
    tasks share it, and Lean copies a hash map that several threads can reach on each insert.
    -/
    entries : Std.TreeMap Name (Option DocumentUri) Name.quickCmp := {}
    /-- The number of clears, so that a lookup that a clear overtakes does not store its result. -/
    generation : Nat := 0

  /-- What a `$/lean/waitForILeans` request waits for. -/
  structure MaintainerIdle where
    /-- Finishes when the maintainer is idle after the last command of the main loop. -/
    idle    : Task Unit
    /-- Whether this watchdog was the indexer when the main loop took `idle`. -/
    indexer : Bool

  structure IndexContext where
    session    : ReferenceIndex.IndexSession
    maintainer : ReferenceIndex.Maintainer
    reader     : ReferenceIndex.ReferenceIndex
    /-- The cancellation tokens of the running requests that this watchdog answers from the index. -/
    cancelTokens : Std.Mutex (Std.TreeMap RequestID RequestCancellationToken)
    /--
    What a `$/lean/waitForILeans` request waits for. Once `idle` finished, the request is answered
    in order with the requests around it. Only the main loop uses it, and it sends all commands that
    add work to the maintainer.
    -/
    maintainerIdle : IO.Ref MaintainerIdle
    /-- URIs of modules, for `uriOf?`. -/
    uris       : Std.Mutex UriCache
    /-- A connection to the live layer, to find out which versions the workers finalized. -/
    liveDb     : SQLite.Connection
    /-- `$/lean/waitForILeans` requests that wait for the final rows of a worker. -/
    pendingWaits : Std.Mutex (Array WaitForILeanRequest)
    /-- The last finalized version of each file whose worker crashed; its rows are gone. -/
    finalizedVersions : Std.Mutex (Std.TreeMap DocumentUri Nat)
    /-- Wakes up the task that answers `pendingWaits`. -/
    waitSignal : Std.Channel Unit

  inductive LogMsg where
    | deserialized (direction : MessageDirection) (msg : JsonRpc.Message)
    | serialized (direction : MessageDirection) (msg : String)
    deriving Inhabited

  structure LogData where
    cfg : Logging.LogConfig
    chan? : Option (Std.Channel LogMsg)

  structure ServerContext where
    hIn               : FS.Stream
    hOut              : FS.Stream
    logData           : LogData
    /-- Command line arguments. -/
    args              : List String
    fileWorkersRef    : IO.Ref (Std.TreeMap DocumentUri FileWorker)
    /-- `FileWorker.id` for the next file worker. -/
    freshWorkerID     : IO.Ref Nat
    /-- We store these to pass them to workers. -/
    initParams        : InitializeParams
    workerPath        : System.FilePath
    index             : IndexContext
    serverRequestData : IO.Ref ServerRequestData
    importData        : IO.Ref ImportData
    requestData       : RequestDataMutex

  structure ReferenceRequestContext where
    fileWorkerMods : Std.TreeMap DocumentUri Name
    index          : IndexContext

  abbrev ServerM := ReaderT ServerContext IO

  def readMessage : ServerM JsonRpc.Message := do
    let ctx ← read
    let msg ← ctx.hIn.readLspMessage
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .deserialized .clientToServer msg
    return msg

  def writeMessage (msg : JsonRpc.Message) : ServerM Unit := do
    let ctx ← read
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .deserialized .serverToClient msg
    (← read).hOut.writeLspMessage msg

  def writeSerializedMessage (msg : String) : ServerM Unit := do
    let ctx ← read
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .serialized .serverToClient msg
    (← read).hOut.writeSerializedLspMessage msg

  def updateFileWorkers (val : FileWorker) : ServerM Unit := do
    (←read).fileWorkersRef.modify (fun fileWorkers => fileWorkers.insert val.doc.uri val)

  def getFileWorker? (uri : DocumentUri) : ServerM (Option FileWorker) :=
    return (← (←read).fileWorkersRef.get).get? uri

  def fileWorkerExists (uri : DocumentUri) : ServerM Bool := do
    return (← getFileWorker? uri).isSome

  def eraseFileWorker (uri : DocumentUri) : ServerM Unit := do
    let s ← read
    s.importData.modify (·.eraseImportsOf uri)
    s.fileWorkersRef.modify fun fileWorkers => fileWorkers.erase uri
    s.index.finalizedVersions.atomically <| modify (·.erase uri)

  def setWorkerState (fw : FileWorker) (s : WorkerState) : ServerM Unit := do
    fw.state.atomically <| set s

  def getWorkerState (fw : FileWorker) : ServerM WorkerState := do
    fw.state.atomically get

  /--
  Answers all pending requests for `uri` with an error. Pending `$/lean/waitForILeans` requests get a
  result if their version was finalized, and the error otherwise.
  -/
  def errorPendingRequests (uri : DocumentUri) (code : ErrorCode) (msg : String)
      : ServerM Unit := do
    let ctx ← read
    let pendingRequests ← ctx.requestData.atomically do
      let d ← get
      let pendingRequests := d.getRequestQueue uri
      set <| d.clearWorkerRequestData uri
      return pendingRequests
    for (id, _) in pendingRequests do
      writeMessage { id := id, code := code, message := msg : ResponseError Unit }
    let finalized? := (← ctx.index.finalizedVersions.atomically get)[uri]?
    ctx.index.pendingWaits.atomically do
      let (waits, rest) := (← get).partition (·.uri == uri)
      set rest
      for w in waits do
        if finalized?.any (w.version ≤ ·) then
          writeMessage { id := w.id, result := ⟨⟩ : Response WaitForILeans }
        else
          writeMessage { id := w.id, code, message := msg : ResponseError Unit }

  /-- The last version that `fw` finalized in the live layer. -/
  def finalizedVersionOf? (fw : FileWorker) : ServerM (Option Nat) := do
    try
      ReferenceIndex.finalizedVersion? (← read).index.liveDb fw.doc.mod fw.id
    catch _ =>
      return none

  /--
  Records the last finalized version of the crashed worker `fw`, before its rows leave the live
  layer.
  -/
  def recordFinalizedVersion (fw : FileWorker) : ServerM Unit := do
    if let some v ← finalizedVersionOf? fw then
      (← read).index.finalizedVersions.atomically <| modify (·.insert fw.doc.uri v)

  def eraseGetPendingRequest (uri : DocumentUri) (id : RequestID) : ServerM (Option (JsonRpc.Request Json)) := do
    let ctx ← read
    ctx.requestData.atomically do
      let d ← get
      let r := d.getRequest? uri id
      set <| d.erase uri id
      return r

  def erasePendingRequest (uri : DocumentUri) (id : RequestID) : ServerM Bool := do
    let r? ← eraseGetPendingRequest uri id
    return r?.isSome

  /--
  Updates the global import data with the import closure provided by the file worker after it
  successfully processed its header.
  -/
  def handleImportClosure (fw : FileWorker) (params : LeanImportClosureParams) : ServerM Unit := do
    let s ← read
    s.importData.modify fun importData =>
      importData.update fw.doc.uri (.ofList params.importClosure.toList)
    -- The indexer copies the modules that open files import first.
    let maintainer := s.index.maintainer
    discard <| ServerTask.IO.asTask do
      let modules ← params.importClosure.mapM moduleFromDocumentUri
      maintainer.send (.prioritize modules)

  /--
  Deletes the rows of the file worker `fw` from the live layer once its process has exited, so that
  no late write of the worker can follow.
  -/
  def deleteLiveRowsAfterExit (fw : FileWorker) : ServerM Unit := do
    let live := (← read).index.session.live
    discard <| ServerTask.IO.asTask do
      discard <| fw.waitForProc
      ReferenceIndex.deleteWorkerRows live fw.id

  def parseRequestParams? (α : Type) [FromJson α] (request : String) : Except String α := do
    let j ← Json.parse request
    let msg : JsonRpc.Message ← fromJson? j
    match msg with
    | .request _ _ params =>
      fromJson? (toJson params)
    | _ =>
      Except.error "Got message that isn't a request in `parseRequestParams?`."

  def parseNotificationParams? (α : Type) [FromJson α] (notification : String) : Except String α := do
    let j ← Json.parse notification
    let msg : JsonRpc.Message ← fromJson? j
    match msg with
    | .notification _ params =>
      fromJson? (toJson params)
    | _ =>
      Except.error "Got message that isn't a notification in `parseNotificationParams?`."

  /-- Creates a Task which forwards a worker's messages into the output stream until an event
  which must be handled in the main watchdog thread (e.g. an I/O error) happens. -/
  private partial def forwardMessages (fw : FileWorker) : ServerM (ServerTask WorkerEvent) := do
    let task ← ServerTask.IO.asTask (loop $ ←read)
    return task.mapCheap fun
      | Except.ok ev   => ev
      | Except.error e => WorkerEvent.ioError e
  where
    loop : ServerM WorkerEvent := do
      while true do
        let msg ←
          try
            fw.stdout.readLspMessageAsString
          catch _ =>
            -- The worker sends no further requests, and replies to its earlier requests are obsolete.
            (← read).serverRequestData.modify (·.eraseWorkerRequests fw.id)
            let exitCode ← fw.waitForProc
            -- Remove surviving descendant processes, if any, such as from nested builds.
            -- On Windows, we instead rely on elan doing this.
            try fw.proc.kill catch _ => pure ()
            -- TODO: Wait for process group to finish
            -- Exit code 0 also counts as a crash: the watchdog stops listening to a worker before it
            -- sends `exit`, so a worker that exits with code 0 here did so on its own.
            match exitCode with
              | 2 => return .importsChanged
              | _ => return .crashed exitCode
        let .ok metaData := parseMessageMetaData msg
          | continue
        handleMessage msg metaData
      return .terminated

    handleMessage (msg : String) (metaData : MessageMetaData) : ServerM Unit :=
      -- When the file worker is terminated by the main thread, the client can immediately launch
      -- another file worker using `didOpen`. In this case, even when this task and the old file
      -- worker process haven't terminated yet, we want to avoid emitting diagnostics and responses
      -- from the old process, so that they can't race with one another in the client.
      fw.state.atomically (m := ServerM) do
        let s ← get
        let uri := fw.doc.uri
        if s matches .terminating then
          return
        -- Re. `o.writeLspMessage msg`:
        -- Writes to Lean I/O channels are atomic, so these won't trample on each other.
        match metaData with
        | .response id => do
          let req? ← eraseGetPendingRequest uri id
          -- In the rare scenario that we detect a file worker crash on the main thread and this task
          -- still has a response to process, it could theoretically happen that we restart the file
          -- worker, discharge all queued requests to it and then get a duplicate response.
          -- This ensures that this scenario can't occur, and we only emit responses for requests
          -- that were still pending.
          if req?.isSome then
            writeSerializedMessage msg
        | .responseError id _ _ _ => do
          let wasPending ← erasePendingRequest uri id
          if wasPending then
            writeSerializedMessage msg
        | .request id method =>
          if let .ok params? := parseRequestParams? (Option Json.Structured) msg then
            let globalID ← (← read).serverRequestData.modifyGet
              (·.trackOutboundRequest fw.doc.uri fw.id id)
            writeMessage (Message.request globalID method params?)
        | .notification "$/lean/importClosure" =>
          if let .ok params := parseNotificationParams? LeanImportClosureParams msg then
            handleImportClosure fw params
        | _ =>
          writeSerializedMessage msg

  def startFileWorker (m : DocumentMeta) : ServerM Unit := do
    let st ← read
    writeMessage <| mkFileProgressAtPosNotification m 0
    let workerID ← st.freshWorkerID.modifyGet fun id => (id, id + 1)
    let workerProc ← Process.spawn {
      toStdioConfig := workerCfg
      cmd           := st.workerPath.toString
      args          := #["--worker"] ++ st.args.toArray ++ #[m.uri]
      -- open session for `kill` above
      setsid        := true
    }
    let exitCode ← Std.Mutex.new none
    let initialDependencyBuildMode := m.dependencyBuildMode
    let updatedDependencyBuildMode :=
      if initialDependencyBuildMode matches .once then
        -- By sending the first `didOpen` notification, we build the dependencies once
        -- => no future builds
        .never
      else
        initialDependencyBuildMode
    -- The task will never access itself, so this is fine
    let fw : FileWorker := {
      id := workerID
      doc := { m with dependencyBuildMode := updatedDependencyBuildMode}
      proc := workerProc
      exitCode
      commTask? := none
      state := ← Std.Mutex.new WorkerState.running
    }
    -- Adds `fw` without `commTask` so that `forwardMessages` can find it in `fileWorkersRef`.
    -- At the time of writing this comment, this isn't necessary since `forwardMessages` never uses
    -- `fileWorkersRef`, but it's still good to prevent potential future race conditions.
    updateFileWorkers fw
    let commTask ← forwardMessages fw
    let fw : FileWorker := { fw with commTask? := some commTask }
    -- The main loop only notices that the worker exits if `commTask?` is set.
    updateFileWorkers fw
    try
      let opts := st.initParams.initializationOptions?.getD { hasWidgets? := none, logCfg? := none }
      let initParams := { st.initParams with initializationOptions? := some { opts with
        referenceIndex? := some { livePath := st.index.session.live, workerId := workerID } } }
      fw.stdin.writeLspRequest ⟨0, "initialize", initParams⟩
      fw.stdin.writeLspNotification {
        method := "textDocument/didOpen"
        param  := {
          textDocument := {
            uri        := m.uri
            languageId := "lean"
            version    := m.version
            text       := m.text.source
          }
          dependencyBuildMode? := initialDependencyBuildMode
          : LeanDidOpenTextDocumentParams
        }
      }
    catch _ =>
      -- Writing fails when the worker has exited. `commTask` then reports the exit to the main loop.
      setWorkerState fw .cannotWrite
      return
    let reqQueue ← st.requestData.getRequestQueue m.uri
    for (_, msg) in reqQueue do
      try
        fw.stdin.writeLspMessage msg
      catch _ =>
        setWorkerState fw .cannotWrite
        break

  def terminateFileWorker (uri : DocumentUri) : ServerM Unit := do
    let some fw ← getFileWorker? uri
      | return
    setWorkerState fw .terminating
    eraseFileWorker uri
    try
      errorPendingRequests uri ErrorCode.contentModified
        s!"The file worker for {uri} has been terminated."
      -- Clear the diagnostics for this file so that stale errors
      -- do not remain in the editor forever.
      writeMessage <| mkPublishDiagnosticsNotification fw.doc #[]
    catch _ =>
      -- Client closed stdout => Still ensure that file worker is terminated
      pure ()
    try
      fw.stdin.writeLspMessage (Message.notification "exit" none)
    catch _ =>
      -- File worker crashed during termination => Treat it as terminated
      pure ()
    deleteLiveRowsAfterExit fw

  def tryWriteMessage
      (uri : DocumentUri)
      (msg : JsonRpc.Message)
      : ServerM Unit := do
    let some fw ← getFileWorker? uri
      | return
    let state ← getWorkerState fw
    -- If we cannot write a notification to the file worker, it is nonetheless safe to discard
    -- the notification here because all non-discardable notifications are handled by the watchdog
    -- itself.
    if let some req := JsonRpc.Request.ofMessage? msg then
      if let .crashed exitCode := state then
        -- Nothing answers the request until the next `didChange` restarts the worker.
        writeMessage {
          id      := req.id
          code    := ErrorCode.workerCrashed
          message := workerCrashedMessage uri exitCode
          : ResponseError Unit
        }
        return
      (← read).requestData.enqueue uri req
    match state with
    | WorkerState.cannotWrite | WorkerState.terminating =>
      return
    | WorkerState.crashed _ =>
      if ! (msg matches .notification "textDocument/didChange" ..) then
        -- Only restart crashed FileWorkers on `didChange`.
        return
      eraseFileWorker uri
      startFileWorker fw.doc
    | WorkerState.running =>
      try
        fw.stdin.writeLspMessage msg
      catch _ =>
        setWorkerState fw .cannotWrite

  /--
  Sends a notification to the file worker identified by `uri` that its dependency `staleDependency`
  is out-of-date.
  -/
  def notifyAboutStaleDependency (uri : DocumentUri) (staleDependency : DocumentUri)
      : ServerM Unit :=
    let notification := Notification.mk "$/lean/staleDependency" {
      staleDependency := staleDependency
      : LeanStaleDependencyParams
    }
    tryWriteMessage uri notification
end ServerM

section RequestHandling

/-- The limit for the locations in the results of references, rename and incoming calls. -/
def referenceLimit : Nat := 100000

abbrev ReferenceM := ReaderT ReferenceRequestContext CancellableM

/-- The URI of `module`, or `none` if `module` has no source file. Cached. -/
def uriOf? (index : IndexContext) (module : Name) : IO (Option DocumentUri) := do
  let uris := index.uris
  let (generation, cached?) ← uris.atomically do
    let c ← get
    return (c.generation, c.entries[module]?)
  if let some uri? := cached? then
    return uri?
  let uri? ← documentUriFromModule? module
  uris.atomically <| modify fun c =>
    if c.generation != generation then
      c
    else
      { c with entries := (if c.entries.size > 100000 then {} else c.entries).insert module uri? }
  return uri?

/-- Whether results in `module` are kept. Results in modules without a source file are dropped. -/
def keepModule (index : IndexContext) (module : Name) : IO Bool :=
  return (← uriOf? index module).isSome

/-- Runs `act` in a session of the reference index. -/
def withIndexSession (act : ReferenceIndex.Session → ReferenceM α) : ReferenceM α := do
  let ctx ← read
  let idx := ctx.index
  idx.reader.withSession (fun s => (act s).run ctx)
    (onError := fun spec e => do
      -- A mutable layer can be missing, for example before another watchdog created the delta,
      -- and most library directories have no base file.
      if spec.kind == .base && (← spec.path.pathExists) then
        IO.eprintln s!"cannot read the reference index {spec.path}: {e}")

/-- The locations of the references of `collectReferences`, and whether the limit cut them. -/
structure ReferenceLocations where
  locations : Array Location
  isTruncated : Bool

/-- The references to the identifiers at the position of `p`. -/
def collectReferences (p : ReferenceParams) : ReferenceM ReferenceLocations := do
  let ctx ← read
  let some module := ctx.fileWorkerMods.get? p.textDocument.uri
    | return { locations := #[], isTruncated := false }
  withIndexSession fun s => do
    let mut result := #[]
    let mut isTruncated := false
    for { ident, .. } in ← s.findAt module p.position (includeStop := true) do
      let found ← s.references ident p.context.includeDeclaration
        (limit := referenceLimit - result.size) (keep := keepModule ctx.index)
      isTruncated := isTruncated || found.isTruncated
      for l in found.locations do
        let some uri ← uriOf? ctx.index l.module | continue
        result := result.push { uri, range := l.range }
    return { locations := result, isTruncated }

def handleReference (p : ReferenceParams) : ReferenceM (Array Location) := do
  return (← collectReferences p).locations

/--
Used in `CallHierarchyItem.data?` to retain all the data needed to quickly re-identify the
call hierarchy item.
-/
structure CallHierarchyItemData where
  module : Name
  name   : Name
  deriving FromJson, ToJson

/--
Extracts the CallHierarchyItemData from `item.data?` and returns `none` if this is not possible.
-/
def CallHierarchyItemData.fromItem? (item : CallHierarchyItem) : Option CallHierarchyItemData := do
  fromJson? (← item.data?) |>.toOption

private def callHierarchyItemOf? (s : ReferenceIndex.Session) (ident : RefIdent) :
    ReferenceM (Option CallHierarchyItem) := do
  let some d ← s.definitionOf? ident
    | return none
  let some uri ← uriOf? (← read).index d.module
    | return none
  match ident with
  | .const definitionModule definitionNameString =>
    let definitionName := definitionNameString.toName
    -- If we have a constant with a proper name, use it.
    -- If `callHierarchyItemOf?` is used either on the name of a definition itself or e.g. an
    -- `inductive` constructor, this is the right thing to do and using the parent decl is
    -- the wrong thing to do.

    -- Remove private header from name
    let label := Lean.privateToUserName? definitionName |>.getD definitionName
    return some {
      name           := label.toString
      kind           := SymbolKind.constant
      uri
      range          := d.range
      selectionRange := d.range
      data?          := toJson {
        module := definitionModule.toName
        name   := definitionName
        : CallHierarchyItemData
      }
    }
  | _ =>
    let some parent := d.parent?
      | return none
    let parentDeclName := parent.name.toName

    -- Remove private header from name
    let label := Lean.privateToUserName? parentDeclName |>.getD parentDeclName

    return some {
      name           := label.toString
      kind           := SymbolKind.constant
      uri
      range          := parent.range
      selectionRange := parent.selectionRange
      data?          := toJson {
        -- Assumption: The parent declaration of a reference lives in the same module
        -- as the reference.
        module := d.module
        name   := parentDeclName
        : CallHierarchyItemData
      }
    }

def handlePrepareCallHierarchy (p : CallHierarchyPrepareParams)
    : ReferenceM (Array CallHierarchyItem) := do
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return #[]
  withIndexSession fun s => do
    let idents ← s.findAt module p.position (includeStop := true)
    let items ← idents.filterMapM fun hit => callHierarchyItemOf? s hit.ident
    return items.qsort (·.name < ·.name)

def handleCallHierarchyIncomingCalls (p : CallHierarchyIncomingCallsParams)
    : ReferenceM (Array CallHierarchyIncomingCall) := do
  let some itemData := CallHierarchyItemData.fromItem? p.item
    | return #[]
  let ctx ← read
  withIndexSession fun s => do
    let refs ← s.references (.const itemData.module.toString itemData.name.toString)
      (includeDefinition := false) (limit := referenceLimit) (keep := keepModule ctx.index)
    let incomingCalls ← refs.locations.filterMapM fun r => do
      let some uri ← uriOf? ctx.index r.module
        | return none
      let ⟨parentDeclNameString, parentDeclRange, parentDeclSelectionRange⟩ :=
        match r.parent? with
        | some parentDecl => parentDecl
        | none => ⟨"[anonymous]", r.range, r.range⟩

      let parentDeclName := parentDeclNameString.toName

      -- Remove private header from name
      let label := Lean.privateToUserName? parentDeclName |>.getD parentDeclName

      return some {
        «from» := {
          name           := label.toString
          kind           := SymbolKind.constant
          uri
          range          := parentDeclRange
          selectionRange := parentDeclSelectionRange
          data?          := toJson {
            module := r.module
            name   := parentDeclName
            : CallHierarchyItemData
          }
        }
        fromRanges := #[r.range]
      }
    return collapseSameIncomingCalls incomingCalls |>.qsort (·.«from».name < ·.«from».name)

where

  collapseSameIncomingCalls (incomingCalls : Array CallHierarchyIncomingCall)
      : Array CallHierarchyIncomingCall :=
    let grouped := incomingCalls.groupByKey (·.«from»)
    let collapsed := grouped.toArray.map fun ⟨_, group⟩ => {
      «from» := group[0]!.«from»
      fromRanges := group.flatMap (·.fromRanges)
    }
    collapsed

def handleCallHierarchyOutgoingCalls (p : CallHierarchyOutgoingCallsParams)
    : ReferenceM (Array CallHierarchyOutgoingCall) := do
  let some itemData := CallHierarchyItemData.fromItem? p.item
    | return #[]
  withIndexSession fun s => do
    let rows ← s.outgoing itemData.module itemData.name.toString
    let mut order : Array RefIdent := #[]
    let mut byIdent : Std.HashMap RefIdent (Array Range) := {}
    for { ident, range } in rows do
      if !byIdent.contains ident then
        order := order.push ident
      byIdent := byIdent.insert ident ((byIdent.getD ident #[]).push range)
    let mut items := #[]
    for ident in order do
      let some item ← callHierarchyItemOf? s ident
        | continue
      -- filter local defs from outgoing calls
      if item.name == p.item.name then
        continue
      items := items.push ⟨item, byIdent.getD ident #[]⟩
    return collapseSameOutgoingCalls items |>.qsort (·.to.name < ·.to.name)

where

  collapseSameOutgoingCalls (outgoingCalls : Array CallHierarchyOutgoingCall)
      : Array CallHierarchyOutgoingCall :=
    let grouped := outgoingCalls.groupByKey (·.to)
    let collapsed := grouped.toArray.map fun ⟨_, group⟩ => {
      to := group[0]!.to
      fromRanges := group.flatMap (·.fromRanges)
    }
    collapsed

def handlePrepareModuleHierarchy (p : LeanPrepareModuleHierarchyParams) : ReferenceM (Option LeanModule) := do
  let uri := p.textDocument.uri
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? uri
    | return none
  return some { name := module.toString, uri, data? := none }

/-- Pairs each import with the URI of its module, drops modules without URI, and sorts them. -/
private def resolveImports (imports : Array ReferenceIndex.ImportRow) : ReferenceM (Array LeanImport) := do
  let index := (← read).index
  let imports := imports.qsort (·.module.toString < ·.module.toString)
  imports.filterMapM fun i => do
    let some uri ← uriOf? index i.module
      | return none
    return some {
      module := { name := i.module.toString, uri, data? := none }
      kind := { isPrivate := i.isPrivate, isAll := i.isAll, metaKind := i.metaKind }
    }

def handleModuleHierarchyImports (p : LeanModuleHierarchyImportsParams) : ReferenceM (Array LeanImport) := do
  let module := p.module.name.toName
  withIndexSession fun s => do resolveImports (← s.imports module)

def handleModuleHierarchyImportedBy (p : LeanModuleHierarchyImportedByParams) : ReferenceM (Array LeanImport) := do
  let module := p.module.name.toName
  withIndexSession fun s => do resolveImports (← s.importedBy module)

def handleWorkspaceSymbol (p : WorkspaceSymbolParams) : ReferenceM (Array SymbolInformation) := do
  if p.query.isEmpty then
    return #[]
  let ctx ← read
  withIndexSession fun s => do
    let symbols ← s.symbols p.query (k := 1000) (includePrivate := true)
      (keep := keepModule ctx.index)
    symbols.filterMapM fun m => do
      let some uri ← uriOf? ctx.index m.module
        | return none
      return some {
        name := m.userName
        kind := SymbolKind.constant
        location := { uri, range := m.range }
      }

def handlePrepareRename (p : PrepareRenameParams) : ReferenceM (Option Range) := do
  -- This just checks that the cursor is over a renameable identifier
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return none
  withIndexSession fun s => do
    return (← s.findAt module p.position (includeStop := true))[0]?.map (·.range)

def handleRename (p : RenameParams) : ReferenceM Lsp.WorkspaceEdit := do
  if (String.toName p.newName).isAnonymous then
    throwServerError s!"Can't rename: `{p.newName}` is not an identifier"
  let { locations, isTruncated } ← collectReferences { p with context.includeDeclaration := true }
  -- A partial rename makes wrong edits.
  if isTruncated then
    throwServerError s!"Can't rename: there are more than {referenceLimit} references"
  let mut refs : Std.HashMap DocumentUri (Std.TreeMap Lsp.Position Lsp.Position) := ∅
  for { uri, range } in locations do
    refs := refs.insert uri <| (refs.getD uri ∅).insert range.start range.end
  -- We have to filter the list of changes to put the ranges in order and
  -- remove any duplicates or overlapping ranges, or else the rename will not apply
  let changes := refs.fold (init := ∅) fun changes uri map => Id.run do
    let mut last := ⟨0, 0⟩
    let mut arr := #[]
    for (start, stop) in map do
      if last ≤ start then
        arr := arr.push { range := ⟨start, stop⟩, newText := p.newName }
        last := stop
    return changes.insert uri arr
  return { changes? := some changes }

end RequestHandling

section NotificationHandling
  def handleDidOpen (p : LeanDidOpenTextDocumentParams) : ServerM Unit := do
    let doc := p.textDocument
    startFileWorker {
      uri := doc.uri
      mod := ← moduleFromDocumentUri doc.uri
      version := doc.version
      /-
      Note (kmill): LSP always refers to characters by (line, column),
      so converting CRLF to LF preserves line and column numbers.
      -/
      text := doc.text.crlfToLf.toFileMap
      dependencyBuildMode := p.dependencyBuildMode?.getD .always
    }

  def handleDidChange (p : DidChangeTextDocumentParams) : ServerM Unit := do
    let doc := p.textDocument
    let changes := p.contentChanges
    let some fw ← getFileWorker? p.textDocument.uri
      -- Global search and replace in VS Code will send `didChange` to files that were never opened.
      | return
    let oldDoc := fw.doc
    let newVersion := doc.version?.getD 0
    if changes.isEmpty then
      return
    let newDocText := foldDocumentChanges changes oldDoc.text
    let newDoc : DocumentMeta := { oldDoc with
      version := newVersion
      text    := newDocText
    }
    updateFileWorkers { fw with doc := newDoc }
    let notification := Notification.mk "textDocument/didChange" p
    tryWriteMessage doc.uri notification

  /--
  When a file is saved, notifies all file workers for files that depend on this file that this
  specific import is now stale so that the file worker can issue a diagnostic asking users to
  restart the file.
  -/
  def handleDidSave (p : DidSaveTextDocumentParams) : ServerM Unit := do
    let s ← read
    let fws ← s.fileWorkersRef.get
    let importData  ← s.importData.get
    let dependents := importData.importedBy.getD p.textDocument.uri ∅

    for ⟨uri, _⟩ in fws do
      if ! dependents.contains uri then
        continue
      notifyAboutStaleDependency uri p.textDocument.uri

  def handleDidClose (p : DidCloseTextDocumentParams) : ServerM Unit :=
    terminateFileWorker p.textDocument.uri

  /-- Takes the `whenIdle` task of the maintainer after the commands that it got so far. -/
  def trackMaintainer : ServerM Unit := do
    let index := (← read).index
    index.maintainerIdle.set {
      idle := ← index.maintainer.whenIdle
      indexer := ← index.maintainer.isIndexer
    }

  def handleDidChangeWatchedFiles (p : DidChangeWatchedFilesParams) : ServerM Unit := do
    let changes := p.changes.filterMap fun c => do return (c, ← fileUriToPath? c.uri)
    let leanChanges := changes.filter fun (_, path) => path.extension == "lean"
    let ileanPaths := changes.filterMap fun (_, path) =>
      if path.extension == "ilean" then some path else none
    let basePaths := changes.filterMap fun (_, path) =>
      if path.fileName == some "core.db" && (path.parent.bind (·.fileName)) == some "lean-index" then
        some path
      else
        none
    if ! leanChanges.isEmpty then
      -- Source files that appear or disappear change the URIs of modules.
      if leanChanges.any fun (c, _) => !(c.type matches .Changed) then
        (← read).index.uris.atomically (modify fun c => { generation := c.generation + 1 })
      let importData ← (← read).importData.get
      for (c, _) in leanChanges do
        let dependents := importData.importedBy.getD c.uri ∅
        for dependent in dependents do
          notifyAboutStaleDependency dependent c.uri
    let maintainer := (← read).index.maintainer
    if ! ileanPaths.isEmpty then
      maintainer.send (.artifactsChanged ileanPaths)
    if ! basePaths.isEmpty then
      maintainer.send (.basesChanged basePaths)
    if ! ileanPaths.isEmpty || ! basePaths.isEmpty then
      trackMaintainer


  def handleCancelRequest (p : CancelParams) : ServerM Unit := do
    let ctx ← read
    let tk? ← ctx.index.cancelTokens.atomically do return (← get)[p.id]?
    if let some tk := tk? then
      tk.cancelByCancelRequest
      return
    let some uri ← ctx.requestData.getUri? p.id
      | return
    tryWriteMessage uri (Notification.mk "$/cancelRequest" p)

  def forwardNotification {α : Type} [ToJson α] [FileSource α] (method : String) (params : α)
      : ServerM Unit :=
    tryWriteMessage (fileSource params) (Notification.mk method params)
end NotificationHandling

section MessageHandling
  def forwardRequestToWorker (id : RequestID) (method : String) (params : Json) : ServerM Unit := do
    let fileId : DocumentUri ←
      if method == "$/lean/rpc/connect" then
        let ps ← parseParams Lsp.RpcConnectParams params
        pure <| fileSource ps
      else
        match (← routeLspRequest method params) with
        | Except.error e =>
          writeMessage <| e.toLspResponseError id
          return
        | Except.ok uri => pure uri
    if ! (← fileWorkerExists fileId) then
      /- Clients may send requests to closed files, which we respond to with an error.
      For example, VSCode sometimes sends requests just after closing a file,
      and RPC clients may also do so, e.g. due to remaining timers. -/
      writeMessage {
        id      := id
        /- Some clients (VSCode) also send requests *before* opening a file. We reply
        with `contentModified` as that does not display a "request failed" popup. -/
        code    := ErrorCode.contentModified
        message := s!"Cannot process request to closed file '{toString fileId}'"
        : ResponseError Unit
      }
      return
    let r := Request.mk id method params
    tryWriteMessage fileId r

  def handleReferenceRequest α β [FromJson α] [ToJson β] (id : RequestID) (params : Json)
      (handler : α → ReferenceM β) : ServerM Unit := do
    let ctx ← read
    let fileWorkerMods := (← ctx.fileWorkersRef.get).map fun _ fw => fw.doc.mod
    let cancelTk ← RequestCancellationToken.new
    ctx.index.cancelTokens.atomically (modify (·.insert id cancelTk))
    let _ ← ServerTask.IO.asTask <| ReaderT.run (ρ := ServerContext) (r := ctx) do
      try
        let params ← parseParams α params
        let result? ← CancellableM.run cancelTk <|
          ReaderT.run (r := { fileWorkerMods, index := ctx.index : ReferenceRequestContext })
            (handler params)
        match result? with
        | .ok result =>
          if ← cancelTk.wasCancelled then
            writeMessage { id, code := .requestCancelled, message := "" : ResponseError Unit }
          else
            writeMessage { id, result : Response β }
        | .error _ =>
          writeMessage { id, code := .requestCancelled, message := "" : ResponseError Unit }
      catch
        | e =>
          if ← cancelTk.wasCancelled then
            writeMessage { id, code := .requestCancelled, message := "" : ResponseError Unit }
          else
            writeMessage {
              id := id
              code := ErrorCode.internalError
              message := s!"Failed to process request {id}: {e}"
              : ResponseError Unit
            }
      ctx.index.cancelTokens.atomically (modify (·.erase id))

  /-- Whether the current worker for `uri` has finalized `version`. -/
  def isFinalized (uri : DocumentUri) (version : Nat) : ServerM Bool := do
    if (← (← read).index.finalizedVersions.atomically get)[uri]?.any (version ≤ ·) then
      return true
    let some fw ← getFileWorker? uri
      | return false
    return (← finalizedVersionOf? fw).any (version ≤ ·)

  /--
  Handles `$/lean/waitForILeans` once the maintainer of the index is idle: answers it if the live
  layer holds the final rows of `version` from the current worker for `uri`, and registers it as
  pending otherwise.
  -/
  def handleWaitForILeans (id : RequestID) (uri? : Option DocumentUri) (version? : Option Nat) :
      ServerM Unit := do
    let (some uri, some version) := (uri?, version?)
      | writeMessage { id, result := ⟨⟩ : Response WaitForILeans }
    let some fw ← getFileWorker? uri
      | writeMessage {
          id
          code    := ErrorCode.contentModified
          message := s!"Cannot process '$/lean/waitForILeans' request to closed file '{uri}'"
          : ResponseError Unit
        }
    let index := (← read).index
    -- The crash handler takes the same lock, so a crash cannot slip between the check and the
    -- registration.
    index.pendingWaits.atomically do
      if ← isFinalized uri version then
        writeMessage { id, result := ⟨⟩ : Response WaitForILeans }
        return
      if let .crashed exitCode ← getWorkerState fw then
        -- A crashed worker never finalizes `version`.
        writeMessage {
          id
          code    := ErrorCode.workerCrashed
          message := workerCrashedMessage uri exitCode
          : ResponseError Unit
        }
        return
      modify (·.push { id, uri, version })
    discard <| index.waitSignal.send ()

  /--
  Answers pending `$/lean/waitForILeans` requests whose versions the workers finalized. Checks the
  live layer every 20 ms while requests are pending.
  -/
  partial def answerPendingWaits : ServerM Unit := do
    let index := (← read).index
    let hasPending ← index.pendingWaits.atomically do
      let waits ← get
      let mut rest := #[]
      for w in waits do
        if ← isFinalized w.uri w.version then
          writeMessage { id := w.id, result := ⟨⟩ : Response WaitForILeans }
        else
          rest := rest.push w
      set rest
      return !rest.isEmpty
    if hasPending then
      IO.sleep 20
    else
      IO.wait (← index.waitSignal.recv)
    answerPendingWaits

  def handleRequest (id : RequestID) (method : String) (params : Json) : ServerM Unit := do
    let ctx ← read
    let handle α β [FromJson α] [ToJson β] := handleReferenceRequest α β id params
    match method with
    | "textDocument/references" =>
      handle ReferenceParams (Array Location) handleReference
    | "workspace/symbol" =>
      handle WorkspaceSymbolParams (Array SymbolInformation) handleWorkspaceSymbol
    | "textDocument/prepareCallHierarchy" =>
      handle CallHierarchyPrepareParams (Array CallHierarchyItem) handlePrepareCallHierarchy
    | "callHierarchy/incomingCalls" =>
      handle CallHierarchyIncomingCallsParams (Array CallHierarchyIncomingCall)
        handleCallHierarchyIncomingCalls
    | "callHierarchy/outgoingCalls" =>
      handle CallHierarchyOutgoingCallsParams (Array CallHierarchyOutgoingCall)
        handleCallHierarchyOutgoingCalls
    | "$/lean/prepareModuleHierarchy" =>
      handle LeanPrepareModuleHierarchyParams (Option LeanModule) handlePrepareModuleHierarchy
    | "$/lean/moduleHierarchy/imports" =>
      handle LeanModuleHierarchyImportsParams (Array LeanImport) handleModuleHierarchyImports
    | "$/lean/moduleHierarchy/importedBy" =>
      handle LeanModuleHierarchyImportedByParams (Array LeanImport) handleModuleHierarchyImportedBy
    | "textDocument/prepareRename" =>
      handle PrepareRenameParams (Option Range) handlePrepareRename
    | "textDocument/rename" =>
      handle RenameParams WorkspaceEdit handleRename
    | "$/lean/waitForILeans" =>
      let ⟨uri?, version?⟩ ← parseParams WaitForILeansParams params
      let handle : ServerM Unit := do
        try
          handleWaitForILeans id uri? version?
        catch e =>
          writeMessage {
            id
            code    := ErrorCode.internalError
            message := s!"Failed to process request {id}: {e}"
            : ResponseError Unit
          }
      -- After this watchdog took over the indexing, the request waits for the full scan.
      if (← ctx.index.maintainer.isIndexer) && !(← ctx.index.maintainerIdle.get).indexer then
        trackMaintainer
      let idle := (← ctx.index.maintainerIdle.get).idle
      if ← IO.hasFinished idle then
        handle
      else
        let _ ← ServerTask.IO.asTask <| ReaderT.run (r := ctx) (show ServerM Unit from do
          IO.wait idle
          handle)
    | _ =>
      forwardRequestToWorker id method params

  def handleNotification (method : String) (params : Json) : ServerM Unit := do
    let handle α [FromJson α] (handler : α → ServerM Unit) : ServerM Unit :=
      parseParams α params >>= handler
    match method with
    | "textDocument/didOpen" =>
      handle _ handleDidOpen
    | "textDocument/didChange" =>
      handle DidChangeTextDocumentParams handleDidChange
    | "textDocument/didClose" =>
      handle DidCloseTextDocumentParams handleDidClose
    | "textDocument/didSave" =>
      handle DidSaveTextDocumentParams handleDidSave
    | "workspace/didChangeWatchedFiles" =>
      handle DidChangeWatchedFilesParams handleDidChangeWatchedFiles
    | "$/cancelRequest" =>
      handle CancelParams handleCancelRequest
    | "$/lean/rpc/release" =>
      handle RpcReleaseParams (forwardNotification method)
    | "$/lean/rpc/keepAlive"  =>
      handle RpcKeepAliveParams (forwardNotification method)
    | _ =>
      pure ()

  /-- Forwards a client reply to the file worker that sent the request, if it is still current. -/
  def forwardReplyToWorker (globalID : RequestID) (mkReply : RequestID → JsonRpc.Message)
      : ServerM Unit := do
    let some translation ← (← read).serverRequestData.modifyGet (·.translateInboundResponse globalID)
      | return
    let some fw ← getFileWorker? translation.sourceUri
      | return
    -- A new worker for the same file reuses the request IDs of the old worker.
    if fw.id != translation.workerID then
      return
    tryWriteMessage translation.sourceUri (mkReply translation.localID)

  def handleResponse (id : RequestID) (result : Json) : ServerM Unit :=
    forwardReplyToWorker id fun localID => Response.mk localID result

  def handleResponseError
      (id      : RequestID)
      (code    : ErrorCode)
      (message : String)
      (data?   : Option Json)
      : ServerM Unit :=
    forwardReplyToWorker id fun localID => ResponseError.mk localID code message data?
end MessageHandling

section MainLoop
  def shutdown : ServerM Unit := do
    let fileWorkers ← (←read).fileWorkersRef.get
    for ⟨uri, _⟩ in fileWorkers do
      try terminateFileWorker uri catch _ => pure ()
    for ⟨_, fw⟩ in fileWorkers do
      -- TODO: Wait for process group to finish instead
      try let _ ← fw.killProcAndWait catch _ => pure ()

  inductive ServerEvent where
    | workerEvent (fw : FileWorker) (ev : WorkerEvent)
    | clientMsg (msg : JsonRpc.Message)
    | clientError (e : IO.Error)

  def runClientTask : ServerM (ServerTask ServerEvent) := do
    let st ← read
    let readMsgAction : IO ServerEvent := ReaderT.run (r := st) do
      /- Runs asynchronously. -/
      let msg ← readMessage
      pure <| ServerEvent.clientMsg msg
    let clientTask := (← ServerTask.IO.asTask readMsgAction).mapCheap fun
      | Except.ok ev   => ev
      | Except.error e => ServerEvent.clientError e
    return clientTask

  partial def mainLoop (clientTask : ServerTask ServerEvent) : ServerM Unit := do
    let st ← read
    let workers ← st.fileWorkersRef.get
    let mut workerTasks := #[]
    for (_, fw) in workers do
      let some commTask := fw.commTask?
        | continue
      if (← getWorkerState fw) matches WorkerState.crashed _ then
        continue
      workerTasks := workerTasks.push <| commTask.mapCheap (ServerEvent.workerEvent fw)

    let ev ← ServerTask.waitAny (workerTasks.toList ++ [clientTask]) (by simp)
    match ev with
    | ServerEvent.clientMsg msg =>
      match msg with
      | Message.request id "shutdown" _ =>
        shutdown
        writeMessage { id, result := Json.null : Response Json }
      | Message.request id method (some params) =>
        handleRequest id method (toJson params)
        mainLoop (←runClientTask)
      | Message.response id result =>
        handleResponse id result
        mainLoop (←runClientTask)
      | Message.responseError id code message data? =>
        handleResponseError id code message data?
        mainLoop (←runClientTask)
      | Message.notification method (some params) =>
        handleNotification method (toJson params)
        mainLoop (←runClientTask)
      | _ => throwServerError "Got invalid JSON-RPC message"
    | ServerEvent.clientError e => throw e
    | ServerEvent.workerEvent fw ev =>
      let doc := fw.doc
      let uri := doc.uri
      match ev with
      | WorkerEvent.ioError e =>
        throwServerError s!"IO error while processing events for {uri}: {e}"
      | WorkerEvent.crashed exitCode =>
        setWorkerState fw (.crashed exitCode)
        recordFinalizedVersion fw
        errorPendingRequests uri ErrorCode.workerCrashed (workerCrashedMessage uri exitCode)
        writeMessage <| mkFileProgressAtPosNotification doc 0 (kind := LeanFileProgressKind.fatalError)
        -- Only the rows of this worker: a new worker for the same file keeps its rows.
        deleteLiveRowsAfterExit fw
        mainLoop clientTask
      | WorkerEvent.terminated =>
        throwServerError
          "Internal server error: Got termination event for worker that should have been removed"
      | .importsChanged =>
        deleteLiveRowsAfterExit fw
        startFileWorker doc
        mainLoop clientTask
end MainLoop

def mkLeanServerCapabilities : ServerCapabilities := {
  textDocumentSync? := some {
    openClose         := true
    change            := TextDocumentSyncKind.incremental
    willSave          := false
    willSaveWaitUntil := false
    save?             := some { includeText := true }
  }
  -- refine
  completionProvider? := some {
    triggerCharacters? := some #["."]
    resolveProvider := true
  }
  hoverProvider := true
  declarationProvider := true
  definitionProvider := true
  typeDefinitionProvider := true
  referencesProvider := true
  callHierarchyProvider := true
  renameProvider? := some {
    prepareProvider := true
  }
  workspaceSymbolProvider := true
  documentHighlightProvider := true
  documentSymbolProvider := true
  foldingRangeProvider := true
  semanticTokensProvider? := some {
    legend := {
      tokenTypes     := SemanticTokenType.names
      tokenModifiers := SemanticTokenModifier.names
    }
    full  := true
    range := true
  }
  codeActionProvider? := some {
    resolveProvider? := true,
    codeActionKinds? := some #["quickfix", "refactor", "source.organizeImports"]
  }
  inlayHintProvider? := some {
    resolveProvider? := false
  }
  signatureHelpProvider? := some {
    triggerCharacters? := some #[" "]
  }
  colorProvider? := some {}
  documentFormattingProvider? := some {}
  experimental? := some {
    moduleHierarchyProvider? := some {}
    rpcProvider? := some {
      highlightMatchesProvider? := some {}
      rpcWireFormat? := some .v1
    }
  }
}

def initAndRunWatchdogAux : ServerM Unit := do
  let st ← read
  try
    discard $ st.hIn.readLspNotificationAs "initialized" InitializedParams
    writeMessage {
      id := RequestID.str "register_lean_watcher"
      method := "client/registerCapability"
      param := some {
        registrations := #[{
          id := "lean_watcher"
          method := "workspace/didChangeWatchedFiles"
          registerOptions := some <| toJson {
            watchers := #[
              { globPattern := "**/*.lean" }, { globPattern := "**/*.ilean" },
              { globPattern := "**/lean-index/core.db" }
            ]
            : DidChangeWatchedFilesRegistrationOptions
            }
        }]
        : RegistrationParams
      }
      : Request (Option RegistrationParams)
    }
    let ctx ← read
    discard <| ServerTask.IO.asTask <| ReaderT.run (r := ctx) answerPendingWaits
    let clientTask ← runClientTask
    mainLoop clientTask
  catch err =>
    shutdown
    throw err

  while true do
    let msg: JsonRpc.Message ←
      try
        st.hIn.readLspMessage
      catch _ =>
        /-
        NOTE(WN): It looks like instead of sending the `exit` notification,
        VS Code sometimes just closes the stream. In that case, pretend we got an `exit`.
        -/
        pure (Message.notification "exit" none)
    match msg with
    | .notification "exit" none =>
      break
    | .request id _ _ =>
      -- The LSP spec suggests that requests after 'shutdown' should be errored in this manner.
      writeMessage {
        id,
        code := .invalidRequest,
        message := "Request received after 'shutdown' request."
        : ResponseError Unit
      }
    | _ =>
      -- Ignore all other message types.
      continue

def findWorkerPath : IO System.FilePath := do
  let mut workerPath ← IO.appPath
  if let some path := (←IO.getEnv "LEAN_SYSROOT") then
    workerPath := System.FilePath.mk path / "bin" / "lean"
      |>.addExtension System.FilePath.exeExtension
  if let some path := (←IO.getEnv "LEAN_WORKER_PATH") then
    workerPath := System.FilePath.mk path
  return workerPath

/--
Reports the progress of the first build of the delta with `$/progress`, if the client supports it.
-/
def mkIndexProgressReporter (o : FS.Stream) (initParams : InitializeParams) :
    IO (Option ReferenceIndex.Progress → IO Unit) := do
  let isSupported := initParams.capabilities.window?.bind (·.workDoneProgress?) |>.getD false
  if !isSupported then
    return fun _ => pure ()
  let token : ProgressToken := "lean/referenceIndex"
  let isStarted ← Std.Mutex.new false
  return fun p? => do
    match p? with
    | some p =>
      let percentage := if p.total == 0 then 0 else p.done * 100 / p.total
      let message := s!"{p.done}/{p.total} modules"
      if !(← isStarted.atomically (getModify fun _ => true)) then
        o.writeLspRequest ⟨RequestID.str token, "window/workDoneProgress/create",
          Json.mkObj [("token", toJson token)]⟩
        let value : WorkDoneProgressBegin := {
          title := "Indexing references"
          message? := message
          percentage? := percentage
        }
        o.writeLspNotification {
          method := "$/progress"
          param := { token, value : ProgressParams WorkDoneProgressBegin }
        }
      else
        let value : WorkDoneProgressReport := { message? := message, percentage? := percentage }
        o.writeLspNotification {
          method := "$/progress"
          param := { token, value : ProgressParams WorkDoneProgressReport }
        }
    | none =>
      if ← isStarted.atomically get then
        o.writeLspNotification {
          method := "$/progress"
          param := { token, value := {} : ProgressParams WorkDoneProgressEnd }
        }

/-- Starts the reference index of this watchdog: its session, its maintainer and its reader. -/
def startReferenceIndex (o : FS.Stream) (initParams : InitializeParams) : IO IndexContext := do
  let session ← ReferenceIndex.IndexSession.start (← IO.currentDir) (← getBuildDir)
  let maintainer ← ReferenceIndex.Maintainer.start {
    session
    libDirs := (← Lean.searchPathRef.get).toArray
    log := fun msg => IO.eprintln msg
    onProgress := ← mkIndexProgressReporter o initParams
  }
  let liveDb ← SQLite.Connection.open session.live (create := false)
  liveDb.setBusyTimeout 10000
  let reader ← ReferenceIndex.ReferenceIndex.new maintainer.layers
  discard <| reader.startIdleTimer
  return {
    session, maintainer, liveDb, reader
    maintainerIdle := ← IO.mkRef {
      idle := ← maintainer.whenIdle
      indexer := ← maintainer.isIndexer
    }
    uris := ← Std.Mutex.new {}
    cancelTokens := ← Std.Mutex.new {}
    pendingWaits := ← Std.Mutex.new #[]
    finalizedVersions := ← Std.Mutex.new {}
    waitSignal := ← Std.Channel.new
  }

def runMessageLoggingTask (logData : LogData) : IO Unit := do
  let some ch := logData.chan?
    | return
  let _ ← ServerTask.IO.asTask do
    let logFile ← IO.FS.Handle.mk logData.cfg.logFile FS.Mode.append
    let mut pending : Std.HashMap RequestID Logging.MessageMethod := ∅
    repeat
      let msg := (← ch.recv).get
      let (direction, msg) :=
        match msg with
        | .deserialized direction msg =>
          (direction, msg)
        | .serialized direction msg =>
          let msg := Json.parse msg >>= fromJson? |>.toOption.get!
          (direction, msg)
      Logging.writeLogEntry logData.cfg pending logFile direction msg
      match msg with
      | .request id .. =>
        let msgMethod := Logging.messageMethod? msg |>.get!
        pending := pending.insert id msgMethod
      | .response id ..
      | .responseError id .. =>
        pending := pending.erase id
      | _ =>
        pure ()

def initAndRunWatchdog (args : List String) (i o : FS.Stream) : IO Unit := do
  let workerPath ← findWorkerPath
  let fileWorkersRef ← IO.mkRef ({} : Std.TreeMap DocumentUri FileWorker)
  let serverRequestData ← IO.mkRef {
    pendingServerRequests := Std.TreeMap.empty
    freshServerRequestID  := 0
  }
  let importData ← IO.mkRef ⟨Std.TreeMap.empty, Std.TreeMap.empty⟩
  let requestData ← RequestDataMutex.new
  let initRequest ← i.readLspRequestAs "initialize" InitializeParams
  o.writeLspResponse {
    id     := initRequest.id
    result := {
      capabilities := mkLeanServerCapabilities
      serverInfo?  := some {
        name     := "Lean 4 Server"
        version? := "0.3.0"
      }
      : InitializeResult
    }
  }
  let logCfg ← Logging.LogConfig.ofLspLogConfig <| initRequest.param.initializationOptions?.bind (·.logCfg?)
  let logChan? ←
    if logCfg.isEnabled then
      pure <| some <| ← Std.Channel.new (capacity := some 1024)
    else
      pure none
  let logData : LogData := {
    cfg := logCfg
    chan? := logChan?
  }
  runMessageLoggingTask logData
  let index ← startReferenceIndex o initRequest.param
  try ReaderT.run initAndRunWatchdogAux {
    hIn            := i
    hOut           := o
    logData
    args           := args
    fileWorkersRef := fileWorkersRef
    freshWorkerID  := ← IO.mkRef 0
    initParams     := initRequest.param
    index
    workerPath
    serverRequestData
    importData
    requestData
    : ServerContext
  } finally
    index.session.stop

def watchdogMain (args : List String) : IO UInt32 := do
  let i ← IO.getStdin
  let o ← IO.getStdout
  let e ← IO.getStderr
  try
    initAndRunWatchdog args i o
    IO.Process.forceExit 0 -- Terminate all tasks of this process
  catch err =>
    e.putStrLn s!"Watchdog error: {err}"
    IO.Process.forceExit 1 -- Terminate all tasks of this process
  finally
    IO.Process.forceExit (α := UInt32) 1

end Lean.Server.Watchdog
