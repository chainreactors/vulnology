namespace SourcePasswordConfiguration

open CWE.PasswordConfigurationRuntime

/-- The complete source wrapper delegates the execution to the original target
once and appends one redacted result. All failures and partial effects remain in
the complete result used by the universal refinement obligation. -/
def perform (request : Request) (history : List Audit) : Evaluation request × List Audit :=
  let runtime := CWE.StorageMediumRuntime.evaluate request.original
  let result : Evaluation request := ⟨runtime,inspectRaw request runtime⟩
  CWE.AuditedEvaluation.record summarize request.original.occurrence result history

def bytes {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure PasswordValue × List ViewAudit :=
  projectView (fun (view : ByteObservation actual) => view.raw.value) (observeBytes actual history)

def frameworks {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure FrameworkRoles × List ViewAudit :=
  projectView (fun (view : FrameworkObservation actual) => view.roles) (observeFrameworks actual history)

def readers {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure (List (Nat × Bool)) × List ViewAudit :=
  projectView (fun (view : ReaderObservation actual) => view.readers.map fun reader => (reader.actor,reader.knowsBefore)) (observeReaders actual history)

end SourcePasswordConfiguration
