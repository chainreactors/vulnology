import Vulnology.CWE.PasswordConfigurationBytes

/-! Private source-facing values retain the exact view's typed error and full
audit. Model construction continues to require its admitted proof-carrying
view; serializable values are not substituted for that evidence. -/
namespace CWE.PasswordConfigurationRuntime

def projectView {Value Output} (project : Value → Output)
    (observed : Except Failure Value × List ViewAudit) : Except Failure Output × List ViewAudit :=
  (observed.1.map project,observed.2)

def bytesResponse {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure PasswordValue × List ViewAudit :=
  projectView (fun (view : ByteObservation actual) => view.raw.value) (observeBytes actual history)

def frameworksResponse {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure FrameworkRoles × List ViewAudit :=
  projectView (fun (view : FrameworkObservation actual) => view.roles) (observeFrameworks actual history)

def readersResponse {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure (List (Nat × Bool)) × List ViewAudit :=
  projectView (fun (view : ReaderObservation actual) => view.readers.map fun reader => (reader.actor,reader.knowsBefore)) (observeReaders actual history)

theorem projectView_preserves_typed_error {Value Output} (project : Value → Output)
    (reason : Failure) (history : List ViewAudit) :
    projectView project ((.error reason : Except Failure Value),history) = (.error reason,history) := rfl

theorem projectView_preserves_complete_audit {Value Output} (project : Value → Output)
    (observed : Except Failure Value × List ViewAudit) :
    (projectView project observed).2 = observed.2 := rfl

end CWE.PasswordConfigurationRuntime
