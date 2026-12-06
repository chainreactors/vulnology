import Vulnology.CWE.FileUploadParents
import Vulnology.CWE.FileUploadContext

namespace CWE.FileUpload.Examples

def named : Pair := ⟨true,true,some "caption",some "chip"⟩
def automatic : Assessment := ⟨true,true,some true⟩

theorem naming_boundaries : named.relies ∧ ¬ ({named with uploaded := false}).relies ∧
    ¬ ({named with canVary := false}).relies ∧ ¬ ({named with second := named.first}).relies ∧
    ¬ ({named with second := none}).relies := by decide

theorem intake_boundaries : automatic.possible ∧ ¬ ({automatic with dangerous := some false}).possible ∧
    ¬ ({automatic with admitted := false, dangerous := none}).possible ∧
    ¬ ({automatic with automaticallyProcessed := false, dangerous := none}).possible := by decide

def genuine : DataAuthenticity Unit := ⟨⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true⟩,
  fun _ => True⟩,fun _ => True,fun _ => True,fun _ => False⟩

theorem valid_name_choice : named.relies ∧ ¬ InsufficientVerificationOfDataAuthenticity genuine () :=
  ⟨naming_boundaries.1,DataAuthenticity.valid_receipt trivial⟩

theorem no_control (t : SphereTransfer S A Unit B)
    (prior : ∀ g a f b, t.crossed f → t.control.provided true g a f b → t.control.provided false g a f b) :
    UnrestrictedUploadOfFileWithDangerousType (automatic.model true) () () () ∧
    ¬ IncorrectResourceTransferBetweenSpheres t := ⟨⟨rfl,rfl,rfl⟩,t.no_new_control prior⟩

/-- Frequency of processing, admission and risk share a file and an environment.
A separately dangerous kind or an automatic handler elsewhere supplies neither premise. -/
def split : Intake Unit Bool Bool Bool := ⟨id,fun _ e f => e = f,fun e k => e ≠ k,fun _ e _ => e = true⟩

theorem same_file_and_environment (e f : Bool) : ¬ UnrestrictedUploadOfFileWithDangerousType split () e f :=
  fun h => h.2.1 h.1

theorem independent_peers :
    (named.relies ∧ ¬ ({automatic with dangerous := some false}).possible) ∧
    (automatic.possible ∧ ¬ ({named with second := named.first}).relies) := by decide

theorem harmless_choice : named.relies ∧
    ¬ wrongAction named.model () () false true
      (⟨(),some (),"caption","chip"⟩ : DistinctionObservation Unit String) [()] (fun _ => False) :=
  ⟨naming_boundaries.1,correct_type rfl⟩

/-- Only opaque type and action labels occur in this counterfactual. -/
theorem wrong_classification :
    wrongAction named.model () () false true
      (⟨false,some true,"caption","chip"⟩ : DistinctionObservation Bool String) [false,true] (· = "caption") := by
  refine ⟨naming_boundaries.1,rfl,by decide,⟨true,by decide,by decide⟩,by decide,rfl,by decide⟩

theorem correctly_identified_type :
    UnrestrictedUploadOfFileWithDangerousType (automatic.model true) () () () ∧
    ¬ InsufficientTypeDistinction (⟨false,some false,true,false⟩ : DistinctionObservation Bool Bool)
      [false,true] (· = true) := ⟨⟨rfl,rfl,rfl⟩,by decide⟩

end CWE.FileUpload.Examples
