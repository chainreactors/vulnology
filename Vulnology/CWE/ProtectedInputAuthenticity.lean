import Vulnology.CWE.ProtectedInputIntegrity
import Vulnology.CWE.DataAuthenticity

namespace CWE.ProtectedInput

theorem to_authenticity {C R : Type} {u : Use C} {m : DataAuthenticity R} {r : R}
    (bad : RelianceOnConcealedInputWithoutIntegrity u) (applies : m.verification.Applies r)
    (missing : (¬ ∃ c ∈ u.controls, u.detectsModification c) → m.verification.site.check r = none)
    (accepted : m.accepts r) (invalid : ¬ m.valid r) (contrast : m.rejectedWithAdequateVerification r) :
    InsufficientVerificationOfDataAuthenticity m r := by
  refine ⟨applies,?_,accepted,invalid,contrast⟩
  rw [InputValidation.Correct,missing bad.2.2.2.2]
  exact Decision.absent_not_correct _

namespace Examples

def concealed : Use Unit := ⟨True,True,True,[.encrypted],fun _ => True,[],fun _ => True⟩
def genuine : DataAuthenticity Unit :=
  ⟨⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => none⟩,fun _ => True⟩,
   fun _ => True,fun _ => True,fun _ => False⟩

theorem genuine_receipt : RelianceOnConcealedInputWithoutIntegrity concealed ∧
    ¬ InsufficientVerificationOfDataAuthenticity genuine () := by
  refine ⟨?_,DataAuthenticity.valid_receipt trivial⟩
  simp [RelianceOnConcealedInputWithoutIntegrity,concealed]

end Examples
end CWE.ProtectedInput
