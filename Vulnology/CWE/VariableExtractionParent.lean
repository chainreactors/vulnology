import Vulnology.CWE.VariableExtraction
import Vulnology.CWE.DynamicallyIdentifiedVariable

namespace CWE

theorem NameExtraction.to_914 {m : NameExtraction O N V} {o n v}
    {access : CodeResourceAccess V} {identifies : N → V → Prop}
    (bad : VariableExtractionError m o n v)
    (binds : m.externalOperand o n → m.assigned o n v → identifies n v)
    (denied : UnauthorizedAccess access.write v) :
    ImproperControlOfDynamicallyIdentifiedVariables access identifies v :=
  ⟨⟨n, binds bad.1 bad.2.1⟩, Or.inr denied⟩

namespace NameExtraction

/-- The name contract is unchecked even though this actor may write the variable. -/
def unchecked : NameExtraction Unit Unit Unit :=
  ⟨fun _ _ => True, fun _ _ _ => True, fun _ => False, fun _ _ => True, fun _ _ => True⟩

def permitted : CodeResourceAccess Unit :=
  let grant : AccessControl Unit := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
  ⟨grant, grant⟩

theorem authorized_assignment : VariableExtractionError unchecked () () () ∧
    ¬ ImproperControlOfDynamicallyIdentifiedVariables permitted (fun (_ _ : Unit) => True) () := by
  refine ⟨unguarded trivial trivial id, ?_⟩
  rintro ⟨_, ⟨_, denied, _⟩ | ⟨_, denied, _⟩⟩ <;> exact denied trivial

end NameExtraction
end CWE
