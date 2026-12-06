import Vulnology.CWE.VariableExtractionParent

namespace VulnologyTests.Proofs.VariableExtractionParent

theorem case_621_to_914 : (
open CWE in ∀ {O N V : Type} {m : NameExtraction O N V} {o n v}, ∀ {access : CodeResourceAccess V} {identifies : N → V → Prop}, VariableExtractionError m o n v → (m.externalOperand o n → m.assigned o n v → identifies n v) → UnauthorizedAccess access.write v → ImproperControlOfDynamicallyIdentifiedVariables access identifies v
) :=
@CWE.NameExtraction.to_914

theorem case_621_authorized_assignment : (
open CWE CWE.NameExtraction in VariableExtractionError unchecked () () () ∧ ¬ ImproperControlOfDynamicallyIdentifiedVariables permitted (fun (_ _ : Unit) => True) ()
) :=
CWE.NameExtraction.authorized_assignment

end VulnologyTests.Proofs.VariableExtractionParent
