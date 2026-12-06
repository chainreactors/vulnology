import Vulnology.CWE.DynamicVariableIdentifier

namespace VulnologyTests.Proofs.DynamicVariableIdentifier

theorem case_914_to_99 : (
open CWE in ∀ {O I N R : Type} {a : CodeResourceAccess R} {identifies : N → R → Prop} {r : R} {m : ResourceNaming O I N R} {o : O} (bad : ImproperControlOfDynamicallyIdentifiedVariables a identifies r) (scope : m.reference.inScope o) (operand : ∀ n, identifies n r → ∃ input, m.received o input ∧ m.identifier o input n ∧ ResourceNaming.failedRestriction m.inputRestriction (o,input) (m.reference.supplied o n)) (supplied : ∀ n, identifies n r → m.reference.supplied o n) (used : ∀ n, identifies n r → a.unrestricted r → m.reference.uses o n r) (outside : ∀ n, identifies n r → ∃ candidate, m.reference.resolves o n candidate ∧ ¬ m.reference.intended o candidate), ImproperControlOfResourceIdentifiers m o
) :=
fun bad scope operand supplied used outside => CWE.CodeResourceAccess.variable_to_identifier bad scope operand supplied used outside

end VulnologyTests.Proofs.DynamicVariableIdentifier
