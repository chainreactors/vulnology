import Vulnology.CWE.DynamicallyIdentifiedVariable
import Vulnology.Mod.ResourceNames

namespace CWE.CodeResourceAccess

theorem variable_to_identifier {a : CodeResourceAccess R} {identifies : N → R → Prop} {r : R}
    {m : ResourceNaming O I N R} {o : O} (bad : ImproperControlOfDynamicallyIdentifiedVariables a identifies r)
    (scope : m.reference.inScope o) (operand : ∀ n, identifies n r → ∃ input, m.received o input ∧
      m.identifier o input n ∧ ResourceNaming.failedRestriction m.inputRestriction (o,input) (m.reference.supplied o n))
    (supplied : ∀ n, identifies n r → m.reference.supplied o n)
    (used : ∀ n, identifies n r → a.unrestricted r → m.reference.uses o n r)
    (outside : ∀ n, identifies n r → ∃ candidate, m.reference.resolves o n candidate ∧ ¬ m.reference.intended o candidate) :
    ImproperControlOfResourceIdentifiers m o := by
  obtain ⟨⟨n,selected⟩,access⟩ := bad
  obtain ⟨input,received,identifier,failure⟩ := operand n selected
  exact ⟨input,n,scope,received,identifier,failure,supplied n selected,⟨r,used n selected access⟩,outside n selected⟩

end CWE.CodeResourceAccess
