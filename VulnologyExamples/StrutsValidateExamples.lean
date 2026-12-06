import Vulnology.CWE.StrutsValidateContract

namespace CWE.Struts.ValidateExamples

def bean : BeanInheritance Nat := ⟨2,some 2,[2,1,0],[1]⟩
def missing : ValidateDefinition Nat Nat := ⟨bean,7,none⟩
def overload : ValidateDefinition Nat Nat := ⟨bean,7,some [8]⟩
def proper : ValidateDefinition Nat Nat := ⟨bean,7,some [7]⟩

theorem inherited_only : StrutsIncompleteValidateMethod missing := by
  simp [StrutsIncompleteValidateMethod,ValidateDefinition.inScope,BeanInheritance.validBase,ValidateDefinition.incomplete,missing,bean]
theorem other_signature : StrutsIncompleteValidateMethod overload := by
  simp [StrutsIncompleteValidateMethod,ValidateDefinition.inScope,BeanInheritance.validBase,ValidateDefinition.incomplete,overload,bean]
theorem delegated : ¬ StrutsIncompleteValidateMethod proper :=
  delegating_validate (m := proper) rfl (by decide)
theorem no_duty : ¬ ImproperFollowingOfSpecificationByCaller (missing.contract (fun _ => False)) () :=
  fun h => ((ValidateDefinition.required_iff ..).mp h).2.elim (fun _ absent => absent)

end CWE.Struts.ValidateExamples
