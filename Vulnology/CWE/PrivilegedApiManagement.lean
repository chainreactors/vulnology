import Vulnology.CWE.PrivilegedApi
import Vulnology.CWE.AccessControl

namespace CWE.PrivilegedAPI

/-- For this call and actor, policy conditions the resulting capability on
conformance with each applicable clause. A discrepant live capability then
supplies the downstream privilege-management witness. -/
theorem to_management {u : Use P O C} {m : PrivilegeManagement A G K} {actor : A} {cap : K}
    (bad : IncorrectUseOfPrivilegedAPIs u) (inside : m.inScope actor)
    (effective : m.sphere m.actual actor cap)
    (policy : m.sphere m.expected actor cap → ∀ origin clause outcome,
      (u.caller.behavior clause).specified () () () → u.caller.required () () () origin clause →
      (u.caller.behavior clause).performs () () () outcome →
      (u.caller.behavior clause).conforms () () () outcome) :
    ImproperPrivilegeManagement m actor := by
  apply excessPrivilege_implies_improperPrivilegeManagement inside effective
  intro approved
  apply (SpecifiedBehavior.conforming_required_behaviors_exclude_violation _ bad.2)
  intro origin clause _ _ outcome
  exact policy approved origin clause outcome

namespace Examples

def unmet (name : String) := observed ["read"] ["publish"] true .platform [(name,false)]
def unchanged : PrivilegeManagement Unit Unit Unit :=
  ⟨.check,fun _ => True,fun _ _ => False,fun _ _ => False,fun rights a c => rights a c⟩

theorem no_change (name : String) : IncorrectUseOfPrivilegedAPIs (unmet name) ∧
    ¬ ImproperPrivilegeManagement unchanged () := by
  refine ⟨(observed_iff ..).mpr ?_, correctPrivilegeResult_excludes_improperPrivilegeManagement rfl ()⟩
  exact ⟨⟨"publish",by decide,by decide⟩,rfl,(name,false),by simp,rfl⟩

end Examples
end CWE.PrivilegedAPI
