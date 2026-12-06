import Vulnology.CWE.PrivilegedApiManagement

namespace VulnologyTests.Proofs.PrivilegedApiManagement

theorem case_648_to_269 : (
open CWE CWE.PrivilegedAPI in ∀ {P O C A G K : Type} {u : Use P O C} {m : PrivilegeManagement A G K} {a : A} {k : K}, IncorrectUseOfPrivilegedAPIs u → m.inScope a → m.sphere m.actual a k → (m.sphere m.expected a k → ∀ origin clause outcome, (u.caller.behavior clause).specified () () () → u.caller.required () () () origin clause → (u.caller.behavior clause).performs () () () outcome → (u.caller.behavior clause).conforms () () () outcome) → ImproperPrivilegeManagement m a
) :=
@CWE.PrivilegedAPI.to_management

theorem case_648_unchanged_sphere : (
open CWE CWE.PrivilegedAPI in ∀ name, IncorrectUseOfPrivilegedAPIs (CWE.PrivilegedAPI.Examples.unmet name) ∧ ¬ ImproperPrivilegeManagement CWE.PrivilegedAPI.Examples.unchanged ()
) :=
CWE.PrivilegedAPI.Examples.no_change

end VulnologyTests.Proofs.PrivilegedApiManagement
