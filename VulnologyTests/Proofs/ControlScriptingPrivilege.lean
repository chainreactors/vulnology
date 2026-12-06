import Vulnology.CWE.ControlScriptingPrivilege

namespace VulnologyTests.Proofs.ControlScriptingPrivilege

theorem case_623_to_267 : (
open CWE CWE.ControlScripting in ∀ {R C I A P K : Type} {m : Designations R C I} {r c}, UnsafeActiveXControlMarkedSafeForScripting m r c → ∀ {p : PrivilegeDefinition A P K} {actor : A} {privilege : P} {capability : K}, p.inScope actor → p.properRecipient actor privilege → (∀ t, m.applies r c t → m.markedSafeForScripting r c t → p.allows actor (p.With actor privilege) capability) → ¬ p.allows actor (p.background actor) capability → ¬ p.intended actor (p.With actor privilege) capability → ¬ p.safe actor capability → UnsafePrivilegeDefinition p actor
) :=
CWE.ControlScripting.to_267

theorem case_623_sound_host : (
open CWE CWE.ControlScripting in ∀ {A P K : Type} (p : PrivilegeDefinition A P K) (actor : A), p.Sound → UnsafeActiveXControlMarkedSafeForScripting marked.model () () ∧ ¬ UnsafePrivilegeDefinition p actor
) :=
CWE.ControlScripting.independent_sound_policy

end VulnologyTests.Proofs.ControlScriptingPrivilege
