import Vulnology.Mod.ThrownCleanup

namespace VulnologyTests.Proofs.ThrownCleanup

theorem case_460_to_459 : (
open CWE CWE.ThrownCleanup in ∀ {S E R T V : Type} {m : Model S E R T V} {s e r t}, ImproperCleanupOnThrownException m s e r t → ∀ h : ResourceHistory R T, h.supporting r → (∃ u, h.before u t ∧ h.used r u) → h.remains r t → IncompleteCleanup (m.cleanup h s e) r t
) :=
fun bad h supporting used remains => CWE.ThrownCleanup.to_459 bad h supporting used remains

theorem case_460_to_755 : (
open CWE CWE.ThrownCleanup in ∀ {S E R T V : Type} {m : Model S E R T V} {s e r t}, ImproperCleanupOnThrownException m s e r t → m.exceptions.unusual s e → ImproperExceptionalConditionHandling (m.handling r t) s
) :=
fun bad unusual => CWE.ThrownCleanup.to_755 bad unusual

theorem case_460_without_459 : (
open CWE CWE.ThrownCleanup in ordinaryFault.violation ∧ ¬ IncompleteCleanup (ordinaryFault.model.cleanup persistent () ()) () 1
) :=
CWE.ThrownCleanup.persistent_field

theorem case_460_without_755 : (
open CWE CWE.ThrownCleanup in ordinaryFault.violation ∧ ¬ ImproperExceptionalConditionHandling (ordinaryFault.model.handling () 1) ()
) :=
CWE.ThrownCleanup.routine_exception

theorem case_460_decision : (
open CWE CWE.ThrownCleanup in ∀ o : Observation, o.violation ↔ o.thrown ∧ o.required.any (fun v => o.afterBoundary.any (v != ·)) = true
) :=
CWE.ThrownCleanup.Observation.violation_iff

theorem case_460_unobserved : (
open CWE CWE.ThrownCleanup in ∀ o : Observation, o.afterBoundary = none → ¬ o.violation
) :=
CWE.ThrownCleanup.missing_sample

end VulnologyTests.Proofs.ThrownCleanup
