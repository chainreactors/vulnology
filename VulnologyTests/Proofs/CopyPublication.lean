import Vulnology.CWE.CopyPublication

namespace VulnologyTests.Proofs.CopyPublication

theorem case_689_aligned : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X}, PermissionRaceDuringCopy m w ↔ ∃ j, m.Exposed w j ∧ m.permissions.critical j.destination ∧ m.permissions.readOrModify w.action ∧ m.ConcurrentChange w j
) :=
Iff.rfl

theorem case_689_from_change : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X} {j : Job R A}, m.Exposed w j → m.permissions.critical j.destination → m.permissions.readOrModify w.action → m.ConcurrentChange w j → PermissionRaceDuringCopy m w
) :=
fun e c a r => ⟨_,e,c,a,r⟩

theorem case_689_one_job : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X} {j : Job R A}, m.Exposed w j → m.jobs w.job = some j ∧ m.permissions.assignment.target w.grant = j.destination ∧ m.permissions.assignment.UnintendedGrant w.grant w.observer w.action ∧ m.accessible w.before w.observer j.destination w.action
) :=
fun ⟨job, _, _, _, _, _, _, _, target, grant, access⟩ => ⟨job,target,grant,access⟩

theorem case_689_protected_from_start : (
open CWE CWE.CopyPublication in ∀ {R A : Type} {j : Job R A} {t : Nat}, j.restricted ≤ j.started → ¬ j.delayed t
) :=
CWE.CopyPublication.early_restriction

theorem case_689_on_completion : (
open CWE CWE.CopyPublication in DelayedAt 1 2 3 3
) :=
by decide

theorem case_689_already_finished : (
open CWE CWE.CopyPublication in ¬ DelayedAt 1 3 3 4
) :=
by decide

theorem case_689_empty_interval : (
open CWE CWE.CopyPublication in ¬ DelayedAt 2 2 2 3
) :=
by decide

theorem case_689_to_362 : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X}, PermissionRaceDuringCopy m w → ConcurrentExecutionRace m.race (m.initial w.job)
) :=
CWE.CopyPublication.to_362

theorem case_689_to_732 : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X}, PermissionRaceDuringCopy m w → IncorrectCriticalResourcePermissions m.permissions w.grant
) :=
CWE.CopyPublication.to_732

theorem case_689_insufficient_for_race : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X} {j : Job R A}, m.Exposed w j → (∀ j, m.jobs w.job = some j → ¬ m.ConcurrentChange w j) → m.Exposed w j ∧ ¬ PermissionRaceDuringCopy m w
) :=
fun e h => ⟨e, CWE.CopyPublication.no_change h⟩

theorem case_689_private_copy : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X}, (∀ j, m.jobs w.job = some j → m.outsideSphere j.owner w.observer → ¬ m.accessible w.before w.observer j.destination w.action) → ¬ PermissionRaceDuringCopy m w
) :=
CWE.CopyPublication.isolated

theorem case_689_early_policy : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X}, (∀ j, m.jobs w.job = some j → j.restricted ≤ j.started) → ¬ PermissionRaceDuringCopy m w
) :=
CWE.CopyPublication.secured_at_creation

theorem case_689_without_copy : (
open CWE CWE.CopyPublication in ∀ {K S E G R A X : Type} {m : Model K S E G R A X} {w : Window K S G A X}, ConcurrentExecutionRace m.race (m.initial w.job) → m.jobs w.job = none → ConcurrentExecutionRace m.race (m.initial w.job) ∧ ¬ PermissionRaceDuringCopy m w
) :=
CWE.CopyPublication.race_without_copy

end VulnologyTests.Proofs.CopyPublication
