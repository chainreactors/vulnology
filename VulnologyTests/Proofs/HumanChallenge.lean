import Vulnology.CWE.HumanChallenge

namespace VulnologyTests.Proofs.HumanChallenge

theorem case_804_alternatives : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} (m : Use S C A V) (s : S), GuessableCaptcha m s ↔ ∃ c a n, m.Established s c a .guessing n ∨ m.Established s c a .recognition n
) :=
CWE.HumanChallenge.alternatives

theorem case_804_scoped : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a method n}, m.Established s c a method n ↔ m.applied s = some c ∧ m.separatesHuman s c ∧ m.nonHuman a ∧ n ≤ m.budget s c ∧ (m.capability s c a).shortfall (method,n)
) :=
Iff.rfl

theorem case_804_guessing : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a n}, m.Established s c a .guessing n → GuessableCaptcha m s
) :=
fun h => ⟨_, _, _, _, h⟩

theorem case_804_recognition : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a n}, m.Established s c a .recognition n → GuessableCaptcha m s
) :=
fun h => ⟨_, _, _, _, h⟩

theorem case_804_no_application : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s}, m.applied s = none → ¬ GuessableCaptcha m s
) :=
CWE.HumanChallenge.absent

theorem case_804_wrong_challenge : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a method n}, m.applied s ≠ some c → ¬ m.Established s c a method n
) :=
fun absent h => absent h.1

theorem case_804_human_only : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a method n}, ¬ m.nonHuman a → ¬ m.Established s c a method n
) :=
fun human h => human h.2.2.1

theorem case_804_over_budget : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a method n}, m.budget s c < n → ¬ m.Established s c a method n
) :=
fun outside h => Nat.not_le_of_gt outside h.2.2.2.1

theorem case_804_within_limit : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s}, (∀ c a method n, m.applied s = some c → m.nonHuman a → n ≤ m.budget s c → ¬ (m.capability s c a).shortfall (method,n)) → ¬ GuessableCaptcha m s
) :=
CWE.HumanChallenge.within_limit

theorem case_804_to_863 : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s c a method n}, m.Established s c a method n → ∀ z : Authorization (S × A), z.Applies (s,a) → (m.nonHuman a → ¬ z.access.intended (s,a)) → z.check (s,a) = some true → IncorrectAuthorization z (s,a)
) :=
CWE.HumanChallenge.to_863

theorem case_804_without_863 : (
open CWE CWE.HumanChallenge in ∀ {S C A V : Type} {m : Use S C A V} {s}, GuessableCaptcha m s → ∀ (z : Authorization (S × A)) (a : A), z.CheckCorrect (s,a) → GuessableCaptcha m s ∧ ¬ IncorrectAuthorization z (s,a)
) :=
CWE.HumanChallenge.without_863

theorem case_804_to_1390 : (
open CWE CWE.HumanChallenge in ∀ {S C A V I E : Type} {m : Use S C A V} {s c a method n}, m.Established s c a method n → ∀ auth : Authentication (S × A) I E, auth.Applies (s,a) → auth.check (s,a) = some true → (m.nonHuman a → ¬ auth.Proven (s,a)) → WeakAuthentication auth (s,a)
) :=
CWE.HumanChallenge.to_1390

theorem case_804_without_1390 : (
open CWE CWE.HumanChallenge in ∀ {S C A V I E : Type} {m : Use S C A V} {s}, GuessableCaptcha m s → ∀ (auth : Authentication (S × A) I E) (a : A), auth.CheckSufficient (s,a) → GuessableCaptcha m s ∧ ¬ WeakAuthentication auth (s,a)
) :=
CWE.HumanChallenge.without_1390

end VulnologyTests.Proofs.HumanChallenge
