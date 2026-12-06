import Vulnology.Mod.AlgorithmNegotiation

namespace VulnologyTests.Proofs.AlgorithmNegotiation

theorem case_757_stronger_bilateral : (
open CWE CWE.AlgorithmNegotiation in weaker.finding
) :=
by decide

theorem case_757_equal_floor : (
open CWE CWE.AlgorithmNegotiation in ¬ ({weaker with order := .bothMeetFloor}).finding
) :=
by decide

theorem case_757_one_sided : (
open CWE CWE.AlgorithmNegotiation in ¬ ({weaker with offered := [.sha256]}).finding
) :=
by decide

theorem case_757_no_agreement : (
open CWE CWE.AlgorithmNegotiation in ¬ ({weaker with selected := none}).finding
) :=
by decide

theorem case_757_different_peers : (
open CWE CWE.AlgorithmNegotiation in ∀ {R P G A : Type} {m : Model R P G A} {r p g a}, ¬ SelectionOfLessSecureAlgorithmDuringNegotiation m r p p g a
) :=
fun bad => bad.1 rfl

theorem case_757_strict_alternative : (
open CWE CWE.AlgorithmNegotiation in ∀ {A : Type} {possible : A → Prop} {rank : A → A → Prop} {a}, SecurityComparison.StrongerAvailable possible rank a → ¬ Greatest possible rank a
) :=
fun bad => CWE.AlgorithmNegotiation.stronger_excludes_greatest bad

theorem case_757_total_order : (
open CWE CWE.AlgorithmNegotiation in ∀ {A : Type} {possible : A → Prop} {rank : A → A → Prop} {a}, possible a → (∀ x y, possible x → possible y → rank x y ∨ rank y x) → (SecurityComparison.StrongerAvailable possible rank a ↔ ¬ Greatest possible rank a)
) :=
fun selected order => CWE.AlgorithmNegotiation.stronger_iff_not_greatest selected order

theorem case_757_no_greatest : (
open CWE CWE.AlgorithmNegotiation in let e := {weaker with order := .separateFamilies}; ¬ e.finding ∧ ¬ Greatest (e.model.common () false true ()) (e.model.atLeast () ()) .sha256
) :=
CWE.AlgorithmNegotiation.no_global_order

theorem case_757_to_693 : (
open CWE CWE.AlgorithmNegotiation in ∀ {R P G A C : Type} {m : Model R P G A} {r p q g a} {controls : Protection R G C}, SelectionOfLessSecureAlgorithmDuringNegotiation m r p q g a → (m.protection r g → controls.required r g) → (∀ c, controls.definedFor c g → controls.applied c r → controls.sufficient c r g → Greatest (m.common r p q g) (m.atLeast r g) a) → ProtectionMechanismFailure controls r g
) :=
by intros R P G A C m r p q g a controls bad needed adequate; exact CWE.AlgorithmNegotiation.to_693 bad needed adequate

theorem case_757_without_693 : (
open CWE CWE.AlgorithmNegotiation in weaker.finding ∧ ¬ ProtectionMechanismFailure (Protection.single (fun _ : Unit => True) (fun _ => True) (fun _ => True)) () ()
) :=
CWE.AlgorithmNegotiation.alternate_protection

end VulnologyTests.Proofs.AlgorithmNegotiation
