import Vulnology.Theories.SecurityComparison
import Vulnology.CWE.ProtectionMechanism

namespace CWE.AlgorithmNegotiation

structure Model (Run Peer Goal Algorithm : Type) where
  protection : Run → Goal → Prop
  negotiated : Run → Peer → Peer → Goal → Algorithm → Prop
  supports : Run → Peer → Goal → Algorithm → Prop
  atLeast : Run → Goal → Algorithm → Algorithm → Prop

abbrev Model.common (m : Model R P G A) (r : R) (p q : P) (g : G) (a : A) : Prop :=
  m.supports r p g a ∧ m.supports r q g a

def Greatest (possible : A → Prop) (atLeast : A → A → Prop) (selected : A) : Prop :=
  ∀ a, possible a → atLeast selected a

theorem stronger_excludes_greatest {possible : A → Prop} {rank : A → A → Prop} {a}
    (h : SecurityComparison.StrongerAvailable possible rank a) : ¬ Greatest possible rank a := by
  obtain ⟨b,available,_,strict⟩ := h
  exact fun greatest => strict (greatest b available)

theorem stronger_iff_not_greatest {possible : A → Prop} {rank : A → A → Prop} {a}
    (selected : possible a) (total : ∀ x y, possible x → possible y → rank x y ∨ rank y x) :
    SecurityComparison.StrongerAvailable possible rank a ↔ ¬ Greatest possible rank a := by
  classical
  refine ⟨stronger_excludes_greatest,?_⟩
  intro lacks
  apply Classical.byContradiction
  intro maximal
  apply lacks
  intro b available
  apply Classical.byContradiction
  intro missing
  exact maximal ⟨b,available,(total a b selected available).resolve_left missing,missing⟩

end CWE.AlgorithmNegotiation
namespace CWE

/-- Identify the jointly selected protection algorithm. A positive comparison
requires a strictly stronger alternative supported by both of these peers. -/
def SelectionOfLessSecureAlgorithmDuringNegotiation (m : AlgorithmNegotiation.Model R P G A)
    (r : R) (p q : P) (g : G) (a : A) : Prop :=
  p ≠ q ∧ m.protection r g ∧ m.negotiated r p q g a ∧ m.common r p q g a ∧
    SecurityComparison.StrongerAvailable (m.common r p q g) (m.atLeast r g) a

namespace AlgorithmNegotiation

theorem to_693 {m : Model R P G A} {r p q g a} {controls : Protection R G C}
    (bad : SelectionOfLessSecureAlgorithmDuringNegotiation m r p q g a)
    (required : m.protection r g → controls.required r g)
    (adequate : ∀ c, controls.definedFor c g → controls.applied c r → controls.sufficient c r g →
      Greatest (m.common r p q g) (m.atLeast r g) a) : ProtectionMechanismFailure controls r g := by
  refine ⟨required bad.2.1,?_⟩
  rintro ⟨c,defined,used,good⟩
  exact stronger_excludes_greatest bad.2.2.2.2 (adequate c defined used good)

end AlgorithmNegotiation
end CWE
