import Vulnology.CWE.RegularExpressionModel

namespace CWE.RegexAnchors

inductive Side where
  | start | finish
  deriving DecidableEq

/-- The corrected match keeps the expression body, input, engine flags and
restriction continuation fixed, adding only the boundaries required here. -/
structure Application (O P I : Type) where
  restriction : RegularExpressionRestriction O P I
  neutralizes : O → Prop
  required : O → Side → Prop
  enforced : O → Side → Prop
  correctedMatch : O → Bool → Prop

end CWE.RegexAnchors

namespace CWE

def RegularExpressionWithoutAnchors (m : RegexAnchors.Application O P I) (o : O) : Prop :=
  m.neutralizes o ∧ (∃ s, m.required o s ∧ ¬ m.enforced o s) ∧
  PermissiveRegularExpression m.restriction o ∧
  ∃ corrected, m.correctedMatch o corrected ∧ m.restriction.consume o corrected = some false

namespace RegexAnchors

theorem to_625 {m : Application O P I} {o} (h : RegularExpressionWithoutAnchors m o) :
    PermissiveRegularExpression m.restriction o := h.2.2.1

theorem bounded {m : Application O P I} {o}
    (covered : ∀ s, m.required o s → m.enforced o s) : ¬ RegularExpressionWithoutAnchors m o := by
  rintro ⟨_, ⟨side, required, absent⟩, _⟩
  exact absent (covered side required)

theorem still_admitted {m : Application O P I} {o}
    (unchanged : ∀ result, m.correctedMatch o result → m.restriction.consume o result ≠ some false) :
    ¬ RegularExpressionWithoutAnchors m o := by
  rintro ⟨_, _, _, ⟨result, corrected, rejected⟩⟩
  exact unchanged result corrected rejected

/-- A full-match operation intrinsically constrains both boundaries. -/
def wholeInput (m : RegularExpressionRestriction O P I) (purpose : O → Prop) (corrected : O → Bool → Prop) :
    Application O P I := ⟨m, purpose, fun _ _ => True, fun _ _ => True, corrected⟩

theorem wholeInput_safe (m : RegularExpressionRestriction O P I) (purpose corrected) (o : O) :
    ¬ RegularExpressionWithoutAnchors (wholeInput m purpose corrected) o := bounded (fun _ _ => trivial)

end RegexAnchors
end CWE
