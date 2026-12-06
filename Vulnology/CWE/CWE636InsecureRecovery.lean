import Vulnology.CWE.ExceptionalCondition

namespace CWE

/-- The design choices and feasible recovery states refer to the same failure
and environment. Security comparisons can depend on the affected operation. -/
structure RecoveryDesign (Site Fault State : Type) extends ExceptionalConditions Site Fault where
  specified : Site → Fault → Prop
  available : Site → Fault → State → Prop
  permits : Site → Fault → State → Prop
  atLeastAsSecure : Site → Fault → State → State → Prop

namespace RecoveryDesign

def selectable (m : RecoveryDesign S F R) (s : S) (e : F) (r : R) : Prop :=
  m.available s e r ∧ m.permits s e r

def better (m : RecoveryDesign S F R) (s : S) (e : F) (a b : R) : Prop :=
  m.atLeastAsSecure s e a b ∧ ¬ m.atLeastAsSecure s e b a

def excludedAlternative (m : RecoveryDesign S F R) (s : S) (e : F) (chosen : R) : Prop :=
  ∃ other, m.available s e other ∧ ¬ m.permits s e other ∧ m.better s e other chosen

end RecoveryDesign

/-- A known design forces a weaker response. At least one design choice is
feasible. Each feasible permitted choice forecloses a strictly safer available
response; an isolated poor implementation choice does not establish this. -/
def NotFailingSecurelyAt (m : RecoveryDesign S F R) (s : S) (e : F) : Prop :=
  m.inScope s ∧ m.reached s ∧ m.holds s e ∧ m.specified s e ∧
    (∃ r, m.selectable s e r) ∧
    ∀ r, m.selectable s e r → m.excludedAlternative s e r

def NotFailingSecurely (m : RecoveryDesign S F R) (s : S) : Prop :=
  ∃ e, NotFailingSecurelyAt m s e

theorem single_required_recovery {m : RecoveryDesign S F R} {s e r}
    (scope : m.inScope s) (reached : m.reached s) (failed : m.holds s e)
    (specified : m.specified s e) (choice : m.selectable s e r)
    (only : ∀ x, m.selectable s e x → x = r) :
    NotFailingSecurelyAt m s e ↔ m.excludedAlternative s e r := by
  constructor
  · intro bad
    exact bad.2.2.2.2.2 r choice
  · intro better
    exact ⟨scope, reached, failed, specified, ⟨r, choice⟩, fun x hx => only x hx ▸ better⟩

end CWE
