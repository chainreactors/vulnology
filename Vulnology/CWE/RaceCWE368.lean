import Vulnology.Theories.TransitionSystem

namespace CWE

/-- beginSwitch and pending describe actual non-atomic switching actions.
crossesBoundary is an independently approved security-domain relation.
attackerEffect denotes modification/misrepresentation of behavior during the
same switch occurrence; a completed exploit is not a prerequisite. -/
structure SecurityContextSwitch (Machine Event Switch Context : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Switch → Prop
  crossesBoundary : Context → Context → Prop
  beginSwitch : Machine → Event → Machine → Switch → Context → Context → Prop
  pending : Machine → Switch → Context → Context → Prop
  attackerEffect : Machine → Event → Machine → Switch → Context → Context → Prop

/-- CWE-368: a feasible attacker effect in a non-atomic context switch across
an independently established security boundary. The switch occurrence, source
and target contexts stay bound throughout the witness. -/
def ContextSwitchRace {Machine Event Switch Context : Type}
    (p : SecurityContextSwitch Machine Event Switch Context) (initial : Machine) : Prop :=
  ∃ events before beginEvent started between exposed attack after occurrence source target,
    TransitionSystem.Runs p.step initial events before ∧ p.step before beginEvent started ∧
    p.inScope occurrence ∧ p.crossesBoundary source target ∧
    p.beginSwitch before beginEvent started occurrence source target ∧
    p.pending started occurrence source target ∧
    TransitionSystem.Runs p.step started between exposed ∧
    p.pending exposed occurrence source target ∧ p.step exposed attack after ∧
    p.attackerEffect exposed attack after occurrence source target

theorem no_attacker_effect_excludes_contextSwitchRace {Machine Event Switch Context : Type}
    {p : SecurityContextSwitch Machine Event Switch Context} {initial : Machine}
    (protectedWindow : ∀ state event after occurrence source target,
      p.pending state occurrence source target → p.crossesBoundary source target →
      p.step state event after → ¬ p.attackerEffect state event after occurrence source target) :
    ¬ ContextSwitchRace p initial := by
  rintro ⟨_, _, _, _, _, exposed, attack, after, occurrence, source, target,
    _, _, _, boundary, _, _, _, pending, move, effect⟩
  exact protectedWindow exposed attack after occurrence source target pending boundary move effect

end CWE
