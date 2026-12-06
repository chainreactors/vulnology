import Vulnology.CWE.ObservableState
import Vulnology.CWE.ChanceComparison

namespace CWE.StatePrediction
open FiniteRandomness

/-- Each group has a state signal and the joint ticket weights for that group.
Groups with indistinguishable signals remain in the same conditional population. -/
structure Population (O V : Type) where
  groups : List (O × Law V)
  visibleBefore : O → Bool

variable {O V : Type} [DecidableEq O] [DecidableEq V]

def pooled (groups : List (O × Law V)) := groups.flatMap (fun g => g.2.tickets)

def chance (groups : List (O × Law V)) : Option Concentration :=
  let tickets := pooled groups
  if h : 0 < (tickets.map Prod.snd).sum then some ((Law.mk tickets h).concentration .minEntropy)
  else none

def Population.matching (t : Population O V) (o : O) := t.groups.filter (fun g => decide (g.1 = o))

def oneGuess : StatePrediction (Population O V) O Concentration where
  before t o := t.visibleBefore o = true
  baseline t := chance t.groups
  conditioned t o := chance (t.matching o)
  improves := Concentration.lessThan
  irrefl := Concentration.lessThan_irrefl

theorem Population.verdict (t : Population O V) (o : O) (bound : Concentration) :
    PredictableFromObservableState (.observed t) () oneGuess o (Concentration.lessThan bound) ↔
      t.visibleBefore o = true ∧ ∃ base ∈ chance t.groups, ∃ seen ∈ chance (t.matching o),
        Concentration.lessThan base seen ∧ Concentration.lessThan bound seen := by
  simp [PredictableFromObservableState, StatePrediction.attributed, oneGuess]

omit [DecidableEq O] in
/-- The baseline and the conditional law preserve raw joint weights across groups. -/
theorem pooled_mass (v : V) (groups : List (O × Law V)) :
    mass v (pooled groups) = (groups.map fun g => mass v g.2.tickets).sum := by
  have append (xs ys : List (V × Nat)) :
      mass v (xs ++ ys) = mass v xs + mass v ys := by
    induction xs with
    | nil => simp [mass]
    | cons a xs ih => cases a; simp [mass, ih, Nat.add_assoc]
  induction groups with
  | nil => simp [pooled, mass]
  | cons g gs ih => simp_all [pooled, append]

end CWE.StatePrediction
