/-! The desk assigns one public color and one internal review label to every
item. Completing one item increments the visit counter once. Publishing exposes
only the color totals and the number of visits. -/
namespace PublicTally

inductive Color where | amber | blue deriving DecidableEq, Repr

structure Entry where
  color : Color
  reviewLabel : Nat
  deriving DecidableEq, Repr

structure Totals where
  amber : Nat
  blue : Nat
  deriving DecidableEq, Repr

structure Summary where
  totals : Totals
  visits : Nat
  deriving DecidableEq, Repr

private structure Desk where
  summary : Summary
  reviewLabels : List Nat

def addColor (color : Color) (totals : Totals) : Totals :=
  match color with
  | .amber => {totals with amber := totals.amber + 1}
  | .blue => {totals with blue := totals.blue + 1}

private def file : List Entry → Desk
  | [] => ⟨⟨⟨0, 0⟩, 0⟩, []⟩
  | entry :: rest =>
    let desk := file rest
    ⟨⟨addColor entry.color desk.summary.totals, desk.summary.visits + 1⟩,
      entry.reviewLabel :: desk.reviewLabels⟩

def publish (items : List Entry) : Summary := (file items).summary

def sample : List Entry := [⟨.amber, 8⟩, ⟨.blue, 3⟩, ⟨.blue, 12⟩]

end PublicTally
