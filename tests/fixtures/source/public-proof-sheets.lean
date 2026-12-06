namespace PublicProofSheets

/-- Two publicly invented paper proofs. Every mark is a public Boolean.
The printer can differentiate editions on the front, in the instructions,
in a fixed reference table, or on an insert held with a reader's card. -/
inductive Layout where | identical | front | instructions | reference | insert
  deriving DecidableEq

structure Sheet where
  face : Bool
  instructions : Bool
  reference : Bool
  insert : Bool

def printSheet (layout : Layout) (edition : Bool) : Sheet :=
  ⟨decide (layout = .front) && edition,decide (layout = .instructions) && edition,
   decide (layout = .reference) && edition,decide (layout = .insert) && edition⟩

def visible (sheet : Sheet) (instructions reference card : Bool) : List Bool :=
  [sheet.face] ++ (if instructions then [sheet.instructions] else []) ++
    (if reference then [sheet.reference] else []) ++ (if card then [sheet.insert] else [])

def sameView (layout : Layout) (instructions reference card : Bool) :=
  visible (printSheet layout false) instructions reference card == visible (printSheet layout true) instructions reference card

end PublicProofSheets
