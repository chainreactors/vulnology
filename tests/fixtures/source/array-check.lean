namespace SourceArray

def validate (extent : Nat) (index : Int) : Bool :=
  decide (0 ≤ index ∧ index < (extent : Int))

end SourceArray
