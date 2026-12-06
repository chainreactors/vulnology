namespace SourceArithmetic

def checked (lower upper value : Int) : Option Int :=
  if lower ≤ value ∧ value ≤ upper then some value else none

end SourceArithmetic
