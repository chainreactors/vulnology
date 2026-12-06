namespace SourceArithmetic

def checked (lower upper value : Int) : Option Int :=
  if value ≤ upper then some value else none

end SourceArithmetic
