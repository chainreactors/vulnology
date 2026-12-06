namespace SourceInputList

def allow (entries : List Nat) (key : Nat) : Option Bool :=
  some (decide (key ∈ entries))

end SourceInputList
