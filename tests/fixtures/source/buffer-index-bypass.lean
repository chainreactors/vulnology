namespace SourceBuffer

def index (extent : Nat) (offset : Int) : Option Int :=
  if 0 ≤ offset ∧ offset ≤ (extent : Int) then some offset else none

end SourceBuffer
