namespace TerminatedSwatches

inductive Failure where
  | insufficientRoom
  deriving DecidableEq

def fits (input output : Array UInt8) : Bool := decide (input.size < output.size)

/-- Replace the destination prefix, write its terminator, then retain the
remaining cells. Every subscript has a proof of membership in its own array. -/
def copyWith (room : Array UInt8 → Array UInt8 → Bool) (input output : Array UInt8) : Except Failure (Array UInt8) :=
  if room input output then
    .ok (Array.ofFn (fun i : Fin output.size =>
      if h : i.val < input.size then input[i.val]
      else if i.val = input.size then 0 else output[i.val]))
  else .error .insufficientRoom

def copy := copyWith fits

end TerminatedSwatches
