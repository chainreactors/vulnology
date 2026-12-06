namespace PalettePrefix

inductive Failure where
  | shortTarget
  deriving DecidableEq

structure Span (capacity : Nat) where
  count : Nat
  fits : count ≤ capacity

def sourceSize (source : Array UInt8) := source.size

def cells (target : Array UInt8) (span : Span target.size) : Array UInt8 :=
  Array.ofFn fun i : Fin span.count => target[i.val]'(Nat.lt_of_lt_of_le i.isLt span.fits)

def select [Monad m] (source target : Array UInt8) (read : Span target.size → m (Array UInt8)) :
    m (Except Failure (Array UInt8)) :=
  if fits : sourceSize source ≤ target.size then do
    let value ← read ⟨sourceSize source, fits⟩
    return .ok value
  else pure (.error .shortTarget)

def readPrefix (source target : Array UInt8) : Except Failure (Array UInt8) :=
  Id.run (select source target (fun span => pure (cells target span)))

def observed (source target : Array UInt8) : Except Failure (Array UInt8) × List (Span target.size) :=
  ObservedCall.run (cells target) (fun read => select source target read)

end PalettePrefix
