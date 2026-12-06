import Vulnology.Theories.Material

namespace CWE.BufferSource

/-- An intended buffer, including its allocation lifetime. A larger enclosing
allocation is a different intended buffer even when physical addresses overlap. -/
structure Identity where
  buffer : String
  lifetime : Nat
  deriving DecidableEq, Lean.FromJson

structure Pointer where
  buffer : Identity
  offset : Int
  deriving DecidableEq, Lean.FromJson

inductive Mismatch where
  | differentBuffer | differentLifetime
  deriving DecidableEq

def sameBuffer (expected actual : Identity) : Except Mismatch Unit := do
  if expected.buffer != actual.buffer then throw .differentBuffer
  if expected.lifetime != actual.lifetime then throw .differentLifetime

end CWE.BufferSource
