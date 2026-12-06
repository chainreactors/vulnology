namespace CWE.ClassConstruction

inductive RegionKind where
  | staticBlock | field | method | constructor
  deriving DecidableEq

inductive Destination where
  | localInitializer (storage : Nat) | fieldInitializer (storage : Nat) | fieldWrite (storage : Nat)
  | discarded | returned
  deriving DecidableEq

structure Creation where
  site : Nat
  target : Nat
  destination : Destination
  deriving DecidableEq

/-- Complete inventory of direct constructions when one region is evaluated. -/
structure Region where
  kind : RegionKind
  creations : List Creation

end CWE.ClassConstruction
