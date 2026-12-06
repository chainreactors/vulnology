namespace CWE.Encapsulation

/-- Each identity denotes a particular internal detail. A public operation may
leave its implementation entirely hidden. -/
inductive Detail (Data Method : Type) where
  | representation (id : Data)
  | implementation (id : Method)
  deriving DecidableEq

structure Boundary (Data Method Client : Type) where
  mustHide : Detail Data Method → Client → Prop
  exposed : Detail Data Method → Client → Prop

end CWE.Encapsulation

namespace CWE

open Encapsulation

def InsufficientEncapsulation {Data Method Client : Type} (boundary : Boundary Data Method Client) : Prop :=
  ∃ detail client, boundary.mustHide detail client ∧ boundary.exposed detail client

end CWE
