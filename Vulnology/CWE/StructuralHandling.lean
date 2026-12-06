import Vulnology.CWE.HandlingObservation

/-! Complex-structure handling is a processing obligation. The source definition
also covers well-formed complex inputs processed incorrectly; malformed syntax
is not silently added as a premise or inferred from a taxonomy parent. -/
namespace CWE

structure StructuralHandling (Input : Type u) (Wire : Type v) (Meaning : Type w) (Element : Type z) where
  observed : HandlingObservation Input Wire Meaning (List Element)
  related : Input → List Element → Prop

def StructuralHandling.syntaxHandling (m : StructuralHandling Input Wire Meaning Element)
    (wellFormed : Input → Wire → Prop) : SyntaxHandling Input Wire Meaning where
  flow := m.observed.flow
  received := m.observed.received
  intended := m.observed.intended
  wellFormed := wellFormed

end CWE
