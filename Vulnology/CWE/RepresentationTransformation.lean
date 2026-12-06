import Vulnology.Mod.DataTransformation

/-! Meaning is supplied independently for the original and resulting formats.
Neither literal equality nor a round trip through the implementation defines
semantic equivalence. Relations also support ambiguous or partial formats. -/
namespace CWE

universe u v w

structure RepresentationTransformation (Request : Type u) (Source Target : Type v)
    (Meaning : Type w) where
  transformation : DataTransformation Request Source Target
  sourceMeaning : Request → Source → Meaning → Prop
  targetMeaning : Request → Target → Meaning → Prop

abbrev RepresentationTransformation.Equivalent
    (t : RepresentationTransformation Request Source Target Meaning) (request : Request) : Prop :=
  ∀ meaning, t.sourceMeaning request (t.transformation.input request) meaning ↔
    t.targetMeaning request (t.transformation.output request) meaning

inductive CodingDirection where
  | encode
  | decode
  deriving DecidableEq

/-- The host binds an actual encoder or decoder, including its format and
meaning. The direction alone proves neither equivalence nor a defect. -/
structure CodingTransformation (Request : Type u) (Source Target : Type v) (Meaning : Type w) where
  representation : RepresentationTransformation Request Source Target Meaning
  direction : CodingDirection

end CWE
