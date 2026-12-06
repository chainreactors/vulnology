import Vulnology.CWE.ResourceLifetime

/-! Original typing and later access concern one allocation/initialization
lifetime instance, not an address or a pointer's asserted generation. Actual
target resolution supplies that identity. Compatibility is approved for this
operation/context; type inequality is neither its definition nor a premise. -/
namespace CWE

inductive TypedResourceOriginKind where
  | allocation | initialization
  deriving DecidableEq

structure TypedResource (Resource : Type u) (Moment : Type v) (TypeTag : Type w) (Access : Type x) where
  history : ResourceHistory Resource Moment
  origin : Resource → Moment → TypedResourceOriginKind → TypeTag → Prop
  accesses : Access → Resource → Moment → TypeTag → Prop
  compatible : Resource → Moment → TypeTag → Access → TypeTag → Prop

/-- A pointer cast is a separate actual event. The later access must use the
very result of this cast, resolve its same lifetime target and access a field.
The original target's non-structure classification is independently approved;
a void pointer to an actual structure is not a non-structure target. -/
structure StructurePointerAccess
    (Resource : Type u) (Moment : Type v) (TypeTag : Type w) (Access : Type x)
    (Cast : Type y) (Pointer : Type z) (Field : Type a) where
  resource : TypedResource Resource Moment TypeTag Access
  casts : Cast → Resource → Moment → Pointer → TypeTag → TypeTag → Prop
  accessPointer : Access → Pointer → Prop
  field : Access → Field → Prop
  structureType : TypeTag → Prop
  nonstructureType : TypeTag → Prop

end CWE
