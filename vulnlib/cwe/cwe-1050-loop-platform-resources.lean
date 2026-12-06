namespace CWE.LoopPlatform

inductive Part where | body | condition
  deriving DecidableEq

/-- A control element can have several possible operations. The platform
semantics supplies actual call edges and primitive resource consumers. -/
structure Program (Loop Element Operation Resource : Type) where
  contains : Loop → Part → Element → Prop
  starts : Element → Operation → Prop
  calls : Operation → Operation → Prop
  consumes : Operation → Resource → Prop

abbrev Reaches (calls : O → O → Prop) (start stop : O) :=
  start = stop ∨ Relation.TransGen calls start stop

end CWE.LoopPlatform

namespace CWE

/-- A control element in the body or condition directly consumes a platform
resource, or reaches a consumer through one or more calls. -/
def ExcessivePlatformResourceConsumptionWithinLoop (p : LoopPlatform.Program L E O R) : Prop :=
  ∃ loop part element start stop resource, p.contains loop part element ∧
    p.starts element start ∧ LoopPlatform.Reaches p.calls start stop ∧ p.consumes stop resource

end CWE
