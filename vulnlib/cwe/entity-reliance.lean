/-! Reliance concerns an actual use and an actual assumption made by that use.
The approved guarantee belongs to the entity, use and deployment context. A
missing guarantee is not inferred from a surprising observed value, nor does
merely using an entity establish reliance on every one of its properties. -/
namespace CWE

structure EntityReliance (Request : Type u) (Entity : Type v) (Usage : Type w)
    (Environment : Type x) (Outcome : Type y) (Property : Type z) where
  inScope : Request → Prop
  uses : Request → Entity → Usage → Environment → Outcome → Prop
  relies : Request → Entity → Usage → Environment → Outcome → Property → Prop
  guaranteed : Entity → Usage → Environment → Property → Prop

end CWE
