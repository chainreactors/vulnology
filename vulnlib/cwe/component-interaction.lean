namespace CWE

/-- Correctness of each entity in isolation and correctness of an integrated
behavior are separate, independently supplied contracts. `produces` records
behavior introduced by this integration, not an unrelated component defect. -/
structure ComponentInteraction (Context : Type u) (Entity : Type v) (Behavior : Type w) where
  inScope : Context → Prop
  integrates : Context → Entity → Entity → Prop
  independentlyCorrect : Context → Entity → Prop
  produces : Context → Entity → Entity → Behavior → Prop
  correct : Context → Entity → Entity → Behavior → Prop

/-- Inputs may also represent protocol steps. `actsOnPerception` is causal
evidence that A selects this behavior using its interpretation as B's state.
It cannot be populated from an interpretation difference or a log alone. -/
structure InterpretingInteraction (Context : Type u) (Entity : Type v)
    (Behavior : Type w) (Input : Type x) (State : Type y)
    extends ComponentInteraction Context Entity Behavior where
  interprets : Context → Entity → Input → State → Prop
  actsOnPerception : Context → Entity → Entity → Input → State → State → Behavior → Prop

end CWE
