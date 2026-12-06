namespace CWE

/-- One component and its actual supplier for a fixed product use.
A requested or advertised component may never be incorporated. -/
structure ComponentInclusion (Supplier Component : Type) where
  supplier : Supplier
  component : Component
  included : Prop

end CWE
