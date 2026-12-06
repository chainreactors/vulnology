namespace CWE

/-- The edition fixes the product's component and binary inventory. A debug
binary can be present in a development edition or as an unused dependency. -/
structure ProductBinaries (Component Binary : Type) where
  includesComponent : Component → Prop
  aspnet : Component → Prop
  contains : Component → Binary → Prop
  debugBuild : Binary → Prop

def AspNetComponentContainsDebugBinary {C B : Type} (p : ProductBinaries C B) : Prop :=
  ∃ c b, p.includesComponent c ∧ p.aspnet c ∧ p.contains c b ∧ p.debugBuild b

end CWE
