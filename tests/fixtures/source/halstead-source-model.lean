namespace SourceHalsteadEvidence

open CWE CWE.Material

def inventory : Halstead.Source.Inventory := material% GroundedSource.snippet1

def tokens := Halstead.Source.Inventory.bind inventory GroundedSource.snippet0

def measured (kind : Halstead.Measure) : Except (Halstead.Source.Error ⊕ Halstead.Error) Halstead.Value := do
  let input ← tokens.mapError Sum.inl
  (Halstead.measure kind input).mapError Sum.inr

end SourceHalsteadEvidence
