namespace SourceNestingEvidence

open CWE.Material

structure Region where
  site : Nat
  parent : Option Nat
  adds_level : Bool
  deriving Lean.FromJson

structure Extraction where
  format : String
  language : String
  source_sha256 : String
  function : String
  regions : List Region
  deriving Lean.FromJson

def extracted : Extraction := material% GroundedSource.snippet1

def regions : List (CWE.LexicalNesting.Region Nat) :=
  extracted.regions.map fun region => ⟨region.site, region.parent, region.adds_level⟩

end SourceNestingEvidence
