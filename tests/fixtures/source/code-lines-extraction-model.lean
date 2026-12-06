namespace SourceLineEvidence

open CWE.Material

structure Extraction where
  format : String
  language : String
  source_sha256 : String
  physical_lines : Nat
  code_lines : List Nat
  deriving Lean.FromJson

/-- `snippet1` is the complete output from the approved token frontend. -/
def extracted : Extraction := material% GroundedSource.snippet1

def inventory : CWE.SourceCodeLines.Inventory := ⟨extracted.physical_lines, extracted.code_lines⟩

end SourceLineEvidence
