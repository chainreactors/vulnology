namespace SourceFunctionBody

open CWE.Material

structure Extraction where
  format : String
  language : String
  source_sha256 : String
  function : String
  statement_count : Nat
  deriving Lean.FromJson

/-- `snippet1` is the complete output of the host-approved compiler frontend. -/
def extracted : Extraction := material% GroundedSource.snippet1

def statementCount : Nat := extracted.statement_count

end SourceFunctionBody
