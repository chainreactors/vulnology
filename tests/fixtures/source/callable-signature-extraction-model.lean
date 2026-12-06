namespace SourceCallableSignature

open CWE.Material

structure Extraction where
  format : String
  language : String
  source_sha256 : String
  function : String
  parameter_count : Nat
  deriving Lean.FromJson

/-- `snippet1` is the fixed output of the host-approved compiler frontend. -/
def extracted : Extraction := material% GroundedSource.snippet1

def parameterCount : Nat := extracted.parameter_count

end SourceCallableSignature
