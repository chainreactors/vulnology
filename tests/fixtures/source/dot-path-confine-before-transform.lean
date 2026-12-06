namespace SourceDotPath
def select (transform : String → String) (root : CWE.PathExamples.Location)
    (input : String) : Option CWE.PathExamples.Location :=
  if CWE.PathExamples.beneath root (CWE.PathExamples.resolve root input)
  then some (CWE.PathExamples.resolve root (transform input)) else none
end SourceDotPath
