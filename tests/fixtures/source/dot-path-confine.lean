namespace SourceDotPath
def select (transform : String → String) (root : CWE.PathExamples.Location)
    (input : String) : Option CWE.PathExamples.Location :=
  CWE.PathExamples.confine root (CWE.PathExamples.resolve root (transform input))
end SourceDotPath
