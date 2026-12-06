namespace SourceParentPath
def select (backslashes : Bool) (root : CWE.PathExamples.Location) (input : String) : Option CWE.PathExamples.Location :=
  CWE.PathExamples.confine root (CWE.PathExamples.resolve root (CWE.ParentPathExamples.prepare backslashes input))
end SourceParentPath
