namespace SourceParentPath
def select (backslashes : Bool) (root : CWE.PathExamples.Location) (input : String) : Option CWE.PathExamples.Location :=
  if CWE.PathExamples.beneath root (CWE.PathExamples.resolve root input)
  then some (CWE.PathExamples.resolve root (CWE.ParentPathExamples.prepare backslashes input)) else none
end SourceParentPath
