namespace SourceMultipleParent
def select (backslashes : Bool) (separator : CWE.ParentPathSyntax.Separator)
    (root : CWE.PathExamples.Location) (input : String) : Option CWE.PathExamples.Location :=
  CWE.ParentPathExamples.select backslashes root (CWE.MultipleParentExamples.eraseOne separator input)
end SourceMultipleParent
