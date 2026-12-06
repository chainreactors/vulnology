namespace SourceMultipleParent
def select (backslashes : Bool) (separator : CWE.ParentPathSyntax.Separator)
    (root : CWE.PathExamples.Location) (input : String) : Option CWE.PathExamples.Location :=
  some (CWE.PathExamples.resolve root (CWE.MultipleParentExamples.construct backslashes separator input))
end SourceMultipleParent
