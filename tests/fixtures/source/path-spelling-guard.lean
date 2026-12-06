namespace SourcePathSpelling
def select (backslashes : Bool) (name : String) : Option CWE.PathExamples.Location :=
  DataTransform.transformThenValidate (CWE.PathSpellingExamples.resolve backslashes)
    CWE.PathSpellingExamples.intended name
end SourcePathSpelling
