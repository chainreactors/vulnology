namespace SourcePathEquivalence
def select (name : String) : Option CWE.PathExamples.Location :=
  DataTransform.transformThenValidate CWE.PathEquivalenceExamples.resolve CWE.PathEquivalenceExamples.intended name
end SourcePathEquivalence
