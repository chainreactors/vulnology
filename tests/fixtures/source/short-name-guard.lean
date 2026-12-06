namespace SourceShortName
def select (name : String) : Option Nat :=
  DataTransform.transformThenValidate CWE.ShortNameExamples.resolve CWE.ShortNameExamples.intended name
end SourceShortName
