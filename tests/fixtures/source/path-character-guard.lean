namespace SourcePathCharacter
def select (mode : CWE.PathCharacterExamples.Mode) (raw : String) : Option CWE.PathExamples.Location :=
  DataTransform.transformThenValidate (CWE.PathCharacterExamples.resolve mode)
    CWE.PathCharacterExamples.intended raw
end SourcePathCharacter
