namespace SourcePathCharacter
def select (mode : CWE.PathCharacterExamples.Mode) (raw : String) : Option CWE.PathExamples.Location :=
  if CWE.PathEquivalenceExamples.intended (CWE.PathEquivalenceExamples.resolve raw)
  then some (CWE.PathCharacterExamples.resolve mode raw) else none
end SourcePathCharacter
