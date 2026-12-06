namespace SourcePathEquivalence
def select (name : String) : Option CWE.PathExamples.Location :=
  if CWE.PathEquivalenceExamples.spellingGate name
  then some (CWE.PathEquivalenceExamples.resolve name) else none
end SourcePathEquivalence
