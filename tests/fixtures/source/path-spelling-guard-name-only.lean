namespace SourcePathSpelling
def select (backslashes : Bool) (name : String) : Option CWE.PathExamples.Location :=
  if CWE.PathEquivalenceExamples.spellingGate name
  then some (CWE.PathSpellingExamples.resolve backslashes name) else none
end SourcePathSpelling
