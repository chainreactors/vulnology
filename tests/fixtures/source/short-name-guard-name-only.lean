namespace SourceShortName
def select (name : String) : Option Nat :=
  if CWE.ShortNameExamples.spellingGate name
  then some (CWE.ShortNameExamples.resolve name) else none
end SourceShortName
