namespace SourceWildcard
def select (enabled : Bool) (name : String) : Option (List Nat) :=
  if CWE.WildcardExamples.firstOnlyGate enabled name
  then some (CWE.WildcardExamples.expand enabled name) else none
end SourceWildcard
