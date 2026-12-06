namespace SourceWildcard
def select (enabled : Bool) (name : String) : Option (List Nat) :=
  DataTransform.transformThenValidate (CWE.WildcardExamples.expand enabled)
    CWE.WildcardExamples.allIntended name
end SourceWildcard
