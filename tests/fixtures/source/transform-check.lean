namespace SourceTransform

def select (transform : List Char → List Char) (valid : List Char → Prop)
    [DecidablePred valid] (input : List Char) : Option (List Char) :=
  let output := transform input
  if valid output then some output else none

end SourceTransform
