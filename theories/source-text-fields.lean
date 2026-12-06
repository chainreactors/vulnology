namespace SourceTextFields

def split (separator : Char → Bool) (chars : List Char) : List (List Char) := go chars [] []
where
  go : List Char → List Char → List (List Char) → List (List Char)
    | [], current, complete => (current.reverse :: complete).reverse
    | c :: rest, current, complete =>
        if separator c then go rest [] (current.reverse :: complete)
        else go rest (c :: current) complete

end SourceTextFields
