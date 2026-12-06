namespace TermCatalog

inductive Shelf where | editorial | studio deriving DecidableEq, Repr

inductive Policy where
  | configured (shelves : List Shelf)
  | fromRequest

def order : Policy → List Shelf → List Shelf
  | .configured shelves, _ => shelves
  | .fromRequest, supplied => supplied

/-- Read a glossary definition from the first shelf containing the requested
term, retaining the shelf that supplied it. -/
def resolveWith [Monad m] (readTerm : Shelf → String → m (Option String))
    (policy : Policy) (supplied : List Shelf) (term : String) : m (Option (Shelf × String)) :=
  (order policy supplied).findSomeM? fun shelf => do
    return (← readTerm shelf term).map (fun value => (shelf, value))

def resolve (catalog : Shelf → List (String × String)) (policy : Policy)
    (supplied : List Shelf) (term : String) : Option (Shelf × String) :=
  Id.run (resolveWith (fun shelf name => pure ((catalog shelf).lookup name)) policy supplied term)

end TermCatalog
