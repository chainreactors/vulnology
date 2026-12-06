namespace EditionIndex

inductive Section where | legend | appendix deriving DecidableEq, Repr

/-- Publication retains older entries. Reading an edition selects its most
recently published list of visible sections. -/
abbrev History := List (Nat × List Section)

def publish (history : History) (edition : Nat) (sections : List Section) : History :=
  (edition, sections) :: history

def read (history : History) (edition : Nat) : Option (List Section) :=
  history.lookup edition

def visible (history : History) (edition : Nat) (sectionName : Section) : Option Bool :=
  (read history edition).map (·.contains sectionName)

end EditionIndex
