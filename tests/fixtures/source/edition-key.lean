namespace EditionKey

/-- Readers identify an edition by its catalogue number. The rendering cache
also carries a revision used to refresh the displayed contents. -/
structure Entry where
  catalogue : UInt64
  revision : UInt64

instance readerEquality : BEq Entry where
  beq a b := a.catalogue == b.catalogue

def revisionHash : Hashable Entry where
  hash a := a.revision

def catalogueHash : Hashable Entry where
  hash a := a.catalogue

end EditionKey
