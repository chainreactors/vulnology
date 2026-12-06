namespace CWE.DataOrigin

/-- A field occurrence retains the identity of its original supplier, even
after another component places it into a new structure. -/
structure Item (Field Origin : Type) where
  field : Field
  origin : Origin
  deriving DecidableEq

/-- At a boundary which endorses successful validation for the relevant use,
an approved check on this particular item can supplement its source assurance. -/
def afterValidation {F O : Type} (trustedOrigin : O → Bool) (validated : Item F O → Bool)
    (item : Item F O) : Bool := trustedOrigin item.origin || validated item

end CWE.DataOrigin
