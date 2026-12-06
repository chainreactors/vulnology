import Vulnology.Theories.Material
import Vulnology.CWE.ExtraneousDataAcceptance
import Vulnology.CWE.CardArchiveObservation

namespace CWE.ExtraneousDataSource
open CardArchive

structure Review extends CardArchive.Review where
  primaryParameter : Option String
  catalogueTrusted : Option Bool
  deriving Lean.FromJson

def rule : Rule Review (DataProcessing Nat (String × Bool)) where
  selection := Review.toReview
  project a o := do
    let primary ← CheckedInput.require .unknownPrimary a.primaryParameter
    let key ← CheckedInput.require .unknownPrimary (o.parameters.lookup primary)
    let trustedUse ← CheckedInput.require .unknownCatalogueUse a.catalogueTrusted
    return ⟨o.fields.filter (·.field == key), o.fields.filter (·.field != key), o.indexed,
      if trustedUse then o.indexed else []⟩
  meaning := AcceptanceOfExtraneousUntrustedData trusted
  decidableMeaning := fun _ => inferInstance

end CWE.ExtraneousDataSource
