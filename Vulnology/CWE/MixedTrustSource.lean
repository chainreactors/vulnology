import Vulnology.CWE.MixedTrustStructure
import Vulnology.CWE.CardArchiveObservation

namespace CWE.MixedTrustSource
open CardArchive

def rule : Rule Review (List Item) where
  selection := id
  project _ o := .ok o.fields
  meaning := TrustBoundaryViolation trusted
  decidableMeaning := fun _ => inferInstance

end CWE.MixedTrustSource
