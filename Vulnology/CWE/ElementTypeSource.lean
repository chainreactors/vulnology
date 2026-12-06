import Vulnology.Theories.Material
import Vulnology.CWE.ElementTypeDistinction
import Vulnology.CWE.FolioRouteObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ElementTypeSource
open FolioRoute

structure Review extends FolioRoute.Review where
  catalogueRequiresNumber : Option Bool
  deriving Lean.FromJson

structure Evidence where
  observation : DistinctionObservation Bool Bool
  requiresNumber : Bool
  protectedCatalogue : Bool

def Evidence.insecure (e : Evidence) (indexed : Bool) : Prop :=
  e.protectedCatalogue = true ∧ e.requiresNumber = true ∧ e.observation.actual = false ∧ indexed = true

instance (e : Evidence) : DecidablePred e.insecure := fun _ => by unfold Evidence.insecure; infer_instance

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a.toReview
    let required ← CheckedInput.require .unknownTypePolicy a.catalogueRequiresNumber
    let relevant ← CheckedInput.require .unknownConsequence a.protectedCatalogue
    return ⟨⟨o.number, some o.actual.assumedType, o.actual.catalogued, o.typedControl.catalogued⟩, required, relevant⟩
  meaning e := InsufficientTypeDistinction e.observation [false,true] e.insecure
  decideMeaning _ := inferInstance

end CWE.ElementTypeSource
