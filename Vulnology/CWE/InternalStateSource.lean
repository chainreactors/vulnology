import Vulnology.Theories.Material
import Vulnology.CWE.InternalStateDistinction
import Vulnology.CWE.FolioRouteObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.InternalStateSource
open FolioRoute

structure Review extends FolioRoute.Review where
  catalogueRequiresBatch : Option Bool
  deriving Lean.FromJson

structure Evidence where
  observation : DistinctionObservation Bool Bool
  requiresBatch : Bool
  protectedCatalogue : Bool

def Evidence.incorrect (e : Evidence) (batch indexed : Bool) : Prop :=
  e.requiresBatch = true ∧ batch = false ∧ indexed = true

def Evidence.relevant (e : Evidence) (indexed : Bool) : Prop := e.protectedCatalogue = true ∧ indexed = true

instance (e : Evidence) (b : Bool) : DecidablePred (e.incorrect b) :=
  fun _ => by unfold Evidence.incorrect; infer_instance
instance (e : Evidence) : DecidablePred e.relevant := fun _ => by unfold Evidence.relevant; infer_instance

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a.toReview
    let required ← CheckedInput.require .unknownStatePolicy a.catalogueRequiresBatch
    let relevant ← CheckedInput.require .unknownConsequence a.protectedCatalogue
    return ⟨⟨o.actual.active, some o.actual.assumedState, o.actual.catalogued, o.stateControl.catalogued⟩,
      required, relevant⟩
  meaning e := IncompleteInternalStateDistinction e.observation e.incorrect e.relevant
  decideMeaning _ := inferInstance

end CWE.InternalStateSource
