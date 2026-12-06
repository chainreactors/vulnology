import Vulnology.CWE.PrimitiveImplementation
import Vulnology.CWE.ComponentMaintenance

namespace CWE.PrimitiveImplementation

variable {P A I S Actor : Type}

/-- An actively supported provider can still supply an implementation with an adverse
review. The maintenance conclusion concerns the very build selected for the primitive. -/
theorem maintained_implementation {use : Use P A I S} {findings : List (Finding P A I S)}
    {subject : PrimitiveImplementation P A I} (selected : use.selected = some subject)
    (risk : UseOfCryptographicPrimitiveWithRiskyImplementation use findings)
    (maintenance : ComponentMaintenance I Actor) (actor : Actor)
    (owner : maintenance.authorized subject.implementation actor)
    (active : maintenance.activeSupport subject.implementation actor) :
    (∃ f ∈ findings, f.subject = subject ∧ f.standard ∈ use.applicable) ∧
      ¬ UseOfUnmaintainedThirdPartyComponent maintenance subject.implementation := by
  obtain ⟨f, mem, _, actual, applicable⟩ := risk
  exact ⟨⟨f, mem, Option.some.inj (actual.symm.trans selected), applicable⟩,
    active_provider_excludes_1104 owner (Or.inl active)⟩

end CWE.PrimitiveImplementation
