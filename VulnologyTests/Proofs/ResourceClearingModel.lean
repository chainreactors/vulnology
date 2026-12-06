import Vulnology.CWE.ResourceClearingModel

namespace VulnologyTests.Proofs.ResourceClearingModel

theorem case_244_to_226_refinement : (
open CWE in ∀ {Occurrence Resource Artifact Information : Type}
  {r : HeapReallocation Occurrence Resource Artifact Information}
  {c : ResourceClearing Occurrence Resource Artifact Information} {call : Occurrence},
  (∀ (original : Artifact) (information : Information),
      r.content.SensitiveAt call original information →
        r.heap original →
          r.invokesRealloc call original →
            ∃ boundary residual,
              r.resource original = c.resource residual ∧
                c.content.SensitiveAt boundary residual information ∧
                  c.releasedForReuse boundary residual ∧ c.mustRemove boundary residual information) →
    SensitiveHeapBufferReallocation r call → ∃ boundary, SensitiveInformationNotClearedBeforeReuse c boundary
) :=
@CWE.movingReallocationResidual_implies_226

end VulnologyTests.Proofs.ResourceClearingModel
