import Vulnology.CWE.StreamFork

namespace CWE.StreamFork

/-- A single file part can have two identifiers with different approved
handling. Sharing the resource alone does not make either result incorrect. -/
def aliases : VirtualFileName Unit Bool Unit Unit Bool where
  reference := ⟨fun _ => True,fun _ _ => True,fun _ _ _ => True,fun _ _ => True,fun _ _ _ => False⟩
  directory _ _ := ()
  directlySpecifies _ _ n _ := n = true
  observed _ n h := h = some n
  acceptable _ n _ h := h = some n

theorem distinct_alias_handling :
    aliases.reference.resolves () true () ∧ aliases.reference.resolves () false () ∧
    aliases.observed () true (some true) ∧ aliases.observed () false (some false) ∧
    ¬ ImproperHandlingOfFileNamesThatIdentifyVirtualResources aliases () := by
  refine ⟨trivial,trivial,rfl,rfl,?_⟩
  rintro ⟨_,_,_,_,_,_,_,observed,wrong⟩
  exact wrong observed

end CWE.StreamFork
