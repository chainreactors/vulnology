import Vulnology.CWE.ClassConstructionRegion

namespace CWE

/-- A construction belongs to the region that evaluates it. The same target
class may be instantiated at several sites or in several regions. -/
structure ClassConstruction (Region Site Class : Type) where
  staticBlock : Region → Prop
  creates : Region → Site → Class → Prop

def CreationOfClassInstanceWithinStaticCodeBlock (m : ClassConstruction Region Site Class) (block : Region) : Prop :=
  m.staticBlock block ∧ ∃ site target, m.creates block site target

namespace ClassConstruction

def Region.model (r : Region) : ClassConstruction Unit Nat Nat where
  staticBlock _ := r.kind = .staticBlock
  creates _ site target := ∃ creation ∈ r.creations, creation.site = site ∧ creation.target = target

theorem region_iff (r : Region) : CreationOfClassInstanceWithinStaticCodeBlock r.model () ↔
    r.kind = .staticBlock ∧ r.creations ≠ [] := by
  constructor
  · rintro ⟨kind, _, _, c, member, _, _⟩
    exact ⟨kind, fun empty => by rw [empty] at member; cases member⟩
  · rintro ⟨kind, nonempty⟩
    obtain ⟨c, member⟩ := List.exists_mem_of_ne_nil r.creations nonempty
    exact ⟨kind, c.site, c.target, c, member, rfl, rfl⟩

def Region.hasDeclarationInitializer (r : Region) : Prop :=
  r.kind = .staticBlock ∧ ∃ c ∈ r.creations, ∃ storage,
    c.destination = .localInitializer storage ∨ c.destination = .fieldInitializer storage

def Destination.isInitializer : Destination → Bool
  | .localInitializer _ | .fieldInitializer _ => true
  | .fieldWrite _ | .discarded | .returned => false

theorem Destination.isInitializer_iff (d : Destination) : d.isInitializer = true ↔
    ∃ storage, d = .localInitializer storage ∨ d = .fieldInitializer storage := by
  cases d <;> simp [isInitializer]

theorem of_initializer {r : Region} (initialized : r.hasDeclarationInitializer) :
    CreationOfClassInstanceWithinStaticCodeBlock r.model () := by
  obtain ⟨block, c, member, _⟩ := initialized
  exact ⟨block, c.site, c.target, c, member, rfl, rfl⟩

end ClassConstruction
end CWE
