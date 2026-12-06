import Vulnology.Mod.StructuralHandling

/-! Agreement concerns two or more distinct actual structural occurrences.
Identity is source occurrence identity, not an application name. The approved
mustAgree relation fixes complete participating sets and their context; it must
not invent errors by cherry-picking or reordering unrelated evidence. -/
namespace CWE

structure StructuralConsistency (Input : Type u) (Wire : Type v) (Meaning : Type w) (Element : Type z) where
  observed : HandlingObservation Input Wire Meaning (List Element)
  structural : Input → Element → Prop
  identity : Element → Nat
  mustAgree : Input → List Element → Prop
  consistent : Input → List Element → Prop

abbrev StructuralConsistency.Inconsistent
    (m : StructuralConsistency Input Wire Meaning Element) (input : Input) (elements : List Element) : Prop :=
  ∃ participants : List Element,
    (∀ element ∈ participants, element ∈ elements ∧ m.structural input element) ∧
    (participants.map m.identity).Nodup ∧ 2 ≤ participants.length ∧
      m.mustAgree input participants ∧ ¬ m.consistent input participants

def StructuralConsistency.structuralHandling (m : StructuralConsistency Input Wire Meaning Element) :
    StructuralHandling Input Wire Meaning Element where
  observed := m.observed
  related := fun input elements => ∃ element ∈ elements, m.structural input element

end CWE
