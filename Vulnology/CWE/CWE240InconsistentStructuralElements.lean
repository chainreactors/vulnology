import Vulnology.Mod.StructuralHandling
import Vulnology.CWE.StructuralConsistency

/-! CWE-240, Class. Actual distinct structural elements violate a required
consistency relation, and the same processing result deviates from intent. -/
namespace CWE

abbrev ImproperInconsistentStructuralElementHandling
    (m : StructuralConsistency Input Wire Meaning Element) (input : Input) : Prop :=
  m.observed.Failure m.Inconsistent input

theorem inconsistentStructuralElementHandling_implies_improperStructuralElementHandling
    {m : StructuralConsistency Input Wire Meaning Element} {input}
    (h : ImproperInconsistentStructuralElementHandling m input) :
    ImproperStructuralElementHandling m.structuralHandling input := by
  rcases h with ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
    ⟨participants, actual, _, two, _, _⟩, changed⟩
  cases participants with
  | nil => simp at two
  | cons first rest =>
    rcases actual first (by simp) with ⟨member, structural⟩
    exact ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
      ⟨first, member, structural⟩, changed⟩

theorem inconsistentStructuralElementHandling_implies_improperSyntacticStructureHandling
    {m : StructuralConsistency Input Wire Meaning Element} {input}
    (h : ImproperInconsistentStructuralElementHandling m input) :
    ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Inconsistent) input :=
  handlingObservationFailure_implies_improperSyntacticStructureHandling h

theorem inconsistentStructuralElementHandling_with_safety_binding_implies_improperNeutralization
    {m : StructuralConsistency Input Wire Meaning Element} {input}
    (h : ImproperInconsistentStructuralElementHandling m input)
    (binding : ∀ outcome, m.observed.flow.SafeResult input outcome → m.observed.intended input outcome) :
    ImproperNeutralization m.observed.flow input := by
  rcases h with ⟨scope, _, wire, outcome, _, produced, interpreted, _, _, changed⟩
  exact ⟨scope, wire, outcome, produced, interpreted, fun safe => changed (binding outcome safe)⟩

end CWE
