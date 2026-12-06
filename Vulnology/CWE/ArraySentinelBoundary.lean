import Vulnology.Mod.ArraySentinelInterpretation
import Vulnology.CWE.SpecialElementModel

namespace CWE.ArraySentinel

/-- Use this boundary when the consumer implements null termination and its
contract requires the approved end. Publication and upstream input each
require separate evidence for this particular sequence. -/
abbrev Report.boundary (r : Report) (p : Policy) (published : Prop) : MessageFlow Unit (List Nat) Nat where
  inScope := fun _ => p.mustTerminate = true
  produced := fun _ s => s = r.after ∧ published
  interpret := fun s outcome => outcome = endPosition s
  acceptable := fun _ n => n = p.intendedLength

theorem boundary_iff (r : Report) (p : Policy) (published : Prop) :
    ImproperNeutralization (r.boundary p published) () ↔
      ImproperNullTermination (r.termination p) () ∧ published := by
  rw [termination_iff]
  have safe (endValue : Option Nat) :
      (r.boundary p published).SafeResult () endValue ↔ endValue = some p.intendedLength := by
    cases endValue <;> simp [MessageFlow.SafeResult, Report.boundary]
  constructor
  · rintro ⟨scope, _, outcome, ⟨rfl, sent⟩, rfl, wrong⟩
    exact ⟨⟨scope, fun proper => wrong ((safe _).mpr proper)⟩, sent⟩
  · rintro ⟨⟨scope, wrong⟩, sent⟩
    exact ⟨scope, r.after, endPosition r.after, ⟨rfl, sent⟩, rfl, fun ok => wrong ((safe _).mp ok)⟩

theorem removal_of_required_end (r : Report) (p : Policy) {published : Prop}
    (loss : DeletionOfDataStructureSentinel (r.edit p) ())
    (requiresEnd : p.mustTerminate = true) (selected : r.position = p.intendedLength) (sent : published) :
    ImproperNeutralization (r.boundary p published) () := by
  have absent := ((removal_iff r p loss.2.1).mp loss).2.2
  refine (boundary_iff r p published).mpr ⟨(termination_iff r p).mpr ⟨requiresEnd, ?_⟩, sent⟩
  intro proper
  rw [← selected] at proper
  obtain ⟨h, zero, _⟩ := List.findIdx?_eq_some_iff_getElem.mp proper
  exact absent (by simp [List.getElem?_eq_getElem h, beq_iff_eq.mp zero])

abbrev Report.elements (r : Report) (p : Policy) (upstream published : Prop) :
    SpecialElementFlow Unit (List Nat) Nat where
  flow := r.boundary p published
  received := fun _ => upstream
  externallyInfluenced := fun _ => upstream
  constructed := fun _ => True
  special := fun _ s => s[r.position]? = some 0 ∧ endPosition s = some r.position
  intended := fun _ outcome => outcome = some p.intendedLength

theorem added_upstream_end (r : Report) (p : Policy) {upstream published : Prop}
    (addition : AdditionOfDataStructureSentinel (r.edit p) ()) (required : p.mustTerminate = true)
    (first : endPosition r.after = some r.position) (early : r.position < p.intendedLength)
    (input : upstream) (sent : published) :
    ImproperSpecialElementNeutralization (r.elements p upstream published) () := by
  have marker := ((addition_iff r p addition.2.1).mp addition).2.2
  exact ⟨required, input, r.after, some r.position, ⟨rfl, sent⟩, ⟨marker, first⟩, first.symm,
    fun same => (Nat.ne_of_lt early) (Option.some.inj same)⟩

theorem valid_end_excludes_special_change (r : Report) (p : Policy) (upstream published : Prop)
    (valid : endPosition r.after = some p.intendedLength) :
    ¬ ImproperSpecialElementNeutralization (r.elements p upstream published) () := by
  rintro ⟨_, _, _, outcome, ⟨rfl, _⟩, _, rfl, changed⟩
  exact changed valid

end CWE.ArraySentinel
