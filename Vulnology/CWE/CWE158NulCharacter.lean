import Vulnology.Mod.PositionedSpecialElements

/-! CWE-158, Variant. The original byte/code-unit value zero has a real
unneutralized downstream effect. Decoding and provenance are host-approved;
NUL presence alone does not imply termination, path equivalence or any failure. -/
namespace CWE

abbrev PositionedSpecialElements.NulAt
    (m : PositionedSpecialElements Input Wire Meaning Nat) (input : Input) (position : Nat) : Prop :=
  (m.source input)[position]? = some 0

abbrev NullCharacterNeutralization
    (m : PositionedSpecialElements Input Wire Meaning Nat) (input : Input) : Prop :=
  m.Failure m.NulAt 1 input

theorem nullCharacterNeutralization_implies_improperSpecialElementNeutralization
    {m : PositionedSpecialElements Input Wire Meaning Nat} {input}
    (h : NullCharacterNeutralization m input) :
    ImproperSpecialElementNeutralization m.elements input :=
  positionedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

theorem nullCharacterNeutralization_requires_source_nul
    {m : PositionedSpecialElements Input Wire Meaning Nat} {input}
    (h : NullCharacterNeutralization m input) : 0 ∈ m.source input := by
  rcases h with ⟨_, _, _, _, _, _, _, located, position, selected, _⟩
  exact List.mem_of_getElem? (located position selected).2

theorem sourceWithoutNul_excludes_nullCharacterNeutralization
    {m : PositionedSpecialElements Input Wire Meaning Nat} {input}
    (absent : 0 ∉ m.source input) : ¬ NullCharacterNeutralization m input :=
  fun h => absent (nullCharacterNeutralization_requires_source_nul h)

end CWE
