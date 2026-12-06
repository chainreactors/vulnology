import Vulnology.CWE.PathSpelling
import Vulnology.Mod.PositionedSpecialElements

namespace CWE

def PathFragment.positions (f : PathFragment) := List.range' f.before.length f.value.length

theorem PathFragment.character_at (f : PathFragment) {i : Nat} (inside : i < f.value.length) :
    f.render.toList[f.before.length + i]? = some f.value[i] := by
  change ((f.before ++ f.value) ++ f.after)[f.before.length + i]? = _
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega)]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem inside

structure PathFragmentInterpretation (paths : PathSpellingInput Q R)
    (syntaxFlow : PositionedSpecialElements Q String R Char) (request : Q)
    (form : PathFragment → Prop) (location : Q → Nat → Prop) where
  inScope : syntaxFlow.elements.flow.inScope request
  received : syntaxFlow.elements.received request
  source : syntaxFlow.source request = (paths.source request).toList
  classified : ∀ f name target, form f → paths.applied request f name target →
    ∀ i (inside : i < f.value.length), syntaxFlow.specialToken request f.value[i] ∧
      location request (f.before.length + i)
  trace : ∀ f name target, form f → paths.applied request f name target →
    paths.admitted request name → ¬ paths.reference.intended request target →
    ∃ i < f.value.length, syntaxFlow.unneutralized request (f.before.length + i) name (some target)

theorem PathFragmentInterpretation.positioned {paths : PathSpellingInput Q R}
    {syntaxFlow : PositionedSpecialElements Q String R Char} {request form location minimum}
    (binding : PathFragmentInterpretation paths syntaxFlow request form location)
    (lengthBound : ∀ f, form f → minimum ≤ f.value.length) (bad : paths.Failure form request) :
    syntaxFlow.Failure location minimum request := by
  obtain ⟨_,f,name,target,shape,applied,admitted,outside⟩ := bad
  obtain ⟨i,inside,trace⟩ := binding.trace f name target shape applied admitted outside
  refine ⟨binding.inScope,binding.received,f.positions,name,some target,List.nodup_range',?_,?_,f.before.length + i,?_,trace⟩
  · simpa [PathFragment.positions] using lengthBound f shape
  · intro position belongs
    obtain ⟨j,member,rfl⟩ := List.mem_range'.mp belongs
    simp only [Nat.one_mul]
    obtain ⟨special,located⟩ := binding.classified f name target shape applied j member
    refine ⟨⟨f.value[j],?_,special⟩,located⟩
    rw [binding.source, ← paths.sourceBinding request f name target applied]
    exact f.character_at member
  · exact List.mem_range'.mpr ⟨i,inside,by simp⟩

end CWE
