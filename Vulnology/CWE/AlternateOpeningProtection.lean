import Vulnology.CWE.AlternateOpening
import Vulnology.CWE.WorkChannelEvidence

namespace CWE.ChannelOpening

/-- For a retain-each comparison, a lost peer-exclusion guarantee must have
been effective on the primary and relevant to this same operation. -/
theorem to_alternate {s : ChannelOpening Ch Op A} {m : FunctionChannels Ch Op T K} {p c : Ch} {f : Op}
    (bad : RaceConditionDuringAccessToAlternateChannel s c f)
    (different : p ≠ c) (primary : m.primary p f) (role : s.alternate c f → m.alternate c f)
    (comparison : m.requirement f = ChannelLevel.retainEach T)
    (loss : ∀ who, s.accessible c f who → ¬ s.authorized c f who →
      ∃ t, m.guarantees p f t ∧ ¬ m.guarantees c f t) : UnprotectedAlternateChannel m p c f := by
  obtain ⟨alt,_,who,accessible,unapproved⟩ := bad
  obtain ⟨t,held,missing⟩ := loss who accessible unapproved
  refine ⟨different,primary,role alt,⟨t,held.2⟩,?_,?_⟩
  · unfold FunctionChannels.Assessed
    rw [comparison]
    trivial
  · unfold FunctionChannels.Meets
    rw [comparison]
    exact fun retained => missing (retained t held)

namespace Examples

def exposed : ChannelOpening Bool Unit Bool :=
  ⟨fun ch _ => ch = true,fun ch _ who => ch = true ∧ who = true,
   fun _ _ who => who = true,fun _ _ _ => True⟩

theorem exposed_other : RaceConditionDuringAccessToAlternateChannel exposed true () :=
  ⟨rfl,⟨true,⟨rfl,rfl⟩,rfl⟩,false,trivial,Bool.noConfusion⟩

def equalControls : WorkChannel.Pair := ⟨true,["label check"],["label check"],["label check"],.retainEach⟩
theorem same_level : ¬ UnprotectedAlternateChannel equalControls.model false true () := by
  intro bad
  have yes := (WorkChannel.Pair.correct equalControls).mpr bad
  exact Bool.noConfusion yes

end Examples
end CWE.ChannelOpening
