import Vulnology.CWE.SessionIdentifierLength

namespace CWE.SessionLength

/-- A model with two abstract, reachable outcomes. No application tokens are
needed to exhibit different requirements on length and number of outcomes. -/
private def flags : ExactRandomSpace Bool (fun _ => True) :=
  ⟨[false,true], by decide, fun v => by cases v <;> decide⟩

def flagSpace (minimum : Nat) : SpaceRule Unit Bool :=
  ⟨fun _ _ => True,fun _ => some flags,minimum⟩

def oneByte : Observation := ⟨1,.bytes,2⟩

theorem differing_requirements :
    oneByte.finding ∧ ¬ SmallSpaceOfRandomValues oneByte.config.schemes () (flagSpace 2) := by
  refine ⟨by decide, ?_⟩
  simp [SmallSpaceOfRandomValues, Observation.config, SpaceRule.shortfall, flagSpace, flags]

theorem below_both :
    oneByte.finding ∧ SmallSpaceOfRandomValues oneByte.config.schemes () (flagSpace 257) := by
  refine ⟨by decide, ?_⟩
  simp [SmallSpaceOfRandomValues, Observation.config, SpaceRule.shortfall, flagSpace, flags]

theorem unavailable_length {App Gen U : Type} (c : SessionLengthConfig App Gen U) (a : App)
    (unread : ∀ g u, c.measured a g u = none) : ¬ J2EEInsufficientSessionIDLength c a := by
  rintro ⟨_,g,_,u,_,_,_,observed,_⟩
  rw [unread] at observed
  cases observed

end CWE.SessionLength
