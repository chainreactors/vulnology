namespace CWE

namespace SecurityUsability

inductive Burden where | difficulty | inconvenience
  deriving DecidableEq
inductive Avoidance where | disable | bypass
  deriving DecidableEq
inductive Intent where | accidental | intentional
  deriving DecidableEq

/-- The last relation captures a tendency caused by this excessive burden on
this user's interaction with the mechanism. An observed disablement is neither
necessary nor sufficient for the causal relation. -/
structure HumanFactors (Site User : Type) where
  nonMalicious : Site → User → Prop
  excessive : Site → User → Burden → Prop
  encourages : Site → User → Burden → Avoidance → Intent → Prop

def HumanFactors.response (human : HumanFactors S U) (s : S) (u : U) :=
  human.nonMalicious s u ∧ ∃ burden, human.excessive s u burden ∧
    ∃ action intent, human.encourages s u burden action intent

end SecurityUsability

/-- CWE-655 at an interaction with the actual protection mechanism. -/
def InsufficientPsychologicalAcceptability (protects : S → Prop) (human : SecurityUsability.HumanFactors S U)
    (s : S) (u : U) := protects s ∧ human.response s u

namespace SecurityUsability

theorem causal_condition {protects : S → Prop} {s : S} (active : protects s) (h : HumanFactors S U) (u : U) :
    InsufficientPsychologicalAcceptability protects h s u ↔ h.response s u :=
  ⟨And.right, fun evidence => ⟨active, evidence⟩⟩

theorem no_encouragement {protects : S → Prop} {h : HumanFactors S U} {s u}
    (absent : ∀ b a i, h.excessive s u b → ¬ h.encourages s u b a i) :
    ¬ InsufficientPsychologicalAcceptability protects h s u := by
  rintro ⟨_, _, b, burden, a, i, cause⟩
  exact absent b a i burden cause

/-- A concrete population contrast at the same site: the inconvenience acts on
a benign user, while the separate role is outside the weakness definition. -/
def inconvenience (mode : Intent) : HumanFactors Unit Bool :=
  ⟨fun _ u => u = false, fun _ _ b => b = .inconvenience,
    fun _ _ b a i => b = .inconvenience ∧ a = .disable ∧ i = mode⟩

theorem benign_response (mode : Intent) :
    InsufficientPsychologicalAcceptability (fun _ => True) (inconvenience mode) () false ∧
    ¬ InsufficientPsychologicalAcceptability (fun _ => True) (inconvenience mode) () true :=
  ⟨⟨trivial, rfl, .inconvenience, rfl, .disable, mode, rfl, rfl, rfl⟩,
    fun issue => Bool.noConfusion issue.2.1⟩

end SecurityUsability
end CWE
