import Vulnology.CWE.ProtectionMechanism

namespace CWE

/-- The reviewed protection requirement compares effective guarantees for one
operation. A refinement that retains every guarantee suffices in every model. -/
structure ChannelLevel (T : Type) where
  assessed : (T → Prop) → (T → Prop) → Prop
  meets : (T → Prop) → (T → Prop) → Prop
  sufficient : ∀ p a, (∀ t, p t → a t) → meets p a

namespace ChannelLevel

def retains {T : Type} (p a : T → Prop) : Prop := ∀ t, p t → a t

/-- Review requires retaining every relevant guarantee independently. -/
def retainEach (T : Type) : ChannelLevel T :=
  ⟨fun _ _ => True, retains, fun _ _ h => h⟩

/-- Review can order two profiles only if one contains the other. -/
def ordered (T : Type) : ChannelLevel T :=
  ⟨fun p a => retains p a ∨ retains a p, retains, fun _ _ h => h⟩

/-- A reviewed monotone grade also permits different guarantees to provide an
equivalent overall level. Only the primary grade is required of the alternate. -/
def graded {T : Type} (grade : (T → Prop) → Nat)
    (monotone : ∀ p a, retains p a → grade p ≤ grade a) : ChannelLevel T :=
  ⟨fun _ _ => True, fun p a => grade p ≤ grade a, monotone⟩

end ChannelLevel

structure FunctionChannels (Channel Operation Threat Control : Type) where
  primary : Channel → Operation → Prop
  alternate : Channel → Operation → Prop
  administration : Operation → Prop
  restricted : Operation → Prop
  defense : Protection (Channel × Operation) Threat Control
  level : Operation → Threat → Prop
  requirement : Operation → ChannelLevel Threat

namespace FunctionChannels

variable {Ch Op T K : Type}

abbrev guarantees (m : FunctionChannels Ch Op T K) (c : Ch) (f : Op) (t : T) :=
  m.level f t ∧ m.defense.Covered (c,f) t

abbrev AtMost (m : FunctionChannels Ch Op T K) (a b : Ch) (f : Op) :=
  ChannelLevel.retains (m.guarantees a f) (m.guarantees b f)

abbrev Assessed (m : FunctionChannels Ch Op T K) (p a : Ch) (f : Op) :=
  (m.requirement f).assessed (m.guarantees p f) (m.guarantees a f)

abbrev Meets (m : FunctionChannels Ch Op T K) (p a : Ch) (f : Op) :=
  (m.requirement f).meets (m.guarantees p f) (m.guarantees a f)

abbrev Protected (m : FunctionChannels Ch Op T K) (p : Ch) (f : Op) :=
  ∃ t, m.defense.Covered (p,f) t

end FunctionChannels

variable {Ch Op T K : Type}

def UnprotectedPrimaryChannel (m : FunctionChannels Ch Op T K) (p : Ch) (f : Op) : Prop :=
  m.primary p f ∧ (m.administration f ∨ m.restricted f) ∧ ∃ t, ProtectionMechanismFailure m.defense (p,f) t

def UnprotectedAlternateChannel (m : FunctionChannels Ch Op T K) (p a : Ch) (f : Op) : Prop :=
  p ≠ a ∧ m.primary p f ∧ m.alternate a f ∧ m.Protected p f ∧ m.Assessed p a f ∧ ¬ m.Meets p a f

namespace FunctionChannels

theorem satisfied_primary {m : FunctionChannels Ch Op T K} {p f}
    (covered : ∀ t, m.defense.required (p,f) t → m.defense.Covered (p,f) t) :
    ¬ UnprotectedPrimaryChannel m p f := by
  rintro ⟨_, _, t, needed, missing⟩
  exact missing (covered t needed)

theorem alternate_meets_requirement {m : FunctionChannels Ch Op T K} {p a f} (enough : m.Meets p a f) :
    ¬ UnprotectedAlternateChannel m p a f := fun h => h.2.2.2.2.2 enough

theorem alternate_at_least_primary {m : FunctionChannels Ch Op T K} {p a f} (enough : m.AtMost p a f) :
    ¬ UnprotectedAlternateChannel m p a f :=
  alternate_meets_requirement ((m.requirement f).sufficient _ _ enough)

theorem ordered_incomparable {m : FunctionChannels Ch Op T K} {p a f} (order : m.requirement f = .ordered T)
    (lost : ¬ m.AtMost p a f) (gained : ¬ m.AtMost a p f) : ¬ m.Assessed p a f := by
  unfold Assessed
  rw [order]
  exact fun h => h.elim lost gained

theorem retain_each_missing {m : FunctionChannels Ch Op T K} {p a f t} (rule : m.requirement f = .retainEach T)
    (distinct : p ≠ a) (main : m.primary p f) (alt : m.alternate a f)
    (present : m.guarantees p f t) (missing : ¬ m.defense.Covered (a,f) t) :
    UnprotectedAlternateChannel m p a f := by
  refine ⟨distinct, main, alt, ⟨t, present.2⟩, ?_, ?_⟩
  · simp [Assessed, rule, ChannelLevel.retainEach]
  · simp only [Meets, rule, ChannelLevel.retainEach]
    exact fun sufficient => missing (sufficient t present).2

theorem graded_sufficient {m : FunctionChannels Ch Op T K} {p a f}
    (grade : (T → Prop) → Nat) (monotone : ∀ x y, ChannelLevel.retains x y → grade x ≤ grade y)
    (rule : m.requirement f = .graded grade monotone)
    (enough : grade (m.guarantees p f) ≤ grade (m.guarantees a f)) : ¬ UnprotectedAlternateChannel m p a f := by
  apply alternate_meets_requirement
  simpa [Meets, rule, ChannelLevel.graded] using enough

theorem unrelated_function {m : FunctionChannels Ch Op T K} {p a f} (different : ¬ m.alternate a f) :
    ¬ UnprotectedAlternateChannel m p a f := fun h => different h.2.2.1

end FunctionChannels
end CWE
