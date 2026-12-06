namespace CWE.UI

/-- One user's request, observable action and feature in one product release.
An occurrence identifies the interaction to which independent causal evidence refers. -/
structure Interaction (Occurrence Action : Type) where
  occurrence : Occurrence
  requested : Action
  alternatives : List Action
  performed : Option Action
  security : Bool
  appearsSupported : Bool
  suggestsSupport : Bool
  implemented : Bool
  obsolete : Bool
  warned : Bool
  configured : Bool

def Interaction.Accepts (e : Interaction C A) (a : A) : Prop :=
  a = e.requested ∨ a ∈ e.alternatives

instance [DecidableEq A] (e : Interaction C A) (a : A) : Decidable (e.Accepts a) := by
  unfold Interaction.Accepts
  infer_instance

def Misconfigured (e : Interaction C A) : Prop := e.security = true ∧ e.configured = false

instance (e : Interaction C A) : Decidable (Misconfigured e) := by unfold Misconfigured; infer_instance

end CWE.UI

namespace CWE

def UIDiscrepancyForSecurityFeature (e : UI.Interaction C A) (feedbackCausedSecureBelief : C → Prop) : Prop :=
  UI.Misconfigured e ∧ feedbackCausedSecureBelief e.occurrence

/-- Exact conclusion available from machine observations when the security
configuration failed. Causation stays a premise about this occurrence. -/
theorem ui_causal_condition_iff (e : UI.Interaction C A) :
    (∀ cause, UIDiscrepancyForSecurityFeature e cause ↔ cause e.occurrence) ↔ UI.Misconfigured e :=
  ⟨fun h => ((h (fun _ => True)).mpr trivial).1,
   fun h _ => ⟨And.right, fun belief => ⟨h, belief⟩⟩⟩

theorem ui_excluded_iff (e : UI.Interaction C A) :
    (∀ cause, ¬ UIDiscrepancyForSecurityFeature e cause) ↔ ¬ UI.Misconfigured e :=
  ⟨fun h bad => h (fun _ => True) ⟨bad, trivial⟩, fun h _ obs => h obs.1⟩

def UnimplementedFeatureInUI (e : UI.Interaction C A) : Prop :=
  e.security = true ∧ e.appearsSupported = true ∧ e.suggestsSupport = true ∧ e.implemented = false

def ObsoleteFeatureInUI (e : UI.Interaction C A) : Prop := e.obsolete = true ∧ e.warned = false

def UIPerformsWrongAction (e : UI.Interaction C A) : Prop :=
  match e.performed with
  | none => False
  | some actual => ¬ e.Accepts actual

instance (e : UI.Interaction C A) : Decidable (UnimplementedFeatureInUI e) := by
  unfold UnimplementedFeatureInUI; infer_instance
instance (e : UI.Interaction C A) : Decidable (ObsoleteFeatureInUI e) := by
  unfold ObsoleteFeatureInUI; infer_instance
instance [DecidableEq A] (e : UI.Interaction C A) : Decidable (UIPerformsWrongAction e) := by
  unfold UIPerformsWrongAction; split <;> infer_instance

end CWE
