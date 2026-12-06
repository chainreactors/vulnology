import Vulnology.CWE.CWE695LowLevelFunctionality
import Vulnology.CWE.InputValidationProperties

namespace CWE.JNI

/-- The use carries the application scope, call site and resolved foreign implementation.
A weakness on another target or outside the executed path has no bearing on this use. -/
structure Model (Run Scope Site Implementation Weakness : Type) where
  nativeMethod : ProhibitedCode.Use Scope Site Implementation → Prop
  enteredJNI : Run → ProhibitedCode.Use Scope Site Implementation → Prop
  foreignCode : Implementation → Prop
  weakness : Implementation → Weakness → Prop
  reaches : Run → ProhibitedCode.Use Scope Site Implementation → Weakness → Prop

def crosses {R C S T W} (m : Model R C S T W) (r : R) (u : ProhibitedCode.Use C S T) : Prop :=
  m.nativeMethod u ∧ m.enteredJNI r u ∧ m.foreignCode u.target

end CWE.JNI

namespace CWE

/-- A realized Java/foreign call exposes the application to an independently
identified weakness of its resolved implementation along the selected path. -/
def DirectUseOfUnsafeJNI {R C S T W} (m : JNI.Model R C S T W) (r : R) (u : ProhibitedCode.Use C S T) : Prop :=
  JNI.crosses m r u ∧ ∃ w, m.weakness u.target w ∧ m.reaches r u w

namespace JNI

def observedImpact {R C S T W E} (m : Model R C S T W) (r : R) (u : ProhibitedCode.Use C S T)
    (effect : R → ProhibitedCode.Use C S T → W → E → Prop) (e : E) : Prop :=
  crosses m r u ∧ ∃ w, m.weakness u.target w ∧ m.reaches r u w ∧ effect r u w e

theorem impact_implies_use (h : observedImpact m r u effect e) : DirectUseOfUnsafeJNI m r u := by
  obtain ⟨crossed,w,weak,reached,_⟩ := h
  exact ⟨crossed,w,weak,reached⟩

theorem to_695 {R C S T W} [DecidableEq C] [DecidableEq T] {m : Model R C S T W} {r u}
    {spec : CodeUseSpecification.Model C S T} (bad : DirectUseOfUnsafeJNI m r u)
    (recorded : m.enteredJNI r u → u ∈ spec.uses) (required : spec.required u)
    (banned : spec.policy.decision u = .ok .prohibited) :
    UseOfLowLevelFunctionality spec (fun v => m.nativeMethod v ∧ m.foreignCode v.target) :=
  ⟨u,recorded bad.1.2.1,required,⟨bad.1.1,bad.1.2.2⟩,banned⟩

/-- View 700 requires evidence that the weakness reached by this call is a
missing or incorrect check on the designated input at this occurrence. -/
theorem to_20 {R C S T W I} {m : Model R C S T W} {r u} {validation : InputValidation I}
    (input : R → ProhibitedCode.Use C S T → W → I) (bad : DirectUseOfUnsafeJNI m r u)
    (aligned : ∀ w, m.weakness u.target w → m.reaches r u w →
      let i := input r u w
      validation.Applies i ∧ (validation.site.check i = none ∨ ∃ b,
        validation.site.check i = some b ∧ ¬ Decision.Agrees (validation.property i) b)) :
    ∃ w, m.weakness u.target w ∧ m.reaches r u w ∧ ImproperInputValidation validation (input r u w) := by
  obtain ⟨_, w, weak, reached⟩ := bad
  exact ⟨w,weak,reached,inputValidation_iff_missing_or_wrong.mpr (aligned w weak reached)⟩

end JNI
end CWE
