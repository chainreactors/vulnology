import Vulnology.Mod.JniBoundary

namespace VulnologyTests.Proofs.JniBoundary

theorem case_111_decision : (
open CWE CWE.JNI in ∀ v : Observation, DirectUseOfUnsafeJNI v.model () use ↔ v.declared ∧ v.entered ∧ v.foreign ∧ v.downstream ∧ v.reachable
) :=
CWE.JNI.Observation.decision

theorem case_111_declaration : (
open CWE CWE.JNI in ¬ crosses ({ exposed with entered := false }).model () use
) :=
CWE.JNI.declaration_only

theorem case_111_safe_crossing : (
open CWE CWE.JNI in crosses safeCall.model () use ∧ ¬ DirectUseOfUnsafeJNI safeCall.model () use
) :=
CWE.JNI.safe_crossing

theorem case_111_unreachable : (
open CWE CWE.JNI in ¬ DirectUseOfUnsafeJNI ({ exposed with reachable := false }).model () use
) :=
by decide

theorem case_111_without_impact : (
open CWE CWE.JNI in DirectUseOfUnsafeJNI exposed.model () use ∧ ¬ observedImpact exposed.model () use (fun _ _ _ (_ : Unit) => False) ()
) :=
CWE.JNI.no_impact

theorem case_111_impact : (
open CWE CWE.JNI in ∀ {R C S T W E : Type} {m : Model R C S T W} {r u} {effect : R → ProhibitedCode.Use C S T → W → E → Prop} {e}, observedImpact m r u effect e → DirectUseOfUnsafeJNI m r u
) :=
fun h => CWE.JNI.impact_implies_use h

theorem case_111_to_695 : (
open CWE CWE.JNI in ∀ {R C S T W : Type} [DecidableEq C] [DecidableEq T] {m : Model R C S T W} {r u} {spec : CodeUseSpecification.Model C S T}, DirectUseOfUnsafeJNI m r u → (m.enteredJNI r u → u ∈ spec.uses) → spec.required u → spec.policy.decision u = .ok .prohibited → UseOfLowLevelFunctionality spec (fun v => m.nativeMethod v ∧ m.foreignCode v.target)
) :=
by intros R C S T W decC decT m r u spec bad mem req ban; exact CWE.JNI.to_695 bad mem req ban

theorem case_111_without_695 : (
open CWE CWE.JNI in DirectUseOfUnsafeJNI exposed.model () use ∧ ¬ UseOfLowLevelFunctionality permittedSpec (fun _ => True)
) :=
CWE.JNI.without_695

theorem case_111_to_20 : (
open CWE CWE.JNI in ∀ {R C S T W I : Type} {m : Model R C S T W} {r u} {validation : InputValidation I} (input : R → ProhibitedCode.Use C S T → W → I), DirectUseOfUnsafeJNI m r u → (∀ w, m.weakness u.target w → m.reaches r u w → let i := input r u w; validation.Applies i ∧ (validation.site.check i = none ∨ ∃ b, validation.site.check i = some b ∧ ¬ Decision.Agrees (validation.property i) b)) → ∃ w, m.weakness u.target w ∧ m.reaches r u w ∧ ImproperInputValidation validation (input r u w)
) :=
by intros R C S T W I m r u validation input bad aligned; exact CWE.JNI.to_20 input bad aligned

theorem case_111_without_20 : (
open CWE CWE.JNI in DirectUseOfUnsafeJNI exposed.model () use ∧ ¬ ImproperInputValidation checkedInput ()
) :=
CWE.JNI.without_20

end VulnologyTests.Proofs.JniBoundary
