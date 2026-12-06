import Vulnology.CWE.MemberVisibility
import Vulnology.CWE.MemberField

namespace CWE

open Encapsulation (Visibility)

/-- CWE-493 applies to the binding of any public variable. Its criticality is
supplied by the interpretation of that same variable. -/
abbrev CriticalPublicVariableWithoutFinalModifier (visibility : Visibility) (isFinal : Bool)
    (critical : Prop) : Prop :=
  critical ∧ visibility = .publicAccess ∧ isFinal = false

structure VisibleField (Owner : Type) extends MemberField Owner where
  visibility : Visibility

/-- CWE-500 concerns a field declaration, including its static storage modifier. -/
abbrev PublicStaticFieldNotMarkedFinal (f : VisibleField Owner) : Prop :=
  f.visibility = .publicAccess ∧ f.mutableStatic = true

/-- The view-1000 parent of CWE-500 needs independent evidence of criticality
for the field selected by the child. -/
theorem VisibleField.critical_iff_of_public_static {f : VisibleField Owner}
    (bad : PublicStaticFieldNotMarkedFinal f) (critical : Prop) :
    CriticalPublicVariableWithoutFinalModifier f.visibility f.isFinal critical ↔ critical := by
  have modifiers : f.isStatic = true ∧ f.isFinal = false := by
    simpa [MemberField.mutableStatic] using bad.2
  exact ⟨And.left, fun h => ⟨h, bad.1, modifiers.2⟩⟩

end CWE
