import VulnologyExamples.ReflectiveSelectionExamples

namespace VulnologyTests.Proofs.ReflectiveSelectionExamples

theorem case_470_class_and_member : (
open CWE CWE.ReflectiveSelection CWE.ReflectiveSelection.Examples in method.weakness ∧ namedClass.weakness ∧ ¬ ({method with external := false}).weakness ∧ ¬ ({method with reflective := false}).weakness ∧ ¬ ({method with comparison := method.actual}).weakness ∧ ¬ ({method with actual := some .refused}).weakness ∧ ¬ ({method with comparison := none}).weakness ∧ ¬ ({method with permitted := some ["method"]}).weakness
) :=
CWE.ReflectiveSelection.Examples.class_or_member

theorem case_470_confined_access : (
open CWE CWE.ReflectiveSelection CWE.ReflectiveSelection.Examples in ∀ (a : CodeResourceAccess String) (managed : String → Prop), (a.read.effective "method" → a.read.intended "method") → (a.write.effective "method" → a.write.intended "method") → method.weakness ∧ ¬ ImproperControlOfDynamicallyManagedCodeResources a managed "method"
) :=
CWE.ReflectiveSelection.Examples.read_confined

theorem case_470_contained_target : (
open CWE CWE.ReflectiveSelection CWE.ReflectiveSelection.Examples in ∀ r : ReferenceResolution Bool (Outcome String) String, (∀ n t, r.uses true n t → r.intended true t) → method.weakness ∧ ¬ ExternallyControlledReferenceToAnotherSphere (EffectiveChoice.asReference r method.model.external method.model.supplies method.model.lookup) true
) :=
CWE.ReflectiveSelection.Examples.contained

theorem case_470_correct_input_contract : (
open CWE CWE.ReflectiveSelection CWE.ReflectiveSelection.Examples in ∀ v : InputValidation Bool, v.Correct true → method.weakness ∧ ¬ ImproperInputValidation v true
) :=
CWE.ReflectiveSelection.Examples.validated

theorem case_470_no_invocation : (
open CWE CWE.ReflectiveSelection CWE.ReflectiveSelection.Examples in ∀ {P : Type} (e : Execution String P), ¬ e.invokes "method" → method.weakness ∧ ¬ e.unintended "method"
) :=
@CWE.ReflectiveSelection.Examples.selected_without_flow

theorem case_470_fixed_search : (
open CWE CWE.ReflectiveSelection CWE.ReflectiveSelection.Examples in ∀ {O L I A R : Type} (o : O) (path : List L) (s : SearchOrder O I L), (∀ c p, s.path o c = some p → p = path) → ∀ (a : SearchPathAuthority O A I) (t : SearchTarget O I L R) (els : SearchElementAuthority O A L), (∀ actor loc, els.controls o actor loc → els.intended o actor loc ≠ some false) → method.weakness ∧ ¬ UntrustedSearchPath s a t o ∧ ¬ UncontrolledSearchPathElement s els o
) :=
@CWE.ReflectiveSelection.Examples.fixed_path

end VulnologyTests.Proofs.ReflectiveSelectionExamples
