import Vulnology.CWE.ReflectiveSelectionParents

namespace VulnologyTests.Proofs.ReflectiveSelectionParents

theorem case_470_to_913 : (
open CWE CWE.ReflectiveSelection in ∀ {A I T : Type} {m : Model A I T} {u x y t} (a : CodeResourceAccess T) (managed : T → Prop), ExternallyControlledSelectionOfClassesOrCode m u x y t → managed t → a.read.inScope t → (m.lookup y = some (.selected t) → a.read.effective t) → (m.permits y t = some false → ¬ a.read.intended t) → ImproperControlOfDynamicallyManagedCodeResources a managed t
) :=
@CWE.ReflectiveSelection.to_913

theorem case_470_to_610 : (
open CWE CWE.ReflectiveSelection in ∀ {A I T : Type} {m : Model A I T} {u x y t} (r : ReferenceResolution I (Outcome T) T), ExternallyControlledSelectionOfClassesOrCode m u x y t → r.inScope y → r.supplied y (.selected t) → r.resolves y (.selected t) t → r.uses y (.selected t) t → ¬ r.intended y t → ExternallyControlledReferenceToAnotherSphere (EffectiveChoice.asReference r m.external m.supplies m.lookup) y
) :=
@CWE.ReflectiveSelection.to_610

theorem case_470_to_20 : (
open CWE CWE.ReflectiveSelection in ∀ {A I T : Type} {m : Model A I T} {u x y t} (v : InputValidation I), ExternallyControlledSelectionOfClassesOrCode m u x y t → v.Applies y → (m.lookup y = some (.selected t) → v.site.check y = some true) → (m.permits y t = some false → ¬ v.property y) → ImproperInputValidation v y
) :=
@CWE.ReflectiveSelection.to_20

end VulnologyTests.Proofs.ReflectiveSelectionParents
