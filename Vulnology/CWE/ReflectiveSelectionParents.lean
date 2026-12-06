import Vulnology.CWE.ReflectiveSelection
import Vulnology.CWE.ReferenceChoice
import Vulnology.CWE.DynamicallyManagedResource
import Vulnology.CWE.InputValidationProperties

namespace CWE.ReflectiveSelection

theorem to_913 {m : Model A I T} {u x y t} (a : CodeResourceAccess T) (managed : T → Prop)
    (bad : ExternallyControlledSelectionOfClassesOrCode m u x y t) (dynamic : managed t) (scope : a.read.inScope t)
    (provided : m.lookup y = some (.selected t) → a.read.effective t)
    (denied : m.permits y t = some false → ¬ a.read.intended t) :
    ImproperControlOfDynamicallyManagedCodeResources a managed t :=
  ⟨dynamic,Or.inl ⟨scope,denied bad.2.2.2.2,provided bad.2.2.2.1⟩⟩

theorem to_610 {m : Model A I T} {u x y t} (r : ReferenceResolution I (Outcome T) T)
    (bad : ExternallyControlledSelectionOfClassesOrCode m u x y t) (scope : r.inScope y)
    (supplied : r.supplied y (.selected t)) (resolved : r.resolves y (.selected t) t)
    (used : r.uses y (.selected t) t) (outside : ¬ r.intended y t) :
    ExternallyControlledReferenceToAnotherSphere (EffectiveChoice.asReference r m.external m.supplies m.lookup) y :=
  EffectiveChoice.used_outside bad.1 bad.2.2.1 scope bad.2.2.2.1 supplied resolved used outside

theorem to_20 {m : Model A I T} {u x y t} (v : InputValidation I)
    (bad : ExternallyControlledSelectionOfClassesOrCode m u x y t) (applies : v.Applies y)
    (accepted : m.lookup y = some (.selected t) → v.site.check y = some true)
    (invalid : m.permits y t = some false → ¬ v.property y) : ImproperInputValidation v y :=
  ⟨applies,fun correct => invalid bad.2.2.2.2 (Decision.accepted_implies_property correct (accepted bad.2.2.2.1))⟩

end CWE.ReflectiveSelection
