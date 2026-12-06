import Vulnology.Mod.InnerClass

namespace VulnologyTests.Proofs.InnerClass

theorem case_492_decision : (
open CWE CWE.InnerClass in ∀ o : Observation, o.finding ↔ o.kind = .inner ∧ o.peer ∧ o.packageAccessible ∧ o.ownsItem ∧ o.sensitive ∧ o.intendedPrivate
) :=
CWE.InnerClass.Observation.finding_iff

theorem case_492_membership : (
open CWE CWE.InnerClass in ¬ ({ privatePeer with kind := .staticMember }).finding ∧ ¬ ({ privatePeer with ownsItem := false }).finding
) :=
CWE.InnerClass.nested_boundaries

theorem case_492_to_668 : (
open CWE CWE.InnerClass in ∀ {E C F I S A B : Type} {m : Model E C F I} {e c} {p : ControlSphereExposure E S A I B} {through : E → F → S → A → I → B → Prop}, UseOfInnerClassContainingSensitiveData m e c → (∀ f i, m.selected e c f i → ∃ s a b, through e f s a i b ∧ p.provided e s a i b ∧ p.intended e s a i b = some false) → ExposureOfResourceToWrongSphere (m.exposure c p through) e
) :=
fun bad delivered => CWE.InnerClass.to_668 bad delivered

theorem case_492_isolated_package : (
open CWE CWE.InnerClass in privatePeer.finding ∧ ¬ ExposureOfResourceToWrongSphere (privatePeer.model.exposure () closedPackage (fun _ _ _ _ _ _ => True)) ()
) :=
CWE.InnerClass.no_package_recipient

end VulnologyTests.Proofs.InnerClass
