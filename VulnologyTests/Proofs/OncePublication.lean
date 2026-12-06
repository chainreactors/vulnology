import Vulnology.CWE.OncePublication

namespace VulnologyTests.Proofs.OncePublication

theorem case_609_atomic_all_schedules : (
open CWE in ∀ (V : Type), ¬ DoubleCheckedLocking (.doubleCheck () ()) (OncePublication.protocol V) OncePublication.initial ()
) :=
CWE.OncePublication.excludes

theorem case_609_projected_schedules : (
open CWE in ∀ {C V : Type} {move : C → OncePublication.Event V → C → Prop} (view : C → OncePublication.State V), (∀ s e t, move s e t → OncePublication.Step (view s) e (view t)) → ∀ {start finish events}, view start = OncePublication.initial → TransitionSystem.Runs move start events finish → (view finish).coherent
) :=
@CWE.OncePublication.coherent_projection

end VulnologyTests.Proofs.OncePublication
