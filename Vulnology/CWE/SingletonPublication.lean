import Vulnology.CWE.SingletonCreation
import Vulnology.CWE.OncePublication

namespace CWE.SingletonCreation

/-- Install is the only constructor in the reviewed projection. Implicit
runtime synchronization and an explicit gate both cover this entry point. -/
def publication (V : Type) (classScope : Prop) :
    SingletonCreation (OncePublication.State V) (OncePublication.Event V) Unit where
  step := OncePublication.Step
  pattern := True
  classScope := classScope
  multithreaded := True
  creates _ := True
  guarded _ := True
  completed s := s.builds.length

theorem at_most_one {V : Type} {s : OncePublication.State V} (h : s.coherent) : s.builds.length ≤ 1 := by
  rw [h.1]
  cases s.slot <;> simp [Option.toList]

theorem publication_safe (V : Type) (classScope : Prop) :
    ¬ UnsynchronizedSingletonCreation (publication V classScope) ∧
    ¬ ImproperSingletonClassCreation (publication V classScope) OncePublication.initial :=
  (publication V classScope).protected_once _ (fun _ _ => trivial)
    (fun trace final run => at_most_one (OncePublication.all_schedules V trace final run))

end CWE.SingletonCreation
