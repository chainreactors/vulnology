import Vulnology.CWE.SingletonPublication

namespace CWE.LocalStaticCreation

/-- C++17 block-static initialization in one class definition and lifetime.
One caller obtains the initializer. Concurrent entrants wait for completion.
The admitted constructor cannot throw or reenter. -/
inductive Phase where | fresh | constructing | ready
structure State where
  phase : Phase
  builds : List Unit

inductive Step : State → OncePublication.Event Unit → State → Prop where
  | claim (bs) : Step ⟨.fresh, bs⟩ .wait ⟨.constructing, bs⟩
  | wait (bs) : Step ⟨.constructing, bs⟩ .wait ⟨.constructing, bs⟩
  | finish (bs) : Step ⟨.constructing, bs⟩ (.install ()) ⟨.ready, () :: bs⟩
  | read (bs) : Step ⟨.ready, bs⟩ .wait ⟨.ready, bs⟩

def view (s : State) : OncePublication.State Unit :=
  ⟨match s.phase with | .ready => some () | _ => none, s.builds, none⟩

theorem refines {s e t} (step : Step s e t) : OncePublication.Step (view s) e (view t) := by
  cases step with
  | finish => exact .install _ _ rfl
  | claim | wait | read => exact .wait _

def initial : State := ⟨.fresh, []⟩

def creation : SingletonCreation State (OncePublication.Event Unit) Unit where
  step := Step
  pattern := True
  classScope := True
  multithreaded := True
  creates _ := True
  guarded _ := True
  completed s := s.builds.length

theorem safe : ¬ ImproperSingletonClassCreation creation initial := by
  apply (creation.protected_once initial (fun _ _ => trivial) ?_).2
  intro trace final run
  exact SingletonCreation.at_most_one
    (OncePublication.coherent_projection view (fun _ _ _ step => refines step) (start := initial) rfl run)

end CWE.LocalStaticCreation
