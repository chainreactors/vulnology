import Vulnology.Theories.TransitionSystem

/-! Dynamic signal semantics are independent of static code properties and of
thread scheduling. A continuation identifies an actual interrupted activation.
All relations below are supplied by an approved execution interpretation. -/
namespace CWE

variable {Machine Event Handler Signal Invocation Context : Type}

structure SignalExecution (Machine Event Handler Signal Invocation Context : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Handler → Prop
  defined : Handler → Prop
  delivers : Machine → Event → Machine → Handler → Signal → Invocation → Context → Prop
  executing : Machine → Handler → Invocation → Prop
  suspended : Machine → Invocation → Context → Prop

structure SignalTimingContract
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (Resource Assumption : Type) where
  sensitiveWork : Machine → Context → Resource → Assumption → Prop
  access : Machine → Event → Machine → Handler → Invocation → Resource → Prop
  permitted : Machine → Event → Context → Resource → Assumption → Prop

structure SignalReturnContract
    (execution : SignalExecution Machine Event Handler Signal Invocation Context) where
  required : Context → Prop
  allowed : Context → Context → Prop
  transfers : Machine → Event → Machine → Handler → Invocation → Context → Prop

inductive SignalCardinalitySubject (Effect : Type) where
  | handlerEntry
  | effect (operation : Effect)
  deriving DecidableEq

structure SignalCardinalityContract
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (Scope Effect : Type) where
  requiresAtMostOnce : Handler → Scope → SignalCardinalitySubject Effect → Prop
  invocationScope : Machine → Event → Machine → Handler → Invocation → Scope → Prop
  performs : Machine → Event → Machine → Handler → Invocation → Scope → Effect → Prop

end CWE
