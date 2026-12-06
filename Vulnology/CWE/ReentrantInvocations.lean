import Vulnology.Theories.ExecutionHistory

/-! Invocation identity and successful call facts are shared. Competition and
nested-state preservation remain separate contracts. Neither assumes threads,
signals, corruption, a particular scheduler, or absence of a lock. -/
namespace CWE

structure InvocationExecution (Machine Event Frame Function Resource : Type) where
  step : Machine → Event → Machine → Prop
  active : Machine → Frame → Prop
  invokes : Machine → Event → Machine → Frame → Frame → Function → Resource → Prop
  nonReentrantFunction : Function → Prop

structure ConcurrentInvocation (Machine Event Frame Function Resource : Type)
    extends InvocationExecution Machine Event Frame Function Resource where
  competing : Machine → Frame → Frame → Prop
  influences : Machine → Event → Machine → Frame → Resource → Prop

structure NestedInvocation (Machine Event Frame Function Resource Value : Type)
    extends InvocationExecution Machine Event Frame Function Resource where
  within : Machine → Frame → Frame → Prop
  believedReentrant : Frame → Function → Prop
  expectsUnchanged : Machine → Frame → Function → Resource → Prop
  value : Machine → Resource → Value
  effectBy : Machine → Event → Machine → Frame → Resource → Prop

end CWE
