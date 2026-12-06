/-! A producer reports an actual execution result; a consumer acts on that
report. Call binds producer, consumer, version and execution context. `consumed`
is an actual action witness, while `response` is the same deterministic response
semantics used for the actual and counterfactual correct status. Multiple status
codes may truthfully describe the same result. -/
namespace CWE

structure OutcomeReporting (Call : Type u) (Result : Type v) (Status : Type w) (Behavior : Type x) where
  inScope : Call → Prop
  executed : Call → Result → Prop
  reported : Call → Result → Status → Prop
  accurate : Call → Result → Status → Prop
  consumed : Call → Status → Behavior → Prop
  response : Call → Status → Behavior
  intended : Call → Result → Behavior → Prop

end CWE
