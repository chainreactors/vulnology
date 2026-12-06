/-! Shared identity and scope of exceptional conditions. `holds` describes the
condition, independently of detection, anticipation and handling. Site includes
the execution context and occurrence identity. Unusualness is host-approved. -/
namespace CWE

structure ExceptionalConditions (Site : Type u) (Condition : Type v) where
  inScope : Site → Prop
  reached : Site → Prop
  unusual : Site → Condition → Prop
  holds : Site → Condition → Prop

end CWE
