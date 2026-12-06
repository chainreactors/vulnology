/-! Domain-independent actual calculations and their independently approved
correctness/use contracts. Source interpretation binds produced values to
real operations; the generic contract does not infer execution from reports. -/
namespace CWE

universe u v

inductive SensitiveUse where
  | securityDecision
  | resourceManagement
  deriving DecidableEq

structure Calculation (Request : Type u) (Result : Type v) where
  inScope : Request → Prop
  produced : Request → Result → Prop
  correct : Request → Result → Prop
  consumed : Request → Result → SensitiveUse → Prop

def Calculation.fromReturn (returned : Option Value) (approved : Value → Prop)
    (used : Value → SensitiveUse → Prop) : Calculation Unit Value where
  inScope _ := True
  produced _ value := returned = some value
  correct _ := approved
  consumed _ := used

abbrev Calculation.reindex (m : Calculation Request Result) (project : Other → Request) :
    Calculation Other Result where
  inScope := fun request => m.inScope (project request)
  produced := fun request => m.produced (project request)
  correct := fun request => m.correct (project request)
  consumed := fun request => m.consumed (project request)

end CWE
