import Vulnology.CWE.EditionPublication
import Vulnology.CWE.AssumedConstant

namespace CWE.EditionSubmission

structure Observation where
  issued : String
  offered : Option String
  admitted : Option String
  baseline : String
  effective : String
  fixed : Bool
  feasible : Bool
  cookie : Bool

def Observation.element (e : Observation) : AssumedConstant Unit String :=
  ⟨e.fixed = true,e.issued,fun _ => e.feasible = true⟩

theorem Observation.published_change (o : Observation) (result : String) :
    o.element.changed (fun _ v => some result = some v) ↔
      o.fixed = true ∧ o.feasible = true ∧ result ≠ o.issued := by
  simp [AssumedConstant.changed, Observation.element]

def observe (r : Receipt) (src sr rr : String) (a : Review) : Except Error Observation := do
  let p ← publication r src sr rr a
  return ⟨r.issued,p.offered,p.submitted.admitted,p.reference.effective,p.submitted.effective,
    ← required "fixed" a.fixed,← required "feasible" a.feasible,p.cookie⟩

end CWE.EditionSubmission
