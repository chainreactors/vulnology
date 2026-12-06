import Lean

namespace Vulnology.Core

open Lean Elab Command

/-- Standard Lean 4 axioms permitted in verified vulnerability proofs.
    Explicitly excludes `sorryAx`, custom axioms, `Lean.ofReduceBool`, and `Lean.trustCompiler`. -/
def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail elaboration if `id` depends on any axiom outside `allowedAxioms`. -/
elab "#audit_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| Lean.collectAxioms name
  let forbidden := axioms.toList.filter fun ax => !allowedAxioms.contains ax
  if !forbidden.isEmpty then
    throwError "forbidden axioms in {name}: {forbidden}"

end Vulnology.Core
