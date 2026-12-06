import Vulnology.Theories.Material
import Vulnology.Theories.SourceFlowEvidence
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceBracedBody

namespace SourceBindingUses

inductive Kind where | condition | read | write
  deriving DecidableEq, Lean.FromJson

structure Use extends CWE.SourceFlow.Access where
  kind : Kind
  statement : Nat
  deriving DecidableEq, Lean.FromJson

abbrev Use.key (u : Use) := (u.site, u.kind)

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  uses : List Use
  deriving Lean.FromJson

structure Target where
  binding : Nat
  name : String
  deriving DecidableEq, Lean.FromJson

inductive Error where
  | wrongFormat | wrongScope | wrongRevision | unsupportedLanguage | invalidBody
  | invalidDeclaration | missingBinding | invalidUse (site : Nat) | duplicateUse
  deriving DecidableEq

/-- The compiler owns name resolution and completeness. Recheck the body,
declaration and every selected occurrence against the original source bytes. -/
def Report.selectInventory (r : Report) (scope : SourcePolicy.Scope) (source : String) (t : Target) :
    Except Error (List Use) := do
  if r.language != scope.language || r.function != scope.callable then throw .wrongScope
  if r.source_sha256 != scope.revision then throw .wrongRevision
  if r.language != "typescript" && r.language != "go" then throw .unsupportedLanguage
  if !(SourceByteSpan.mk r.start_byte r.end_byte).bracedBody source then throw .invalidBody
  if !SourceByteSpan.identifier source t.binding t.name then throw .invalidDeclaration
  let selected := r.uses.filter (·.binding == t.binding)
  if selected.isEmpty then throw .missingBinding
  if !(selected.map Use.key).Nodup then throw .duplicateUse
  for u in selected do
    if !(r.start_byte ≤ u.statement && u.statement ≤ u.site &&
        u.site + t.name.utf8ByteSize ≤ r.end_byte && SourceByteSpan.identifier source u.site t.name) then
      throw (.invalidUse u.site)
  return selected

def Report.select (r : Report) (scope : SourcePolicy.Scope) (source : String) (t : Target) :
    Except Error (List Use) :=
  if r.format == "witness-binding-uses-source/2" then r.selectInventory scope source t else .error .wrongFormat

end SourceBindingUses
