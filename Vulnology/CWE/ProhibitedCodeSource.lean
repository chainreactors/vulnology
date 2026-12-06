import Vulnology.Theories.Material
import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace CWE.ProhibitedCode.Source

inductive CodeKind where
  | function
  | library
  | component
  deriving DecidableEq

structure Code where
  kind : CodeKind
  qualified_name : String
  revision : String
  deriving DecidableEq

structure Identity where
  kind : String
  qualified_name : String
  revision : String
  deriving Lean.FromJson

structure Event where
  site : String
  code : Identity
  deriving Lean.FromJson

structure Inventory where
  format : String
  scope : String
  declared : List Identity
  uses : List Event
  deriving Lean.FromJson

structure Rule where
  code : Identity
  decision : String
  deriving Lean.FromJson

structure Approval where
  format : String
  scope : String
  rules : List Rule
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (observed : String)
  | scopeMismatch (inventory approval : String)
  | invalidKind (observed : String)
  | invalidDecision (observed : String)
  | missingIdentity
  | missingSite
  deriving DecidableEq

def Identity.decode (identity : Identity) : Except Error Code := do
  if identity.qualified_name.isEmpty || identity.revision.isEmpty then throw .missingIdentity
  let kind ← match identity.kind with
    | "function" => pure CodeKind.function
    | "library" => pure CodeKind.library
    | "component" => pure CodeKind.component
    | unknown => throw (.invalidKind unknown)
  return ⟨kind, identity.qualified_name, identity.revision⟩

def Approval.policy (approval : Approval) : Except Error (Policy String Code) := do
  if approval.format != "witness-prohibited-code-policy/1" then throw (.wrongFormat approval.format)
  let rules ← approval.rules.mapM fun rule => do
    let identity ← rule.code.decode
    let decision ← match rule.decision with
      | "permitted" => pure Decision.permitted
      | "prohibited" => pure Decision.prohibited
      | unknown => throw (.invalidDecision unknown)
    return (identity, decision)
  return ⟨approval.scope, rules⟩

/-- Declared-but-unused code supplies no events. A source producer must identify
actual resolved invocations, loads or uses, before constructing this inventory. -/
def Inventory.observed (inventory : Inventory) (approvedScope : String) : Except Error (List (Use String String Code)) := do
  if inventory.format != "witness-resolved-code-uses/1" then throw (.wrongFormat inventory.format)
  if inventory.scope != approvedScope then throw (.scopeMismatch inventory.scope approvedScope)
  inventory.uses.mapM fun event => do
    if event.site.isEmpty then throw .missingSite
    return ⟨inventory.scope, event.site, ← event.code.decode⟩

end CWE.ProhibitedCode.Source
