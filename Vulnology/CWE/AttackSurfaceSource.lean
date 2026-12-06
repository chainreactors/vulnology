import Vulnology.Theories.Material
import Vulnology.CWE.CWE1125ExcessiveAttackSurface

namespace CWE.AttackSurface.Source

structure ExportedInterface where
  id : String
  kind : String
  reachability : String
  deriving Lean.FromJson

structure Manifest where
  format : String
  scope : String
  interfaces : List ExportedInterface
  deriving Lean.FromJson

structure Weight where
  kind : String
  amount : Nat
  deriving Lean.FromJson

structure Policy where
  format : String
  scope : String
  weights : List Weight
  maximum : Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (format : String)
  | scopeMismatch (manifest policy : String)
  | invalidReachability (id observed : String)
  | measurement (failure : AttackSurface.Error String String)
  deriving DecidableEq

def Policy.approved (policy : Policy) : Approval String :=
  ⟨policy.weights.map fun weight => (weight.kind, weight.amount), policy.maximum⟩

def Manifest.decode (manifest : Manifest) : Except Error (List (Interface String String)) :=
  manifest.interfaces.mapM fun item => do
    let observed ← match item.reachability with
      | "disabled" => pure Reachability.disabled
      | "internal" => pure Reachability.internalOnly
      | "boundary" => pure Reachability.reachesBoundary
      | "unknown" => pure Reachability.unknown
      | other => throw (.invalidReachability item.id other)
    return ⟨item.id, item.kind, observed⟩

def measureManifest (policy : Policy) (manifest : Manifest) : Except Error Nat := do
  if manifest.format != "witness-boundary-inventory/1" then throw (.wrongFormat manifest.format)
  if policy.format != "witness-boundary-approval/1" then throw (.wrongFormat policy.format)
  if manifest.scope != policy.scope then throw (.scopeMismatch manifest.scope policy.scope)
  let interfaces ← manifest.decode
  (measure policy.approved interfaces).mapError .measurement

end CWE.AttackSurface.Source
