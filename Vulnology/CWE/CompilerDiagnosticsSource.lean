import Vulnology.Theories.Material
import Vulnology.CWE.CWE1127InsufficientCompilerDiagnostics

namespace CWE.CompilerDiagnostics.Source

structure Setting where
  name : String
  level : String
  deriving Lean.FromJson

structure Build where
  format : String
  scope : String
  invoked : Bool
  effective : List Setting
  deriving Lean.FromJson

structure Policy where
  format : String
  scope : String
  required : List Setting
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (format : String)
  | invalidLevel (diagnostic level : String)
  | observation (failure : CompilerDiagnostics.Error String)
  deriving DecidableEq

def Setting.decode (setting : Setting) : Except Error (String × Level) := do
  let level ← match setting.level with
    | "disabled" => pure Level.disabled
    | "warning" => pure Level.warning
    | "error" => pure Level.error
    | unresolved => throw (.invalidLevel setting.name unresolved)
  return (setting.name, level)

def Policy.approved (policy : Policy) : Except Error (Approval String String) := do
  if policy.format != "witness-compiler-diagnostics-approval/1" then throw (.wrongFormat policy.format)
  return ⟨policy.scope, ← policy.required.mapM Setting.decode⟩

def Build.observed (build : Build) : Except Error (Option (Compilation String String)) := do
  if build.format != "witness-compiler-diagnostics-observation/1" then throw (.wrongFormat build.format)
  let settings ← build.effective.mapM Setting.decode
  return if build.invoked then some ⟨build.scope, settings⟩ else none

def assess (policy : Policy) (build : Build) : Except Error (List String) := do
  let approved ← policy.approved
  let observed ← build.observed
  (belowRequired approved observed).mapError Error.observation

end CWE.CompilerDiagnostics.Source
