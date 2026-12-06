import Vulnology.Theories.Material
import Vulnology.CWE.StrutsMemberVisibility
import Vulnology.CWE.StrutsJavaClass
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.MemberSource

abbrev Report := JavaClass.Report

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : JavaObjectMethod.Compiler
  site : Nat
  used : Option Bool
  deriving Lean.FromJson

inductive Error where
  | classReceipt (error : JavaClass.Error) | differentField | missingUse
  deriving DecidableEq

structure Observation where
  field : MemberField String
  visibility : Option Encapsulation.Visibility
  used : Bool
  form : Bool

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  match JavaClass.inspect r source sr rr a.reportRevision a.compiler with
  | .error e => throw (.classReceipt e)
  | .ok _ => pure ()
  let some f := r.fields.find? (·.site == a.site) | throw .differentField
  if a.scope.language != "java" || a.scope.revision != sr || a.scope.callable != r.qualified ++ "." ++ f.name then
    throw .differentField
  let some used := a.used | throw .missingUse
  let visibility ← match f.access with
    | "private" => pure (some Encapsulation.Visibility.privateAccess)
    | "protected" => pure (some .protectedAccess)
    | "public" => pure (some .publicAccess)
    | "" => pure none
    | _ => throw (.classReceipt .invalidField)
  return ⟨⟨r.qualified,f.staticFlag,f.finalFlag⟩,visibility,used,r.isActionForm⟩

def meaning (e : Observation) := NonPrivateFieldInUsedActionForm (fun _ => e.used = true)
  (fun _ => e.form = true) e.field e.visibility

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := meaning
  decideMeaning e := inferInstanceAs (Decidable (e.used = true ∧ e.form = true ∧ e.visibility ≠ some .privateAccess))

end CWE.Struts.MemberSource
