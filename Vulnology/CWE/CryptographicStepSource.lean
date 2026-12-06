import Vulnology.Theories.Material
import Vulnology.CWE.CryptographicStepPad
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CryptographicSteps.Source

open PythonSource.FunctionReceipt

structure Receipt extends Header where
  positions : List Nat
  outputs : List (List Nat)
  deriving Lean.FromJson

structure Review extends Approval where
  scheme : String
  reference : String
  uniformFreshPad : Option Bool
  promisesSecrecy : Option Bool
  messages : Option (List Nat)
  deriving Lean.FromJson

inductive Error where
  | function (cause : PythonSource.FunctionReceipt.Error) | unsupportedBody | differentOutputs
  | differentScheme | unknownKeyLaw | unsupportedKeyLaw | unknownPromise | unknownMessages
  deriving DecidableEq

open TwoBitPad

private def Receipt.matches (r : Receipt) (src : String) := Id.run do
  let [label,pad] := r.parameters | return false
  if ![[],[0],[1],[0,1]].contains r.positions then return false
  let parts := r.positions.map (fun n => " ^ (" ++ pad ++ " & " ++ toString (2 ^ n) ++ ")")
  return src == "def " ++ r.entry ++ "(" ++ label ++ ", " ++ pad ++ "):\n    return " ++ label ++ String.join parts ++ "\n"

def rule : SourceInspection.Rule Receipt Review Error Configuration where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-crypto-step/1" src sr rr a.toApproval).mapError Error.function
    if !r.matches src then throw .unsupportedBody
    if r.outputs != table r.positions then throw .differentOutputs
    if a.scheme != "two-bit-one-time-pad/1" || a.reference.toList.all Char.isWhitespace then throw .differentScheme
    let uniform ← CheckedInput.require .unknownKeyLaw a.uniformFreshPad
    if !uniform then throw .unsupportedKeyLaw
    let promise ← CheckedInput.require .unknownPromise a.promisesSecrecy
    let domain ← CheckedInput.require .unknownMessages a.messages
    if domain.isEmpty || !domain.Nodup || !domain.all alphabet.contains then throw .unknownMessages
    return ⟨r.positions,domain,promise⟩
  meaning e := MissingCryptographicStep e.model
  decideMeaning _ := inferInstance

end CWE.CryptographicSteps.Source
