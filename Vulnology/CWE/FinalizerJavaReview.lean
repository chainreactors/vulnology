import Vulnology.Theories.Material
import Vulnology.CWE.JavaObjectMethod

namespace CWE.FinalizerJava

open JavaObjectMethod

structure Review extends Approval where
  inProduct : Option Bool
  deriving Lean.FromJson

inductive Error where
  | compiler (reason : JavaObjectMethod.Error) | missingProduct | outsideProduct | wrongDeclaration
  | differentCalls | invalidReceiver | unknownApplicability
  deriving DecidableEq

def Review.checkProduct (review : Review) (method : Symbol) : Except Error Unit := do
  let included ← CheckedInput.require .missingProduct review.inProduct
  if !included then throw .outsideProduct
  if method.name != "finalize" then throw .wrongDeclaration

end CWE.FinalizerJava
