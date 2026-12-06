import Vulnology.Theories.Material
import Vulnology.CWE.StrutsBeanRegistration
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.JavacIdentity

namespace CWE.Struts.RegisteredClass

structure Project (Receipt : Type) where
  receipt : Receipt
  moduleXML : String
  moduleRevision : String

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : JavaObjectMethod.Compiler
  declaration : BeanRegistration.Declaration
  deriving Lean.FromJson

inductive Error where
  | differentClass | registration (reason : BeanRegistration.Error)
  deriving DecidableEq

def Review.read (a : Review) (owner sr xml moduleRevision : String) : Except Error String := do
  if a.scope.revision != sr || a.scope.language != "java" || a.scope.callable != owner then throw .differentClass
  let declared ← (BeanRegistration.read a.declaration xml moduleRevision).mapError Error.registration
  if declared != owner then throw .differentClass
  return declared

end CWE.Struts.RegisteredClass
