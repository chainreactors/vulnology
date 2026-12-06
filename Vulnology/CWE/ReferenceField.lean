import Vulnology.CWE.MemberField
import Vulnology.CWE.MemberVisibility

namespace CWE

/-- A field declaration and the object, if any, to which this binding refers.
An operation changes the contents of that same object. Its input can include
the caller and access path. Visibility none denotes package access. -/
structure ReferenceField (Class Object Input Value : Type) extends MemberField Class where
  visibility : Option Encapsulation.Visibility
  arrayType : Bool
  referent : Option Object
  before : Object → Value
  after : Object → Input → Option Value

def ReferenceField.change (f : ReferenceField C O I V) (o : O) : Prop :=
  ∃ i v, f.after o i = some v ∧ v ≠ f.before o

def ReferenceField.classConstant (f : ReferenceField C O I V) : Prop :=
  f.isStatic = true ∧ f.isFinal = true

end CWE
