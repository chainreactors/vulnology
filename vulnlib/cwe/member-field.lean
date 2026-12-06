namespace CWE

/-- These modifiers describe a field binding. A final field may reference a mutable value. -/
structure MemberField (Class : Type) where
  owner : Class
  isStatic : Bool
  isFinal : Bool

def MemberField.mutableStatic (f : MemberField Class) : Bool := f.isStatic && !f.isFinal

end CWE
