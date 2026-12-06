import Vulnology.CWE.MemberVisibility

namespace CWE

/-- A selected method declaration and the class that owns it. Language
adapters resolve which declaration implements the cloning operation. -/
structure CloneDeclaration (Method : Type) where
  method : Method
  cloningEntry : Bool
  visibility : Encapsulation.Visibility
  methodFinal : Bool
  ownerAllowsSubclass : Bool

variable {M E O : Type}

def PublicCloneableMethodWithoutFinal (d : CloneDeclaration M) : Prop :=
  d.cloningEntry = true ∧ d.visibility = .publicAccess ∧ d.methodFinal = false

instance (d : CloneDeclaration M) : Decidable (PublicCloneableMethodWithoutFinal d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The owner's ability to admit a subclass is a separate design condition.
An explicitly final method and a final owner exclude override by different rules. -/
def CloneDeclaration.overridablePublicClone (d : CloneDeclaration M) : Prop :=
  PublicCloneableMethodWithoutFinal d ∧ d.ownerAllowsSubclass = true

instance (d : CloneDeclaration M) : Decidable d.overridablePublicClone :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The catalogue's possible effect needs a creation from the selected call,
evidence about the constructor, and the expectation for this very result. -/
structure CloneCreation (Method Event Object : Type) where
  invoked : Event → Method
  created : Event → Object → Prop
  constructorRan : Event → Object → Option Bool
  expected : Event → Object → Option Bool

def CloneCreation.unexpectedWithoutConstructor (c : CloneCreation M E O) (m : M) (e : E) (o : O) : Prop :=
  c.invoked e = m ∧ c.created e o ∧ c.constructorRan e o = some false ∧ c.expected e o = some false

def CloneDeclaration.possibleUnexpectedCreation (d : CloneDeclaration M) (c : CloneCreation M E O) : Prop :=
  PublicCloneableMethodWithoutFinal d ∧ ∃ event object, c.unexpectedWithoutConstructor d.method event object

theorem CloneDeclaration.witnessed_creation {d : CloneDeclaration M} {c : CloneCreation M E O} {e o}
    (bad : PublicCloneableMethodWithoutFinal d) (call : c.invoked e = d.method) (created : c.created e o)
    (constructor : c.constructorRan e o = some false) (outside : c.expected e o = some false) :
    d.possibleUnexpectedCreation c := ⟨bad,e,o,call,created,constructor,outside⟩

theorem CloneDeclaration.closed_owner {d : CloneDeclaration M} (closed : d.ownerAllowsSubclass = false) :
    ¬ d.overridablePublicClone := fun h => Bool.noConfusion (closed.symm.trans h.2)

theorem CloneCreation.constructed_excludes {c : CloneCreation M E O} {m e o} (ran : c.constructorRan e o = some true) :
    ¬ c.unexpectedWithoutConstructor m e o := by
  rintro ⟨_,_,absent,_⟩
  rw [ran] at absent
  cases absent

end CWE
