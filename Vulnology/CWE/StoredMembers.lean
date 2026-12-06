import Vulnology.Theories.Material
import Vulnology.CWE.MemberSerialization

namespace CWE.StoredMembers

inductive Membership where | instanceFields | streamFields
  deriving Lean.FromJson, DecidableEq
inductive Subject where | declaredType | initialValue
  deriving Lean.FromJson, DecidableEq

structure Policy where
  storable : Bool
  membership : Membership
  subject : Subject
  deriving Lean.FromJson

structure Member where
  site : Nat
  instanceField : Bool
  streamField : Bool
  typeWritable : Bool
  present : Bool
  valueWritable : Bool
  deriving DecidableEq

structure Evidence where
  serializable : Bool
  members : List Member
  policy : Policy

def Policy.includes (p : Policy) (m : Member) : Bool :=
  (match p.membership with | .instanceFields => m.instanceField | .streamFields => m.streamField) &&
    (match p.subject with | .declaredType => true | .initialValue => m.present)

def Policy.writable (p : Policy) (m : Member) : Bool := match p.subject with
  | .declaredType => m.typeWritable
  | .initialValue => m.valueWritable

def Evidence.model (e : Evidence) : MemberSerialization Unit Member where
  inProduct _ := True
  storable _ := e.policy.storable = true
  serializable _ := e.serializable = true
  contains _ m := m ∈ e.members ∧ e.policy.includes m = true
  writable m := e.policy.writable m = true

def Evidence.meaning (e : Evidence) := SerializableElementContainingNonSerializableMembers e.model ()
def Evidence.missing (e : Evidence) := e.members.filter (fun m => e.policy.includes m && !e.policy.writable m)
/-- Java default serialization visits the present values of persistent instance fields. -/
def defaultStreamValues : Policy := ⟨true,.streamFields,.initialValue⟩

def defaultWritable (eligible : Bool) (members : List Member) : Bool :=
  eligible && (Evidence.mk eligible members defaultStreamValues).missing.isEmpty

def Evidence.eligible (e : Evidence) := e.serializable && e.policy.storable
def Evidence.test (e : Evidence) := e.eligible && !e.missing.isEmpty

theorem Evidence.correct (e : Evidence) : e.test = true ↔ e.meaning := by
  simp [test, eligible, missing, List.filter_eq_nil_iff, meaning, SerializableElementContainingNonSerializableMembers,
    model, and_assoc]

/-- The declared information and the selected stored instance need not have the same verdict.
The unsupported type is declared on a persistent slot whose value is null. -/
theorem absent_value_boundary :
    ∃ members, (Evidence.mk true members ⟨true, .streamFields, .declaredType⟩).meaning ∧
      ¬ (Evidence.mk true members ⟨true, .streamFields, .initialValue⟩).meaning := by
  refine ⟨[⟨1, true, true, false, false, true⟩], (Evidence.correct _).mp rfl, ?_⟩
  intro bad
  exact Bool.noConfusion ((Evidence.correct _).mpr bad)

end CWE.StoredMembers
