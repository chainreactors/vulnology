namespace CWE

variable {F M : Type}

inductive AssociatedMethod where
  | copy | constructor | other
  deriving DecidableEq

/-- Each field has its own associated operations. A copy operation attached to
another field cannot discharge this field's requirement. -/
structure DataMember (Field Method : Type) where
  field : Field
  pointer : Bool
  operations : List (Method × AssociatedMethod)
  deriving DecidableEq

def DataMember.unmanaged (m : DataMember F M) : Bool :=
  m.pointer && m.operations.all (fun op => op.2 == .other)

def PointerWithoutCopyOrConstructor (members : List (DataMember F M)) : Prop :=
  ∃ m ∈ members, m.pointer = true ∧ ∀ op ∈ m.operations, op.2 ≠ .copy ∧ op.2 ≠ .constructor

instance [DecidableEq F] [DecidableEq M] (members : List (DataMember F M)) :
    Decidable (PointerWithoutCopyOrConstructor members) := by unfold PointerWithoutCopyOrConstructor; infer_instance

theorem DataMember.unmanaged_iff (m : DataMember F M) : m.unmanaged = true ↔
    m.pointer = true ∧ ∀ op ∈ m.operations, op.2 ≠ .copy ∧ op.2 ≠ .constructor := by
  have role (op : M × AssociatedMethod) : (op.2 == .other) = true ↔
      op.2 ≠ .copy ∧ op.2 ≠ .constructor := by cases op with | mk _ k => cases k <;> simp
  simp [unmanaged, List.all_eq_true, role]

end CWE
