namespace CWE

/-- Operations belong to an independently specified protocol. An implementation
can supply an operation through a method, a free function or a registered
adapter associated with this element. -/
structure AssociatedOperations (Element Operation Implementation : Type) where
  selected : Element → Operation → Prop
  provides : Element → Operation → Implementation → Prop

def AssociatedOperations.available (m : AssociatedOperations E O I) (e : E) (o : O) : Prop :=
  ∃ impl, m.provides e o impl

/-- CWE-1066. Any associated serializer suffices for a serializable element. -/
def MissingSerializationMethod (m : AssociatedOperations E O I) (contains serializable : E → Prop) (e : E) : Prop :=
  contains e ∧ serializable e ∧ ¬ ∃ o, m.selected e o ∧ m.available e o

/-- CWE-1097. Every comparison operation necessary for this use must be
available for the storable element. -/
def MissingStorableComparison (m : AssociatedOperations E O I) (used storable : E → Prop) (e : E) : Prop :=
  used e ∧ storable e ∧ ∃ o, m.selected e o ∧ ¬ m.available e o

theorem associated_serializer_excludes_1066 {m : AssociatedOperations E O I} {e o impl}
    (selected : m.selected e o) (supplied : m.provides e o impl) (contains serializable) :
    ¬ MissingSerializationMethod m contains serializable e :=
  fun h => h.2.2 ⟨o, selected, impl, supplied⟩

theorem complete_controls_exclude_1097 {m : AssociatedOperations E O I} {e}
    (complete : ∀ o, m.selected e o → m.available e o) (used storable) :
    ¬ MissingStorableComparison m used storable e := by
  rintro ⟨_, _, o, selected, missing⟩
  exact missing (complete o selected)

end CWE
