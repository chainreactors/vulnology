namespace CWE

/-- The occurrence fixes the extraction path and namespace. The admitted domain
describes the names accepted by its guard under the same input contract. -/
structure NameExtraction (Occurrence Name Variable : Type) where
  externalOperand : Occurrence → Name → Prop
  assigned : Occurrence → Name → Variable → Prop
  guarded : Occurrence → Prop
  admits : Occurrence → Name → Prop
  valid : Occurrence → Name → Prop

def NameExtraction.validated (m : NameExtraction O N V) (o : O) (n : N) : Prop :=
  m.guarded o ∧ m.admits o n ∧ ∀ candidate, m.admits o candidate → m.valid o candidate

/-- CWE-621. Scope is the actual variable into which information is extracted. -/
def VariableExtractionError (m : NameExtraction O N V) (o : O) (n : N) (v : V) : Prop :=
  m.externalOperand o n ∧ m.assigned o n v ∧ ¬ m.validated o n

theorem NameExtraction.unguarded {m : NameExtraction O N V} {o n v}
    (external : m.externalOperand o n) (assigned : m.assigned o n v) (absent : ¬ m.guarded o) :
    VariableExtractionError m o n v := ⟨external, assigned, fun valid => absent valid.1⟩

theorem NameExtraction.admits_invalid {m : NameExtraction O N V} {o n v candidate}
    (external : m.externalOperand o n) (assigned : m.assigned o n v)
    (admitted : m.admits o candidate) (invalid : ¬ m.valid o candidate) :
    VariableExtractionError m o n v :=
  ⟨external, assigned, fun checked => invalid (checked.2.2 candidate admitted)⟩

end CWE
