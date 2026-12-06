namespace CWE

/-- State identifies a product or user state item. Access and permission
concern the same location, actor and operation at that observation. -/
structure StoredState (Occurrence State Location Actor Operation : Type) where
  stored : Occurrence → State → Location → Prop
  critical : Occurrence → State → Prop
  accessible : Occurrence → Location → Actor → Operation → Prop
  permitted : Occurrence → Location → Actor → Operation → Option Bool

def StoredState.exposed (m : StoredState O D L A B) (o : O) (d : D) (l : L) (a : A) (b : B) : Prop :=
  m.stored o d l ∧ m.critical o d ∧ m.accessible o l a b ∧ m.permitted o l a b = some false

def ExternalControlOfCriticalStateData (m : StoredState O D L A B) (o : O) : Prop :=
  ∃ d l a b, m.exposed o d l a b

/-- The possible consequence in the extended description has additional
evidence: a replacement, its detection result and the decisions for each
value in the same context. -/
structure StateRevision (Occurrence State Location Actor Operation Value Decision : Type) where
  replaced : Occurrence → State → Location → Actor → Operation → Value → Value → Prop
  detected : Occurrence → State → Location → Value → Value → Option Bool
  decision : Occurrence → State → Location → Value → Option Decision

def StoredState.hiddenEffect (m : StoredState O D L A B) (v : StateRevision O D L A B V X) (o : O) : Prop :=
  ∃ d l a b old new left right, m.exposed o d l a b ∧ v.replaced o d l a b old new ∧ old ≠ new ∧
    v.detected o d l old new = some false ∧ v.decision o d l old = some left ∧
    v.decision o d l new = some right ∧ left ≠ right

theorem StoredState.of_hidden {m : StoredState O D L A B} {v : StateRevision O D L A B V X} {o : O}
    (effect : m.hiddenEffect v o) : ExternalControlOfCriticalStateData m o := by
  obtain ⟨d,l,a,b,_,_,_,_,observed,_⟩ := effect
  exact ⟨d,l,a,b,observed⟩

theorem StoredState.no_access {m : StoredState O D L A B} {o : O}
    (closed : ∀ d l a b, m.stored o d l → m.critical o d → m.permitted o l a b = some false → ¬ m.accessible o l a b) :
    ¬ ExternalControlOfCriticalStateData m o := by
  rintro ⟨d,l,a,b,stored,critical,access,denied⟩
  exact closed d l a b stored critical denied access

end CWE
