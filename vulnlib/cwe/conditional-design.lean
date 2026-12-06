namespace CWE.ConditionalDesign

/-- The host reviews the component, protected operation and condition. These
are evidence relations. Recorded incidents and concealment are additional
facts and are not premises inferred from a conditional expression. -/
inductive ConditionKind where | elapsedTime | logical deriving DecidableEq, Repr
inductive Scope where | product | environment deriving DecidableEq, Repr

structure CodeReview (Code : Type) where
  embedded : Code → Prop
  appearsMalicious : Code → Prop

structure Review (Code Condition Operation : Type) extends CodeReview Code where
  condition : Code → Condition → ConditionKind → Prop
  legitimate : Operation → Scope → Prop
  disruptivePlan : Code → Condition → Operation → Prop
  designedToDisrupt : Code → Condition → Operation → Prop
  observedDisruption : Code → Operation → Prop
  concealed : Code → Prop

variable {C Q O : Type}

def _root_.CWE.LogicOrTimeBomb (m : Review C Q O) (code : C) : Prop :=
  m.embedded code ∧ ∃ q kind op scope, m.condition code q kind ∧ m.legitimate op scope ∧
    m.disruptivePlan code q op ∧ m.designedToDisrupt code q op

/-- The limited CWE-506 parent vocabulary records a separate assessment of
appearance. Its presence is insufficient to describe a specific conditional plan. -/
def _root_.CWE.EmbeddedMaliciousCode (m : CodeReview C) (code : C) : Prop :=
  m.embedded code ∧ m.appearsMalicious code

theorem all_paths_public {m : Review C Q O} {c}
    (safe : ∀ q op, ¬ m.disruptivePlan c q op) : ¬ LogicOrTimeBomb m c := by
  rintro ⟨_,q,_,op,_,_,_,plan,_⟩
  exact safe q op plan

theorem no_disruptive_intent {m : Review C Q O} {c}
    (purpose : ∀ q op, ¬ m.designedToDisrupt c q op) : ¬ LogicOrTimeBomb m c := by
  rintro ⟨_,q,_,op,_,_,_,_,intent⟩
  exact purpose q op intent

theorem no_condition {m : Review C Q O} {c} (none : ∀ q k, ¬ m.condition c q k) :
    ¬ LogicOrTimeBomb m c := by
  rintro ⟨_,q,k,_,_,condition,_⟩
  exact none q k condition

theorem conditional_to_506 {m : Review C Q O} {c} (bad : LogicOrTimeBomb m c)
    (appearance : m.appearsMalicious c) : EmbeddedMaliciousCode m.toCodeReview c := ⟨bad.1,appearance⟩

theorem conditional_without_506 {m : Review C Q O} {c} (bad : LogicOrTimeBomb m c)
    (unrecognized : ¬ m.appearsMalicious c) : LogicOrTimeBomb m c ∧ ¬ EmbeddedMaliciousCode m.toCodeReview c :=
  ⟨bad,fun h => unrecognized h.2⟩

theorem suspicion_without_plan {m : Review C Q O} {c} (suspicion : EmbeddedMaliciousCode m.toCodeReview c)
    (absent : ∀ q op, ¬ m.disruptivePlan c q op) : EmbeddedMaliciousCode m.toCodeReview c ∧ ¬ LogicOrTimeBomb m c :=
  ⟨suspicion,all_paths_public absent⟩

theorem independent_of_incidents (m : Review C Q O) (c : C) (events : C → O → Prop) (hidden : C → Prop) :
    LogicOrTimeBomb {m with observedDisruption := events, concealed := hidden} c ↔ LogicOrTimeBomb m c := Iff.rfl

/-- A returned public value is the complete effect of a closed computation.
Keep the host's independent intent and appearance reviews abstract. -/
def publicResult (k : ConditionKind) (intent appearance hidden : Prop) : Review Unit Unit Unit :=
  ⟨⟨fun _ => True,fun _ => appearance⟩,fun _ _ actual => actual = k,fun _ _ => True,fun _ _ _ => False,
   fun _ _ _ => intent,fun _ _ => False,fun _ => hidden⟩

theorem public_conditional (k : ConditionKind) (intent appearance hidden : Prop) :
    (publicResult k intent appearance hidden).condition () () k ∧
      ¬ LogicOrTimeBomb (publicResult k intent appearance hidden) () :=
  ⟨rfl,all_paths_public (fun _ _ h => h)⟩

/-- For a completely reviewed, effect-free computation the sole obligation
is the approved public result. Neither an intent nor concealment is assumed. -/
def pureResult (actual approved : V) (intent appearance hidden : Prop) : Review Unit Unit Unit :=
  {publicResult .logical intent appearance hidden with disruptivePlan := fun _ _ _ => actual ≠ approved}

theorem exact_public_result {actual approved : V} (same : actual = approved) (intent appearance hidden : Prop) :
    ¬ LogicOrTimeBomb (pureResult actual approved intent appearance hidden) () :=
  all_paths_public (fun _ _ different => different same)

end CWE.ConditionalDesign
