namespace CWE

/-- For each supported deployment and input, the two execution relations
differ only in the availability of the named runtime support component.
The relation denotes the possibility of executing the product's code. -/
structure GeneratedRuntime (Artifact Component Environment : Type) where
  used : Artifact → Prop
  generated : Artifact → Prop
  runtimeSupport : Component → Prop
  inScope : Artifact → Component → Environment → Prop
  executes : Artifact → Component → Environment → Bool → Prop

def RelianceOnRuntimeComponentInGeneratedCode (m : GeneratedRuntime A C E) (a : A) (c : C) : Prop :=
  m.used a ∧ m.generated a ∧ m.runtimeSupport c ∧
    (∃ e, m.inScope a c e ∧ m.executes a c e true) ∧
    ∀ e, m.inScope a c e → ¬ m.executes a c e false

namespace GeneratedRuntime

theorem independent_execution {m : GeneratedRuntime A C E} {a c e}
    (inside : m.inScope a c e) (ran : m.executes a c e false) :
    ¬ RelianceOnRuntimeComponentInGeneratedCode m a c :=
  fun dependent => dependent.2.2.2.2 e inside ran

theorem unrelated_failure {m : GeneratedRuntime A C E} {a c}
    (unusable : ∀ e, m.inScope a c e → ¬ m.executes a c e true) :
    ¬ RelianceOnRuntimeComponentInGeneratedCode m a c := by
  rintro ⟨_, _, _, ⟨e, inside, ran⟩, _⟩
  exact unusable e inside ran

end GeneratedRuntime
end CWE
