namespace CWE

/-- CPU work for comparable implementations on the same workload and under the
same cost model. The developer determines which alternatives meet their needs.
The mathematical cost function describes a fully specified workload. -/
structure CPUComputation (Workload Algorithm : Type) where
  performed : Workload → Algorithm → Prop
  available : Workload → Algorithm → Prop
  meetsNeeds : Workload → Algorithm → Prop
  cpuWork : Workload → Algorithm → Nat

def CPUComputation.Improvement (c : CPUComputation Workload Algorithm)
    (w : Workload) (current alternative : Algorithm) : Prop :=
  c.available w alternative ∧ c.meetsNeeds w alternative ∧
  c.cpuWork w alternative < c.cpuWork w current

def InefficientCPUComputation (c : CPUComputation Workload Algorithm) (w : Workload) (a : Algorithm) : Prop :=
  c.performed w a ∧ ∃ alternative, c.Improvement w a alternative

theorem CPUComputation.inefficient_iff_of_performed (c : CPUComputation W A) {w a}
    (performed : c.performed w a) :
    InefficientCPUComputation c w a ↔ ∃ b, c.Improvement w a b :=
  ⟨And.right, fun better => ⟨performed, better⟩⟩

theorem CPUComputation.no_self_improvement (c : CPUComputation W A) (w : W) (a : A) :
    ¬ c.Improvement w a a := by
  exact fun h => (Nat.lt_irrefl _) h.2.2

/-- A comparison of exactly two candidate algorithms for one workload. Both CPU
costs use the same unit. The baseline is false and the alternative is true. -/
def CPUComputation.comparison (ran available suitable : Bool) (actual alternative : Nat) :
    CPUComputation Unit Bool where
  performed := fun _ a => a = false ∧ ran = true
  available := fun _ a => a = false ∨ available = true
  meetsNeeds := fun _ a => a = false ∨ suitable = true
  cpuWork := fun _ a => if a then alternative else actual

theorem CPUComputation.comparison_iff (ran available suitable actual alternative) :
    InefficientCPUComputation (comparison ran available suitable actual alternative) () false ↔
      ran = true ∧ available = true ∧ suitable = true ∧ alternative < actual := by
  constructor
  · rintro ⟨⟨_, run⟩, candidate, improvement⟩
    cases candidate with
    | false => exact False.elim ((comparison ..).no_self_improvement () false improvement)
    | true =>
      simpa [Improvement, comparison] using And.intro run improvement
  · rintro ⟨run, feasible, meets, cheaper⟩
    refine ⟨⟨rfl, run⟩, true, ?_⟩
    simpa [Improvement, comparison, feasible, meets] using cheaper

end CWE
