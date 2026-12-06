import Vulnology.CWE.RegexpGrowth

namespace CWE.RegexEvaluation

/-- Pure work counts, independent of any matching implementation. The
quadratic term starts after all the measured sizes in the chosen prefix. -/
def afterPrefix (limit : Nat) : RegexEvaluation Unit Unit Nat where
  used _ _ := True
  matchingWork _ _ := ⟨id, fun n w => w = if n ≤ limit then n else n*n⟩

theorem agrees_on_prefix (limit n : Nat) (observed : n ≤ limit) :
    ((afterPrefix limit).matchingWork () ()).incurred n n := (if_pos observed).symm

theorem quadratic_tail (limit : Nat) : ((afterPrefix limit).matchingWork () ()).overruns .linear
    (fun n _ => limit < n) := by
  rintro bound ⟨a,b,rfl⟩
  let n := limit+a+b+1
  have above : limit < n := by dsimp [n]; omega
  have factor : a+1 ≤ n := by dsimp [n]; omega
  have offset : b < n := by dsimp [n]; omega
  refine ⟨n,n*n,(if_neg (Nat.not_le.mpr above)).symm,above,?_⟩
  change a*n+b < n*n
  calc
    a*n+b < a*n+n := Nat.add_lt_add_left offset _
    _ = (a+1)*n := (Nat.succ_mul a n).symm
    _ ≤ n*n := Nat.mul_le_mul_right n factor

theorem exceeds_linear (limit : Nat) : InefficientRegularExpressionComplexity (afterPrefix limit) () () .linear :=
  ⟨trivial, AlgorithmWork.growth_mono (fun _ _ _ _ => trivial) (quadratic_tail limit)⟩

def selectedSize (limit accessible : Nat) : PerformanceExposure Nat :=
  ⟨fun n _ => limit < n, fun n _ => n = accessible, fun n _ => n = accessible⟩

theorem private_execution (limit : Nat) :
    InefficientRegularExpressionComplexity (afterPrefix limit) () () .linear ∧
    ¬ InefficientAlgorithmicComplexity ((afterPrefix limit).matchingWork () ()) .linear
      (selectedSize limit limit) := by
  refine ⟨exceeds_linear limit, ?_⟩
  rintro ⟨_,n,w,_,costly,induced,_⟩
  change limit < n at costly
  change n = limit at induced
  omega

theorem exposed_growth (limit : Nat) :
    InefficientAlgorithmicComplexity ((afterPrefix limit).matchingWork () ()) .linear
      (selectedSize limit (limit+2)) := by
  have beyond : limit < limit+2 := by omega
  exact ⟨quadratic_tail limit, limit+2, (limit+2)*(limit+2),
    (if_neg (Nat.not_le.mpr beyond)).symm,beyond,rfl,rfl⟩

end CWE.RegexEvaluation
