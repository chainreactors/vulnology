namespace CWE.PrngRegister

def stateAt {S : Type} (step : S → S) (start : S) : Nat → S
  | 0 => start
  | n+1 => step (stateAt step start n)

private theorem finite_collision {S : Type} (n : Nat) (states : List S) (length : states.length = n)
    (run : Nat → S) (bounded : ∀ k, k ≤ n → run k ∈ states) :
    ∃ i j, i < j ∧ j ≤ n ∧ run i = run j := by
  classical
  induction n generalizing states run with
  | zero =>
    have h := bounded 0 (by omega)
    have eq := List.length_eq_zero_iff.mp length
    simp [eq] at h
  | succ n ih =>
    by_cases matchFirst : ∃ k, k ≤ n ∧ run 0 = run (k+1)
    · obtain ⟨k, bound, eq⟩ := matchFirst
      exact ⟨0,k+1,by omega,by omega,eq⟩
    · have first := bounded 0 (by omega)
      have len : (states.erase (run 0)).length = n := by simp [List.length_erase_of_mem first,length]
      have remaining (k : Nat) (hk : k ≤ n) : run (k+1) ∈ states.erase (run 0) :=
        (List.mem_erase_of_ne (fun h => matchFirst ⟨k,hk,h.symm⟩)).mpr (bounded _ (by omega))
      obtain ⟨i,j,before,bound,eq⟩ := ih _ len (fun k => run (k+1)) remaining
      exact ⟨i+1,j+1,by omega,by omega,eq⟩

/-- A repeat among the first N+1 register states fixes the entire future
stream for a deterministic transition with no reseeding or external input. -/
theorem repeated_outputs {S V : Type} (step : S → S) (emit : S → V) (start : S)
    (states : List S) (complete : ∀ s, s ∈ states) :
    ∃ i j, i < j ∧ j ≤ states.length ∧
      ∀ k, emit (stateAt step start (i+k)) = emit (stateAt step start (j+k)) := by
  obtain ⟨i,j,before,bound,same⟩ := finite_collision states.length states rfl (stateAt step start)
    (fun k _ => complete _)
  refine ⟨i,j,before,bound,fun k => congrArg emit ?_⟩
  induction k with
  | zero => exact same
  | succ k ih => exact congrArg step ih

end CWE.PrngRegister
