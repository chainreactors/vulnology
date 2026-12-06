namespace CWE

/-- Origins identify evaluations that supplied the returned reference. A cast
or a local alias retains its origin. Equal-looking objects do not. -/
structure CloneResult (Site : Type) where
  producer : Site
  superCloneResults : List Site

structure CloneBody (Site : Type) where
  overridesClone : Bool
  returns : List (CloneResult Site)

def CloneMethodWithoutSuperClone (m : CloneBody S) : Prop :=
  m.overridesClone = true ∧ ∃ r ∈ m.returns, r.producer ∉ r.superCloneResults

def CloneBody.violated [DecidableEq S] (m : CloneBody S) : Bool :=
  m.overridesClone && m.returns.any fun r => !r.superCloneResults.contains r.producer

theorem CloneBody.correct [DecidableEq S] (m : CloneBody S) :
    m.violated = true ↔ CloneMethodWithoutSuperClone m := by
  simp [violated, CloneMethodWithoutSuperClone]

theorem CloneBody.discarded_result :
    CloneMethodWithoutSuperClone (⟨true, [⟨2, [1]⟩]⟩ : CloneBody Nat) ∧
    ¬ CloneMethodWithoutSuperClone (⟨true, [⟨1, [1]⟩]⟩ : CloneBody Nat) := by
  simp [CloneMethodWithoutSuperClone]

end CWE
