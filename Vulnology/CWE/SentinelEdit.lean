import Vulnology.Mod.RepresentationTransformation

namespace CWE

/-- Source and target interpretations identify a structural sentinel by its
logical member identity. Moving a member need not change this identity. -/
structure SentinelEdit (E Source Target Member : Type) where
  edit : RepresentationTransformation E Source Target Member
  keep : E → Member → Prop
  forbidNew : E → Member → Prop

/-- CWE-463. The completed edit removes a sentinel whose role must be preserved. -/
def DeletionOfDataStructureSentinel (m : SentinelEdit E S T K) (e : E) : Prop :=
  m.edit.transformation.inScope e ∧ m.edit.transformation.Applied e ∧ ∃ k,
    m.keep e k ∧ m.edit.sourceMeaning e (m.edit.transformation.input e) k ∧
      ¬ m.edit.targetMeaning e (m.edit.transformation.output e) k

/-- CWE-464. The completed edit introduces a structural sentinel where the
independently approved edit does not permit one to be added. -/
def AdditionOfDataStructureSentinel (m : SentinelEdit E S T K) (e : E) : Prop :=
  m.edit.transformation.inScope e ∧ m.edit.transformation.Applied e ∧ ∃ k,
    m.forbidNew e k ∧ ¬ m.edit.sourceMeaning e (m.edit.transformation.input e) k ∧
      m.edit.targetMeaning e (m.edit.transformation.output e) k

theorem SentinelEdit.protected_members {m : SentinelEdit E S T K} {e : E}
    (preserve : ∀ k, m.keep e k → m.edit.sourceMeaning e (m.edit.transformation.input e) k →
      m.edit.targetMeaning e (m.edit.transformation.output e) k)
    (prevent : ∀ k, m.forbidNew e k → m.edit.targetMeaning e (m.edit.transformation.output e) k →
      m.edit.sourceMeaning e (m.edit.transformation.input e) k) :
    ¬ DeletionOfDataStructureSentinel m e ∧ ¬ AdditionOfDataStructureSentinel m e := by
  constructor
  · rintro ⟨_, _, k, keep, before, after⟩
    exact after (preserve k keep before)
  · rintro ⟨_, _, k, forbidNew, before, after⟩
    exact before (prevent k forbidNew after)

theorem no_sentinel_change_of_equivalent {m : SentinelEdit E S T K} {e : E}
    (same : m.edit.Equivalent e) :
    ¬ DeletionOfDataStructureSentinel m e ∧ ¬ AdditionOfDataStructureSentinel m e :=
  SentinelEdit.protected_members (fun k _ => (same k).mp) (fun k _ => (same k).mpr)

end CWE
