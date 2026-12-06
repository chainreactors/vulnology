import Vulnology.CWE.CWE1220AccessGranularity

namespace CWE

/-- A key-indexed control has one independent grant per key. -/
def KeyControls (key : R → K) (_ : Unit) (unit : K) (r : R) : Prop := unit = key r

theorem key_separates_iff (m : AccessGranularity R Unit K) (key : R → K)
    (bound : m.covers = KeyControls key) (grant restrict : R) :
    (∃ s, (AccessDistinction.pair grant restrict).RealizedBy (m.permits s)) ↔ key grant ≠ key restrict := by
  have decides (s : AccessSetting Unit K) (r : R) : m.permits s r ↔ s.enabled (key r) := by
    simp [AccessGranularity.permits, bound, KeyControls]
  constructor
  · rintro ⟨s, realized⟩ same
    obtain ⟨yes, no⟩ := AccessDistinction.pair_realized.mp realized
    exact no ((decides s restrict).mpr (same ▸ (decides s grant).mp yes))
  · intro different
    let setting : AccessSetting Unit K := ⟨(), (· = key grant)⟩
    exact ⟨setting, AccessDistinction.pair_realized.mpr ⟨(decides setting grant).mpr rfl,
      fun h => different ((decides setting restrict).mp h).symm⟩⟩

/-- Scope the policy question to the two named accesses; the deployment and
its obligation to protect the restricted access are separate evidence. -/
def keyedAccessPair (key : R → K) (grant restrict : R) (table : Option (K → Prop))
    (required protects : Prop) : AccessGranularity R Unit K where
  inScope r := r = grant ∨ r = restrict
  restrictsUntrustedAccess r := r = restrict ∧ protects
  required d := d = AccessDistinction.pair grant restrict ∧ required
  installed := table.map fun enabled => ⟨(), enabled⟩
  covers := KeyControls key

theorem keyed_access_pair_iff (key : R → K) (grant restrict : R) (table : Option (K → Prop))
    (required protects : Prop) :
    InsufficientAccessControlGranularity (keyedAccessPair key grant restrict table required protects)
      (AccessDistinction.pair grant restrict) ↔
      table.isSome = true ∧ required ∧ protects ∧ grant ≠ restrict ∧ key grant = key restrict := by
  let m := keyedAccessPair key grant restrict table required protects
  have installed : m.installed.isSome = table.isSome := by cases table <;> rfl
  have separation := key_separates_iff m key rfl grant restrict
  constructor
  · rintro ⟨present, obligation, ⟨_, _, protective, _, disjoint⟩, _, impossible⟩
    exact ⟨installed ▸ present, obligation.2, (protective restrict rfl).2, disjoint grant rfl,
      Classical.byContradiction fun different => impossible (separation.mpr different)⟩
  · rintro ⟨present, obligation, protective, distinct, same⟩
    refine ⟨installed.symm ▸ present, ⟨rfl, obligation⟩,
      ⟨⟨grant, rfl⟩, ⟨restrict, rfl⟩, fun _ h => ⟨h, protective⟩, fun _ h => h, ?_⟩, ?_, ?_⟩
    · intro r left right
      exact distinct (left.symm.trans right)
    · exact ⟨⟨(), fun _ => True⟩, fun r _ => ⟨key r, trivial, rfl⟩⟩
    · exact fun feasible => separation.mp feasible same

end CWE
