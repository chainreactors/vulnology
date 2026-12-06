import Vulnology.CWE.CacheExpirationModel
import Vulnology.CWE.CacheExpirationRuntime

namespace CWE.CacheExpirationInterpretation

open CacheExpirationInput CacheExpirationRuntime

/-- Construction requires the actual completed result after admission and
configuration update. Source refinement binds delivery to real read effects,
and the interpreted specification to the stored entry, not a report label. -/
def model (known : Known) (observation : Observation) : CacheExpiration Unit Key Nat where
  inScope _ := True
  supports _ key := key = known.key ∧ known.supported = true
  uses _ key := key = known.key ∧ observation.delivered = some known.entry.value
  expiration _ _ := known.deadline
  sufficient _ _ deadline := known.policy.earliest ≤ deadline ∧ deadline ≤ known.policy.latest

theorem sufficient_iff (known : Known) :
    (∃ deadline, known.deadline = some deadline ∧
      known.policy.earliest ≤ deadline ∧ deadline ≤ known.policy.latest) ↔ known.Sufficient := by
  cases observed : known.deadline <;> simp [Known.Sufficient, observed]

theorem defect_iff (known observation) :
    ImproperExpirationOfCachedData (model known observation) () ↔
      (known.supported = true ∨ observation.delivered = some known.entry.value) ∧ ¬ known.Sufficient := by
  constructor
  · rintro ⟨_, key, active, insufficient⟩
    have same : key = known.key := active.elim And.left And.left
    subst key
    exact ⟨active.elim (fun support => Or.inl support.2) (fun use => Or.inr use.2),
      fun valid => insufficient ((sufficient_iff known).mpr valid)⟩
  · rintro ⟨active, insufficient⟩
    refine ⟨True.intro, known.key, ?_, fun valid => insufficient ((sufficient_iff known).mp valid)⟩
    exact active.elim (fun support => Or.inl ⟨rfl, support⟩) (fun use => Or.inr ⟨rfl, use⟩)

theorem adequate_specification_excludes_1473 (known observation) (proper : known.Sufficient) :
    ¬ ImproperExpirationOfCachedData (model known observation) () :=
  fun defect => ((defect_iff known observation).mp defect).2 proper

theorem repair_is_sufficient (known : Known) : (repair known).Sufficient :=
  ⟨known.validPolicy, Nat.le_refl _⟩

theorem repaired_execution_excludes_1473 (environment cache request before after observation)
    (completed : (evaluate .repair environment cache request).2 = .completed before after observation) :
    ¬ ImproperExpirationOfCachedData (model after observation) () := by
  cases admitted : admit environment cache.entries request with
  | error failure => simp [evaluate, admitted] at completed
  | ok original =>
    have same : repair original = after := by
      simp [evaluate, admitted, prepare, publish] at completed
      exact completed.2.1
    rw [← same]
    exact adequate_specification_excludes_1473 _ _ (repair_is_sufficient original)

theorem repaired_read_preserves_availability (environment cache request known)
    (admitted : admit environment cache.entries request = .ok known) (read : request.operation = .read) :
    (evaluate .repair environment cache request).1.reads = cache.reads ++ [(known.key, known.entry.value)] := by
  simp [evaluate, admitted, prepare, publish, read, repair]

theorem admission_error_preserves_evidence (program environment cache request failure history)
    (failed : admit environment cache.entries request = .error failure) :
    execute program environment cache request history =
      ((cache, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

end CWE.CacheExpirationInterpretation
