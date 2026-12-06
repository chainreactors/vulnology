import Vulnology.CWE.SecurityInformationModel
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.SecurityInformationRuntime

namespace CWE.SecurityInformationRuntime

def usesCorrect (environment : Environment) (state : Machine) : Bool :=
  state.uses.all (fun use => match original environment use.key with
    | .error _ => false
    | .ok datum => use.outcome == reference datum use.kind)
def capturesComplete (environment : Environment) (state : Machine) : Bool :=
  state.captures.all (fun actual => match original environment actual.key with
    | .error _ => false
    | .ok datum => !(forCapture actual state).isEmpty && (forCapture actual state).all (fun entry => entry.cells == payload datum))
def certificate (environment : Environment) (state : Machine) : Bool := usesCorrect environment state && capturesComplete environment state
abbrev Safe (environment : Environment) (state : Machine) : Prop :=
  ¬ InformationLossOrOmission (lossModel environment state) () ∧ ¬ TruncationOfSecurityRelevantInformation (truncationModel environment state) ()

theorem correct_uses_exclude_loss (environment state) (correct : usesCorrect environment state = true) :
    ¬ InformationLossOrOmission (lossModel environment state) () := by
  apply correct_uses_exclude_221
  intro actual use used
  rcases used with ⟨_,present,_,same,_,_,_⟩
  have each := List.all_eq_true.mp correct use present
  change actual.1.key = use.key at same
  constructor
  · rintro ⟨datum,allowed,known,kind,outcome,different,_⟩
    rw [← same,known] at each
    have equal : use.outcome = reference datum use.kind := by simpa using each
    exact different (by simpa [kind,outcome] using equal)
  · rintro ⟨datum,known,kind,different,_⟩
    rw [← same,known] at each
    have equal : use.outcome = reference datum use.kind := by simpa using each
    exact different (by simpa [kind] using equal)

theorem complete_captures_exclude_truncation (environment state) (complete : capturesComplete environment state = true) :
    ¬ TruncationOfSecurityRelevantInformation (truncationModel environment state) () := by
  apply no_actual_truncation_excludes_222
  rintro ⟨actual,entry⟩ ⟨present,written,related⟩
  have each := List.all_eq_true.mp complete actual present
  have noReduction : ¬ actualReduction environment (actual,entry) := by
    rintro ⟨datum,known,_,shorter⟩
    rw [known] at each
    have listed : entry ∈ forCapture actual state := by
      apply List.mem_filter.mpr
      exact ⟨written,by simpa using related⟩
    have correct : entry.cells = payload datum := by
      have both : ((!(forCapture actual state).isEmpty) = true) ∧ (forCapture actual state).all (fun entry => entry.cells == payload datum) = true := by simpa only [Bool.and_eq_true] using each
      have checked := List.all_eq_true.mp both.2 entry listed
      simpa using checked
    rw [correct] at shorter
    exact Nat.lt_irrefl _ shorter
  exact ⟨fun cut => noReduction cut.2,fun cut => noReduction cut.2,fun cut => noReduction cut.2⟩

theorem certificate_sound (environment state) (checked : certificate environment state = true) : Safe environment state := by
  have both : usesCorrect environment state = true ∧ capturesComplete environment state = true := by
    simpa only [certificate,Bool.and_eq_true] using checked
  exact ⟨correct_uses_exclude_loss _ _ both.1,complete_captures_exclude_truncation _ _ both.2⟩

theorem unsuccessful_repairs_exclude_loss (environment state)
    (failed : ∀ information use, (lossModel environment state).used () information use →
      ∀ datum, original environment information.1.key = .ok datum →
        readFrom use.key use.channel use.kind (repair information.1 datum use.observed) ≠ .ok (reference datum use.kind)) :
    ¬ InformationLossOrOmission (lossModel environment state) () := by
  apply correct_uses_exclude_221
  intro information use used
  constructor
  · rintro ⟨datum,_,known,_,_,_,fixed⟩
    exact failed information use used datum known fixed
  · rintro ⟨datum,known,_,_,fixed⟩
    exact failed information use used datum known fixed

theorem run_failed (edit available requests state reason) (failed : state.failure = some reason) : run (evaluate edit) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,evaluate_failed edit available request state reason failed] using ih

end CWE.SecurityInformationRuntime
