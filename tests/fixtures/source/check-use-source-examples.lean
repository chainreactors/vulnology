namespace SourceCheckUseExamples

open CWE CWE.CheckUseRuntime CWE.CheckUseExamples SourceCheckUse

abbrev prior : Machine :=
  CWE.CheckUseRuntime.execute .unchecked [pathCheck, .use .primary] CWE.CheckUseExamples.initial

abbrev ordinary : Input := ⟨.unchecked, [pathCheck, .use .primary], prior⟩
abbrev late : Input :=
  ⟨.unchecked, [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9], prior⟩
abbrev lateRechecked : Input := { late with mode := .rechecked }
abbrev missing : Input :=
  ⟨.unchecked, [.use .primary, .balance .first 9], { prior with ticket := none }⟩
abbrev unrelated : Input :=
  ⟨.unchecked, [pathCheck, .use .secondary, .balance .first 9], prior⟩
abbrev unknown : Input := ⟨.unchecked, [.unsupported 9, .balance .first 9], prior⟩

theorem unchecked_source_has_toctou :
    TimeOfCheckUseRace (SourceCheckUse.interpretation .unchecked) CWE.CheckUseExamples.initial :=
  CWE.CheckUseExamples.target_replacement_is_toctou

theorem lucky_trace_does_not_prove_all_schedule_safety :
    (SourceCheckUse.perform ordinary).evaluation.error = none ∧
    TimeOfCheckUseRace (SourceCheckUse.interpretation .unchecked) CWE.CheckUseExamples.initial :=
  ⟨rfl, unchecked_source_has_toctou⟩

theorem late_error_preserves_partial_work :
    (SourceCheckUse.perform late).source = late ∧
    (SourceCheckUse.perform late).evaluation.error = some .unsupportedPrimitive ∧
    (SourceCheckUse.perform late).evaluation.remaining = [.balance .first 9] ∧
    (SourceCheckUse.perform late).evaluation.state.uses.length = 2 ∧
    (SourceCheckUse.perform late).evaluation.state.trace.length = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SourceCheckUseExamples
