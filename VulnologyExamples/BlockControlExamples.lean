import Vulnology.CWE.BlockControlProtocol

namespace CWE.BlockControlExamples

open BlockControlProtocol

def notTaken : Request := ⟨11, some false, some 3⟩
def taken : Request := ⟨11, some true, some 3⟩
def oldAudit : Audit := ⟨1, .returned⟩
def dead : Program := .deadBlock (some missingTokens)
def partialBlock : Program := .block (some [.ifGuard, .openBlock, .statement first, .closeBlock, .statement second])
def one : Program := .block (some [.ifGuard, .statement first])

theorem every_execution_has_actual_steps (parsed : Parsed) (guard : Bool) (before : Nat) :
    TransitionSystem.Runs Step before (runParsed parsed guard before).statements (runParsed parsed guard before).after :=
  sequence_runs _ _

theorem missing_coincidental_output :
    evaluate missing taken = evaluate repaired taken ∧ IncorrectBlockDelimitation (blockModel missing approved) () :=
  ⟨rfl, missing_is_483⟩

theorem missing_always_on_false_path (before : Nat) :
    (runParsed missingParsed false before).after = before + 1 ∧
      (runParsed missingParsed false before).after ≠ reference approved false before := by
  simp [runParsed, missingParsed, sequence, second, step, reference, approved]

theorem dead_still_483 : IncorrectBlockDelimitation (blockModel dead approved) () := missing_is_483

theorem dead_no_670 : ¬ AlwaysIncorrectControlFlowImplementation (flowModel dead approved) := by
  apply no_execution_no_670
  intro request event impossible
  change Evaluation.skipped = .ran event at impossible
  cases impossible

theorem partial_is_483 : IncorrectBlockDelimitation (blockModel partialBlock approved) () := by
  have parsed : sourceParse partialBlock = .ok ⟨[first], [second], true⟩ := rfl
  simp [IncorrectBlockDelimitation, blockModel, parsed, approved, first, second]

theorem single_no_483 : ¬ IncorrectBlockDelimitation (blockModel one single) () := by
  have parsed : sourceParse one = .ok ⟨[first], [], false⟩ := rfl
  simp [IncorrectBlockDelimitation, blockModel, parsed, single]

theorem reset_one_wrong :
    evaluate .reset ⟨1, some false, some 1⟩ = .ran ⟨.straight, [.reset], 0⟩ ∧
      ¬ (flowModel .reset identity).calculation.correct ⟨1, some false, some 1⟩ ⟨.straight, [.reset], 0⟩ := by
  constructor
  · rfl
  · simp [flowModel, reference, identity]

theorem reset_one_correct :
    (flowModel .reset identity).calculation.correct ⟨1, some false, some 0⟩ ⟨.straight, [.reset], 0⟩ :=
  ⟨false, 0, rfl, rfl, rfl⟩

end CWE.BlockControlExamples
