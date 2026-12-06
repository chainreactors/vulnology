/-! Reusable append-only audit transport. Each interpreter supplies a closed
summary type that excludes operand values and source contents. -/
namespace CWE.AuditedEvaluation

structure Audit (Summary : Type u) where
  occurrence : Nat
  outcome : Summary
  deriving DecidableEq

def record {Result : Type v} {Summary : Type u} (summarize : Result → Summary)
    (occurrence : Nat) (result : Result) (history : List (Audit Summary)) : Result × List (Audit Summary) :=
  (result, history ++ [⟨occurrence, summarize result⟩])

theorem preserves_history {Result : Type v} {Summary : Type u}
    (summarize : Result → Summary) (occurrence result history) :
    (record summarize occurrence result history).2 = history ++ [⟨occurrence, summarize result⟩] := rfl

end CWE.AuditedEvaluation
