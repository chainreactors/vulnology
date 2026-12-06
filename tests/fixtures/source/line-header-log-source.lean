/-! One finite direct-Lean source for CWE-93/113/117. The caller supplies the
entire already approved token-protocol Input; no HTTP/logger/host parser or
source-origin inference is introduced. A snapshot is necessary: origin and
httpAgent affect semantic classification but are not read by evaluate. -/
namespace SourceLineHeaderLog

open CWE CWE.LineHeaderLogProtocol

structure Observation where
  source : Input
  evaluation : Evaluation
  deriving DecidableEq

/-- Associate the same complete input with the complete original result and
unchanged audit. This helper does not decode, render, classify or execute. -/
def capture (input : Input) (actual : Evaluation × List Audit) : Observation × List Audit :=
  (⟨input,actual.1⟩,actual.2)

/-- Execute the existing protocol exactly once, preserving all fields. -/
def perform (input : Input) (history : List Audit) : Observation × List Audit :=
  capture input (CWE.LineHeaderLogProtocol.perform input history)

theorem complete_preservation (input : Input) (history : List Audit) :
    perform input history =
      (⟨input,evaluate input⟩,history ++ [⟨input.occurrence,summarize (evaluate input)⟩]) := rfl

theorem same_source_classifications (input : Input) (history : List Audit) :
    (ImproperCRLFNeutralization crlf (perform input history).1.source ↔
      ImproperCRLFNeutralization crlf input) ∧
    (ImproperHTTPHeaderNeutralization http (perform input history).1.source ↔
      ImproperHTTPHeaderNeutralization http input) ∧
    (ImproperLogNeutralization logging (perform input history).1.source ↔
      ImproperLogNeutralization logging input) := ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end SourceLineHeaderLog
