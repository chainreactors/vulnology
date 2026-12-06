namespace SourceArtifactSessions

open CWE CWE.SessionArtifactRuntime

abbrev Artifact := CWE.SessionIdentifierProtocol.Identifier

def policy (material : Option Artifact) : Selection Artifact := .perSession

def evaluate (material : Option Artifact) (inventory : Option (List (Creation Artifact))) : Result Artifact :=
  match SessionArtifactRuntime.evaluate (policy material) inventory with
  | .rejected _ _ => .completed []
  | .completed sessions => .completed sessions

def operate (issued : Issued Artifact) (presented : Option Artifact) (moment : Nat) : AccessResult :=
  SessionArtifactRuntime.operate issued presented moment

def execute (material : Option Artifact) (occurrence : Nat) (inventory : Option (List (Creation Artifact)))
    (history : List (AuditedEvaluation.Audit Summary)) : Result Artifact × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize occurrence (evaluate material inventory) history

def access (occurrence : Nat) (issued : Issued Artifact) (presented : Option Artifact) (moment : Nat)
    (history : List (AuditedEvaluation.Audit AccessVerdict)) : AccessResult × List (AuditedEvaluation.Audit AccessVerdict) :=
  AuditedEvaluation.record AccessResult.verdict occurrence (operate issued presented moment) history

end SourceArtifactSessions
