import Vulnology.CWE.BackupFileRuntime

namespace CWE.BackupFileRuntime

/-- Full-body equality is a concrete receipt invariant, not a restriction on
the already independent generic backupOf relation. -/
theorem receipt_copies_original_body (receipt : CopyReceipt) :
    receipt.backup.node.body = receipt.source.node.body := by
  exact receipt.bodyCopied.trans (congrArg FileInformationRuntime.Artifact.body receipt.sourceArtifact)

theorem receipt_has_same_snapshot_membership (receipt : CopyReceipt) :
    FileAccessRuntime.directlyInside receipt.directory receipt.backup := receipt.placement

theorem first_failure_stops_evaluation {state : Machine} {first : Failure}
    (failed : state.failure = some first) (available : Option Context) (request : Request) :
    evaluate available request state = state := by
  simp [evaluate,failed]

theorem first_failure_preserves_original_audit {state : Machine} {first : Failure}
    (failed : state.failure = some first) (available : Option Context) (request : Request)
    (history : List Audit) : execute available request state history = (state,history) := by
  simp [execute,failed]

theorem active_execution_preserves_history {state : Machine}
    (active : state.failure = none) (available : Option Context) (request : Request)
    (history : List Audit) :
    (execute available request state history).2 = history ++
      [⟨request.occurrence,summary (evaluate available request state)⟩] := by
  simp [execute,active,AuditedEvaluation.record]

/-- Audit output cannot reveal an obtained source body's values, path, actor
or resource identity; outcome and event position are still retained. -/
theorem obtained_source_payload_is_redacted
    (firstIndex secondIndex firstActor secondActor : Nat)
    (firstResource secondResource : Resource) (firstBody secondBody : Artifact) :
    redact (.sourceRead firstIndex firstActor firstResource (.obtained firstBody)) =
    redact (.sourceRead secondIndex secondActor secondResource (.obtained secondBody)) := rfl

end CWE.BackupFileRuntime
