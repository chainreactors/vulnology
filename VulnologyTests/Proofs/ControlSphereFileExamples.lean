import VulnologyExamples.ControlSphereFileExamples

namespace VulnologyTests.Proofs.ControlSphereFileExamples

theorem control_sphere_file_actual_public_read_with_original_denial_is_exposure : (
And
  (@Eq Bool
    (CWE.FileInformationRuntime.knownSensitive CWE.FileAccessExamples.policy.files
      (@OfNat.ofNat Nat 42 (instOfNatNat 42)))
    Bool.false)
  (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
    CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
    (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.readObservation)
    (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.ControlSphereFileExamples.actual_public_read_with_original_denial_is_exposure

theorem control_sphere_file_approved_open_still_performs_real_access : (
And
  (@CWE.ControlSphereExposure.provided CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
    CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
    (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.openObservation)
    (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
    (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.openObservation.captured
        CWE.ControlSphereFileExamples.openObservation.key.boundary
        CWE.ControlSphereFileExamples.openObservation.raw).resource
    CWE.ControlSphereFileRuntime.Behavior.open)
  (Not
    (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.openObservation)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
) :=
CWE.ControlSphereFileExamples.approved_open_still_performs_real_access

theorem control_sphere_file_an_open_never_substitutes_for_read_behavior : (
And
  (@Eq (Option Bool)
    (@CWE.ControlSphereExposure.intended CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.openObservation)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
      (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.openObservation.captured
          CWE.ControlSphereFileExamples.openObservation.key.boundary
          CWE.ControlSphereFileExamples.openObservation.raw).resource
      CWE.ControlSphereFileRuntime.Behavior.read)
    (@Option.none Bool))
  (Not
    (@CWE.ControlSphereExposure.provided CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.openObservation)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
      (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.openObservation.captured
          CWE.ControlSphereFileExamples.openObservation.key.boundary
          CWE.ControlSphereFileExamples.openObservation.raw).resource
      CWE.ControlSphereFileRuntime.Behavior.read))
) :=
CWE.ControlSphereFileExamples.an_open_never_substitutes_for_read_behavior

theorem control_sphere_file_same_legitimate_actor_can_receive_wrong_object : (
And
  (@Eq Nat
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.legitimateRead.captured
        CWE.ControlSphereFileExamples.legitimateRead.key.boundary
        CWE.ControlSphereFileExamples.legitimateRead.raw).actor
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.wrongRead.captured
        CWE.ControlSphereFileExamples.wrongRead.key.boundary CWE.ControlSphereFileExamples.wrongRead.raw).actor)
  (And
    (Not
      (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
        CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
        (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.legitimateRead)
        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
    (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.wrongRead)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 3 (instOfNatNat 3))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
) :=
CWE.ControlSphereFileExamples.same_legitimate_actor_can_receive_wrong_object

theorem control_sphere_file_repair_preserves_real_authorized_read_and_blocks_only_wrong_object : (
And
  (@Eq CWE.FileAccessRuntime.Outcome CWE.ControlSphereFileExamples.repairedRun.result.outcome
    (CWE.FileAccessRuntime.Outcome.error
      (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.denied)))
  (And
    (@Eq CWE.FileAccessRuntime.Summary
      (CWE.FileAccessRuntime.summarize CWE.ControlSphereFileExamples.repairedRun.result)
      (CWE.FileAccessRuntime.Summary.mk
        (CWE.FileAccessRuntime.Outcome.error
          (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.denied))
        (@List.cons CWE.FileAccessRuntime.SummaryEvent
          (CWE.FileAccessRuntime.SummaryEvent.file CWE.FileInformationRuntime.SummaryEvent.opened)
          (@List.cons CWE.FileAccessRuntime.SummaryEvent CWE.FileAccessRuntime.SummaryEvent.accessible
            (@List.cons CWE.FileAccessRuntime.SummaryEvent
              (CWE.FileAccessRuntime.SummaryEvent.file CWE.FileInformationRuntime.SummaryEvent.read)
              (@List.cons CWE.FileAccessRuntime.SummaryEvent CWE.FileAccessRuntime.SummaryEvent.accessible
                (@List.cons CWE.FileAccessRuntime.SummaryEvent
                  (CWE.FileAccessRuntime.SummaryEvent.failed
                    (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.denied))
                  (@List.nil CWE.FileAccessRuntime.SummaryEvent))))))))
    (And
      (@CWE.ControlSphereExposure.provided CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
        CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
        (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.repairedLegitimateRead)
        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
        (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.repairedLegitimateRead.captured
            CWE.ControlSphereFileExamples.repairedLegitimateRead.key.boundary
            CWE.ControlSphereFileExamples.repairedLegitimateRead.raw).resource
        CWE.ControlSphereFileRuntime.Behavior.read)
      (And
        (Not
          (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
            CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
            (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.repairedLegitimateRead)
            (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
        (And
          (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
            (CWE.ControlSphereFileExamples.failureOf
              (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.repairedRun
                (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                  (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
            (@Option.some CWE.ControlSphereFileRuntime.Failure
              (CWE.ControlSphereFileRuntime.Failure.commandFailed
                (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.denied))))
          (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
            (CWE.ControlSphereFileExamples.failureOf
              (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.repairedRun
                (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                  (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
            (@Option.some CWE.ControlSphereFileRuntime.Failure
              (CWE.ControlSphereFileRuntime.Failure.unreachedCommand
                (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.denied))))))))
) :=
CWE.ControlSphereFileExamples.repair_preserves_real_authorized_read_and_blocks_only_wrong_object

theorem control_sphere_file_post_write_availability_is_not_completed_read : (
And
  (@Eq CWE.ControlSphereFileRuntime.Behavior
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.placement.captured
        CWE.ControlSphereFileExamples.placement.key.boundary CWE.ControlSphereFileExamples.placement.raw).behavior
    CWE.ControlSphereFileRuntime.Behavior.placementAvailability)
  (And
    (@Eq CWE.FileAccessRuntime.Summary
      (CWE.FileAccessRuntime.summarize CWE.ControlSphereFileExamples.placementRun.result)
      (CWE.FileAccessRuntime.Summary.mk CWE.FileAccessRuntime.Outcome.done
        (@List.cons CWE.FileAccessRuntime.SummaryEvent
          (CWE.FileAccessRuntime.SummaryEvent.file
            (CWE.FileInformationRuntime.SummaryEvent.placed CWE.FileInformationRuntime.Availability.available))
          (@List.cons CWE.FileAccessRuntime.SummaryEvent CWE.FileAccessRuntime.SummaryEvent.accessible
            (@List.nil CWE.FileAccessRuntime.SummaryEvent)))))
    (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.placement)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
) :=
CWE.ControlSphereFileExamples.post_write_availability_is_not_completed_read

theorem control_sphere_file_known_blocked_placement_is_a_real_negative_observation : (
And
  (@Eq CWE.FileAccessRuntime.Outcome CWE.ControlSphereFileExamples.blockedPlacementRun.result.outcome
    CWE.FileAccessRuntime.Outcome.done)
  (And
    (@Eq CWE.FileInformationRuntime.Availability
      (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.blockedPlacement.captured
          CWE.ControlSphereFileExamples.blockedPlacement.key.boundary
          CWE.ControlSphereFileExamples.blockedPlacement.raw).availability
      (CWE.FileInformationRuntime.Availability.blocked CWE.FileInformationRuntime.Failure.denied))
    (Not
      (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
        CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
        (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.blockedPlacement)
        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0))))))
) :=
CWE.ControlSphereFileExamples.known_blocked_placement_is_a_real_negative_observation

theorem control_sphere_file_create_has_distinct_exact_child_and_parent_observations : (
And
  (@Eq CWE.FileInformationRuntime.Path
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.createdChild.captured
          CWE.ControlSphereFileExamples.createdChild.key.boundary
          CWE.ControlSphereFileExamples.createdChild.raw).resource.path
    (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
      (@List.cons Nat (@OfNat.ofNat Nat 22 (instOfNatNat 22)) (@List.nil Nat))))
  (And
    (@Eq CWE.FileInformationRuntime.Path
      (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.changedParent.captured
            CWE.ControlSphereFileExamples.changedParent.key.boundary
            CWE.ControlSphereFileExamples.changedParent.raw).resource.path
      (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))
    (And
      (@Eq Nat
        (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.createdChild.captured
              CWE.ControlSphereFileExamples.createdChild.key.boundary
              CWE.ControlSphereFileExamples.createdChild.raw).resource.version
        (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.changedParent.captured
              CWE.ControlSphereFileExamples.changedParent.key.boundary
              CWE.ControlSphereFileExamples.changedParent.raw).resource.version)
      (And
        (@Eq CWE.FileInformationRuntime.Store
          (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.createdChild.captured
                CWE.ControlSphereFileExamples.createdChild.key.boundary
                CWE.ControlSphereFileExamples.createdChild.raw).resource.snapshot
          (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.changedParent.captured
                CWE.ControlSphereFileExamples.changedParent.key.boundary
                CWE.ControlSphereFileExamples.changedParent.raw).resource.snapshot)
        (And
          (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
            CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
            (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.createdChild)
            (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
          (Not
            (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
              CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
              (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.changedParent)
              (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                (@OfNat.ofNat Nat 1 (instOfNatNat 1)))))))))
) :=
CWE.ControlSphereFileExamples.create_has_distinct_exact_child_and_parent_observations

theorem control_sphere_file_child_intent_cannot_bind_parent_raw_event : (
@Eq
  (Option CWE.ControlSphereFileRuntime.Failure)
  (CWE.ControlSphereFileExamples.failureOf
    (CWE.ControlSphereFileRuntime.inspect
      (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.createRun.request
        (@Option.some CWE.ControlSphereFileRuntime.Context
          (CWE.ControlSphereFileExamples.context
            (@List.cons CWE.ControlSphereFileRuntime.BoundaryKey
              (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
              (@List.nil CWE.ControlSphereFileRuntime.BoundaryKey))
            (@List.cons (Prod CWE.ControlSphereFileRuntime.IntentKey Bool)
              (@Prod.mk CWE.ControlSphereFileRuntime.IntentKey Bool
                (CWE.ControlSphereFileExamples.intent (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                  (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                  (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
                    (@List.cons Nat (@OfNat.ofNat Nat 22 (instOfNatNat 22)) (@List.nil Nat)))
                  (@OfNat.ofNat Nat 5 (instOfNatNat 5)) CWE.ControlSphereFileRuntime.Behavior.placementAvailability
                  (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                Bool.false)
              (@List.nil (Prod CWE.ControlSphereFileRuntime.IntentKey Bool))))))
      (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
      (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
  (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownIntent)
) :=
CWE.ControlSphereFileExamples.child_intent_cannot_bind_parent_raw_event

theorem control_sphere_file_overlapping_original_spheres_have_independent_intent : (
And
  (@Eq CWE.ControlSphereFileRuntime.Resource
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.overlapApproved.captured
        CWE.ControlSphereFileExamples.overlapApproved.key.boundary
        CWE.ControlSphereFileExamples.overlapApproved.raw).resource
    (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.overlapDenied.captured
        CWE.ControlSphereFileExamples.overlapDenied.key.boundary
        CWE.ControlSphereFileExamples.overlapDenied.raw).resource)
  (And
    (Not
      (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
        CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
        (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.overlapApproved)
        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
    (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.overlapDenied)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
) :=
CWE.ControlSphereFileExamples.overlapping_original_spheres_have_independent_intent

theorem control_sphere_file_metadata_failure_retains_original_first_error_write_prefix_suffix_and_history : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf CWE.ControlSphereFileExamples.lateMetadataFailure)
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownIntent))
  (And
    (@Eq CWE.FileAccessRuntime.Outcome CWE.ControlSphereFileExamples.lateMetadataFailure.captured.result.outcome
      (CWE.FileAccessRuntime.Outcome.error
        (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.notDirectory)))
    (And
      (@Eq Nat CWE.ControlSphereFileExamples.lateMetadataFailure.captured.result.state.version
        (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
      (And
        (@Eq (Option CWE.FileInformationRuntime.Node)
          (@Except.toOption CWE.FileInformationRuntime.Failure CWE.FileInformationRuntime.Node
            (CWE.FileInformationRuntime.nodeById
              CWE.ControlSphereFileExamples.lateMetadataFailure.captured.result.state.files.store
              (@OfNat.ofNat Nat 2 (instOfNatNat 2))))
          (@Option.some CWE.FileInformationRuntime.Node
            (CWE.FileInformationRuntime.Node.mk (@OfNat.ofNat Nat 2 (instOfNatNat 2))
              (@Option.some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1))) (@OfNat.ofNat Nat 20 (instOfNatNat 20))
              (CWE.FileInformationRuntime.Body.data
                (@List.cons Nat (@OfNat.ofNat Nat 43 (instOfNatNat 43)) (@List.nil Nat))))))
        (And
          (@Eq (List CWE.FileInformationRuntime.Command)
            (@List.drop CWE.FileInformationRuntime.Command (@OfNat.ofNat Nat 2 (instOfNatNat 2))
              CWE.ControlSphereFileExamples.lateMetadataFailure.captured.request.commands)
            (@List.cons CWE.FileInformationRuntime.Command
              (CWE.FileInformationRuntime.Command.list (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
              (@List.cons CWE.FileInformationRuntime.Command
                (CWE.FileInformationRuntime.Command.write
                  (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
                    (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))
                  (CWE.FileInformationRuntime.Body.data
                    (@List.cons Nat (@OfNat.ofNat Nat 42 (instOfNatNat 42)) (@List.nil Nat))))
                (@List.nil CWE.FileInformationRuntime.Command))))
          (@Eq (List CWE.ControlSphereFileRuntime.Diagnostic) CWE.ControlSphereFileExamples.lateMetadataFailure.history
            (@List.cons CWE.ControlSphereFileRuntime.Diagnostic CWE.ControlSphereFileExamples.oldDiagnostic
              (@List.cons CWE.ControlSphereFileRuntime.Diagnostic
                (CWE.ControlSphereFileRuntime.Diagnostic.mk
                  (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                    (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                  CWE.ControlSphereFileRuntime.InspectionStage.intent
                  CWE.ControlSphereFileRuntime.Failure.unknownIntent)
                (@List.nil CWE.ControlSphereFileRuntime.Diagnostic))))))))
) :=
CWE.ControlSphereFileExamples.metadata_failure_retains_original_first_error_write_prefix_suffix_and_history

theorem control_sphere_file_failed_original_command_never_becomes_a_successful_frame : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.failedRun
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 2 (instOfNatNat 2))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure
      (CWE.ControlSphereFileRuntime.Failure.commandFailed
        (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.notDirectory))))
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.failedRun
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 3 (instOfNatNat 3))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure
      (CWE.ControlSphereFileRuntime.Failure.unreachedCommand
        (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.notDirectory))))
) :=
CWE.ControlSphereFileExamples.failed_original_command_never_becomes_a_successful_frame

theorem control_sphere_file_a_later_runtime_failure_does_not_erase_earlier_exposure : (
And
  (@Eq CWE.FileAccessRuntime.Outcome CWE.ControlSphereFileExamples.earlierRun.result.outcome
    (CWE.FileAccessRuntime.Outcome.error
      (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.notDirectory)))
  (@CWE.ExposureOfResourceToWrongSphere CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
    CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
    (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.earlierObservation)
    (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.ControlSphereFileExamples.a_later_runtime_failure_does_not_erase_earlier_exposure

theorem control_sphere_file_initial_unknown_inputs_remain_original_typed_failures : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect
        (CWE.ControlSphereFileRuntime.capture
          (let __src := CWE.ControlSphereFileExamples.readRun.request;
          CWE.FileAccessRuntime.Request.mk __src.occurrence (@Option.none CWE.FileInformationRuntime.Store) __src.policy
            __src.actor __src.commands)
          (@Option.some CWE.ControlSphereFileRuntime.Context CWE.ControlSphereFileExamples.readContext))
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure
      (CWE.ControlSphereFileRuntime.Failure.runtime
        (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownStore))))
  (And
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture
            (let __src := CWE.ControlSphereFileExamples.readRun.request;
            CWE.FileAccessRuntime.Request.mk __src.occurrence __src.store (@Option.none CWE.FileAccessRuntime.Policy)
              __src.actor __src.commands)
            (@Option.some CWE.ControlSphereFileRuntime.Context CWE.ControlSphereFileExamples.readContext))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure
        (CWE.ControlSphereFileRuntime.Failure.runtime
          (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPolicy))))
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture
            (let __src := CWE.ControlSphereFileExamples.readRun.request;
            CWE.FileAccessRuntime.Request.mk __src.occurrence __src.store __src.policy (@Option.none Nat)
              __src.commands)
            (@Option.some CWE.ControlSphereFileRuntime.Context CWE.ControlSphereFileExamples.readContext))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure
        (CWE.ControlSphereFileRuntime.Failure.runtime
          (CWE.FileAccessRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownActor)))))
) :=
CWE.ControlSphereFileExamples.initial_unknown_inputs_remain_original_typed_failures

theorem control_sphere_file_unknown_scope_is_diagnostic_after_real_execution : (
And
  (@Eq CWE.FileAccessRuntime.Outcome
    (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
          (@Option.none CWE.ControlSphereFileRuntime.Context)).result.outcome
    CWE.FileAccessRuntime.Outcome.done)
  (And
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
            (@Option.none CWE.ControlSphereFileRuntime.Context))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownContext))
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
            (@Option.some CWE.ControlSphereFileRuntime.Context
              (let __src := CWE.ControlSphereFileExamples.readContext;
              CWE.ControlSphereFileRuntime.Context.mk
                (@List.nil (Prod Nat CWE.ControlSphereFileRuntime.SphereInterpretation)) __src.membership
                __src.intent)))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownSphere)))
) :=
CWE.ControlSphereFileExamples.unknown_scope_is_diagnostic_after_real_execution

theorem control_sphere_file_equal_duplicate_or_unsupported_sphere_is_diagnostic : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect
        (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
          (@Option.some CWE.ControlSphereFileRuntime.Context
            (let __src := CWE.ControlSphereFileExamples.readContext;
            CWE.ControlSphereFileRuntime.Context.mk
              (@List.cons (Prod Nat CWE.ControlSphereFileRuntime.SphereInterpretation)
                (@Prod.mk Nat CWE.ControlSphereFileRuntime.SphereInterpretation (@OfNat.ofNat Nat 90 (instOfNatNat 90))
                  CWE.ControlSphereFileRuntime.SphereInterpretation.actorGroup)
                (@List.cons (Prod Nat CWE.ControlSphereFileRuntime.SphereInterpretation)
                  (@Prod.mk Nat CWE.ControlSphereFileRuntime.SphereInterpretation
                    (@OfNat.ofNat Nat 90 (instOfNatNat 90))
                    CWE.ControlSphereFileRuntime.SphereInterpretation.actorGroup)
                  (@List.nil (Prod Nat CWE.ControlSphereFileRuntime.SphereInterpretation))))
              __src.membership __src.intent)))
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.ambiguousSphere))
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect
        (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
          (@Option.some CWE.ControlSphereFileRuntime.Context
            (let __src := CWE.ControlSphereFileExamples.readContext;
            CWE.ControlSphereFileRuntime.Context.mk
              (@List.cons (Prod Nat CWE.ControlSphereFileRuntime.SphereInterpretation)
                (@Prod.mk Nat CWE.ControlSphereFileRuntime.SphereInterpretation (@OfNat.ofNat Nat 90 (instOfNatNat 90))
                  (CWE.ControlSphereFileRuntime.SphereInterpretation.unsupported
                    (@OfNat.ofNat Nat 17 (instOfNatNat 17))))
                (@List.nil (Prod Nat CWE.ControlSphereFileRuntime.SphereInterpretation)))
              __src.membership __src.intent)))
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure
      (CWE.ControlSphereFileRuntime.Failure.unsupportedSphere (@OfNat.ofNat Nat 17 (instOfNatNat 17)))))
) :=
CWE.ControlSphereFileExamples.equal_duplicate_or_unsupported_sphere_is_diagnostic

theorem control_sphere_file_membership_is_explicit_unique_and_required : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect
        (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
          (@Option.some CWE.ControlSphereFileRuntime.Context
            (let __src := CWE.ControlSphereFileExamples.readContext;
            CWE.ControlSphereFileRuntime.Context.mk __src.spheres
              (@List.nil (Prod (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool)) __src.intent)))
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownMembership))
  (And
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
            (@Option.some CWE.ControlSphereFileRuntime.Context
              (let __src := CWE.ControlSphereFileExamples.readContext;
              CWE.ControlSphereFileRuntime.Context.mk __src.spheres
                (@List.cons (Prod (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool)
                  (@Prod.mk (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool
                    (@Prod.mk CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)
                      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                      (@Prod.mk Nat Nat (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))))
                    Bool.true)
                  (@List.cons (Prod (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool)
                    (@Prod.mk (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool
                      (@Prod.mk CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)
                        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                        (@Prod.mk Nat Nat (@OfNat.ofNat Nat 90 (instOfNatNat 90))
                          (@OfNat.ofNat Nat 7 (instOfNatNat 7))))
                      Bool.true)
                    (@List.nil (Prod (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool))))
                __src.intent)))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.ambiguousMembership))
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
            (@Option.some CWE.ControlSphereFileRuntime.Context
              (let __src := CWE.ControlSphereFileExamples.readContext;
              CWE.ControlSphereFileRuntime.Context.mk __src.spheres
                (@List.cons (Prod (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool)
                  (@Prod.mk (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool
                    (@Prod.mk CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)
                      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                      (@Prod.mk Nat Nat (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))))
                    Bool.false)
                  (@List.nil (Prod (Prod CWE.ControlSphereFileRuntime.BoundaryKey (Prod Nat Nat)) Bool)))
                __src.intent)))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.notSphereMember)))
) :=
CWE.ControlSphereFileExamples.membership_is_explicit_unique_and_required

theorem control_sphere_file_intent_is_original_unique_and_behavior_specific : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect
        (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
          (@Option.some CWE.ControlSphereFileRuntime.Context
            (let __src := CWE.ControlSphereFileExamples.readContext;
            CWE.ControlSphereFileRuntime.Context.mk __src.spheres __src.membership
              (@List.nil (Prod CWE.ControlSphereFileRuntime.IntentKey Bool)))))
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownIntent))
  (And
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
            (@Option.some CWE.ControlSphereFileRuntime.Context
              (let __src := CWE.ControlSphereFileExamples.readContext;
              CWE.ControlSphereFileRuntime.Context.mk __src.spheres __src.membership
                (@List.cons (Prod CWE.ControlSphereFileRuntime.IntentKey Bool)
                  (@Prod.mk CWE.ControlSphereFileRuntime.IntentKey Bool
                    (CWE.ControlSphereFileExamples.intent (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                      (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                      (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
                        (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))
                      (@OfNat.ofNat Nat 2 (instOfNatNat 2)) CWE.ControlSphereFileRuntime.Behavior.read
                      (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                    Bool.false)
                  (@List.cons (Prod CWE.ControlSphereFileRuntime.IntentKey Bool)
                    (@Prod.mk CWE.ControlSphereFileRuntime.IntentKey Bool
                      (CWE.ControlSphereFileExamples.intent (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                        (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
                          (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))
                        (@OfNat.ofNat Nat 2 (instOfNatNat 2)) CWE.ControlSphereFileRuntime.Behavior.read
                        (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                      Bool.false)
                    (@List.nil (Prod CWE.ControlSphereFileRuntime.IntentKey Bool)))))))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.ambiguousIntent))
    (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
      (CWE.ControlSphereFileExamples.failureOf
        (CWE.ControlSphereFileRuntime.inspect
          (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request
            (@Option.some CWE.ControlSphereFileRuntime.Context
              (let __src := CWE.ControlSphereFileExamples.readContext;
              CWE.ControlSphereFileRuntime.Context.mk __src.spheres __src.membership
                (@List.cons (Prod CWE.ControlSphereFileRuntime.IntentKey Bool)
                  (@Prod.mk CWE.ControlSphereFileRuntime.IntentKey Bool
                    (CWE.ControlSphereFileExamples.intent (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                      (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                      (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
                        (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))
                      (@OfNat.ofNat Nat 2 (instOfNatNat 2)) CWE.ControlSphereFileRuntime.Behavior.open
                      (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
                    Bool.false)
                  (@List.nil (Prod CWE.ControlSphereFileRuntime.IntentKey Bool))))))
          (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
          (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
      (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownIntent)))
) :=
CWE.ControlSphereFileExamples.intent_is_original_unique_and_behavior_specific

theorem control_sphere_file_invalid_indices_do_not_select_another_equal_event : (
And
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.readRun
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 5 (instOfNatNat 5))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownCommand))
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.readRun
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unknownRawEvent))
) :=
CWE.ControlSphereFileExamples.invalid_indices_do_not_select_another_equal_event

theorem control_sphere_file_unsupported_behavior_retains_successful_original_execution : (
And
  (@Eq CWE.FileAccessRuntime.Outcome CWE.ControlSphereFileExamples.unsupportedRun.result.outcome
    CWE.FileAccessRuntime.Outcome.done)
  (@Eq (Option CWE.ControlSphereFileRuntime.Failure)
    (CWE.ControlSphereFileExamples.failureOf
      (CWE.ControlSphereFileRuntime.inspect CWE.ControlSphereFileExamples.unsupportedRun
        (CWE.ControlSphereFileExamples.selection (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 90 (instOfNatNat 90)))
        (@List.nil CWE.ControlSphereFileRuntime.Diagnostic)))
    (@Option.some CWE.ControlSphereFileRuntime.Failure CWE.ControlSphereFileRuntime.Failure.unsupportedCommand))
) :=
CWE.ControlSphereFileExamples.unsupported_behavior_retains_successful_original_execution

theorem control_sphere_file_full_resource_equality_prevents_store_or_version_borrowing : (
And
  (@Eq (Option Bool)
    (@CWE.ControlSphereExposure.intended CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
      CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
      (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.readObservation)
      (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
      CWE.ControlSphereFileExamples.otherStore CWE.ControlSphereFileRuntime.Behavior.read)
    (@Option.none Bool))
  (And
    (@Eq (Option Bool)
      (@CWE.ControlSphereExposure.intended CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
        CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
        (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.readObservation)
        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
        (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.openObservation.captured
            CWE.ControlSphereFileExamples.openObservation.key.boundary
            CWE.ControlSphereFileExamples.openObservation.raw).resource
        CWE.ControlSphereFileRuntime.Behavior.read)
      (@Option.none Bool))
    (@Eq (Option Bool)
      (@CWE.ControlSphereExposure.intended CWE.ControlSphereFileRuntime.BoundaryKey Nat Nat
        CWE.ControlSphereFileRuntime.Resource CWE.ControlSphereFileRuntime.Behavior
        (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.readObservation)
        (CWE.ControlSphereFileExamples.boundary (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        (@OfNat.ofNat Nat 90 (instOfNatNat 90)) (@OfNat.ofNat Nat 7 (instOfNatNat 7))
        (@CWE.ControlSphereFileRuntime.RawObservation.data CWE.ControlSphereFileExamples.readObservation.captured
            CWE.ControlSphereFileExamples.readObservation.key.boundary
            CWE.ControlSphereFileExamples.readObservation.raw).resource
        CWE.ControlSphereFileRuntime.Behavior.read)
      (@Option.none Bool)))
) :=
CWE.ControlSphereFileExamples.full_resource_equality_prevents_store_or_version_borrowing

end VulnologyTests.Proofs.ControlSphereFileExamples
