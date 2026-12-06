import VulnologyExamples.InformationExposureExamples

namespace VulnologyTests.Proofs.InformationExposureExamples

theorem information_exposure_scrub_removes_sensitive_values : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ (classified : List (Nat × Bool)) (information : Nat)
    (present : information ∈ filterContent true classified),
(information, true) ∉ classified
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.scrub_removes_sensitive_values

theorem information_exposure_build_content : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ (scrub prepared request),
(build scrub prepared request).artifact.content = filterContent scrub prepared.classified
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.build_content

theorem information_exposure_emit_content : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {scrub prepared request effects}
    (actual : emit scrub prepared request = .ok effects),
effects.artifact.content = filterContent scrub prepared.classified
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.emit_content

theorem information_exposure_prepare_access_is_known : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared}
    (actual : prepare program request = .ok prepared),
prepared.actor = none ∨ request.publication = none ∨ ∃ allowed, prepared.access = some allowed
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.prepare_access_is_known

theorem information_exposure_read_total_of_known_access : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ (resource : Option Resource) (actor : Option Nat) (access : Option Bool)
    (known : actor = none ∨ resource = none ∨ ∃ allowed, access = some allowed),
∃ reading, read resource actor access = .ok reading
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.read_total_of_known_access

theorem information_exposure_emit_total_after_prepare : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared}
    (actual : prepare program request = .ok prepared),
∃ effects, emit program.scrub prepared request = .ok effects
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.emit_total_after_prepare

theorem information_exposure_evaluate_done : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared effects}
    (actual : evaluate program request = .done prepared effects),
prepare program request = .ok prepared ∧ emit program.scrub prepared request = .ok effects
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.evaluate_done

theorem information_exposure_prepared_execution_is_available : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared}
    (actual : prepare program request = .ok prepared),
∃ effects, evaluate program request = .done prepared effects
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.prepared_execution_is_available

theorem information_exposure_scrubbing_excludes_sensitive_content : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared effects}
    (scrub : program.scrub = true)
    (actual : evaluate program request = .done prepared effects),
∀ artifact information,
      ¬ (contentModel program request prepared effects actual).SensitiveAt () artifact information
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.scrubbing_excludes_sensitive_content

theorem information_exposure_scrubbing_excludes_all_four : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared effects}
    (scrub : program.scrub = true)
    (actual : evaluate program request = .done prepared effects),
¬ ExposureOfSensitiveInformation (exposureModel program request prepared effects actual) () ∧
    ¬ SensitiveErrorMessage (insertionModel program request prepared effects actual) () ∧
    ¬ SensitiveInformationInLog (insertionModel program request prepared effects actual) () ∧
    ¬ SensitiveInformationInDebuggingCode (insertionModel program request prepared effects actual) ()
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.scrubbing_excludes_all_four

theorem information_exposure_every_result_is_audited : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ (operation request history),
execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩])
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.every_result_is_audited

theorem information_exposure_no_obtained_content_excludes_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {program request prepared effects}
    (actual : evaluate program request = .done prepared effects)
    (unreadable : ∀ resource actor content, effects.reading ≠ .obtained resource actor content),
¬ ExposureOfSensitiveInformation (exposureModel program request prepared effects actual) ()
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.no_obtained_content_excludes_200

theorem information_exposure_unknown_authorization_cannot_establish_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ {Occurrence Information Actor : Type} {m : InformationExposure Occurrence CWE.InformationExposureRuntime.Artifact Information Actor} {occurrence}
    (unknown : ∀ actor information, m.authorization actor information = none),
¬ ExposureOfSensitiveInformation m occurrence
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureRuntime.unknown_authorization_cannot_establish_200

theorem information_exposure_self_error_is_209_and_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is209 raw (sample (.error .product)) ∧ Is200 raw (sample (.error .product))
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.self_error_is_209_and_200

theorem information_exposure_environment_error_is_209 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is209 raw (sample (.error .environment))
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.environment_error_is_209

theorem information_exposure_ordinary_message_is_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is200 raw (sample .message)
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.ordinary_message_is_200

theorem information_exposure_log_is_532_and_appends : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is532 raw (sample (.log 3)) ∧
    (effects (.log 3)).logs = [(2, [0]), (3, [0, 8421])]
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.log_is_532_and_appends

theorem information_exposure_enabled_debug_is_215_and_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is215 raw (sample (.debug true)) ∧ Is200 raw (sample (.debug true))
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.enabled_debug_is_215_and_200

theorem information_exposure_disabled_debug_still_215_without_runtime_exposure : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is215 raw (sample (.debug false)) ∧ ¬ Is200 raw (sample (.debug false)) ∧
    (effects (.debug false)).debugCode = [.emit [0, 8421]] ∧ (effects (.debug false)).published = none
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.disabled_debug_still_215_without_runtime_exposure

theorem information_exposure_withheld_error_is_209_without_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is209 raw {sample (.error .product) with publication := none} ∧
    ¬ Is200 raw {sample (.error .product) with publication := none}
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.withheld_error_is_209_without_200

theorem information_exposure_unreadable_log_is_532_without_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is532 raw {sample (.log 3) with access := some [((7, 9), false)]} ∧
    ¬ Is200 raw {sample (.log 3) with access := some [((7, 9), false)]}
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.unreadable_log_is_532_without_200

theorem information_exposure_authorized_error_still_209_without_200 : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is209 raw {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), true)]} ∧
    ¬ Is200 raw {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), true)]}
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.authorized_error_still_209_without_200

theorem information_exposure_literals_cannot_hide_sensitive_values : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in Is209 ⟨.literal 8421, false⟩ (sample (.error .product))
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.literals_cannot_hide_sensitive_values

theorem information_exposure_approved_lower_precision_has_real_different_content : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in construct [(1, 8421)] (.project 1 100) = .ok [84] ∧
    evaluate ⟨.project 1 100, false⟩ (sample (.error .product)) ≠ .error .unknownSensitivity
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.approved_lower_precision_has_real_different_content

theorem information_exposure_safe_is_available_for_every_sink : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ (sink : Sink),
∃ p e, evaluate safe (sample sink) = .done p e ∧ e.artifact.content = [0]
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.safe_is_available_for_every_sink

theorem information_exposure_lower_precision_is_available_and_contains_approved_value : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∀ (sink : Sink),
∃ p e, evaluate ⟨.project 1 100, false⟩ (sample sink) = .done p e ∧
      e.artifact.content = [84] ∧ ∀ information, (information, true) ∉ p.classified
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.lower_precision_is_available_and_contains_approved_value

theorem information_exposure_failed_log_write_is_not_an_insertion : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in ¬ Is532 raw {sample (.log 3) with writerAvailable := some false}
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.failed_log_write_is_not_an_insertion

theorem information_exposure_redacted_audit_does_not_copy_error_contents : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in summarize (evaluate raw (sample (.error .product))) = .done (.error .product) 2 true true ∧
    summarize (evaluate raw {sample (.error .product) with authorization := none}) = .error .unknownAuthorization
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.redacted_audit_does_not_copy_error_contents

theorem information_exposure_known_failures_are_explicit : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in evaluate raw {sample (.error .product) with values := none} = .error .unknownValues ∧
    evaluate raw {sample (.error .product) with values := some []} = .error .unknownInformation ∧
    evaluate raw {sample (.error .product) with values := some [(1, 8421), (1, 9)]} = .error .ambiguousInformation ∧
    evaluate raw {sample (.error .product) with sensitivity := none} = .error .unknownSensitivity ∧
    evaluate raw {sample (.error .product) with sensitivity := some [(0, false)]} = .error .unknownSensitivity ∧
    evaluate raw {sample (.error .product) with sensitivity := some [(0, false), (8421, true), (8421, false)]} = .error .ambiguousSensitivity ∧
    evaluate raw {sample (.error .product) with authorization := none} = .error .unknownAuthorization ∧
    evaluate raw {sample (.error .product) with authorization := some [((7, 0), true)]} = .error .unknownAuthorization ∧
    evaluate raw {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), false), ((7, 8421), true)]} = .error .ambiguousAuthorization ∧
    evaluate raw {sample (.error .product) with access := none} = .error .unknownAccess ∧
    evaluate raw {sample (.error .product) with access := some []} = .error .unknownAccess ∧
    evaluate raw {sample (.error .product) with access := some [((7, 9), true), ((7, 9), false)]} = .error .ambiguousAccess ∧
    evaluate raw {sample (.error .product) with observer := none} = .error .unknownObservation ∧
    evaluate raw {sample (.error .product) with sink := none} = .error .unknownSink ∧
    evaluate raw {sample (.log 3) with writerAvailable := none} = .error .unknownWriter ∧
    evaluate raw {sample (.log 3) with writerAvailable := some false} = .error .logUnavailable ∧
    evaluate ⟨.project 1 0, false⟩ (sample (.error .product)) = .error .invalidProjection
) :=
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in CWE.InformationExposureExamples.known_failures_are_explicit

end VulnologyTests.Proofs.InformationExposureExamples
