import VulnologyExamples.CookieSecurityExamples

namespace VulnologyTests.Proofs.CookieSecurityExamples

theorem cookie_security_repaired_614 : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ request, ¬ SensitiveHttpsCookieWithoutSecure (model repaired request) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.repaired_excludes_614

theorem cookie_security_repaired_1004 : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ request, ¬ SensitiveCookieWithoutHttpOnly (model repaired request) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.repaired_excludes_1004

theorem cookie_security_repaired_1275 : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ request, ¬ SensitiveCookieWithImproperSameSite (model repaired request) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.repaired_excludes_1275

theorem cookie_security_decision_correct : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ context attributes, Decision.Correct (Required context attributes) (eligibilityCheck context attributes)
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityProtocol.eligibilityCheck_correct

theorem cookie_security_missing_secure : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveHttpsCookieWithoutSecure (model withoutSecure configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.missing_secure

theorem cookie_security_missing_httpOnly : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithoutHttpOnly (model withoutHttpOnly configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.missing_httpOnly

theorem cookie_security_missing_sameSite : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithImproperSameSite (model withoutSameSite configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.missing_sameSite

theorem cookie_security_insecure_none : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithImproperSameSite (model unsafeNone configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.insecure_none

theorem cookie_security_unchecked_three_defects : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveHttpsCookieWithoutSecure (model unchecked unprotected) () ∧ SensitiveCookieWithoutHttpOnly (model unchecked unprotected) () ∧ SensitiveCookieWithImproperSameSite (model unchecked unprotected) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unchecked_all_three

theorem cookie_security_strict_usable : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired configured = emit configured attributes
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.strict_configuration_usable

theorem cookie_security_lax_usable : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired laxRequest = emit laxRequest ⟨true, true, some .lax⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.lax_configuration_usable

theorem cookie_security_none_usable : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired noneRequest = emit noneRequest ⟨true, true, some .none⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.none_configuration_usable

theorem cookie_security_none_not_intrinsically_insecure : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveCookieWithImproperSameSite (model unsafeNone noneRequest) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.none_not_intrinsically_insecure

theorem cookie_security_secure_not_httpOnly : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithoutHttpOnly (model withoutHttpOnly configured) () ∧ ¬ SensitiveHttpsCookieWithoutSecure (model withoutHttpOnly configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.secure_flag_not_httpOnly

theorem cookie_security_httpOnly_not_sameSite : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithImproperSameSite (model withoutSameSite configured) () ∧ ¬ SensitiveCookieWithoutHttpOnly (model withoutSameSite configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.httpOnly_not_sameSite

theorem cookie_security_http_not_614 : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveHttpsCookieWithoutSecure (model withoutSecure { configured with context := { context with https := false } }) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact http_session_excludes_614 _ _ rfl

theorem cookie_security_nonsensitive_excludes_all : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveHttpsCookieWithoutSecure (model unchecked { unprotected with sensitive := false }) () ∧ ¬ SensitiveCookieWithoutHttpOnly (model unchecked { unprotected with sensitive := false }) () ∧ ¬ SensitiveCookieWithImproperSameSite (model unchecked { unprotected with sensitive := false }) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact nonsensitive_excludes_all _ _ rfl

theorem cookie_security_missing_secure_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired unprotected = .error .missingSecure
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.missing_secure_refused

theorem cookie_security_missing_httpOnly_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with configuration := ⟨some true, some false, some (some .strict)⟩ } = .error .missingHttpOnly
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.missing_httpOnly_refused

theorem cookie_security_missing_sameSite_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with configuration := ⟨some true, some true, some none⟩ } = .error .missingSameSite
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.missing_sameSite_refused

theorem cookie_security_insecure_value_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with configuration := ⟨some true, some true, some (some .none)⟩ } = .error .unsafeSameSite
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.insecure_value_refused

theorem cookie_security_unknown_secure_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with configuration := ⟨none, some true, some (some .strict)⟩ } = .error .unknownSecure
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_secure_refused

theorem cookie_security_unknown_httpOnly_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with configuration := ⟨some true, none, some (some .strict)⟩ } = .error .unknownHttpOnly
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_httpOnly_refused

theorem cookie_security_unknown_sameSite_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with configuration := ⟨some true, some true, none⟩ } = .error .unknownSameSite
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_sameSite_refused

theorem cookie_security_valid_http_cookie : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { configured with context := { context with https := false }, configuration := ⟨some false, some true, some (some .strict)⟩ } = emit { configured with context := { context with https := false }, configuration := ⟨some false, some true, some (some .strict)⟩ } ⟨false, true, some .strict⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.valid_http_cookie

theorem cookie_security_ordinary_config_usable : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in repaired { unprotected with sensitive := false } = emit { unprotected with sensitive := false } ⟨false, false, none⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.ordinary_configuration_usable

theorem cookie_security_flag_not_cookie : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in (model flagOnly configured).event () = none
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.no_cookie_for_flag

theorem cookie_security_flag_error_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (execute flagOnly configured history).2 = history ++ [⟨5, .error .missingOutput⟩]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.flag_error_retained

theorem cookie_security_rejection_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (execute repaired unprotected history).2 = history ++ [⟨5, .error .missingSecure⟩]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.rejection_retained

theorem cookie_security_unknown_configuration_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (execute repaired { configured with configuration := ⟨none, some true, some (some .strict)⟩ } history).2 = history ++ [⟨5, .error .unknownSecure⟩]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_configuration_retained

theorem cookie_security_known_observation : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured (some observed) = .ok ⟨20, attributes⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.known_observation

theorem cookie_security_unknown_output_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured none = .error .unknownOutput
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_output_refused

theorem cookie_security_unknown_attributes_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured (some { observed with attributes := none }) = .error .unknownAttributes
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_attributes_refused

theorem cookie_security_wrong_request_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured (some { observed with request := 41 }) = .error .requestMismatch
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.wrong_request_refused

theorem cookie_security_wrong_cookie_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured (some { observed with cookie := 6 }) = .error .cookieMismatch
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.wrong_cookie_refused

theorem cookie_security_wrong_context_refused : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured (some { observed with context := 8 }) = .error .contextMismatch
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.wrong_context_refused

theorem cookie_security_unknown_observation_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (observe configured none history).2 = history ++ [(5, .error .unknownOutput)]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_observation_retained

theorem cookie_security_wrong_context_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (observe configured (some { observed with context := 8 }) history).2 = history ++ [(5, .error .contextMismatch)]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.wrong_context_retained

theorem cookie_security_no_actual_use : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveCookieWithoutHttpOnly { model withoutHttpOnly configured with uses := fun _ _ _ _ _ => False } ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.no_actual_use_excludes

theorem cookie_security_outside_scope : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveHttpsCookieWithoutSecure { model withoutSecure configured with inScope := fun _ => False } ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.outside_scope_excludes

theorem cookie_security_unreached : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveCookieWithImproperSameSite { model withoutSameSite configured with reached := fun _ => False } ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unreached_excludes

theorem cookie_security_http_still_needs_httpOnly : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithoutHttpOnly (model withoutHttpOnly { configured with context := { context with https := false } }) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.http_sensitive_cookie_still_needs_httpOnly

theorem cookie_security_http_still_needs_sameSite : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithImproperSameSite (model withoutSameSite { configured with context := { context with https := false } }) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.http_sensitive_cookie_still_needs_sameSite

theorem cookie_security_known_absence_distinct_unknown : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in interpretObserved configured (some { observed with attributes := some { attributes with sameSite := none } }) = .ok ⟨20, { attributes with sameSite := none }⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.observed_absence_is_known

theorem cookie_security_wrong_request_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (observe configured (some { observed with request := 41 }) history).2 = history ++ [(5, .error .requestMismatch)]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.wrong_request_retained

theorem cookie_security_wrong_cookie_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (observe configured (some { observed with cookie := 6 }) history).2 = history ++ [(5, .error .cookieMismatch)]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.wrong_cookie_retained

theorem cookie_security_unknown_attributes_retained : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ history, (observe configured (some { observed with attributes := none }) history).2 = history ++ [(5, .error .unknownAttributes)]
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityExamples.unknown_attributes_retained

theorem cookie_security_history_preserved : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ∀ operation request history, List.IsPrefix history (execute operation request history).2
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in CWE.CookieSecurityProtocol.execute_preserves_history

theorem cookie_security_repaired_error_no_fabricated_cookie : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in (model repaired unprotected).event () = none
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by rfl

theorem cookie_security_strict_only_breaks_lax : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in strictOnly laxRequest = .error .unsafeSameSite ∧ repaired laxRequest = emit laxRequest ⟨true, true, some .lax⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact ⟨rfl, lax_configuration_usable⟩

theorem cookie_security_strict_only_breaks_none : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in strictOnly noneRequest = .error .unsafeSameSite ∧ repaired noneRequest = emit noneRequest ⟨true, true, some .none⟩
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact ⟨rfl, none_configuration_usable⟩

theorem cookie_security_secure_independent_sameSite : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveHttpsCookieWithoutSecure (model withoutSecure configured) () ∧ ¬ SensitiveCookieWithImproperSameSite (model withoutSecure configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by
  refine ⟨missing_secure, ?_⟩
  apply explicitSafeSameSite_excludes_1275
  rintro cookieEvent ⟨⟨_, _, actual, _⟩, _⟩
  change some (eventOf configured { attributes with secure := false }) = some cookieEvent at actual
  cases actual
  exact ⟨.strict, rfl, fun insecure => insecure.2 (by decide)⟩

end VulnologyTests.Proofs.CookieSecurityExamples
