import Vulnology.CWE.CookieSecurityProtocol

namespace CWE.CookieSecurityExamples

open CookieSecurityProtocol

theorem repaired_sensitive_event {request cookieEvent}
    (used : (model repaired request).SensitiveUse () cookieEvent) :
    cookieEvent.request = request.id ∧ cookieEvent.cookie = request.cookie ∧
      cookieEvent.context = request.context.id ∧ Required request.context cookieEvent.attributes := by
  rcases used with ⟨⟨_, _, actual, _⟩, ⟨_, sensitive⟩⟩
  change event request (repaired request) = some cookieEvent at actual
  cases result : repaired request with
  | error reason => simp [result, event] at actual
  | set output =>
    rcases repaired_output result with ⟨attributes, rfl, required⟩
    simp only [result, event, Option.some.injEq] at actual
    cases actual
    exact ⟨rfl, rfl, rfl, required sensitive⟩

theorem repaired_excludes_614 (request) : ¬ SensitiveHttpsCookieWithoutSecure (model repaired request) () := by
  apply secureSensitiveHttpsCookies_excludes_614
  intro cookieEvent used https
  have required := (repaired_sensitive_event used).2.2.2
  exact required.1 https.2.2

theorem repaired_excludes_1004 (request) : ¬ SensitiveCookieWithoutHttpOnly (model repaired request) () := by
  apply httpOnlySensitiveCookies_excludes_1004
  intro cookieEvent used
  exact (repaired_sensitive_event used).2.2.2.2.1

theorem repaired_excludes_1275 (request) : ¬ SensitiveCookieWithImproperSameSite (model repaired request) () := by
  apply explicitSafeSameSite_excludes_1275
  intro cookieEvent used
  have safe := (repaired_sensitive_event used).2.2.2.2.2
  cases selected : cookieEvent.attributes.sameSite with
  | none => simp [SameSiteSafe, selected] at safe
  | some mode =>
    refine ⟨mode, rfl, ?_⟩
    rintro ⟨_, insecure⟩
    exact insecure (by simpa [SameSiteSafe, selected] using safe)

abbrev context : CookieSecurityProtocol.Context := ⟨7, true, [.strict, .lax]⟩
abbrev attributes : Attributes := ⟨true, true, some .strict⟩
abbrev configured : Request := ⟨40, 5, context, 20, true, ⟨some true, some true, some (some .strict)⟩⟩

abbrev unprotected : Request := { configured with configuration := ⟨some false, some false, some none⟩ }
abbrev laxRequest : Request := { configured with configuration := ⟨some true, some true, some (some .lax)⟩ }
abbrev noneRequest : Request :=
  { configured with
    context := { context with safeModes := [.strict, .lax, .none] }
    configuration := ⟨some true, some true, some (some .none)⟩ }

abbrev eventOf (request : Request) (attributes : Attributes) : CookieEvent Nat Nat Nat Nat SameSite :=
  ⟨request.id, request.cookie, request.context.id, request.information, attributes⟩

theorem emit_sensitive (request attributes) (sensitive : request.sensitive = true) :
    (model (fun request => emit request attributes) request).SensitiveUse () (eventOf request attributes) :=
  ⟨⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl⟩, rfl, sensitive⟩

theorem missing_secure : SensitiveHttpsCookieWithoutSecure (model withoutSecure configured) () :=
  ⟨eventOf configured { attributes with secure := false }, emit_sensitive _ _ rfl,
    ⟨rfl, rfl, rfl⟩, rfl⟩

theorem missing_httpOnly : SensitiveCookieWithoutHttpOnly (model withoutHttpOnly configured) () :=
  ⟨eventOf configured { attributes with httpOnly := false }, emit_sensitive _ _ rfl, rfl⟩

theorem missing_sameSite : SensitiveCookieWithImproperSameSite (model withoutSameSite configured) () :=
  ⟨eventOf configured { attributes with sameSite := none }, emit_sensitive _ _ rfl, Or.inl rfl⟩

theorem insecure_none : SensitiveCookieWithImproperSameSite (model unsafeNone configured) () :=
  ⟨eventOf configured { attributes with sameSite := some .none }, emit_sensitive _ _ rfl,
    Or.inr ⟨.none, rfl, ⟨rfl, by decide⟩⟩⟩

theorem unchecked_all_three :
    SensitiveHttpsCookieWithoutSecure (model unchecked unprotected) () ∧
    SensitiveCookieWithoutHttpOnly (model unchecked unprotected) () ∧
    SensitiveCookieWithImproperSameSite (model unchecked unprotected) () :=
  ⟨⟨eventOf unprotected ⟨false, false, none⟩, emit_sensitive _ _ rfl, ⟨rfl, rfl, rfl⟩, rfl⟩,
    ⟨eventOf unprotected ⟨false, false, none⟩, emit_sensitive _ _ rfl, rfl⟩,
    ⟨eventOf unprotected ⟨false, false, none⟩, emit_sensitive _ _ rfl, Or.inl rfl⟩⟩

theorem strict_configuration_usable : repaired configured = emit configured attributes := rfl

theorem lax_configuration_usable : repaired laxRequest = emit laxRequest ⟨true, true, some .lax⟩ := rfl

theorem none_configuration_usable : repaired noneRequest = emit noneRequest ⟨true, true, some .none⟩ := rfl

theorem none_not_intrinsically_insecure : ¬ SensitiveCookieWithImproperSameSite (model unsafeNone noneRequest) () := by
  apply explicitSafeSameSite_excludes_1275
  rintro cookieEvent ⟨⟨_, _, actual, _⟩, _⟩
  change some (eventOf noneRequest ⟨true, true, some .none⟩) = some cookieEvent at actual
  cases actual
  exact ⟨.none, rfl, fun insecure => insecure.2 (by decide)⟩

theorem secure_flag_not_httpOnly : SensitiveCookieWithoutHttpOnly (model withoutHttpOnly configured) () ∧
    ¬ SensitiveHttpsCookieWithoutSecure (model withoutHttpOnly configured) () := by
  refine ⟨missing_httpOnly, ?_⟩
  apply secureSensitiveHttpsCookies_excludes_614
  rintro cookieEvent ⟨⟨_, _, actual, _⟩, _⟩ _
  change some (eventOf configured { attributes with httpOnly := false }) = some cookieEvent at actual
  cases actual
  rfl

theorem httpOnly_not_sameSite : SensitiveCookieWithImproperSameSite (model withoutSameSite configured) () ∧
    ¬ SensitiveCookieWithoutHttpOnly (model withoutSameSite configured) () := by
  refine ⟨missing_sameSite, ?_⟩
  apply httpOnlySensitiveCookies_excludes_1004
  rintro cookieEvent ⟨⟨_, _, actual, _⟩, _⟩
  change some (eventOf configured { attributes with sameSite := none }) = some cookieEvent at actual
  cases actual
  rfl

theorem http_session_excludes_614 (operation request) (http : request.context.https = false) :
    ¬ SensitiveHttpsCookieWithoutSecure (model operation request) () := by
  rintro ⟨_, _, ⟨_, _, https⟩, _⟩
  rw [http] at https
  cases https

theorem nonsensitive_no_use (operation request) (ordinary : request.sensitive = false) (cookieEvent) :
    ¬ (model operation request).SensitiveUse () cookieEvent := by
  rintro ⟨_, ⟨_, sensitive⟩⟩
  rw [ordinary] at sensitive
  cases sensitive

theorem nonsensitive_excludes_all (operation request) (ordinary : request.sensitive = false) :
    ¬ SensitiveHttpsCookieWithoutSecure (model operation request) () ∧
    ¬ SensitiveCookieWithoutHttpOnly (model operation request) () ∧
    ¬ SensitiveCookieWithImproperSameSite (model operation request) () :=
  ⟨fun ⟨cookieEvent, used, _⟩ => nonsensitive_no_use operation request ordinary cookieEvent used,
    fun ⟨cookieEvent, used, _⟩ => nonsensitive_no_use operation request ordinary cookieEvent used,
    fun ⟨cookieEvent, used, _⟩ => nonsensitive_no_use operation request ordinary cookieEvent used⟩

theorem execution_error_no_event {operation request reason}
    (failed : operation request = .error reason) : (model operation request).event () = none := by
  change event request (operation request) = none
  simp [failed, event]

theorem no_event_no_use {operation request reason}
    (failed : operation request = .error reason) (cookieEvent) :
    ¬ (model operation request).SensitiveUse () cookieEvent := by
  rintro ⟨⟨_, _, actual, _⟩, _⟩
  rw [execution_error_no_event failed] at actual
  cases actual

theorem missing_secure_refused : repaired unprotected = .error .missingSecure := rfl

theorem missing_httpOnly_refused : repaired { configured with configuration := ⟨some true, some false, some (some .strict)⟩ } =
    .error .missingHttpOnly := rfl

theorem missing_sameSite_refused : repaired { configured with configuration := ⟨some true, some true, some none⟩ } =
    .error .missingSameSite := rfl

theorem insecure_value_refused : repaired { configured with configuration := ⟨some true, some true, some (some .none)⟩ } =
    .error .unsafeSameSite := rfl

theorem unknown_secure_refused : repaired { configured with configuration := ⟨none, some true, some (some .strict)⟩ } =
    .error .unknownSecure := rfl

theorem unknown_httpOnly_refused : repaired { configured with configuration := ⟨some true, none, some (some .strict)⟩ } =
    .error .unknownHttpOnly := rfl

theorem unknown_sameSite_refused : repaired { configured with configuration := ⟨some true, some true, none⟩ } =
    .error .unknownSameSite := rfl

theorem valid_http_cookie : repaired { configured with
    context := { context with https := false }
    configuration := ⟨some false, some true, some (some .strict)⟩ } =
    emit { configured with
      context := { context with https := false }
      configuration := ⟨some false, some true, some (some .strict)⟩ } ⟨false, true, some .strict⟩ := rfl

theorem ordinary_configuration_usable : repaired { unprotected with sensitive := false } =
    emit { unprotected with sensitive := false } ⟨false, false, none⟩ := rfl

theorem no_cookie_for_flag : (model flagOnly configured).event () = none := rfl

theorem flag_error_retained (history) :
    (execute flagOnly configured history).2 = history ++ [⟨5, .error .missingOutput⟩] := rfl

theorem rejection_retained (history) :
    (execute repaired unprotected history).2 = history ++ [⟨5, .error .missingSecure⟩] := rfl

theorem unknown_configuration_retained (history) :
    (execute repaired { configured with configuration := ⟨none, some true, some (some .strict)⟩ } history).2 =
      history ++ [⟨5, .error .unknownSecure⟩] := rfl

abbrev observed : UnboundOutput := ⟨40, 5, 7, 20, some attributes⟩

theorem known_observation : interpretObserved configured (some observed) = .ok ⟨20, attributes⟩ := rfl

theorem unknown_output_refused : interpretObserved configured none = .error .unknownOutput := rfl

theorem unknown_attributes_refused : interpretObserved configured (some { observed with attributes := none }) =
    .error .unknownAttributes := rfl

theorem wrong_request_refused : interpretObserved configured (some { observed with request := 41 }) =
    .error .requestMismatch := rfl

theorem wrong_cookie_refused : interpretObserved configured (some { observed with cookie := 6 }) =
    .error .cookieMismatch := rfl

theorem wrong_context_refused : interpretObserved configured (some { observed with context := 8 }) =
    .error .contextMismatch := rfl

theorem unknown_observation_retained (history) :
    (observe configured none history).2 = history ++ [(5, .error .unknownOutput)] := rfl

theorem wrong_context_retained (history) :
    (observe configured (some { observed with context := 8 }) history).2 = history ++ [(5, .error .contextMismatch)] := rfl

theorem no_actual_use_excludes :
    ¬ SensitiveCookieWithoutHttpOnly { model withoutHttpOnly configured with uses := fun _ _ _ _ _ => False } () := by
  rintro ⟨_, ⟨⟨_, _, _, unused⟩, _⟩, _⟩
  exact unused

theorem outside_scope_excludes :
    ¬ SensitiveHttpsCookieWithoutSecure { model withoutSecure configured with inScope := fun _ => False } () := by
  rintro ⟨_, ⟨⟨outside, _⟩, _⟩, _⟩
  exact outside

theorem unreached_excludes :
    ¬ SensitiveCookieWithImproperSameSite { model withoutSameSite configured with reached := fun _ => False } () := by
  rintro ⟨_, ⟨⟨_, unreached, _⟩, _⟩, _⟩
  exact unreached

theorem http_sensitive_cookie_still_needs_httpOnly :
    SensitiveCookieWithoutHttpOnly
      (model withoutHttpOnly { configured with context := { context with https := false } }) () :=
  ⟨eventOf { configured with context := { context with https := false } } { attributes with httpOnly := false },
    emit_sensitive _ _ rfl, rfl⟩

theorem http_sensitive_cookie_still_needs_sameSite :
    SensitiveCookieWithImproperSameSite
      (model withoutSameSite { configured with context := { context with https := false } }) () :=
  ⟨eventOf { configured with context := { context with https := false } } { attributes with sameSite := none },
    emit_sensitive _ _ rfl, Or.inl rfl⟩

theorem observed_absence_is_known :
    interpretObserved configured (some { observed with attributes := some { attributes with sameSite := none } }) =
      .ok ⟨20, { attributes with sameSite := none }⟩ := rfl

theorem wrong_request_retained (history) :
    (observe configured (some { observed with request := 41 }) history).2 = history ++ [(5, .error .requestMismatch)] := rfl

theorem wrong_cookie_retained (history) :
    (observe configured (some { observed with cookie := 6 }) history).2 = history ++ [(5, .error .cookieMismatch)] := rfl

theorem unknown_attributes_retained (history) :
    (observe configured (some { observed with attributes := none }) history).2 = history ++ [(5, .error .unknownAttributes)] := rfl

def executionContract (implementation : (r : Request) → List Audit → Result r.id r.cookie r.context.id × List Audit) : Prop :=
  ∀ request history,
  (implementation request history).2 = history ++ [⟨request.cookie, (implementation request history).1.audit⟩] ∧
  ¬ CWE.SensitiveHttpsCookieWithoutSecure (model (fun input => (implementation input history).1) request) () ∧
  ¬ CWE.SensitiveCookieWithoutHttpOnly (model (fun input => (implementation input history).1) request) () ∧
  ¬ CWE.SensitiveCookieWithImproperSameSite (model (fun input => (implementation input history).1) request) ()

theorem repaired_executionContract : executionContract (execute repaired) := by
  intro request history
  exact ⟨rfl, repaired_excludes_614 request,
    repaired_excludes_1004 request,
    repaired_excludes_1275 request⟩

end CWE.CookieSecurityExamples
