import Vulnology.Runner.Kernel
import VulnologyTests.Smoke

/-! Native Lake `testDriver` (`lake test`).
    Importing `VulnologyTests.Smoke` compiles and verifies `VulnologyTests.Corpus` (24 cases)
    and key CWE proof/overclaim-rejection modules via Lake, while `main` runs FIPS 180-4
    SHA-256 vectors and all 50 direct-evidence kernel verification cases across 12 CWE families. -/

open Lean
open Vulnology.Core
open Vulnology.Runner

private structure VerifyCase where
  name : String
  payload : String
  wantVerdict : String
  wantLifts : Option (List String) := none

private def checkSha256Vectors : IO Bool := do
  let vectors : List (String × String × String) := [
    ("empty", "", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("abc", "abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    ("448-bit", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
  ]
  for (label, input, want) in vectors do
    let got := Sha256.digestHex input.toUTF8
    if got != want then
      IO.eprintln s!"FAIL sha256({label}): got {got}, want {want}"
      return false
  return true

private def buildCases (httpSha : String) (httpLen : Nat) : List VerifyCase := [
  -- 1. Access Control (CWE-862 / 863 / 285 / 284)
  { name := "cwe862-fail-open-lifts-285-and-284"
    payload := r#"{"cwe":"CWE-862","evidence":{"in_scope":true,"required":true,"intended":false,"specified":false,"effective":true,"check":null}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-285", "CWE-284"] },
  { name := "cwe862-fail-closed-lifts-285-only"
    payload := r#"{"cwe":"CWE-862","evidence":{"in_scope":true,"required":true,"intended":false,"specified":false,"effective":false,"check":null}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-285"] },
  { name := "cwe862-public-resource-refuted"
    payload := r#"{"cwe":"CWE-862","evidence":{"in_scope":true,"required":false,"intended":true,"specified":true,"effective":true,"check":null}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  { name := "cwe862-forged-safe-overclaim-rejected"
    payload := r#"{"cwe":"CWE-862","expect":"safe","evidence":{"in_scope":true,"required":true,"intended":false,"specified":false,"effective":true,"check":null}}"#
    wantVerdict := "overclaim_rejected" },
  { name := "cwe863-incorrect-allow-lifts-285-and-284"
    payload := r#"{"cwe":"CWE-863","evidence":{"in_scope":true,"required":true,"intended":false,"specified":false,"effective":true,"check":true}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-285", "CWE-284"] },
  { name := "cwe863-incorrect-deny-lifts-285-only"
    payload := r#"{"cwe":"CWE-863","evidence":{"in_scope":true,"required":true,"intended":true,"specified":true,"effective":false,"check":false}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-285"] },
  -- 2. Buffer Bounds (CWE-125 / 787 / 119)
  { name := "cwe125-oob-read-upper-lifts-119"
    payload := r#"{"cwe":"CWE-125","evidence":{"in_scope":true,"extent":16,"offset":16,"op":"read"}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-119"] },
  { name := "cwe787-oob-write-negative-lifts-119"
    payload := r#"{"cwe":"CWE-787","evidence":{"in_scope":true,"extent":16,"offset":-1,"op":"write"}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-119"] },
  { name := "cwe125-in-bounds-read-refuted"
    payload := r#"{"cwe":"CWE-125","evidence":{"in_scope":true,"extent":16,"offset":15,"op":"read"}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  -- 3. SQL Injection (CWE-89 -> 943 -> 74 -> 138)
  { name := "cwe89-sqli-lifts-943-74-138"
    payload := r#"{"cwe":"CWE-89","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"accesses_data_store":true,"is_sql":true,"preserves_intended_meaning":false}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-943", "CWE-74", "CWE-138"] },
  { name := "cwe89-parameterized-query-refuted"
    payload := r#"{"cwe":"CWE-89","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"accesses_data_store":true,"is_sql":true,"preserves_intended_meaning":true}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  -- 4. Command Injection (CWE-78 -> 77 -> 74 -> 138)
  { name := "cwe78-os-cmd-inj-lifts-77-74-138"
    payload := r#"{"cwe":"CWE-78","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"is_os_command":true,"preserves_intended_meaning":false}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-77", "CWE-74", "CWE-138"] },
  { name := "cwe78-non-os-command-refuted"
    payload := r#"{"cwe":"CWE-78","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"is_os_command":false,"preserves_intended_meaning":false}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  -- 5. Numeric Overflow & Underflow (CWE-190 / 191 -> 682)
  { name := "cwe190-u8-overflow-consumed-lifts-682"
    payload := r#"{"cwe":"CWE-190","evidence":{"in_scope":true,"lower":0,"upper":255,"exact":256,"produced":0,"approved_result":false,"consumed_for_security":true}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-682"] },
  { name := "cwe190-unconsumed-overflow-no-682-lift"
    payload := r#"{"cwe":"CWE-190","evidence":{"in_scope":true,"lower":0,"upper":255,"exact":256,"produced":0,"approved_result":false,"consumed_for_security":false}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe191-u8-underflow-consumed-lifts-682"
    payload := r#"{"cwe":"CWE-191","evidence":{"in_scope":true,"lower":0,"upper":255,"left":0,"right":1,"produced":255,"approved_result":false,"consumed_for_security":true}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-682"] },
  { name := "cwe191-approved-modular-wrap-refuted"
    payload := r#"{"cwe":"CWE-191","evidence":{"in_scope":true,"lower":0,"upper":255,"left":0,"right":1,"produced":255,"approved_result":true,"consumed_for_security":true}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  -- 6. Path Traversal (CWE-23 / 36 -> 22 -> 706)
  { name := "cwe23-relative-traversal-used-lifts-22-and-706"
    payload := r#"{"cwe":"CWE-23","evidence":{"in_scope":true,"supplied":true,"externally_constructed":true,"special_resolution":true,"resolves":true,"beneath_root":false,"parent_traversal":true,"base_redirection":false,"used_resource":true}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-22", "CWE-706"] },
  { name := "cwe36-absolute-traversal-unused-lifts-22-only"
    payload := r#"{"cwe":"CWE-36","evidence":{"in_scope":true,"supplied":true,"externally_constructed":true,"special_resolution":true,"resolves":true,"beneath_root":false,"parent_traversal":false,"base_redirection":true,"used_resource":false}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-22"] },
  { name := "cwe22-confined-path-safe"
    payload := r#"{"cwe":"CWE-22","expect":"safe","evidence":{"in_scope":true,"supplied":true,"externally_constructed":true,"special_resolution":true,"resolves":true,"beneath_root":true,"parent_traversal":false,"base_redirection":false,"used_resource":true}}"#
    wantVerdict := "safe", wantLifts := some [] },
  -- 7. HTTP Sensitive Query String + Native Lean SHA-256 Source Binding (CWE-598)
  { name := "cwe598-http-sensitive-query-with-source-binding"
    payload := s!"\{\"cwe\":\"CWE-598\",\"sources\":[\{\"id\":\"handler\",\"path\":\"VulnologyTests/fixtures/http-query-handler.py\",\"sha256\":\"{httpSha}\",\"start_byte\":0,\"end_byte\":{httpLen},\"fragment_sha256\":\"{httpSha}\"}],\"evidence\":\{\"method\":\"GET\",\"units\":[\"view\",\"short\",\"SEAL 01\"],\"sensitive\":[\"SEAL 01\"]}}"
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe598-tampered-source-digest-rejected-natively"
    payload := s!"\{\"cwe\":\"CWE-598\",\"sources\":[\{\"id\":\"handler\",\"path\":\"VulnologyTests/fixtures/http-query-handler.py\",\"sha256\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"start_byte\":0,\"end_byte\":{httpLen}}],\"evidence\":\{\"method\":\"GET\",\"units\":[\"view\",\"SEAL 01\"],\"sensitive\":[\"SEAL 01\"]}}"
    wantVerdict := "rejected" },
  { name := "cwe598-nonsensitive-query-refuted"
    payload := r#"{"cwe":"CWE-598","evidence":{"method":"GET","units":["view","short"],"sensitive":["SEAL 01"]}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  -- 8. Web Security (CWE-79 XSS, CWE-918 SSRF, CWE-352 CSRF)
  { name := "cwe79-xss-lifts-74-and-138"
    payload := r#"{"cwe":"CWE-79","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"preserves_intended_meaning":false,"cross_principal":true,"browser_active_control":true}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-74", "CWE-138"] },
  { name := "cwe79-escaped-literal-refuted"
    payload := r#"{"cwe":"CWE-79","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"preserves_intended_meaning":true,"cross_principal":true,"browser_active_control":true}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  { name := "cwe918-ssrf-unintended-destination"
    payload := r#"{"cwe":"CWE-918","evidence":{"is_server":true,"received_url":true,"fetched_destination":true,"destination_expected":false,"admits_unintended_destination":true}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe918-confined-allowlist-refuted"
    payload := r#"{"cwe":"CWE-918","evidence":{"is_server":true,"received_url":true,"fetched_destination":true,"destination_expected":true,"admits_unintended_destination":false}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  { name := "cwe352-csrf-missing-token-proved"
    payload := r#"{"cwe":"CWE-352","evidence":{"is_web":true,"in_scope":true,"received":true,"must_validate":true,"user_intended":false,"unauthorized_initiator":true,"csrf_check":null}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe352-csrf-sound-reject-refuted"
    payload := r#"{"cwe":"CWE-352","evidence":{"is_web":true,"in_scope":true,"received":true,"must_validate":true,"user_intended":false,"unauthorized_initiator":true,"csrf_check":false}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  -- 9. Authentication, Hard-coded Credentials & Certificate Validation
  { name := "cwe287-accepted-without-evidence-proved"
    payload := r#"{"cwe":"CWE-287","evidence":{"in_scope":true,"reached":true,"required":true,"has_claimed_identity":true,"evidence_supports_claim":false,"check":true}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe306-missing-auth-with-claim-lifts-287"
    payload := r#"{"cwe":"CWE-306","evidence":{"in_scope":true,"reached":true,"required":true,"has_claimed_identity":true,"requires_provable_identity":true,"check":null}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-287"] },
  { name := "cwe306-anonymous-no-claim-no-287-lift"
    payload := r#"{"cwe":"CWE-306","evidence":{"in_scope":true,"reached":true,"required":true,"has_claimed_identity":false,"significant_resources":true,"check":null}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe798-embedded-irreplaceable-secret-proved"
    payload := r#"{"cwe":"CWE-798","evidence":{"in_scope":true,"reached":true,"has_credential":true,"used":true,"embedded":true,"can_replace":false}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe798-admin-replaceable-secret-refuted"
    payload := r#"{"cwe":"CWE-798","evidence":{"in_scope":true,"reached":true,"has_credential":true,"used":true,"embedded":true,"can_replace":true}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  { name := "cwe295-skipped-cert-check-proved"
    payload := r#"{"cwe":"CWE-295","evidence":{"in_scope":true,"received":true,"must_validate":true,"certificate_valid":false,"check":null}}"#
    wantVerdict := "proved", wantLifts := some [] },
  -- 10. Deserialization & Code Injection (CWE-502, CWE-94)
  { name := "cwe502-untrusted-unchecked-deser-proved"
    payload := r#"{"cwe":"CWE-502","evidence":{"origin_trusted":false,"admissible":true,"decoded":true,"ensures_valid":false}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe502-trusted-origin-refuted"
    payload := r#"{"cwe":"CWE-502","evidence":{"origin_trusted":true,"admissible":true,"decoded":true,"ensures_valid":false}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  { name := "cwe94-code-injection-lifts-74-138"
    payload := r#"{"cwe":"CWE-94","evidence":{"in_scope":true,"received":true,"externally_influenced":true,"constructed":true,"contains_special_element":true,"reaches_code_use":true,"preserves_intended_meaning":false}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-74", "CWE-138"] },
  -- 11. Memory & Resource Lifecycle (CWE-476, CWE-416 -> 672, CWE-415, CWE-772 -> 404, CWE-404)
  { name := "cwe476-null-deref-proved"
    payload := r#"{"cwe":"CWE-476","evidence":{"in_scope":true,"dereferences":true,"expected_valid":true,"is_null":true}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe416-uaf-trace-witness-lifts-672"
    payload := r#"{"cwe":"CWE-416","evidence":{"in_scope":true,"events":["alloc","use","free","use"]}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-672"] },
  { name := "cwe416-clean-trace-rejected-without-safety-overclaim"
    payload := r#"{"cwe":"CWE-416","evidence":{"in_scope":true,"events":["alloc","use","free"]}}"#
    wantVerdict := "rejected" },
  { name := "cwe415-double-free-trace-witness-proved"
    payload := r#"{"cwe":"CWE-415","evidence":{"in_scope":true,"events":["alloc","free","free"]}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe772-missing-release-lifts-404"
    payload := r#"{"cwe":"CWE-772","evidence":{"in_scope":true,"release_due":true,"events":["acquire","end_lifetime"]}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-404"] },
  { name := "cwe772-released-resource-refuted"
    payload := r#"{"cwe":"CWE-772","evidence":{"in_scope":true,"release_due":true,"events":["acquire","release","end_lifetime"]}}"#
    wantVerdict := "refuted", wantLifts := some [] },
  { name := "cwe404-corrupt-release-proved"
    payload := r#"{"cwe":"CWE-404","evidence":{"in_scope":true,"release_due":true,"events":["acquire","corrupt_release"]}}"#
    wantVerdict := "proved", wantLifts := some [] },
  -- 12. Concurrency & TOCTOU (`TransitionSystem.Runs` trace witnesses)
  { name := "cwe362-interleaved-race-trace-lifts-662"
    payload := r#"{"cwe":"CWE-362","evidence":{"in_scope":true,"shared":true,"requires_exclusive":true,"events":[{"op":"enter_exclusive","actor":1},{"op":"modify","actor":2},{"op":"exit_exclusive","actor":1}]}}"#
    wantVerdict := "proved", wantLifts := some ["CWE-662"] },
  { name := "cwe362-serialized-trace-rejected"
    payload := r#"{"cwe":"CWE-362","evidence":{"in_scope":true,"shared":true,"requires_exclusive":true,"events":[{"op":"enter_exclusive","actor":1},{"op":"modify","actor":1},{"op":"exit_exclusive","actor":1},{"op":"modify","actor":2}]}}"#
    wantVerdict := "rejected" },
  { name := "cwe362-safe-expect-rejected-for-witness-mode"
    payload := r#"{"cwe":"CWE-362","expect":"safe","evidence":{"in_scope":true,"shared":true,"requires_exclusive":true,"events":[]}}"#
    wantVerdict := "rejected" },
  { name := "cwe367-toctou-trace-witness-proved"
    payload := r#"{"cwe":"CWE-367","evidence":{"in_scope":true,"events":["check","invalidate","use"]}}"#
    wantVerdict := "proved", wantLifts := some [] },
  { name := "cwe367-restored-before-use-rejected"
    payload := r#"{"cwe":"CWE-367","evidence":{"in_scope":true,"events":["check","invalidate","restore","use"]}}"#
    wantVerdict := "rejected" }
]

def main : IO UInt32 := do
  if !(← checkSha256Vectors) then
    return 1

  let fixturePath : System.FilePath := "VulnologyTests/fixtures/http-query-handler.py"
  let httpBytes ← IO.FS.readBinFile fixturePath
  let httpSha := Sha256.digestHex httpBytes
  let cases := buildCases httpSha httpBytes.size

  let dirs ← resolveOleanDirs none
  let env ← loadKernelEnv dirs

  let t0 ← IO.monoNanosNow
  let mut fails := 0
  for c in cases do
    let payload ← match Json.parse c.payload with
      | .ok j => pure j
      | .error err =>
        IO.eprintln s!"FAIL {c.name}: invalid test JSON: {err}"
        fails := fails + 1
        continue
    let res ← verifyRequest env "." payload
    let gotVerdict := (res.getObjValAs? String "verdict").toOption.getD ""
    let gotLifts := (res.getObjValAs? (List String) "lifted_parents").toOption.getD []
    let liftsOk := match c.wantLifts with
      | none => true
      | some w => gotLifts == w
    if gotVerdict == c.wantVerdict && liftsOk then
      let axioms := (res.getObjValAs? (List String) "axioms").toOption.getD []
      IO.println s!"PASS {c.name} ({gotVerdict}, lifts={gotLifts}, axioms={axioms})"
    else
      IO.eprintln s!"FAIL {c.name}: expected verdict={c.wantVerdict} lifts={c.wantLifts}, got {res.compress}"
      fails := fails + 1

  let t1 ← IO.monoNanosNow
  let wallMs := (t1 - t0).toFloat / 1000000.0
  IO.println s!"PASS sha256 vectors + VulnologyTests.Smoke/Corpus + {cases.length - fails}/{cases.length} native kernel cases ({wallMs.toString.take 6} ms)"
  return if fails == 0 then 0 else 1
