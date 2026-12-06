import Vulnology.Runner.Kernel

open Lean
open Vulnology.Core
open Vulnology.Runner

private structure CliOpts where
  cmd : String := "verify"
  inputFile : Option System.FilePath := none
  baseDir : System.FilePath := "."
  oleanDir : Option System.FilePath := none

private def parseArgs (args : List String) : Except String CliOpts := do
  let mut opts : CliOpts := {}
  let mut rest := args
  match rest with
  | c :: tl =>
    if c == "verify" || c == "serve" || c == "list" || c == "selftest" then
      opts := { opts with cmd := c }
      rest := tl
    else if c == "-h" || c == "--help" then
      opts := { opts with cmd := "help" }
      rest := []
  | [] => pure ()

  while !rest.isEmpty do
    match rest with
    | "--base-dir" :: dir :: tl =>
      opts := { opts with baseDir := System.FilePath.mk dir }
      rest := tl
    | "--olean-dir" :: dir :: tl =>
      opts := { opts with oleanDir := some (System.FilePath.mk dir) }
      rest := tl
    | "-h" :: _ | "--help" :: _ =>
      return { opts with cmd := "help" }
    | flag :: tl =>
      if flag.startsWith "-" then
        throw s!"unknown option: {flag}"
      else
        opts := { opts with inputFile := some (System.FilePath.mk flag) }
        rest := tl
    | [] => break
  return opts

private def printUsage : IO Unit := do
  IO.println "vulnology — native Lean 4 formal vulnerability verifier"
  IO.println ""
  IO.println "Usage:"
  IO.println "  vulnology verify [evidence.json] [--base-dir DIR] [--olean-dir DIR]"
  IO.println "  vulnology serve                  [--base-dir DIR] [--olean-dir DIR]"
  IO.println "  vulnology list"
  IO.println "  vulnology selftest               [--olean-dir DIR]"

private def resolveOleanDirs (optDir : Option System.FilePath) : IO (List System.FilePath) := do
  let mut dirs : List System.FilePath := []
  if let some d := optDir then
    dirs := dirs ++ [d]
  if let some envDir ← IO.getEnv "VULNOLOGY_OLEAN_DIR" then
    dirs := dirs ++ [System.FilePath.mk envDir]
  dirs := dirs ++ [System.FilePath.mk ".lake/build/lib/lean"]
  let appDir ← IO.appDir
  dirs := dirs ++ [appDir / ".." / "lib" / "lean"]
  return dirs

private def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  repeat do
    let chunk ← stdin.getLine
    if chunk.isEmpty then
      break
    acc := acc ++ chunk
  return acc

private def verdictStr (j : Json) : String :=
  match j.getObjValAs? String "verdict" with
  | .ok s => s
  | .error _ => ""

private def runSelfTest (oleanDirs : List System.FilePath) : IO UInt32 := do
  -- 1. FIPS 180-4 SHA-256 test vectors
  let vEmpty := Sha256.digestHex "".toUTF8
  let wantEmpty := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  if vEmpty != wantEmpty then
    IO.eprintln s!"FAIL sha256(''): got {vEmpty}, want {wantEmpty}"
    return 1

  let vAbc := Sha256.digestHex "abc".toUTF8
  let wantAbc := "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  if vAbc != wantAbc then
    IO.eprintln s!"FAIL sha256('abc'): got {vAbc}, want {wantAbc}"
    return 1

  let vLong := Sha256.digestHex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
  let wantLong := "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  if vLong != wantLong then
    IO.eprintln s!"FAIL sha256(448-bit): got {vLong}, want {wantLong}"
    return 1

  -- 2. Native in-process Lean 4 C++ kernel check (proved + parent lift + refuted)
  let env ← loadKernelEnv oleanDirs
  let reqProve : Json := Json.mkObj [
    ("cwe", .str "CWE-862"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("required", .bool true), ("intended", .bool false),
      ("specified", .bool false), ("effective", .bool true), ("check", .null)
    ])
  ]
  let resProve ← verifyRequest env "." reqProve
  if verdictStr resProve != "proved" then
    IO.eprintln s!"FAIL selftest prove: {resProve.compress}"
    return 1

  let reqRefute : Json := Json.mkObj [
    ("cwe", .str "CWE-862"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("required", .bool false), ("intended", .bool true),
      ("specified", .bool true), ("effective", .bool true), ("check", .null)
    ])
  ]
  let resRefute ← verifyRequest env "." reqRefute
  if verdictStr resRefute != "refuted" then
    IO.eprintln s!"FAIL selftest refute: {resRefute.compress}"
    return 1

  IO.println s!"PASS selftest (sha256=ok, kernel_prove={resProve.compress}, kernel_refute={resRefute.compress})"
  return 0

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error err =>
      IO.eprintln s!"error: {err}"
      return 2

  match opts.cmd with
  | "help" =>
    printUsage
    return 0
  | "list" =>
    let entries := registry.map fun spec =>
      Json.mkObj [
        ("cwe", .str spec.cwe),
        ("lifts", Json.arr (spec.lifts.map (fun l => Json.str l.parentCwe)).toArray)
      ]
    IO.println (Json.pretty (Json.arr entries.toArray))
    return 0
  | "selftest" =>
    let dirs ← resolveOleanDirs opts.oleanDir
    runSelfTest dirs
  | "serve" =>
    -- Persistent JSONL mode: load .olean environment ONCE, verify each line in milliseconds
    let dirs ← resolveOleanDirs opts.oleanDir
    let env ← loadKernelEnv dirs
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    repeat do
      let line ← stdin.getLine
      if line.isEmpty then
        break
      let trimmed := line.trim
      if trimmed.isEmpty then
        continue
      let resp ← match Json.parse trimmed with
        | .ok payload => verifyRequest env opts.baseDir payload
        | .error err => pure (Json.mkObj [("verdict", .str "rejected"), ("error", .str s!"invalid JSON: {err}")])
      stdout.putStrLn resp.compress
      stdout.flush
    return 0
  | _ =>
    let raw ← match opts.inputFile with
      | some p => IO.FS.readFile p
      | none => readAllStdin
    let payload ← match Json.parse raw with
      | .ok j => pure j
      | .error err =>
        IO.println (Json.pretty (Json.mkObj [("verdict", .str "rejected"), ("error", .str s!"invalid JSON: {err}")]))
        return 1
    let dirs ← resolveOleanDirs opts.oleanDir
    let env ← loadKernelEnv dirs
    let resp ← verifyRequest env opts.baseDir payload
    IO.println (Json.pretty resp)
    match verdictStr resp with
    | "proved" | "safe" => return 0
    | _ => return 1
