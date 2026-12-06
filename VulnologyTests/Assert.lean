import Lean

/-! Native Lean 4 negative-test elaborators for `VulnologyTests`.
    `expect_proof_error` verifies that an `example` or declaration fails elaboration
    due to a genuine proof/type/tactic mismatch (never a syntax or scope error) and
    without using `sorry`, then restores the command state cleanly.
    `expect_sorry` verifies that a proof using `sorry` is caught by the kernel/elaborator. -/
namespace VulnologyTests.Assert

open Lean Elab Command

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isSyntaxOrScopeError (msg : String) : Bool :=
  containsSubstr msg "unknown identifier" ||
  containsSubstr msg "unknown constant" ||
  containsSubstr msg "unknown namespace" ||
  containsSubstr msg "unknown tactic" ||
  containsSubstr msg "expected token" ||
  containsSubstr msg "unexpected token" ||
  containsSubstr msg "unterminated"

elab "expect_proof_error " cmd:command : command => do
  let savedState ← get
  let opts := (← getOptions).setBool `Elab.async false
  modify fun st => { st with messages := {}, scopes := st.scopes.map fun sc => { sc with opts := opts } }
  let mut threw : Option String := none
  try
    elabCommand cmd
  catch ex =>
    threw := some (← ex.toMessageData.toString)
  let msgs := (← get).messages
  set savedState
  let mut errTexts : List String := []
  let mut sorryFound := false
  for m in msgs.toList do
    let s ← m.data.toString
    if containsSubstr s "uses 'sorry'" then
      sorryFound := true
    if m.severity == .error then
      errTexts := errTexts ++ [s]
  if let some t := threw then
    errTexts := errTexts ++ [t]
  if sorryFound then
    throwError "expect_proof_error: proof used 'sorry' instead of failing cleanly"
  if errTexts.isEmpty then
    throwError "expect_proof_error: expected Lean to reject the submitted proof, but it was accepted"
  if errTexts.any isSyntaxOrScopeError then
    throwError m!"expect_proof_error: rejected for syntax/scope error instead of proof mismatch:\n{String.intercalate "\n---\n" errTexts}"

elab "expect_sorry " cmd:command : command => do
  let savedState ← get
  let opts := (← getOptions).setBool `Elab.async false
  modify fun st => { st with messages := {}, scopes := st.scopes.map fun sc => { sc with opts := opts } }
  try
    elabCommand cmd
  catch _ =>
    pure ()
  let msgs := (← get).messages
  set savedState
  let mut sorryFound := false
  for m in msgs.toList do
    let s ← m.data.toString
    if containsSubstr s "uses 'sorry'" then
      sorryFound := true
  if !sorryFound then
    throwError "expect_sorry: expected Lean to report 'sorry', but it did not"

end VulnologyTests.Assert
