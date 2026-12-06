namespace SourcePrimaryBypass

open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol

def enter (attempt : Attempt) (state : CopyState) : Result :=
  let check := AuthenticationProtocol.repaired attempt.request
  let initial : Memory := ⟨List.replicate state.capacity 0, if check = some true then 1 else 0⟩
  let copied :=
    if state.checked && decide (state.capacity < state.payload.length)
    then .error (.bounds state.payload.length state.capacity) else copy initial 0 state.payload
  ⟨some attempt, AuthenticationOutcome.gated attempt.request.claim check, copied⟩

end SourcePrimaryBypass
