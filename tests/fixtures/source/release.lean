namespace SourceRelease

def release (state : CWE.ResourceExamples.Machine) (generation : Nat) :
    Option CWE.ResourceExamples.Machine :=
  if state.live && generation == state.generation then
    some (CWE.ResourceExamples.effect state (.release generation))
  else none

end SourceRelease
