namespace SourceRelease

def release (state : CWE.ResourceExamples.Machine) (generation : Nat) :
    Option CWE.ResourceExamples.Machine :=
  some (CWE.ResourceExamples.effect state (.release generation))

end SourceRelease
