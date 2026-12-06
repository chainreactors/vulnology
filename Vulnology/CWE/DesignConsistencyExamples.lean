import Vulnology.CWE.DesignConsistencySource

namespace CWE.DesignConsistency.Examples

def documented : Design String Bool String Nat := ⟨[⟨"label", true, "blue", 5⟩]⟩
def absent : Design String Bool String Nat := ⟨[]⟩
def differs : ClaimObservation.Behavior String Bool String := ⟨"label", fun _ => some "green"⟩
def agrees : ClaimObservation.Behavior String Bool String := ⟨"label", fun _ => some "blue"⟩
def other : ClaimObservation.Behavior String Bool String := ⟨"other", fun _ => some "green"⟩
def unknown : ClaimObservation.Behavior String Bool String := ⟨"label", fun _ => none⟩
def otherAspect : ClaimObservation.Behavior String Bool String := ⟨"label", fun aspect => if aspect then none else some "green"⟩

end CWE.DesignConsistency.Examples
