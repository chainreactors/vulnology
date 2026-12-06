import Vulnology.CWE.CommentAccuracySource

namespace CWE.SourceCommentAccuracy.Examples

open ClaimObservation

def claim : Claim String Bool String Nat := ⟨"label", true, "blue", 12⟩
def observed : Behavior String Bool String := ⟨"label", fun aspect => if aspect then some "green" else none⟩
def other : Behavior String Bool String := ⟨"other", fun _ => some "green"⟩
def unknown : Behavior String Bool String := ⟨"label", fun aspect => if aspect then none else some "green"⟩

end CWE.SourceCommentAccuracy.Examples
