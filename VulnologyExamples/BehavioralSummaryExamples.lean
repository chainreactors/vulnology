import Vulnology.CWE.BehavioralSummarySource

namespace CWE.BehavioralSummary.Examples

def output : Requirement := ⟨⟨.output, "result"⟩, .either, ["ASCII"]⟩
def effect : Requirement := ⟨⟨.effect, "writes"⟩, .documentation, ["none"]⟩
def sparse : Summary String := ⟨"format", none, some []⟩
def signed : Summary String := ⟨"format", some [(output.detail, "ASCII")], none⟩
def documented : Summary String := ⟨"format", some [], some [(output.detail, "unknown")]⟩

end CWE.BehavioralSummary.Examples
