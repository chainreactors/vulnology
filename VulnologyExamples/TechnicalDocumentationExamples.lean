import Vulnology.CWE.TechnicalDocumentationSource

namespace CWE.TechnicalDocumentation.Examples

def standard : Standard := ⟨"widget", [⟨.design, "startup", ["validate configuration"]⟩]⟩
def complete : Corpus := ⟨"widget", some true, fun _ => some [("startup", "validate configuration")]⟩
def absent : Corpus := ⟨"widget", some false, fun _ => some []⟩
def unknown : Corpus := ⟨"widget", none, fun _ => none⟩
def other : Corpus := ⟨"other", some true, fun _ => some []⟩

end CWE.TechnicalDocumentation.Examples
