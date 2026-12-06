import Vulnology.CWE.UnquotedPathExposure

namespace CWE.SearchPathSyntax.Examples

def field : Element String := ⟨"north annex", false, [5], ["north","annex"]⟩
def quoted : Element String := ⟨"north annex", true, [], ["north annex"]⟩
def noSplit : Element String := ⟨"north annex", false, [], ["north annex"]⟩
def uses (p : List String) : SearchOrder Unit Unit String := ⟨fun _ _ => some p⟩

theorem split_path : UnquotedSearchPathOrElement (uses ["north","annex"]) () () [field] := by decide
theorem qualified : ¬ UnquotedSearchPathOrElement (uses ["north annex"]) () () [quoted] := by decide
theorem inert : ¬ UnquotedSearchPathOrElement (uses ["north annex"]) () () [noSplit] := by decide
theorem unrelated_use : ¬ UnquotedSearchPathOrElement (uses ["east"]) () () [field] := by decide

theorem without_exposure (p : ControlSphereExposure Unit Unit Unit String Unit) :
    UnquotedSearchPathOrElement (uses ["north","annex"]) () () [field] ∧
    ¬ ExposureOfResourceToWrongSphere (delivery p (fun _ => (none : Option (String × String)))) () :=
  ⟨split_path, no_delivery rfl⟩

end CWE.SearchPathSyntax.Examples
