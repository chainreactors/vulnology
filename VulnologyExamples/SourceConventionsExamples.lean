import Vulnology.Mod.SourceConventionsSource

namespace CWE.Conventions.Examples

open Text

def designRule : Rule String Nat Unit :=
  ⟨"diagram", .general, (fun _ => true), fun text => .ok (if text == "approved design" then [] else [1])⟩

def design : Assessment String Nat Unit := ⟨"outdated design", .design, [designRule]⟩

def outside : Rule String Nat Unit := { designRule with applies := fun _ => false }

def formattingOnly : Assessment File Nat Text.Error :=
  ⟨⟨"scope", "body\n"⟩, .sourceCode,
   [⟨"line-layout", .otherStyle, (fun _ => true), (fun _ => .ok [1])⟩]⟩

def spaces : Rule File Nat Text.Error := (Requirement.indentation ' ').rule "indent" "scope"

def trailing : Rule File Nat Text.Error := Requirement.noTrailingSpace.rule "trailing" "scope"

def header : Rule File Nat Text.Error := (Requirement.standardPrologue ["// purpose: demo".toList]).rule "header" "scope"

end CWE.Conventions.Examples
