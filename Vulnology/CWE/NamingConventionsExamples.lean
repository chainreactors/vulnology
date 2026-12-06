import Vulnology.CWE.NamingConventionsSource

namespace CWE.Conventions.Naming.Examples

open Source

def file : File := ⟨"sample", "go", "revision", "runTask type_name"⟩
def report : Report := ⟨"witness-declaration-names-source/1", "go", "revision", [⟨0, "runTask", "callable"⟩, ⟨8, "type_name", "type"⟩]⟩
def policy : Policy := ⟨"witness-naming-policy/1", "sample", "go", "type", "lower-snake"⟩

def documentation : Assessment String Nat Unit :=
  ⟨"data_type", .documentation, [⟨"symbol-names", .naming, (fun _ => true), fun name =>
    .ok (if Format.upperInitial.accepts name.toList then [] else [1])⟩]⟩

end CWE.Conventions.Naming.Examples
