import Vulnology.CWE.CWE1127InsufficientCompilerDiagnostics

namespace CWE.CompilerDiagnostics.Examples

open CompilerDiagnostics

def approval : Approval Nat Nat := ⟨1, [(2, .warning), (3, .error)]⟩
def below : Compilation Nat Nat := ⟨1, [(0, .error), (2, .disabled), (3, .warning)]⟩
def meets : Compilation Nat Nat := ⟨1, [(2, .error), (3, .error)]⟩
def absent : Compilation Nat Nat := ⟨1, [(2, .warning)]⟩
def incomplete : Compilation Nat Nat := ⟨1, [(2, .disabled)]⟩
def duplicate : Compilation Nat Nat := ⟨1, [(2, .warning), (2, .warning), (3, .error)]⟩

end CWE.CompilerDiagnostics.Examples
