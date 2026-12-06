namespace SourceCompilerDiagnostics

open CWE.Material CWE.CompilerDiagnostics.Source

def build : Build := material% GroundedSource.snippet0
def policy : Policy := material% GroundedSource.snippet1
def assessed := assess policy build

end SourceCompilerDiagnostics
