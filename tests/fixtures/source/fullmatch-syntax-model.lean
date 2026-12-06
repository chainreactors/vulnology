namespace SourcePythonFullmatch

open CWE.Material CWE.PythonFullmatch

def implementation := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def approval : Option Approval := material% GroundedSource.snippet2

end SourcePythonFullmatch

namespace SourcePythonFullmatch

open CWE.Material CWE.FullmatchSyntax
def grammar : Option Grammar := material% GroundedSource.snippet3

end SourcePythonFullmatch
