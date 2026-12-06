namespace SourceEnvironmentValue

open CWE.Material

def implementation := GroundedSource.snippet0
def report : CWE.DataInitializerSource.Report := material% GroundedSource.snippet1
def approval : Option CWE.EnvironmentValueSource.Approval := material% GroundedSource.snippet2
def settings : Option CWE.EnvironmentValueSource.Settings := material% GroundedSource.snippet3

end SourceEnvironmentValue
