namespace SourceDatabasePool

open CWE.Material CWE.DatabaseConnection.Source

def query := GroundedSource.snippet0
def schema := GroundedSource.snippet1
def report : Report := material% GroundedSource.snippet2
def approval : Option Approval := material% GroundedSource.snippet3

end SourceDatabasePool
