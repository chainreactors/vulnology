namespace ComponentExample

open CWE.Material

def query := GroundedSource.snippet0
def schema := GroundedSource.snippet1
def report : CWE.DatabaseConnection.Source.Report := material% GroundedSource.snippet2
def approval : Option (CWE.ComponentReview.Source.Approval CWE.ComponentMaintenance.Review) :=
  material% GroundedSource.snippet3

end ComponentExample
