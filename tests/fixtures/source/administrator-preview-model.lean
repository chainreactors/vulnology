namespace AdministratorPreviewFixture
open CWE.Material CWE.AdministratorControl.Preview

def source := GroundedSource.snippet0
def report : CWE.UI.Preview.Report := material% GroundedSource.snippet1
def release : CWE.UI.Preview.Approval := material% GroundedSource.snippet2
def deployment : Deployment := material% GroundedSource.snippet3
def review : Review := ⟨release, deployment⟩

end AdministratorPreviewFixture
