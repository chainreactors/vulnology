namespace PasswordWorkFixture
open CWE.Material CWE.PasswordHashWork.Source

def source := GroundedSource.snippet0
def receipt : Receipt := material% GroundedSource.snippet1
def calibration : Calibration := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3
def observed (revision : String) : Input := ⟨receipt, calibration, revision⟩

end PasswordWorkFixture
