namespace DtdIntakeFixture
open CWE.Material CWE.DtdIntake

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev inspectIntake := rule

end DtdIntakeFixture
