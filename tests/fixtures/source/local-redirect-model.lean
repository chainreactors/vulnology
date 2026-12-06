namespace LocalRedirectFixture
open CWE.Material CWE.WebRedirect.Python

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
abbrev destination := rule .destination
abbrev termination := rule .termination

end LocalRedirectFixture
