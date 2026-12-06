namespace ServletAuthorizationFixture
open CWE.Material CWE.ServletDescriptor CWE.WebResourceAuthorization.Servlet

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end ServletAuthorizationFixture
