namespace QueryCursorFixture
open CWE.Material

def source := GroundedSource.snippet0
def report : CWE.QueryCursorSource.Report := material% GroundedSource.snippet1
def review : Option CWE.DatabaseCursorSource.Review := material% GroundedSource.snippet2

end QueryCursorFixture
