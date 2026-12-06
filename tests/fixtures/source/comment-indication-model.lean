namespace CommentIndicationFixture

open CWE.Material CWE.CommentIndication.Source

def source := GroundedSource.snippet0
def receipt : CWE.Conventions.CommentStyle.Source.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end CommentIndicationFixture
