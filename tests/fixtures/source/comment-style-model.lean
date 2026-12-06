namespace SourceCommentStyle

open CWE.Material CWE.Conventions.CommentStyle.Source

def file (language revision : String) : File := ⟨"sample", language, revision, GroundedSource.snippet0⟩

def report : Report := material% GroundedSource.snippet1
def policy : Policy := material% GroundedSource.snippet2

end SourceCommentStyle
