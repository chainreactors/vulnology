namespace CommentReviewExample

open CWE.Material CWE.CommentContent

def implementation := GroundedSource.snippet0
def report : CWE.Conventions.CommentStyle.Source.Report := material% GroundedSource.snippet1
def approval : Option Approval := material% GroundedSource.snippet2

end CommentReviewExample
