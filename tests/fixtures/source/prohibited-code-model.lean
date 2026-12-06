namespace SourceProhibitedCode

open CWE.Material CWE.ProhibitedCode.Source

def inventory : Inventory := material% GroundedSource.snippet0
def approval : Approval := material% GroundedSource.snippet1
def policy := approval.policy
def uses := inventory.observed approval.scope

end SourceProhibitedCode
