namespace ReviewAssignment

open CWE.Material CWE.ReviewQueue

def source := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def policy : Policy (Facet.Rule .entropy) := material% GroundedSource.snippet2

end ReviewAssignment
