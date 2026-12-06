namespace SubscriptionSource

open CWE.Material CWE.Subscription

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def policy : Policy (Option Groups.Requirement) := material% GroundedSource.snippet2

end SubscriptionSource
