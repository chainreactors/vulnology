namespace StreamLifetimes

open CWE.Material CWE.ResourceCallsSource

def implementation := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def approval : Option Approval := material% GroundedSource.snippet2

end StreamLifetimes
