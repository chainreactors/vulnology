namespace BeanMonitorFixture
open CWE.Material CWE.BeanSynchronization.Java

def source := GroundedSource.snippet0
def receipt : CWE.MonitorBlock.Source.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2

end BeanMonitorFixture
