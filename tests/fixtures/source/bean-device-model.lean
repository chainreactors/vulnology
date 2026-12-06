namespace BeanDeviceFixture
open CWE.Material CWE.BeanDevice

def source := GroundedSource.snippet0
def receipt : CWE.JavaObjectMethod.Calls.Report := material% GroundedSource.snippet1
def review : Java.Review := material% GroundedSource.snippet2
def graphics := Java.rule .graphics
def files := Java.rule .fileSystem

end BeanDeviceFixture
