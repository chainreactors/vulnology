namespace PosixReadSource

open CWE.Material CWE.TemporaryPermissions.Posix

def source := GroundedSource.snippet0
def reader := GroundedSource.snippet1
def report : ReadReport := material% GroundedSource.snippet2
def policy : ReadPolicy := material% GroundedSource.snippet3

end PosixReadSource
