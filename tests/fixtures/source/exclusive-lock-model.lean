namespace LockCoverageFixture
open CWE.Material CWE.QueueLock
def source := GroundedSource.snippet0
def receipt : Receipt := material% GroundedSource.snippet1
def review : CWE.ExclusiveLockSource.Review := material% GroundedSource.snippet2
end LockCoverageFixture
