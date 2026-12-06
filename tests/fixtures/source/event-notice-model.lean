namespace EventNoticeFixture
open CWE.Material CWE.EventNotice
def source := GroundedSource.snippet0
def receipt : CWE.WorkChannel.Python.Report := material% GroundedSource.snippet1
def approved : CWE.WorkChannel.Python.Review := material% GroundedSource.snippet2
def policy : Policy := material% GroundedSource.snippet3
def input (reviewRevision : String) : Input := ⟨receipt,approved,reviewRevision⟩
end EventNoticeFixture
