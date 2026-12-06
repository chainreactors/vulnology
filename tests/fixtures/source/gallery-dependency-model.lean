namespace GalleryDependencyFixture
open CWE.Material CWE.VulnerableDependency.Npm

def source := GroundedSource.snippet0
def lock : Lock := material% GroundedSource.snippet0
def manifest : Manifest := material% GroundedSource.snippet1
def report : Report := material% GroundedSource.snippet2
def advisory : AdvisoryRecord := material% GroundedSource.snippet3
def review : Approval := material% GroundedSource.snippet4
def material (mr ar : String) : Material := ⟨lock,manifest,report,advisory,mr,ar⟩

end GalleryDependencyFixture
