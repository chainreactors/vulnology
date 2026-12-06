namespace SourceBoundarySurface

open CWE.Material CWE.AttackSurface.Source

def manifest : Manifest := material% GroundedSource.snippet0
def approved : Policy := material% GroundedSource.snippet1
def measured : Except Error Nat := measureManifest approved manifest

end SourceBoundarySurface
