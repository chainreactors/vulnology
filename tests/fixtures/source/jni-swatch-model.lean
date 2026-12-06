namespace JNISwatchFixture
open CWE.Material CWE.JNI.Source

def source := GroundedSource.snippet0
def nativeSource := GroundedSource.snippet1
def receipt : Report := material% GroundedSource.snippet2
def review : Review := material% GroundedSource.snippet3

def crossing := crossingRule nativeSource "742eeb0b063b341c61cb7bb06c73603e7f0e0327cb51022bfacdb871b898dad1"
def weakness := weaknessRule nativeSource "742eeb0b063b341c61cb7bb06c73603e7f0e0327cb51022bfacdb871b898dad1"
end JNISwatchFixture
