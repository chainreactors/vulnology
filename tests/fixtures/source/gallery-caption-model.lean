namespace GalleryCaptionFixture
open CWE.Material CWE.InferenceSettings.Caption
def source := GroundedSource.snippet0
def receipt : CWE.CaptionReplay.Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
end GalleryCaptionFixture
