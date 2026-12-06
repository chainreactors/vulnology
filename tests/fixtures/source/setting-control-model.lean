namespace SettingControlFixture
open CWE.Material

def source := GroundedSource.snippet0
def report : CWE.DataInitializerSource.Report := material% GroundedSource.snippet1
def first : CWE.AppliedSettingSource.Settings := material% GroundedSource.snippet2
def second : CWE.AppliedSettingSource.Settings := material% GroundedSource.snippet3
def review : CWE.SettingControl.Source.Review := material% GroundedSource.snippet4

end SettingControlFixture
