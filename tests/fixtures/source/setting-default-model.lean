namespace AppliedSettingFixture
open CWE.Material

def implementation := GroundedSource.snippet0
def report : CWE.DataInitializerSource.Report := material% GroundedSource.snippet1
def review : CWE.DefaultSettingPolicy.Source.Review := material% GroundedSource.snippet2
def settings : CWE.AppliedSettingSource.Settings := material% GroundedSource.snippet3

end AppliedSettingFixture
