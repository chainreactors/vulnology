namespace ConstantCodeFixture
open CWE.Material CWE.LiteralDelivery.ConstantCode

def source := GroundedSource.snippet0
def receipt : Report := material% GroundedSource.snippet1
def review : Review := material% GroundedSource.snippet2
def domain : List String := material% GroundedSource.snippet3

def observed (revision : String) : Input := ⟨receipt, domain, revision⟩
abbrev dynamicRule := rule .dynamic
abbrev savedRule := rule .saved

end ConstantCodeFixture
