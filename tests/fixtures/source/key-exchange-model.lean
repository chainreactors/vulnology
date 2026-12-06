namespace KeyExchangeFixture
open CWE.Material CWE.KeyExchange.TLS

def source := GroundedSource.snippet0
def report : CWE.TLSExchange.Report := material% GroundedSource.snippet1
def policy : Policy := material% GroundedSource.snippet2
def driver := GroundedSource.snippet3

end KeyExchangeFixture
