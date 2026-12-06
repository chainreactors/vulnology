namespace TomcatCore

/-- The binary release whose servlet/session observations are implemented by
the offline container adapters. The independent review also pins the digest. -/
def matchesRelease (version revision : String) : Bool :=
  version == "9.0.100.0" && revision == "8ec0cd13e25c1d5a748aae4d6e918b5400d44ebd32710c418b47d6187c6e9d49"

end TomcatCore
