import Vulnology.Theories.Material

namespace CWE.WebTransport

inductive Guarantee where | NONE | INTEGRAL | CONFIDENTIAL
  deriving DecidableEq, Lean.FromJson

end CWE.WebTransport
