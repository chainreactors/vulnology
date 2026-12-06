import Vulnology.Core.Verify
import Vulnology.CWE.HttpQuery

namespace Vulnology.Adapters.HttpQuery

open CWE Vulnology.Core

/-- CWE-598: Use of GET/HTTP Request with Sensitive Query Strings.
    Direct typed evidence over `CWE.HttpQuery.Receipt`: host validates source
    hashes and extracts query units once outside the kernel. -/
abbrev HttpQueryEvidence := CWE.HttpQuery.Receipt String String

def checkHttpQuery (e : HttpQueryEvidence) : Bool :=
  CWE.HttpQuery.Receipt.hasSensitiveQuery e

theorem checkHttpQuery_sound (e : HttpQueryEvidence) :
    checkHttpQuery e = true ↔ UseOfHttpRequestWithSensitiveQueryString e.model :=
  CWE.HttpQuery.Receipt.correct e

instance : DecidableWeakness HttpQueryEvidence
    (fun e => UseOfHttpRequestWithSensitiveQueryString e.model) where
  check := checkHttpQuery
  sound := checkHttpQuery_sound

end Vulnology.Adapters.HttpQuery
