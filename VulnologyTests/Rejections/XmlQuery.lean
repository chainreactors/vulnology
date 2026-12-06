import VulnologyTests.Assert
import Vulnology.CWE.XmlQuery

namespace VulnologyTests.Rejections.XmlQuery

-- 643-preserved-overclaim
expect_proof_error
example : (
open CWE CWE.XMLQuery in Violation .xpath (⟨.xpath,true,true,true,true,["first"],["first"]⟩ : Observation).model ()
) :=
by decide

-- 652-preserved-overclaim
expect_proof_error
example : (
open CWE CWE.XMLQuery in Violation .xquery (⟨.xquery,true,true,true,true,["first"],["first"]⟩ : Observation).model ()
) :=
by decide

end VulnologyTests.Rejections.XmlQuery
