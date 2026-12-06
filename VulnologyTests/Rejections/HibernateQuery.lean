import VulnologyTests.Assert
import Vulnology.CWE.HibernateQuery

namespace VulnologyTests.Rejections.HibernateQuery

-- 564-bound-value-overclaim
expect_proof_error
example : (
open CWE CWE.Hibernate in (⟨.hql,.other "HQL",true,true,true,false⟩ : Sample).finding
) :=
by decide

end VulnologyTests.Rejections.HibernateQuery
