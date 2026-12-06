import Vulnology.CWE.HttpQueryDisclosure

namespace VulnologyTests.Proofs.HttpQueryDisclosure

theorem case_598_sent_to_denied : (
open CWE CWE.HttpQuery in ∀ {M O R I A : Type} (q : HttpQuery M I) (s : SentInformation O R I A) (o : O) (r : R) (a : A), s.content.inScope o → s.content.produced o r → s.transmitted o r a → (∀ i, q.inQuery i → s.content.contains r i) → (∀ i, q.sensitive i → s.content.sensitive i) → (∀ i, q.inQuery i → q.sensitive i → s.authorization a i = some false) → UseOfHttpRequestWithSensitiveQueryString q → SensitiveInformationInSentData s o
) :=
@CWE.HttpQuery.sent_to_denied

theorem case_598_authorized_recipient : (
open CWE CWE.HttpQuery in ∀ {M I O R A : Type} (method : M) (i : I) (s : SentInformation O R I A) (o : O), (∀ a i, s.authorization a i = some true) → UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (some method) [i] [i]).model ∧ ¬ SensitiveInformationInSentData s o
) :=
@CWE.HttpQuery.authorized_recipient

end VulnologyTests.Proofs.HttpQueryDisclosure
