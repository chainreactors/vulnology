import Vulnology.CWE.HttpQuery
import Vulnology.CWE.InformationTransferModel

namespace CWE.HttpQuery

/-- Transmission and lack of authorization are independent of placement in
the request. The parent uses the same request artifact and information. -/
theorem sent_to_denied {M O R I A : Type} (q : HttpQuery M I) (s : SentInformation O R I A)
    (o : O) (request : R) (actor : A)
    (observed : s.content.inScope o) (produced : s.content.produced o request)
    (sent : s.transmitted o request actor)
    (contains : ∀ i, q.inQuery i → s.content.contains request i)
    (sensitive : ∀ i, q.sensitive i → s.content.sensitive i)
    (denied : ∀ i, q.inQuery i → q.sensitive i → s.authorization actor i = some false)
    (weak : UseOfHttpRequestWithSensitiveQueryString q) : SensitiveInformationInSentData s o := by
  obtain ⟨_, i, inQuery, classified⟩ := weak
  exact ⟨request, i, actor, ⟨observed, produced, contains i inQuery, sensitive i classified⟩,
    sent, denied i inQuery classified⟩

theorem authorized_recipient {M I O R A : Type} (method : M) (i : I) (s : SentInformation O R I A) (o : O)
    (authorized : ∀ actor info, s.authorization actor info = some true) :
    UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (some method) [i] [i]).model ∧
      ¬ SensitiveInformationInSentData s o := by
  refine ⟨⟨rfl, i, List.mem_singleton_self _, List.mem_singleton_self _⟩, ?_⟩
  rintro ⟨_, info, actor, _, _, denied⟩
  rw [authorized] at denied
  contradiction

end CWE.HttpQuery
