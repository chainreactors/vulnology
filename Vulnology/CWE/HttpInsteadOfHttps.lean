import Vulnology.CWE.WebTransportDisclosure

namespace CWE

/-- The occurrence identifies a deployment and time. The target identifies the
service, operation and resource that HTTPS must be capable of serving. -/
structure WebProtocolChoice (Occurrence Target : Type) where
  providesHTTP : Occurrence → Target → Prop
  reliesOnHTTP : Occurrence → Target → Prop
  httpsAvailable : Occurrence → Target → Prop

def UseOfHTTPInsteadOfHTTPS (m : WebProtocolChoice O T) (o : O) : Prop :=
  ∃ target, (m.providesHTTP o target ∨ m.reliesOnHTTP o target) ∧ m.httpsAvailable o target

namespace WebProtocolChoice

theorem no_http {m : WebProtocolChoice O T} {o : O}
    (offers : ∀ t, ¬ m.providesHTTP o t) (uses : ∀ t, ¬ m.reliesOnHTTP o t) :
    ¬ UseOfHTTPInsteadOfHTTPS m o := by
  rintro ⟨t, provided | used, _⟩
  · exact offers t provided
  · exact uses t used

theorem no_matching_alternative {m : WebProtocolChoice O T} {o : O}
    (unavailable : ∀ t, (m.providesHTTP o t ∨ m.reliesOnHTTP o t) → ¬ m.httpsAvailable o t) :
    ¬ UseOfHTTPInsteadOfHTTPS m o := fun ⟨t, chosen, available⟩ => unavailable t chosen available

/-- The HTTP choice can be the sole finding for a public page. The parent
requires an actual clear transmission observable to an unauthorized recipient. -/
theorem to_319 {m : WebProtocolChoice O T} {o : O}
    (d : DataDisclosure O I C R K A) (channel : T → K) (bad : UseOfHTTPInsteadOfHTTPS m o)
    (transmitted : ∀ t, (m.providesHTTP o t ∨ m.reliesOnHTTP o t) → m.httpsAvailable o t →
      ∃ carrier, d.handling.Present o carrier (.transmitted (channel t)) ∧
        d.handling.cleartext carrier (d.handling.information o) ∧
        ∃ actor, d.canObserve actor (.transmitted (channel t)) carrier ∧ ¬ d.authorized actor (d.handling.information o))
    (relevant : d.handling.Relevant o) : CleartextTransmissionOfSensitiveData d o := by
  obtain ⟨t, used, available⟩ := bad
  obtain ⟨c, present, readable, a, observable, denied⟩ := transmitted t used available
  exact ⟨c, channel t, a, present, relevant, readable, observable, denied⟩

def one (offers relies available : Bool) : WebProtocolChoice Unit Unit :=
  ⟨fun _ _ => offers = true, fun _ _ => relies = true, fun _ _ => available = true⟩

theorem one_iff (offers relies available : Bool) :
    UseOfHTTPInsteadOfHTTPS (one offers relies available) () ↔ (offers = true ∨ relies = true) ∧ available = true :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem no_http_selected : ¬ UseOfHTTPInsteadOfHTTPS (one false false true) () := by
  rw [one_iff]
  decide

theorem https_unavailable : ¬ UseOfHTTPInsteadOfHTTPS (one true false false) () := by
  rw [one_iff]
  decide

theorem public_without_319 :
    UseOfHTTPInsteadOfHTTPS (one true false true) () ∧
    ¬ CleartextTransmissionOfSensitiveData (WebTransport.publicPage.disclosure WebTransport.publicChannel) () :=
  ⟨(one_iff ..).mpr ⟨Or.inl rfl, rfl⟩, WebTransport.public_page_without_319.2⟩

theorem different_target :
    ¬ UseOfHTTPInsteadOfHTTPS (⟨fun _ t => t = true, fun _ _ => False,
        fun _ t => t = false⟩ : WebProtocolChoice Unit Bool) () := by
  apply no_matching_alternative
  rintro t (rfl | impossible)
  · decide
  · exact impossible.elim

end WebProtocolChoice
end CWE
