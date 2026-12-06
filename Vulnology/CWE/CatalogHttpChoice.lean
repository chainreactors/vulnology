import Vulnology.CWE.HttpInsteadOfHttps
import Vulnology.CWE.EditionLinksSource

namespace CWE.WebProtocolChoice.Catalog

open HTMLAttribute.Catalog

/-- One HTML5-parsed output offers the URIs attached to its actual slots. A
publication has no outgoing request. Network use would require another occurrence. -/
def publication (t : Trial) (available : URI → Prop) : WebProtocolChoice Unit URI where
  providesHTTP _ u := ∃ slot ∈ t.slots, slot.uri = some u ∧ u.scheme = "http"
  reliesOnHTTP _ _ := False
  httpsAvailable _ := available

/-- The parsed URI component is compared independently of the HTML spelling or
any text within a label or query. Availability may be any review of these exact URIs. -/
theorem excludes (t : Trial)
    (checked : t.slots.all (fun slot => slot.uri.all (fun u => u.scheme != "http")) = true)
    (available : URI → Prop) : ¬ UseOfHTTPInsteadOfHTTPS (publication t available) () := by
  apply no_http _ (fun _ h => h)
  rintro uri ⟨slot, member, parsed, http⟩
  have ok := List.all_eq_true.mp checked slot member
  simp [parsed, http] at ok

theorem all_publications (r : Report)
    (checked : r.trials.all (fun t => t.slots.all (fun s => s.uri.all (fun u => u.scheme != "http"))) = true) :
    ∀ t ∈ r.trials, ∀ available, ¬ UseOfHTTPInsteadOfHTTPS (publication t available) () :=
  fun t h => excludes t (List.all_eq_true.mp checked t h)

end CWE.WebProtocolChoice.Catalog
