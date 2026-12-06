namespace CWE.WebLinkOpener

/-- A publication and its protected window stay fixed while selecting the
destination, opener reference and security-critical property. -/
structure Model (Use Link Site Window Property : Type) where
  produced : Use → Link → Prop
  target : Link → Site
  external : Use → Site → Prop
  controlled : Use → Site → Option Bool
  trusted : Use → Site → Option Bool
  protectedWindow : Use → Window
  opener : Use → Link → Site → Window → Prop
  critical : Use → Window → Property → Prop
  writable : Use → Site → Window → Property → Option Bool

end CWE.WebLinkOpener

namespace CWE
variable {U L S W P : Type}

def WebLinkToUntrustedTargetWithOpenerAccess (m : WebLinkOpener.Model U L S W P) (u : U) : Prop :=
  ∃ l p, m.produced u l ∧ m.external u (m.target l) ∧ m.controlled u (m.target l) = some false ∧
    m.trusted u (m.target l) = some false ∧ m.opener u l (m.target l) (m.protectedWindow u) ∧
    m.critical u (m.protectedWindow u) p ∧ m.writable u (m.target l) (m.protectedWindow u) p = some true

namespace WebLinkOpener

structure Assessment where
  published : Bool
  site : String
  external : Bool
  controlled : Option Bool
  trusted : Option Bool
  window : String
  opener : Option String
  critical : Bool
  writable : Option Bool

def Assessment.model (a : Assessment) : Model Unit Unit String String Unit where
  produced _ _ := a.published = true
  target _ := a.site
  external _ s := s = a.site ∧ a.external = true
  controlled _ s := if s = a.site then a.controlled else none
  trusted _ s := if s = a.site then a.trusted else none
  protectedWindow _ := a.window
  opener _ _ s w := s = a.site ∧ a.opener = some w
  critical _ w _ := w = a.window ∧ a.critical = true
  writable _ s w _ := if s = a.site ∧ w = a.window then a.writable else none

theorem Assessment.finding_iff (a : Assessment) : WebLinkToUntrustedTargetWithOpenerAccess a.model () ↔
    a.published = true ∧ a.external = true ∧ a.controlled = some false ∧ a.trusted = some false ∧
    a.opener = some a.window ∧ a.critical = true ∧ a.writable = some true := by
  simp [WebLinkToUntrustedTargetWithOpenerAccess,Assessment.model]

instance (a : Assessment) : Decidable (WebLinkToUntrustedTargetWithOpenerAccess a.model ()) :=
  decidable_of_iff _ a.finding_iff.symm

def permitted : Assessment := ⟨true,"other edition",true,some false,some false,"catalog",some "catalog",true,some true⟩

end WebLinkOpener
end CWE
