import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.CWE401MemoryLeak

/-! CWE-775, Variant. The unreleased lifetime belongs to an opened descriptor
or handle. Handle numbers reused by another lifetime are separate identities. -/
namespace CWE

abbrev MissingHandleRelease (h : HandleManagement Handle Moment)
    (handle : Handle) (observed : Moment) : Prop :=
  MissingResourceRelease h.release handle observed ∧
    ∃ opened, h.release.history.AtOrBefore opened observed ∧ h.opened handle opened

end CWE
