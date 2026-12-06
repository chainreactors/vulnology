import Vulnology.CWE.ApiCapability

namespace CWE.BrowserControl

structure Hosting (R I M A S : Type) where
  api : APICapability.Model R I M A
  activeX : R → I → Prop
  intendedForWeb : R → I → Prop
  targets : R → I → M → S → Prop
  withinBrowser : R → I → A → S → Prop

end CWE.BrowserControl

namespace CWE
variable {R I M A S : Type}

def ExposedUnsafeActiveXMethod (m : BrowserControl.Hosting R I M A S) (q : APICapability.Request R I M A) : Prop :=
  ExposedDangerousMethodOrFunction m.api q ∧ m.activeX q.run q.api ∧ m.intendedForWeb q.run q.api ∧
    ∃ sphere, m.targets q.run q.api q.method sphere ∧ ¬ m.withinBrowser q.run q.api q.actor sphere

namespace BrowserControl

theorem to_749 {m : Hosting R I M A S} {q} (h : ExposedUnsafeActiveXMethod m q) :
    ExposedDangerousMethodOrFunction m.api q := h.1

structure Assessment where
  capabilities : APICapability.Observation
  control : Bool
  browser : Bool
  target : String
  spheres : List String

def Assessment.model (a : Assessment) : Hosting Unit Unit Unit Unit String where
  api := a.capabilities.model
  activeX _ _ := a.control = true
  intendedForWeb _ _ := a.browser = true
  targets _ _ _ s := s = a.target
  withinBrowser _ _ _ s := s ∈ a.spheres

theorem Assessment.finding_iff (a : Assessment) : ExposedUnsafeActiveXMethod a.model APICapability.request ↔
    ExposedDangerousMethodOrFunction a.capabilities.model APICapability.request ∧
      a.control = true ∧ a.browser = true ∧ a.target ∉ a.spheres := by
  simp [ExposedUnsafeActiveXMethod,Assessment.model,APICapability.request]

instance (a : Assessment) : Decidable (ExposedUnsafeActiveXMethod a.model APICapability.request) :=
  decidable_of_iff _ a.finding_iff.symm

def differentZone : Assessment := ⟨APICapability.exposed,true,true,"catalog",["page"]⟩

theorem other_api : let a := {differentZone with browser := false}
    ExposedDangerousMethodOrFunction a.capabilities.model APICapability.request ∧
      ¬ ExposedUnsafeActiveXMethod a.model APICapability.request := by decide

theorem no_invocation : ExposedUnsafeActiveXMethod differentZone.model APICapability.request ∧
    ¬ ExploitedAccessControl differentZone.capabilities.model.access (fun _ => False) APICapability.request :=
  ⟨by decide,APICapability.uninvoked.2⟩

end BrowserControl
end CWE
