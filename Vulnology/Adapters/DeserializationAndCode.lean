import Vulnology.Core.Verify
import Vulnology.CWE.Deserialization
import Vulnology.CWE.NeutralizationModel

namespace Vulnology.Adapters.DeserializationAndCode

open CWE Vulnology.Core

/-! ### CWE-502: Deserialization of Untrusted Data -/

structure DeserializationEvidence where
  originTrusted : Bool
  admissible : Bool
  decoded : Bool
  ensuresValid : Bool
  deriving DecidableEq, Repr

def DeserializationEvidence.toModel (e : DeserializationEvidence) :
    Deserialization.Model Unit Unit Unit Unit where
  trusted := fun _ _ => e.originTrusted
  admissible := fun _ _ => e.admissible = true
  decode := fun _ _ => if e.decoded then some () else none
  valid := fun _ _ => e.ensuresValid = true

def checkDeserialization (e : DeserializationEvidence) : Bool :=
  !e.originTrusted && e.admissible && e.decoded && !e.ensuresValid

theorem checkDeserialization_sound (e : DeserializationEvidence) :
    checkDeserialization e = true ↔ DeserializationOfUntrustedData e.toModel () ⟨(), ()⟩ := by
  cases e with
  | mk tr adm dec ens =>
    cases tr <;> cases adm <;> cases dec <;> cases ens <;>
      simp [checkDeserialization, DeserializationOfUntrustedData, Deserialization.Model.ensures,
        DeserializationEvidence.toModel]

instance : DecidableWeakness DeserializationEvidence
    (fun e => DeserializationOfUntrustedData e.toModel () ⟨(), ()⟩) where
  check := checkDeserialization
  sound := checkDeserialization_sound

/-! ### CWE-94: Code Injection -/

structure CodeInjectionEvidence where
  inScope : Bool
  received : Bool
  externallyInfluenced : Bool
  constructed : Bool
  containsSpecialElement : Bool
  reachesCodeUse : Bool
  preservesIntendedMeaning : Bool
  deriving DecidableEq, Repr

def CodeInjectionEvidence.toCodeFlow (e : CodeInjectionEvidence) : CodeFlow Unit Unit Unit where
  elements := {
    flow := {
      inScope := fun _ => e.inScope = true
      produced := fun _ _ => True
      interpret := fun _ _ => True
      acceptable := fun _ _ => e.preservesIntendedMeaning = true
    }
    received := fun _ => e.received = true
    externallyInfluenced := fun _ => e.externallyInfluenced = true
    constructed := fun _ => e.constructed = true
    special := fun _ _ => e.containsSpecialElement = true
    intended := fun _ _ => e.preservesIntendedMeaning = true
  }
  use := fun _ => .dynamicEvaluation
  reaches := fun _ _ _ => e.reachesCodeUse = true

def checkCodeInjection (e : CodeInjectionEvidence) : Bool :=
  e.inScope && e.received && e.externallyInfluenced && e.constructed &&
    e.containsSpecialElement && e.reachesCodeUse && !e.preservesIntendedMeaning

theorem checkCodeInjection_sound (e : CodeInjectionEvidence) :
    checkCodeInjection e = true ↔ CodeInjection e.toCodeFlow () := by
  cases e with
  | mk inScope recv ext cons spec reach pres =>
    cases inScope <;> cases recv <;> cases ext <;> cases cons <;>
      cases spec <;> cases reach <;> cases pres <;>
      simp [checkCodeInjection, CodeInjection, InjectionInContext,
        SpecialElementChange, CodeInjectionEvidence.toCodeFlow]

instance : DecidableWeakness CodeInjectionEvidence (fun e => CodeInjection e.toCodeFlow ()) where
  check := checkCodeInjection
  sound := checkCodeInjection_sound

theorem lift_94_to_74 {e : CodeInjectionEvidence} (h : CodeInjection e.toCodeFlow ()) :
    DownstreamInjection e.toCodeFlow.elements () :=
  injectionInContext_implies_downstreamInjection h

theorem lift_74_to_138 {e : CodeInjectionEvidence} (h : DownstreamInjection e.toCodeFlow.elements ()) :
    ImproperSpecialElementNeutralization e.toCodeFlow.elements () :=
  h.1

end Vulnology.Adapters.DeserializationAndCode
