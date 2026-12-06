import Vulnology.Theories.Material
import Vulnology.CWE.UrlPolicyNamespace
import Vulnology.CWE.PublicUrlPlanSource

namespace CWE.URLNamespace.Worksheet
open CWE.URLAuthorizationOrder

/-- The contract describes the namespace keys used by this occurrence.
A policy can intentionally define literal URL spellings as distinct keys. -/
inductive KeyPolicy where | canonicalPath | literalURL deriving DecidableEq, Lean.FromJson

structure Contract where
  address : String
  target : String
  keys : KeyPolicy
  canonicalOnlyAdmission : Bool
  deriving Lean.FromJson

structure Review extends Source.Review where
  namespacePolicy : Option Contract
  deriving Lean.FromJson

structure Evidence where
  preview : Preview
  configuredKeys : List String
  contract : Contract

def Evidence.lookup (e : Evidence) : Lookup Unit String where
  usedKey _ := some (if e.preview.stage = .resolved then e.preview.target else e.preview.address)
  decisionAt _ key := some (e.configuredKeys.contains key)
  expectsCanonical _ := e.contract.keys = .canonicalPath
  requiresCanonicalAtAdmission _ := e.contract.canonicalOnlyAdmission = true

def Evidence.meaning (e : Evidence) := ∀ (configured delivered : Prop),
  NoncanonicalURLPathsForAuthorization (e.preview.model configured delivered) e.lookup ()

abbrev Evidence.fields (e : Evidence) : Prop :=
    e.preview.web = true ∧ e.preview.required = true ∧ e.preview.decisive = true ∧
    e.preview.stage = .unresolved ∧ e.contract.keys = .canonicalPath ∧
    e.contract.canonicalOnlyAdmission = false ∧
    e.preview.decision = some (e.configuredKeys.contains e.preview.address)

theorem Evidence.iff_fields (e : Evidence) : e.meaning ↔ e.fields := by
  have fields (c d : Prop) : NoncanonicalURLPathsForAuthorization (e.preview.model c d) e.lookup () ↔ e.fields := by
    cases s : e.preview.stage <;>
      simp [Evidence.fields, NoncanonicalURLPathsForAuthorization, Preview.model, Authorization.Applies, Evidence.lookup, s,
        URLAuthorizationOrder.Preview.sequence, URLAuthorizationOrder.Preview.canonical]
  exact ⟨fun h => (fields True False).mp (h True False), fun h c d => (fields c d).mpr h⟩

inductive Error where
  | worksheet (reason : Source.Error)
  | missingContract | differentNamespace | inconsistentAdmission
  deriving DecidableEq

def rule : SourceInspection.Rule Source.Report Review Error Evidence where
  inspect report source sr rr review := do
    let e ← (Source.early.inspect report source sr rr review.toReview).mapError .worksheet
    let contract ← CheckedInput.require .missingContract review.namespacePolicy
    if contract.address != e.address || contract.target != e.target then throw .differentNamespace
    if contract.canonicalOnlyAdmission && e.address != e.target then throw .inconsistentAdmission
    let keys ← CheckedInput.require (.worksheet .unknownPolicy) review.configured
    return ⟨e, keys, contract⟩
  meaning := Evidence.meaning
  decideMeaning e := decidable_of_iff _ e.iff_fields.symm

end CWE.URLNamespace.Worksheet
