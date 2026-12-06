import Vulnology.CWE.CredentialProvenanceModel

/-! Executable provisioning gate over approved credential metadata. Secret
identity is value+kind, independent of provenance labels. The host binds the
factory registry and actual selected reference; callers cannot self-attest them.
Missing factory metadata is an audited error, distinct from no factory value. -/
namespace CWE.CredentialProvisionProtocol

inductive Origin where
  | embedded | factory | administrator
  deriving DecidableEq

structure CredentialValue where
  value : Nat
  kind : CredentialKind
  deriving DecidableEq

structure Material where
  value : Nat
  kind : CredentialKind
  origin : Origin
  replaceable : Bool
  deriving DecidableEq

def Material.identity (material : Material) : CredentialValue := ⟨material.value, material.kind⟩

inductive FactoryRecord where
  | unavailable
  | noDefault
  | shared (credential : CredentialValue)
  deriving DecidableEq

abbrev Registry := Bool → FactoryRecord

def FactoryRecord.value (record : FactoryRecord) (known : record ≠ .unavailable) : Option CredentialValue :=
  match record with
  | .unavailable => False.elim (known rfl)
  | .noDefault => none
  | .shared credential => some credential

theorem FactoryRecord.value_eq_some {record : FactoryRecord} (known : record ≠ .unavailable)
    {credential} (present : record.value known = some credential) : record = .shared credential := by
  cases record with
  | unavailable => exact False.elim (known rfl)
  | noDefault => cases present
  | shared value => cases Option.some.inj present; rfl

structure Request where
  id : Nat
  deployment : Bool
  selected : Option Material
  purpose : CredentialPurpose
  critical : Bool
  deriving DecidableEq

inductive Failure where
  | missingCredential | embeddedCredential | criticalDefault | missingFactoryRecord
  deriving DecidableEq

inductive Result where
  | used (material : Material)
  | error (reason : Failure)
  deriving DecidableEq

inductive AuditResult where
  | used
  | error (reason : Failure)
  deriving DecidableEq

def Result.audit : Result → AuditResult
  | .used _ => .used
  | .error reason => .error reason

structure Audit where
  requestId : Nat
  deployment : Bool
  purpose : CredentialPurpose
  result : AuditResult
  deriving DecidableEq

structure Execution where
  result : Result
  audit : List Audit
  deriving DecidableEq

abbrev Runner := Request → Result

def repaired (registry : Registry) (request : Request) : Result :=
  match request.selected with
  | none => .error .missingCredential
  | some material =>
    if material.origin = .embedded then .error .embeddedCredential
    else if request.critical = true then
      match registry request.deployment with
      | .unavailable => .error .missingFactoryRecord
      | .noDefault => .used material
      | .shared factory => if material.identity = factory then .error .criticalDefault else .used material
    else .used material

def execute (run : Runner) (request : Request) (history : List Audit) : Execution :=
  let result := run request
  ⟨result, history ++ [⟨request.id, request.deployment, request.purpose, result.audit⟩]⟩

def unchecked (request : Request) : Result :=
  match request.selected with
  | none => .error .missingCredential
  | some material => .used material

def use (run : Runner) : CredentialUse Request Bool CredentialValue where
  inScope := fun _ => True
  reached := fun _ => True
  deployment := Request.deployment
  credential := fun request => match run request with
    | .used material => some material.identity
    | .error _ => none
  kind := CredentialValue.kind
  purpose := Request.purpose
  uses := fun request credential => ∃ material, run request = .used material ∧ material.identity = credential
  potentiallyCritical := fun request => request.critical = true

def hardCoded (run : Runner) : HardCodedCredential Request Bool CredentialValue where
  use := use run
  embedded := fun request credential => ∃ material,
    request.selected = some material ∧ material.identity = credential ∧ material.origin = .embedded
  canReplace := fun request credential => ∃ material,
    request.selected = some material ∧ material.identity = credential ∧ material.replaceable = true

def defaults (run : Runner) (registry : Registry) (complete : ∀ deployment, registry deployment ≠ .unavailable) :
    DefaultCredential Request Bool CredentialValue where
  use := use run
  factory := fun deployment => (registry deployment).value (complete deployment)
  sameFamily := fun _ _ => True
  canReplace := fun request credential => ∃ material,
    request.selected = some material ∧ material.identity = credential ∧ material.replaceable = true

theorem repaired_uses_selected {registry request material} (used : repaired registry request = .used material) :
    request.selected = some material ∧ material.origin ≠ .embedded ∧
      (request.critical = true → ∀ factory, registry request.deployment = .shared factory → material.identity ≠ factory) := by
  unfold repaired at used
  split at used
  · contradiction
  · rename_i selected selection
    split at used
    · contradiction
    · rename_i nonembedded
      split at used
      · rename_i critical
        split at used
        · contradiction
        · rename_i noDefaultRecord
          cases used
          refine ⟨selection, nonembedded, ?_⟩
          intro _ _ same
          rw [noDefaultRecord] at same
          cases same
        · rename_i factory factoryRecord
          split at used
          · contradiction
          · rename_i different
            cases used
            refine ⟨selection, nonembedded, ?_⟩
            intro _ _ same equal
            rw [factoryRecord] at same
            cases same
            exact different equal
      · rename_i noncritical
        cases used
        exact ⟨selection, nonembedded, fun critical => False.elim (noncritical critical)⟩

theorem repaired_excludes_hardCoding (registry request) :
    ¬ UseOfHardCodedCredentials (hardCoded (repaired registry)) request := by
  rintro ⟨credential, used, embedded, _⟩
  rcases used.2.2.2 with ⟨material, result, _⟩
  rcases embedded with ⟨reference, selected, _, origin⟩
  have actual := repaired_uses_selected result
  have same : reference = material := Option.some.inj (selected.symm.trans actual.1)
  subst reference
  exact actual.2.1 origin

theorem repaired_excludes_defaultUse (registry request complete) :
    ¬ UseOfDefaultCredentials (defaults (repaired registry) registry complete) request := by
  rintro ⟨critical, credential, used, initial, _⟩
  rcases used.2.2.2 with ⟨material, result, identity⟩
  have shared : registry request.deployment = .shared credential := by
    change (registry request.deployment).value (complete request.deployment) = some credential at initial
    exact FactoryRecord.value_eq_some (complete request.deployment) initial
  exact (repaired_uses_selected result).2.2 critical credential shared identity

theorem audit_preserves_history (run request history) :
    (execute run request history).audit =
      history ++ [⟨request.id, request.deployment, request.purpose, (run request).audit⟩] := rfl

end CWE.CredentialProvisionProtocol
