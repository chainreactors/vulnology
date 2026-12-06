import Vulnology.CWE.DataProtectionProtocol

/-! Shared algebra for the closed symbolic carrier domain. Structural payload
identity does not grant a reader access or decryption capability. Unknown key
knowledge is consumed only when the carrier cannot already be recovered without
keys; the positive zero-key witness is valid for every actual key table. -/
namespace CWE.DataProtectionProtocol

def Carrier.information : Carrier → Nat
  | .clear value | .publicEncoding value | .weakCipher value | .idealSealed _ value => value

inductive Representation where
  | clear | publicEncoding | weakCipher | idealSealed (key : Nat)
  deriving DecidableEq

def represent : Representation → Nat → Carrier
  | .clear, value => .clear value
  | .publicEncoding, value => .publicEncoding value
  | .weakCipher, value => .weakCipher value
  | .idealSealed key, value => .idealSealed key value

instance (carrier : Carrier) : Decidable (cleartext carrier) := by
  cases carrier <;> dsimp [cleartext] <;> infer_instance

instance (carrier : Carrier) : Decidable (encrypted carrier) := by
  cases carrier <;> dsimp [encrypted] <;> infer_instance

/-- The error belongs to the caller's protocol. Known absence of a capability
returns no recovered information; unknown required knowledge remains an error.
This operation neither validates host key tables nor grants carrier access. -/
def recoverCarrier (unknownKeys : Error) (knownKeys : Option (List (Nat × Nat)))
    (actor : Nat) (carrier : Carrier) : Except Error (Option Nat) :=
  let value := carrier.information
  if recoverableWith [] actor carrier value then .ok (some value)
  else match knownKeys with
    | none => .error unknownKeys
    | some keys => .ok (if recoverableWith keys actor carrier value then some value else none)

theorem carries_iff_information (carrier : Carrier) (value : Nat) :
    carries carrier value ↔ carrier.information = value := by
  cases carrier <;> rfl

theorem carries_information (carrier : Carrier) : carries carrier carrier.information :=
  (carries_iff_information carrier carrier.information).mpr rfl

theorem represented_information (choice : Representation) (value : Nat) :
    (represent choice value).information = value := by
  cases choice <;> rfl

theorem represented_carries (choice : Representation) (value : Nat) :
    carries (represent choice value) value :=
  (carries_iff_information _ value).mpr (represented_information choice value)

/-- This equivalence is for the four explicit constructors only. Missing
encryption evidence in an arbitrary external system is not cleartext evidence. -/
theorem cleartext_iff_not_encrypted (carrier : Carrier) :
    cleartext carrier ↔ ¬ encrypted carrier := by
  cases carrier <;> simp [cleartext,encrypted]

theorem recovery_implies_carries (keys actor carrier value)
    (recovered : recoverableWith keys actor carrier value) : carries carrier value := by
  cases carrier <;> simp only [recoverableWith,carries] at *
  all_goals first | exact recovered | exact recovered.1

theorem zero_key_recovery_suffices (keys : List (Nat × Nat)) (actor carrier value)
    (sufficient : recoverableWith [] actor carrier value) :
    recoverableWith keys actor carrier value := by
  cases carrier <;> simp only [recoverableWith] at *
  all_goals first | exact sufficient | exact False.elim (List.not_mem_nil sufficient.2)

theorem recover_known_iff (unknownKeys : Error) (keys : List (Nat × Nat))
    (actor : Nat) (carrier : Carrier) (value : Nat) :
    recoverCarrier unknownKeys (some keys) actor carrier = .ok (some value) ↔
      recoverableWith keys actor carrier value := by
  cases carrier <;> simp [recoverCarrier,Carrier.information,recoverableWith,and_comm]

theorem recover_without_keys (unknownKeys : Error) (knownKeys : Option (List (Nat × Nat)))
    (actor : Nat) (carrier : Carrier)
    (sufficient : recoverableWith [] actor carrier carrier.information) :
    recoverCarrier unknownKeys knownKeys actor carrier = .ok (some carrier.information) := by
  simp only [recoverCarrier,if_pos sufficient]

theorem recover_information (unknownKeys : Error) (knownKeys : Option (List (Nat × Nat)))
    (actor : Nat) (carrier : Carrier) (value : Nat)
    (recovered : recoverCarrier unknownKeys knownKeys actor carrier = .ok (some value)) :
    carrier.information = value := by
  cases knownKeys with
  | none => cases carrier <;> simp_all [recoverCarrier,Carrier.information,recoverableWith]
  | some keys =>
      exact (carries_iff_information carrier value).mp
        (recovery_implies_carries keys actor carrier value
          ((recover_known_iff unknownKeys keys actor carrier value).mp recovered))

theorem sealed_unknown_keys (unknownKeys : Error) (actor key value : Nat) :
    recoverCarrier unknownKeys none actor (.idealSealed key value) = .error unknownKeys := by
  simp [recoverCarrier,Carrier.information,recoverableWith]

theorem sealed_missing_capability (unknownKeys : Error) (keys : List (Nat × Nat))
    (actor key value : Nat) (absent : (actor,key) ∉ keys) :
    recoverCarrier unknownKeys (some keys) actor (.idealSealed key value) = .ok none := by
  simp [recoverCarrier,Carrier.information,recoverableWith,absent]

theorem sealed_known_capability (unknownKeys : Error) (keys : List (Nat × Nat))
    (actor key value : Nat) (present : (actor,key) ∈ keys) :
    recoverCarrier unknownKeys (some keys) actor (.idealSealed key value) = .ok (some value) := by
  simp [recoverCarrier,Carrier.information,recoverableWith,present]

end CWE.DataProtectionProtocol
