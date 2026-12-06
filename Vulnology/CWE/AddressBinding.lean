namespace CWE

/-- Octets, independent of how the configuration spells or computes the address. -/
inductive NetworkAddress where
  | ipv4 (a b c d : Fin 256)
  | other (family value : String)
  deriving DecidableEq

structure ResourceBinding (Resource Occurrence : Type) where
  remoteCapable : Resource → Prop
  assigns : Resource → Occurrence → NetworkAddress → Prop

def BindingToUnrestrictedIPAddress (m : ResourceBinding R O) (r : R) (o : O) : Prop :=
  m.remoteCapable r ∧ m.assigns r o (.ipv4 0 0 0 0)

theorem specific_binding_excludes_1327 {m : ResourceBinding R O} {r : R} {o : O} {addr : NetworkAddress}
    (unique : ∀ a, m.assigns r o a → a = addr) (specific : addr ≠ .ipv4 0 0 0 0) :
    ¬ BindingToUnrestrictedIPAddress m r o := fun h => specific (unique _ h.2).symm

end CWE
