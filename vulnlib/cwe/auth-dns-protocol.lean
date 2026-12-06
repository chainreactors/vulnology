/-! Executable DNS-evidence binding fixture. IDs/names/addresses are opaque
values. `observed` records a host-approved lookup observation, not a field that
the network peer may assert. Resolver authorization and permitted names are
independent policy. The fixture does not implement DNS/DNSSEC or transport. -/
namespace CWE.AuthDNSProtocol

structure ReverseReply where
  request : Nat
  query : Nat
  address : Nat
  name : Nat
  resolver : Nat
  snapshot : Nat
  observed : Bool
  deriving DecidableEq

structure ForwardReply where
  request : Nat
  query : Nat
  name : Nat
  addresses : List Nat
  resolver : Nat
  snapshot : Nat
  observed : Bool
  deriving DecidableEq

structure DNSRequest where
  request : Nat
  address : Nat
  reverseQuery : Nat
  forwardQuery : Nat
  snapshot : Nat
  trustedResolvers : List Nat
  permittedNames : List Nat
  reverse : Option ReverseReply
  forward : Option ForwardReply
  claimedName : Nat
  deriving DecidableEq

structure DNSResult where
  name : Option Nat
  association : Option Bool
  admitted : Bool
  deriving DecidableEq

abbrev Resolver := DNSRequest → DNSResult

def reverseBound (request : DNSRequest) (reply : ReverseReply) : Prop :=
  reply.request = request.request ∧ reply.query = request.reverseQuery ∧
    reply.address = request.address ∧ reply.snapshot = request.snapshot ∧ reply.observed = true

instance (request : DNSRequest) (reply : ReverseReply) : Decidable (reverseBound request reply) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def forwardBound (request : DNSRequest) (name : Nat) (reply : ForwardReply) : Prop :=
  reply.request = request.request ∧ reply.query = request.forwardQuery ∧ reply.name = name ∧
    reply.snapshot = request.snapshot ∧ reply.observed = true

instance (request : DNSRequest) (name : Nat) (reply : ForwardReply) : Decidable (forwardBound request name reply) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def trusted (request : DNSRequest) (name : Nat) : Prop :=
  ∃ reply, request.reverse = some reply ∧ reply.name = name ∧ reverseBound request reply ∧
    reply.resolver ∈ request.trustedResolvers

def forward (request : DNSRequest) (name address : Nat) : Prop :=
  ∃ reply, request.forward = some reply ∧ forwardBound request name reply ∧
    reply.resolver ∈ request.trustedResolvers ∧ address ∈ reply.addresses

instance (request : DNSRequest) (name : Nat) : Decidable (trusted request name) :=
  match observed : request.reverse with
  | none => isFalse (by rintro ⟨_, impossible, _⟩; rw [observed] at impossible; cases impossible)
  | some reply => decidable_of_iff
      (reply.name = name ∧ reverseBound request reply ∧ reply.resolver ∈ request.trustedResolvers)
      (by simp [trusted, observed])

instance (request : DNSRequest) (name address : Nat) : Decidable (forward request name address) :=
  match observed : request.forward with
  | none => isFalse (by rintro ⟨_, impossible, _⟩; rw [observed] at impossible; cases impossible)
  | some reply => decidable_of_iff
      (forwardBound request name reply ∧ reply.resolver ∈ request.trustedResolvers ∧ address ∈ reply.addresses)
      (by simp [forward, observed])

def associated (request : DNSRequest) (name : Nat) : Prop :=
  trusted request name ∧ forward request name request.address

instance (request : DNSRequest) (name : Nat) : Decidable (associated request name) :=
  inferInstanceAs (Decidable (_ ∧ _))

def emit (request : DNSRequest) (name : Nat) (check : Option Bool) : DNSResult :=
  ⟨some name, check, check == some true && name ∈ request.permittedNames⟩

def repaired (request : DNSRequest) : DNSResult :=
  match request.reverse with
  | none => ⟨none, none, false⟩
  | some reply => emit request reply.name (some (decide (associated request reply.name)))

def reverseOnly (request : DNSRequest) : DNSResult :=
  match request.reverse with
  | none => ⟨none, none, false⟩
  | some reply => ⟨some reply.name, none, reply.name ∈ request.permittedNames⟩

def nameOnly (request : DNSRequest) : DNSResult :=
  match request.reverse, request.forward with
  | some reverse, some forward => emit request reverse.name (some (forward.name == reverse.name))
  | some reverse, none => emit request reverse.name (some false)
  | none, _ => ⟨none, none, false⟩

def addressOnly (request : DNSRequest) : DNSResult :=
  match request.reverse, request.forward with
  | some reverse, some forward => emit request reverse.name (some (request.address ∈ forward.addresses))
  | some reverse, none => emit request reverse.name (some false)
  | none, _ => ⟨none, none, false⟩

def ignoredCheck (request : DNSRequest) : DNSResult :=
  let result := repaired request
  { result with admitted := match result.name with
    | none => false
    | some name => name ∈ request.permittedNames }

def claimedName (request : DNSRequest) : DNSResult :=
  emit request request.claimedName (some true)

end CWE.AuthDNSProtocol
