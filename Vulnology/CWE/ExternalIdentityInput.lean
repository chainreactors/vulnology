import Vulnology.Theories.CheckedInput

namespace CWE.ExternalIdentityInput

inductive Identifier where
  | email (value : Nat) | phone (value : Nat) | social (value : Nat) | domain (value : Nat)
  deriving DecidableEq

abbrev Key := Nat × (Nat × Nat)

structure Challenge where
  account : Nat
  user : Nat
  identifier : Identifier
  deliveredTo : Option Identifier
  nonce : Nat
  issuedAt : Nat
  expiresAt : Nat
  deriving DecidableEq

structure Reply where
  challenge : Key
  user : Nat
  nonce : Nat
  deriving DecidableEq

structure Request where
  occurrence : Nat
  snapshot : Nat
  account : Nat
  user : Nat
  identifier : Identifier
  incarnation : Nat
  challenge : Nat
  now : Nat
  deriving DecidableEq

structure Environment where
  accounts : Option (List (Key × Option Nat))
  challenges : Option (List (Key × Option Challenge))

inductive Check where
  | responsePresent | account | user | identifier | delivery | challenge | responseUser
  | nonce | notBefore | notExpired | unused
  deriving DecidableEq

inductive Failure where
  | unknownAccounts | missingAccount | ambiguousAccount | unknownAccountUser | wrongAccountUser
  | unknownChallenges | missingChallenge | ambiguousChallenge | unknownChallenge | invalidInterval
  | unknownResponse | verificationRejected (checks : List Check) | abortedBeforeVerification | downstreamFailed
  deriving DecidableEq

structure Association where
  account : Key
  user : Nat
  identifier : Identifier
  deriving DecidableEq

structure Known where
  association : Association
  challengeKey : Key
  challenge : Challenge
  now : Nat
  response : Option Reply
  alreadyUsed : Bool
  deriving DecidableEq

/-- `none` response observation is unknown; `some none` is a known absence.
The account user and challenge delivery are independent host observations.
Consumed challenges come from the actual machine, never a caller's flag. -/
def admit (environment : Environment) (response : Option (Option Reply))
    (consumed : List Key) (request : Request) : Except Failure Known := do
  let accounts ← CheckedInput.require .unknownAccounts environment.accounts
  let accountKey := (request.snapshot, request.account, request.incarnation)
  let userValue ← CheckedInput.lookupUnique .missingAccount .ambiguousAccount accountKey accounts
  let user ← CheckedInput.require .unknownAccountUser userValue
  if user ≠ request.user then throw .wrongAccountUser
  let challenges ← CheckedInput.require .unknownChallenges environment.challenges
  let challengeKey := (request.snapshot, request.challenge, request.incarnation)
  let challengeValue ← CheckedInput.lookupUnique .missingChallenge .ambiguousChallenge challengeKey challenges
  let challenge ← CheckedInput.require .unknownChallenge challengeValue
  if challenge.expiresAt < challenge.issuedAt then throw .invalidInterval
  let reply ← CheckedInput.require .unknownResponse response
  pure ⟨⟨accountKey, user, request.identifier⟩, challengeKey, challenge, request.now, reply,
    consumed.contains challengeKey⟩

end CWE.ExternalIdentityInput
