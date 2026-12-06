/-! Closed owner/group/other permission bits. This module does not create files,
walk paths, grant access, or assume host defaults. Search and execute share a
mode bit; the filesystem operation determines which meaning is relevant. -/
namespace CWE.TemporaryPermissions

inductive ModeAction where
  | read
  | write
  | searchOrExecute
  deriving DecidableEq, Repr

inductive PrincipalClass where
  | owner
  | group
  | other
  deriving DecidableEq, Repr

structure Rights where
  read : Bool
  write : Bool
  searchOrExecute : Bool
  deriving DecidableEq, Repr

structure Mode where
  owner : Rights
  group : Rights
  other : Rights
  deriving DecidableEq, Repr

inductive ExtendedControl where
  | accessControlList
  | stickyDirectory
  deriving DecidableEq, Repr

inductive ControlScheme where
  | modeBits
  | extended (actual : ExtendedControl)
  deriving DecidableEq, Repr

inductive ModeError where
  | unknownRequestedMode
  | unknownDefaultMode
  | unknownUmask
  | unknownGroupMembership
  | invalidOctalDigit (principalClass : PrincipalClass) (actual : Nat)
  | unsupportedControl (actual : ExtendedControl)
  deriving DecidableEq, Repr

def admitModeBits : ControlScheme → Except ModeError Unit
  | .modeBits => .ok ()
  | .extended control => .error (.unsupportedControl control)

def Rights.permits (rights : Rights) : ModeAction → Bool
  | .read => rights.read
  | .write => rights.write
  | .searchOrExecute => rights.searchOrExecute

def Rights.masked (requested mask : Rights) : Rights :=
  { read := requested.read && !mask.read
    write := requested.write && !mask.write
    searchOrExecute := requested.searchOrExecute && !mask.searchOrExecute }

def Mode.forClass (mode : Mode) : PrincipalClass → Rights
  | .owner => mode.owner
  | .group => mode.group
  | .other => mode.other

def Mode.masked (requested mask : Mode) : Mode :=
  { owner := requested.owner.masked mask.owner
    group := requested.group.masked mask.group
    other := requested.other.masked mask.other }

def Rights.fromOctalDigit (principalClass : PrincipalClass) (digit : Nat) :
    Except ModeError Rights :=
  if digit < 8 then
    .ok { read := digit / 4 % 2 == 1
          write := digit / 2 % 2 == 1
          searchOrExecute := digit % 2 == 1 }
  else
    .error (.invalidOctalDigit principalClass digit)

def Mode.fromOctalDigits (owner group other : Nat) : Except ModeError Mode := do
  let owner ← Rights.fromOctalDigit .owner owner
  let group ← Rights.fromOctalDigit .group group
  let other ← Rights.fromOctalDigit .other other
  pure { owner, group, other }

/- Owner classification precedes group membership. A known non-owner needs
actual membership evidence; unknown membership is never treated as "other". -/
def classify (actor owner : Nat) (groupMembership : Option Bool) :
    Except ModeError PrincipalClass :=
  if actor = owner then .ok .owner
  else match groupMembership with
    | some true => .ok .group
    | some false => .ok .other
    | none => .error .unknownGroupMembership

def Mode.permitsActor (mode : Mode) (actor owner : Nat)
    (groupMembership : Option Bool) (action : ModeAction) : Except ModeError Bool := do
  let principalClass ← classify actor owner groupMembership
  pure ((mode.forClass principalClass).permits action)

inductive RequestedMode where
  | apiDefault
  | explicit (mode : Mode)
  deriving DecidableEq, Repr

inductive ModeOrigin where
  | apiDefault
  | explicit
  deriving DecidableEq, Repr

structure CreationMode where
  origin : ModeOrigin
  requested : Mode
  umask : Mode
  effective : Mode
  deriving DecidableEq, Repr

/- Called only for a real new creation. Existing-file opening must use the
existing mode directly and never call this function to reapply a umask. -/
def creationMode (control : ControlScheme) (requested : Option RequestedMode)
    (apiDefault umask : Option Mode) : Except ModeError CreationMode := do
  admitModeBits control
  let selection ← match requested with
    | none => .error .unknownRequestedMode
    | some (.explicit mode) => .ok (ModeOrigin.explicit, mode)
    | some .apiDefault => match apiDefault with
      | none => .error .unknownDefaultMode
      | some mode => .ok (ModeOrigin.apiDefault, mode)
  let mask ← match umask with
    | none => .error .unknownUmask
    | some mask => .ok mask
  pure { origin := selection.1, requested := selection.2, umask := mask
         effective := selection.2.masked mask }

theorem masked_rights_never_add_a_grant (requested mask : Rights)
    (action : ModeAction) (grant : (requested.masked mask).permits action = true) :
    requested.permits action = true := by
  cases action <;> simp only [Rights.masked, Rights.permits, Bool.and_eq_true] at grant ⊢ <;>
    exact grant.1

theorem masked_mode_never_adds_a_grant (requested mask : Mode)
    (principalClass : PrincipalClass) (action : ModeAction)
    (grant : ((requested.masked mask).forClass principalClass).permits action = true) :
    (requested.forClass principalClass).permits action = true := by
  cases principalClass <;> exact masked_rights_never_add_a_grant _ _ _ grant

theorem owner_class_does_not_consult_irrelevant_group_metadata
    (actor : Nat) (membership : Option Bool) :
    classify actor actor membership = .ok .owner := by
  simp [classify]

theorem unknown_group_is_not_defaulted_to_other (actor owner : Nat)
    (different : actor ≠ owner) :
    classify actor owner none = .error .unknownGroupMembership := by
  simp [classify, different]

theorem explicit_creation_does_not_consult_an_api_default
    (requested mask : Mode) (apiDefault : Option Mode) :
    creationMode .modeBits (some (.explicit requested)) apiDefault (some mask) =
      .ok { origin := .explicit, requested, umask := mask
            effective := requested.masked mask } := by
  rfl

theorem unknown_requested_mode_remains_an_error (apiDefault umask : Option Mode) :
    creationMode .modeBits none apiDefault umask = .error .unknownRequestedMode := by
  rfl

theorem unsupported_controls_remain_explicit (control : ExtendedControl)
    (requested : Option RequestedMode) (apiDefault umask : Option Mode) :
    creationMode (.extended control) requested apiDefault umask =
      .error (.unsupportedControl control) := by
  rfl

end CWE.TemporaryPermissions
