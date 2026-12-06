import Vulnology.Theories.Material
import Vulnology.Mod.ResourceNames
import Vulnology.CWE.ArchiveSphereSource

namespace CWE.ResourceNaming.Archive

open FileOperandControl.Python

/-- This review governs an explicit membership restriction at a particular
stage. The admitted function lowercases/appends a suffix and branches on
whether to open; neither operation checks membership against these criteria. -/
structure Membership where
  required : Bool
  allowed : List String
  deriving Lean.FromJson

structure Review extends toArchive : ControlledReference.Archive.Review where
  upstream : Option String
  selectedInput : Option String
  nameRule : Option Membership
  inputRule : Option Membership
  deriving Lean.FromJson

inductive Error where
  | archive (reason : ControlledReference.Archive.Error) | unknownUpstream | unknownSelection
  | differentInput | unknownNameRule | unknownInputRule | ambiguousRule
  deriving DecidableEq

structure Evidence where
  base : ControlledReference.Archive.Evidence
  choice : Bool
  input : String
  name : String
  derived : Bool
  nameRule : Membership
  inputRule : Membership

def Membership.validation (r : Membership) : InputValidation (Bool × String) :=
  ⟨⟨fun _ => True,fun _ => True,fun _ => r.required = true,fun _ => none⟩,fun p => p.2 ∈ r.allowed⟩

private theorem missing_iff (m : Membership) (p : Bool × String) (passed : Prop) :
    failedRestriction m.validation p passed ↔ m.required = true := by
  constructor
  · rintro (wrong | bypass)
    · exact wrong.1.2.2
    · cases bypass.2.1
  · exact fun req => Or.inl ⟨⟨trivial,trivial,req⟩,Decision.absent_not_correct _⟩

def Evidence.model (e : Evidence) : ResourceNaming Bool String String Nat where
  reference := e.base.model.reference
  received c i := c = e.choice ∧ i = e.input
  constructs _ i n := e.derived = true ∧ i = e.input ∧ n = e.name
  retained _ n := n = e.name
  identifier _ i n := e.derived = true ∧ i = e.input ∧ n = e.name
  nameRestriction := e.nameRule.validation
  inputRestriction := e.inputRule.validation

private theorem name_iff (e : Evidence) :
    ImproperRestrictionOfResourceNames e.model e.choice ↔ e.derived = true ∧ e.nameRule.required = true := by
  constructor
  · rintro ⟨_, _, _, _, h, wrong⟩
    exact ⟨h.1,(missing_iff _ _ _).mp wrong⟩
  · rintro ⟨derived,req⟩
    exact ⟨e.input,e.name,trivial,⟨rfl,rfl⟩,⟨derived,rfl,rfl⟩,(missing_iff _ _ _).mpr req⟩

private theorem identifier_iff (e : Evidence) :
    ImproperControlOfResourceIdentifiers e.model e.choice ↔ e.derived = true ∧ e.inputRule.required = true ∧
      ∃ op, e.base.observed.call e.choice = some op ∧ op.operand = e.name ∧ op.entry ∉ e.base.intended := by
  constructor
  · rintro ⟨_,_,_,_,⟨derived,_,rfl⟩,wrong,_,_,r,⟨op,seen,operand,entry⟩,outside⟩
    exact ⟨derived,(missing_iff _ _ _).mp wrong,op,seen,operand,entry ▸ outside⟩
  · rintro ⟨derived,req,op,seen,operand,outside⟩
    have supplied : e.model.reference.supplied e.choice e.name := by
      change (e.base.observed.call e.choice).map ReadCall.operand = some e.name
      rw [seen,← operand]; rfl
    have used : e.base.observed.uses e.choice e.name op.entry := ⟨op,seen,operand,rfl⟩
    exact ⟨e.input,e.name,trivial,⟨rfl,rfl⟩,⟨derived,rfl,rfl⟩,(missing_iff _ _ _).mpr req,
      supplied,⟨op.entry,used⟩,op.entry,used,outside⟩

inductive Facet where | name | identifier

def Evidence.meaning (e : Evidence) : Facet → Prop
  | .name => ImproperRestrictionOfResourceNames e.model e.choice
  | .identifier => ImproperControlOfResourceIdentifiers e.model e.choice

private def Evidence.check (e : Evidence) : Facet → Bool
  | .name => e.derived && e.nameRule.required
  | .identifier => e.derived && e.inputRule.required && (e.base.observed.call e.choice).any
      (fun op => decide (op.operand = e.name ∧ op.entry ∉ e.base.intended))

private theorem correct (e : Evidence) (f : Facet) : e.check f = true ↔ e.meaning f := by
  cases f with
  | name => simpa [Evidence.check,Bool.and_eq_true] using (name_iff e).symm
  | identifier =>
    rw [show e.meaning .identifier = ImproperControlOfResourceIdentifiers e.model e.choice from rfl,identifier_iff]
    cases h : e.base.observed.call e.choice <;> simp [Evidence.check,h,and_assoc]

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let base ← (ControlledReference.Archive.inspect r source sr rr a.toArchive).mapError Error.archive
  let upstream ← CheckedInput.require .unknownUpstream a.upstream
  if upstream.toList.all Char.isWhitespace then throw .unknownUpstream
  let selected ← CheckedInput.require .unknownSelection a.selectedInput
  let [left,right] := r.runs | throw .differentInput
  let choice ← CheckedInput.lookupUnique .differentInput .differentInput selected [(left.choice,false),(right.choice,true)]
  let nameRule ← CheckedInput.require .unknownNameRule a.nameRule
  let inputRule ← CheckedInput.require .unknownInputRule a.inputRule
  if !nameRule.allowed.Nodup || !inputRule.allowed.Nodup then throw .ambiguousRule
  -- The shared source inspection verified the complete construction trace.
  -- Use the descriptor operand on the read branch or the actual returned name on the build-only branch.
  let name := match base.observed.call choice with
    | some op => op.operand
    | none => (if choice then right else left).returned
  return ⟨base,choice,selected,name,r.select,nameRule,inputRule⟩

def rule (f : Facet) : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.meaning f
  decideMeaning e := decidable_of_iff (e.check f = true) (correct e f)

end CWE.ResourceNaming.Archive
