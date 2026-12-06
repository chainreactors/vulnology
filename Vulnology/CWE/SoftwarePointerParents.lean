import Vulnology.CWE.CWE119BufferBounds
import Vulnology.CWE.PointerResultModel
import Vulnology.CWE.InitializationUseCWE824
import Vulnology.CWE.NullPointerModel
import Vulnology.Mod.ExceptionalCheck
import Vulnology.CWE.PointerAssignmentModel
import Vulnology.CWE.TypedResourceModel
import Vulnology.CWE.TypeConversionModel
import Vulnology.CWE.EntityRelianceCore

/-! Parent-relation transfers and separation boundaries for pointer, buffer,
null-dereference, and type-conversion weaknesses (CWE-466, 476, 587, 588, 824). -/
namespace CWE.SoftwarePointerParents

open CWE

/-! ### CWE-466 -> CWE-119 -/

theorem pointerReturnOutsideRange_implies_bufferBounds
    {Call Pointer Buffer Request : Type}
    {m : PointerReturn Call Pointer Buffer}
    {b : BufferAccess Request Buffer} {call : Call} {request : Request}
    (child : PointerReturnOutsideExpectedRange m call)
    (bridge : ∀ pointer,
      m.inScope call → m.returnsPointer call pointer →
      ¬ m.withinExpectedBuffer (m.expectedBuffer call) pointer →
      b.inScope request ∧ ∃ offset,
        (b.reads request (m.expectedBuffer call) offset ∨
          b.writes request (m.expectedBuffer call) offset) ∧
        ¬ BufferPositionValid (b.extent (m.expectedBuffer call)) offset) :
    ImproperBufferBounds b request := by
  rcases child with ⟨hScope, pointer, hRet, hOut⟩
  rcases bridge pointer hScope hRet hOut with ⟨bScope, offset, hTouch, hInv⟩
  exact ⟨bScope, m.expectedBuffer call, offset, hTouch, hInv⟩

private abbrev unitOobBuffer : BufferAccess Unit Unit where
  inScope _ := True
  extent _ := 4
  reads _ _ offset := offset = 4
  writes _ _ _ := False

private abbrev validReturnModel : PointerReturn Unit Unit Unit where
  inScope _ := True
  expectedBuffer _ := ()
  returnsPointer _ _ := False
  withinExpectedBuffer _ _ := True

theorem bufferBounds_without_pointerReturn_boundary :
    ImproperBufferBounds unitOobBuffer () ∧
      ¬ PointerReturnOutsideExpectedRange validReturnModel () := by
  refine ⟨⟨trivial, (), 4, Or.inl rfl, by simp [BufferPositionValid, unitOobBuffer]⟩, ?_⟩
  rintro ⟨_, _, hRet, _⟩
  exact hRet

/-! ### CWE-476 -> CWE-754 -/

theorem nullPointerDereference_implies_exceptionalCheck
    {Site Pointer Condition : Type}
    {m : PointerDereference Site Pointer}
    {e : ExceptionalConditionCheck Site Condition} {site : Site}
    (child : NullPointerDereference m site)
    (bridge : ∀ pointer,
      m.inScope site → m.dereferences site pointer → m.expectedValid site pointer → m.isNull pointer →
      e.inScope site ∧ e.reached site ∧ ∃ condition,
        e.unusual site condition ∧ e.required site condition ∧
        ¬ Decision.Correct (e.holds site condition) (e.check site condition)) :
    ImproperExceptionalConditionCheck e site := by
  rcases child with ⟨hScope, pointer, hDeref, hExp, hNull⟩
  exact bridge pointer hScope hDeref hExp hNull

private abbrev unitExceptionalCheck : ExceptionalConditionCheck Unit Unit where
  inScope _ := True
  reached _ := True
  unusual _ _ := True
  holds _ _ := True
  required _ _ := True
  check _ _ := none

private abbrev nonNullDeref : PointerDereference Unit Unit where
  inScope _ := True
  dereferences _ _ := True
  expectedValid _ _ := True
  isNull _ := False

theorem exceptionalCheck_without_nullDeref_boundary :
    ImproperExceptionalConditionCheck unitExceptionalCheck () ∧
      ¬ NullPointerDereference nonNullDeref () := by
  refine ⟨⟨trivial, trivial, (), trivial, trivial, by rintro ⟨_, h, _⟩; cases h⟩, ?_⟩
  rintro ⟨_, _, _, _, hNull⟩
  exact hNull

/-! ### CWE-587 -> CWE-758 -/

theorem fixedPointerAssignment_implies_unguaranteedBehavior
    {Occurrence Pointer Address Request Entity Usage Environment Outcome Property : Type}
    {m : PointerLiteralAssignment Occurrence Pointer Address}
    {e : EntityReliance Request Entity Usage Environment Outcome Property}
    {occurrence : Occurrence} {request : Request}
    (child : FixedNonNullPointerAssignment m occurrence)
    (bridge : ∀ pointer address,
      m.inScope occurrence → m.assignsLiteral occurrence pointer address → ¬ m.isNull address →
      e.inScope request ∧ ∃ entity usage environment outcome property,
        e.uses request entity usage environment outcome ∧
        e.relies request entity usage environment outcome property ∧
        ¬ e.guaranteed entity usage environment property) :
    RelianceOnUnguaranteedBehavior e request := by
  rcases child with ⟨hScope, pointer, address, hAssign, hNonNull⟩
  exact bridge pointer address hScope hAssign hNonNull

private abbrev unitUnguaranteed : EntityReliance Unit Unit Unit Unit Unit Unit where
  inScope _ := True
  uses _ _ _ _ _ := True
  relies _ _ _ _ _ _ := True
  guaranteed _ _ _ _ := False

private abbrev nullOnlyLiteral : PointerLiteralAssignment Unit Unit Unit where
  inScope _ := True
  assignsLiteral _ _ _ := True
  isNull _ := True

theorem unguaranteedBehavior_without_fixedPointer_boundary :
    RelianceOnUnguaranteedBehavior unitUnguaranteed () ∧
      ¬ FixedNonNullPointerAssignment nullOnlyLiteral () := by
  refine ⟨⟨trivial, (), (), (), (), (), trivial, trivial, fun h => h⟩, ?_⟩
  rintro ⟨_, _, _, _, notNull⟩
  exact notNull trivial

/-! ### CWE-588 -> CWE-704 -/

theorem nonstructurePointerAccess_implies_incorrectTypeConversion
    {Resource Moment TypeTag Access Cast Pointer Field Request Source Result : Type}
    {m : StructurePointerAccess Resource Moment TypeTag Access Cast Pointer Field}
    {c : TypeConversion Request Source Result TypeTag}
    {original : Moment} {cast : Cast} {access : Access} {request : Request}
    (child : NonstructurePointerFieldAccess m original cast access)
    (bridge : ∀ resource originalType structureType castMoment current pointer field,
      m.resource.history.inScope resource current →
      m.nonstructureType originalType → m.structureType structureType →
      m.casts cast resource castMoment pointer originalType structureType →
      m.resource.accesses access resource current structureType →
      m.field access field →
      c.inScope request ∧ c.sourceType request ≠ c.targetType request ∧ ∃ result,
        c.calculation.produced request result ∧ ¬ c.calculation.correct request result) :
    IncorrectTypeConversion c request := by
  rcases child with ⟨resource, _, originalType, structureType, castMoment, current, pointer, field,
    hScope, _, hNonStruct, hStruct, _, _, hCast, hAcc, _, _, hField⟩
  exact bridge resource originalType structureType castMoment current pointer field
    hScope hNonStruct hStruct hCast hAcc hField

private abbrev unitBadConversion : TypeConversion Unit Unit Unit Bool where
  inScope _ := True
  source _ := ()
  sourceType _ := false
  targetType _ := true
  executes _ _ _ _ _ := True
  contract _ _ _ _ _ := False
  consumed _ _ _ := True

private abbrev unitEventOrder : EventOrder.Strict Unit where
  before _ _ := False
  irreflexive _ h := h
  transitive h _ := h

private abbrev emptyStructAccess : StructurePointerAccess Unit Unit Bool Unit Unit Unit Unit where
  resource := {
    history := {
      toStrict := unitEventOrder
      inScope _ _ := True
      acquired _ _ := False
      lifetimeEnded _ _ := False
      released _ _ := False
      expired _ _ := False
      revoked _ _ := False
      operates _ _ := False
    }
    origin _ _ _ _ := False
    accesses _ _ _ _ := False
    compatible _ _ _ _ _ := True
  }
  nonstructureType _ := False
  structureType _ := False
  casts _ _ _ _ _ _ := False
  accessPointer _ _ := False
  field _ _ := False

theorem typeConversion_without_nonstructurePointer_boundary :
    IncorrectTypeConversion unitBadConversion () ∧
      ¬ NonstructurePointerFieldAccess emptyStructAccess () () () := by
  refine ⟨⟨trivial, by decide, (), trivial, fun h => h⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hNonStruct, _⟩
  exact hNonStruct

/-! ### CWE-588 -> CWE-758 -/

theorem nonstructurePointerAccess_implies_unguaranteedBehavior
    {Resource Moment TypeTag Access Cast Pointer Field Request Entity Usage Environment Outcome Property : Type}
    {m : StructurePointerAccess Resource Moment TypeTag Access Cast Pointer Field}
    {e : EntityReliance Request Entity Usage Environment Outcome Property}
    {original : Moment} {cast : Cast} {access : Access} {request : Request}
    (child : NonstructurePointerFieldAccess m original cast access)
    (bridge : ∀ resource originalType structureType castMoment current pointer field,
      m.resource.history.inScope resource current →
      m.nonstructureType originalType → m.structureType structureType →
      m.casts cast resource castMoment pointer originalType structureType →
      m.resource.accesses access resource current structureType →
      m.field access field →
      e.inScope request ∧ ∃ entity usage environment outcome property,
        e.uses request entity usage environment outcome ∧
        e.relies request entity usage environment outcome property ∧
        ¬ e.guaranteed entity usage environment property) :
    RelianceOnUnguaranteedBehavior e request := by
  rcases child with ⟨resource, _, originalType, structureType, castMoment, current, pointer, field,
    hScope, _, hNonStruct, hStruct, _, _, hCast, hAcc, _, _, hField⟩
  exact bridge resource originalType structureType castMoment current pointer field
    hScope hNonStruct hStruct hCast hAcc hField

theorem unguaranteedBehavior_without_nonstructurePointer_boundary :
    RelianceOnUnguaranteedBehavior unitUnguaranteed () ∧
      ¬ NonstructurePointerFieldAccess emptyStructAccess () () () :=
  ⟨unguaranteedBehavior_without_fixedPointer_boundary.1,
    typeConversion_without_nonstructurePointer_boundary.2⟩

/-! ### CWE-824 -> CWE-119 -/

theorem uninitializedPointerAccess_implies_bufferBounds
    {Resource Moment Use Request Buffer : Type}
    {m : InitializationUse Resource Moment Use}
    {isPointer : Resource → Prop} {use : Use}
    {b : BufferAccess Request Buffer} {request : Request}
    (child : AccessOfUninitializedPointer m isPointer use)
    (bridge : ∀ resource moment,
      m.initialization.history.inScope resource moment → isPointer resource →
      m.usedUninitialized use resource moment →
      b.inScope request ∧ ∃ buffer offset,
        (b.reads request buffer offset ∨ b.writes request buffer offset) ∧
        ¬ BufferPositionValid (b.extent buffer) offset) :
    ImproperBufferBounds b request := by
  rcases child with ⟨resource, moment, hScope, hPtr, hUninit⟩
  exact bridge resource moment hScope hPtr hUninit

private abbrev initializedPointerModel : InitializationUse Unit Unit Unit where
  initialization := {
    history := emptyStructAccess.resource.history
    due _ _ := True
    critical _ := True
    isVariable _ := True
    state _ _ := some .initialized
    violatesContract _ _ := False
  }
  uses _ _ _ := True
  unreliable _ := False

theorem bufferBounds_without_uninitializedPointer_boundary :
    ImproperBufferBounds unitOobBuffer () ∧
      ¬ AccessOfUninitializedPointer initializedPointerModel (fun _ => True) () := by
  refine ⟨bufferBounds_without_pointerReturn_boundary.1, ?_⟩
  rintro ⟨_, _, _, _, _, hState⟩
  cases hState

end CWE.SoftwarePointerParents
