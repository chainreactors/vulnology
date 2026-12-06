import Vulnology.CWE.SoftwarePointerParents

namespace VulnologyTests.Proofs.SoftwarePointerParents

theorem case_466_to_119_transfer : (
open CWE CWE.SoftwarePointerParents in ∀ {Call Pointer Buffer Request : Type} {m : PointerReturn Call Pointer Buffer} {b : BufferAccess Request Buffer} {call : Call} {request : Request} (child : PointerReturnOutsideExpectedRange m call) (bridge : ∀ pointer, m.inScope call → m.returnsPointer call pointer → ¬ m.withinExpectedBuffer (m.expectedBuffer call) pointer → b.inScope request ∧ ∃ offset, (b.reads request (m.expectedBuffer call) offset ∨ b.writes request (m.expectedBuffer call) offset) ∧ ¬ BufferPositionValid (b.extent (m.expectedBuffer call)) offset), ImproperBufferBounds b request
) :=
@CWE.SoftwarePointerParents.pointerReturnOutsideRange_implies_bufferBounds

theorem case_466_to_119_boundary : (
open CWE CWE.SoftwarePointerParents in ImproperBufferBounds unitOobBuffer () ∧ ¬ PointerReturnOutsideExpectedRange validReturnModel ()
) :=
CWE.SoftwarePointerParents.bufferBounds_without_pointerReturn_boundary

theorem case_476_to_754_transfer : (
open CWE CWE.SoftwarePointerParents in ∀ {Site Pointer Condition : Type} {m : PointerDereference Site Pointer} {e : ExceptionalConditionCheck Site Condition} {site : Site} (child : NullPointerDereference m site) (bridge : ∀ pointer, m.inScope site → m.dereferences site pointer → m.expectedValid site pointer → m.isNull pointer → e.inScope site ∧ e.reached site ∧ ∃ condition, e.unusual site condition ∧ e.required site condition ∧ ¬ Decision.Correct (e.holds site condition) (e.check site condition)), ImproperExceptionalConditionCheck e site
) :=
@CWE.SoftwarePointerParents.nullPointerDereference_implies_exceptionalCheck

theorem case_476_to_754_boundary : (
open CWE CWE.SoftwarePointerParents in ImproperExceptionalConditionCheck unitExceptionalCheck () ∧ ¬ NullPointerDereference nonNullDeref ()
) :=
CWE.SoftwarePointerParents.exceptionalCheck_without_nullDeref_boundary

theorem case_587_to_758_transfer : (
open CWE CWE.SoftwarePointerParents in ∀ {Occurrence Pointer Address Request Entity Usage Environment Outcome Property : Type} {m : PointerLiteralAssignment Occurrence Pointer Address} {e : EntityReliance Request Entity Usage Environment Outcome Property} {occurrence : Occurrence} {request : Request} (child : FixedNonNullPointerAssignment m occurrence) (bridge : ∀ pointer address, m.inScope occurrence → m.assignsLiteral occurrence pointer address → ¬ m.isNull address → e.inScope request ∧ ∃ entity usage environment outcome property, e.uses request entity usage environment outcome ∧ e.relies request entity usage environment outcome property ∧ ¬ e.guaranteed entity usage environment property), RelianceOnUnguaranteedBehavior e request
) :=
@CWE.SoftwarePointerParents.fixedPointerAssignment_implies_unguaranteedBehavior

theorem case_587_to_758_boundary : (
open CWE CWE.SoftwarePointerParents in RelianceOnUnguaranteedBehavior unitUnguaranteed () ∧ ¬ FixedNonNullPointerAssignment nullOnlyLiteral ()
) :=
CWE.SoftwarePointerParents.unguaranteedBehavior_without_fixedPointer_boundary

theorem case_588_to_704_transfer : (
open CWE CWE.SoftwarePointerParents in ∀ {Resource Moment TypeTag Access Cast Pointer Field Request Source Result : Type} {m : StructurePointerAccess Resource Moment TypeTag Access Cast Pointer Field} {c : TypeConversion Request Source Result TypeTag} {original : Moment} {cast : Cast} {access : Access} {request : Request} (child : NonstructurePointerFieldAccess m original cast access) (bridge : ∀ resource originalType structureType castMoment current pointer field, m.resource.history.inScope resource current → m.nonstructureType originalType → m.structureType structureType → m.casts cast resource castMoment pointer originalType structureType → m.resource.accesses access resource current structureType → m.field access field → c.inScope request ∧ c.sourceType request ≠ c.targetType request ∧ ∃ result, c.calculation.produced request result ∧ ¬ c.calculation.correct request result), IncorrectTypeConversion c request
) :=
@CWE.SoftwarePointerParents.nonstructurePointerAccess_implies_incorrectTypeConversion

theorem case_588_to_704_boundary : (
open CWE CWE.SoftwarePointerParents in IncorrectTypeConversion unitBadConversion () ∧ ¬ NonstructurePointerFieldAccess emptyStructAccess () () ()
) :=
CWE.SoftwarePointerParents.typeConversion_without_nonstructurePointer_boundary

theorem case_588_to_758_transfer : (
open CWE CWE.SoftwarePointerParents in ∀ {Resource Moment TypeTag Access Cast Pointer Field Request Entity Usage Environment Outcome Property : Type} {m : StructurePointerAccess Resource Moment TypeTag Access Cast Pointer Field} {e : EntityReliance Request Entity Usage Environment Outcome Property} {original : Moment} {cast : Cast} {access : Access} {request : Request} (child : NonstructurePointerFieldAccess m original cast access) (bridge : ∀ resource originalType structureType castMoment current pointer field, m.resource.history.inScope resource current → m.nonstructureType originalType → m.structureType structureType → m.casts cast resource castMoment pointer originalType structureType → m.resource.accesses access resource current structureType → m.field access field → e.inScope request ∧ ∃ entity usage environment outcome property, e.uses request entity usage environment outcome ∧ e.relies request entity usage environment outcome property ∧ ¬ e.guaranteed entity usage environment property), RelianceOnUnguaranteedBehavior e request
) :=
@CWE.SoftwarePointerParents.nonstructurePointerAccess_implies_unguaranteedBehavior

theorem case_588_to_758_boundary : (
open CWE CWE.SoftwarePointerParents in RelianceOnUnguaranteedBehavior unitUnguaranteed () ∧ ¬ NonstructurePointerFieldAccess emptyStructAccess () () ()
) :=
CWE.SoftwarePointerParents.unguaranteedBehavior_without_nonstructurePointer_boundary

theorem case_824_to_119_transfer : (
open CWE CWE.SoftwarePointerParents in ∀ {Resource Moment Use Request Buffer : Type} {m : InitializationUse Resource Moment Use} {isPointer : Resource → Prop} {use : Use} {b : BufferAccess Request Buffer} {request : Request} (child : AccessOfUninitializedPointer m isPointer use) (bridge : ∀ resource moment, m.initialization.history.inScope resource moment → isPointer resource → m.usedUninitialized use resource moment → b.inScope request ∧ ∃ buffer offset, (b.reads request buffer offset ∨ b.writes request buffer offset) ∧ ¬ BufferPositionValid (b.extent buffer) offset), ImproperBufferBounds b request
) :=
@CWE.SoftwarePointerParents.uninitializedPointerAccess_implies_bufferBounds

theorem case_824_to_119_boundary : (
open CWE CWE.SoftwarePointerParents in ImproperBufferBounds unitOobBuffer () ∧ ¬ AccessOfUninitializedPointer initializedPointerModel (fun _ => True) ()
) :=
CWE.SoftwarePointerParents.bufferBounds_without_uninitializedPointer_boundary

end VulnologyTests.Proofs.SoftwarePointerParents
