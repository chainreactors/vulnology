import Vulnology.Theories.Material
import Vulnology.CWE.WriteChoice
import Vulnology.CWE.CompilerBufferClearSource
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.WriteChoice.FixedClear

open CompilerBufferClear.Source (Inventory Approval)

structure Review where
  sourceRevision : String
  irRevision : String
  inventoryRevision : String
  compilerRevision : String
  phase : Option String
  bytePosition : Option Nat
  excludedOctet : Option Nat
  deriving Lean.FromJson

structure Materials where
  inventory : Inventory
  approval : Approval
  sourceRevision : String
  irRevision : String
  inventoryRevision : String

inductive Error where
  | differentSource | differentIR | differentInventory | differentCompiler | malformedFootprint
  | unsupportedInterval | incompleteClear | missingPosition | differentPosition | missingOctet | invalidOctet | writtenOctet
  deriving DecidableEq

structure Evidence where
  extent : Nat
  position : Fin extent
  excluded : Fin 256
  positive : excluded.val ≠ 0

/-- A conservative upper bound: even if every store in this suffix is
credited to a caller, its only effective value is the constant zero.
The fixed complete clear covers every byte in this local object. -/
abbrev Evidence.model (e : Evidence) : WriteChoice Unit Unit Unit (Fin e.extent) (Fin 256) where
  reviewedDomain _ := True
  adversary _ _ := True
  available _ _ _ := True
  establishes _ _ _ octet := octet.val = 0

theorem Evidence.excludes (e : Evidence) : ¬ WriteWhatWhereCondition e.model () () := by
  apply excluded_pair e.position e.excluded
  rintro ⟨_, _, effect⟩
  exact e.positive effect

/-- Use the same excluded pair in a wider address domain only when every
effective store for that pair is covered by this audited suffix. -/
theorem excludes_wider (e : Evidence) {m : WriteChoice S A C D V} {s a} (d : D) (v : V)
    (covers : m.CanStore s a d v → e.model.CanStore () () e.position e.excluded) :
    ¬ WriteWhatWhereCondition m s a := by
  apply excluded_pair d v
  intro effective
  obtain ⟨_, _, effect⟩ := covers effective
  exact e.positive effect

def Evidence.finding (e : Evidence) := WriteWhatWhereCondition e.model () ()
instance (e : Evidence) : Decidable e.finding := .isFalse e.excludes

def inspect (m : Materials) (r : Review) : Except Error Evidence := do
  let x := m.inventory
  if !SourceDigest.isSha256 m.sourceRevision || x.source_sha256 != m.sourceRevision ||
      r.sourceRevision != m.sourceRevision then throw .differentSource
  if !SourceDigest.isSha256 m.irRevision || x.ir_sha256 != m.irRevision || r.irRevision != m.irRevision then throw .differentIR
  if !SourceDigest.isSha256 m.inventoryRevision || r.inventoryRevision != m.inventoryRevision then throw .differentInventory
  if !SourceDigest.isSha256 r.compilerRevision || r.compilerRevision != x.compiler_sha256 then throw .differentCompiler
  if !decide (x.wellFormed m.approval) then throw .malformedFootprint
  if r.phase != some "post-observer direct stores through return" || x.source_reads_after || x.target_reads_after then
    throw .unsupportedInterval
  if x.source_clear_count != x.extent || x.target_clear_count != x.extent then throw .incompleteClear
  let p ← CheckedInput.require .missingPosition r.bytePosition
  let v ← CheckedInput.require .missingOctet r.excludedOctet
  if hp : p < x.extent then
    if hv : v < 256 then
      if hz : v = 0 then throw .writtenOctet
      else return ⟨x.extent, ⟨p, hp⟩, ⟨v, hv⟩, hz⟩
    else throw .invalidOctet
  else throw .differentPosition

def assess (m r) := (inspect m r).map fun e => decide e.finding

theorem negative_iff (m r) : assess m r = .ok false ↔
    ∃ e, inspect m r = .ok e ∧ ¬ e.finding := CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)
theorem positive_iff (m r) : assess m r = .ok true ↔
    ∃ e, inspect m r = .ok e ∧ e.finding := CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)
theorem error_iff (m r err) : assess m r = .error err ↔ inspect m r = .error err := CheckedAssessment.error_iff _ _ _

end CWE.WriteChoice.FixedClear
