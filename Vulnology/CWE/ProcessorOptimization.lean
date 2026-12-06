import Vulnology.CWE.CWE1038InsecureAutomatedOptimization

namespace CWE.ProcessorOptimization

/-- `processor` marks optimization performed by the processor while executing
the program. `modifies` relates the same effect to a developer-built
security-critical protection that it removes or changes. -/
structure Model (Ctx Mech Eff Asm Prot : Type) where
  optimization : AutomatedOptimization Ctx Mech Eff Asm
  processor : Mech → Prop
  protection : Ctx → Prot → Prop
  modifies : Ctx → Eff → Prot → Prop

variable {Ctx Mech Eff Asm Prot : Type}

abbrev _root_.CWE.ProcessorOptimizationOfSecurityCriticalCode (m : Model Ctx Mech Eff Asm Prot) (ctx : Ctx) : Prop :=
  ∃ mech eff asm prot, m.optimization.uses ctx mech ∧ m.optimization.optimizesCodeAutomatically mech ∧
    m.processor mech ∧ m.optimization.canProduce ctx mech eff ∧ m.optimization.unintended ctx mech eff ∧
    m.optimization.intendedSecurityAssumption ctx asm ∧ m.optimization.mayViolate ctx eff asm ∧
    m.protection ctx prot ∧ m.modifies ctx eff prot

theorem to_1038 {m : Model Ctx Mech Eff Asm Prot} {ctx : Ctx} (h : ProcessorOptimizationOfSecurityCriticalCode m ctx) :
    InsecureAutomatedOptimization m.optimization ctx := by
  obtain ⟨mech,eff,asm,_,used,automatic,_,made,unintended,intended,violates,_⟩ := h
  exact ⟨mech,eff,asm,used,automatic,made,unintended,intended,violates⟩

/-- The effect is a transient access before the protecting check resolves. A
barrier between check and access excludes it only under the reviewed processor
contract for that barrier. -/
structure Sample where
  processor : Bool
  guarded : Bool
  fenced : Bool
  contract : Bool

def Sample.model (s : Sample) : Model Unit Unit Unit Unit Unit where
  optimization := ⟨fun _ _ => True,fun _ => True,fun _ _ _ => ¬ (s.fenced = true ∧ s.contract = true),
    fun _ _ _ => True,fun _ _ => True,fun _ _ _ => True⟩
  processor _ := s.processor = true
  protection _ _ := s.guarded = true
  modifies _ _ _ := True

abbrev Sample.finding (s : Sample) := ProcessorOptimizationOfSecurityCriticalCode s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔
    s.processor = true ∧ s.guarded = true ∧ (s.fenced = false ∨ s.contract = false) := by
  obtain ⟨processor,guarded,fenced,contract⟩ := s
  cases processor <;> cases guarded <;> cases fenced <;> cases contract <;>
    simp [Sample.finding,ProcessorOptimizationOfSecurityCriticalCode,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def compilerElision : Sample := ⟨false,true,false,true⟩

theorem compiler_elision : InsecureAutomatedOptimization compilerElision.model.optimization () ∧
    ¬ compilerElision.finding :=
  ⟨⟨(),(),(),trivial,trivial,fun h => Bool.noConfusion h.1,trivial,trivial,trivial⟩,by decide⟩

end CWE.ProcessorOptimization
