import Vulnology.CWE.FunctionEvolutionCore

namespace CWE.APIAvailability

/-- Versions of one platform share a family. The classification distinguishes
a known absent API from an unreviewed implementation. -/
structure PlatformAPI (Function Platform Implementation Family : Type) where
  api : Function → Prop
  family : Platform → Family
  present : Implementation → Option Bool

end CWE.APIAvailability

namespace CWE

variable {R F U E O P D G : Type}

def CallToNonUbiquitousAPI (m : FunctionEvolution R F U E O P D)
    (platform : APIAvailability.PlatformAPI F P D G) (r : R) : Prop :=
  m.use.inScope r ∧ ∃ f u e o, m.Invoked r f u e o ∧ platform.api f ∧
    m.deployment f (m.platform e) ∧ platform.present (m.implementation f (m.platform e)) = some true ∧
    ∃ v, m.deployment f v ∧ platform.family v = platform.family (m.platform e) ∧
      platform.present (m.implementation f v) = some false

namespace APIAvailability

theorem to_474 {m : FunctionEvolution R F U E O P D} {platform : PlatformAPI F P D G} {r}
    (h : CallToNonUbiquitousAPI m platform r) : UseOfFunctionWithInconsistentImplementations m r := by
  obtain ⟨scope, f, u, e, o, used, _, current, present, v, target, _, missing⟩ := h
  refine ⟨scope,f,u,e,o,used,current,m.platform e,v,current,target,?_⟩
  intro equal
  rw [equal, missing] at present
  cases present

/-- One actually reviewed API signature and runtime use. A release outside
the target set or absent from the table cannot provide negative evidence. -/
structure Assessment where
  invoked : Bool
  runtime : Nat
  targets : List Nat
  symbols : List (Nat × Bool)

def Assessment.present (a : Assessment) (v : Nat) : Option Bool :=
  (a.symbols.find? (fun record => record.1 == v)).map Prod.snd

def Assessment.evolution (a : Assessment) : FunctionEvolution Unit Unit Unit Unit Unit Nat (Option Bool) where
  use := {
    contract := ⟨fun _ _ => True,fun _ _ _ => True,fun _ _ _ _ => True,fun _ _ _ _ => True⟩
    inScope _ := True
    invokes _ _ _ _ _ := a.invoked = true }
  deployment _ v := v ∈ a.targets
  platform _ := a.runtime
  implementation _ := a.present
  obsolete _ _ := False

def standardAPI : PlatformAPI Unit Nat (Option Bool) Unit := ⟨fun _ => True,fun _ => (),id⟩

theorem Assessment.violation_iff (a : Assessment) : CallToNonUbiquitousAPI a.evolution standardAPI () ↔
    a.invoked = true ∧ a.runtime ∈ a.targets ∧ a.present a.runtime = some true ∧
      ∃ v ∈ a.targets, a.present v = some false := by
  simp [CallToNonUbiquitousAPI, FunctionEvolution.Invoked, evolution, standardAPI]

instance (a : Assessment) : Decidable (CallToNonUbiquitousAPI a.evolution standardAPI ()) :=
  decidable_of_iff _ a.violation_iff.symm

end APIAvailability
end CWE
