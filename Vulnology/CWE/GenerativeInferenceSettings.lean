import Vulnology.CWE.ChanceComparison
import Vulnology.CWE.CWE440ExpectedBehaviorViolation
import Vulnology.CWE.ResourceInitializationModel

namespace CWE.InferenceSettings
open FiniteRandomness

variable {M P Q T : Type}

structure Evaluation (Model Setting Protocol : Type) where
  model : Model
  setting : Setting
  protocol : Protocol
  generative : Model → Prop
  relies : Model → Setting → Prop
  observed : Model → Setting → Protocol → Option Concentration
  ceiling : Protocol → Option Concentration

def Valid (c : Concentration) : Prop := 0 < c.denominator ∧ c.numerator ≤ c.denominator

def Evaluation.High (e : Evaluation M P Q) : Prop :=
  ∃ actual limit, e.observed e.model e.setting e.protocol = some actual ∧ e.ceiling e.protocol = some limit ∧
    Valid actual ∧ Valid limit ∧ limit.lessThan actual

def _root_.CWE.InsecureGenerativeInferenceSettings (e : Evaluation M P Q) : Prop :=
  e.generative e.model ∧ e.relies e.model e.setting ∧ e.High

theorem missing_measurement {e : Evaluation M P Q} (absent : e.observed e.model e.setting e.protocol = none) :
    ¬ InsecureGenerativeInferenceSettings e := by
  rintro ⟨_,_,_,_,seen,_⟩
  rw [absent] at seen
  contradiction

theorem no_ceiling {e : Evaluation M P Q} (absent : e.ceiling e.protocol = none) :
    ¬ InsecureGenerativeInferenceSettings e := by
  rintro ⟨_,_,_,_,_,bound,_⟩
  rw [absent] at bound
  contradiction

structure Assessment where
  relies : Bool
  errors : Nat
  trials : Nat
  allowedErrors : Nat
  per : Nat

def Assessment.evaluation (a : Assessment) : Evaluation Unit Unit Unit :=
  ⟨(),(),(),fun _ => True,fun _ _ => a.relies = true,fun _ _ _ => some ⟨a.errors,a.trials⟩,
    fun _ => some ⟨a.allowedErrors,a.per⟩⟩

theorem Assessment.checked (a : Assessment) : InsecureGenerativeInferenceSettings a.evaluation ↔
    a.relies = true ∧ (0 < a.trials ∧ a.errors ≤ a.trials) ∧
    (0 < a.per ∧ a.allowedErrors ≤ a.per) ∧ a.trials * a.allowedErrors < a.errors * a.per := by
  simp [InsecureGenerativeInferenceSettings,Evaluation.High,Assessment.evaluation,Valid,Concentration.lessThan]

def Evaluation.specification (e : Evaluation M P Q) (required : Prop) :
    SpecifiedBehavior.Model Unit Unit Concentration Concentration where
  inScope _ := e.generative e.model ∧ e.relies e.model e.setting
  specified _ _ limit := required ∧ e.ceiling e.protocol = some limit ∧ Valid limit
  performs _ _ _ actual := e.observed e.model e.setting e.protocol = some actual ∧ Valid actual
  conforms _ _ limit actual := ¬ limit.lessThan actual

theorem to_expected_behavior {e : Evaluation M P Q} {required : Prop} (partOfSpecification : required)
    (bad : InsecureGenerativeInferenceSettings e) : ExpectedBehaviorViolation (e.specification required) () := by
  obtain ⟨gen,dep,actual,limit,seen,bound,valid,validLimit,high⟩ := bad
  exact ⟨⟨gen,dep⟩,(),limit,actual,⟨partOfSpecification,bound,validLimit⟩,⟨seen,valid⟩,fun conforms => conforms high⟩

theorem separate_evaluation_policy (e : Evaluation M P Q) : ¬ ExpectedBehaviorViolation (e.specification False) () :=
  SpecifiedBehavior.absent_specifications_exclude_attribution (fun _ _ h => h.1)

theorem to_initialization {e : Evaluation M P Q} {t:T} (init : ResourceInitialization M T)
    (scope : init.history.inScope e.model t) (due : init.due e.model t)
    (appliedAtInitialization : ∀ actual limit, e.observed e.model e.setting e.protocol = some actual →
      e.ceiling e.protocol = some limit → limit.lessThan actual → init.violatesContract e.model t)
    (bad : InsecureGenerativeInferenceSettings e) : ImproperInitialization init e.model t := by
  obtain ⟨_,_,actual,limit,seen,bound,_,_,high⟩ := bad
  exact ⟨scope,due,appliedAtInitialization actual limit seen bound high⟩

theorem outside_initialization (init : ResourceInitialization M T) {model t} (later : ¬ init.due model t) :
    ¬ ImproperInitialization init model t := fun bad => later bad.2.1

end CWE.InferenceSettings
