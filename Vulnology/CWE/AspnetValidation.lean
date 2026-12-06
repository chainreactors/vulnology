import Vulnology.CWE.ValidationFramework

namespace CWE.AspNetValidation

structure Application (Input Framework Use : Type) where
  aspnet : Prop
  receives : Input → Prop
  inputFramework : Framework → Prop
  modelFramework : Framework → Prop
  validation : ValidationFramework.Model Input Framework Use

variable {I F U : Type}

def Application.Uses (m : Application I F U) : Prop :=
  ∃ i f call, m.receives i ∧ m.inputFramework f ∧ m.validation.observed i f (some call)

def _root_.CWE.AspNetMissingInputValidationFramework (m : Application I F U) : Prop :=
  m.aspnet ∧ ¬ m.Uses

def _root_.CWE.AspNetImproperModelValidation (m : Application I F U) (i : I) (f : F) : Prop :=
  m.aspnet ∧ m.receives i ∧ m.modelFramework f ∧ m.validation.received i ∧
  ∃ provider actual, m.validation.provided i provider f ∧ m.validation.applicable i f ∧
    m.validation.observed i f actual ∧ ¬ ∃ call, actual = some call ∧ m.validation.proper i f call

theorem observed_use_excludes_missing {m : Application I F U} {i f call}
    (received : m.receives i) (framework : m.inputFramework f) (seen : m.validation.observed i f (some call)) :
    ¬ AspNetMissingInputValidationFramework m := fun missing => missing.2 ⟨i,f,call,received,framework,seen⟩

theorem missing_to_1173 {m : Application I F U} {i f provider}
    (missing : AspNetMissingInputValidationFramework m) (input : m.receives i) (kind : m.inputFramework f)
    (received : m.validation.received i) (provided : m.validation.provided i provider f)
    (applies : m.validation.applicable i f) (complete : ∃ actual, m.validation.observed i f actual) :
    ImproperUseOfValidationFramework m.validation i := by
  obtain ⟨actual, seen⟩ := complete
  cases actual with
  | none => exact ValidationFramework.observed_omission received provided applies seen
  | some call => exact False.elim (observed_use_excludes_missing input kind seen missing)

theorem model_to_1173 {m : Application I F U} {i f} (bad : AspNetImproperModelValidation m i f) :
    ImproperUseOfValidationFramework m.validation i := by
  obtain ⟨_,_,_,received,provider,actual,provided,applicable,seen,wrong⟩ := bad
  exact ⟨received,f,provider,actual,⟨provided,applicable⟩,seen,wrong⟩

structure Scenario where
  aspnet : Bool
  modelFramework : Bool
  actual : Option Bool

def Scenario.application (s : Scenario) : Application Unit Unit Bool where
  aspnet := s.aspnet = true
  receives _ := True
  inputFramework _ := True
  modelFramework _ := s.modelFramework = true
  validation := ValidationFramework.one true s.actual (· = true)

theorem Scenario.missing (s : Scenario) : AspNetMissingInputValidationFramework s.application ↔
    s.aspnet = true ∧ s.actual = none := by
  cases s with
  | mk web kind actual =>
    cases actual <;> simp [AspNetMissingInputValidationFramework, Application.Uses, Scenario.application, ValidationFramework.one]

theorem Scenario.improper (s : Scenario) : AspNetImproperModelValidation s.application () () ↔
    s.aspnet = true ∧ s.modelFramework = true ∧ s.actual ≠ some true := by
  simp [AspNetImproperModelValidation,Scenario.application,ValidationFramework.one]

theorem misuse_despite_framework_use :
    let s : Scenario := ⟨true,true,some false⟩
    AspNetImproperModelValidation s.application () () ∧ ¬ AspNetMissingInputValidationFramework s.application :=
  ⟨(Scenario.improper _).2 (by decide),fun bad => by obtain ⟨_, h⟩ := (Scenario.missing _).1 bad; cases h⟩

theorem missing_without_applicable_framework :
    ∃ m : Application Unit Unit Bool, AspNetMissingInputValidationFramework m ∧
      ¬ ImproperUseOfValidationFramework m.validation () := by
  let m : Application Unit Unit Bool := ⟨True,fun _ => True,fun _ => True,fun _ => True,
    ValidationFramework.one false none (· = true)⟩
  refine ⟨m, ⟨trivial, ?_⟩, ?_⟩
  · simp [Application.Uses,m,ValidationFramework.one]
  · exact fun wrong => Bool.noConfusion ((ValidationFramework.one_iff _ _ _).mp wrong).1

theorem parent_without_model_framework :
    let s : Scenario := ⟨true,false,none⟩
    ImproperUseOfValidationFramework s.application.validation () ∧ ¬ AspNetImproperModelValidation s.application () () := by
  dsimp only
  constructor
  · apply (ValidationFramework.one_iff _ _ _).2
    simp
  · exact fun bad => Bool.noConfusion ((Scenario.improper _).1 bad).2.1

end CWE.AspNetValidation
