import Vulnology.CWE.InputValidationProperties

namespace CWE.HookArguments

structure Context (Call API Hook Arguments : Type) where
  installed : API → Hook → Prop
  userAccessible : API → Prop
  invoked : Call → API → Hook → Prop
  complete : Call → Hook → Prop
  arguments : Call → Arguments
  validation : Call → Hook → InputValidation Arguments

variable {C F H A : Type}

def _root_.CWE.ImproperPublicHookArgumentValidation (m : Context C F H A) (c : C) (api : F) (h : H) : Prop :=
  m.installed api h ∧ m.userAccessible api ∧ m.invoked c api h ∧ m.complete c h ∧
  ImproperInputValidation (m.validation c h) (m.arguments c)

theorem to_input_validation {m : Context C F H A} {c f h}
    (bad : ImproperPublicHookArgumentValidation m c f h) : ImproperInputValidation (m.validation c h) (m.arguments c) :=
  bad.2.2.2.2

theorem correct_tuple {m : Context C F H A} {c f h}
    (correct : (m.validation c h).Correct (m.arguments c)) : ¬ ImproperPublicHookArgumentValidation m c f h :=
  fun bad => correctValidation_excludes_improperInputValidation correct (to_input_validation bad)

theorem other_binding {m : Context C F H A} {c f h} (absent : ¬ m.installed f h) :
    ¬ ImproperPublicHookArgumentValidation m c f h := fun bad => absent bad.1

structure Observation where
  installed : Bool
  publicAPI : Bool
  reached : Bool
  complete : Bool
  required : Bool
  valid : Bool
  actual : Option Bool

def Observation.context (v : Observation) : Context Unit Unit Unit Unit where
  installed _ _ := v.installed = true
  userAccessible _ := v.publicAPI = true
  invoked _ _ _ := v.reached = true
  complete _ _ := v.complete = true
  arguments _ := ()
  validation _ _ := ⟨⟨fun _ => True,fun _ => True,fun _ => v.required = true,fun _ => v.actual⟩,
    fun _ => v.valid = true⟩

theorem Observation.checked (v : Observation) : ImproperPublicHookArgumentValidation v.context () () () ↔
    v.installed = true ∧ v.publicAPI = true ∧ v.reached = true ∧ v.complete = true ∧
      v.required = true ∧ v.actual ≠ some v.valid := by
  have correct : Decision.Correct (v.valid = true) v.actual ↔ v.actual = some v.valid := by
    constructor
    · rintro ⟨b,seen,agrees⟩
      have eqn : b = v.valid := by cases b <;> cases value : v.valid <;> simp_all [Decision.Agrees]
      exact eqn ▸ seen
    · intro seen
      exact ⟨v.valid,seen,Iff.rfl⟩
  simp [ImproperPublicHookArgumentValidation,Observation.context,ImproperInputValidation,InputValidation.Applies,
    InputValidation.Correct,correct]

theorem unhooked_input_violation :
    let v : Observation := ⟨false,true,true,true,true,true,none⟩
    ImproperInputValidation (v.context.validation () ()) () ∧ ¬ ImproperPublicHookArgumentValidation v.context () () () := by
  dsimp only
  constructor
  · exact ⟨⟨trivial,trivial,rfl⟩,fun ⟨_,eqn,_⟩ => Option.noConfusion eqn⟩
  · exact other_binding (fun impossible => Bool.noConfusion impossible)

end CWE.HookArguments
