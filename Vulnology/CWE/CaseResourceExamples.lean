import Vulnology.CWE.CaseResourceRuntime

namespace CWE.CaseResourceExamples

open CaseResourceRuntime

def upper : List Nat := [65]
def lower : List Nat := [97]
def insensitive : Target := ⟨4,upper,.asciiInsensitive⟩
def sensitive : Target := ⟨5,upper,.sensitive⟩
def request (target : Target) (action : Action := .openResource) : Request := ⟨9,some lower,some target,action⟩
def exactProgram : Program := .compare .sensitive .normal
def foldedProgram : Program := .compare .asciiInsensitive .normal
def missed : Event := ⟨lower,insensitive,.openResource,.sensitive,.normal,false,.absent⟩
def overmatched : Event := ⟨lower,sensitive,.openResource,.asciiInsensitive,.normal,true,.opened 5⟩
def found : Event := ⟨lower,insensitive,.openResource,.asciiInsensitive,.normal,true,.opened 4⟩
def distinguished : Event := ⟨lower,sensitive,.openResource,.sensitive,.normal,false,.absent⟩
def property : Event := ⟨lower,insensitive,.determineExistence,.sensitive,.normal,false,.exists 4 false⟩

theorem missed_actual : evaluate exactProgram (request insensitive) = .ran missed := by decide
theorem overmatched_actual : evaluate foldedProgram (request sensitive) = .ran overmatched := by decide
theorem found_actual : evaluate foldedProgram (request insensitive) = .ran found := by decide
theorem distinguished_actual : evaluate exactProgram (request sensitive) = .ran distinguished := by decide
theorem property_actual : evaluate exactProgram (request insensitive .determineExistence) = .ran property := by decide

theorem missed_case_insensitive_resource :
    ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive) missed missed_actual) () := by
  refine ⟨false,⟨trivial,trivial,rfl⟩,rfl,⟨by decide,by decide⟩,by decide,⟨rfl,rfl⟩,?_,rfl⟩
  change Behavior.absent ≠ Behavior.opened 4
  decide

theorem folded_case_sensitive_resource :
    ImproperHandlingOfCaseSensitivity (model foldedProgram (request sensitive) overmatched overmatched_actual) () := by
  refine ⟨true,⟨trivial,trivial,rfl⟩,rfl,⟨by decide,by decide⟩,by decide,⟨rfl,rfl⟩,?_,rfl⟩
  change Behavior.opened 5 ≠ Behavior.absent
  decide

theorem incorrect_resource_property :
    ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive .determineExistence) property property_actual) () := by
  refine ⟨false,⟨trivial,trivial,rfl⟩,rfl,⟨by decide,by decide⟩,by decide,⟨rfl,rfl⟩,?_,rfl⟩
  change Behavior.exists 4 false ≠ Behavior.exists 4 true
  decide

theorem correct_insensitive_excluded :
    ¬ImproperHandlingOfCaseSensitivity (model foldedProgram (request insensitive) found found_actual) () :=
  target_comparison_no_178 found_actual (by decide)

theorem correct_sensitive_excluded :
    ¬ImproperHandlingOfCaseSensitivity (model exactProgram (request sensitive) distinguished distinguished_actual) () :=
  target_comparison_no_178 distinguished_actual (by decide)

def unrelatedProgram : Program := .compare .sensitive (.wrongResource 77)
def unrelated : Event := ⟨lower,insensitive,.openResource,.sensitive,.wrongResource 77,false,.opened 77⟩
theorem unrelated_actual : evaluate unrelatedProgram (request insensitive) = .ran unrelated := by decide
theorem unrelated_error_not_repaired_by_case :
    ¬ImproperHandlingOfCaseSensitivity (model unrelatedProgram (request insensitive) unrelated unrelated_actual) () := by
  rintro ⟨result, _, _, _, _, _, _, repaired⟩
  change Behavior.opened 77 = Behavior.opened 4 at repaired
  contradiction

theorem constant_is_not_comparison :
    evaluate (.constant (.opened 4)) (request insensitive) = .returned (.opened 4) := by decide
theorem unknown_name_explicit : evaluate foldedProgram ⟨1,none,some insensitive,.openResource⟩ = .error .unknownName := rfl
theorem unknown_target_explicit : evaluate foldedProgram ⟨1,some lower,none,.openResource⟩ = .error .unknownTarget := rfl
theorem invalid_name_explicit : evaluate foldedProgram ⟨1,some [256],some insensitive,.openResource⟩ = .error .invalidNameByte := by decide
theorem invalid_canonical_explicit : evaluate foldedProgram ⟨1,some lower,some ⟨1,[256],.asciiInsensitive⟩,.openResource⟩ = .error .invalidCanonicalByte := by decide
theorem empty_name_is_known :
    evaluate exactProgram ⟨1,some [],some ⟨3,[],.sensitive⟩,.openResource⟩ =
      .ran ⟨[],⟨3,[],.sensitive⟩,.openResource,.sensitive,.normal,true,.opened 3⟩ := by decide

theorem errors_keep_history (history : List Audit) :
    (execute (evaluate foldedProgram) ⟨91,none,some insensitive,.openResource⟩ history).2 =
      history ++ [⟨91,.error .unknownName⟩] := rfl

end CWE.CaseResourceExamples
