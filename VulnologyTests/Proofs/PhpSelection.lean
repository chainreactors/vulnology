import Vulnology.CWE.PhpSelection

namespace VulnologyTests.Proofs.PhpSelection

theorem case_98_occurrence : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ImproperControlOfPHPIncludeFilename m r i n ↔ m.operation r ≠ none ∧ m.names.reference.inScope r ∧ m.names.received r i ∧ m.names.identifier r i n ∧ m.names.reference.supplied r n ∧ m.names.inputRestriction.Applies (r,i) ∧ ¬ m.names.inputRestriction.property (r,i)
) :=
Iff.rfl

theorem case_98_blocked : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ¬ m.names.reference.supplied r n → ¬ ImproperControlOfPHPIncludeFilename m r i n
) :=
CWE.PHP.excluded_operand

theorem case_98_permitted : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, m.names.inputRestriction.property (r,i) → ¬ ImproperControlOfPHPIncludeFilename m r i n
) :=
CWE.PHP.permitted_operand

theorem case_98_decision : (
open CWE CWE.PHP CWE.RuntimeName in ∀ (form : Option IncludeForm) (sent allowed : Bool), ImproperControlOfPHPIncludeFilename (ObservedSelection.includeSite form sent allowed) () () () ↔ form ≠ none ∧ sent = true ∧ allowed = false
) :=
CWE.PHP.ObservedSelection.include_decision

theorem case_98_include : (
open CWE CWE.PHP CWE.RuntimeName in ImproperControlOfPHPIncludeFilename (ObservedSelection.includeSite (some .includeFile) true false) () () ()
) :=
(CWE.PHP.ObservedSelection.include_decision (some .includeFile) true false).mpr (by decide)

theorem case_98_require_once : (
open CWE CWE.PHP CWE.RuntimeName in ImproperControlOfPHPIncludeFilename (ObservedSelection.includeSite (some .requireOnce) true false) () () ()
) :=
(CWE.PHP.ObservedSelection.include_decision (some .requireOnce) true false).mpr (by decide)

theorem case_98_no_operation : (
open CWE CWE.PHP CWE.RuntimeName in ¬ ImproperControlOfPHPIncludeFilename (ObservedSelection.includeSite none true false) () () ()
) :=
(not_congr (CWE.PHP.ObservedSelection.include_decision none true false)).mpr (by decide)

theorem case_98_unused_once : (
open CWE CWE.PHP CWE.RuntimeName in ¬ ImproperControlOfPHPIncludeFilename (ObservedSelection.includeSite (some .includeOnce) false false) () () ()
) :=
(not_congr (CWE.PHP.ObservedSelection.include_decision (some .includeOnce) false false)).mpr (by decide)

theorem case_98_to_706 : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ∀ {t}, ImproperControlOfPHPIncludeFilename m r i n → m.names.reference.resolves r n t → m.names.reference.uses r n t → ¬ m.names.reference.intended r t → IncorrectlyResolvedReference m.names.reference r
) :=
CWE.PHP.include_to_706

theorem case_98_without_706 : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ImproperControlOfPHPIncludeFilename m r i n → (∀ name t, m.names.reference.uses r name t → m.names.reference.intended r t) → ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ IncorrectlyResolvedReference m.names.reference r
) :=
CWE.PHP.include_without_706

theorem case_98_to_829 : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ∀ {S : Type}, ImproperControlOfPHPIncludeFilename m r i n → ∀ (artifact : ComponentInclusion S T) (policy : FunctionalityPolicy S T), m.names.reference.resolves r n artifact.component → (m.names.reference.supplied r n → m.names.reference.resolves r n artifact.component → artifact.included) → policy.executable artifact.component → policy.intendedSource artifact.supplier artifact.component = some false → InclusionOfFunctionalityFromUntrustedControlSphere artifact policy
) :=
CWE.PHP.include_to_829

theorem case_98_without_829 : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ∀ {S : Type}, ImproperControlOfPHPIncludeFilename m r i n → ∀ (artifact : ComponentInclusion S T) (policy : FunctionalityPolicy S T), policy.intendedSource artifact.supplier artifact.component = some true → ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ InclusionOfFunctionalityFromUntrustedControlSphere artifact policy
) :=
CWE.PHP.include_without_829

theorem case_98_no_code_segment : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ∀ {W M : Type}, ImproperControlOfPHPIncludeFilename m r i n → ∀ c : CodeFlow I W M, (∀ w, ¬ c.reaches i w (c.use i)) → ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ CodeInjection c i
) :=
CWE.PHP.include_without_generated_segment

theorem case_98_fixed_search : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R I N T : Type} {m : Inclusion R I N T} {r i n}, ∀ {C L A : Type}, ImproperControlOfPHPIncludeFilename m r i n → ∀ (order : SearchOrder R C L) (a : SearchPathAuthority R A C) (target : SearchTarget R C L T) (path : List L), (∀ c p, order.path r c = some p → p = path) → ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ UntrustedSearchPath order a target r
) :=
CWE.PHP.include_with_fixed_search

theorem case_627_occurrence : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R N T : Type} {m : DynamicNames R N T} {o n t space action}, DynamicVariableEvaluation m o n t space action ↔ m.influenced o n ∧ m.binds o n t space ∧ space.evaluates action = true ∧ UnauthorizedAccess (m.access o action) t
) :=
Iff.rfl

theorem case_627_decision : (
open CWE CWE.PHP CWE.RuntimeName in ∀ (s : NameSpace) (a : Action) (bound permitted : Bool), DynamicVariableEvaluation (ObservedSelection.nameSite s bound permitted) () () () s a ↔ bound = true ∧ s.evaluates a = true ∧ permitted = false
) :=
CWE.PHP.ObservedSelection.name_decision

theorem case_627_read : (
open CWE CWE.PHP CWE.RuntimeName in DynamicVariableEvaluation (ObservedSelection.nameSite .variable true false) () () () .variable .read
) :=
(CWE.PHP.ObservedSelection.name_decision .variable .read true false).mpr (by decide)

theorem case_627_write : (
open CWE CWE.PHP CWE.RuntimeName in DynamicVariableEvaluation (ObservedSelection.nameSite .variable true false) () () () .variable .write
) :=
(CWE.PHP.ObservedSelection.name_decision .variable .write true false).mpr (by decide)

theorem case_627_call : (
open CWE CWE.PHP CWE.RuntimeName in DynamicVariableEvaluation (ObservedSelection.nameSite .functionName true false) () () () .functionName .call
) :=
(CWE.PHP.ObservedSelection.name_decision .functionName .call true false).mpr (by decide)

theorem case_627_data_entry : (
open CWE CWE.PHP CWE.RuntimeName in ¬ DynamicVariableEvaluation (ObservedSelection.nameSite .dictionary true false) () () () .dictionary .read
) :=
(not_congr (CWE.PHP.ObservedSelection.name_decision .dictionary .read true false)).mpr (by decide)

theorem case_627_unbound : (
open CWE CWE.PHP CWE.RuntimeName in ¬ DynamicVariableEvaluation (ObservedSelection.nameSite .variable false false) () () () .variable .write
) :=
(not_congr (CWE.PHP.ObservedSelection.name_decision .variable .write false false)).mpr (by decide)

theorem case_627_wrong_operation : (
open CWE CWE.PHP CWE.RuntimeName in ¬ DynamicVariableEvaluation (ObservedSelection.nameSite .functionName true false) () () () .functionName .write
) :=
(not_congr (CWE.PHP.ObservedSelection.name_decision .functionName .write true false)).mpr (by decide)

theorem case_627_authorized : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R N T : Type} {m : DynamicNames R N T} {o n t space action}, (m.access o action).intended t → ¬ DynamicVariableEvaluation m o n t space action
) :=
CWE.RuntimeName.authorized_name

theorem case_627_internal_name : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R N T : Type} {m : DynamicNames R N T} {o n t space action}, ¬ m.influenced o n → ¬ DynamicVariableEvaluation m o n t space action
) :=
CWE.RuntimeName.internal_name

theorem case_627_to_914 : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R N T : Type} {m : DynamicNames R N T} {o n t action}, DynamicVariableEvaluation m o n t .variable action → (action = .read ∨ action = .write) → ImproperControlOfDynamicallyIdentifiedVariables (m.variableAccess o) (fun key cell => m.binds o key cell .variable) t
) :=
CWE.RuntimeName.dynamic_to_914

theorem case_627_without_914 : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R N T : Type} {m : DynamicNames R N T} {o n t space action}, DynamicVariableEvaluation m o n t space action → (∀ key, ¬ m.binds o key t .variable) → DynamicVariableEvaluation m o n t space action ∧ ¬ ImproperControlOfDynamicallyIdentifiedVariables (m.variableAccess o) (fun key cell => m.binds o key cell .variable) t
) :=
CWE.RuntimeName.dynamic_without_914

theorem case_627_distinct_list : (
open CWE CWE.PHP CWE.RuntimeName in ∀ {R N T : Type} {m : DynamicNames R N T} {o n t space action}, ∀ {K : Type}, DynamicVariableEvaluation m o n t space action → ∀ p : InputListProtection N K, (∀ key, p.Applies key → p.Listed key → p.validation.property key) → DynamicVariableEvaluation m o n t space action ∧ ¬ PermissiveAllowlist p n
) :=
CWE.RuntimeName.safe_list_independent

end VulnologyTests.Proofs.PhpSelection
