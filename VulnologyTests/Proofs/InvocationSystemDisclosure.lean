import Vulnology.CWE.InvocationSystemDisclosure

namespace VulnologyTests.Proofs.InvocationSystemDisclosure

theorem case_214_to_497_observed_field_and_access_policy : (
open CWE CWE.ProcessInvocationInformation in ∀ {O P S A I L : Type} {m : ProcessInvocationInformation O P S A I}
      {authorization : P → I → Option Bool} {policy : SystemInformation O I P S L} {o : O},
    VisibleSensitiveProcessInvocation m o →
    (∀ process observer artifact info, m.invoked o process → m.element o process artifact →
      m.content.SensitiveAt o artifact info → m.existsOnSystem observer → observer ≠ process →
      m.system observer = m.system process → m.canObserve observer artifact → m.canRecover observer artifact info →
      authorization observer info = some false ∧ policy.systemData o info (m.system process) ∧
        policy.DifferentAccess o (m.system process) observer) →
    ExposureOfSensitiveSystemInformation (m.exposure authorization) policy o
) :=
@CWE.ProcessInvocationInformation.visibleSystemFieldCrossesAccessLevels

theorem case_214_and_497_visible_classified_system_field : (
open CWE CWE.ProcessInvocationInformation CWE.ProcessInvocationInformation.Examples in VisibleSensitiveProcessInvocation invocation () ∧
      ExposureOfSensitiveSystemInformation denied (access (some false) 7) ()
) :=
@CWE.ProcessInvocationInformation.Examples.classified

theorem case_214_observer_has_product_access_level : (
open CWE CWE.ProcessInvocationInformation CWE.ProcessInvocationInformation.Examples in VisibleSensitiveProcessInvocation invocation () ∧
      ¬ ExposureOfSensitiveSystemInformation denied (access (some true) 7) ()
) :=
@CWE.ProcessInvocationInformation.Examples.equalLevels

theorem case_214_observer_has_unrecorded_access_level : (
open CWE CWE.ProcessInvocationInformation CWE.ProcessInvocationInformation.Examples in VisibleSensitiveProcessInvocation invocation () ∧
      ¬ ExposureOfSensitiveSystemInformation denied (access none 7) ()
) :=
@CWE.ProcessInvocationInformation.Examples.missingLevel

theorem case_214_sensitive_field_outside_system_classification : (
open CWE CWE.ProcessInvocationInformation CWE.ProcessInvocationInformation.Examples in VisibleSensitiveProcessInvocation invocation () ∧
      ¬ ExposureOfSensitiveSystemInformation denied (access (some false) 8) ()
) :=
@CWE.ProcessInvocationInformation.Examples.differentSystemField

end VulnologyTests.Proofs.InvocationSystemDisclosure
