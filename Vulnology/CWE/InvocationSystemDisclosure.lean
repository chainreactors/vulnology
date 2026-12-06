import Vulnology.CWE.SystemDisclosureEvidence
import Vulnology.CWE.ProcessInformationModel

namespace CWE.ProcessInvocationInformation

def exposure (m : ProcessInvocationInformation O P S A I) (authorization : P → I → Option Bool) :
    InformationExposure O A I P where
  content := m.content
  obtainable o artifact observer info := ∃ process, m.invoked o process ∧ m.element o process artifact ∧
    m.existsOnSystem observer ∧ observer ≠ process ∧ m.system observer = m.system process ∧
    m.canObserve observer artifact ∧ m.canRecover observer artifact info
  authorization := authorization

theorem visibleSystemFieldCrossesAccessLevels :
    ∀ {O P S A I L : Type} {m : ProcessInvocationInformation O P S A I}
      {authorization : P → I → Option Bool} {policy : SystemInformation O I P S L} {o : O},
    VisibleSensitiveProcessInvocation m o →
    (∀ process observer artifact info, m.invoked o process → m.element o process artifact →
      m.content.SensitiveAt o artifact info → m.existsOnSystem observer → observer ≠ process →
      m.system observer = m.system process → m.canObserve observer artifact → m.canRecover observer artifact info →
      authorization observer info = some false ∧ policy.systemData o info (m.system process) ∧
        policy.DifferentAccess o (m.system process) observer) →
    ExposureOfSensitiveSystemInformation (m.exposure authorization) policy o := by
  intro O P S A I L m authorization policy o visible bind
  obtain ⟨process, observer, artifact, info, invoked, element, content, present, other, same, seen, recover⟩ := visible
  obtain ⟨denied, data, levels⟩ := bind process observer artifact info invoked element content present other same seen recover
  exact SystemInformation.of_observed_field content ⟨process, invoked, element, present, other, same, seen, recover⟩
    denied data levels

namespace Examples

def invocation : ProcessInvocationInformation Unit Bool Bool Nat Nat where
  content := ⟨fun _ => True, fun _ tag => tag = 11, fun tag field => tag = 11 ∧ field = 7, fun field => field = 7⟩
  system _ := false
  existsOnSystem _ := True
  invoked _ process := process = true
  element _ process tag := process = true ∧ tag = 11
  canObserve observer tag := observer = false ∧ tag = 11
  canRecover observer tag field := observer = false ∧ tag = 11 ∧ field = 7

def access (recipient : Option Bool) (systemField : Nat) : SystemInformation Unit Nat Bool Bool Bool where
  systemData _ field system := field = systemField ∧ system = false
  product _ := true
  accessLevel _ system actor := if system then none else if actor then some true else recipient

abbrev denied := invocation.exposure (fun _ _ => some false)

theorem visible : VisibleSensitiveProcessInvocation invocation () :=
  ⟨true, false, 11, 7, rfl, ⟨rfl, rfl⟩, ⟨trivial, rfl, ⟨rfl, rfl⟩, rfl⟩, trivial,
    by decide, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem classified :
    VisibleSensitiveProcessInvocation invocation () ∧
      ExposureOfSensitiveSystemInformation denied (access (some false) 7) () := by
  refine ⟨visible, visibleSystemFieldCrossesAccessLevels visible ?_⟩
  intro process observer tag field _ _ content _ _ _ seen _
  obtain ⟨rfl, _⟩ := seen
  exact ⟨rfl, ⟨content.2.2.2, rfl⟩, false, true, rfl, rfl, by decide⟩

theorem equalLevels :
    VisibleSensitiveProcessInvocation invocation () ∧
      ¬ ExposureOfSensitiveSystemInformation denied (access (some true) 7) () := by
  refine ⟨visible, SystemInformation.equal_access_excludes ?_⟩
  intro _ system actor _
  cases system <;> cases actor <;> rfl

theorem missingLevel :
    VisibleSensitiveProcessInvocation invocation () ∧
      ¬ ExposureOfSensitiveSystemInformation denied (access none 7) () := by
  refine ⟨visible, ?_⟩
  rintro ⟨_, _, _, _, ⟨_, _, _, _, _, _, ⟨rfl, _⟩, _⟩, _, _, _, _, ⟨_, rfl⟩, known, _⟩
  cases known

theorem differentSystemField :
    VisibleSensitiveProcessInvocation invocation () ∧
      ¬ ExposureOfSensitiveSystemInformation denied (access (some false) 8) () := by
  refine ⟨visible, ?_⟩
  rintro ⟨_, _, _, content, _, _, _, _, _, data, _⟩
  exact (by decide : (7 : Nat) ≠ 8) (content.2.2.2.symm.trans data.1)

end Examples
end CWE.ProcessInvocationInformation
