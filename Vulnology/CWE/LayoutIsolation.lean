import Vulnology.CWE.LowerLevelLayout
import Vulnology.CWE.MachineFunctionIsolation

namespace CWE.LayoutUse

theorem isolation {L F D M C R : Type} {u : LayoutUse L}
    {m : MachineFunctionIsolation F D M C R} {f client field}
    (bad : RelianceOnDataMemoryLayout u) (used : u.reliesOn → m.used f)
    (dependent : m.machineDependent f) (hidden : (m.details f).mustHide (.representation field) client)
    (access : u.reliesOn → (m.details f).exposed (.representation field) client) :
    InsufficientEncapsulationOfMachineDependentFunctionality m :=
  ⟨f,used bad.1,dependent,Or.inl ⟨.representation field,client,hidden,access bad.1⟩⟩

end CWE.LayoutUse
