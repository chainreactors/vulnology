import Vulnology.CWE.DynamicAccessBoundaries

namespace VulnologyTests.Proofs.DynamicAccessBoundaries

theorem case_914_static_variable_storage : (
open CWE CWE.DynamicAccessExamples in ImproperControlOfDynamicallyIdentifiedVariables access selected () ∧ ¬ ImproperControlOfDynamicallyManagedCodeResources access (fun _ => False) ()
) :=
CWE.DynamicAccessExamples.static_variable_storage

theorem case_915_static_object_storage : (
open CWE CWE.DynamicAccessExamples in ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes access batch () () ∧ ¬ ImproperControlOfDynamicallyManagedCodeResources access (fun _ => False) ()
) :=
CWE.DynamicAccessExamples.static_object_storage

theorem case_914_internal_name : (
open CWE CWE.DynamicAccessExamples in ImproperControlOfDynamicallyIdentifiedVariables access selected () ∧ ¬ ImproperControlOfResourceIdentifiers localName ()
) :=
CWE.DynamicAccessExamples.internally_selected

theorem case_913_controlled_lifetime : (
open CWE CWE.DynamicAccessExamples in ImproperControlOfDynamicallyManagedCodeResources access (fun _ => True) () ∧ ¬ ImproperResourceControl lifetime ()
) :=
CWE.DynamicAccessExamples.controlled_lifetime

end VulnologyTests.Proofs.DynamicAccessBoundaries
