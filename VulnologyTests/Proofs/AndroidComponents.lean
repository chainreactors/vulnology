import Vulnology.CWE.AndroidComponents

namespace VulnologyTests.Proofs.AndroidComponents

theorem case_926_attribution : (
open CWE CWE.Android in ∀ {N A : Type} {e : Admission N A}, ImproperExportOfAndroidComponents e ↔ e.caller ≠ e.component.owner ∧ e.component.kind.supports e.operation = true ∧ e.exported = true ∧ e.allowed = true ∧ e.intended = false
) :=
Iff.rfl

theorem case_926_restricted : (
open CWE CWE.Android in ∀ {N A : Type} {e : Admission N A}, e.allowed = false → ¬ ImproperExportOfAndroidComponents e
) :=
CWE.Android.declared_only

theorem case_926_to_285 : (
open CWE CWE.Android in ∀ {N A : Type} {e : Admission N A}, ImproperExportOfAndroidComponents e → ∀ {check : Option Bool}, (check = none ∨ check = some true) → ImproperAuthorization (e.authorization check) ()
) :=
CWE.Android.to_285

theorem case_926_without_285 : (
open CWE CWE.Android in ∀ {N A : Type} {e : Admission N A}, ImproperExportOfAndroidComponents e → ImproperExportOfAndroidComponents e ∧ ¬ ImproperAuthorization (e.authorization (some false)) ()
) :=
CWE.Android.denial_without_285

theorem case_926_unintended_launch : (
open CWE CWE.Android in ImproperExportOfAndroidComponents (⟨⟨"component","owner",.activity⟩,"guest",.launch,true,true,false⟩ : Admission String String)
) :=
by decide

theorem case_926_unintended_data : (
open CWE CWE.Android in ImproperExportOfAndroidComponents (⟨⟨"component","owner",.provider⟩,"guest",.readData,true,true,false⟩ : Admission String String)
) :=
by decide

theorem case_926_permitted_writer : (
open CWE CWE.Android in ¬ ImproperExportOfAndroidComponents (⟨⟨"component","owner",.provider⟩,"guest",.writeData,true,true,true⟩ : Admission String String)
) :=
by decide

theorem case_926_own_application : (
open CWE CWE.Android in ¬ ImproperExportOfAndroidComponents (⟨⟨"component","owner",.service⟩,"owner",.launch,true,true,false⟩ : Admission String String)
) :=
by decide

theorem case_926_unexported : (
open CWE CWE.Android in ¬ ImproperExportOfAndroidComponents (⟨⟨"component","owner",.receiver⟩,"guest",.launch,false,true,false⟩ : Admission String String)
) :=
by decide

theorem case_926_wrong_kind : (
open CWE CWE.Android in ¬ ImproperExportOfAndroidComponents (⟨⟨"component","owner",.service⟩,"guest",.readData,true,true,false⟩ : Admission String String)
) :=
by decide

theorem case_926_denied : (
open CWE CWE.Android in ¬ ImproperExportOfAndroidComponents (⟨⟨"component","owner",.activity⟩,"guest",.launch,true,false,false⟩ : Admission String String)
) :=
by decide

end VulnologyTests.Proofs.AndroidComponents
