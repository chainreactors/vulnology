import Vulnology.CWE.StrutsForms

namespace CWE
open Struts

variable {S K F : Type}

/-- Consumers include reachable automatic validation and programmatic use of
this exact declaration. Failure to observe a request does not establish disuse. -/
def StrutsUnusedValidationForm (v : Form S K F) (uses : S → Prop) : Prop := ¬ uses v.site

theorem Struts.manual_use {v : Form S K F} {uses : S → Prop} (called : uses v.site) :
    ¬ StrutsUnusedValidationForm v uses := fun unused => unused called

end CWE
