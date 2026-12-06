import Vulnology.CWE.ImmutableParameterParents
import Vulnology.CWE.ImmutableDataLifecycle

namespace CWE.ImmutableParameterExamples

def field : WebParameter Unit Bool :=
  ⟨⟨True,false,fun _ => True⟩,True,True,fun _ => some true,fun _ => some true⟩

theorem admitted : ExternalControlOfAssumedImmutableWebParameter field :=
  ⟨trivial,trivial,trivial,(),true,trivial,⟨rfl,rfl⟩,by decide⟩

theorem pinned : ExternalControlOfAssumedImmutableWebParameter field ∧
    ¬ ModificationOfAssumedImmutableData field.element True (fun _ => some false) :=
  ⟨admitted,fun h => field.element.preserves (fun _ _ _ eq => (Option.some.inj eq).symm) h.2⟩

def ordinaryState : StoredState Unit Unit Unit Unit Unit :=
  ⟨fun _ _ _ => True,fun _ _ => False,fun _ _ _ _ => True,fun _ _ _ _ => some false⟩

theorem ordinary : ExternalControlOfAssumedImmutableWebParameter field ∧
    ¬ ExternalControlOfCriticalStateData ordinaryState () :=
  ⟨admitted,fun ⟨_,_,_,_,_,critical,_⟩ => critical⟩

def controlled : ResourceProtocol Unit Unit Unit :=
  ⟨fun _ _ _ => True,fun _ _ => True,fun _ _ => True⟩

theorem independent_control : ModificationOfAssumedImmutableData field.element True field.admitted ∧
    ¬ ImproperResourceControl controlled () :=
  ⟨⟨trivial,trivial,(),true,trivial,rfl,by decide⟩,
   resourceInvariant_excludes_improperResourceControl controlled (fun _ _ => trivial) (fun _ _ _ _ safe => safe)⟩

end CWE.ImmutableParameterExamples
