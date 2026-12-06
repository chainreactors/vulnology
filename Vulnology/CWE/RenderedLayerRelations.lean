import Vulnology.CWE.RenderedLayer
import Vulnology.CWE.IntermediaryOrigin
import Vulnology.CWE.CriticalPresentation
import Vulnology.CWE.ExternalReference

namespace CWE.LayerRestriction

variable {O A D S M R N : Type} {m : LayerRestriction O A D} {o : O}

theorem to_presentation {p : CriticalPresentation O} {facet : PresentationFacet} {risk : PresentationRisk}
    (bad : ImproperRestrictionOfRenderedUILayersOrFrames m o) (ui : m.web o → p.ui o)
    (sensitive : p.critical o) (failure : m.admitted o → ¬ m.permitted o → ¬ p.adequate o)
    (effect : m.admitted o → p.permits o facet risk) : MisrepresentationOfCriticalInformation p o :=
  ⟨ui bad.1, sensitive, failure bad.2.2.1 bad.2.2.2, facet, risk, effect bad.2.2.1⟩

theorem to_reference {c : ControlledReference O N R} {name : N} {resource : R}
    (bad : ImproperRestrictionOfRenderedUILayersOrFrames m o) (scope : m.web o → c.reference.inScope o)
    (supplied : c.reference.supplied o name) (controlled : c.externallyControlled o name)
    (resolves : c.reference.resolves o name resource) (uses : m.admitted o → c.reference.uses o name resource)
    (outside : ¬ m.permitted o → ¬ c.reference.intended o resource) : ExternallyControlledReferenceToAnotherSphere c o :=
  ⟨name,resource,scope bad.1,supplied,controlled,resolves,uses bad.2.2.1,outside bad.2.2.2⟩

theorem to_intermediary {p : Intermediary O S M R} {source : S} {message : M} {recipient : R}
    (bad : ImproperRestrictionOfRenderedUILayersOrFrames m o) (received : p.received o source message)
    (forward : m.admitted o → p.forwarded o message recipient)
    (outside : m.owner o ≠ m.product o → p.outside o recipient)
    (attribution : ¬ m.permitted o → ¬ p.preserves o source message recipient) : UnintendedProxyOrIntermediary p o :=
  ⟨source,message,recipient,received,forward bad.2.2.1,outside bad.2.1,attribution bad.2.2.2⟩

namespace Examples

def board : LayerOwner String String := ⟨"board","example"⟩
def sibling : Observation := ⟨.layer,board,⟨"gallery","example"⟩,true,false⟩
def otherDomain : Observation := ⟨.frame,board,⟨"board","other"⟩,true,false⟩

def publicMarker : CriticalPresentation Unit :=
  ⟨fun _ => True, fun _ => False, fun _ => True, fun _ _ _ => False⟩

def fixedLink : ControlledReference Unit Unit Unit where
  reference := ⟨fun _ => True,fun _ _ => True,fun _ _ _ => True,fun _ _ => True,fun _ _ _ => True⟩
  externallyControlled _ _ := False

def passive : Intermediary Unit Unit Unit Unit :=
  ⟨fun _ _ _ => False,fun _ _ _ => False,fun _ _ => True,fun _ _ _ _ => True⟩

theorem without_presentation : sibling.violation ∧ ¬ MisrepresentationOfCriticalInformation publicMarker () :=
  ⟨by decide, fun bad => bad.2.1⟩

theorem without_reference : sibling.violation ∧ ¬ ExternallyControlledReferenceToAnotherSphere fixedLink () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,controlled,_,_,_⟩
  exact controlled

theorem without_forwarding : sibling.violation ∧ ¬ UnintendedProxyOrIntermediary passive () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,forward,_,_⟩
  exact forward

end Examples
end CWE.LayerRestriction
