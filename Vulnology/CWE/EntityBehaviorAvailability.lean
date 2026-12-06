import Vulnology.CWE.EntityBehaviorProtocol
import Vulnology.CWE.PlatformApiAvailability

namespace CWE.EntityBehaviorProtocol

/-- The protocol version's closed enumeration includes a known missing
implementation; its outer option retains missing evidence separately. -/
def platformAPI : APIAvailability.PlatformAPI Function Platform (Option Implementation) Unit where
  api _ := True
  family _ := ()
  present
    | none => none
    | some .missing => some false
    | some .ascending | some .descending => some true

def enumerationEnvironment (other : Implementation) : Environment where
  current := .newVersion
  deployments := [.newVersion,.oldVersion]
  specifications v _ := some ⟨match v with | .newVersion => .ascending | .oldVersion => other,false⟩
  minimumGuaranteed _ := some false

def enumerationRequest : Request := ⟨1,some 1,some 2⟩
def enumerationProgram : Program := .use (.api .enumerate) .head

theorem known_absent :
    CallToNonUbiquitousAPI (evolutionModel enumerationProgram (enumerationEnvironment .missing) enumerationRequest)
      platformAPI () := by
  refine ⟨trivial,.enumerate,.head,enumerationEnvironment .missing,⟨1,.newVersion,.api .enumerate,.head,1,2,(1,2),1⟩,
      ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩,trivial,?_,rfl,.oldVersion,?_,rfl,rfl⟩ <;> simp [evolutionModel, enumerationEnvironment]

theorem present_but_different :
    let m := evolutionModel enumerationProgram (enumerationEnvironment .descending) enumerationRequest
    UseOfFunctionWithInconsistentImplementations m () ∧ ¬ CallToNonUbiquitousAPI m platformAPI () := by
  constructor
  · refine ⟨trivial, .enumerate, .head, enumerationEnvironment .descending,
      ⟨1,.newVersion,.api .enumerate,.head,1,2,(1,2),1⟩, ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩,
      ?_, .newVersion, .oldVersion, ?_, ?_, ?_⟩ <;> simp [evolutionModel, enumerationEnvironment]
  · rintro ⟨_, f, _, _, _, _, _, _, _, v, _, _, missing⟩
    cases v <;> cases missing

end CWE.EntityBehaviorProtocol
