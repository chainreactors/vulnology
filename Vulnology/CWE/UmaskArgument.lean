import Vulnology.Theories.Material
import Vulnology.CWE.FunctionArguments
import Vulnology.CWE.TemporaryPermissionsMode

namespace CWE.UmaskArgument
open TemporaryPermissions

/-- The occurrence fixes the resolved POSIX call and the nine permission bits
it supplied. Interpretation and admissibility come from independent contracts. -/
structure Model (Call : Type) where
  argument : Call → Option Mode
  specifiedAsGrants : Call → Mode → Prop
  allowedMask : Call → Mode → Prop

end CWE.UmaskArgument

namespace CWE
open TemporaryPermissions

def UseOfUmaskWithChmodStyleArgument (m : UmaskArgument.Model Call) (c : Call) : Prop :=
  ∃ a, m.argument c = some a ∧ m.specifiedAsGrants c a ∧ ¬ m.allowedMask c a

namespace UmaskArgument

/-- Full process policy can constrain bits that one particular creation does
not request. A per-creation policy admits every mask giving the intended mode. -/
inductive Contract where
  | processMask (expected : Mode)
  | creationMode (requested expected : Mode)
  deriving DecidableEq

def Contract.permits : Contract → Mode → Prop
  | .processMask expected, supplied => supplied = expected
  | .creationMode requested expected, supplied => requested.masked supplied = expected

instance (k : Contract) (a : Mode) : Decidable (k.permits a) := by
  cases k <;> unfold Contract.permits <;> infer_instance

inductive Meaning where | grants | clears
  deriving DecidableEq, Lean.FromJson

structure Observation where
  entered : Bool
  supplied : Mode
  specified : Meaning
  contract : Contract

def Observation.model (e : Observation) : Model Unit where
  argument := fun _ => if e.entered then some e.supplied else none
  specifiedAsGrants := fun _ _ => e.specified = .grants
  allowedMask := fun _ => e.contract.permits

theorem Observation.decision (e : Observation) : UseOfUmaskWithChmodStyleArgument e.model () ↔
    e.entered ∧ e.specified = .grants ∧ ¬ e.contract.permits e.supplied := by
  cases h : e.entered <;> simp [UseOfUmaskWithChmodStyleArgument, Observation.model, h]

instance (e : Observation) : Decidable (UseOfUmaskWithChmodStyleArgument e.model ()) :=
  decidable_of_iff _ e.decision.symm

theorem to_687 {C F E O T R : Type} {m : Model C} {c : C}
    {p : FunctionArguments C F Mode E O T Mode R} (callee : F)
    (bad : UseOfUmaskWithChmodStyleArgument m c) (scope : p.use.inScope c)
    (entered : ∀ a, m.argument c = some a → ∃ env out, p.Invoked c callee [a] env out)
    (values : ∀ a, m.argument c = some a → p.valueAllowed c callee 0 (p.valueOf a) → m.allowedMask c a) :
    FunctionCallWithIncorrectlySpecifiedArgumentValue p c := by
  obtain ⟨a,seen,_,wrong⟩ := bad
  obtain ⟨env,out,invoked⟩ := entered a seen
  exact ⟨scope,callee,[a],env,out,invoked,(a,0),by simp,fun allowed => wrong (values a seen allowed)⟩

def noneMode : Mode := ⟨⟨false,false,false⟩,⟨false,false,false⟩,⟨false,false,false⟩⟩
def ownerRead : Mode := {noneMode with owner := ⟨true,false,false⟩}
def deniedRead : Observation := ⟨true,ownerRead,.grants,.creationMode ownerRead ownerRead⟩

theorem same_operand : UseOfUmaskWithChmodStyleArgument deniedRead.model () ∧
    ¬ UseOfUmaskWithChmodStyleArgument ({deniedRead with specified := .clears}).model () := by decide

theorem other_requested_bits : UseOfUmaskWithChmodStyleArgument
    ({deniedRead with contract := .processMask noneMode}).model () ∧
    ¬ UseOfUmaskWithChmodStyleArgument
      ({deniedRead with contract := .creationMode noneMode noneMode}).model () := by decide

theorem without_687 {F E O T R : Type} (p : FunctionArguments Unit F Mode E O T Mode R)
    (permitted : ∀ f i v, p.valueAllowed () f i v) :
    UseOfUmaskWithChmodStyleArgument deniedRead.model () ∧ ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue p () := by
  refine ⟨same_operand.1,?_⟩
  rintro ⟨_,f,args,env,out,invoked,pair,_,wrong⟩
  exact wrong (permitted f pair.2 (p.valueOf pair.1))

end UmaskArgument
end CWE
