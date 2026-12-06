import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CWE1120QuantitativeComplexity

/-! Lexical containment has no dependency on control-flow reachability. A
producer selects the scope and classifies the constructs that add depth. -/
namespace CWE.LexicalNesting

structure Region (Site : Type) where
  site : Site
  parent : Option Site
  addsLevel : Bool

inductive Error (Site : Type) where
  | duplicateSite (site : Site)
  | unresolvedParent (site parent : Site)
  deriving DecidableEq

/-- A complete scope lists each region once, with any enclosing region first.
An omitted, forward or cyclic parent cannot produce a partial measurement. -/
def depths {Site : Type} [DecidableEq Site] (regions : List (Region Site)) : Except (Error Site) (List (Site × Nat)) :=
  regions.foldlM (fun prior region => do
    if prior.any (fun entry => entry.1 == region.site) then
      throw (.duplicateSite region.site)
    let enclosing ← match region.parent with
      | none => pure 0
      | some parent =>
          CheckedInput.require (.unresolvedParent region.site parent) ((prior.find? fun entry => entry.1 == parent).map Prod.snd)
    return (region.site, enclosing + if region.addsLevel then 1 else 0) :: prior) []

def maximumDepth {Site : Type} [DecidableEq Site] (regions : List (Region Site)) : Except (Error Site) Nat := do
  let measured ← depths regions
  return measured.foldl (fun maximum (_, depth) => max maximum depth) 0

end CWE.LexicalNesting
