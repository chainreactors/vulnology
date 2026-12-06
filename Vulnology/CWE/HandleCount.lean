import Vulnology.CWE.ResourceAllocationModel

namespace CWE.HandleCount

variable {S E R A I D C : Type}

/-- Narrow the parent's allocation witness to a descriptor acquired for this
same actor and site. Every supported count must pass the product's count gate.
Operating-system capacity and the relative sizes of individual files are separate. -/
def countPolicy (m : AllocationRestriction S E R A I D C) (count : D) (opens : S → E → S → R → Prop) :
    AllocationRestriction S E R A I D C :=
  {m with
    allocatesFor := fun before event after r actor site =>
      m.allocatesFor before event after r actor site ∧ opens before event after r ∧
        ∀ c, m.supported site actor r count c → m.permits before event after count c
    required := fun site actor r d bound => d = count ∧ m.required site actor r d bound}

end CWE.HandleCount

namespace CWE

def AllocationOfFileHandlesWithoutLimits (m : AllocationRestriction S E R A I D C) (count : D)
    (opens : S → E → S → R → Prop) := AllocationWithoutIntendedLimits (HandleCount.countPolicy m count opens)

namespace HandleCount

theorem to_770 {m : AllocationRestriction S E R A I D C} {count opens}
    (bad : AllocationOfFileHandlesWithoutLimits m count opens) : AllocationWithoutIntendedLimits m := by
  obtain ⟨path,b,e,a,r,actor,site,dim,bound,runs,step,allocation,owner,limited,reusable,scope,duty,missing⟩ := bad
  exact ⟨path,b,e,a,r,actor,site,dim,bound,runs,step,allocation,owner.1,limited,reusable,scope,duty.2,missing⟩

/-- A projection of the count check at the selected actor's allocation site.
Candidates are proposed totals at the application guard, before the OS open.
Only the recorded successful open supplies an allocation transition. -/
structure Gate where
  allocated : Bool
  handle : Bool
  cap : Option Nat
  required : Nat

def Gate.permits (g : Gate) (amount : Nat) := ∀ cap, g.cap = some cap → amount ≤ cap

def Gate.model (g : Gate) : AllocationRestriction Unit Unit Unit Unit Unit Unit Nat where
  control := ⟨⟨fun _ _ _ => g.allocated = true,fun _ _ => True, fun _ _ => True⟩,(),fun _ => True,
    fun _ _ _ _ => g.allocated = true,fun _ _ _ _ => False⟩
  reusable _ := True
  allocatesFor _ _ _ _ _ _ := g.allocated = true
  required _ _ _ _ bound := bound = g.required
  supported _ _ _ _ amount := 0 < amount
  quantity amount _ := amount
  applied _ _ _ _ := g.cap.isSome = true
  permits _ _ _ _ := g.permits

abbrev Gate.opens (g : Gate) := fun (_ _ _ _ : Unit) => g.handle = true
abbrev Gate.unrestricted (g : Gate) := AllocationOfFileHandlesWithoutLimits g.model () g.opens

theorem Gate.finite_cap {g : Gate} {limit : Nat} (checked : g.cap = some limit) : ¬ g.unrestricted := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,scope,_⟩
  exact Nat.not_succ_le_self limit (scope.2.2 (limit+1) (Nat.zero_lt_succ _) limit checked)

theorem Gate.absent (bound : Nat) : (Gate.mk true true none bound).unrestricted := by
  refine ⟨[],(),(),(),(),(),(),(),bound,.nil _,rfl,rfl,⟨rfl,rfl,?_⟩,trivial,trivial,trivial,⟨rfl,rfl⟩,?_⟩
  · intro n _ cap empty
    cases empty
  · intro eff
    exact Bool.noConfusion eff.1

theorem overly_wide : let g := Gate.mk true true (some 3) 1
    AllocationWithoutIntendedLimits g.model ∧ ¬ g.unrestricted := by
  intro g
  refine ⟨⟨[],(),(),(),(),(),(),(),1,.nil _,rfl,rfl,rfl,trivial,trivial,trivial,rfl,?_⟩,Gate.finite_cap (limit:=3) rfl⟩
  intro eff
  have allowed : g.permits 2 := by
    intro cap same
    exact Option.some.inj same ▸ (by decide : 2 ≤ 3)
  exact (by decide : ¬ 2 ≤ 1) (eff.2 2 (by decide : 0 < 2) allowed)

end HandleCount
end CWE
