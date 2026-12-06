import Vulnology.Theories.Material
import Vulnology.Mod.CallerSpecification
import Vulnology.CWE.SphereTransfer

namespace CWE.RootWorkingDirectory

/-- The trace is indexed by one attempted root installation. A completed
suffix records the result of every subsequent working-directory change
until the reviewed process boundary. A failed change leaves the old cwd. -/
structure Trace (Dir : Type) where
  before : Dir
  installed : Option Dir
  after : Option (List (Option Dir))
  deriving Lean.FromJson

def Trace.finalDirectory (e : Trace D) : Option D :=
  e.after.map fun changes => changes.foldl (fun cwd result => result.getD cwd) e.before

end CWE.RootWorkingDirectory

namespace CWE

def CreationOfChrootJailWithoutChangingWorkingDirectory (e : RootWorkingDirectory.Trace D) : Prop :=
  e.installed.isSome = true ∧ e.after.map (List.all · Option.isNone) = some true

namespace RootWorkingDirectory

instance (e : Trace D) : Decidable (CreationOfChrootJailWithoutChangingWorkingDirectory e) := by
  unfold CreationOfChrootJailWithoutChangingWorkingDirectory
  infer_instance

private theorem unchanged {changes : List (Option D)} (cwd : D)
    (omitted : changes.all Option.isNone = true) :
    changes.foldl (fun prior value => value.getD prior) cwd = cwd := by
  induction changes with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => exact ih (by simpa using omitted)
    | some d => simp at omitted

theorem retained {e : Trace D} (bad : CreationOfChrootJailWithoutChangingWorkingDirectory e) :
    e.finalDirectory = some e.before := by
  obtain ⟨_, omitted⟩ := bad
  cases h : e.after with
  | none => simp [h] at omitted
  | some changes =>
    rw [h] at omitted
    have all := Option.some.inj omitted
    simp [Trace.finalDirectory, h, unchanged e.before all]

/-- The governing platform requirement must apply to this particular
caller and successful installation. It supplies the normative premise. -/
def caller (e : Trace D) (required : Bool) :
    CallerSpecification.Model Unit Unit Unit (List (Option D)) Unit where
  behavior _ := {
    inScope _ := True
    specified _ _ _ := e.installed.isSome = true
    performs _ _ _ actual := e.after = some actual
    conforms _ _ _ actual := actual.all Option.isNone ≠ true }
  required _ _ _ origin _ := origin = .platform ∧ required = true

theorem to_573 {e : Trace D} {required : Bool} (bad : CreationOfChrootJailWithoutChangingWorkingDirectory e)
    (applies : required = true) : ImproperFollowingOfSpecificationByCaller (caller e required) () := by
  obtain ⟨created, omitted⟩ := bad
  cases h : e.after with
  | none => simp [h] at omitted
  | some actual =>
    rw [h] at omitted
    have all := Option.some.inj omitted
    exact ⟨.platform,(),trivial,(),(),actual,⟨created,rfl,applies⟩,h,fun conforms => conforms all⟩

/-- A retained cwd alone establishes no transfer. The retained directory
has to cross a product boundary, introducing a denied ability for this actor. -/
theorem to_669 {D G A B : Type} {e : Trace D} {t : SphereTransfer G A D B}
    {actor : A} {action : B} (bad : CreationOfChrootJailWithoutChangingWorkingDirectory e)
    (across : t.across)
    (crosses : ∀ d, e.finalDirectory = some d → t.crossed d)
    (prior : ¬ t.control.provided false t.destination actor e.before action)
    (newControl : ∀ d, e.finalDirectory = some d → t.control.provided true t.destination actor d action)
    (denied : t.control.intended true t.destination actor e.before action = some false) :
    IncorrectResourceTransferBetweenSpheres t :=
  ⟨across,t.destination,actor,e.before,action,crosses _ (retained bad),prior,newControl _ (retained bad),denied⟩

def alreadyAtRoot : Trace Nat := ⟨7,some 7,some []⟩

theorem no_requirement :
    CreationOfChrootJailWithoutChangingWorkingDirectory alreadyAtRoot ∧
    ¬ ImproperFollowingOfSpecificationByCaller (caller alreadyAtRoot false) () := by
  refine ⟨by decide,SpecifiedBehavior.no_requirements_excludes_attribution ?_⟩
  intro subject scenario authority specification required
  cases required.2

theorem without_new_control (t : SphereTransfer G A Nat B)
    (already : ∀ g a r b, t.crossed r → t.control.provided true g a r b → t.control.provided false g a r b) :
    CreationOfChrootJailWithoutChangingWorkingDirectory alreadyAtRoot ∧ ¬ IncorrectResourceTransferBetweenSpheres t :=
  ⟨by decide,t.no_new_control already⟩

end RootWorkingDirectory
end CWE
