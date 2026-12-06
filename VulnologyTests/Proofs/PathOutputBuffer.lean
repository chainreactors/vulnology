import Vulnology.CWE.PathOutputBuffer

namespace VulnologyTests.Proofs.PathOutputBuffer

theorem case_785_bounded : (
open CWE CWE.PathOutput in ∀ {R F B : Type} {p : Buffers R F B} {r f}, (∀ b, p.output r f = some b → ∀ n, p.possibleBytes r f n → n ≤ p.capacity r b) → ¬ p.short r f
) :=
@CWE.PathOutput.bounded

theorem case_785_library_managed : (
open CWE CWE.PathOutput in ∀ {R F B : Type} {p : Buffers R F B} {r f}, p.output r f = none → ¬ p.short r f
) :=
@CWE.PathOutput.managed

theorem case_785_same_function_risk : (
open CWE CWE.PathOutput in ∀ {R F U E O B : Type} {m : FunctionUse R F U E O} {p : Buffers R F B} {r : R}, PathManipulationWithoutMaximumBuffer m p r → (∀ f, m.ObservedCall r f → p.short r f → m.contract.PotentiallyDangerous f) → UseOfPotentiallyDangerousFunction m r
) :=
@CWE.PathOutput.to_676

theorem case_785_wrote_beyond_array : (
open CWE CWE.PathOutput in ∀ {R F U E O B : Type} {m : FunctionUse R F U E O} {p : Buffers R F B} {r : R}, PathManipulationWithoutMaximumBuffer m p r → ∀ a : BufferAccess R B, a.inScope r → (∀ f b, m.ObservedCall r f → p.short r f → p.output r f = some b → ∃ offset, a.writes r b offset ∧ (p.capacity r b : Int) ≤ offset ∧ a.extent b = p.capacity r b) → OutOfBoundsWrite a r
) :=
@CWE.PathOutput.to_787

theorem case_785_accepted_size : (
open CWE CWE.PathOutput in ∀ {R F U E O B : Type} {m : FunctionUse R F U E O} {p : Buffers R F B} {r : R}, PathManipulationWithoutMaximumBuffer m p r → ∀ site : ValidationSite R, (validation m p site).Applies r → site.check r = some true → ImproperInputValidation (validation m p site) r
) :=
@CWE.PathOutput.to_20

end VulnologyTests.Proofs.PathOutputBuffer
