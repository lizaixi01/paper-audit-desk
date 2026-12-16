import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s19

noncomputable def folnerTerm (Phi : ℕ → Finset ℕ) (m N : ℕ) : ℝ :=
  (((Phi N).image (fun n => n + m) \ Phi N) ∪ (Phi N \ (Phi N).image (fun n => n + m))).card / (Phi N).card

def IsFolner (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Phi N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto (fun N => folnerTerm Phi m N) Filter.atTop (nhds 0)

noncomputable def avgSq (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (Phi N).card) * ∑ n ∈ Phi N, ‖f n‖ ^ 2

noncomputable def besNorm (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => avgSq Phi f N) Filter.atTop)

def InL2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, avgSq Phi f N ≤ C

noncomputable def avgBilin (Phi : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (1 / (Phi N).card : ℂ) * ∑ n ∈ Phi N, f n * star (h n)

def BilinExists (Phi : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (fun N => avgBilin Phi f h N) Filter.atTop (nhds L)

noncomputable def bilinVal (Phi : ℕ → Finset ℕ) (f h : ℕ → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun N => avgBilin Phi f h N)

def subFun (f g : ℕ → ℂ) : ℕ → ℂ := fun n => f n - g n

def IsSubseq (Psi Phi : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N : ℕ, Psi N = Phi (σ N)

def UPerp (U : (ℕ → Finset ℕ) → (ℕ → ℂ) → Prop) (Phi : ℕ → Finset ℕ) (v : ℕ → ℂ) : Prop :=
  InL2 Phi v ∧ ∀ u : ℕ → ℂ, U Phi u → BilinExists Phi u v ∧ bilinVal Phi u v = 0

def IsProjectionFamily (U : (ℕ → Finset ℕ) → (ℕ → ℂ) → Prop) : Prop :=
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → U Phi (fun _ => 0)) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ f g : ℕ → ℂ, U Phi f → U Phi g → U Phi (fun n => f n + g n)) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ c : ℂ, ∀ f : ℕ → ℂ, U Phi f → U Phi (fun n => c * f n)) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ c : ℂ, U Phi (fun _ => c)) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ f : ℕ → ℂ, U Phi f → U Phi (fun n => star (f n))) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ f g : ℕ → ℂ, U Phi f → U Phi g → BilinExists Phi f g) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ f g : ℕ → ℂ, U Phi f → U Phi g →
    (∀ n : ℕ, (f n).im = 0) → (∀ n : ℕ, (g n).im = 0) →
    U Phi (fun n => ((max (f n).re (g n).re : ℝ) : ℂ))) ∧
  (∀ Phi : ℕ → Finset ℕ, IsFolner Phi → ∀ u : ℕ → (ℕ → ℂ), ∀ f : ℕ → ℂ,
    (∀ j : ℕ, U Phi (u j)) → InL2 Phi f →
    Filter.Tendsto (fun j => besNorm Phi (subFun f (u j))) Filter.atTop (nhds 0) → U Phi f) ∧
  (∀ Phi Psi : ℕ → Finset ℕ, IsFolner Phi →
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᶠ N : ℕ in Filter.atTop, Psi N = Phi (σ N)) →
    ∀ f : ℕ → ℂ, U Phi f → U Psi f)

def IsMin (U : (ℕ → Finset ℕ) → (ℕ → ℂ) → Prop) (Phi : ℕ → Finset ℕ) (f fU : ℕ → ℂ) : Prop :=
  besNorm Phi (subFun f fU) =
    sInf { y : ℝ | ∃ g : ℕ → ℂ, U Phi g ∧ y = besNorm Phi (subFun f g) }

def claim_1 : Prop :=
  ∀ (U : (ℕ → Finset ℕ) → (ℕ → ℂ) → Prop), IsProjectionFamily U →
  ∀ (Phi : ℕ → Finset ℕ), IsFolner Phi →
  ∀ f : ℕ → ℂ, InL2 Phi f →
  ∃ Psi : ℕ → Finset ℕ, ∃ fU : ℕ → ℂ,
    IsSubseq Psi Phi ∧ U Psi fU ∧ InL2 Psi fU ∧
    UPerp U Psi (subFun f fU) ∧ IsMin U Psi f fU ∧
    ∀ fU' : ℕ → ℂ, U Psi fU' →
      (UPerp U Psi (subFun f fU') → besNorm Psi (subFun fU fU') = 0) ∧
      (IsMin U Psi f fU' → besNorm Psi (subFun fU fU') = 0) ∧
      (IsMin U Psi f fU' → UPerp U Psi (subFun f fU')) ∧
      ((UPerp U Psi (subFun f fU) ∧ UPerp U Psi (subFun f fU')) →
        ((besNorm Psi (subFun fU fU') : ℂ) ^ 2 = bilinVal Psi (subFun fU fU') (subFun fU fU')) ∧
        bilinVal Psi (subFun fU fU') (subFun fU fU') = 0)

end Audit.A3307s19
