import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s13

noncomputable def IsFolner (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧
  ∀ m, Filter.Tendsto
    (fun N => ((((Phi N).image (fun x => x + m) \ Phi N) ∪ (Phi N \ (Phi N).image (fun x => x + m))).card : ℝ) / ((Phi N).card : ℝ))
    Filter.atTop
    (nhds 0)

noncomputable def AvgSq (f : ℕ → ℂ) (Phi : ℕ → Finset ℕ) (N : ℕ) : ℝ :=
  ((Phi N).card : ℝ)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2

noncomputable def BesNorm (f : ℕ → ℂ) (Phi : ℕ → Finset ℕ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq f Phi) Filter.atTop)

def InLp2 (f : ℕ → ℂ) (Phi : ℕ → Finset ℕ) : Prop :=
  BddAbove (Set.range (AvgSq f Phi))

noncomputable def AvgInner (f h : ℕ → ℂ) (Phi : ℕ → Finset ℕ) (N : ℕ) : ℂ :=
  ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)

def HasInner (f h : ℕ → ℂ) (Phi : ℕ → Finset ℕ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (AvgInner f h Phi) Filter.atTop (nhds c)

noncomputable def InnerVal (f h : ℕ → ℂ) (Phi : ℕ → Finset ℕ) : ℂ :=
  letI : Decidable (HasInner f h Phi) := Classical.propDecidable _
  if hExists : HasInner f h Phi then Classical.choose hExists else 0

def claim_1 : Prop :=
  ∀ (Phi : ℕ → Finset ℕ), IsFolner Phi →
  ∀ (u_seq : ℕ+ → ℕ → ℂ),
    (∀ j : ℕ+, InLp2 (u_seq j) Phi) →
    (∀ j : ℕ+, BesNorm (u_seq j) Phi = 1) →
    (∀ j k : ℕ+, j ≠ k → HasInner (u_seq j) (u_seq k) Phi ∧ InnerVal (u_seq j) (u_seq k) Phi = 0) →
    ∀ (u : ℕ → ℂ), InLp2 u Phi →
    (∀ j : ℕ+, HasInner u (u_seq j) Phi) →
    (∑' j : ℕ+, ‖InnerVal u (u_seq j) Phi‖ ^ 2) ≤ BesNorm u Phi ^ 2

end Audit.A3307s13
