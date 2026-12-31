import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10889s3

noncomputable def l1Norm {N : Nat} (v : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, ‖v i‖

noncomputable def fourierEntry (N fc : Nat) (k : Fin (2 * fc + 1)) (t : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (((k : ℕ) : ℝ) - (fc : ℝ)) *
    (((t : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ))

noncomputable def Fn (N fc : Nat) (v : Fin N → ℂ) : Fin (2 * fc + 1) → ℂ :=
  fun k => ∑ t : Fin N, fourierEntry N fc k t * v t

noncomputable def FnStar (N fc : Nat) (w : Fin (2 * fc + 1) → ℂ) : Fin N → ℂ :=
  fun t => ∑ k : Fin (2 * fc + 1), star (fourierEntry N fc k t) * w k

noncomputable def proj (N fc : Nat) (v : Fin N → ℂ) : Fin N → ℂ :=
  fun t => (1 / (N : ℂ)) * FnStar N fc (Fn N fc v) t

noncomputable def circleDist (N : Nat) (i j : Fin N) : ℝ :=
  let d : ℝ := |((i : ℕ) : ℝ) / (N : ℝ) - ((j : ℕ) : ℝ) / (N : ℝ)|
  min d (1 - d)

def obeysSeparation (N fc : Nat) (x : Fin N → ℂ) : Prop :=
  ∀ i j : Fin N, i ≠ j → x i ≠ 0 → x j ≠ 0 →
    (2 : ℝ) / (fc : ℝ) ≤ circleDist N i j

noncomputable def feasible (N fc : Nat) (s : Fin N → ℂ) (δ : ℝ)
    (u : Fin N → ℂ) : Prop :=
  l1Norm (fun t => proj N fc u t - s t) ≤ δ

def isRelaxedSolution (N fc : Nat) (s : Fin N → ℂ) (δ : ℝ)
    (hatx : Fin N → ℂ) : Prop :=
  feasible N fc s δ hatx ∧
    ∀ u : Fin N → ℂ, feasible N fc s δ u → l1Norm hatx ≤ l1Norm u

def noiseModel (N fc : Nat) (x s : Fin N → ℂ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧
    ∃ z : Fin N → ℂ,
      s = (fun t : Fin N => proj N fc x t + proj N fc z t) ∧
      l1Norm (proj N fc z) ≤ δ

def claim_1 : Prop :=
  ∃ C0 : ℝ, 0 < C0 ∧
  ∀ (N fc : Nat), 0 < N → 0 < fc → 2 * fc + 1 ≤ N →
    ∀ (x s : Fin N → ℂ) (δ : ℝ),
      obeysSeparation N fc x →
      noiseModel N fc x s δ →
      ∀ hatx : Fin N → ℂ,
        isRelaxedSolution N fc s δ hatx →
        l1Norm (fun t : Fin N => hatx t - x t) ≤
          C0 * ((N : ℝ) / (2 * (fc : ℝ) + 1)) ^ 2 * δ

end Audit.A10889s3
