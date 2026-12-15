import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s3

noncomputable def dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ t : ZMod N, f t * Complex.exp
    (-Complex.I * ((2 * Real.pi * (ZMod.val k : ℝ) * (ZMod.val t : ℝ) / (N : ℝ) : ℝ) : ℂ))

noncomputable def tvNorm (N : ℕ) [NeZero N] (g : ZMod N → ℂ) : ℝ :=
  ∑ t : ZMod N, ‖g t - g (t - 1)‖

def tvUniqueMinimizer (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (Ω : Set (ZMod N)) : Prop :=
  ∀ g : ZMod N → ℂ, (∀ k ∈ Ω, dft N g k = dft N f k) → g ≠ f → tvNorm N f < tvNorm N g

open Classical in
noncomputable def bernoulliProb (N : ℕ) [NeZero N] (τ : ℝ) (E : Set (ZMod N → Bool)) : ℝ :=
  ∑ s : ZMod N → Bool,
    (if s ∈ E then ∏ k : ZMod N, (if s k then τ else 1 - τ) else 0)

def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M →
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
            (∑ t : ZMod N, f t = dft N f 0) →
            ((Finset.univ.filter (fun t : ZMod N => f t ≠ f (t - 1))).card : ℝ) ≤
              (1 / (29.6 * (M + 1))) * (1 + o N) * (Real.log (N : ℝ))⁻¹ * τ * (N : ℝ) →
            1 - C * (N : ℝ) ^ (-M) ≤
              bernoulliProb N τ
                {s : ZMod N → Bool | tvUniqueMinimizer N f {k : ZMod N | s k = true}}

end Audit.A3832s3
