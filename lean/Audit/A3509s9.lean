import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3509s9

open Polynomial

/-- Subspace vanishing polynomial W_i(x) = ∏_{t=0}^{2^i - 1} (x + ω_t)
over a characteristic-2 field, as in the paper. -/
noncomputable def Wp {K : Type*} [Field K] [CharP K 2] (ω : ℕ → K) (i : ℕ) : K[X] :=
  ∏ t ∈ Finset.range (2 ^ i), (X + C (ω t))

/-- The recursive polynomial Δ: `Delta ω d n m` denotes the paper's
Δ_{L-n}^m(x), where L = lg(h); i.e. `Delta ω d 0 m = d_m` (the case
Δ_{lg(h)}^m(x) = d_m) and
Δ_i^m(x) = Δ_{i+1}^m(x) + (W_i(x)/W_i(ω_{2^i})) Δ_{i+1}^{m+2^i}(x). -/
noncomputable def Delta {K : Type*} [Field K] [CharP K 2] (ω : ℕ → K) (d : ℕ → K) :
    ℕ → ℕ → K[X]
  | 0, m => C (d m)
  | n + 1, m =>
      Delta ω d n m
        + (Wp ω n) * C ((Wp ω n).eval (ω (2 ^ n)))⁻¹ * Delta ω d n (m + 2 ^ n)

def claim_1 : Prop :=
  ∀ {K : Type*} [Field K] [CharP K 2] (ω : ℕ → K) (d : ℕ → K) (L i m : ℕ),
    i ≤ L → m < 2 ^ L →
      Polynomial.natDegree (Delta ω d (L - i) m) ≤ 2 ^ L / 2 ^ i - 1

end Audit.A3509s9
