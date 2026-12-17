import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s19

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) *
    (Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ)))

def notPole (lam : ℝ) (z : ℂ) : Prop :=
  (∀ n : ℕ, z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, z ≠ 1 / (lam : ℂ) + (n : ℂ))

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ z : ℂ, notPole lam z →
      ∃ L : ℂ,
        Filter.Tendsto
          (fun m : ℕ =>
            ∏ n ∈ Finset.Icc 1 m,
              ((m : ℂ) ^ (-(1 / (lam : ℂ))) *
                (1 + z / (n : ℂ)) *
                (1 + (1 / (lam : ℂ) - z) / (n : ℂ))))
          Filter.atTop (nhds L) ∧
        (degGamma lam z)⁻¹ =
          (lam : ℂ) ^ z * z * (1 / (lam : ℂ) - z) * Complex.Gamma (1 / (lam : ℂ)) * L

end Audit.A4021s19
