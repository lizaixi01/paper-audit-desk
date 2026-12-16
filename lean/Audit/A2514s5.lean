import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s5

noncomputable def paperBernoulli (n : ℕ) : ℝ := (bernoulli n : ℝ)

noncomputable def paperGenocchi (k : ℕ) : ℝ :=
  iteratedDeriv k (fun z : ℝ => 2 * z / (Real.exp z + 1)) 0

noncomputable def paperEuler (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k (fun z : ℝ => 2 * Real.exp (x * z) / (Real.exp z + 1)) 0

noncomputable def paperZeta (m : ℕ) : ℝ := (riemannZeta (2 * (m : ℂ))).re

noncomputable def paperInner (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((2 * m).choose k : ℝ) * ((m - k : ℕ) : ℝ) ^ (2 * m - 1))
  + 2 * ∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) ^ k *
      ∑ l ∈ Finset.range (m - k), (-1 : ℝ) ^ l * ((2 * m).choose l : ℝ) *
        ((m - k - l : ℕ) : ℝ) ^ (2 * m - 1)

noncomputable def paperOuter (m : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ l * (1 / 2 ^ l) *
    (1 / (l : ℝ) - 1 / ((m : ℝ) + 1)) * ((2 * m + 1).choose l : ℝ) *
    ∑ q ∈ Finset.range (l + 1), ((l.choose q : ℝ)) * (2 * (q : ℝ) - (l : ℝ)) ^ (2 * m)

noncomputable def paperCalB (m : ℕ) : ℝ :=
  (2 ^ (2 * m) - 1) / (2 * (m : ℝ)) * paperBernoulli (2 * m)

noncomputable def paperCalZ (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (((2 * m).factorial : ℝ) * (2 ^ (2 * m) - 1)) /
    ((2 * Real.pi) ^ (2 * m) * (m : ℝ)) * paperZeta m

noncomputable def paperCalG (m : ℕ) : ℝ := paperGenocchi (2 * m) / (m : ℝ)

def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    paperBernoulli (2 * m)
      = (-1 : ℝ) ^ (m - 1) * (m : ℝ) / (2 ^ (2 * m - 1) * (2 ^ (2 * m) - 1)) * paperInner m
    ∧
    paperBernoulli (2 * m)
      = -((m : ℝ) / (2 ^ (2 * m - 1) * (2 ^ (2 * m) - 1))) * paperOuter m
    ∧
    paperCalB (m + 1)
      = -(∑ k ∈ Finset.Icc 1 m, ((2 * m).choose (2 * k - 1) : ℝ) * paperCalB k *
          paperCalB (m - k + 1))
    ∧
    paperZeta m
      = Real.pi ^ (2 * m) * (m : ℝ) / (((2 * m).factorial : ℝ) * (2 ^ (2 * m) - 1)) * paperInner m
    ∧
    paperZeta m
      = (-1 : ℝ) ^ m * Real.pi ^ (2 * m) * (m : ℝ) /
          (((2 * m).factorial : ℝ) * (2 ^ (2 * m) - 1)) * paperOuter m
    ∧
    paperCalZ (m + 1)
      = ∑ k ∈ Finset.Icc 1 m, ((2 * m).choose (2 * k - 1) : ℝ) * paperCalZ k *
          paperCalZ (m - k + 1)
    ∧
    paperGenocchi (2 * m)
      = (-1 : ℝ) ^ m * (m : ℝ) / 2 ^ (2 * (m - 1)) * paperInner m
    ∧
    paperGenocchi (2 * m)
      = 2 * (m : ℝ) / 2 ^ (2 * m - 1) * paperOuter m
    ∧
    paperCalG (m + 1)
      = (1 / 4) * ∑ k ∈ Finset.Icc 1 m, ((2 * m).choose (2 * k - 1) : ℝ) * paperCalG k *
          paperCalG (m - k + 1)
    ∧
    paperEuler (2 * m - 1) 0
      = (-1 : ℝ) ^ m * (1 / 2 ^ (2 * m - 1)) * paperInner m
    ∧
    paperEuler (2 * m - 1) 0
      = (1 / 2 ^ (2 * m - 1)) * paperOuter m
    ∧
    paperEuler (2 * m + 1) 0
      = (1 / 2) * ∑ k ∈ Finset.Icc 1 m, ((2 * m).choose (2 * k - 1) : ℝ) *
          paperEuler (2 * k - 1) 0 * paperEuler (2 * (m - k) + 1) 0

end Audit.A2514s5
