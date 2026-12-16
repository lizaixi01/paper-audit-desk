import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s6

noncomputable def orderStat (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  sInf {v : ℝ | i.val + 1 ≤ (Finset.univ.filter (fun j => x j ≤ v)).card}

def comfortablySpacedAbove (n : ℕ) (δ L0 : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → L0 ≤ orderStat n x i →
    δ * Real.exp (-(orderStat n x i)) ≤ orderStat n x j - orderStat n x i

noncomputable def notComfortablySpacedProb (n : ℕ) (L δ L0 : ℝ) : ℝ :=
  (MeasureTheory.volume
    {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) L) ∧
      ¬ comfortablySpacedAbove n δ L0 x}).toReal / L ^ n

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℝ) (n : ℕ), 2 < L → 0 < n → |L - (n : ℝ)| < L ^ ((3 : ℝ) / 4) →
      ∀ δ L0 : ℝ, 0 < δ → 0 ≤ L0 → L0 < L →
        notComfortablySpacedProb n L δ L0 ≤ C * (δ * Real.exp (-L0))

end Audit.A3038s6
