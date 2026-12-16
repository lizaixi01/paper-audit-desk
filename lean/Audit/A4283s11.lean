import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4283s11

noncomputable def semicircleDensity (x : ℝ) : ℝ :=
  if |x| ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0

noncomputable def bulkGapDistribution (n l : ℕ) (x : Fin n → ℝ)
    (s u : ℝ) : ℝ :=
  let indices := Finset.univ.filter (fun i : Fin n =>
    if h : i.val + 1 < n then
      x ⟨i.val + 1, h⟩ - x i ≤ s / semicircleDensity u ∧
      |x i - (n : ℝ) * u| ≤ (l : ℝ) / semicircleDensity u
    else False)
  (indices.card : ℝ) / (l : ℝ)

def claim_1 : Prop :=
  ∀ (l : ℕ → ℕ), (∀ n, 0 < l n) →
    Filter.Tendsto l Filter.atTop Filter.atTop →
    Filter.Tendsto (fun n => (l n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) →
    ∀ (n : ℕ) (x : Fin n → ℝ) (s u : ℝ),
      StrictMono x → -2 < u → u < 2 →
      bulkGapDistribution n (l n) x s u =
        ((Finset.univ.filter (fun i : Fin n =>
          if h : i.val + 1 < n then
            x ⟨i.val + 1, h⟩ - x i ≤ s / semicircleDensity u ∧
            |x i - (n : ℝ) * u| ≤ ((l n : ℕ) : ℝ) / semicircleDensity u
          else False)).card : ℝ) / ((l n : ℕ) : ℝ)

end Audit.A4283s11
