import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s11

open MeasureTheory

noncomputable def deg (n : ℕ) (w : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u : Fin n, w v u

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ u v : Fin n, u ≠ v → 0 < w u v)
    (hw_symm : ∀ u v : Fin n, w u v = w v u)
    (hw_diag : ∀ v : Fin n, w v v = 0)
    (hconn : ∀ u v : Fin n, u ≠ v → ∃ (k : ℕ) (p : ℕ → Fin n),
      p 0 = u ∧ p k = v ∧ ∀ i < k, w (p i) (p (i+1)) > 0)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (q : ℕ) (hq : (4 * (n : ℝ) * Real.log (n : ℝ)) / β < q)
    (p : Fin n → Fin n → ℝ)
    (hp_nonneg : ∀ u v, 0 ≤ p u v)
    (hp_sum : ∑ u : Fin n, ∑ v : Fin n, p u v = 1)
    (hp_bound : ∀ u v : Fin n, u ≠ v →
      β / ((n : ℝ) * min (deg n w u) (deg n w v)) ≤ p u v),
    ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
      (Measure.pi (fun _ : Fin q => (PMF.ofFintype (fun uv : Fin n × Fin n =>
        ENNReal.ofReal (p uv.1 uv.2)) (by
          have h : ∑ uv : Fin n × Fin n, ENNReal.ofReal (p uv.1 uv.2) = 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun uv _ => hp_nonneg uv.1 uv.2)]
            simp [Fintype.sum_prod_type, hp_sum]
          exact h)).toMeasure))
        {s : Fin q → Fin n × Fin n |
          ∀ v : Fin n,
            ∑ u : Fin n,
              ((Finset.univ.filter (fun i : Fin q => s i = (u, v) ∨ s i = (v, u))).card : ℝ) /
                ((q : ℝ) * p u v) ≤ 2 * deg n w v}

end Audit.A3808s11
