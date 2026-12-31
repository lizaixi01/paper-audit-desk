import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11385

open scoped InnerProductSpace

variable {n : ℕ}

noncomputable def partitionSum (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j, Real.exp (β * z j)

-- Definition 1 and the component formula (2). β denotes the paper's inverse temperature λ.
noncomputable def softmax (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => Real.exp (β * z i) / partitionSum β z)

-- Proposition 4, equation (35).
def claim_1 : Prop :=
  -- [REPAIR] Positive dimension is implicit in the nonempty simplex and normalization in (1).
  ∀ (n : ℕ), 0 < n → ∀ (β : ℝ), 0 < β → ∀ z w : EuclideanSpace ℝ (Fin n),
    ‖softmax β z - softmax β w‖ ≤ β * ‖z - w‖

-- Corollary 2, equation (40).
def claim_2 : Prop :=
  -- [REPAIR] Positive dimension is implicit in the nonempty simplex and normalization in (1).
  ∀ (n : ℕ), 0 < n → ∀ (β : ℝ), 0 < β → ∀ z w : EuclideanSpace ℝ (Fin n),
    ⟪softmax β z - softmax β w, z - w⟫_ℝ ≥ (1 / β) * ‖softmax β z - softmax β w‖ ^ 2

theorem term_le_partition (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Real.exp (β * z i) ≤ partitionSum β z := by
  unfold partitionSum
  exact Finset.single_le_sum (f := fun j => Real.exp (β * z j))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)

theorem partition_pos (hn : 0 < n) (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    0 < partitionSum β z :=
  (Real.exp_pos _).trans_le (term_le_partition β z ⟨0, hn⟩)

theorem softmax_range (hn : 0 < n) (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < softmax β z i ∧ softmax β z i ≤ 1 := by
  change 0 < Real.exp (β * z i) / partitionSum β z ∧
    Real.exp (β * z i) / partitionSum β z ≤ 1
  exact ⟨div_pos (Real.exp_pos _) (partition_pos hn β z),
    (div_le_one₀ (partition_pos hn β z)).2 (term_le_partition β z i)⟩

theorem softmax_sum (hn : 0 < n) (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ∑ i, softmax β z i = 1 := by
  change ∑ i, Real.exp (β * z i) / partitionSum β z = 1
  rw [← Finset.sum_div]
  exact div_self (partition_pos hn β z).ne'

theorem softmax_log (hn : 0 < n) (β : ℝ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Real.log (softmax β z i) = β * z i - Real.log (partitionSum β z) := by
  change Real.log (Real.exp (β * z i) / partitionSum β z) = _
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos hn β z).ne', Real.log_exp]

theorem log_gap {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp1 : p ≤ 1) (h : q ≤ p) :
    p - q ≤ Real.log p - Real.log q := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hl
  calc
    p - q ≤ (p - q) / p := le_div_self (sub_nonneg.mpr h) hp hp1
    _ = 1 - q / p := by rw [sub_div, div_self hp.ne']
    _ ≤ Real.log p - Real.log q := by simpa only [neg_sub] using neg_le_neg hl

theorem log_pair {p q : ℝ} (hp : 0 < p ∧ p ≤ 1) (hq : 0 < q ∧ q ≤ 1) :
    (p - q) * (p - q) ≤ (p - q) * (Real.log p - Real.log q) := by
  rcases le_total q p with h | h
  · exact mul_le_mul_of_nonneg_left (log_gap hp.1 hq.1 hp.2 h) (sub_nonneg.mpr h)
  · have hl := neg_le_neg (log_gap hq.1 hp.1 hq.2 h)
    simp only [neg_sub] at hl
    exact mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr h)

theorem inner_coordinates (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

-- The log-normalizer difference is constant in i. Its contribution vanishes by unit mass.
theorem softmax_energy (hn : 0 < n) (β : ℝ) (z w : EuclideanSpace ℝ (Fin n)) :
    ‖softmax β z - softmax β w‖ ^ 2 ≤ β * ⟪softmax β z - softmax β w, z - w⟫_ℝ := by
  let d := softmax β z - softmax β w
  let c := Real.log (partitionSum β z) - Real.log (partitionSum β w)
  have hd : ∑ i, d i = 0 := by
    change ∑ i, (softmax β z i - softmax β w i) = 0
    rw [Finset.sum_sub_distrib, softmax_sum hn, softmax_sum hn, sub_self]
  rw [← real_inner_self_eq_norm_sq, inner_coordinates, inner_coordinates]
  calc
    ∑ i, d i * d i ≤ ∑ i, (β * (d i * (z - w) i) - d i * c) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        d i * d i ≤ d i * (Real.log (softmax β z i) - Real.log (softmax β w i)) :=
          log_pair (softmax_range hn β z i) (softmax_range hn β w i)
        _ = β * (d i * (z - w) i) - d i * c := by
          rw [softmax_log hn, softmax_log hn]
          change d i * (β * z i - Real.log (partitionSum β z) -
            (β * w i - Real.log (partitionSum β w))) =
            β * (d i * (z i - w i)) - d i * (Real.log (partitionSum β z) -
              Real.log (partitionSum β w))
          ring
    _ = β * ∑ i, d i * (z - w) i := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd, zero_mul, sub_zero]

theorem prove_claim_1 : claim_1 := by
  intro n hn β hβ z w
  let d := softmax β z - softmax β w
  have h : ‖d‖ ^ 2 ≤ β * (‖d‖ * ‖z - w‖) :=
    (softmax_energy hn β z w).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hβ.le)
  rcases (norm_nonneg d).eq_or_lt with he | hp
  · change ‖d‖ ≤ β * ‖z - w‖
    rw [← he]
    exact mul_nonneg hβ.le (norm_nonneg _)
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [sq, mul_left_comm β] at h
    exact h

theorem prove_claim_2 : claim_2 := by
  intro n hn β hβ z w
  rw [one_div]
  exact (inv_mul_le_iff₀ hβ).2 (softmax_energy hn β z w)

end Audit.A11385
