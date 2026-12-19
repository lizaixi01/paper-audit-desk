import Mathlib.Data.Fintype.BigOperators
import Audit.A1742

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8164

open Audit.A1742

open Finset

private lemma row_sum {K : Type} [Field K] {n : ℕ} (q : K) (i : Fin n) :
    (∑ j, completeSimilarity q i j) = 1 + ((n : K) - 1) * q := by
  have e (j : Fin n) : completeSimilarity q i j = (if i = j then 1 - q else 0) + q := by
    unfold completeSimilarity
    split <;> ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem prove_claim_1 : Audit.A1742.claim_1 := by
  intro K _ n q _ hn
  constructor
  · refine ⟨fun _ => (1 + ((n : K) - 1) * q)⁻¹, ?_⟩
    intro i
    rw [← sum_mul, row_sum, mul_inv_cancel₀ hn]
  intro w h
  apply (eq_div_iff hn).mpr
  have hc (j : Fin n) : (∑ i, completeSimilarity q i j) = 1 + ((n : K) - 1) * q := by
    rw [← row_sum q j]
    exact sum_congr rfl (fun i _ => by simp [completeSimilarity, eq_comm])
  calc
    _ = ∑ j, ∑ i, completeSimilarity q i j * w j := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [← sum_mul, hc, mul_comm]
    _ = ∑ _i : Fin n, (1 : K) := by rw [sum_comm]; exact sum_congr rfl fun i _ => h i
    _ = _ := by simp

end Sub.S8164
