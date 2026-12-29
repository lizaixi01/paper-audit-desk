import Mathlib
import Audit.A10219
import Audit.A10219s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s18

open Audit.A10219 Audit.A10219s18
open scoped Matrix.Norms.L2Operator

private def bits18 (n : ℕ) : Rows n n ≃ (Fin n × Fin n → Bool) where
  toFun S ij := decide (ij.2 ∈ S ij.1)
  invFun s i := Finset.univ.filter fun j => s (i,j) = true
  left_inv S := by ext;simp
  right_inv s := by funext v;simp

private theorem mass18 {n : ℕ} (p : ℝ) (S : Rows n n) :
    gridMass p S = p ^ onesCount n (bits18 n S) * (1-p)^(n*n-onesCount n (bits18 n S)) := by
  have ct : onesCount n (bits18 n S) = ∑ i, (S i).card := by
    rw [onesCount,Finset.card_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [bits18]
  have h : ∑ i, (n-(S i).card) = n*n - ∑ i, (S i).card := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => by simpa using Finset.card_le_univ (S i))]
    simp
  unfold gridMass rowMass
  rw [ct,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,h]

private theorem len18 {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vectorEuclidNorm v.ofLp = ‖v‖ := by
  simp [vectorEuclidNorm,EuclideanSpace.norm_eq]

private theorem op18 {n : ℕ} (hn : 0 < n) (A : RMat n n) : spectralNorm A = ‖A‖ := by
  rw [Audit.A10219s18.spectralNorm,if_neg hn.ne',Matrix.cstar_norm_def]
  let L := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin n) A
  have e (v : EuclideanSpace ℝ (Fin n)) :
      matrixVectorProduct A v.ofLp = (L v).ofLp := rfl
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨norm_nonneg _,?_⟩
    intro x
    let v := WithLp.toLp 2 x
    change vectorEuclidNorm (matrixVectorProduct A v.ofLp) ≤ ‖L‖ * vectorEuclidNorm v.ofLp
    rw [e,len18,len18]
    exact L.le_opNorm v
  · rintro c ⟨hc,h⟩
    apply L.opNorm_le_bound hc
    intro v
    have i := h v.ofLp
    rwa [e,len18,len18] at i

private theorem ind18 (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ)
    (h : P ↔ Q) (w : b = a) : (if P then a else 0) = b * (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp),mul_one,w]
  · rw [if_neg hp,if_neg (mt h.mpr hp),mul_zero]

private theorem prob18 {n : ℕ} (hn : 0 < n) (p C β : ℝ) (X : RMat n n) :
    bernoulliProbability n p (spectralBoundEvent n p X β C) = gridPr p (fun S =>
      p⁻¹ * ‖sampled S X - p • X‖ ≤ C * Real.sqrt (β * n * Real.log n / p) * maxAbs X) := by
  classical
  unfold bernoulliProbability gridPr gridMean
  rw [← Equiv.sum_comp (bits18 n)]
  apply Finset.sum_congr rfl
  intro S _
  have e : maskedDifference (bits18 n S) p X = sampled S X - p • X := by
    ext i j
    simp [maskedDifference,bits18,sampled]
  have u : spectralBoundEvent n p X β C (bits18 n S) ↔
      p⁻¹ * ‖sampled S X - p • X‖ ≤ C * Real.sqrt (β * n * Real.log n / p) * maxAbs X := by
    unfold spectralBoundEvent
    rw [e,op18 hn,entryMaxNorm,if_neg hn.ne']
    rfl
  exact ind18 _ _ _ _ u (mass18 p S)

theorem solution : Audit.A10219.claim_18 ↔ Audit.A10219s18.claim_1 := by
  have p (n m : ℕ) : (m:ℝ) / (n:ℝ)^2 = gridRate n n m := by rw [gridRate,sq]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro n hn X β hb m hm hp
    dsimp only
    rw [p,prob18 hn]
    exact h n m X β hn hm hp hb
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro n m X β hn hm hp hb
    have e := h n hn X β hb m hm hp
    dsimp only at e
    rw [p,prob18 hn] at e
    exact e

end Sub.S10219s18
