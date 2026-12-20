import Mathlib
import Audit.A3038
import Audit.A3038s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3038s6

open Audit.A3038 Audit.A3038s6

set_option maxHeartbeats 100000 in
theorem order_sorted (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hs : Monotone (x ∘ σ)) (i : Fin n) : orderStat n x i = x (σ i) := by
  classical
  unfold orderStat
  have he (v : ℝ) : (Finset.univ.filter (fun j => x j ≤ v)).card =
      (Finset.univ.filter (fun j => (x ∘ σ) j ≤ v)).card := by
    apply Finset.card_bij' (fun j _ => σ.symm j) (fun j _ => σ j)
    · intro j hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj
    · intro j hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] at hj ⊢
      exact hj
    · intro j hj; exact σ.apply_symm_apply j
    · intro j hj; exact σ.symm_apply_apply j
  have hset : {v : ℝ | i.val + 1 ≤ (Finset.univ.filter (fun j => x j ≤ v)).card} = Set.Ici (x (σ i)) := by
    ext v
    change i.val + 1 ≤ _ ↔ x (σ i) ≤ v
    rw [he]
    exact (show i.val+1 ≤ _ ↔ i.val < _ by omega).trans
      (Tuple.lt_card_le_iff_apply_le_of_monotone (j:=i) (a:=v) hs)
  rw [hset,csInf_Ici]

set_option maxHeartbeats 100000 in
theorem spaced_iff (n : ℕ) (δ L : ℝ) (x : Fin n → ℝ) :
    IsComfortablySpaced δ L x ↔ comfortablySpacedAbove n δ L x := by
  unfold IsComfortablySpaced comfortablySpacedAbove
  constructor
  · intro h i j hij hi
    let σ := Tuple.sort x
    have hs : Monotone (x ∘ σ) := Tuple.monotone_sort x
    rw [order_sorted n x σ hs] at hi
    rw [order_sorted n x σ hs,order_sorted n x σ hs]
    have hb : i.val+1<n := by rw [hij]; exact j.isLt
    have hj : (⟨i.val+1,hb⟩ : Fin n) = j := Fin.ext hij
    rw [← hj]
    exact h σ hs i hb hi
  · intro h σ hs i hi hl
    have h' := h i ⟨i.val+1,hi⟩ rfl
    rw [order_sorted n x σ hs,order_sorted n x σ hs] at h'
    exact h' hl

set_option maxHeartbeats 100000 in
theorem prob_bridge (n : ℕ) (L δ L0 : ℝ) :
    notComfortablySpacedProb n L δ L0 =
      (MeasureTheory.volume {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L0 x}).toReal / L^n := by
  unfold notComfortablySpacedProb
  have he : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ comfortablySpacedAbove n δ L0 x} =
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 L) ∧ ¬ IsComfortablySpaced δ L0 x} := by
    ext x
    exact and_congr Iff.rfl (not_congr (spaced_iff n δ L0 x).symm)
  rw [he]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3038.claim_6 ↔ Audit.A3038s6.claim_1 := by
  unfold Audit.A3038.claim_6 Audit.A3038s6.claim_1
  simp only [prob_bridge,mul_assoc]

end Sub.S3038s6
