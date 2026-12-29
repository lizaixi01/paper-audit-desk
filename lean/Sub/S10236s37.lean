import Mathlib
import Audit.A10236
import Audit.A10236s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s37

open Audit.A10236 Audit.A10236s37

private theorem split37 {n : ℕ} (x y : Col n) (s : ℝ) :
    cross (fun i => x i / s) y = cross x y / s := by
  simp only [cross,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem solution : Audit.A10236.claim_37 ↔ Audit.A10236s37.claim_1 := by
  classical
  constructor
  · intro h n p X y hn hp hy ha hb sd j
    let x := fun i => X i j
    have positive : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have z : (∑ i, centeredFeature n x i) = 0 := by
      simp [centeredFeature,Finset.sum_sub_distrib,featureMean,mul_div_cancel₀ _ positive]
    obtain ⟨eqSum,eqMean⟩ := h n _ y _ (sd j) z hy ha hb
    exact ⟨eqSum,eqSum.symm.trans eqMean⟩
  · intro h n x y s hs hx hy A B ha hb a b
    by_cases van : ∀ i, x i = 0
    · simp [cross,a,b,van]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ha
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hb
    have different : i ≠ k := by
      intro he
      have q := (Finset.mem_filter.mp hi).2
      have r := (Finset.mem_filter.mp hk).2
      rw [he] at q
      linarith
    have hn : 2 ≤ n := by omega
    have centered : centeredFeature n x = x := by
      funext l
      simp [centeredFeature,featureMean,hx]
    have pos : 0 < sampleSD n x := by
      unfold sampleSD
      rw [centered]
      apply Real.sqrt_pos.mpr
      refine div_pos ?_ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega)))
      push Not at van
      obtain ⟨l,hl⟩ := van
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨l,Finset.mem_univ _,sq_pos_of_ne_zero hl⟩
    obtain ⟨q,r⟩ := h n 1 (fun l _ => x l) y hn one_pos hy ha hb (fun _ => pos) 0
    have q' := q.trans r
    change cross (fun i => centeredFeature n x i / sampleSD n x) y =
       (∑ i ∈ A, centeredFeature n x i / sampleSD n x) - ∑ i ∈ B, centeredFeature n x i / sampleSD n x at q
    change cross (fun i => centeredFeature n x i / sampleSD n x) y =
       ((A.card:ℝ)*((∑ i ∈ A,centeredFeature n x i)/A.card) -
        B.card*((∑ i ∈ B,centeredFeature n x i)/B.card))/sampleSD n x at q'
    rw [centered,split37,← Finset.sum_div,← Finset.sum_div,← sub_div] at q
    rw [centered,split37] at q'
    have cancel (u v : ℝ) (e : u / sampleSD n x = v / sampleSD n x) : u = v :=
      by simpa only [div_mul_cancel₀ _ pos.ne'] using congrArg (· * sampleSD n x) e
    rw [split37,← Finset.sum_div,← Finset.sum_div,← sub_div]
    exact ⟨congrArg (· / s) (cancel _ _ q),congrArg (· / s) (cancel _ _ q')⟩

end Sub.S10236s37
