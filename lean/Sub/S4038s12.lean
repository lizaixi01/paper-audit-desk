import Mathlib
import Audit.A4038
import Audit.A4038s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4038s12

open Audit.A4038
open Audit.A4038s12

private theorem readSign (x : ℝ) : lrSign x = larsSign x := by
  unfold lrSign larsSign
  rcases lt_trichotomy x 0 with h|h|h
  · rw [if_neg (not_lt.mpr h.le),if_pos h,if_pos h]
  · subst x
    simp only [lt_irrefl,ite_false,ite_true]
  · rw [if_pos h,if_neg (not_lt.mpr h.le),if_neg h.ne']

private theorem readFit {n m : ℕ} (X : LX n m) (b : LV m) :
    lrFit X b = larsFit (fun i j => X j i) b := by
  funext i
  unfold lrFit larsFit
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem readLoss {n m : ℕ} (X : LX n m) (y : LV n) (b : LV m) :
    lrLoss y (lrFit X b) = larsError (fun i j => X j i) y b := by
  unfold lrLoss lrSq lrDot larsError
  rw [← readFit X b]
  simp only [Pi.sub_apply,pow_two]

private theorem readCorr {n m : ℕ} (X : LX n m) (y : LV n) (b : LV m) :
    lrC X y (lrFit X b) = larsCorr (fun i j => X j i) y b := by
  funext j
  unfold lrC lrDot larsCorr
  rw [← readFit X b]
  rfl

private theorem fitSub {n m : ℕ} (X : LX n m) (b c : LV m) :
    lrFit X (b-c) = lrFit X b - lrFit X c := by
  funext i
  simp only [lrFit,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

private theorem fitZero {n m : ℕ} (X : LX n m) : lrFit X 0 = 0 := by
  funext i
  simp only [lrFit,Pi.zero_apply,zero_mul,Finset.sum_const_zero]

private theorem readDesign {n m : ℕ} (X : LX n m) :
    lrDesign X ↔ (∀ j, (∑ i, X j i) = 0 ∧ (∑ i, (X j i)^2) = 1) ∧
      Function.Injective (larsFit (fun i j => X j i)) := by
  constructor
  · rintro ⟨hc,hk⟩
    refine ⟨fun j => ?_,?_⟩
    · simpa only [lrCentered,lrSq,lrDot,pow_two] using hc j
    · intro b c hbc
      have hf : lrFit X (b-c) = 0 := by
        rw [fitSub,readFit,readFit,hbc,sub_self]
      exact sub_eq_zero.mp (hk _ hf)
  · rintro ⟨hc,hi⟩
    refine ⟨fun j => ?_,?_⟩
    · simpa only [lrCentered,lrSq,lrDot,pow_two] using hc j
    · intro b hb
      apply hi
      rw [← readFit X b,← readFit X 0,fitZero,hb]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4038.claim_12 ↔ Audit.A4038s12.claim_1 := by
  unfold Audit.A4038.claim_12 Audit.A4038s12.claim_1
  constructor
  · intro h n m X y t b C hy hd hi hf ho hmax hEq
    let Y : LX n m := fun j i => X i j
    have d : lrDesign Y := (readDesign Y).mpr ⟨hd,hi⟩
    have o : lrLasso Y y t b := by
      refine ⟨hf,fun z hz => ?_⟩
      rw [readLoss,readLoss]
      exact ho z hz
    have hm : lrMax (lrC Y y (lrFit Y b)) C := by
      rw [readCorr]
      exact ⟨hmax,hEq⟩
    obtain ⟨h1,h2⟩ := h n m Y y b t C d hy o hm
    rw [readCorr] at h1 h2
    intro j hj
    exact ⟨by simpa only [readSign] using h1 j hj, by simpa only [readSign] using h2 j hj⟩
  · intro h n m X y b t C hd hy ho hm
    obtain ⟨hn,hi⟩ := (readDesign X).mp hd
    have ho' : ∀ z, larsNorm z ≤ t → larsError (fun i j => X j i) y b ≤ larsError (fun i j => X j i) y z := by
      intro z hz
      rw [← readLoss,← readLoss]
      exact ho.2 z hz
    obtain ⟨hm1,hm2⟩ := hm
    rw [readCorr] at hm1 hm2
    have H := h n m (fun i j => X j i) y t b C hy hn hi ho.1 ho' hm1 hm2
    rw [readCorr]
    exact ⟨fun j hj => by simpa only [readSign] using (H j hj).1,
      fun j hj => by simpa only [readSign] using (H j hj).2⟩

end Sub.S4038s12
