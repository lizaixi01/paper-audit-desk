import Mathlib
import Audit.A4030
import Audit.A4030s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s53

private theorem adjacent_index (n : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    (∀ j, j + 2 ≤ n → P j (j + 1) (j + 2)) ↔
      (∀ i, 0 < i → i < n → P (i - 1) i (i + 1)) := by
  constructor
  · intro h i hi hn
    have hm : i - 1 + 1 = i := Nat.sub_add_cancel hi
    have hs : i - 1 + 2 = i + 1 :=
      (Nat.add_assoc (i - 1) 1 1).symm.trans (congrArg (fun v => v + 1) hm)
    have h' := h (i - 1) (hs.symm ▸ Nat.succ_le_of_lt hn)
    rw [hs, hm] at h'
    exact h'
  · intro h j hj
    have h' := h (j + 1) (Nat.zero_lt_succ _) (Nat.lt_of_succ_le hj)
    rw [Nat.add_sub_cancel] at h'
    exact h'

private theorem logarithms_agree (n : ℕ) (f : ℕ → ℝ) (hp : ∀ i, i ≤ n → 0 < f i) :
    (∀ j, j + 2 ≤ n → (Real.log (f j) + Real.log (f (j + 2))) / 2 ≤ Real.log (f (j + 1))) ↔
      Audit.A4030.logConcS n f := by
  unfold Audit.A4030.logConcS
  refine forall_congr' (fun j => imp_congr_right (fun hj => ?_))
  have h0 := hp j ((Nat.le_add_right j 2).trans hj)
  have h1 := hp (j + 1) ((Nat.le_succ (j + 1)).trans hj)
  have h2 := hp (j + 2) hj
  rw [div_le_iff₀ (two_pos : (0 : ℝ) < 2), mul_comm (Real.log (f (j + 1))) 2, two_mul,
      ← Real.log_mul h0.ne' h2.ne', ← Real.log_mul h1.ne' h1.ne']
  exact Real.log_le_log_iff (mul_pos h0 h2) (mul_pos h1 h1)

private theorem products_agree (n : ℕ) (f : ℕ → ℝ) :
    Audit.A4030.logConcS n f ↔ ∀ i, 0 < i → i < n → f (i - 1) * f (i + 1) ≤ (f i) ^ 2 := by
  unfold Audit.A4030.logConcS
  exact (adjacent_index n (fun a b c => f a * f c ≤ f b * f b)).trans
    (forall_congr' (fun i => imp_congr_right (fun _ => imp_congr_right (fun _ => by rw [pow_two]))))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4030.claim_53 ↔ Audit.A4030s53.claim_1 := by
  unfold Audit.A4030.claim_53 Audit.A4030s53.claim_1
  constructor
  · intro first n f hp hlog
    have h := first n f hp
    have hc := h.1.mp ((adjacent_index n (fun a b c => (Real.log (f a) + Real.log (f c)) / 2 ≤ Real.log (f b))).mpr hlog)
    exact ⟨(products_agree n f).mp hc, h.2 hc⟩
  · intro second n f hp
    refine ⟨logarithms_agree n f hp,fun hc => ?_⟩
    have hlog := (logarithms_agree n f hp).mpr hc
    exact (second n f hp
      ((adjacent_index n (fun a b c => (Real.log (f a) + Real.log (f c)) / 2 ≤ Real.log (f b))).mp hlog)).2

end Sub.S4030s53
