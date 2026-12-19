import Audit.A1990

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7495

theorem solution : Audit.A1990.claim_1 := by
  have prod_lb : ∀ xs : List ℝ, (∀ z ∈ xs, 2 ≤ z) → 1 ≤ xs.prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro h
      have hy := h y (by simp)
      have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      rw [List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (by linarith) ht
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have hs : ∀ z ∈ xs, 2 ≤ z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hsum := ih hs
    rw [List.sum_cons, List.prod_cons]
    cases xs with
    | nil => simp
    | cons y ys =>
      have hy := hs y (by simp)
      have ht := prod_lb ys (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      have hp : 2 ≤ (y :: ys).prod := by
        rw [List.prod_cons]
        exact hy.trans (le_mul_of_one_le_right (by linarith) ht)
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hp)]

end Sub.S7495
