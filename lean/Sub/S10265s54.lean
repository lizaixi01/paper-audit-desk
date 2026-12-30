import Mathlib
import Audit.A10265
import Audit.A10265s54

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s54

open Audit.A10265 Audit.A10265s54

private theorem print_derivative {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (τ s : ℝ) : deriv (fun t => printE τ s (axis a i t)) (a i) =
    -omitProd a i / (2*τ) := by
  have hj (t : ℝ) : (∏ j, axis a i t j) = t * omitProd a i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : axis a i t i = t := by simp [axis]
    rw [he]
    exact congrArg (fun z => t * z) (Finset.prod_congr rfl
      (fun j hj => if_neg (Finset.mem_erase.mp hj).1))
  have h (t) : printE τ s (axis a i t) = (s - t * omitProd a i)/(2*τ) := by
    unfold printE
    rw [hj]
  rw [funext h]
  simpa only [one_mul] using
    (((hasDerivAt_id' (a i)).mul_const (omitProd a i)).const_sub s).div_const (2*τ) |>.deriv

private theorem reference_of {L : ℕ} (a : Fin (L-1) → ℝ)
    (i : Fin (L-1)) (l s : ℝ) : (fun x : ℝ =>
      energy L l s (fun j => if j=i then x else a j)) =
      (fun x : ℝ => printE (tau l) s (axis a i x)) := by
  funext x
  unfold energy printE axis
  ring

private theorem scalar_form (h : Audit.A10265.claim_54) (τ s x p : ℝ)
    (ht : 0 < τ) (hs : 0 ≤ s) :
    -p / (2 * τ) = -(1/τ) * (s - x*p) * p := by
  have step (r t : ℝ) (hr : 0 < r) :
      -p / (2*τ) = -(1/τ) * (r - t*p) * p := by
    let a : Fin 2 → ℝ := ![t,p]
    have hh := h 2 a τ r le_rfl ht hr 0
    rw [print_derivative,Fin.prod_univ_two] at hh
    have cut : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hp : omitProd a 0 = p := by rw [omitProd,cut,Finset.prod_singleton]; rfl
    rw [hp] at hh
    exact hh
  rcases hs.eq_or_lt with h0 | hp
  · by_cases he : p = 0
    · simp [he]
    have change_param : (1 : ℝ) - (x + 1/p)*p = s - x*p := by
      rw [← h0,add_mul,one_div,inv_mul_cancel₀ he]
      ring
    rw [← change_param]
    exact step 1 (x+1/p) one_pos
  · exact step s x hp

theorem solution : Audit.A10265.claim_54 ↔ Audit.A10265s54.claim_1 := by
  constructor
  · intro h L _ l hl s hs a i
    rw [reference_of,print_derivative,← Finset.mul_prod_erase _ a (Finset.mem_univ i)]
    exact scalar_form h _ _ _ _ (one_div_pos.mpr hl) hs
  · intro h n a τ s hn ht hs i
    have h1 := h (n+1) (by omega) (1/τ) (one_div_pos.mpr ht) s hs.le a i
    rw [reference_of] at h1
    have ht' : tau (1/τ) = τ := by simp [tau]
    rw [ht'] at h1
    exact h1

end Sub.S10265s54
