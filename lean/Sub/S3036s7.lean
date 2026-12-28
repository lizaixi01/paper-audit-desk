import Mathlib
import Audit.A3036
import Audit.A3036s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s7

theorem solution : Audit.A3036.claim_7 ↔ Audit.A3036s7.claim_1 := by
  constructor
  · intro h α G hg f a b n hn hf
    let g : ℕ → ℝ := fun t => Nat.rec (motive := fun _ => ℝ) (f 0)
      (fun i y => 6 * y - 2 * (3 : ℝ)^i * a * b + (5 * (3 : ℝ)^(2*i) + 3^i) * b^2) t
    have hg' : ∀ i, g (i+1) = 6 * g i - 2 * (3 : ℝ)^i * a * b +
        (5 * (3 : ℝ)^(2*i) + 3^i) * b^2 := by intro i; rfl
    have agree : ∀ i, i ≤ n → f i = g i := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [hf (i+1) (by omega) hi, hg' i, show i+1-1 = i by omega,
          show 2*(i+1)-2 = 2*i by omega, ih (by omega)]
    have z := h g a b hg' (n-1)
    rw [show n-1+1=n by omega, show 2*(n-1)+1=2*n-1 by omega, ← agree n le_rfl, ← agree 0 (by omega)] at z
    exact z
  · intro h f a b hf k
    have z := h (SimpleGraph.completeGraph Unit) SimpleGraph.connected_top f a b (k+1) (by omega)
      (by
        intro m hm hmk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [show 2*(j+1)-2=2*j by omega]
        exact hf j)
    rw [show 2*(k+1)-1 = 2*k+1 by omega] at z
    exact z

end Sub.S3036s7
