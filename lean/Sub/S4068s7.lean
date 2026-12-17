import Mathlib
import Audit.A4068
import Audit.A4068s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4068s7

set_option maxHeartbeats 100000 in
private theorem binomial_agrees (x : ℝ) (n : ℕ) :
    Audit.A4068.rcX x n = Audit.A4068s7.realChoose x n := by
  have h : (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
    rw [← Polynomial.aeval_eq_smeval, ← descPochhammer_map (algebraMap ℤ ℝ),
      Polynomial.eval_map, Polynomial.aeval_def]
  unfold Audit.A4068.rcX Audit.A4068s7.realChoose
  rw [Ring.choose_eq_smul, h, descPochhammer_eval_eq_prod_range,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem cross_agrees (F G : Finset (Finset ℕ)) :
    Audit.A4068.crossX F G ↔ Audit.A4068s7.isCrossIntersecting F G :=
  ⟨fun h A hA B hB => Finset.not_disjoint_iff_nonempty_inter.mp (h A hA B hB),
   fun h A hA B hB => Finset.not_disjoint_iff_nonempty_inter.mpr (h A hA B hB)⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4068.claim_7 ↔ Audit.A4068s7.claim_1 := by
  unfold Audit.A4068.claim_7 Audit.A4068s7.claim_1 Audit.A4068.realSumX
  constructor
  · intro first n a b hab han F G hF hG hFG α hα hlow hhigh
    rw [← binomial_agrees] at hlow
    rw [← binomial_agrees, ← binomial_agrees]
    exact first n a b hab han F G hF hG ((cross_agrees F G).mpr hFG)
      α hα hlow (Nat.cast_le.mp hhigh)
  · intro second n a b hab han F G hF hG hFG α hα hlow hhigh
    rw [binomial_agrees] at hlow
    rw [binomial_agrees, binomial_agrees]
    exact second n a b hab han F G hF hG ((cross_agrees F G).mp hFG)
      α hα hlow (Nat.cast_le.mpr hhigh)

end Sub.S4068s7
