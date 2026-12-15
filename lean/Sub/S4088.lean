import Audit.A2883
import Audit.A2883s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4088

open Audit.A2883 Audit.A2883s14
open scoped Classical
open Finset

theorem choose_bridge (n k : ℤ) : binomZ n k = intBin n k := by
  unfold binomZ intBin
  split
  · rfl
  rw [← descPochhammer_eval_eq_prod_range, Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, mul_comm,
    Int.mul_ediv_cancel _ (by exact_mod_cast Nat.factorial_ne_zero k.toNat)]

theorem alt_cast_bridge (d : ℤ) (t : ℕ) (e : d = t) : alt d = (-1 : ℤ)^t := by
  rw [e, alt, Int.coe_negOnePow_natCast]

theorem entry_bridge (k : ℤ) (i j : ℕ) : Fentry k i j = blockF k i j := by
  unfold Fentry blockF toe
  by_cases h : 0 < k
  · simp only [ite_eq_left h, choose_bridge]
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h' : i < j
  · rw [ite_eq_left h', ite_eq_left (by omega : (0 : ℤ) < j - (i : ℤ)), choose_bridge,
      alt_cast_bridge _ (j-i) (by omega)]
    congr 2
    omega
  · rw [ite_eq_right h', ite_eq_right (by omega : ¬ (0 : ℤ) < j - (i : ℤ)), choose_bridge,
      alt_cast_bridge _ (i - j + (-k).toNat) (by omega)]
    congr 2
    omega

theorem constant_diagonal (k : ℤ) (i j a b : ℕ)
    (h : (i : ℤ) - j = (a : ℤ) - b) : Fentry k i j = Fentry k a b := by
  rw [entry_bridge, entry_bridge, blockF, blockF, show (j : ℤ) - i = (b : ℤ) - a by omega]

theorem solution : Audit.A2883.claim_14 ↔ Audit.A2883s14.claim_1 := by
  constructor
  · intro h
    constructor
    · intro k hk
      refine ⟨constant_diagonal k, fun j ↦ ?_, fun i ↦ ?_⟩
      · rw [entry_bridge, choose_bridge]
        exact (h.1 k hk j).1
      · rw [entry_bridge]
        exact (h.1 k hk i).2
    · intro k hk
      refine ⟨constant_diagonal k, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [entry_bridge, choose_bridge, blockF, toe, ite_eq_right (by omega : ¬ 0 < k),
          ite_eq_right (by omega : ¬ (0 : ℤ) < (↑(0:ℕ) : ℤ) - i),
          alt_cast_bridge _ (i + (-k).toNat) (by omega)]
        simp
      · rw [entry_bridge, choose_bridge, blockF, Nat.cast_zero, sub_zero,
          toe_above _ _ hk (by omega), alt_cast_bridge _ j rfl]
  · intro h
    constructor
    · intro k hk i
      obtain ⟨_, hr,hc⟩ := h.1 k hk
      simpa only [entry_bridge, choose_bridge] using And.intro (hr i) (hc i)
    · intro k hk i
      obtain ⟨_, hc,hr⟩ := h.2 k hk
      have a := congrArg Int.natAbs (hc i)
      have b := congrArg Int.natAbs (hr i)
      simpa [entry_bridge, choose_bridge, Int.natAbs_mul, Int.natAbs_pow] using And.intro a b

end Sub.S4088
