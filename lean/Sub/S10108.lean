import Audit.A10056
import Audit.A10056s2
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10108

open Audit.A10056 Audit.A10056s2

lemma kr_one (q m t : ℕ) :
    ((krawtchouk q t 1 m : ℚ) =
        ((q : ℚ) - 1) ^ (t : ℤ) * (intChoose (m - 1) (t : ℤ) : ℚ) -
        ((q : ℚ) - 1) ^ ((t : ℤ) - 1) * (intChoose (m - 1) ((t : ℤ) - 1) : ℚ)) ↔
    (kr q m t 1 = ((q:ℤ)-1)^t * ((m-1).choose t : ℤ) -
      (if t = 0 then 0 else ((q:ℤ)-1)^(t-1) * ((m-1).choose (t-1) : ℤ))) := by
  change ((kr q m t 1 : ℚ) = _) ↔ _
  cases t with
  | zero =>
    simp [intChoose, kr]
  | succ t =>
    simp only [intChoose, Nat.cast_succ, add_sub_cancel_right,
      ite_eq_right (show ¬(t:ℤ) + 1 < 0 by omega), ite_eq_right (show ¬ (t:ℤ) < 0 by omega),
      show (t:ℤ).toNat = t by omega, show ((t:ℤ)+1).toNat = t+1 by omega,
      ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    rw [show (t:ℤ)+1 = ((t+1:ℕ):ℤ) by omega, zpow_natCast, zpow_natCast]
    norm_cast

theorem solution : Audit.A10056.claim_2 ↔ Audit.A10056s2.claim_1 := by
  constructor
  · intro h q m hq hm
    obtain ⟨a,b,c,d,e⟩ := h q m hq hm
    exact ⟨a,fun t => (kr_one q m t).mp (b t),c,d,e⟩
  · intro h q m hq hm
    obtain ⟨a,b,c,d,e⟩ := h q m hq hm
    exact ⟨a,fun t => (kr_one q m t).mpr (b t),c,d,e⟩

end Sub.S10108
