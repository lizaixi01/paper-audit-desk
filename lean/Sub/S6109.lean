import Mathlib
import Audit.A5831
import Audit.A5831s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6109

-- A5831.claim_2 与 A5831s2.claim_1 的等价证明。
-- 桥接：第二版的 fullType（partition.parts，含不动点 1-循环）与 cycleType 在
-- 偶长度循环个数上一致。

theorem a5831_evenCount {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831s2.evenCycleCount w = (w.cycleType.filter Even).card := by
  unfold Audit.A5831s2.evenCycleCount Audit.A5831s2.fullType
  rw [Equiv.Perm.parts_partition]
  have hrep0 : ∀ k : ℕ, (Multiset.replicate k (1 : ℕ)).filter
      (fun j : ℕ => j % 2 = 0) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.filter_cons]
      simp [ih]
  have hrep := hrep0 (Fintype.card (Fin n) - w.support.card)
  rw [Multiset.filter_add, Multiset.card_add, hrep, Multiset.card_zero, add_zero]
  have hc : w.cycleType.filter (fun k : ℕ => k % 2 = 0) = w.cycleType.filter Even := by
    apply Multiset.filter_congr
    intro k _
    exact Nat.even_iff.symm
  rw [hc]

theorem solution : Audit.A5831.claim_2 ↔ Audit.A5831s2.claim_1 := by
  unfold Audit.A5831.claim_2 Audit.A5831s2.claim_1
  constructor
  · intro h n hn w hw
    have h1 := h n hn w hw
    rw [a5831_evenCount w]
    exact Nat.even_iff.mp h1
  · intro h n hn w hw
    have h1 := h n hn w hw
    rw [a5831_evenCount w] at h1
    exact Nat.even_iff.mpr h1

end Sub.S6109
