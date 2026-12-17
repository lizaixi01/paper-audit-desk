import Mathlib
import Audit.A5831
import Audit.A5831s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6133

-- A5831.claim_6 与 A5831s6.claim_1 的等价证明。
-- 桥接：偶长度循环个数（fullType vs cycleType）、Even 与 %2、Nat.card 与 Finset.card。

theorem a5831_evenCount6 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831s6.evenCycleCount w = (w.cycleType.filter Even).card := by
  unfold Audit.A5831s6.evenCycleCount Audit.A5831s6.fullType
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

theorem a5831_inEE_iff6 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831s6.inEE w ↔ Even (w.cycleType.filter Even).card := by
  unfold Audit.A5831s6.inEE
  rw [a5831_evenCount6 w]
  exact Nat.even_iff.symm

theorem a5831_card_subtype6 {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    Nat.card {σ : Equiv.Perm (Fin n) // P σ} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem a5831_luoE_eq6 (n : ℕ) :
    Audit.A5831.luoE n = Nat.card {w : Equiv.Perm (Fin n) // Audit.A5831s6.inEE w} := by
  classical
  unfold Audit.A5831.luoE
  rw [a5831_card_subtype6 (fun w => Audit.A5831s6.inEE w)]
  apply congrArg Finset.card
  apply Finset.filter_congr (s := Finset.univ)
  intro w _
  unfold Audit.A5831.luoEE
  exact (a5831_inEE_iff6 w).symm

theorem solution : Audit.A5831.claim_6 ↔ Audit.A5831s6.claim_1 := by
  unfold Audit.A5831.claim_6 Audit.A5831s6.claim_1
  constructor
  · intro h n hn
    have h1 := h n hn
    rw [a5831_luoE_eq6 (2 * n + 1), a5831_luoE_eq6 (2 * n)] at h1
    unfold Audit.A5831s6.eeCount
    exact h1
  · intro h n hn
    have h1 := h n hn
    rw [a5831_luoE_eq6 (2 * n + 1), a5831_luoE_eq6 (2 * n)]
    unfold Audit.A5831s6.eeCount at h1
    exact h1

end Sub.S6133
