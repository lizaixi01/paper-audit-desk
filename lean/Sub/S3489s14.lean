import Mathlib
import Audit.A3489
import Audit.A3489s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s14

open Finset

private theorem correlation_agrees (s : Fin 12 → Bool) (t : ℕ → ℤ)
    (h : ∀ i : Fin 12, Audit.A3489.spinVal (s i) = t (i.val + 1)) :
    Audit.A3489.corr s 3 = Audit.A3489s14.corrC 12 t 3 := by
  unfold Audit.A3489.corr Audit.A3489s14.corrC
  apply Finset.sum_bij (fun (i : Fin 9) _ => i.val + 1)
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i.val),Nat.succ_le_of_lt i.isLt⟩
  · intro a _ b _ he
    exact Fin.ext (Nat.add_right_cancel he)
  · intro n hn
    have hb := Finset.mem_Icc.mp hn
    have hlt : n - 1 < 9 := (Nat.sub_lt hb.1 Nat.one_pos).trans_le hb.2
    exact ⟨⟨n - 1,hlt⟩,Finset.mem_univ _,Nat.sub_add_cancel hb.1⟩
  · intro i _
    have hi : i.val < 12 := i.isLt.trans_le (Nat.le_add_right 9 3)
    have hj : i.val + 3 < 12 := Nat.add_lt_add_right i.isLt 3
    rw [h ⟨i.val,hi⟩, h ⟨i.val+3,hj⟩]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3489.claim_14 ↔ Audit.A3489s14.claim_1 := by
  unfold Audit.A3489.claim_14 Audit.A3489s14.claim_1
  constructor
  · intro first t hSign
    let s (i : Fin 12) : Bool := if t (i.val + 1) = 1 then true else false
    have h (i : Fin 12) : Audit.A3489.spinVal (s i) = t (i.val + 1) := by
      have hx := hSign (i.val + 1)
        (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i.val),Nat.succ_le_of_lt i.isLt⟩)
      unfold s
      rcases hx with hx | hx
      · rw [if_pos hx, hx]
        rfl
      · have hn : t (i.val + 1) ≠ 1 := by
          rw [hx]
          exact neg_ne_self.mpr one_ne_zero
        rw [if_neg hn, hx]
        rfl
    have hConclusion := first s
    dsimp only at hConclusion
    rw [correlation_agrees s t h, h 0, h 1, h 2, h 3, h 4, h 5,
      h 6, h 7, h 8, h 9, h 10, h 11] at hConclusion
    exact hConclusion
  · intro second s
    let t (n : ℕ) : ℤ := if hN : n-1 < 12 then Audit.A3489.spinVal (s ⟨n-1,hN⟩) else 1
    have h (i : Fin 12) : Audit.A3489.spinVal (s i) = t (i.val + 1) := by
      unfold t
      rw [Nat.add_sub_cancel, dif_pos i.isLt]
    have hSign : Audit.A3489s14.spinSeq 12 t := by
      intro n hn
      have hb := Finset.mem_Icc.mp hn
      have hN : n-1 < 12 := (Nat.sub_lt hb.1 Nat.one_pos).trans_le hb.2
      unfold t
      rw [dif_pos hN]
      cases s ⟨n-1,hN⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    dsimp only
    rw [correlation_agrees s t h, h 0, h 1, h 2, h 3, h 4, h 5,
      h 6, h 7, h 8, h 9, h 10, h 11]
    exact second t hSign

end Sub.S3489s14
