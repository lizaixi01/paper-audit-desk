import Mathlib
import Audit.A9266
import Audit.A9266s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9426

open scoped Classical

-- 引理 A：listsOfLen q m 的成员恰为长度 = m 的列表。
lemma listsOfLen_mem (q m : ℕ) (u : List (Fin q)) :
    u ∈ Audit.A9266.listsOfLen q m ↔ u.length = m := by
  induction m generalizing u with
  | zero =>
      simp [Audit.A9266.listsOfLen]
  | succ m ih =>
      constructor
      · intro hu
        simp only [Audit.A9266.listsOfLen, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image] at hu
        rcases hu with ⟨a, ⟨l, hl, rfl⟩⟩
        have : l.length = m := (ih l).mp hl
        simp [this]
      · intro hu
        rcases u with _ | ⟨a, l⟩
        · simp at hu
        · simp only [List.length_cons] at hu
          have hl : l.length = m := by omega
          simp only [Audit.A9266.listsOfLen, Finset.mem_biUnion, Finset.mem_univ,
            true_and, Finset.mem_image]
          exact ⟨a, l, (ih l).mpr hl, rfl⟩

-- 引理 B：s ≤ w.length 时，两版删除集相等。
lemma delSet_eq (q s : ℕ) (w : List (Fin q)) (hs : s ≤ w.length) :
    Audit.A9266.exactDelSet s w = Audit.A9266s1.Del9266 q s w := by
  unfold Audit.A9266.exactDelSet Audit.A9266s1.Del9266 Audit.A9266s1.SubseqOfLen
  rw [if_pos hs]
  unfold Audit.A9266.delS
  apply Finset.ext
  intro u
  simp only [Finset.mem_filter]
  rw [listsOfLen_mem]
  simp only [List.mem_sublists, List.mem_toFinset]
  tauto

-- 引理 D：w.length ≤ s 时，第二版删除集 = {[]}（card = 1）。
lemma del9266_card_one (q s : ℕ) (w : List (Fin q)) (hs : w.length ≤ s) :
    (Audit.A9266s1.Del9266 q s w).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨[], ?_, ?_⟩
  · unfold Audit.A9266s1.Del9266 Audit.A9266s1.SubseqOfLen
    have hsub : w.length - s = 0 := Nat.sub_eq_zero_of_le hs
    simp [hsub]
  · intro u hu
    unfold Audit.A9266s1.Del9266 Audit.A9266s1.SubseqOfLen at hu
    have hsub : w.length - s = 0 := Nat.sub_eq_zero_of_le hs
    simp [hsub] at hu
    exact hu.2

-- 对固定 (q,s,x,y,σ)，两版不等式命题等价。
lemma ineq_iff (q s : ℕ) (x y : List (Fin q)) (σ : Fin q) :
    ((Audit.A9266.exactDelSet s (x ++ y)).card ≤
        (Audit.A9266.exactDelSet s (x ++ [σ] ++ y)).card) ↔
    ((Audit.A9266s1.Del9266 q s (x ++ y)).card ≤
        (Audit.A9266s1.Del9266 q s (x ++ [σ] ++ y)).card) := by
  have hlen : (x ++ [σ] ++ y).length = (x ++ y).length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases hs : s ≤ (x ++ y).length
  · -- 情况1：s ≤ |xy|，两版删除集全相等
    have hs' : s ≤ (x ++ [σ] ++ y).length := by omega
    rw [delSet_eq q s (x ++ y) hs, delSet_eq q s (x ++ [σ] ++ y) hs']
  · -- s > |xy|，即 |xy| < s ≤ |xσy| 或 |xσy| < s
    have hgt : (x ++ y).length < s := Nat.lt_of_not_ge hs
    have hleft2 : (Audit.A9266s1.Del9266 q s (x ++ y)).card = 1 :=
      del9266_card_one q s (x ++ y) (Nat.le_of_lt hgt)
    constructor
    · -- 原版 ⇒ 第二版：第二版两边 card 都是 1
      intro _
      have hright2 : (Audit.A9266s1.Del9266 q s (x ++ [σ] ++ y)).card = 1 := by
        apply del9266_card_one
        omega
      rw [hleft2, hright2]
    · -- 第二版 ⇒ 原版：s > |xy| 时原版左边 = ∅，card 0 ≤ 右边
      intro _
      have hleft_orig : Audit.A9266.exactDelSet s (x ++ y) = ∅ := by
        unfold Audit.A9266.exactDelSet
        rw [if_neg hs]
      rw [hleft_orig, Finset.card_empty]
      exact Nat.zero_le _

theorem solution : Audit.A9266.claim_1 ↔ Audit.A9266s1.claim_1 := by
  constructor
  · intro H q s x y σ
    exact (ineq_iff q s x y σ).mp (H q s x y σ)
  · intro H q s x y σ
    exact (ineq_iff q s x y σ).mpr (H q s x y σ)

end Sub.S9426
