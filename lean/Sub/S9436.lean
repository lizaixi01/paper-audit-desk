import Mathlib
import Audit.A9264
import Audit.A9264s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9436

open scoped Classical

-- 引理 A：RunCount 等于原版 runs。
lemma runCount_eq_runs (q : ℕ) (x : List (Fin q)) :
    Audit.A9264s1.RunCount q x = Audit.A9264.runs x := by
  induction x with
  | nil => rfl
  | cons a l ih =>
      cases l with
      | nil => simp [Audit.A9264s1.RunCount, Audit.A9264.runs]
      | cons b t =>
          simp only [Audit.A9264s1.RunCount, Audit.A9264.runs]
          have hih := ih
          simp only [List.zip_cons_cons]
          simp [Audit.A9264s1.RunCount] at hih
          by_cases hab : a = b
          · subst b
            simpa using hih
          · simp [hab] at hih ⊢
            omega

-- 引理 B：OneInsert 蕴含 ins1。
lemma oneInsert_to_ins1 (q : ℕ) (x y : List (Fin q)) (h : Audit.A9264s1.OneInsert q x y) :
    Audit.A9264.ins1 x y := by
  rcases h with ⟨i, hi⟩
  constructor
  · rw [← hi]
    exact List.eraseIdx_sublist y i.val
  · rw [← hi]
    have hpos : 0 < y.length := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    simp [List.length_eraseIdx, hpos]
    omega

-- 引理 C：子列且长度差 1 ⟹ 存在删除位置。
lemma sublist_len1_exists (q : ℕ) :
    ∀ (y : List (Fin q)) (x : List (Fin q)), List.Sublist x y → (y.length = x.length + 1) →
      ∃ i : Fin y.length, y.eraseIdx i = x := by
  intro y
  induction y with
  | nil =>
      intro x hsub hlen
      simp at hlen
  | cons a l ih =>
      intro x hsub hlen
      cases hsub
      · rename_i hsub'
        simp only [List.length_cons] at hlen
        have hxeq : x = l := List.Sublist.eq_of_length hsub' (by omega)
        subst x
        exact ⟨⟨0, by simp [hlen]⟩, by simp⟩
      · rename_i x' hsub'
        simp only [List.length_cons] at hlen
        rcases ih x' hsub' (by omega) with ⟨i, hi⟩
        refine ⟨⟨i.val + 1, by simp [hlen]; omega⟩, ?_⟩
        simp [hi]

-- 引理 D：ins1 蕴含 OneInsert。
lemma ins1_to_oneInsert (q : ℕ) (x y : List (Fin q)) (h : Audit.A9264.ins1 x y) :
    Audit.A9264s1.OneInsert q x y := by
  rcases h with ⟨hsub, hlen⟩
  exact sublist_len1_exists q y x hsub hlen

theorem solution : Audit.A9264.claim_1 ↔ Audit.A9264s1.claim_1 := by
  constructor
  · intro H q n x y hxlen hone
    -- 目标：RunCount x ≤ RunCount y，改两边为 runs
    rw [runCount_eq_runs q x, runCount_eq_runs q y]
    exact H q n x y (oneInsert_to_ins1 q x y hone)
  · intro H q n x y hins
    -- 第二版 claim 对所有 n 成立，取 n = x.length 即可
    rw [← runCount_eq_runs q x, ← runCount_eq_runs q y]
    exact H q x.length x y rfl (ins1_to_oneInsert q x y hins)

end Sub.S9436
