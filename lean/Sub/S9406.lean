import Mathlib
import Audit.A9240
import Audit.A9240s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9406

open scoped Classical

-- 两版对 Lemma 2.2 的形式化：解计数用不同的枚举方式，但计的是同一个集合。
-- 原版 Audit.A9240.solutionCount：在 Fin k → Fin (n+1) 上直接 filter 计数。
-- 第二版 Audit.A9240s1.Sol2：先 image 到 Fin k → ℕ，再 filter 计数。
-- image 的函数 t ↦ (fun i => (t i).val) 是单射，故两者 card 相同。

-- 枚举函数单射
lemma enum_injective (k n : ℕ) :
    Function.Injective (fun t : Fin k → Fin (n + 1) => fun i : Fin k => (t i).val) := by
  intro t1 t2 h
  funext i
  apply Fin.ext
  exact congrFun h i

-- 两个计数函数相等
lemma count_eq (n k d : ℕ) :
    Audit.A9240.solutionCount n k d = (Audit.A9240s1.Sol2 n k d).card := by
  unfold Audit.A9240.solutionCount Audit.A9240s1.Sol2
  -- 设 f = 取值映射，P = 原谓词（在 Fin(n+1) 上），Q = 映射后谓词（在 ℕ 上）
  let f : (Fin k → Fin (n + 1)) → (Fin k → ℕ) := fun t i => (t i).val
  let P : (Fin k → Fin (n + 1)) → Prop := fun t => (∑ i, (t i).val) = n ∧ ∀ i, d ≤ (t i).val
  let Q : (Fin k → ℕ) → Prop := fun t => (∑ i, t i) = n ∧ ∀ i, d ≤ t i
  have hPQ : ∀ t, Q (f t) ↔ P t := by
    intro t
    simp [P, Q, f]
  -- 关键集合恒等式：(univ.image f).filter Q = (univ.filter P).image f
  have hset : (Finset.univ.image f).filter Q = (Finset.univ.filter P).image f := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, hfst⟩, hQt⟩
      exact ⟨s, (hPQ s).mp (by simpa [hfst] using hQt), hfst⟩
    · rintro ⟨s, hPs, hfst⟩
      exact ⟨⟨s, hfst⟩, by simpa [hfst] using (hPQ s).mpr hPs⟩
  rw [hset]
  -- ((univ.filter P).image f).card = (univ.filter P).card（f 单射）
  exact (Finset.card_image_of_injective _ (enum_injective k n)).symm

theorem solution : Audit.A9240.claim_1 ↔ Audit.A9240s1.claim_1 := by
  constructor
  · intro H n k d hkn hdk
    rw [← count_eq]
    exact H n k d hkn hdk
  · intro H n k d hkn hdk
    rw [count_eq]
    exact H n k d hkn hdk

end Sub.S9406
