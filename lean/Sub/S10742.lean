import Audit.A10219
import Audit.A10219s37
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10742

open Audit.A10219 Audit.A10219s37
variable {n : ℕ}

private theorem entry_change (a b : Fin n) (σ : Equiv.Perm (Fin n))
    (ha : (σ a).val = 0) (hb : (σ b).val = 1) (s t : ℝ) (i j : Fin n) :
    cornerRankTwo a b s t i j = exampleMatrix n s t (σ i) (σ j) := by
  have ea (u : Fin n) : (σ u).val = 0 ↔ u = a :=
    ⟨fun h => σ.injective (Fin.ext (h.trans ha.symm)), by rintro rfl; exact ha⟩
  have eb (u : Fin n) : (σ u).val = 1 ↔ u = b :=
    ⟨fun h => σ.injective (Fin.ext (h.trans hb.symm)), by rintro rfl; exact hb⟩
  simp only [exampleMatrix,u1,u2,e1,e2,ea,eb,cornerRankTwo,Matrix.of_apply,mul_assoc]

private theorem get_support (H : Audit.A10219s37.claim_1)
    (a b : Fin n) (hab : a ≠ b) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (i j : Fin n)
    (h : (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) : cornerRankTwo a b s t i j = 0 := by
  have hn : 2 ≤ n := by omega
  let o : Fin n := ⟨0, by omega⟩
  let p : Fin n := ⟨1, by omega⟩
  let τ := Equiv.swap a o
  have ha : τ a = o := Equiv.swap_apply_left _ _
  have hbo : o ≠ τ b := fun e => hab (τ.injective (ha.trans e))
  have hop : o ≠ p := by simp [o,p]
  let σ := τ.trans (Equiv.swap (τ b) p)
  have e0 : σ a = o := by
    change Equiv.swap (τ b) p (τ a) = o
    rw [ha, Equiv.swap_apply_of_ne_of_ne hbo hop]
  have e1 : σ b = p := Equiv.swap_apply_left _ _
  have outside (k : Fin n) (hk : k ≠ a ∧ k ≠ b) : 2 ≤ (σ k).val := by
    have ne0 : σ k ≠ o := fun e => hk.1 (σ.injective (e.trans e0.symm))
    have ne1 : σ k ≠ p := fun e => hk.2 (σ.injective (e.trans e1.symm))
    simp only [ne_eq,o,p,Fin.ext_iff] at ne0 ne1
    omega
  rw [entry_change a b σ (congrArg Fin.val e0) (congrArg Fin.val e1)]
  exact H n hn s t hs ht _ _ (h.imp (outside i) (outside j))

theorem solution : Audit.A10219.claim_37 ↔ Audit.A10219s37.claim_1 := by
  constructor
  · intro H n hn s t hs ht i j h
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have hab : a ≠ b := by simp [a,b]
    have m := (H n a b hab s t hs ht).2.1
    have e := entry_change a b (Equiv.refl _) rfl rfl s t i j
    rw [← show cornerRankTwo a b s t i j = exampleMatrix n s t i j from e]
    apply m
    simp only [ne_eq,a,b,Fin.ext_iff]
    omega
  · intro H n a b hab s t hs ht
    have h := get_support H a b hab s t hs ht
    refine ⟨?_,h,fun S he i j hij => h i j (he i j hij)⟩
    let X := cornerRankTwo a b s t
    let f : Fin 2 → Fin n := ![a,b]
    have hl : (X.submatrix f f).det = s * t := by
      rw [Matrix.det_fin_two]
      simp [X,f,cornerRankTwo,hab,Ne.symm hab]
      have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hp2 : 0 < Real.sqrt 2 := by positivity
      field_simp
      ring_nf
      norm_num
      left
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2)^2 by ring,hs2]
      norm_num
    have hd : (X.submatrix f f).det ≠ 0 := by rw [hl]; positivity
    have hlo := X.rank_submatrix_le f f
    rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hlo
    apply le_antisymm _ hlo
    rw [show 2 = ({a,b} : Finset (Fin n)).card by simp [hab]]
    apply Matrix.rank_le_card_of_support_subset
    intro i hi
    by_contra he
    simp at he
    apply hi
    funext j
    exact h i j (Or.inl he)

end Sub.S10742
