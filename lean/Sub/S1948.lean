import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S1948

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem solution : ¬ Audit.A1633.claim_7 := by
  intro h
  have hsq2 : IsSquare (2 : ZMod 7) := ⟨3, by decide⟩
  have hsq4 : IsSquare (4 : ZMod 7) := ⟨2, by decide⟩
  have hns3 : ¬ IsSquare (3 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 3 := by decide
    exact hall r hr.symm
  have hns5 : ¬ IsSquare (5 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 5 := by decide
    exact hall r hr.symm
  have hqc2 : Audit.A1633.quadChar (2 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (2 : ZMod 7) ≠ 0 by decide), if_pos hsq2]
  have hqc4 : Audit.A1633.quadChar (4 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (4 : ZMod 7) ≠ 0 by decide), if_pos hsq4]
  have hqc3 : Audit.A1633.quadChar (3 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (3 : ZMod 7) ≠ 0 by decide), if_neg hns3]
  have hqc5 : Audit.A1633.quadChar (5 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (5 : ZMod 7) ≠ 0 by decide), if_neg hns5]
  have hm3 : (3 : ZMod 7) ∈ Audit.A1633.setU11 (ZMod 7) := by
    have e1 : (3 : ZMod 7) + 1 = 4 := by decide
    have e2 : (3 : ZMod 7) - 1 = 2 := by decide
    have e3 : 5 * (3 : ZMod 7) - 3 = 5 := by decide
    simp only [Audit.A1633.setU11, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e1, e2, e3, hqc4, hqc2, hqc5]
    norm_num
  have hm4 : (4 : ZMod 7) ∈ Audit.A1633.setU10 (ZMod 7) := by
    have e1 : (4 : ZMod 7) + 1 = 5 := by decide
    have e2 : (4 : ZMod 7) - 1 = 3 := by decide
    have e3 : 5 * (4 : ZMod 7) + 3 = 2 := by decide
    simp only [Audit.A1633.setU10, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e1, e2, e3, hqc5, hqc3, hqc2]
    norm_num
  have hsub : ({3, 4} : Finset (ZMod 7)) ⊆ Audit.A1633.setU10 (ZMod 7) ∪ Audit.A1633.setU11 (ZMod 7) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_right _ hm3
    · exact Finset.mem_union_left _ hm4
  have hcard : 2 ≤ (Audit.A1633.setU10 (ZMod 7) ∪ Audit.A1633.setU11 (ZMod 7)).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (show (3 : ZMod 7) ≠ 4 by decide)] at hle
    exact hle
  have hspec := h (ZMod 7) 7 1 (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num)
  have heq := hspec.2.1
  rw [hqc5] at heq
  norm_num at heq
  have hEq : (Audit.A1633.setU10 (ZMod 7) ∪ Audit.A1633.setU11 (ZMod 7)).card = ((@Max.max (Finset (ZMod 7)) (@Finset.instMax (ZMod 7) fun a b => Classical.propDecidable (a = b)) (Audit.A1633.setU10 (ZMod 7)) (Audit.A1633.setU11 (ZMod 7)))).card := by
    congr 1
    ext x
    simp only [Finset.mem_union]
  rw [hEq, heq] at hcard
  norm_num at hcard

end Sub.S1948
