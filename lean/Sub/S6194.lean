import Audit.A1729
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6194

open Audit.A1729

def order23 : Fin 2 → Nat := fun i => if i.val = 0 then 2 else 3

lemma order23_ge_two : ∀ i : Fin 2, 2 ≤ order23 i := by
  intro i
  fin_cases i <;> decide

lemma order23_sum : (∑ i : Fin 2, order23 i) ≤ 5 := by
  simp [Fin.sum_univ_two, order23]

lemma forestLowerBound_order23 : forestLowerBound 5 order23 = 4 := by
  decide

def mkPlace (a b c d e : Fin 5) (p : Σ i : Fin 2, Fin (order23 i)) : Fin 5 :=
  match p with
  | ⟨⟨0, _⟩, j⟩ => if j.val = 0 then a else b
  | ⟨⟨1, _⟩, j⟩ => if j.val = 0 then c else if j.val = 1 then d else e

lemma rainbowCopy_of_five (color : Fin 5 → Fin 5 → Nat)
    (a b c d e : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hc12 : color a b ≠ color c d)
    (hc13 : color a b ≠ color d e)
    (hc23 : color c d ≠ color d e) :
    rainbowCopy order23 color := by
  refine ⟨mkPlace a b c d e, ?_, ?_⟩
  · intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp only [mkPlace, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at h
    all_goals first
      | rfl
      | exact absurd h hab
      | exact absurd h hac
      | exact absurd h had
      | exact absurd h hae
      | exact absurd h hbc
      | exact absurd h hbd
      | exact absurd h hbe
      | exact absurd h hcd
      | exact absurd h hce
      | exact absurd h hde
      | exact absurd h.symm hab
      | exact absurd h.symm hac
      | exact absurd h.symm had
      | exact absurd h.symm hae
      | exact absurd h.symm hbc
      | exact absurd h.symm hbd
      | exact absurd h.symm hbe
      | exact absurd h.symm hcd
      | exact absurd h.symm hce
      | exact absurd h.symm hde
  · intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp only [pathEdgeLeft, pathEdgeRight, mkPlace,
        Nat.zero_add, Nat.reduceAdd, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff] at h
    all_goals first
      | rfl
      | exact absurd h hc12
      | exact absurd h hc13
      | exact absurd h hc23
      | exact absurd h.symm hc12
      | exact absurd h.symm hc13
      | exact absurd h.symm hc23

lemma exists_two_other :
    ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
      ∃ z1 z2 : Fin 5, z1 ≠ z2 ∧ z1 ≠ u ∧ z1 ≠ v ∧ z1 ≠ w ∧ z2 ≠ u ∧ z2 ≠ v ∧ z2 ≠ w := by
  decide

lemma exists_fifth :
    ∀ u0 u1 u2 u3 : Fin 5,
      u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      ∃ w : Fin 5, w ≠ u0 ∧ w ≠ u1 ∧ w ≠ u2 ∧ w ≠ u3 := by
  decide

lemma six_fin5_not_all_distinct (a1 b1 a2 b2 a3 b3 : Fin 5)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (h12a : a1 ≠ a2) (h12b : a1 ≠ b2) (h12c : b1 ≠ a2) (h12d : b1 ≠ b2)
    (h13a : a1 ≠ a3) (h13b : a1 ≠ b3) (h13c : b1 ≠ a3) (h13d : b1 ≠ b3)
    (h23a : a2 ≠ a3) (h23b : a2 ≠ b3) (h23c : b2 ≠ a3) (h23d : b2 ≠ b3) :
    False := by
  have hcard : ({a1, b1, a2, b2, a3, b3} : Finset (Fin 5)).card = 6 := by
    simp [h1, h2, h3, h12a, h12b, h12c, h12d, h13a, h13b, h13c, h13d, h23a, h23b, h23c, h23d]
  have hle : ({a1, b1, a2, b2, a3, b3} : Finset (Fin 5)).card ≤ Fintype.card (Fin 5) :=
    Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  omega

lemma rainbow_of_triangle (color : Fin 5 → Fin 5 → Nat)
    (u v w : Fin 5)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc1 : color u v ≠ color v w)
    (hc2 : color u v ≠ color w u)
    (hc3 : color v w ≠ color w u) :
    rainbowCopy order23 color := by
  obtain ⟨z1, z2, hz12, hz1u, hz1v, hz1w, hz2u, hz2v, hz2w⟩ := exists_two_other u v w huv huw hvw
  by_cases h1 : color z1 z2 = color u v
  · exact rainbowCopy_of_five color z1 z2 v w u
      hz12 hz1v hz1w hz1u hz2v hz2w hz2u hvw huv.symm huw.symm
      (by rw [h1]; exact hc1) (by rw [h1]; exact hc2) hc3
  · by_cases h2 : color z1 z2 = color v w
    · exact rainbowCopy_of_five color z1 z2 w u v
        hz12 hz1w hz1u hz1v hz2w hz2u hz2v huw.symm hvw.symm huv
        (by rw [h2]; exact hc3) (by rw [h2]; exact hc1.symm) hc2.symm
    · exact rainbowCopy_of_five color z1 z2 u v w
        hz12 hz1u hz1v hz1w hz2u hz2v hz2w huv huw hvw
        h1 h2 hc1

lemma rainbow_of_path4 (color : Fin 5 → Fin 5 → Nat)
    (hsym : ∀ x y, color x y = color y x)
    (u0 u1 u2 u3 : Fin 5)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hc1 : color u0 u1 ≠ color u1 u2)
    (hc2 : color u0 u1 ≠ color u2 u3)
    (hc3 : color u1 u2 ≠ color u2 u3) :
    rainbowCopy order23 color := by
  obtain ⟨w, hw0, hw1, hw2, hw3⟩ := exists_fifth u0 u1 u2 u3 h01 h02 h03 h12 h13 h23
  by_cases hx1 : color u0 w = color u1 u2
  · exact rainbowCopy_of_five color u2 u3 w u0 u1
      h23 hw2.symm h02.symm h12.symm hw3.symm h03.symm h13.symm hw0 hw1 h01
      (by rw [hsym w u0, hx1]; exact hc3.symm) hc2.symm (by rw [hsym w u0, hx1]; exact hc1.symm)
  · by_cases hy1 : color u3 w = color u1 u2
    · exact rainbowCopy_of_five color u0 u1 u2 u3 w
        h01 h02 h03 hw0.symm h12 h13 hw1.symm h23 hw2.symm hw3.symm
        hc2 (by rw [hy1]; exact hc1) (by rw [hy1]; exact hc3.symm)
    · by_cases hx2 : color u0 w = color u2 u3
      · by_cases hy0 : color u3 w = color u0 u1
        · exact rainbowCopy_of_five color u1 u2 u0 w u3
            h12 h01.symm hw1.symm h13 h02.symm hw2.symm h23 hw0.symm h03 hw3
            (by rw [hx2]; exact hc3) (by rw [hsym w u3, hy0]; exact hc1.symm)
            (by rw [hx2, hsym w u3, hy0]; exact hc2.symm)
        · exact rainbowCopy_of_five color u3 w u0 u1 u2
            hw3.symm h03.symm h13.symm h23.symm hw0 hw1 hw2 h01 h02 h12
            hy0 hy1 hc1
      · exact rainbowCopy_of_five color u0 w u1 u2 u3
          hw0.symm h01 h02 h03 hw1 hw2 hw3 h12 h13 h23
          hx1 hx2 hc3

lemma rainbow_of_star3 (color : Fin 5 → Fin 5 → Nat)
    (hsym : ∀ x y, color x y = color y x)
    (v u0 u1 u2 : Fin 5)
    (hv0 : v ≠ u0) (hv1 : v ≠ u1) (hv2 : v ≠ u2)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2)
    (hc1 : color v u0 ≠ color v u1)
    (hc2 : color v u0 ≠ color v u2)
    (hc3 : color v u1 ≠ color v u2) :
    rainbowCopy order23 color := by
  obtain ⟨w, hwv, hw0, hw1, hw2⟩ := exists_fifth v u0 u1 u2 hv0 hv1 hv2 h01 h02 h12
  by_cases hx1 : color u0 w = color v u1
  · exact rainbow_of_path4 color hsym w u0 v u2
      hw0 hwv hw2 hv0.symm h02 hv2
      (by rw [hsym w u0, hx1, hsym u0 v]; exact hc1.symm)
      (by rw [hsym w u0, hx1]; exact hc3)
      (by rw [hsym u0 v]; exact hc2)
  · by_cases hx2 : color u0 w = color v u2
    · exact rainbow_of_path4 color hsym w u0 v u1
        hw0 hwv hw1 hv0.symm h01 hv1
        (by rw [hsym w u0, hx2, hsym u0 v]; exact hc2.symm)
        (by rw [hsym w u0, hx2]; exact hc3.symm)
        (by rw [hsym u0 v]; exact hc1)
    · exact rainbowCopy_of_five color u0 w u1 v u2
        hw0.symm h01 hv0.symm h02 hw1 hwv hw2 hv1.symm h12 hv2
        (by rw [hsym u1 v]; exact hx1) hx2 (by rw [hsym u1 v]; exact hc3)

lemma rainbow_of_path3_and_edge (color : Fin 5 → Fin 5 → Nat)
    (hsym : ∀ x y, color x y = color y x)
    (u v w x y : Fin 5)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxy : x ≠ y)
    (hc1 : color u v ≠ color v w)
    (hc2 : color u v ≠ color x y)
    (hc3 : color v w ≠ color x y) :
    rainbowCopy order23 color := by
  by_cases hxu : x = u
  · subst x
    by_cases hyv : y = v
    · subst y; exact absurd rfl hc2
    · by_cases hyw : y = w
      · subst y
        exact rainbow_of_triangle color u v w huv huw hvw hc1
          (by rw [hsym w u]; exact hc2) (by rw [hsym w u]; exact hc3)
      · exact rainbow_of_path4 color hsym y u v w hxy.symm hyv hyw huv huw hvw
          (by rw [hsym y u]; exact hc2.symm) (by rw [hsym y u]; exact hc3.symm) hc1
  · by_cases hxv : x = v
    · subst x
      by_cases hyu : y = u
      · subst y; rw [hsym v u] at hc2; exact absurd rfl hc2
      · by_cases hyw : y = w
        · subst y; exact absurd rfl hc3
        · exact rainbow_of_star3 color hsym v u w y huv.symm hvw hxy huw (Ne.symm hyu) (Ne.symm hyw)
            (by rw [hsym v u]; exact hc1) (by rw [hsym v u]; exact hc2) hc3
    · by_cases hxw : x = w
      · subst x
        by_cases hyu : y = u
        · subst y; exact rainbow_of_triangle color u v w huv huw hvw hc1 hc2 hc3
        · by_cases hyv : y = v
          · subst y; rw [hsym w v] at hc3; exact absurd rfl hc3
          · exact rainbow_of_path4 color hsym u v w y huv huw (Ne.symm hyu) hvw (Ne.symm hyv) hxy
              hc1 hc2 hc3
      · by_cases hyu : y = u
        · subst y
          exact rainbow_of_path4 color hsym x u v w hxy hxv hxw huv huw hvw
            hc2.symm hc3.symm hc1
        · by_cases hyv : y = v
          · subst y
            exact rainbow_of_star3 color hsym v u w x huv.symm hvw hxy.symm huw (Ne.symm hxu) (Ne.symm hxw)
              (by rw [hsym v u]; exact hc1)
              (by rw [hsym v u, hsym v x]; exact hc2)
              (by rw [hsym v x]; exact hc3)
          · by_cases hyw : y = w
            · subst y
              exact rainbow_of_path4 color hsym u v w x huv huw (Ne.symm hxu) hvw (Ne.symm hxv) hxy.symm
                hc1 (by rw [hsym w x]; exact hc2) (by rw [hsym w x]; exact hc3)
            · exact rainbowCopy_of_five color x y u v w
                hxy hxu hxv hxw hyu hyv hyw huv huw hvw
                hc2.symm hc3.symm hc1

lemma rainbow_of_three_edges (color : Fin 5 → Fin 5 → Nat)
    (hsym : ∀ x y, color x y = color y x)
    (a1 b1 a2 b2 a3 b3 : Fin 5)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hc12 : color a1 b1 ≠ color a2 b2)
    (hc13 : color a1 b1 ≠ color a3 b3)
    (hc23 : color a2 b2 ≠ color a3 b3) :
    rainbowCopy order23 color := by
  by_cases h12a : a1 = a2
  · subst a2
    by_cases hbb : b1 = b2
    · subst b2; exact absurd rfl hc12
    · exact rainbow_of_path3_and_edge color hsym b1 a1 b2 a3 b3
        h1.symm hbb h2 h3 (by rw [hsym b1 a1]; exact hc12)
        (by rw [hsym b1 a1]; exact hc13) hc23
  · by_cases h12b : a1 = b2
    · subst b2
      by_cases hba : b1 = a2
      · subst b1; rw [hsym a2 a1] at hc12; exact absurd rfl hc12
      · exact rainbow_of_path3_and_edge color hsym b1 a1 a2 a3 b3
          h1.symm hba h2.symm h3 (by rw [hsym b1 a1, hsym a1 a2]; exact hc12)
          (by rw [hsym b1 a1]; exact hc13) (by rw [hsym a1 a2]; exact hc23)
    · by_cases h12c : b1 = a2
      · subst a2
        exact rainbow_of_path3_and_edge color hsym a1 b1 b2 a3 b3
          h1 h12b h2 h3 hc12 hc13 hc23
      · by_cases h12d : b1 = b2
        · subst b2
          exact rainbow_of_path3_and_edge color hsym a1 b1 a2 a3 b3
            h1 h12a h2.symm h3 (by rw [hsym b1 a2]; exact hc12) hc13
            (by rw [hsym b1 a2]; exact hc23)
        · by_cases h13a : a1 = a3
          · subst a3
            by_cases hbb : b1 = b3
            · subst b3; exact absurd rfl hc13
            · exact rainbow_of_path3_and_edge color hsym b1 a1 b3 a2 b2
                h1.symm hbb h3 h2 (by rw [hsym b1 a1]; exact hc13)
                (by rw [hsym b1 a1]; exact hc12) hc23.symm
          · by_cases h13b : a1 = b3
            · subst b3
              by_cases hba : b1 = a3
              · subst b1; rw [hsym a3 a1] at hc13; exact absurd rfl hc13
              · exact rainbow_of_path3_and_edge color hsym b1 a1 a3 a2 b2
                  h1.symm hba h3.symm h2 (by rw [hsym b1 a1, hsym a1 a3]; exact hc13)
                  (by rw [hsym b1 a1]; exact hc12) (by rw [hsym a1 a3]; exact hc23.symm)
            · by_cases h13c : b1 = a3
              · subst a3
                exact rainbow_of_path3_and_edge color hsym a1 b1 b3 a2 b2
                  h1 h13b h3 h2 hc13 hc12 hc23.symm
              · by_cases h13d : b1 = b3
                · subst b3
                  exact rainbow_of_path3_and_edge color hsym a1 b1 a3 a2 b2
                    h1 h13a h3.symm h2 (by rw [hsym b1 a3]; exact hc13) hc12
                    (by rw [hsym b1 a3]; exact hc23.symm)
                · by_cases h23a : a2 = a3
                  · subst a3
                    by_cases hbb : b2 = b3
                    · subst b3; exact absurd rfl hc23
                    · exact rainbow_of_path3_and_edge color hsym b2 a2 b3 a1 b1
                        h2.symm hbb h3 h1 (by rw [hsym b2 a2]; exact hc23)
                        (by rw [hsym b2 a2]; exact hc12.symm) hc13.symm
                  · by_cases h23b : a2 = b3
                    · subst b3
                      by_cases hba : b2 = a3
                      · subst b2; rw [hsym a3 a2] at hc23; exact absurd rfl hc23
                      · exact rainbow_of_path3_and_edge color hsym b2 a2 a3 a1 b1
                          h2.symm hba h3.symm h1 (by rw [hsym b2 a2, hsym a2 a3]; exact hc23)
                          (by rw [hsym b2 a2]; exact hc12.symm) (by rw [hsym a2 a3]; exact hc13.symm)
                    · by_cases h23c : b2 = a3
                      · subst a3
                        exact rainbow_of_path3_and_edge color hsym a2 b2 b3 a1 b1
                          h2 h23b h3 h1 hc23 hc12.symm hc13.symm
                      · by_cases h23d : b2 = b3
                        · subst b3
                          exact rainbow_of_path3_and_edge color hsym a2 b2 a3 a1 b1
                            h2 h23a h3.symm h1 (by rw [hsym b2 a3]; exact hc23) hc12.symm
                            (by rw [hsym b2 a3]; exact hc13.symm)
                        · exact False.elim (six_fin5_not_all_distinct a1 b1 a2 b2 a3 b3
                            h1 h2 h3 h12a h12b h12c h12d h13a h13b h13c h13d h23a h23b h23c h23d)

theorem solution : ¬ Audit.A1729.claim_1 := by
  intro h
  obtain ⟨color, hsym, hno, colors, hinj, hcol⟩ :=
    h 5 2 order23 (by decide) order23_ge_two order23_sum
  have hlb : forestLowerBound 5 order23 = 4 := forestLowerBound_order23
  let i0 : Fin (forestLowerBound 5 order23) := ⟨0, by omega⟩
  let i1 : Fin (forestLowerBound 5 order23) := ⟨1, by omega⟩
  let i2 : Fin (forestLowerBound 5 order23) := ⟨2, by omega⟩
  obtain ⟨a1, b1, h1, hc1⟩ := hcol i0
  obtain ⟨a2, b2, h2, hc2⟩ := hcol i1
  obtain ⟨a3, b3, h3, hc3⟩ := hcol i2
  have hc12 : color a1 b1 ≠ color a2 b2 := by
    rw [hc1, hc2]
    intro heq
    have := hinj heq
    have hval := congrArg Fin.val this
    simp [i0, i1] at hval
  have hc13 : color a1 b1 ≠ color a3 b3 := by
    rw [hc1, hc3]
    intro heq
    have := hinj heq
    have hval := congrArg Fin.val this
    simp [i0, i2] at hval
  have hc23 : color a2 b2 ≠ color a3 b3 := by
    rw [hc2, hc3]
    intro heq
    have := hinj heq
    have hval := congrArg Fin.val this
    simp [i1, i2] at hval
  exact hno (rainbow_of_three_edges color hsym a1 b1 a2 b2 a3 b3 h1 h2 h3 hc12 hc13 hc23)

end Sub.S6194
