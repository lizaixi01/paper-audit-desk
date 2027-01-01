import Mathlib
import Audit.A10232
import Audit.A10232s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s23

theorem solution : Audit.A10232.claim_23 ↔ Audit.A10232s23.claim_1 := by
  constructor
  · intro hA
    intro n p S X T T' hUnit hCardT hCardT' hInter hDelta hExist
    rcases hExist with ⟨h, hhne, hhsupp, hhmat⟩
    have hSne : S ≠ 0 := by
      intro hS0
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (hCardT.trans hS0)
      have hT'0 : T' = ∅ := Finset.card_eq_zero.mp (hCardT'.trans hS0)
      apply hhne
      funext i
      exact hhsupp i (by simp [hT0, hT'0])
    have hSpos : 0 < S := Nat.pos_of_ne_zero hSne
    have hDisj : Disjoint T T' := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact hInter
    have hcardUnion : (T ∪ T').card = 2 * S := by
      rw [Finset.card_union_of_disjoint hDisj, hCardT, hCardT']
      omega
    have hcardLe : (T ∪ T').card ≤ p := by
      simpa using Finset.card_le_univ (T ∪ T')
    have hBound : 2 * S ≤ p := by
      omega
    have hTpos : 0 < T.card := by
      rw [hCardT]
      exact hSpos
    rcases Finset.card_pos.mp hTpos with ⟨j, hj⟩
    have hnne : n ≠ 0 := by
      intro hn0
      subst n
      have hzero : (0 : ℝ) = 1 := by
        simpa [Audit.A10232s23.l2sq] using hUnit j
      exact zero_ne_one hzero
    have hNpos : 0 < n := Nat.pos_of_ne_zero hnne
    have he2_l2 : ∀ v : Fin n → ℝ,
        Audit.A10232.e2 v = Audit.A10232s23.l2sq v := by
      intro v
      unfold Audit.A10232.e2 Audit.A10232s23.l2sq
      change (∑ i, v i * v i) = ∑ i, (v i) ^ 2
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hmv_eq : ∀ v : Fin p → ℝ,
        Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) v =
          Audit.A10232s23.matVec X v := by
      intro v
      rfl
    have hUnitA : Audit.A10232.unitCols (X : Audit.A10232.Mat n p) := by
      intro j
      change Audit.A10232.e2 (fun i => X i j) = 1
      rw [he2_l2 (fun i => X i j)]
      exact hUnit j
    have hmulA : Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) h = 0 := by
      rw [hmv_eq h]
      exact hhmat
    have hExA : ∃ h : Audit.A10232.V p,
        h ≠ 0 ∧ Audit.A10232.onSet h (T ∪ T') ∧
          Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) h = 0 :=
      ⟨h, hhne, hhsupp, hmulA⟩
    have hAout := hA (n := n) (p := p)
      (X := (X : Audit.A10232.Mat n p))
      S T T' hNpos hSpos hBound hUnitA hCardT hCardT' hDisj hExA
    rcases hAout with
      ⟨b, b', hbne, hbsupp, hb'supp, hbeq, hdiffne, hdiffmul⟩
    have hmvDiff : Audit.A10232s23.matVec X (b - b') = 0 := by
      rw [← hmv_eq (b - b')]
      exact hdiffmul
    have hmvEq : Audit.A10232s23.matVec X b =
        Audit.A10232s23.matVec X b' := by
      rw [← hmv_eq b, ← hmv_eq b']
      exact hbeq
    exact ⟨b - b', b, b', hdiffne, rfl, hbsupp, hb'supp,
      hmvDiff, hmvEq⟩
  · intro hB
    intro n p X S T U hNpos hSpos hBound hUnitA
      hCardT hCardU hDisj hExistA
    have he2_l2 : ∀ v : Fin n → ℝ,
        Audit.A10232.e2 v = Audit.A10232s23.l2sq v := by
      intro v
      unfold Audit.A10232.e2 Audit.A10232s23.l2sq
      change (∑ i, v i * v i) = ∑ i, (v i) ^ 2
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hmv_eq : ∀ v : Fin p → ℝ,
        Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) v =
          Audit.A10232s23.matVec X v := by
      intro v
      rfl
    have hUnitB : Audit.A10232s23.hasUnitColumns X := by
      intro j
      rw [← he2_l2 (fun i => X i j)]
      exact hUnitA j
    rcases hExistA with ⟨h, hhne, hhsupp, hhmul⟩
    have hExistB : ∃ h : Fin p → ℝ,
        h ≠ 0 ∧ Audit.A10232s23.supportIn (T ∪ U) h ∧
          Audit.A10232s23.matVec X h = 0 := by
      refine ⟨h, hhne, hhsupp, ?_⟩
      rw [← hmv_eq h]
      exact hhmul
    by_cases hDelta : Audit.A10232s23.delta X (2 * S) = 1
    · have hInter : T ∩ U = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp hDisj
      have hBout := hB n p S X T U hUnitB hCardT hCardU
        hInter hDelta hExistB
      rcases hBout with
        ⟨h0, β, β', h0ne, h0eq, hβsupp, hβ'supp,
          h0mat, hβmatEq⟩
      have hββ : β ≠ β' := by
        intro hEq
        apply h0ne
        rw [h0eq, hEq, sub_self]
      have hdiffne : β - β' ≠ 0 := by
        rw [← h0eq]
        exact h0ne
      have hmulDiff :
          Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) (β - β') = 0 := by
        rw [hmv_eq (β - β'), ← h0eq]
        exact h0mat
      have hmulEq :
          Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) β =
            Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) β' := by
        rw [hmv_eq β, hmv_eq β']
        exact hβmatEq
      exact ⟨β, β', hββ, hβsupp, hβ'supp, hmulEq,
        hdiffne, hmulDiff⟩
    · let b : Fin p → ℝ := fun i => if i ∈ T then h i else 0
      let b' : Fin p → ℝ := fun i => if i ∈ U then -h i else 0
      have hInter0 : T ∩ U = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp hDisj
      have hnotT : ∀ i, i ∈ T → i ∉ U := by
        intro i hiT hiU
        have hi : i ∈ T ∩ U := Finset.mem_inter.mpr ⟨hiT, hiU⟩
        rw [hInter0] at hi
        simpa using hi
      have hsub_eq : b - b' = h := by
        funext i
        by_cases hiT : i ∈ T
        · have hiU : i ∉ U := hnotT i hiT
          simp [b, b', hiT, hiU]
        · by_cases hiU : i ∈ U
          · simp [b, b', hiT, hiU]
          · have hiout : i ∉ T ∪ U := by
              intro hi
              rcases Finset.mem_union.mp hi with hT | hU
              · exact hiT hT
              · exact hiU hU
            have hhi : h i = 0 := hhsupp i hiout
            simp [b, b', hiT, hiU, hhi]
      have hb_supp : Audit.A10232.onSet b T := by
        intro i hiT
        simp [b, hiT]
      have hb'_supp : Audit.A10232.onSet b' U := by
        intro i hiU
        simp [b', hiU]
      have hdiffne : b - b' ≠ 0 := by
        intro hzero
        apply hhne
        rw [← hsub_eq]
        exact hzero
      have hbne : b ≠ b' := by
        intro hEq
        apply hdiffne
        rw [hEq, sub_self]
      have hsubmul :
          Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) (b - b') = 0 := by
        rw [hsub_eq]
        exact hhmul
      have hmuleq :
          Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) b =
            Matrix.mulVec (X : Matrix (Fin n) (Fin p) ℝ) b' := by
        apply sub_eq_zero.mp
        rw [← Matrix.mulVec_sub]
        exact hsubmul
      exact ⟨b, b', hbne, hb_supp, hb'_supp, hmuleq,
        hdiffne, hsubmul⟩

end Sub.S10232s23
