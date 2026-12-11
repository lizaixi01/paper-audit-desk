import Mathlib
import Audit.A1640

set_option autoImplicit false

namespace Sub.S1640h1

open Audit.A1640

theorem solution : ¬ Audit.A1640.claim_1 := by
  intro hclaim
  have h2 := hclaim 2 (by norm_num)
  obtain ⟨hnot, hrel⟩ := h2
  obtain ⟨hmemC, hprop⟩ := hrel
  set x0 : Fin (2 * 2) → ℝ := fun _ => 1 / 2 with hx0def
  set Mds : FinMatroid (2 * 2) := directSumUniformList [(2, 2), (0, 2)] with hMdsdef
  have hMds_notmem : ∀ (I : Finset (Fin (2 * 2))) (_ : Mds.indep I) (k : Fin 2),
      Fin.natAdd 2 (Fin.castAdd 0 k) ∉ I := by
    intro I hI k hk
    have hcard : (Finset.univ.filter (fun k : Fin 2 =>
        Fin.castAdd 0 k ∈ Finset.univ.filter (fun j : Fin (2 + 0) =>
          Fin.natAdd 2 j ∈ I))).card ≤ 0 := by
      have hh := hI
      rw [hMdsdef] at hh
      simp only [directSumUniformList, directSumMatroid, uniformMatroid, emptyMatroid] at hh
      exact hh.2.1
    have hkmem : k ∈ Finset.univ.filter (fun k : Fin 2 =>
        Fin.castAdd 0 k ∈ Finset.univ.filter (fun j : Fin (2 + 0) =>
          Fin.natAdd 2 j ∈ I)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
    have hpos := Finset.card_pos.mpr ⟨k, hkmem⟩
    omega
  have hMds_not2 : ∀ I : Finset (Fin (2 * 2)), Mds.indep I →
      (⟨2, by norm_num⟩ : Fin (2 * 2)) ∉ I := by
    intro I hI
    exact hMds_notmem I hI ⟨0, by norm_num⟩
  have hMds_not3 : ∀ I : Finset (Fin (2 * 2)), Mds.indep I →
      (⟨3, by norm_num⟩ : Fin (2 * 2)) ∉ I := by
    intro I hI
    exact hMds_notmem I hI ⟨1, by norm_num⟩
  have hMds_card_le : ∀ I : Finset (Fin (2 * 2)), Mds.indep I → I.card ≤ 2 := by
    intro I hI
    have hsub : I ⊆ {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} := by
      intro i hi
      fin_cases i
      · simp
      · simp
      · exact absurd hi (hMds_not2 I hI)
      · exact absurd hi (hMds_not3 I hI)
    have hle := Finset.card_le_card hsub
    simpa using hle
  have hMds_indep01 : Mds.indep {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} := by
    rw [hMdsdef]
    simp only [directSumUniformList, directSumMatroid, uniformMatroid, emptyMatroid]
    refine ⟨?_, ?_, trivial⟩
    · decide
    · decide
  have hMds_basis01 : isBasis Mds {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} := by
    refine ⟨hMds_indep01, ?_⟩
    intro I hI hsub
    have hcardle := hMds_card_le I hI
    have hcardB : ({⟨0, by norm_num⟩, ⟨1, by norm_num⟩} : Finset (Fin (2 * 2))).card = 2 := by
      decide
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardB]; exact hcardle)).symm
  have hMds_rank : matroidRank Mds = 2 := by
    unfold matroidRank matroidRankFun
    apply le_antisymm
    · apply Finset.sup_le
      intro B hB
      simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      have hcard := hMds_card_le B hB.1
      simpa using hcard
    · have hmem : ({⟨0, by norm_num⟩, ⟨1, by norm_num⟩} : Finset (Fin (2 * 2))) ∈ basesFinset Mds := by
        simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hMds_basis01
      have hle := Finset.le_sup (f := fun B => (Finset.univ ∩ B).card) hmem
      simpa using hle
  have hMds_ds : isDirectSumOfUniform Mds := by
    refine ⟨[(2, 2), (0, 2)], rfl, ?_, ?_⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> norm_num
    · refine ⟨Equiv.refl _, ?_⟩
      intro I
      simp [hMdsdef, castMatroid]
  have hhalf_notin_Mds : x0 ∉ matroidPolytope Mds := by
    have hsub : matroidPolytope Mds ⊆ {x : Fin (2 * 2) → ℝ | x ⟨2, by norm_num⟩ = 0} := by
      unfold matroidPolytope
      apply convexHull_min
      · rintro x ⟨B, hBbasis, rfl⟩
        have hBnot : (⟨2, by norm_num⟩ : Fin (2 * 2)) ∉ B := hMds_not2 B hBbasis.1
        show basisVec B ⟨2, by norm_num⟩ = 0
        unfold basisVec
        exact if_neg hBnot
      · intro x hx y hy a b ha hb hab
        have hx0 : x ⟨2, by norm_num⟩ = 0 := hx
        have hy0 : y ⟨2, by norm_num⟩ = 0 := hy
        show (a • x + b • y) ⟨2, by norm_num⟩ = 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, hy0, mul_zero, add_zero]
    intro hmem
    have h0 := hsub hmem
    simp [hx0def] at h0
  have hScard : (Finset.univ.filter (fun i : Fin (2 * 2) => i.1 % 2 = 1)).card = 2 := by
    decide
  have hcat_basis_of : ∀ B : Finset (Fin (2 * 2)), B.card = 2 →
      (∀ x : Fin (2 * 2), (B.filter (fun y => x ≤ y)).card ≤
        ((Finset.univ.filter (fun i : Fin (2 * 2) => i.1 % 2 = 1)).filter (fun y => x ≤ y)).card) →
      isBasis (catalanMatroidStd 2) B := by
    intro B hBcard hBindep
    refine ⟨hBindep, ?_⟩
    intro I hI hsub
    have hI' : ∀ x : Fin (2 * 2), (I.filter (fun y => x ≤ y)).card ≤
        ((Finset.univ.filter (fun i : Fin (2 * 2) => i.1 % 2 = 1)).filter (fun y => x ≤ y)).card := hI
    have h0 := hI' ⟨0, by norm_num⟩
    have efI : I.filter (fun y => (⟨0, by norm_num⟩ : Fin (2 * 2)) ≤ y) = I := by
      ext y
      simp
    have efS : (Finset.univ.filter (fun i : Fin (2 * 2) => i.1 % 2 = 1)).filter
        (fun y => (⟨0, by norm_num⟩ : Fin (2 * 2)) ≤ y) =
        Finset.univ.filter (fun i : Fin (2 * 2) => i.1 % 2 = 1) := by
      ext y
      simp
    rw [efI, efS, hScard] at h0
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hBcard]; exact h0)).symm
  have hcat_basis03 : isBasis (catalanMatroidStd 2)
      {⟨0, by norm_num⟩, ⟨3, by norm_num⟩} := by
    apply hcat_basis_of
    · decide
    · intro x
      fin_cases x <;> decide
  have hcat_basis12 : isBasis (catalanMatroidStd 2)
      {⟨1, by norm_num⟩, ⟨2, by norm_num⟩} := by
    apply hcat_basis_of
    · decide
    · intro x
      fin_cases x <;> decide
  have hhalf_mem : x0 ∈ matroidPolytope (catalanMatroidStd 2) := by
    have hv1 : basisVec {⟨0, by norm_num⟩, ⟨3, by norm_num⟩} ∈
        matroidPolytope (catalanMatroidStd 2) :=
      subset_convexHull ℝ _ ⟨_, hcat_basis03, rfl⟩
    have hv2 : basisVec {⟨1, by norm_num⟩, ⟨2, by norm_num⟩} ∈
        matroidPolytope (catalanMatroidStd 2) :=
      subset_convexHull ℝ _ ⟨_, hcat_basis12, rfl⟩
    have hcombo := (convex_convexHull ℝ _) hv1 hv2
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    have heq : (1 / 2 : ℝ) • basisVec {⟨0, by norm_num⟩, ⟨3, by norm_num⟩} +
        (1 / 2 : ℝ) • basisVec {⟨1, by norm_num⟩, ⟨2, by norm_num⟩} = x0 := by
      funext i
      fin_cases i <;> simp [basisVec, hx0def] <;> norm_num
    rw [heq] at hcombo
    exact hcombo
  have hsym_half : ∀ M : FinMatroid (2 * 2),
      symMatroidIndicator M x0 = matroidIndicator M x0 := by
    intro M
    have hcomp : ∀ σ : Equiv.Perm (Fin (2 * 2)),
        matroidIndicator M (x0 ∘ σ) = matroidIndicator M x0 := by
      intro σ
      have he : x0 ∘ σ = x0 := by
        funext i
        simp [hx0def]
      rw [he]
    unfold symMatroidIndicator
    simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [one_div, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (by positivity : (0 : ℝ) < ((Nat.factorial (2 * 2) : ℕ) : ℝ))),
      one_mul]
  have hCval : symMatroidIndicator (catalanMatroidStd 2) x0 = 1 := by
    rw [hsym_half]
    simp only [matroidIndicator, setIndicator]
    exact if_pos hhalf_mem
  have hMval : symMatroidIndicator Mds x0 = 0 := by
    rw [hsym_half]
    simp only [matroidIndicator, setIndicator]
    exact if_neg hhalf_notin_Mds
  have hsym_le_one : ∀ M : FinMatroid (2 * 2), symMatroidIndicator M x0 ≤ 1 := by
    intro M
    rw [hsym_half]
    simp only [matroidIndicator, setIndicator]
    split_ifs <;> norm_num
  have hsubhull : convexHull ℝ {f : (Fin (2 * 2) → ℝ) → ℝ |
      ∃ M : FinMatroid (2 * 2), matroidRank M = 2 ∧ isDirectSumOfUniform M ∧
        f = symMatroidIndicator M} ⊆ {f : (Fin (2 * 2) → ℝ) → ℝ | f x0 ≤ 1} := by
    apply convexHull_min
    · intro f hf
      simp only [Set.mem_setOf_eq] at hf
      obtain ⟨M, _, _, rfl⟩ := hf
      exact hsym_le_one M
    · intro a ha b hb α β hα hβ hαβ
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      have ha1 : α * a x0 ≤ α * 1 := mul_le_mul_of_nonneg_left ha hα
      have hb1 : β * b x0 ≤ β * 1 := mul_le_mul_of_nonneg_left hb hβ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  have hymem : symMatroidIndicator Mds ∈ convexHull ℝ {f : (Fin (2 * 2) → ℝ) → ℝ |
      ∃ M : FinMatroid (2 * 2), matroidRank M = 2 ∧ isDirectSumOfUniform M ∧
        f = symMatroidIndicator M} :=
    subset_convexHull ℝ _ ⟨Mds, hMds_rank, hMds_ds, rfl⟩
  obtain ⟨z, hzmem, θ, hθ0, hθ1, heq⟩ := hprop _ hymem
  have hzle : z x0 ≤ 1 := hsubhull hzmem
  have hev := congrFun heq x0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev
  rw [hCval, hMval] at hev
  simp only [mul_zero, add_zero] at hev
  have hleθ : θ * z x0 ≤ θ := by
    have htmp := mul_le_mul_of_nonneg_left hzle (le_of_lt hθ0)
    simpa using htmp
  linarith

end Sub.S1640h1
