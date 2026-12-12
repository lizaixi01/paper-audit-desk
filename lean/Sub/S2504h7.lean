import Mathlib
import Audit.A2504

set_option autoImplicit false

namespace Sub.S2504h7

theorem solution : ¬ Audit.A2504.claim_7 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  intro h
  have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
    rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 by rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
  set F : Polynomial (ZMod 4) := 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 3 with hFdef
  have hFfact : F = (Polynomial.X - 1) * (1 + 2 * Polynomial.X) := by
    rw [hFdef]
    linear_combination (Polynomial.X + 1) * h4
  have hFeval : F.eval 1 = 0 := by
    rw [hFfact]
    simp
  have hFprod : F * (1 + 2 * Polynomial.X) = Polynomial.X ^ 1 - 1 := by
    rw [hFfact]
    linear_combination ((Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X)) * h4
  have hFcoeff : F.coeff 2 = 2 := by
    rw [hFdef]
    have h2c : (2 : Polynomial (ZMod 4)) = Polynomial.C 2 := rfl
    have h3c : (3 : Polynomial (ZMod 4)) = Polynomial.C 3 := rfl
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, h2c, h3c, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    decide
  have hFdeg_ge : 2 ≤ F.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hFcoeff]; decide)
  have hFdeg_le : F.natDegree ≤ 2 := by
    rw [hFdef]
    have hterm : ∀ (c : ZMod 4) (d : ℕ), d ≤ 2 → (Polynomial.C c * Polynomial.X ^ d).natDegree ≤ 2 := by
      intro c d hd
      exact le_trans (Polynomial.natDegree_C_mul_le c _) (by rw [Polynomial.natDegree_X_pow]; exact hd)
    have h1term : (2 * Polynomial.X ^ 2 : Polynomial (ZMod 4)).natDegree ≤ 2 := hterm 2 2 (by omega)
    have h2term : (3 * Polynomial.X : Polynomial (ZMod 4)).natDegree ≤ 2 := by
      rw [show (3 * Polynomial.X : Polynomial (ZMod 4)) = Polynomial.C 3 * Polynomial.X ^ 1 by rw [pow_one]; rfl]
      exact hterm 3 1 (by omega)
    have h3term : (3 : Polynomial (ZMod 4)).natDegree ≤ 2 := by
      rw [show (3 : Polynomial (ZMod 4)) = Polynomial.C 3 by rfl, Polynomial.natDegree_C]
      omega
    have hle1 : (2 * Polynomial.X ^ 2 + 3 * Polynomial.X : Polynomial (ZMod 4)).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le h1term h2term)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hle1 h3term)
  have hFdeg : F.natDegree = 2 := le_antisymm hFdeg_le hFdeg_ge
  have hhcard : Nat.card (Audit.A2504.dcSpan1 1 1 (F + 2 * 1) 0) = 4 := by
    have hh := h 1 1 (by decide) (by decide) F 1 (1 + 2 * Polynomial.X) (one_dvd _) hFprod
    dsimp only at hh
    simpa [hFdeg] using hh
  set C : Submodule (Polynomial (ZMod 4)) (Audit.A2504.dcRing 1 1) :=
    Audit.A2504.dcSpan1 1 1 (F + 2 * 1) 0 with hCdef
  have hmk_eq : ∀ p q : Polynomial (ZMod 4), p.eval 1 = q.eval 1 →
      Audit.A2504.cycMk 1 p = Audit.A2504.cycMk 1 q := by
    intro p q hpq
    rw [Audit.A2504.cycMk, Audit.A2504.cycMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdvd : (Polynomial.X - 1 : Polynomial (ZMod 4)) ∣ (p - q) := by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod 4)) = Polynomial.X - Polynomial.C 1 by rfl,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      rw [hpq, sub_self]
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [pow_one]
    exact ht
  have hGenEval : (F + 2 * 1 : Polynomial (ZMod 4)).eval 1 = 2 := by
    simp [hFeval]
  have hsubset : ∀ y ∈ C, y = 0 ∨ y = Audit.A2504.dcMk 1 1 (F + 2 * 1) 0 := by
    intro y hy
    rw [hCdef, Audit.A2504.dcSpan1, Submodule.mem_span_singleton] at hy
    obtain ⟨a, ha⟩ := hy
    have haeval : (a * (F + 2 * 1)).eval 1 = a.eval 1 * 2 := by
      simp [hFeval]
    have hkcases : a.eval 1 = 0 ∨ a.eval 1 = 1 ∨ a.eval 1 = 2 ∨ a.eval 1 = 3 := by
      generalize hz : a.eval 1 = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hkcases with hk | hk | hk | hk
    · have hfirst : Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = Audit.A2504.cycMk 1 0 := by
        apply hmk_eq
        rw [haeval, hk]
        simp
      left
      rw [← ha]
      ext
      · change Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = 0
        rw [hfirst]
        simp
      · change Audit.A2504.cycMk 1 (a * 0) = 0
        simp
    · have hfirst : Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = Audit.A2504.cycMk 1 (F + 2 * 1) := by
        apply hmk_eq
        rw [haeval, hk]
        simp [hFeval]
      right
      rw [← ha]
      ext
      · change Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = Audit.A2504.cycMk 1 (F + 2 * 1)
        exact hfirst
      · change Audit.A2504.cycMk 1 (a * 0) = Audit.A2504.cycMk 1 0
        simp
    · have hfirst : Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = Audit.A2504.cycMk 1 0 := by
        apply hmk_eq
        rw [haeval, hk]
        simp only [Polynomial.eval_zero]
        decide
      left
      rw [← ha]
      ext
      · change Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = 0
        rw [hfirst]
        simp
      · change Audit.A2504.cycMk 1 (a * 0) = 0
        simp
    · have hfirst : Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = Audit.A2504.cycMk 1 (F + 2 * 1) := by
        apply hmk_eq
        rw [haeval, hk]
        simp only [hGenEval]
        decide
      right
      rw [← ha]
      ext
      · change Audit.A2504.cycMk 1 (a * (F + 2 * 1)) = Audit.A2504.cycMk 1 (F + 2 * 1)
        exact hfirst
      · change Audit.A2504.cycMk 1 (a * 0) = Audit.A2504.cycMk 1 0
        simp
  have hg_mem : Audit.A2504.dcMk 1 1 (F + 2 * 1) 0 ∈ C := by
    rw [hCdef]
    exact Submodule.subset_span (Set.mem_singleton _)
  let genElem : C := ⟨Audit.A2504.dcMk 1 1 (F + 2 * 1) 0, hg_mem⟩
  have hcard_le : Nat.card C ≤ 2 := by
    have hembsurj : Function.Surjective (![0, genElem] : Fin 2 → C) := by
      intro y
      rcases hsubset y.1 y.2 with hy0 | hyg
      · refine ⟨0, ?_⟩
        have h0eq : (![0, genElem] : Fin 2 → C) 0 = 0 := by simp
        rw [h0eq]
        exact Subtype.ext hy0.symm
      · refine ⟨1, ?_⟩
        have h1eq : (![0, genElem] : Fin 2 → C) 1 = genElem := by simp
        rw [h1eq]
        exact Subtype.ext hyg.symm
    have hle := Nat.card_le_card_of_surjective (![0, genElem] : Fin 2 → C) hembsurj
    simpa using hle
  omega

end Sub.S2504h7
