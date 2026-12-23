import Mathlib
import Audit.A7563

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9466

open Audit.A7563 Filter Topology

lemma roots_prod_aux {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (Y : ℂ) :
    ∏ j ∈ Finset.range N, (Y - ζ ^ j) = Y ^ N - 1 := by
  set P : Polynomial ℂ := Polynomial.X ^ N - 1 with hP_def
  have hPmonic : P.Monic := by
    rw [hP_def]
    have h := Polynomial.monic_X_pow_sub_C (1 : ℂ) hN
    simpa using h
  have hPdeg : P.natDegree = N := by
    rw [hP_def]
    have h := Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := N) (1 : ℂ)
    simpa using h
  have hPne : P ≠ 0 := hPmonic.ne_zero
  have hmem : ∀ j ∈ Finset.range N, ζ ^ j ∈ P.roots := by
    intro j _
    rw [Polynomial.mem_roots hPne]
    rw [Polynomial.IsRoot, hP_def]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [← pow_mul, mul_comm j N, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hcard_le : P.roots.card ≤ N := by
    have h := Polynomial.card_roots hPne
    rw [Polynomial.degree_eq_natDegree hPne, hPdeg] at h
    exact_mod_cast h
  have hmap_le : (Finset.range N).val.map (fun j => ζ ^ j) ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ (Finset.range N).val.map (fun j => ζ ^ j)
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp ha
      have hnodup : ((Finset.range N).val.map (fun j => ζ ^ j)).Nodup := by
        apply Multiset.Nodup.map_on _ (Finset.range N).nodup
        intro x hx y hy hxy
        simp only [Finset.mem_val, Finset.mem_range] at hx hy
        exact hζ.pow_inj hx hy hxy
      have hc1 : Multiset.count (ζ ^ j)
          ((Finset.range N).val.map (fun j => ζ ^ j)) = 1 :=
        Multiset.count_eq_one_of_mem hnodup ha
      have hc2 : 1 ≤ Multiset.count (ζ ^ j) P.roots :=
        Multiset.one_le_count_iff_mem.mpr (hmem j hj)
      rw [hc1]
      exact hc2
    · rw [Multiset.count_eq_zero_of_notMem ha]
      exact Nat.zero_le _
  have hroots_eq : (Finset.range N).val.map (fun j => ζ ^ j) = P.roots := by
    apply Multiset.eq_of_le_of_card_le hmap_le
    simp only [Multiset.card_map, Finset.card_val, Finset.card_range]
    exact hcard_le
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    hPmonic (by rw [← hroots_eq]; simp [hPdeg])
  rw [← hroots_eq] at hprod
  have heval := congrArg (Polynomial.eval Y) hprod
  rw [hP_def] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at heval
  rw [← heval]
  rw [Finset.prod]
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_apply,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

lemma prod_hasDerivAt_aux {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) x) :
    HasDerivAt (fun y => ∏ j ∈ s, f j y)
      (∑ j ∈ s, f' j * ∏ k ∈ s.erase j, f k x) x := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const x (1 : ℝ)
  | insert a s has ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j ∈ s, HasDerivAt (f j) (f' j) x :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have ih' := ih hfs
    have hfun : (fun y => ∏ j ∈ insert a s, f j y) =
        (fun y => f a y) * (fun y => ∏ j ∈ s, f j y) := by
      funext y
      rw [Finset.prod_insert has]
      rfl
    rw [hfun]
    have hderiv := hfa.mul ih'
    convert hderiv using 1
    rw [Finset.sum_insert has]
    have herase_a : (insert a s).erase a = s := Finset.erase_insert has
    rw [herase_a]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ≠ a := fun h => has (h ▸ hj)
    have herase : (insert a s).erase j = insert a (s.erase j) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hkj, rfl | hks⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hkj, hks⟩
      · rintro (rfl | ⟨hkj, hks⟩)
        · exact ⟨fun h => hja h.symm, Or.inl rfl⟩
        · exact ⟨hkj, Or.inr hks⟩
    rw [herase, Finset.prod_insert]
    · ring
    · simp only [Finset.mem_erase]
      exact fun h => has h.2

lemma prod_cos_aux (N : ℕ) (hN : 0 < N) (x : ℝ) :
    ∏ j ∈ Finset.range N, (Real.cosh x - Real.cos (2 * j * Real.pi / N)) =
      4 * Real.sinh (N * x / 2) ^ 2 / 2 ^ N := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ_def
  have hζ : IsPrimitiveRoot ζ N :=
    Complex.isPrimitiveRoot_exp N (Nat.pos_iff_ne_zero.mp hN)
  set Y : ℂ := (Real.exp x : ℂ) with hY_def
  have hterm : ∀ j : ℕ,
      (Y - ζ ^ j) * (Y - (ζ⁻¹) ^ j) =
        ((2 * Real.exp x *
          (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ) := by
    intro j
    have hζj : ζ ^ j = Complex.exp ((2 * j * Real.pi / N : ℝ) * Complex.I) := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hζij : (ζ⁻¹) ^ j =
        Complex.exp ((-(2 * j * Real.pi / N) : ℝ) * Complex.I) := by
      rw [inv_pow, hζj, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [hζj, hζij]
    have hsum : Complex.exp ((2 * j * Real.pi / N : ℝ) * Complex.I) +
        Complex.exp ((-(2 * j * Real.pi / N) : ℝ) * Complex.I) =
        2 * Real.cos (2 * j * Real.pi / N) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp <;> ring
    have hprod1 : Complex.exp ((2 * j * Real.pi / N : ℝ) * Complex.I) *
        Complex.exp ((-(2 * j * Real.pi / N) : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hexp : (Y : ℂ) = Real.exp x := rfl
    calc (Y - Complex.exp ((2 * j * Real.pi / N : ℝ) * Complex.I)) *
          (Y - Complex.exp ((-(2 * j * Real.pi / N) : ℝ) * Complex.I))
        = Y ^ 2 - Y * (Complex.exp ((2 * j * Real.pi / N : ℝ) * Complex.I) +
            Complex.exp ((-(2 * j * Real.pi / N) : ℝ) * Complex.I)) + 1 := by
          linear_combination hprod1
      _ = ((2 * Real.exp x *
            (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ) := by
          rw [hsum, hexp]
          have hreal : (Real.exp x) ^ 2 - Real.exp x *
                (2 * Real.cos (2 * j * Real.pi / N)) + 1 =
              2 * Real.exp x *
                (Real.cosh x - Real.cos (2 * j * Real.pi / N)) := by
            rw [Real.cosh_eq, Real.exp_neg]
            field_simp
            ring
          calc ((Real.exp x : ℂ)) ^ 2 - (Real.exp x : ℂ) *
                (2 * Real.cos (2 * j * Real.pi / N)) + 1
              = (((Real.exp x) ^ 2 - Real.exp x *
                  (2 * Real.cos (2 * j * Real.pi / N)) + 1 : ℝ) : ℂ) := by
                push_cast
                ring
            _ = ((2 * Real.exp x *
                  (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ) := by
                rw [hreal]
  have hprod_complex :
      ((2 * Real.exp x) ^ N *
        ∏ j ∈ Finset.range N,
          (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) =
        (Real.exp (N * x) - 1) ^ 2 := by
    have h1 : ∏ j ∈ Finset.range N, (Y - ζ ^ j) = Y ^ N - 1 :=
      roots_prod_aux (Nat.pos_iff_ne_zero.mp hN) hζ Y
    have h2 : ∏ j ∈ Finset.range N, (Y - (ζ⁻¹) ^ j) = Y ^ N - 1 :=
      roots_prod_aux (Nat.pos_iff_ne_zero.mp hN) hζ.inv Y
    have h3 : (∏ j ∈ Finset.range N,
          ((2 * Real.exp x *
            (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ)) =
        (Y ^ N - 1) ^ 2 := by
      have : ∏ j ∈ Finset.range N,
            ((2 * Real.exp x *
              (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ) =
          ∏ j ∈ Finset.range N, ((Y - ζ ^ j) * (Y - (ζ⁻¹) ^ j)) := by
        apply Finset.prod_congr rfl
        intro j _
        exact (hterm j).symm
      rw [this, Finset.prod_mul_distrib, h1, h2]
      ring
    have h4 : (∏ j ∈ Finset.range N,
          ((2 * Real.exp x *
            (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ)) =
        (((2 * Real.exp x) ^ N *
          ∏ j ∈ Finset.range N,
            (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
      simp only [Complex.ofReal_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h4] at h3
    have hYpow : Y ^ N = ((Real.exp (N * x) : ℝ) : ℂ) := by
      rw [hY_def, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    rw [hYpow] at h3
    have h3' : (((2 * Real.exp x) ^ N *
          ∏ j ∈ Finset.range N,
            (Real.cosh x - Real.cos (2 * j * Real.pi / N)) : ℝ) : ℂ) =
        (((Real.exp (N * x) - 1) ^ 2 : ℝ) : ℂ) := by
      rw [h3]
      push_cast
      ring
    exact Complex.ofReal_injective h3'
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hfactor : (Real.exp (N * x) - 1) ^ 2 =
      Real.exp (N * x) * (4 * Real.sinh (N * x / 2) ^ 2) := by
    have h1 : Real.exp (N * x / 2) ^ 2 = Real.exp (N * x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-(N * x / 2)) = (Real.exp (N * x / 2))⁻¹ := by
      rw [Real.exp_neg]
    have hE : Real.exp (N * x / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [Real.sinh_eq, h2, ← h1]
    field_simp
    ring
  have hpow : (2 * Real.exp x) ^ N = 2 ^ N * Real.exp (N * x) := by
    rw [mul_pow, ← Real.exp_nat_mul]
  rw [hfactor, hpow] at hprod_complex
  have hne : (2 : ℝ) ^ N * Real.exp (N * x) ≠ 0 := by positivity
  have := mul_left_cancel₀ hne (a := 2 ^ N * Real.exp (N * x))
    (b := ∏ j ∈ Finset.range N,
      (Real.cosh x - Real.cos (2 * j * Real.pi / N)))
    (c := 4 * Real.sinh (N * x / 2) ^ 2 / 2 ^ N) (by
      rw [hprod_complex]
      field_simp)
  exact this

lemma base_two_aux (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 < x) :
    latticeSum N 2 0 x = rhsTwo N 0 x := by
  have hcosh1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx)
  have hden : ∀ j ∈ Finset.range N,
      0 < Real.cosh x - Real.cos (2 * j * Real.pi / N) := by
    intro j _
    have h := Real.cos_le_one (2 * j * Real.pi / N)
    linarith
  set F : ℝ → ℝ := fun y =>
    ∏ j ∈ Finset.range N, (Real.cosh y - Real.cos (2 * j * Real.pi / N)) with hF_def
  set G : ℝ → ℝ := fun y => 4 * Real.sinh (N * y / 2) ^ 2 / 2 ^ N with hG_def
  have hFG : F = G := by
    funext y
    rw [hF_def, hG_def]
    dsimp only
    exact prod_cos_aux N hN y
  have hFderiv : HasDerivAt F
      (∑ j ∈ Finset.range N, Real.sinh x *
        ∏ k ∈ (Finset.range N).erase j,
          (Real.cosh x - Real.cos (2 * k * Real.pi / N))) x := by
    rw [hF_def]
    apply prod_hasDerivAt_aux
    intro j _
    have h := Real.hasDerivAt_cosh x
    have h2 := h.sub_const (Real.cos (2 * j * Real.pi / N))
    convert h2 using 1
  have hGderiv : HasDerivAt G
      ((4 / 2 ^ N) * (2 * Real.sinh (N * x / 2) *
        (Real.cosh (N * x / 2) * (N / 2)))) x := by
    rw [hG_def]
    have h1 : HasDerivAt (fun y : ℝ => Real.sinh (N * y / 2))
        (Real.cosh (N * x / 2) * (N / 2)) x := by
      have h := (Real.hasDerivAt_sinh (N * x / 2)).comp x
        ((hasDerivAt_id x).const_mul (N : ℝ) |>.div_const 2)
      convert h using 1
      · funext y
        simp [Function.comp_apply]
      · ring
    have h2 := (h1.pow 2).const_mul (4 / 2 ^ N : ℝ)
    convert h2 using 1
    · funext y
      simp [Pi.mul_apply]
      ring
    · simp [Pi.mul_apply]
  have hderiv_eq : (∑ j ∈ Finset.range N, Real.sinh x *
        ∏ k ∈ (Finset.range N).erase j,
          (Real.cosh x - Real.cos (2 * k * Real.pi / N))) =
      (4 / 2 ^ N) * (2 * Real.sinh (N * x / 2) *
        (Real.cosh (N * x / 2) * (N / 2))) := by
    have h := hFderiv.unique (hFG ▸ hGderiv)
    exact h
  have hFpos : 0 < F x := by
    rw [hF_def]
    dsimp only
    apply Finset.prod_pos
    intro j hj
    exact hden j hj
  have hFx : F x = 4 * Real.sinh (N * x / 2) ^ 2 / 2 ^ N := by
    rw [hFG, hG_def]
  have hsum_eq : (∑ j ∈ Finset.range N,
        1 / (Real.cosh x - Real.cos (2 * j * Real.pi / N))) =
      N * Real.cosh (N * x / 2) / (Real.sinh x * Real.sinh (N * x / 2)) := by
    have hsinhx : Real.sinh x ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr hx)
    have hsinhN : Real.sinh (N * x / 2) ≠ 0 := by
      apply ne_of_gt
      rw [Real.sinh_pos_iff]
      positivity
    have hterm : ∀ j ∈ Finset.range N,
        Real.sinh x * ∏ k ∈ (Finset.range N).erase j,
            (Real.cosh x - Real.cos (2 * k * Real.pi / N)) =
          F x * (Real.sinh x /
            (Real.cosh x - Real.cos (2 * j * Real.pi / N))) := by
      intro j hj
      have hprod := Finset.mul_prod_erase (Finset.range N)
        (fun k => Real.cosh x - Real.cos (2 * k * Real.pi / N)) hj
      rw [hF_def]
      dsimp only
      have hne : Real.cosh x - Real.cos (2 * j * Real.pi / N) ≠ 0 :=
        ne_of_gt (hden j hj)
      have heq : (∏ k ∈ Finset.range N,
            (Real.cosh x - Real.cos (2 * k * Real.pi / N))) *
          (Real.sinh x / (Real.cosh x - Real.cos (2 * j * Real.pi / N))) =
          ((∏ k ∈ Finset.range N,
            (Real.cosh x - Real.cos (2 * k * Real.pi / N))) *
            Real.sinh x) /
            (Real.cosh x - Real.cos (2 * j * Real.pi / N)) := by
        exact (mul_div_assoc _ _ _).symm
      rw [heq, eq_div_iff hne]
      linear_combination Real.sinh x * hprod
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hderiv_eq
    have hsum2 : (∑ j ∈ Finset.range N,
          Real.sinh x / (Real.cosh x - Real.cos (2 * j * Real.pi / N))) =
        Real.sinh x * ∑ j ∈ Finset.range N,
          1 / (Real.cosh x - Real.cos (2 * j * Real.pi / N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_one_div]
    rw [hsum2, hFx] at hderiv_eq
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
    have h2pow : (2 : ℝ) ^ N ≠ 0 := by positivity
    have hFne : 4 * Real.sinh (N * x / 2) ^ 2 / 2 ^ N ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsinhN)) h2pow
    have hS : (∑ j ∈ Finset.range N,
          1 / (Real.cosh x - Real.cos (2 * j * Real.pi / N))) =
        ((4 / 2 ^ N) * (2 * Real.sinh (N * x / 2) *
          (Real.cosh (N * x / 2) * (N / 2)))) /
          ((4 * Real.sinh (N * x / 2) ^ 2 / 2 ^ N) * Real.sinh x) := by
      rw [eq_div_iff (mul_ne_zero hFne hsinhx)]
      linear_combination hderiv_eq
    rw [hS]
    field_simp [h2pow, hsinhx, hsinhN]
  rw [latticeSum, rhsTwo]
  have hterm0 : ∀ j ∈ Finset.range N,
      Real.cos ((0 : ℕ) * (2 * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (2 * j * Real.pi / N)) =
        1 / (Real.cosh x - Real.cos (2 * j * Real.pi / N)) := by
    intro j _
    simp
  rw [Finset.sum_congr rfl hterm0, hsum_eq]
  have hsinhx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hsinhN : Real.sinh (N * x / 2) ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_pos_iff]
    positivity
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  field_simp
  ring_nf

lemma pair_sum_aux (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 < x) :
    (∑ j ∈ Finset.range N,
      Real.cos (j * Real.pi / N) /
        (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N))) =
      1 / (Real.cosh (2 * x) - 1) := by
  have hcosh1 : 1 < Real.cosh (2 * x) :=
    Real.one_lt_cosh.mpr (by positivity)
  have hden : ∀ j : ℕ,
      Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N) ≠ 0 := by
    intro j
    have h := Real.cos_le_one (2 * j * Real.pi / N)
    have : 0 < Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N) := by
      linarith
    exact ne_of_gt this
  by_cases hN1 : N = 1
  · subst hN1
    simp
  · have hN2 : 2 ≤ N := by omega
    have hsplit : (∑ j ∈ Finset.range N,
          Real.cos (j * Real.pi / N) /
            (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N))) =
        Real.cos (0 * Real.pi / N) /
            (Real.cosh (2 * x) - Real.cos (2 * 0 * Real.pi / N)) +
          ∑ j ∈ Finset.Icc 1 (N - 1),
            Real.cos (j * Real.pi / N) /
              (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N)) := by
      have hset : Finset.range N \ {0} = Finset.Icc 1 (N - 1) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_Icc]
        omega
      rw [← hset, ← Finset.erase_eq]
      exact (Finset.add_sum_erase _ _ (by simp [hN])).symm
    rw [hsplit]
    have hrest : (∑ j ∈ Finset.Icc 1 (N - 1),
          Real.cos (j * Real.pi / N) /
            (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N))) = 0 := by
      apply Finset.sum_involution (fun j _ => N - j)
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hjN : j < N := by omega
        have hcos1 : Real.cos ((N - j : ℕ) * Real.pi / N) =
            -Real.cos (j * Real.pi / N) := by
          have harg : ((N - j : ℕ) : ℝ) * Real.pi / N =
              Real.pi - j * Real.pi / N := by
            have hNne : (N : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
            rw [Nat.cast_sub (by omega : j ≤ N)]
            field_simp
          rw [harg, Real.cos_pi_sub]
        have hcos2 : Real.cos (2 * (N - j : ℕ) * Real.pi / N) =
            Real.cos (2 * j * Real.pi / N) := by
          have harg : 2 * ((N - j : ℕ) : ℝ) * Real.pi / N =
              2 * Real.pi - 2 * j * Real.pi / N := by
            have hNne : (N : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
            rw [Nat.cast_sub (by omega : j ≤ N)]
            field_simp
          rw [harg, Real.cos_two_pi_sub]
        rw [hcos1, hcos2, ← add_div]
        simp
      · intro j hj hne hfix
        rw [Finset.mem_Icc] at hj
        have hjN : j < N := by omega
        apply hne
        have h2j : 2 * j = N := by omega
        have harg : (j : ℝ) * Real.pi / N = Real.pi / 2 := by
          have hNne : (N : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
          field_simp
          have h2jR : (2 : ℝ) * j = N := by exact_mod_cast h2j
          linarith [h2jR, Real.pi_pos]
        rw [harg, Real.cos_pi_div_two]
        simp
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        omega
    rw [hrest, add_zero]
    simp

lemma base_one_aux (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 < x) :
    latticeSum N 1 0 x = rhsOne N 0 x := by
  have hcosh1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx)
  have hsinhx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  -- A0 + A0' from base_two at 2x, A0 - A0' from pair_sum
  set A0 : ℝ := ∑ j ∈ Finset.range N,
    1 / (Real.cosh x - Real.cos (j * Real.pi / N)) with hA0_def
  set A0' : ℝ := ∑ j ∈ Finset.range N,
    1 / (Real.cosh x + Real.cos (j * Real.pi / N)) with hA0'_def
  have hden1 : ∀ j : ℕ, Real.cosh x - Real.cos (j * Real.pi / N) ≠ 0 := by
    intro j
    have h := Real.cos_le_one (j * Real.pi / N)
    exact ne_of_gt (by linarith)
  have hden2 : ∀ j : ℕ, Real.cosh x + Real.cos (j * Real.pi / N) ≠ 0 := by
    intro j
    have h := Real.neg_one_le_cos (j * Real.pi / N)
    exact ne_of_gt (by linarith)
  have hden3 : ∀ j : ℕ,
      Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N) ≠ 0 := by
    intro j
    have h1 : 1 < Real.cosh (2 * x) :=
      Real.one_lt_cosh.mpr (by positivity)
    have h := Real.cos_le_one (2 * j * Real.pi / N)
    exact ne_of_gt (by linarith)
  have hplus : A0 + A0' =
      2 * N * Real.cosh (N * x) / (Real.sinh x * Real.sinh (N * x)) := by
    have hterm : ∀ j ∈ Finset.range N,
        1 / (Real.cosh x - Real.cos (j * Real.pi / N)) +
            1 / (Real.cosh x + Real.cos (j * Real.pi / N)) =
          4 * Real.cosh x /
            (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N)) := by
      intro j _
      have hc2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
        rw [Real.cosh_two_mul, Real.sinh_sq]
        ring
      have hcos2 : Real.cos (2 * j * Real.pi / N) =
          2 * Real.cos (j * Real.pi / N) ^ 2 - 1 := by
        have harg : 2 * j * Real.pi / N = 2 * (j * Real.pi / N) := by ring
        rw [harg, Real.cos_two_mul]
      have hden3' : (2 * Real.cosh x ^ 2 - 1) -
            (2 * Real.cos (j * Real.pi / N) ^ 2 - 1) ≠ 0 := by
        have h := hden3 j
        rw [hc2, hcos2] at h
        exact h
      rw [hc2, hcos2, div_add_div _ _ (hden1 j) (hden2 j),
        div_eq_div_iff (mul_ne_zero (hden1 j) (hden2 j)) hden3']
      ring
    have hsum : A0 + A0' = 4 * Real.cosh x *
        ∑ j ∈ Finset.range N,
          1 / (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N)) := by
      rw [hA0_def, hA0'_def, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl hterm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_one_div]
    have hbase := base_two_aux N hN (2 * x) (by positivity)
    rw [latticeSum, rhsTwo] at hbase
    have hterm0 : ∀ j ∈ Finset.range N,
        Real.cos ((0 : ℕ) * (2 * j * Real.pi / N)) /
            (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N)) =
          1 / (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N)) := by
      intro j _
      simp
    rw [Finset.sum_congr rfl hterm0] at hbase
    simp only [Nat.cast_zero, sub_zero] at hbase
    have harg1 : (N : ℝ) / 2 * (2 * x) = N * x := by ring
    have harg2 : (N : ℝ) * (2 * x) / 2 = N * x := by ring
    rw [harg1, harg2] at hbase
    have hsinh2x : Real.sinh (2 * x) ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
    have hsinhNx : Real.sinh (N * x) ≠ 0 := by
      apply ne_of_gt
      rw [Real.sinh_pos_iff]
      positivity
    rw [hsum]
    have hsumval : (∑ j ∈ Finset.range N,
          1 / (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N))) =
        N * Real.cosh (N * x) / (Real.sinh (2 * x) * Real.sinh (N * x)) := by
      rw [div_eq_iff hNne] at hbase
      rw [hbase]
      field_simp
    rw [hsumval, Real.sinh_two_mul]
    field_simp
    ring
  have hminus : A0 - A0' = 2 / Real.sinh x ^ 2 := by
    have hterm : ∀ j ∈ Finset.range N,
        1 / (Real.cosh x - Real.cos (j * Real.pi / N)) -
            1 / (Real.cosh x + Real.cos (j * Real.pi / N)) =
          4 * (Real.cos (j * Real.pi / N) /
            (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N))) := by
      intro j _
      have hc2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
        rw [Real.cosh_two_mul, Real.sinh_sq]
        ring
      have hcos2 : Real.cos (2 * j * Real.pi / N) =
          2 * Real.cos (j * Real.pi / N) ^ 2 - 1 := by
        have harg : 2 * j * Real.pi / N = 2 * (j * Real.pi / N) := by ring
        rw [harg, Real.cos_two_mul]
      have hden3' : (2 * Real.cosh x ^ 2 - 1) -
            (2 * Real.cos (j * Real.pi / N) ^ 2 - 1) ≠ 0 := by
        have h := hden3 j
        rw [hc2, hcos2] at h
        exact h
      have heq : 4 * (Real.cos (j * Real.pi / N) /
            ((2 * Real.cosh x ^ 2 - 1) -
              (2 * Real.cos (j * Real.pi / N) ^ 2 - 1))) =
          (4 * Real.cos (j * Real.pi / N)) /
            ((2 * Real.cosh x ^ 2 - 1) -
              (2 * Real.cos (j * Real.pi / N) ^ 2 - 1)) := by
        exact (mul_div_assoc _ _ _).symm
      rw [hc2, hcos2, div_sub_div _ _ (hden1 j) (hden2 j), heq,
        div_eq_div_iff (mul_ne_zero (hden1 j) (hden2 j)) hden3']
      ring
    have hsum : A0 - A0' = 4 *
        ∑ j ∈ Finset.range N,
          Real.cos (j * Real.pi / N) /
            (Real.cosh (2 * x) - Real.cos (2 * j * Real.pi / N)) := by
      rw [hA0_def, hA0'_def, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl hterm, Finset.mul_sum]
    rw [hsum, pair_sum_aux N hN x hx]
    have hc2 : Real.cosh (2 * x) - 1 = 2 * Real.sinh x ^ 2 := by
      have h := Real.cosh_sq x
      rw [Real.cosh_two_mul]
      linarith [h]
    rw [hc2]
    field_simp
    ring
  have hA0val : A0 = N * Real.cosh (N * x) /
        (Real.sinh x * Real.sinh (N * x)) + 1 / Real.sinh x ^ 2 := by
    linear_combination (hplus + hminus) / 2
  rw [latticeSum, rhsOne]
  have hterm0 : ∀ j ∈ Finset.range N,
      Real.cos ((0 : ℕ) * (1 * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (1 * j * Real.pi / N)) =
        1 / (Real.cosh x - Real.cos (j * Real.pi / N)) := by
    intro j _
    simp
  rw [Finset.sum_congr rfl hterm0, ← hA0_def, hA0val]
  have hsinhNx : Real.sinh (N * x) ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_pos_iff]
    positivity
  field_simp
  ring_nf


lemma sum_cos_two_aux (N l : ℕ) (hN : 0 < N) (hl0 : 0 < l) (hlN : l < N) :
    (∑ j ∈ Finset.range N, Real.cos (l * (2 * j * Real.pi / N))) = 0 := by
  set r : ℂ := Complex.exp ((l * 2 * Real.pi / N : ℝ) * Complex.I) with hr_def
  have hterm : ∀ j ∈ Finset.range N,
      Real.cos (l * (2 * j * Real.pi / N)) = (r ^ j).re := by
    intro j _
    have hexp : r ^ j =
        Complex.exp ((l * (2 * j * Real.pi / N) : ℝ) * Complex.I) := by
      rw [hr_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm]
  have hsum_re : (∑ j ∈ Finset.range N, (r ^ j).re) =
      (∑ j ∈ Finset.range N, r ^ j).re := by
    rw [Complex.re_sum]
  rw [hsum_re]
  have hrN : r ^ N = 1 := by
    rw [hr_def, ← Complex.exp_nat_mul]
    have harg : (N : ℂ) * ((l * 2 * Real.pi / N : ℝ) * Complex.I) =
        l * (2 * Real.pi * Complex.I) := by
      have hNne : (N : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
      have hNneC : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
      push_cast
      field_simp [hNneC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hr1 : r ≠ 1 := by
    intro hr
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ_def
    have hζ : IsPrimitiveRoot ζ N :=
      Complex.isPrimitiveRoot_exp N (Nat.pos_iff_ne_zero.mp hN)
    have hr_eq : r = ζ ^ l := by
      rw [hr_def, hζ_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hr_eq] at hr
    have hdvd : N ∣ l := (IsPrimitiveRoot.pow_eq_one_iff_dvd hζ l).mp hr
    have := Nat.le_of_dvd hl0 hdvd
    omega
  rw [geom_sum_eq hr1 N, hrN]
  simp

lemma sum_cos_one_aux (N l : ℕ) (hN : 0 < N) (hl0 : 0 < l) (hlN : l < 2 * N) :
    (∑ j ∈ Finset.range N, Real.cos (l * (1 * j * Real.pi / N))) =
      (1 - (-1 : ℝ) ^ l) / 2 := by
  set r : ℂ := Complex.exp ((l * Real.pi / N : ℝ) * Complex.I) with hr_def
  have hterm : ∀ j ∈ Finset.range N,
      Real.cos (l * (1 * j * Real.pi / N)) = (r ^ j).re := by
    intro j _
    have hexp : r ^ j =
        Complex.exp ((l * (1 * j * Real.pi / N) : ℝ) * Complex.I) := by
      rw [hr_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm]
  have hsum_re : (∑ j ∈ Finset.range N, (r ^ j).re) =
      (∑ j ∈ Finset.range N, r ^ j).re := by
    rw [Complex.re_sum]
  rw [hsum_re]
  have hrN : r ^ N = (-1 : ℂ) ^ l := by
    rw [hr_def, ← Complex.exp_nat_mul]
    have harg : (N : ℂ) * ((l * Real.pi / N : ℝ) * Complex.I) =
        l * (Real.pi * Complex.I) := by
      have hNne : (N : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
      have hNneC : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
      push_cast
      field_simp [hNneC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hr1 : r ≠ 1 := by
    intro hr
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) with hζ_def
    have hζ : IsPrimitiveRoot ζ (2 * N) :=
      Complex.isPrimitiveRoot_exp (2 * N) (by omega)
    have hr_eq : r = ζ ^ l := by
      rw [hr_def, hζ_def, ← Complex.exp_nat_mul]
      congr 1
      have hNne : (N : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
      push_cast
      field_simp
    rw [hr_eq] at hr
    have hdvd : 2 * N ∣ l := (IsPrimitiveRoot.pow_eq_one_iff_dvd hζ l).mp hr
    have := Nat.le_of_dvd hl0 hdvd
    omega
  rw [geom_sum_eq hr1 N, hrN]
  by_cases hl_even : Even l
  · have h1 : (-1 : ℂ) ^ l = 1 := Even.neg_one_pow hl_even
    have h2 : (-1 : ℝ) ^ l = 1 := Even.neg_one_pow hl_even
    rw [h1, h2]
    simp
  · have hl_odd : Odd l := Nat.not_even_iff_odd.mp hl_even
    have h1 : (-1 : ℂ) ^ l = -1 := Odd.neg_one_pow hl_odd
    have h2 : (-1 : ℝ) ^ l = -1 := Odd.neg_one_pow hl_odd
    rw [h1, h2]
    have hnorm : Complex.normSq r = 1 := by
      rw [hr_def, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      have h := Real.cos_sq_add_sin_sq (l * Real.pi / N)
      nlinarith [h]
    have hre : r.re ^ 2 + r.im ^ 2 = 1 := by
      rw [Complex.normSq_apply] at hnorm
      nlinarith [hnorm]
    have hre_ne : r.re ≠ 1 := by
      intro hre1
      apply hr1
      apply Complex.ext
      · simp [hre1]
      · have : r.im ^ 2 = 0 := by nlinarith [hre, hre1]
        simp [pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)] at this
        simp [this]
    have heq : ((-1 : ℂ) - 1) / (r - 1) = 2 / (1 - r) := by
      field_simp
      ring
    rw [heq, Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hnorm_sub : Complex.normSq (1 - r) = 2 * (1 - r.re) := by
      rw [Complex.normSq_apply]
      simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
      nlinarith [hre]
    rw [hnorm_sub]
    field_simp [sub_ne_zero.mpr (Ne.symm hre_ne)]
    simp
    ring

lemma lattice_rec_aux (N : ℕ) (hN : 0 < N) (α : ℝ) (l : ℕ) (x : ℝ)
    (hx : 0 < x) :
    latticeSum N α (l + 2) x =
      2 * Real.cosh x * latticeSum N α (l + 1) x - latticeSum N α l x -
        (2 / N) * ∑ j ∈ Finset.range N,
          Real.cos (((l + 1 : ℕ) : ℝ) * (α * j * Real.pi / N)) := by
  have hcosh1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hterm : ∀ j ∈ Finset.range N,
      Real.cos (((l + 2 : ℕ) : ℝ) * (α * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (α * j * Real.pi / N)) =
        2 * Real.cosh x * (Real.cos (((l + 1 : ℕ) : ℝ) * (α * j * Real.pi / N)) /
            (Real.cosh x - Real.cos (α * j * Real.pi / N))) -
          Real.cos (l * (α * j * Real.pi / N)) /
            (Real.cosh x - Real.cos (α * j * Real.pi / N)) -
          2 * Real.cos (((l + 1 : ℕ) : ℝ) * (α * j * Real.pi / N)) := by
    intro j _
    set θ : ℝ := α * j * Real.pi / N with hθ_def
    have hden : Real.cosh x - Real.cos θ ≠ 0 := by
      have h := Real.cos_le_one θ
      exact ne_of_gt (by linarith)
    have hcosid : Real.cos (((l : ℝ) + 2) * θ) + Real.cos (l * θ) =
        2 * Real.cos θ * Real.cos (((l : ℝ) + 1) * θ) := by
      rw [show ((l : ℝ) + 2) * θ = ((l : ℝ) + 1) * θ + θ by ring,
        show (l : ℝ) * θ = ((l : ℝ) + 1) * θ - θ by ring,
        Real.cos_add, Real.cos_sub]
      ring
    have hcast2 : ((l + 2 : ℕ) : ℝ) = (l : ℝ) + 2 := by push_cast; ring
    have hcast1 : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
    rw [hcast2, hcast1]
    field_simp [hden]
    have hcomm : Real.cos (θ * ((l : ℝ) + 1)) =
        Real.cos (((l : ℝ) + 1) * θ) := by rw [mul_comm]
    linear_combination hcosid - 2 * Real.cos θ * hcomm
  rw [latticeSum, latticeSum, latticeSum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set S1 : ℝ := ∑ j ∈ Finset.range N,
    Real.cos (((l + 1 : ℕ) : ℝ) * (α * j * Real.pi / N)) /
      (Real.cosh x - Real.cos (α * j * Real.pi / N)) with hS1_def
  set S0 : ℝ := ∑ j ∈ Finset.range N,
    Real.cos (l * (α * j * Real.pi / N)) /
      (Real.cosh x - Real.cos (α * j * Real.pi / N)) with hS0_def
  set Sc : ℝ := ∑ j ∈ Finset.range N,
    Real.cos (((l + 1 : ℕ) : ℝ) * (α * j * Real.pi / N)) with hSc_def
  field_simp [hNne]

lemma lattice_one_aux (N : ℕ) (hN : 0 < N) (α : ℝ) (x : ℝ) (hx : 0 < x) :
    latticeSum N α 1 x = Real.cosh x * latticeSum N α 0 x - 1 := by
  have hcosh1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hterm : ∀ j ∈ Finset.range N,
      Real.cos ((1 : ℕ) * (α * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (α * j * Real.pi / N)) =
        Real.cosh x * (1 / (Real.cosh x - Real.cos (α * j * Real.pi / N))) - 1 := by
    intro j _
    have hden : Real.cosh x - Real.cos (α * j * Real.pi / N) ≠ 0 := by
      have h := Real.cos_le_one (α * j * Real.pi / N)
      exact ne_of_gt (by linarith)
    simp only [Nat.cast_one, one_mul]
    field_simp [hden]
    ring
  have hterm0 : ∀ j ∈ Finset.range N,
      Real.cos ((0 : ℕ) * (α * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (α * j * Real.pi / N)) =
        1 / (Real.cosh x - Real.cos (α * j * Real.pi / N)) := by
    intro j _
    simp
  rw [latticeSum, latticeSum, Finset.sum_congr rfl hterm,
    Finset.sum_congr rfl hterm0, Finset.sum_sub_distrib, ← Finset.mul_sum]
  set S : ℝ := ∑ j ∈ Finset.range N,
    1 / (Real.cosh x - Real.cos (α * j * Real.pi / N)) with hS_def
  simp [Finset.sum_const, Finset.card_range, hNne]
  field_simp [hNne]

lemma rhs_two_rec_aux (N : ℕ) (hN : 0 < N) (l : ℕ) (x : ℝ) (hx : 0 < x) :
    rhsTwo N (l + 2) x =
      2 * Real.cosh x * rhsTwo N (l + 1) x - rhsTwo N l x := by
  have hsinhx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hsinhN : Real.sinh (N * x / 2) ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_pos_iff]
    positivity
  set A : ℝ := (N / 2 - (l + 1)) * x with hA_def
  have hcoshid : Real.cosh (A - x) + Real.cosh (A + x) =
      2 * Real.cosh x * Real.cosh A := by
    rw [Real.cosh_sub, Real.cosh_add]
    ring
  rw [rhsTwo, rhsTwo, rhsTwo]
  have harg2 : ((N : ℝ) / 2 - ((l + 2 : ℕ) : ℝ)) * x = A - x := by
    rw [hA_def]
    push_cast
    ring
  have harg1 : ((N : ℝ) / 2 - ((l + 1 : ℕ) : ℝ)) * x = A := by
    rw [hA_def]
    push_cast
    ring
  have harg0 : ((N : ℝ) / 2 - l) * x = A + x := by
    rw [hA_def]
    push_cast
    ring
  rw [harg2, harg1, harg0]
  have hden : Real.sinh x * Real.sinh (N * x / 2) ≠ 0 :=
    mul_ne_zero hsinhx hsinhN
  have heq : 2 * Real.cosh x *
        (Real.cosh A / (Real.sinh x * Real.sinh (N * x / 2))) -
        Real.cosh (A + x) / (Real.sinh x * Real.sinh (N * x / 2)) =
      (2 * Real.cosh x * Real.cosh A - Real.cosh (A + x)) /
        (Real.sinh x * Real.sinh (N * x / 2)) := by
    rw [← mul_div_assoc, ← sub_div]
  rw [heq, div_eq_div_iff hden hden]
  linear_combination (Real.sinh x * Real.sinh (N * x / 2)) * hcoshid

lemma rhs_two_one_aux (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 < x) :
    rhsTwo N 1 x = Real.cosh x * rhsTwo N 0 x - 1 := by
  have hsinhx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hsinhN : Real.sinh (N * x / 2) ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_pos_iff]
    positivity
  have hcoshid : Real.cosh (N * x / 2 - x) =
      Real.cosh x * Real.cosh (N * x / 2) -
        Real.sinh x * Real.sinh (N * x / 2) := by
    rw [Real.cosh_sub]
    ring
  rw [rhsTwo, rhsTwo]
  have harg1 : ((N : ℝ) / 2 - ((1 : ℕ) : ℝ)) * x = N * x / 2 - x := by ring
  have harg0 : ((N : ℝ) / 2 - ((0 : ℕ) : ℝ)) * x = N * x / 2 := by ring
  rw [harg1, harg0]
  have hden : Real.sinh x * Real.sinh (N * x / 2) ≠ 0 :=
    mul_ne_zero hsinhx hsinhN
  have heq : Real.cosh x *
        (Real.cosh (N * x / 2) / (Real.sinh x * Real.sinh (N * x / 2))) - 1 =
      (Real.cosh x * Real.cosh (N * x / 2) -
        Real.sinh x * Real.sinh (N * x / 2)) /
        (Real.sinh x * Real.sinh (N * x / 2)) := by
    field_simp [hden]
  rw [heq, div_eq_div_iff hden hden]
  linear_combination (Real.sinh x * Real.sinh (N * x / 2)) * hcoshid

lemma rhs_one_rec_aux (N : ℕ) (hN : 0 < N) (l : ℕ) (x : ℝ) (hx : 0 < x) :
    rhsOne N (l + 2) x =
      2 * Real.cosh x * rhsOne N (l + 1) x - rhsOne N l x -
        (1 - (-1 : ℝ) ^ (l + 1)) / N := by
  have hsinhx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hsinhNx : Real.sinh (N * x) ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_pos_iff]
    positivity
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hcosh_half : Real.cosh (x / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  set A : ℝ := (N - (l + 1)) * x with hA_def
  have hcoshid : Real.cosh (A - x) + Real.cosh (A + x) =
      2 * Real.cosh x * Real.cosh A := by
    rw [Real.cosh_sub, Real.cosh_add]
    ring
  have hcosh_half_sq : Real.cosh (x / 2) ^ 2 = (Real.cosh x + 1) / 2 := by
    have h := Real.cosh_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have h3 := Real.cosh_sq (x / 2)
    nlinarith [h, h3]
  have hsinh_sq : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    have h := Real.cosh_sq x
    linarith [h]
  have hMrec : Real.cosh (A - x) / (Real.sinh x * Real.sinh (N * x)) =
      2 * Real.cosh x * (Real.cosh A / (Real.sinh x * Real.sinh (N * x))) -
        Real.cosh (A + x) / (Real.sinh x * Real.sinh (N * x)) := by
    have hden : Real.sinh x * Real.sinh (N * x) ≠ 0 :=
      mul_ne_zero hsinhx hsinhNx
    have heq : 2 * Real.cosh x *
          (Real.cosh A / (Real.sinh x * Real.sinh (N * x))) -
          Real.cosh (A + x) / (Real.sinh x * Real.sinh (N * x)) =
        (2 * Real.cosh x * Real.cosh A - Real.cosh (A + x)) /
          (Real.sinh x * Real.sinh (N * x)) := by
      rw [← mul_div_assoc, ← sub_div]
    rw [heq, div_eq_div_iff hden hden]
    linear_combination (Real.sinh x * Real.sinh (N * x)) * hcoshid
  have hErec : (1 / Real.sinh x ^ 2 +
        (1 - (-1 : ℝ) ^ l) / (4 * Real.cosh (x / 2) ^ 2)) / N =
      2 * Real.cosh x * ((1 / Real.sinh x ^ 2 +
        (1 - -(-1 : ℝ) ^ l) / (4 * Real.cosh (x / 2) ^ 2)) / N) -
        (1 / Real.sinh x ^ 2 +
          (1 - (-1 : ℝ) ^ l) / (4 * Real.cosh (x / 2) ^ 2)) / N -
        (1 - -(-1 : ℝ) ^ l) / N := by
    field_simp [hsinhx, hcosh_half, hNne]
    ring_nf
    have hcosh_half_sq' : Real.cosh (x * (1 / 2)) ^ 2 =
        (Real.cosh x + 1) / 2 := by
      have harg : x * (1 / 2) = x / 2 := by ring
      rw [harg]
      exact hcosh_half_sq
    simp only [hsinh_sq, hcosh_half_sq']
    ring
  rw [rhsOne, rhsOne, rhsOne]
  have harg2 : ((N : ℝ) - ((l + 2 : ℕ) : ℝ)) * x = A - x := by
    rw [hA_def]
    push_cast
    ring
  have harg1 : ((N : ℝ) - ((l + 1 : ℕ) : ℝ)) * x = A := by
    rw [hA_def]
    push_cast
    ring
  have harg0 : ((N : ℝ) - l) * x = A + x := by
    rw [hA_def]
    push_cast
    ring
  have hpow2 : (-1 : ℝ) ^ (l + 2) = (-1 : ℝ) ^ l := by
    rw [pow_add]
    norm_num
  have hpow1 : (-1 : ℝ) ^ (l + 1) = -(-1 : ℝ) ^ l := by
    rw [pow_add]
    norm_num
  rw [harg2, harg1, harg0, hpow2, hpow1]
  linarith [hMrec, hErec]

lemma rhs_one_one_aux (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 < x) :
    rhsOne N 1 x = Real.cosh x * rhsOne N 0 x - 1 := by
  have hsinhx : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
  have hsinhNx : Real.sinh (N * x) ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_pos_iff]
    positivity
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hcosh_half : Real.cosh (x / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hcoshid : Real.cosh (N * x - x) =
      Real.cosh x * Real.cosh (N * x) - Real.sinh x * Real.sinh (N * x) := by
    rw [Real.cosh_sub]
    ring
  have hcosh_half_sq : Real.cosh (x / 2) ^ 2 = (Real.cosh x + 1) / 2 := by
    have h := Real.cosh_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have h3 := Real.cosh_sq (x / 2)
    nlinarith [h, h3]
  have hsinh_sq : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    have h := Real.cosh_sq x
    linarith [h]
  have hM : Real.cosh (N * x - x) / (Real.sinh x * Real.sinh (N * x)) =
      Real.cosh x * (Real.cosh (N * x) / (Real.sinh x * Real.sinh (N * x))) - 1 := by
    have hden : Real.sinh x * Real.sinh (N * x) ≠ 0 :=
      mul_ne_zero hsinhx hsinhNx
    have heq : Real.cosh x *
          (Real.cosh (N * x) / (Real.sinh x * Real.sinh (N * x))) - 1 =
        (Real.cosh x * Real.cosh (N * x) -
          Real.sinh x * Real.sinh (N * x)) /
          (Real.sinh x * Real.sinh (N * x)) := by
      field_simp [hden]
    rw [heq, div_eq_div_iff hden hden]
    linear_combination (Real.sinh x * Real.sinh (N * x)) * hcoshid
  have hE : (1 / Real.sinh x ^ 2 +
        (1 - (-1 : ℝ) ^ 1) / (4 * Real.cosh (x / 2) ^ 2)) / N =
      Real.cosh x * ((1 / Real.sinh x ^ 2 +
        (1 - (-1 : ℝ) ^ 0) / (4 * Real.cosh (x / 2) ^ 2)) / N) := by
    norm_num
    field_simp [hsinhx, hcosh_half, hNne]
    ring_nf
    have hcosh_half_sq' : Real.cosh (x * (1 / 2)) ^ 2 =
        (Real.cosh x + 1) / 2 := by
      have harg : x * (1 / 2) = x / 2 := by ring
      rw [harg]
      exact hcosh_half_sq
    simp only [hsinh_sq, hcosh_half_sq']
    ring
  rw [rhsOne, rhsOne]
  have harg1 : ((N : ℝ) - ((1 : ℕ) : ℝ)) * x = N * x - x := by ring
  have harg0 : ((N : ℝ) - ((0 : ℕ) : ℝ)) * x = N * x := by ring
  rw [harg1, harg0]
  linarith [hM, hE]

lemma pole_aux (N : ℕ) (hN : 0 < N) (α : ℝ) (hα : α = 1 ∨ α = 2) (l : ℕ) :
    Tendsto (latticeSum N α l) (𝓝[>] 0) atTop := by
  have hαpos : 0 < α := by rcases hα with rfl | rfl <;> norm_num
  have hαle : α ≤ 2 := by rcases hα with rfl | rfl <;> norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  set C : ℝ := ∑ j ∈ Finset.range N \ {0},
    1 / (1 - Real.cos (α * j * Real.pi / N)) with hC_def
  have hbound : ∀ x : ℝ, 0 < x →
      (1 / N) * (1 / (Real.cosh x - 1) - C) ≤ latticeSum N α l x := by
    intro x hx
    have hcosh1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx)
    have hterm : ∀ j ∈ Finset.range N \ {0},
        -(1 / (1 - Real.cos (α * j * Real.pi / N))) ≤
          Real.cos (l * (α * j * Real.pi / N)) /
            (Real.cosh x - Real.cos (α * j * Real.pi / N)) := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hjN : j < N := Finset.mem_range.mp hj.1
      have hj0 : j ≠ 0 := by
        intro h
        apply hj.2
        rw [h]
        exact Finset.mem_singleton_self 0
      have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
      set θ : ℝ := α * j * Real.pi / N with hθ_def
      have hθpos : 0 < θ := by
        rw [hθ_def]
        positivity
      have hθlt : θ < 2 * Real.pi := by
        rw [hθ_def, div_lt_iff₀ hNpos]
        have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
        have h1 : α * j ≤ 2 * j :=
          mul_le_mul_of_nonneg_right hαle hjpos.le
        have h2 : α * j * Real.pi ≤ 2 * j * Real.pi :=
          mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
        have h3 : 2 * j * Real.pi < 2 * Real.pi * N := by
          have h4 : (2 : ℝ) * j < 2 * N := by linarith [hjN']
          calc 2 * j * Real.pi = (2 * j) * Real.pi := by ring
            _ < (2 * N) * Real.pi :=
              mul_lt_mul_of_pos_right h4 Real.pi_pos
            _ = 2 * Real.pi * N := by ring
        linarith [h2, h3]
      have hcoslt : Real.cos θ < 1 := by
        rcases lt_or_eq_of_le (Real.cos_le_one θ) with h | h
        · exact h
        · exfalso
          obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).mp h
          have hn0 : 0 < n := by
            by_contra hc
            push_neg at hc
            have : (n : ℝ) ≤ 0 := by exact_mod_cast hc
            nlinarith [Real.pi_pos, hθpos]
          have hn1 : n < 1 := by
            by_contra hc
            push_neg at hc
            have : (1 : ℝ) ≤ n := by exact_mod_cast hc
            nlinarith [Real.pi_pos, hθlt]
          omega
      have hden2 : 0 < 1 - Real.cos θ := by linarith
      have hden1 : 0 < Real.cosh x - Real.cos θ := by
        have h := Real.cos_le_one θ
        linarith
      have hle1 : (-1 : ℝ) / (Real.cosh x - Real.cos θ) ≤
          Real.cos (l * θ) / (Real.cosh x - Real.cos θ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.neg_one_le_cos _)
          (inv_nonneg.mpr hden1.le)
      have hle2 : (1 : ℝ) / (Real.cosh x - Real.cos θ) ≤
          1 / (1 - Real.cos θ) :=
        one_div_le_one_div_of_le hden2 (by linarith [Real.one_le_cosh x])
      calc -(1 / (1 - Real.cos θ))
          ≤ -(1 / (Real.cosh x - Real.cos θ)) := by linarith [hle2]
        _ = (-1 : ℝ) / (Real.cosh x - Real.cos θ) := by ring
        _ ≤ Real.cos (l * θ) / (Real.cosh x - Real.cos θ) := hle1
    have hsum : ∑ j ∈ Finset.range N,
        Real.cos (l * (α * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (α * j * Real.pi / N)) =
        1 / (Real.cosh x - 1) + ∑ j ∈ Finset.range N \ {0},
          Real.cos (l * (α * j * Real.pi / N)) /
            (Real.cosh x - Real.cos (α * j * Real.pi / N)) := by
      rw [← Finset.erase_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN)]
      congr 1
      simp
    have hrest : -C ≤ ∑ j ∈ Finset.range N \ {0},
        Real.cos (l * (α * j * Real.pi / N)) /
          (Real.cosh x - Real.cos (α * j * Real.pi / N)) := by
      have h := Finset.sum_le_sum hterm
      rw [Finset.sum_neg_distrib] at h
      have hCeq : (∑ j ∈ Finset.range N \ {0},
          1 / (1 - Real.cos (α * j * Real.pi / N))) = C := rfl
      rw [hCeq] at h
      exact h
    rw [latticeSum, hsum, le_div_iff₀ hNpos]
    have heq : (1 / N) * (1 / (Real.cosh x - 1) - C) * N =
        1 / (Real.cosh x - 1) - C := by
      field_simp
    rw [heq]
    linarith [hrest]
  have htend1 : Tendsto (fun x : ℝ => Real.cosh x - 1) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous fun x : ℝ => Real.cosh x - 1 :=
        Real.continuous_cosh.sub continuous_const
      have h0 : Tendsto (fun x : ℝ => Real.cosh x - 1) (𝓝 0) (𝓝 0) := by
        have h := hcont.tendsto 0
        simpa using h
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      have h1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx0)
      exact sub_pos.mpr h1
  have htend2 : Tendsto (fun x : ℝ => 1 / (Real.cosh x - 1)) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.comp htend1
    simpa only [Function.comp_def, one_div] using h
  have htend3 : Tendsto (fun x : ℝ => (1 / N) * (1 / (Real.cosh x - 1) - C))
      (𝓝[>] 0) atTop := by
    have hsub := Filter.tendsto_atTop_add_const_right (𝓝[>] 0) (-C) htend2
    have hmul := hsub.const_mul_atTop (show (0 : ℝ) < 1 / N by positivity)
    convert hmul using 1
  have hev : ∀ᶠ x in 𝓝[>] 0,
      (1 / N) * (1 / (Real.cosh x - 1) - C) ≤ latticeSum N α l x :=
    eventually_of_mem self_mem_nhdsWithin fun x hx => hbound x hx
  exact tendsto_atTop_mono' (𝓝[>] 0) hev htend3

theorem prove_claim_2 : claim_2 := by
  intro N hN
  have key1 : ∀ l : ℕ, l < 2 * N → ∀ x : ℝ, 0 < x →
      latticeSum N 1 l x = rhsOne N l x := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl x hx
      match l, ih with
      | 0, _ => exact base_one_aux N hN x hx
      | 1, _ =>
        have h1 := lattice_one_aux N hN 1 x hx
        have h0 := base_one_aux N hN x hx
        have hr := rhs_one_one_aux N hN x hx
        rw [h1, h0, hr]
      | (m + 2), ih =>
        have hm : m < 2 * N := by omega
        have hm1 : m + 1 < 2 * N := by omega
        have h0 := ih m (by omega) hm x hx
        have h1 := ih (m + 1) (by omega) hm1 x hx
        have hrec := lattice_rec_aux N hN 1 m x hx
        simp only [one_mul] at hrec
        have hsum := sum_cos_one_aux N (m + 1) hN (by omega) hm1
        simp only [one_mul] at hsum
        have hr := rhs_one_rec_aux N hN m x hx
        have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
        have hcorr : (2 / N) * ∑ j ∈ Finset.range N,
            Real.cos (((m + 1 : ℕ) : ℝ) * (j * Real.pi / N)) =
            (1 - (-1 : ℝ) ^ (m + 1)) / N := by
          rw [hsum]
          field_simp
        rw [hrec, h1, h0, hr, hcorr]
  have key2 : ∀ l : ℕ, l < N → ∀ x : ℝ, 0 < x →
      latticeSum N 2 l x = rhsTwo N l x := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl x hx
      match l, ih with
      | 0, _ => exact base_two_aux N hN x hx
      | 1, _ =>
        have h1 := lattice_one_aux N hN 2 x hx
        have h0 := base_two_aux N hN x hx
        have hr := rhs_two_one_aux N hN x hx
        rw [h1, h0, hr]
      | (m + 2), ih =>
        have hm : m < N := by omega
        have hm1 : m + 1 < N := by omega
        have h0 := ih m (by omega) hm x hx
        have h1 := ih (m + 1) (by omega) hm1 x hx
        have hrec := lattice_rec_aux N hN 2 m x hx
        have hsum := sum_cos_two_aux N (m + 1) hN (by omega) hm1
        have hr := rhs_two_rec_aux N hN m x hx
        rw [hsum] at hrec
        simp at hrec
        rw [hrec, h1, h0, hr]
  constructor
  · intro l hl
    refine ⟨key1 l hl, pole_aux N hN 1 (Or.inl rfl) l, ?_⟩
    exact Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin
      fun x hx => key1 l hl x hx) (pole_aux N hN 1 (Or.inl rfl) l)
  · intro l hl
    refine ⟨key2 l hl, pole_aux N hN 2 (Or.inr rfl) l, ?_⟩
    exact Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin
      fun x hx => key2 l hl x hx) (pole_aux N hN 2 (Or.inr rfl) l)

end Sub.S9466
