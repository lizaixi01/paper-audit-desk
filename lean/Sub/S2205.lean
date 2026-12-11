import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2205

open scoped BigOperators

private lemma exists_vec_between {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) (l u : ι → ℕ) (D : ℕ),
      (∀ j, l j ≤ u j) → ∑ j, l j ≤ D → D ≤ ∑ j, u j → D - ∑ j, l j = m →
      ∃ v : ι → ℕ, (∀ j, l j ≤ v j ∧ v j ≤ u j) ∧ ∑ j, v j = D := by
  intro m
  induction m with
  | zero =>
    intro l u D hlu hsuml _ hm
    refine ⟨l, fun j => ⟨le_rfl, hlu j⟩, by omega⟩
  | succ m ih =>
    intro l u D hlu hsuml hsumu hm
    have hlt : ∑ j, l j < ∑ j, u j := by omega
    have hex : ∃ j₀ : ι, l j₀ < u j₀ := by
      by_contra hnone
      push Not at hnone
      have : ∑ j, u j ≤ ∑ j, l j := Finset.sum_le_sum fun j _ => hnone j
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    let l' : ι → ℕ := Function.update l j₀ (l j₀ + 1)
    have hl'u : ∀ j, l' j ≤ u j := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [l']; omega
      · simp [l', hj, hlu j]
    have hsum_l' : ∑ j, l' j = ∑ j, l j + 1 := by
      rw [← Finset.add_sum_erase Finset.univ l' (Finset.mem_univ j₀),
          ← Finset.add_sum_erase Finset.univ l (Finset.mem_univ j₀)]
      have hl'j₀ : l' j₀ = l j₀ + 1 := by simp [l']
      have hrest : ∑ j ∈ Finset.univ.erase j₀, l' j = ∑ j ∈ Finset.univ.erase j₀, l j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [l', Finset.ne_of_mem_erase hj]
      rw [hl'j₀, hrest]
      ring
    have hm' : D - ∑ j, l' j = m := by omega
    obtain ⟨v, hv_bnd, hv_sum⟩ := ih l' u D hl'u (by omega) hsumu hm'
    refine ⟨v, fun j => ⟨?_, (hv_bnd j).2⟩, hv_sum⟩
    have hj_le : l j ≤ l' j := by
      by_cases hj : j = j₀
      · subst hj; simp [l']
      · simp [l', hj]
    exact hj_le.trans (hv_bnd j).1

private lemma monomOf_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (u v : ι → ℕ) :
    Audit.A1673.monomOf K (fun j => u j + v j) =
      Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
  unfold Audit.A1673.monomOf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_add]

private lemma ideal_span_pow_le {n d k : ℕ} (K : Type) [Field K] (a : Fin n → ℕ)
    (hk : 1 ≤ k) :
    (Audit.A1673.veroneseIdeal K d a) ^ k ≤
      Audit.A1673.veroneseIdeal K (k * d) (fun i => k * a i) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨f, ⟨u, hua, hsu, rfl⟩, g, ⟨v, hva, hsv, rfl⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, ← monomOf_add]
    refine Ideal.subset_span ⟨fun j => u j + v j, ?_, ?_, rfl⟩
    · intro j; have := hua j; have := hva j; dsimp only at *; rw [add_mul, one_mul]; omega
    · rw [Finset.sum_add_distrib, hsu, hsv, add_mul, one_mul]

private lemma le_ideal_span_pow {n d k : ℕ} (K : Type) [Field K] (a : Fin n → ℕ)
    (hk : 1 ≤ k) :
    Audit.A1673.veroneseIdeal K (k * d) (fun i => k * a i) ≤
      (Audit.A1673.veroneseIdeal K d a) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    rw [Ideal.span_le]
    rintro f ⟨w, hwa, hsw, rfl⟩
    let l : Fin n → ℕ := fun j => w j - k * a j
    let u : Fin n → ℕ := fun j => min (w j) (a j)
    have hlu : ∀ j, l j ≤ u j := by
      intro j
      have := hwa j
      dsimp only at this
      rw [add_mul, one_mul] at this
      dsimp [l, u]
      omega
    have hkl : ∀ j, (k + 1) * l j ≤ w j := by
      intro j
      have := hwa j
      dsimp only at this
      rw [add_mul, one_mul] at this
      dsimp [l]
      by_cases h : w j ≤ k * a j
      · rw [Nat.sub_eq_zero_of_le h, mul_zero]; exact Nat.zero_le _
      · have hle : k * a j ≤ w j := Nat.le_of_not_le h
        have hm : w j - k * a j ≤ a j := by omega
        calc (k + 1) * (w j - k * a j) = k * (w j - k * a j) + (w j - k * a j) := by ring
          _ ≤ k * a j + (w j - k * a j) := Nat.add_le_add_right (Nat.mul_le_mul_left k hm) _
          _ = w j := by omega
    have hsum_l : ∑ j, l j ≤ d := by
      have h1 : (k + 1) * ∑ j, l j ≤ (k + 1) * d := by
        calc (k + 1) * ∑ j, l j = ∑ j, (k + 1) * l j := Finset.mul_sum _ _ _
          _ ≤ ∑ j, w j := Finset.sum_le_sum fun j _ => hkl j
          _ = (k + 1) * d := hsw
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
    have hku : ∀ j, w j ≤ (k + 1) * u j := by
      intro j
      have := hwa j
      dsimp only at this
      rw [add_mul, one_mul] at this
      dsimp [u]
      rcases le_total (w j) (a j) with h | h
      · rw [min_eq_left h]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      · rw [min_eq_right h]; nlinarith
    have hsum_u : d ≤ ∑ j, u j := by
      have h1 : (k + 1) * d ≤ (k + 1) * ∑ j, u j := by
        calc (k + 1) * d = ∑ j, w j := hsw.symm
          _ ≤ ∑ j, (k + 1) * u j := Finset.sum_le_sum fun j _ => hku j
          _ = (k + 1) * ∑ j, u j := (Finset.mul_sum _ _ _).symm
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
    obtain ⟨v, hv_bnd, hv_sum⟩ := exists_vec_between (d - ∑ j, l j) l u d hlu hsum_l hsum_u rfl
    let w' : Fin n → ℕ := fun j => w j - v j
    have hw_eq : ∀ j, w' j + v j = w j := fun j => by
      have h1 : v j ≤ u j := (hv_bnd j).2
      have h2 : u j ≤ w j := min_le_left _ _
      exact Nat.sub_add_cancel (h1.trans h2)
    have hmon : Audit.A1673.monomOf K w = Audit.A1673.monomOf K w' * Audit.A1673.monomOf K v := by
      rw [← monomOf_add]
      congr 1
      ext j
      exact (hw_eq j).symm
    have hmem_w' : Audit.A1673.monomOf K w' ∈
        Audit.A1673.veroneseIdeal K (k * d) (fun i => k * a i) := by
      unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
      refine Ideal.subset_span ⟨w', ?_, ?_, rfl⟩
      · intro j
        have h1 : l j ≤ v j := (hv_bnd j).1
        dsimp [w', l] at h1 ⊢
        omega
      · have hadd : ∑ j, w' j + ∑ j, v j = ∑ j, w j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hw_eq j
        rw [hv_sum, hsw, Nat.succ_mul] at hadd
        omega
    have hmem_v : Audit.A1673.monomOf K v ∈ Audit.A1673.veroneseIdeal K d a := by
      unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
      exact Ideal.subset_span ⟨v, fun j => (hv_bnd j).2.trans (min_le_right _ _), hv_sum, rfl⟩
    rw [SetLike.mem_coe, hmon, pow_succ]
    exact Ideal.mul_mem_mul (ih hmem_w') hmem_v

theorem solution : Audit.A1673.claim_11 := by
  intro n d K _ a hn hd hda
  refine ⟨fun k hk => le_antisymm (ideal_span_pow_le K a hk) (le_ideal_span_pow K a hk), ?_⟩
  intro i b_i hb_i
  obtain ⟨⟨u₀, hu₀a, hu₀sum, hu₀eq⟩, hmax⟩ := hb_i
  have hbi_le_a : b_i ≤ a i := hu₀eq ▸ hu₀a i
  have hbi_le_d : b_i ≤ d := by
    rw [← hu₀eq, ← hu₀sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let ι' := {j : Fin n // j ∉ ({i} : Finset (Fin n))}
  let a' : ι' → ℕ := fun j => a j.val
  let e : ι' ≃ {j : Fin n // j ≠ i} :=
    ⟨fun j => ⟨j.1, by simpa using j.2⟩, fun j => ⟨j.1, by simpa using j.2⟩,
     fun j => Subtype.ext rfl, fun j => Subtype.ext rfl⟩
  let e_erase : ι' ≃ ↥(Finset.univ.erase i) :=
    ⟨fun j => ⟨j.1, Finset.mem_erase.mpr ⟨by simpa using j.2, Finset.mem_univ _⟩⟩,
     fun j => ⟨j.1, by simp [Finset.ne_of_mem_erase j.2]⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  have hsubst_monom : ∀ u : Fin n → ℕ,
      Audit.A1673.substHom K ({i} : Finset (Fin n)) (Audit.A1673.monomOf K u) =
        Audit.A1673.monomOf K (fun j : ι' => u j.val) := by
    intro u
    unfold Audit.A1673.substHom Audit.A1673.monomOf
    rw [map_prod]
    have hsplit : ∀ f : Fin n → MvPolynomial ι' K,
        ∏ j : Fin n, f j = f i * ∏ j : ι', f j.val := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      congr 1
      symm
      rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      exact Fintype.prod_equiv e_erase _ _ fun j => rfl
    rw [hsplit]
    have hi_val : (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : j ∈ ({i} : Finset (Fin n)) then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨j, h⟩))
        ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ u i) = 1 := by
      simp
    rw [hi_val, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.1 ≠ i := by simpa using j.2
    simp [hj]
  apply le_antisymm
  · unfold Audit.A1673.substSet
    rw [Ideal.map_le_iff_le_comap]
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    rw [Ideal.span_le]
    rintro _ ⟨u, hua, hsum, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hsubst_monom]
    have hui_le : u i ≤ b_i := hmax ⟨u, hua, hsum, rfl⟩
    let u' : ι' → ℕ := fun j => u j.val
    have hsum_u' : ∑ j : ι', u' j = d - u i := by
      have htot : u i + ∑ j : ι', u' j = d := by
        rw [← hsum, ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
        congr 1
        rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
        exact Fintype.sum_equiv e_erase _ _ fun j => rfl
      omega
    have hu'_ge : d - b_i ≤ ∑ j : ι', u' j := by omega
    obtain ⟨v, hv_bnd, hv_sum⟩ :=
      exists_vec_between (d - b_i) (fun _ => 0) u' (d - b_i) (fun _ => Nat.zero_le _)
        (by simp) hu'_ge (by simp)
    let r : ι' → ℕ := fun j => u' j - v j
    have hu'_eq : u' = fun j => v j + r j := by
      ext j
      exact (Nat.add_sub_cancel' (hv_bnd j).2).symm
    rw [show Audit.A1673.monomOf K (fun j : ι' => u j.val) =
        Audit.A1673.monomOf K v * Audit.A1673.monomOf K r by
      rw [← monomOf_add]; congr 1]
    refine Ideal.mul_mem_right _ _ ?_
    exact Ideal.subset_span ⟨v, fun j => (hv_bnd j).2.trans (hua j.val), hv_sum, rfl⟩
  · unfold Audit.A1673.veroneseIdealOn
    rw [Ideal.span_le]
    rintro _ ⟨v, hva', hsumv, rfl⟩
    let u : Fin n → ℕ := fun k => if h : k = i then b_i else v ⟨k, by simp [h]⟩
    have hua : ∀ k, u k ≤ a k := by
      intro k
      by_cases h : k = i
      · subst h; simpa [u] using hbi_le_a
      · simp [u, h]; exact hva' ⟨k, by simp [h]⟩
    have hsumu : ∑ k : Fin n, u k = d := by
      rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
      have hui : u i = b_i := by simp [u]
      have hrest : ∑ k ∈ Finset.univ.erase i, u k = ∑ j : ι', v j := by
        symm
        rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
        refine Fintype.sum_equiv e_erase _ (fun k => u k.1) fun j => ?_
        have hj : j.1 ≠ i := by simpa using j.2
        dsimp [u, e_erase]
        split_ifs with h
        · exact absurd h hj
        · rfl
      rw [hui, hrest, hsumv]
      omega
    have hu_in : Audit.A1673.monomOf K u ∈ Audit.A1673.veroneseIdeal K d a := by
      unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
      exact Ideal.subset_span ⟨u, hua, hsumu, rfl⟩
    have himg : Audit.A1673.substHom K ({i} : Finset (Fin n)) (Audit.A1673.monomOf K u) =
        Audit.A1673.monomOf K v := by
      rw [hsubst_monom]
      congr 1
      ext j
      have hj : j.val ≠ i := by simpa using j.2
      simp [u, hj]
    rw [SetLike.mem_coe, ← himg]
    exact Ideal.mem_map_of_mem _ hu_in

end Sub.S2205
