import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2208

private lemma monomOf_add {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (u v : ι → ℕ) :
    Audit.A1673.monomOf K (fun i => u i + v i) =
      Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
  unfold Audit.A1673.monomOf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_add]

private lemma substSet_single_polymatroidal {n : ℕ} (K : Type) [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (i : Fin n)
    (hI : Audit.A1673.isPolymatroidalOn I) :
    Audit.A1673.isPolymatroidalOn (Audit.A1673.substSet K ({i} : Finset (Fin n)) I) := by
  classical
  rcases hI with ⟨d, B, hBne, hdeg, hexch, rfl⟩
  let ι' := {j : Fin n // j ∉ ({i} : Finset (Fin n))}
  let e_erase : ι' ≃ ↥(Finset.univ.erase i) :=
    ⟨fun j => ⟨j.1, Finset.mem_erase.mpr ⟨by simpa using j.2, Finset.mem_univ _⟩⟩,
     fun j => ⟨j.1, by simp [Finset.ne_of_mem_erase j.2]⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  have hfin : {m : ℕ | ∃ u ∈ B, u i = m}.Finite :=
    (Set.finite_le_nat d).subset fun m ⟨u, hu, hm⟩ => by
      rw [← hm, ← hdeg u hu]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let S_bi : Finset ℕ := hfin.toFinset
  have hSne : S_bi.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hBne
    exact ⟨u₀ i, hfin.mem_toFinset.mpr ⟨u₀, hu₀, rfl⟩⟩
  let b_i : ℕ := S_bi.max' hSne
  have hb_mem : b_i ∈ S_bi := Finset.max'_mem S_bi hSne
  obtain ⟨w₀, hw₀, hw₀_i⟩ := hfin.mem_toFinset.mp hb_mem
  have hbi_max : ∀ u ∈ B, u i ≤ b_i := fun u hu =>
    Finset.le_max' S_bi (u i) (hfin.mem_toFinset.mpr ⟨u, hu, rfl⟩)
  let B' : Set (ι' → ℕ) :=
    {u' : ι' → ℕ | ∃ u ∈ B, u i = b_i ∧ u' = fun k : ι' => u k.val}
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
  refine ⟨d - b_i, B', ?_, ?_, ?_, ?_⟩
  · exact ⟨fun k => w₀ k.val, w₀, hw₀, hw₀_i, rfl⟩
  · rintro _ ⟨u, hu, hui, rfl⟩
    dsimp only
    have htot : u i + ∑ k : ι', u k.val = d := by
      rw [← hdeg u hu, ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
      exact Fintype.sum_equiv e_erase _ _ fun j => rfl
    rw [hui] at htot
    dsimp only [ι'] at htot
    exact Nat.eq_sub_of_add_eq' htot
  · rintro _ ⟨u, hu, hui, rfl⟩ _ ⟨v, hv, hvi, rfl⟩ k' hk'
    have hlt : v k'.val < u k'.val := hk'
    obtain ⟨j, hujv, hnext⟩ := hexch u hu v hv k'.val hlt
    have hji : j ≠ i := by
      intro h
      subst h
      omega
    have hk'i : k'.val ≠ i := by simpa using k'.2
    let j' : ι' := ⟨j, by simp [hji]⟩
    refine ⟨j', hujv, ?_⟩
    refine ⟨fun t => u t + (if t = j then 1 else 0) - (if t = k'.val then 1 else 0), hnext, ?_, ?_⟩
    · simp [hji.symm, hk'i.symm, hui]
    · ext t
      simp [j', Subtype.ext_iff]
  · apply le_antisymm
    · unfold Audit.A1673.substSet
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, hsubst_monom]
      have hdom : ∀ s : ℕ, ∀ w ∈ B, w i = b_i →
          (∑ k : ι', (w k.val - u k.val)) = s →
          ∃ w' ∈ B, w' i = b_i ∧ ∀ k : ι', w' k.val ≤ u k.val := by
        intro s
        induction s with
        | zero =>
          intro w hw hwi hs
          refine ⟨w, hw, hwi, fun k => ?_⟩
          have h0 : w k.val - u k.val = 0 :=
            Finset.sum_eq_zero_iff.mp hs k (Finset.mem_univ k)
          omega
        | succ s ih =>
          intro w hw hwi hs
          by_cases hle : ∀ k : ι', w k.val ≤ u k.val
          · exact ⟨w, hw, hwi, hle⟩
          · push Not at hle
            obtain ⟨r, hr⟩ := hle
            obtain ⟨j, hwju, hw₁⟩ := hexch w hw u hu r.val hr
            have hji : j ≠ i := by
              intro h
              subst h
              have := hbi_max u hu
              omega
            have hri : r.val ≠ i := by simpa using r.2
            have hrj : r.val ≠ j := by
              intro h
              subst h
              omega
            let w₁ : Fin n → ℕ := fun t => w t + (if t = j then 1 else 0) - (if t = r.val then 1 else 0)
            have hw₁_i : w₁ i = b_i := by simp [w₁, hji.symm, hri.symm, hwi]
            let j' : ι' := ⟨j, by simp [hji]⟩
            have hdiff_sum : ∑ k : ι', (w₁ k.val - u k.val) = s := by
              have hterm : ∀ k : ι',
                  (w₁ k.val - u k.val) + (if k = r then 1 else 0) = w k.val - u k.val := by
                intro k
                by_cases hkr : k = r
                · subst hkr
                  have : k.val ≠ j := hrj
                  simp [w₁, this]
                  omega
                · by_cases hkj : k = j'
                  · subst hkj
                    have : j' ≠ r := fun h => hrj (congrArg Subtype.val h).symm
                    simp [w₁, j', this]
                    omega
                  · have h1 : k.val ≠ j := fun h => hkj (Subtype.ext h)
                    have h2 : k.val ≠ r.val := fun h => hkr (Subtype.ext h)
                    simp [w₁, h1, h2, hkr]
              have hsum_eq := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hterm k
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_eq
              simp only [Finset.mem_univ, ↓reduceIte] at hsum_eq
              omega
            exact ih w₁ hw₁ hw₁_i hdiff_sum
      obtain ⟨w', hw', hw'_i, hw'_le⟩ := hdom _ w₀ hw₀ hw₀_i rfl
      let q : ι' → ℕ := fun k => u k.val - w' k.val
      have hu_eq : (fun k : ι' => u k.val) = fun k => w' k.val + q k := by
        ext k
        have := hw'_le k
        dsimp [q]
        omega
      rw [hu_eq, monomOf_add]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
      exact ⟨fun k => w' k.val, ⟨w', hw', hw'_i, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, _, rfl⟩, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← hsubst_monom]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨u, hu, rfl⟩)

theorem solution : Audit.A1673.claim_1 := by
  intro n K _ I i hI
  exact substSet_single_polymatroidal K I i hI

end Sub.S2208
