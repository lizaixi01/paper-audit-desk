import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2219

private lemma ideal_map_prod {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {ι : Type*} (s : Finset ι) (g : ι → Ideal A) :
    Ideal.map f (∏ i ∈ s, g i) = ∏ i ∈ s, Ideal.map f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Ideal.map_mul, ih, Finset.prod_insert ha]

private lemma map_monomPrime_evalH {n : ℕ} (K : Type) [Field K]
    (H G : Finset (Fin n)) (k : ℕ) (hG : 0 < k → G.Nonempty) :
    let ψ : MvPolynomial (Fin n) K →+* Polynomial K :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => if i ∈ H then Polynomial.X else 1)
    Ideal.map ψ ((Audit.A1673.monomPrime K G) ^ k) =
      if G ⊆ H then Ideal.span {Polynomial.X ^ k} else ⊤ := by
  intro ψ
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    split_ifs <;> simp [Ideal.span_singleton_one]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    by_cases hGH : G ⊆ H
    · simp only [hGH, ↓reduceIte]
      have himg : Ideal.map ψ (Audit.A1673.monomPrime K G) = Ideal.span {Polynomial.X} := by
        apply le_antisymm
        · rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, hiG, rfl⟩, rfl⟩
          change MvPolynomial.eval₂ Polynomial.C (fun i => if i ∈ H then Polynomial.X else 1)
            (MvPolynomial.X i) ∈ Ideal.span {Polynomial.X}
          rw [MvPolynomial.eval₂_X]
          simp only [hGH hiG, ↓reduceIte]
          exact Ideal.subset_span (Set.mem_singleton _)
        · rw [Ideal.span_le]
          rintro _ rfl
          obtain ⟨i, hiG⟩ := hG hk_pos
          rw [SetLike.mem_coe]
          have hi_mem : MvPolynomial.X i ∈ Audit.A1673.monomPrime K G := by
            rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn]
            exact Ideal.subset_span ⟨i, hiG, rfl⟩
          have hmem := Ideal.mem_map_of_mem ψ hi_mem
          change MvPolynomial.eval₂ Polynomial.C (fun i => if i ∈ H then Polynomial.X else 1)
            (MvPolynomial.X i) ∈ Ideal.map ψ (Audit.A1673.monomPrime K G) at hmem
          rw [MvPolynomial.eval₂_X] at hmem
          simp only [hGH hiG, ↓reduceIte] at hmem
          exact hmem
      rw [Ideal.map_pow, himg, Ideal.span_singleton_pow]
    · simp only [hGH, ↓reduceIte]
      obtain ⟨j, hjG, hjH⟩ := Finset.not_subset.mp hGH
      have hj_mem : MvPolynomial.X j ∈ Audit.A1673.monomPrime K G := by
        rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn]
        exact Ideal.subset_span ⟨j, hjG, rfl⟩
      have h1_mem : (1 : Polynomial K) ∈ Ideal.map ψ (Audit.A1673.monomPrime K G) := by
        have h := Ideal.mem_map_of_mem ψ hj_mem
        change MvPolynomial.eval₂ Polynomial.C (fun i => if i ∈ H then Polynomial.X else 1)
          (MvPolynomial.X j) ∈ Ideal.map ψ (Audit.A1673.monomPrime K G) at h
        rw [MvPolynomial.eval₂_X] at h
        simp only [hjH, ↓reduceIte] at h
        exact h
      have htop : Ideal.map ψ (Audit.A1673.monomPrime K G) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one
      rw [Ideal.map_pow, htop, ← Ideal.one_eq_top, one_pow]

private lemma prod_span_X_pow {n : ℕ} (K : Type) [Field K]
    (H : Finset (Fin n)) (s : Finset (Finset (Fin n))) (e : Finset (Fin n) → ℕ) :
    (∏ G ∈ s, if G ⊆ H then Ideal.span {(Polynomial.X : Polynomial K) ^ e G} else ⊤) =
      Ideal.span {(Polynomial.X : Polynomial K) ^ (∑ G ∈ s with G ⊆ H, e G)} := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | @insert G s hGs ih =>
    rw [Finset.prod_insert hGs, Finset.filter_insert, ih]
    by_cases hGH : G ⊆ H
    · simp only [hGH, ↓reduceIte]
      rw [Finset.sum_insert (fun h => hGs (Finset.mem_filter.mp h).1),
        Ideal.span_singleton_mul_span_singleton, pow_add]
    · simp only [hGH, ↓reduceIte]
      exact Ideal.top_mul _

private lemma span_X_pow_inj (K : Type) [Field K] {a b : ℕ}
    (h : Ideal.span {(Polynomial.X : Polynomial K) ^ a} =
      Ideal.span {(Polynomial.X : Polynomial K) ^ b}) : a = b := by
  have hdvd1 : (Polynomial.X : Polynomial K) ^ a ∣ Polynomial.X ^ b :=
    Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (Set.mem_singleton _))
  have hdvd2 : (Polynomial.X : Polynomial K) ^ b ∣ Polynomial.X ^ a :=
    Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hle1 := Polynomial.natDegree_le_of_dvd hdvd1 (pow_ne_zero b Polynomial.X_ne_zero)
  have hle2 := Polynomial.natDegree_le_of_dvd hdvd2 (pow_ne_zero a Polynomial.X_ne_zero)
  simp only [Polynomial.natDegree_X_pow] at hle1 hle2
  omega

private lemma prod_monomPrime_fiber {n r : ℕ} (K : Type) [Field K]
    (F : Fin r → Finset (Fin n)) :
    (∏ i : Fin r, Audit.A1673.monomPrime K (F i)) =
      ∏ G : Finset (Fin n), (Audit.A1673.monomPrime K G) ^
        (Finset.univ.filter (fun i : Fin r => F i = G)).card := by
  symm
  calc ∏ G : Finset (Fin n),
        (Audit.A1673.monomPrime K G) ^ (Finset.univ.filter (fun i : Fin r => F i = G)).card
      = ∏ G : Finset (Fin n),
          ∏ i ∈ Finset.univ.filter (fun i : Fin r => F i = G),
            Audit.A1673.monomPrime K (F i) := by
        refine Finset.prod_congr rfl fun G _ => ?_
        calc (Audit.A1673.monomPrime K G) ^
              (Finset.univ.filter (fun i : Fin r => F i = G)).card
            = ∏ _ ∈ Finset.univ.filter (fun i : Fin r => F i = G),
                Audit.A1673.monomPrime K G := by
              rw [Finset.prod_const]
          _ = ∏ i ∈ Finset.univ.filter (fun i : Fin r => F i = G),
                Audit.A1673.monomPrime K (F i) :=
              Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = ∏ i : Fin r, Audit.A1673.monomPrime K (F i) := by
        rw [← Finset.prod_fiberwise Finset.univ F fun i => Audit.A1673.monomPrime K (F i)]

theorem solution : Audit.A1673.claim_4 := by
  intro n hn K _ I hI
  obtain ⟨r, F, hr, hF_ne, hI_eq⟩ := hI
  let e0 : Finset (Fin n) → ℕ := fun G => (Finset.univ.filter (fun i : Fin r => F i = G)).card
  have he0_ne : ∀ G : Finset (Fin n), 0 < e0 G → G.Nonempty := fun G hG => by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hG
    rw [Finset.mem_filter] at hi
    exact hi.2 ▸ hF_ne i
  have he0_eq : I = ∏ G : Finset (Fin n), (Audit.A1673.monomPrime K G) ^ (e0 G) := by
    rw [hI_eq]
    exact prod_monomPrime_fiber K F
  refine ⟨e0, ⟨he0_ne, ?_, he0_eq⟩, ?_⟩
  · refine ⟨F ⟨0, hr⟩, Finset.card_pos.mpr ⟨⟨0, hr⟩, ?_⟩⟩
    simp
  · intro e ⟨he_ne, _, he_eq⟩
    have hsum_eq : ∀ H : Finset (Fin n),
        ∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), e G =
          ∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), e0 G := by
      intro H
      let ψ : MvPolynomial (Fin n) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom Polynomial.C (fun i => if i ∈ H then Polynomial.X else 1)
      have hmap1 : Ideal.map ψ I =
          Ideal.span {(Polynomial.X : Polynomial K) ^
            (∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), e G)} := by
        rw [he_eq, ideal_map_prod]
        calc ∏ G : Finset (Fin n), Ideal.map ψ ((Audit.A1673.monomPrime K G) ^ e G)
            = ∏ G : Finset (Fin n),
                if G ⊆ H then Ideal.span {(Polynomial.X : Polynomial K) ^ e G} else ⊤ :=
              Finset.prod_congr rfl fun G _ => map_monomPrime_evalH K H G (e G) (he_ne G)
          _ = Ideal.span {(Polynomial.X : Polynomial K) ^
                (∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), e G)} :=
              prod_span_X_pow K H Finset.univ e
      have hmap2 : Ideal.map ψ I =
          Ideal.span {(Polynomial.X : Polynomial K) ^
            (∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), e0 G)} := by
        rw [he0_eq, ideal_map_prod]
        calc ∏ G : Finset (Fin n), Ideal.map ψ ((Audit.A1673.monomPrime K G) ^ e0 G)
            = ∏ G : Finset (Fin n),
                if G ⊆ H then Ideal.span {(Polynomial.X : Polynomial K) ^ e0 G} else ⊤ :=
              Finset.prod_congr rfl fun G _ => map_monomPrime_evalH K H G (e0 G) (he0_ne G)
          _ = Ideal.span {(Polynomial.X : Polynomial K) ^
                (∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), e0 G)} :=
              prod_span_X_pow K H Finset.univ e0
      exact span_X_pow_inj K (hmap1.symm.trans hmap2)
    ext H
    suffices h : ∀ k : ℕ, ∀ H : Finset (Fin n), H.card = k → e H = e0 H from h H.card H rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H hcard
      have hs := hsum_eq H
      have hsplit : ∀ f : Finset (Fin n) → ℕ,
          ∑ G ∈ Finset.univ.filter (fun G => G ⊆ H), f G =
            f H + ∑ G ∈ (Finset.univ.filter (fun G => G ⊆ H)).erase H, f G := fun f =>
        (Finset.add_sum_erase (Finset.univ.filter (fun G => G ⊆ H)) f
          (Finset.mem_filter.mpr ⟨Finset.mem_univ H, Finset.Subset.refl H⟩)).symm
      rw [hsplit e, hsplit e0] at hs
      have hrest : ∑ G ∈ (Finset.univ.filter (fun G => G ⊆ H)).erase H, e G =
          ∑ G ∈ (Finset.univ.filter (fun G => G ⊆ H)).erase H, e0 G := by
        refine Finset.sum_congr rfl fun G hG => ?_
        rw [Finset.mem_erase, Finset.mem_filter] at hG
        have hlt : G.card < k := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hG.2.2, hG.1⟩)
        exact ih G.card hlt G rfl
      omega

end Sub.S2219
