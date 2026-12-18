import Audit.A4299
import Audit.A4299s55

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6501

open scoped Classical

private lemma spectralRadius_eq_mu {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    Audit.A4299s55.spectralRadius G = Audit.A4299.mu G := by
  unfold Audit.A4299s55.spectralRadius
  have hAdjEq : (letI := Classical.decRel G.Adj; G.adjMatrix ℝ) = G.adjMatrix ℝ := by
    ext i j
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [hAdjEq]
  apply IsGreatest.csSup_eq
  constructor
  · let h := G.isHermitian_adjMatrix ℝ
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h.eigenvalues
    let v : Fin n → ℝ := fun x => h.eigenvectorBasis i x
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm := h.eigenvectorBasis.orthonormal.1 i
      have hzero : h.eigenvectorBasis i = 0 := by
        ext x
        exact congrFun hv0 x
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    refine ⟨v, hv_ne, ?_⟩
    have heig := h.mulVec_eigenvectorBasis i
    have hEq : h.eigenvalues i = Audit.A4299.mu G := hi.symm
    change Matrix.mulVec (G.adjMatrix ℝ) v = (h.eigenvalues i) • v at heig
    rw [hEq] at heig
    exact heig
  · rintro μ ⟨v, hv_ne, hmul⟩
    have hpsd := Audit.A4299.spectral_psd G
    have hnonneg : 0 ≤ dotProduct (star v)
        (Matrix.mulVec (Audit.A4299.mu G • (1 : Matrix (Fin n) (Fin n) ℝ) - G.adjMatrix ℝ) v) :=
      hpsd.dotProduct_mulVec_nonneg v
    have hsub : Matrix.mulVec
        (Audit.A4299.mu G • (1 : Matrix (Fin n) (Fin n) ℝ) - G.adjMatrix ℝ) v =
        (Audit.A4299.mu G - μ) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_smul]
    rw [hsub, dotProduct_smul, smul_eq_mul] at hnonneg
    have hdot_pos : 0 < dotProduct (star v) v := by
      have hEx : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv_ne
      obtain ⟨i₀, hi₀⟩ := hEx
      simp only [dotProduct, Pi.star_apply, star_trivial]
      have hterm : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
      have hle : v i₀ * v i₀ ≤ ∑ i : Fin n, v i * v i :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le hterm hle
    have hdiff : 0 ≤ Audit.A4299.mu G - μ := nonneg_of_mul_nonneg_left hnonneg hdot_pos
    linarith

private lemma maxDegree_eq {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Audit.A4299s55.maxDegree G = G.maxDegree := by
  unfold Audit.A4299s55.maxDegree
  trans (Finset.univ.sup (fun v : Fin n => G.degree v))
  · refine Finset.sup_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  · apply le_antisymm
    · exact Finset.sup_le fun u _ => G.degree_le_maxDegree u
    · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
      rw [hu]
      exact Finset.le_sup (f := fun v : Fin n => G.degree v) (Finset.mem_univ u)

private lemma avoids_iff_noBook_noK2l {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {k l : ℕ} (hkl : k ≤ l) :
    Audit.A4299.avoids G k l ↔ Audit.A4299s55.NoBook G k ∧ Audit.A4299s55.NoK2l G l := by
  rw [Audit.A4299.avoids_iff G hkl]
  have hcn : ∀ u v : Fin n, (Audit.A4299s55.commonNeighbors G u v).card = Audit.A4299.cn G u v := by
    intro u v
    have hset : Audit.A4299s55.commonNeighbors G u v = G.neighborFinset v ∩ G.neighborFinset u := by
      ext w
      simp [Audit.A4299s55.commonNeighbors, and_comm]
    rw [hset, Audit.A4299.inter_card]
  constructor
  · intro h
    refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
    · have h1 := h u v (G.ne_of_adj huv)
      rw [Audit.A4299.target, ite_eq_left huv, ← hcn] at h1
      exact h1
    · have h1 := h u v huv
      rw [hcn]
      by_cases hadj : G.Adj u v
      · rw [Audit.A4299.target, ite_eq_left hadj] at h1
        exact h1.trans hkl
      · rw [Audit.A4299.target, ite_eq_right hadj] at h1
        exact h1
  · rintro ⟨hB, hK⟩ u v huv
    rw [Audit.A4299.target, ← hcn]
    by_cases hadj : G.Adj u v
    · rw [ite_eq_left hadj]
      exact hB u v hadj
    · rw [ite_eq_right hadj]
      exact hK u v huv

private lemma rootC_eq (n k l : ℕ) :
    Audit.A4299.rootC n k l =
      (((k : ℝ) - (l : ℝ) + 1) +
        Real.sqrt ((((k : ℝ) - (l : ℝ) + 1) ^ 2) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 := by
  unfold Audit.A4299.rootC Audit.A4299.rightRoot Audit.A4299.coeffA Audit.A4299.coeffB
  congr 1
  have h1 : (k : ℝ) + 1 - (l : ℝ) = (k : ℝ) - (l : ℝ) + 1 := by ring
  have h2 : 4 * (((n : ℝ) - 1) * (l : ℝ)) = 4 * (l : ℝ) * ((n : ℝ) - 1) := by ring
  rw [h1, h2]

private lemma others_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    Audit.A4299.others G u = Finset.univ \ (G.neighborFinset u ∪ {u}) := by
  ext x
  simp [Audit.A4299.others, and_comm]

private lemma degree_add_one_le {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    G.degree u + 1 ≤ n := by
  have hnot : u ∉ G.neighborFinset u := by
    simp [SimpleGraph.mem_neighborFinset]
  have hcard : (insert u (G.neighborFinset u)).card = G.degree u + 1 := by
    rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree]
  have hle : (insert u (G.neighborFinset u)).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private lemma printedEq9_iff {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (k l : ℕ) (u : Fin n) :
    let A := G.neighborFinset u
    let B := Audit.A4299.others G u
    ((∑ v ∈ A, ((G.degree v : ℝ) - (k : ℝ) - 1)) = ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ) ∧
     (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ)) = Audit.A4299.between G A B ∧
     Audit.A4299.between G A B = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℝ) ∧
     (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℝ)) =
       ((Fintype.card (Fin n) : ℝ) - (G.degree u : ℝ) - 1) * (l : ℝ)) ↔
      Audit.A4299s55.PrintedEq9 G k l u := by
  dsimp only [Audit.A4299s55.PrintedEq9]
  rw [others_eq]
  have hBet : Audit.A4299.between G (G.neighborFinset u) (Finset.univ \ (G.neighborFinset u ∪ {u})) =
      ∑ v ∈ G.neighborFinset u,
        ((G.neighborFinset v ∩ (Finset.univ \ (G.neighborFinset u ∪ {u}))).card : ℝ) := by
    unfold Audit.A4299.between
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Audit.A4299.adj_count G v _
  have hdeg : G.degree u + 1 ≤ n := degree_add_one_le G u
  have ht1 : (∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (k : ℝ) - 1)) =
      ((∑ v ∈ G.neighborFinset u, ((G.degree v : ℤ) - (k : ℤ) - 1) : ℤ) : ℝ) := by
    push_cast
    rfl
  have ht2 : (∑ v ∈ G.neighborFinset u,
        ((G.neighborFinset v ∩ (Finset.univ \ (G.neighborFinset u ∪ {u}))).card : ℝ)) =
      ((∑ v ∈ G.neighborFinset u,
        ((G.neighborFinset v ∩ (Finset.univ \ (G.neighborFinset u ∪ {u}))).card : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have ht3 : (∑ v ∈ G.neighborFinset u, ((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ)) =
      ((∑ v ∈ G.neighborFinset u, ((G.neighborFinset v ∩ G.neighborFinset u).card : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have ht4 : ((Fintype.card (Fin n) : ℝ) - (G.degree u : ℝ) - 1) * (l : ℝ) =
      ((((n - G.degree u - 1 : ℕ) : ℤ) * (l : ℤ) : ℤ) : ℝ) := by
    rw [Fintype.card_fin]
    have hsub : ((n - G.degree u - 1 : ℕ) : ℝ) = (n : ℝ) - (G.degree u : ℝ) - 1 := by
      have h1 : G.degree u ≤ n := by omega
      have h2 : 1 ≤ n - G.degree u := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
    push_cast
    rw [hsub]
  rw [hBet, ht1, ht2, ht3, ht4]
  simp only [Int.cast_inj, true_and]

private lemma printedEq9_iff_dec {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [inst : DecidableRel G.Adj] (k l : ℕ) (u : Fin n) :
    let A := G.neighborFinset u
    let B := Audit.A4299.others G u
    ((∑ v ∈ A, ((G.degree v : ℝ) - (k : ℝ) - 1)) = ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ) ∧
     (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ)) = Audit.A4299.between G A B ∧
     Audit.A4299.between G A B = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℝ) ∧
     (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℝ)) =
       ((Fintype.card (Fin n) : ℝ) - (G.degree u : ℝ) - 1) * (l : ℝ)) ↔
      Audit.A4299s55.PrintedEq9 G k l u := by
  have hsub : inst = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst hsub
  convert printedEq9_iff G k l u

private lemma mu_iso {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [DecidableEq V₁]
    [Fintype V₂] [Nonempty V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    Audit.A4299.mu G₁ = Audit.A4299.mu G₂ := by
  have hle : ∀ {A B : Type} [Fintype A] [Nonempty A] [DecidableEq A]
      [Fintype B] [Nonempty B] [DecidableEq B]
      {GA : SimpleGraph A} [DecidableRel GA.Adj] {GB : SimpleGraph B} [DecidableRel GB.Adj]
      (f : GA ≃g GB), Audit.A4299.mu GA ≤ Audit.A4299.mu GB := by
    intro A B _ _ _ _ _ _ GA _ GB _ f
    let h := GA.isHermitian_adjMatrix ℝ
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h.eigenvalues
    let v : A → ℝ := fun x => h.eigenvectorBasis i x
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm := h.eigenvectorBasis.orthonormal.1 i
      have hzero : h.eigenvectorBasis i = 0 := by ext x; exact congrFun hv0 x
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hmulA : Matrix.mulVec (GA.adjMatrix ℝ) v = Audit.A4299.mu GA • v := by
      have heig := h.mulVec_eigenvectorBasis i
      have hEq : h.eigenvalues i = Audit.A4299.mu GA := hi.symm
      change Matrix.mulVec (GA.adjMatrix ℝ) v = (h.eigenvalues i) • v at heig
      rw [hEq] at heig
      exact heig
    let w : B → ℝ := fun y => v (f.symm y)
    have hmulB : Matrix.mulVec (GB.adjMatrix ℝ) w = Audit.A4299.mu GA • w := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w]
      have hrow := congrFun hmulA (f.symm y)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      rw [← hrow]
      refine Fintype.sum_equiv f.symm.toEquiv _ _ fun z => ?_
      simp only [SimpleGraph.adjMatrix_apply, Equiv.coe_fn_mk]
      have hadj : GB.Adj y z ↔ GA.Adj (f.symm y) (f.symm z) := f.symm.map_rel_iff.symm
      by_cases h1 : GB.Adj y z
      · simp [h1, hadj.mp h1]
      · have h2 : ¬ GA.Adj (f.symm y) (f.symm z) := fun h => h1 (hadj.mpr h)
        simp [h1, h2]
    have hpsd := Audit.A4299.spectral_psd GB
    have hnonneg : 0 ≤ dotProduct (star w)
        (Matrix.mulVec (Audit.A4299.mu GB • (1 : Matrix B B ℝ) - GB.adjMatrix ℝ) w) :=
      hpsd.dotProduct_mulVec_nonneg w
    have hsub : Matrix.mulVec
        (Audit.A4299.mu GB • (1 : Matrix B B ℝ) - GB.adjMatrix ℝ) w =
        (Audit.A4299.mu GB - Audit.A4299.mu GA) • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmulB, sub_smul]
    rw [hsub, dotProduct_smul, smul_eq_mul] at hnonneg
    have hdot_pos : 0 < dotProduct (star w) w := by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
      simp only [dotProduct, Pi.star_apply, star_trivial, w]
      have hterm : 0 < v (f.symm (f x₀)) * v (f.symm (f x₀)) := by
        simpa using mul_self_pos.mpr hx₀
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun y _ => mul_self_nonneg (v (f.symm y))) (Finset.mem_univ (f x₀)))
    have hdiff : 0 ≤ Audit.A4299.mu GB - Audit.A4299.mu GA :=
      nonneg_of_mul_nonneg_left hnonneg hdot_pos
    linarith
  exact le_antisymm (hle e) (hle e.symm)

private lemma maxDegree_iso {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [DecidableEq V₁]
    [Fintype V₂] [Nonempty V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    G₁.maxDegree = G₂.maxDegree := by
  have hdeg : ∀ u : V₁, G₁.degree u = G₂.degree (e u) := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv ⊢
      exact e.map_rel_iff.mpr hv
    · intro v₁ _ v₂ _ hEq
      exact e.injective hEq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact e.map_rel_iff.mp (by simpa using hw)
  apply le_antisymm
  · obtain ⟨u, hu⟩ := G₁.exists_maximal_degree_vertex
    rw [hu, hdeg u]
    exact G₂.degree_le_maxDegree (e u)
  · obtain ⟨w, hw⟩ := G₂.exists_maximal_degree_vertex
    rw [hw]
    have h1 := hdeg (e.symm w)
    rw [e.apply_symm_apply] at h1
    rw [← h1]
    exact G₁.degree_le_maxDegree (e.symm w)

theorem solution : Audit.A4299.claim_55 ↔ Audit.A4299s55.claim_1 := by
  constructor
  · intro h n k l hn hkl G hConn hBook hK2l hMu hLt u
    haveI : NeZero n := ⟨by omega⟩
    have hAv : Audit.A4299.avoids G k l := (avoids_iff_noBook_noK2l G hkl).mpr ⟨hBook, hK2l⟩
    have hMu' : Audit.A4299.mu G = Audit.A4299.rootC (Fintype.card (Fin n)) k l := by
      rw [Fintype.card_fin, ← spectralRadius_eq_mu, rootC_eq]
      exact hMu
    have hLt' : Audit.A4299.rootC (Fintype.card (Fin n)) k l < (G.maxDegree : ℝ) := by
      rw [Fintype.card_fin, rootC_eq, ← hMu, ← maxDegree_eq]
      exact hLt
    exact (printedEq9_iff G k l u).mp (h (Fin n) G k l hkl hAv hConn hMu' hLt' u)
  · intro h V _ _ _ G _ k l hkl hAv hConn hMu hLt u
    let n : ℕ := Fintype.card V
    have hn : 1 ≤ n := Fintype.card_pos
    haveI : NeZero n := ⟨by omega⟩
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let hIso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [G'] }
    have hConn' : G'.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hConn ⊢
      obtain ⟨v₀, hv₀⟩ := hConn
      refine ⟨e v₀, fun w => ?_⟩
      have hr := (hv₀ (e.symm w)).map hIso.toHom
      simpa [hIso] using hr
    have hAv' : Audit.A4299.avoids G' k l := by
      unfold Audit.A4299.avoids at hAv ⊢
      refine ⟨fun ⟨f, hf, hadj⟩ => hAv.1 ⟨e.symm ∘ f, e.symm.injective.comp hf, ?_⟩,
        fun ⟨f, hf, hadj⟩ => hAv.2 ⟨e.symm ∘ f, e.symm.injective.comp hf, ?_⟩⟩
      · intro x y hxy
        simpa [hIso] using hIso.symm.map_rel_iff.mpr (hadj x y hxy)
      · intro x y hxy
        simpa [hIso] using hIso.symm.map_rel_iff.mpr (hadj x y hxy)
    obtain ⟨hBook', hK2l'⟩ := (avoids_iff_noBook_noK2l G' hkl).mp hAv'
    have hMuIso : Audit.A4299.mu G = Audit.A4299.mu G' := mu_iso hIso
    have hMaxIso : G.maxDegree = G'.maxDegree := maxDegree_iso hIso
    have hMu' : Audit.A4299s55.spectralRadius G' =
        (((k : ℝ) - (l : ℝ) + 1) +
          Real.sqrt ((((k : ℝ) - (l : ℝ) + 1) ^ 2) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 := by
      rw [spectralRadius_eq_mu, ← hMuIso, hMu, rootC_eq]
    have hLt' : Audit.A4299s55.spectralRadius G' < (Audit.A4299s55.maxDegree G' : ℝ) := by
      rw [spectralRadius_eq_mu, ← hMuIso, hMu, maxDegree_eq, ← hMaxIso]
      exact hLt
    have hEq' := (printedEq9_iff_dec G' k l (e u)).mpr (h n k l hn hkl G' hConn' hBook' hK2l' hMu' hLt' (e u))
    have hdeg_iso : ∀ x : V, G.degree x = G'.degree (e x) := fun x => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hIso.map_rel_iff.mpr hy
      · intro y₁ _ y₂ _ hEq; exact e.injective hEq
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hIso.map_rel_iff.mp (by simpa [hIso] using hz)
    have hN_map : ∀ x : V, G'.neighborFinset (e x) = (G.neighborFinset x).map e.toEmbedding := by
      intro x
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        exact hIso.map_rel_iff.mp (by simpa [hIso] using hz)
      · rintro ⟨y, hy, rfl⟩
        exact hIso.map_rel_iff.mpr hy
    have hO_map : Audit.A4299.others G' (e u) = (Audit.A4299.others G u).map e.toEmbedding := by
      ext z
      simp only [Audit.A4299.others, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨hne, hnadj⟩
        refine ⟨e.symm z, ⟨fun h => hne (by simpa [h] using (e.apply_symm_apply z).symm),
          fun h => hnadj (by simpa [hIso] using hIso.map_rel_iff.mpr h)⟩, e.apply_symm_apply z⟩
      · rintro ⟨y, ⟨hne, hnadj⟩, rfl⟩
        exact ⟨fun h => hne (e.injective h), fun h => hnadj (hIso.map_rel_iff.mp h)⟩
    have hSum1 : (∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (k : ℝ) - 1)) =
        ∑ v ∈ G'.neighborFinset (e u), ((G'.degree v : ℝ) - (k : ℝ) - 1) := by
      rw [hN_map u, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [hdeg_iso v]
    have hSum2 : (∑ v ∈ G.neighborFinset u, ((G.neighborFinset v ∩ Audit.A4299.others G u).card : ℝ)) =
        ∑ v ∈ G'.neighborFinset (e u), ((G'.neighborFinset v ∩ Audit.A4299.others G' (e u)).card : ℝ) := by
      rw [hN_map u, hO_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Equiv.coe_toEmbedding, hN_map v, ← Finset.map_inter, Finset.card_map]
    have hSum3 : (∑ v ∈ G.neighborFinset u, ((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ)) =
        ∑ v ∈ G'.neighborFinset (e u), ((G'.neighborFinset v ∩ G'.neighborFinset (e u)).card : ℝ) := by
      rw [hN_map u, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Equiv.coe_toEmbedding, hN_map v, ← Finset.map_inter, Finset.card_map]
    have hBetG : Audit.A4299.between G (G.neighborFinset u) (Audit.A4299.others G u) =
        ∑ v ∈ G.neighborFinset u, ((G.neighborFinset v ∩ Audit.A4299.others G u).card : ℝ) := by
      unfold Audit.A4299.between
      refine Finset.sum_congr rfl fun v _ => Audit.A4299.adj_count G v _
    have hBetG' : Audit.A4299.between G' (G'.neighborFinset (e u)) (Audit.A4299.others G' (e u)) =
        ∑ v ∈ G'.neighborFinset (e u), ((G'.neighborFinset v ∩ Audit.A4299.others G' (e u)).card : ℝ) := by
      unfold Audit.A4299.between
      refine Finset.sum_congr rfl fun v _ => Audit.A4299.adj_count G' v _
    have hRhs : ((Fintype.card V : ℝ) - (G.degree u : ℝ) - 1) * (l : ℝ) =
        ((Fintype.card (Fin n) : ℝ) - (G'.degree (e u) : ℝ) - 1) * (l : ℝ) := by
      rw [Fintype.card_fin, hdeg_iso u]
    dsimp only at hEq' ⊢
    rw [hSum1, hBetG, hSum2, hSum3, hRhs]
    rw [hBetG'] at hEq'
    exact hEq'

end Sub.S6501
