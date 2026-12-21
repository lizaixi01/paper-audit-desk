import Mathlib
import Audit.A2916
import Audit.A2916s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s1

theorem solution : Audit.A2916.claim_1 ↔ Audit.A2916s1.claim_1 := by
  have h_apply :
      ∀ {k n : ℕ} (G : Audit.A2916.KUniformHypergraph k n) (lam : ℝ) (x : Fin n → ℝ) (i : Fin n),
        Audit.A2916.tensorApply (by have := G.hk; omega)
          (fun idx => lam * Audit.A2916.idTensor k n idx - Audit.A2916.laplacianTensor G idx) x i =
        lam * x i ^ (k - 1) -
          ((G.degree i : ℝ) * x i ^ (k - 1) -
            ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ j ∈ e.erase i, x j) := by
    intro k n G lam x i
    have hk3 : 3 ≤ k := G.hk
    have hk1 : 1 ≤ k := by omega
    let cons : (Fin (k - 1) → Fin n) → (Fin k → Fin n) :=
      fun f j => if h : j.1 = 0 then i else f ⟨j.1 - 1, by have := j.isLt; omega⟩
    have hcons0 : ∀ f : Fin (k - 1) → Fin n, cons f ⟨0, hk1⟩ = i :=
      fun f => dif_pos rfl
    have hcons_succ : ∀ (f : Fin (k - 1) → Fin n) (r : Fin (k - 1)),
        cons f ⟨r.1 + 1, by have := r.isLt; omega⟩ = f r := by
      intro f r
      change (if h : r.1 + 1 = 0 then i else f ⟨r.1 + 1 - 1, by have := r.isLt; omega⟩) = f r
      rw [dif_neg (Nat.succ_ne_zero r.1)]
      exact congrArg f (Fin.ext (Nat.add_sub_cancel r.1 1))
    have hconst : ∀ f : Fin (k - 1) → Fin n,
        (∀ a b : Fin k, cons f a = cons f b) ↔ f = fun _ => i := by
      intro f
      constructor
      · intro h
        funext r
        have hstep := h ⟨r.1 + 1, by have := r.isLt; omega⟩ ⟨0, hk1⟩
        rw [hcons_succ f r, hcons0 f] at hstep
        exact hstep
      · intro hf a b
        rw [hf]
        have hval : ∀ c : Fin k, cons (fun _ => i) c = i := by
          intro c
          change (if h : c.1 = 0 then i else i) = i
          by_cases hc : c.1 = 0
          · exact dif_pos hc
          · exact dif_neg hc
        rw [hval a, hval b]
    have hsplit :
        Audit.A2916.tensorApply hk1
          (fun idx => lam * Audit.A2916.idTensor k n idx - Audit.A2916.laplacianTensor G idx) x i =
        (∑ f : Fin (k - 1) → Fin n,
          lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r)) -
        ((∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) -
         (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r))) := by
      dsimp only [Audit.A2916.tensorApply, Audit.A2916.laplacianTensor]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [sub_mul, sub_mul]
    have hid :
        (∑ f : Fin (k - 1) → Fin n,
          lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        lam * x i ^ (k - 1) := by
      calc
        (∑ f : Fin (k - 1) → Fin n,
            lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r))
          = ∑ f : Fin (k - 1) → Fin n,
              if f = fun _ => i then lam * ∏ r : Fin (k - 1), x (f r) else 0 := by
            refine Finset.sum_congr rfl fun f _ => ?_
            dsimp only [Audit.A2916.idTensor]
            by_cases hf : f = fun _ => i
            · rw [if_pos ((hconst f).mpr hf), if_pos hf, mul_one]
            · rw [if_neg (fun h => hf ((hconst f).mp h)), if_neg hf, mul_zero, zero_mul]
        _ = lam * ∏ _r : Fin (k - 1), x i := by
            rw [Finset.sum_eq_single_of_mem (fun _ : Fin (k - 1) => i) (Finset.mem_univ _)]
            · exact if_pos rfl
            · intro f _ hf
              exact if_neg hf
        _ = lam * x i ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdeg :
        (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        (G.degree i : ℝ) * x i ^ (k - 1) := by
      calc
        (∑ f : Fin (k - 1) → Fin n,
            Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r))
          = ∑ f : Fin (k - 1) → Fin n,
              if f = fun _ => i then (G.degree i : ℝ) * ∏ r : Fin (k - 1), x (f r) else 0 := by
            refine Finset.sum_congr rfl fun f _ => ?_
            dsimp only [Audit.A2916.degTensor]
            by_cases hf : f = fun _ => i
            · rw [if_pos ((hconst f).mpr hf), if_pos hf, hcons0 f]
            · rw [if_neg (fun h => hf ((hconst f).mp h)), if_neg hf, zero_mul]
        _ = (G.degree i : ℝ) * ∏ _r : Fin (k - 1), x i := by
            rw [Finset.sum_eq_single_of_mem (fun _ : Fin (k - 1) => i) (Finset.mem_univ _)]
            · exact if_pos rfl
            · intro f _ hf
              exact if_neg hf
        _ = (G.degree i : ℝ) * x i ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let S : Finset (Fin n) → Finset (Fin (k - 1) → Fin n) :=
      fun e => Finset.univ.filter (fun f => Finset.image f Finset.univ = e.erase i)
    have himage_cons : ∀ f : Fin (k - 1) → Fin n,
        Finset.image (cons f) Finset.univ = insert i (Finset.image f Finset.univ) := by
      intro f
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 = 0
        · left
          change (if h : j.1 = 0 then i else f ⟨j.1 - 1, by have := j.isLt; omega⟩) = i
          exact dif_pos hj
        · right
          refine ⟨⟨j.1 - 1, by have := j.isLt; omega⟩, ?_⟩
          change f ⟨j.1 - 1, by have := j.isLt; omega⟩ =
            if h : j.1 = 0 then i else f ⟨j.1 - 1, by have := j.isLt; omega⟩
          rw [dif_neg hj]
      · rintro (rfl | ⟨r, rfl⟩)
        · exact ⟨⟨0, hk1⟩, hcons0 f⟩
        · exact ⟨⟨r.1 + 1, by have := r.isLt; omega⟩, hcons_succ f r⟩
    have h_edge : ∀ e ∈ G.edges.filter (fun e => i ∈ e),
        (∑ f ∈ S e, Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        ∏ j ∈ e.erase i, x j := by
      intro e he
      have he_mem : e ∈ G.edges := (Finset.mem_filter.mp he).1
      have hi_mem : i ∈ e := (Finset.mem_filter.mp he).2
      have hcard_e : (e.erase i).card = k - 1 := by
        rw [Finset.card_erase_of_mem hi_mem, G.uniform e he_mem]
      let e₀ : Fin (k - 1) ≃ ↥(e.erase i) :=
        (Fintype.equivFinOfCardEq (show Fintype.card ↥(e.erase i) = k - 1 by
          rw [Fintype.card_coe, hcard_e])).symm
      let mk_perm : ∀ (f : Fin (k - 1) → Fin n),
          Finset.image f Finset.univ = e.erase i → Equiv.Perm (Fin (k - 1)) := fun f hfe =>
        let hf_mem : ∀ r : Fin (k - 1), f r ∈ e.erase i := fun r =>
          hfe ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
        let g : Fin (k - 1) → Fin (k - 1) := fun r => e₀.symm ⟨f r, hf_mem r⟩
        have hg_surj : Function.Surjective g := fun t => by
          have ht : (e₀ t).1 ∈ Finset.image f Finset.univ := by
            rw [hfe]
            exact (e₀ t).2
          rcases Finset.mem_image.mp ht with ⟨r, _, hr⟩
          refine ⟨r, ?_⟩
          have hsub : (⟨f r, hf_mem r⟩ : ↥(e.erase i)) = e₀ t := Subtype.ext hr
          dsimp only [g]
          rw [hsub, Equiv.symm_apply_apply]
        Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, rfl⟩)
      let φ : Equiv.Perm (Fin (k - 1)) ≃ ↥(S e) :=
        { toFun := fun σ =>
            ⟨fun r => (e₀ (σ r)).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                ext a
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨r, rfl⟩
                  exact (e₀ (σ r)).2
                · intro ha
                  refine ⟨σ.symm (e₀.symm ⟨a, ha⟩), ?_⟩
                  rw [σ.apply_symm_apply, e₀.apply_symm_apply]⟩⟩
          invFun := fun f => mk_perm f.1 (Finset.mem_filter.mp f.2).2
          left_inv := fun σ => by
            apply Equiv.ext
            intro r
            change e₀.symm (e₀ (σ r)) = σ r
            exact e₀.symm_apply_apply (σ r)
          right_inv := fun f => by
            apply Subtype.ext
            funext r
            have hfr : f.1 r ∈ e.erase i :=
              (Finset.mem_filter.mp f.2).2 ▸ Finset.mem_image_of_mem f.1 (Finset.mem_univ r)
            change (e₀ (e₀.symm ⟨f.1 r, hfr⟩)).1 = f.1 r
            rw [e₀.apply_symm_apply] }
      have hcard_S : (S e).card = Nat.factorial (k - 1) := by
        rw [← Fintype.card_coe (S e), Fintype.card_congr φ.symm,
          Fintype.card_perm, Fintype.card_fin]
      have hterm : ∀ f ∈ S e,
          Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r) =
          ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ j ∈ e.erase i, x j := by
        intro f hfS
        have hfe : Finset.image f Finset.univ = e.erase i := (Finset.mem_filter.mp hfS).2
        have hcons_mem : Finset.image (cons f) Finset.univ ∈ G.edges := by
          rw [himage_cons f, hfe, Finset.insert_erase hi_mem]
          exact he_mem
        have h_adj_f : Audit.A2916.adjTensor G (cons f) =
            (1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) := by
          dsimp only [Audit.A2916.adjTensor]
          exact if_pos hcons_mem
        have h_inj : Set.InjOn f (Finset.univ : Finset (Fin (k - 1))) := by
          have hg := (mk_perm f hfe).injective
          intro r₁ _ r₂ _ hfr
          apply hg
          exact congrArg e₀.symm (Subtype.ext hfr)
        have h_prod : (∏ r : Fin (k - 1), x (f r)) = ∏ j ∈ e.erase i, x j := by
          rw [← hfe, Finset.prod_image h_inj]
        rw [h_adj_f, h_prod]
      have hfac_ne : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      calc
        (∑ f ∈ S e, Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r))
          = ∑ _f ∈ S e,
              ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ j ∈ e.erase i, x j :=
            Finset.sum_congr rfl hterm
        _ = ((S e).card : ℝ) *
              (((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ j ∈ e.erase i, x j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Nat.factorial (k - 1) : ℕ) : ℝ) *
              (((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ j ∈ e.erase i, x j) := by
            rw [hcard_S]
        _ = ∏ j ∈ e.erase i, x j := by
            rw [← mul_assoc, mul_one_div_cancel hfac_ne, one_mul]
    have hdisj :
        Set.PairwiseDisjoint (↑(G.edges.filter (fun e => i ∈ e)) : Set (Finset (Fin n))) S := by
      intro e₁ he₁ e₂ he₂ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => hne ?_
      have hi₁ : i ∈ e₁ := (Finset.mem_filter.mp he₁).2
      have hi₂ : i ∈ e₂ := (Finset.mem_filter.mp he₂).2
      have h₁ : Finset.image f Finset.univ = e₁.erase i := (Finset.mem_filter.mp hf₁).2
      have h₂ : Finset.image f Finset.univ = e₂.erase i := (Finset.mem_filter.mp hf₂).2
      calc
        e₁ = insert i (e₁.erase i) := (Finset.insert_erase hi₁).symm
        _ = insert i (Finset.image f Finset.univ) := by rw [h₁]
        _ = insert i (e₂.erase i) := by rw [h₂]
        _ = e₂ := Finset.insert_erase hi₂
    let T : Finset (Fin (k - 1) → Fin n) := (G.edges.filter (fun e => i ∈ e)).biUnion S
    have h_outside : ∀ f : Fin (k - 1) → Fin n, f ∉ T →
        Audit.A2916.adjTensor G (cons f) = 0 := by
      intro f hf
      dsimp only [Audit.A2916.adjTensor]
      refine if_neg fun hmem => hf ?_
      let e := Finset.image (cons f) Finset.univ
      have he_eq : e = insert i (Finset.image f Finset.univ) := himage_cons f
      have hi_e : i ∈ e := by
        rw [he_eq]
        exact Finset.mem_insert_self i _
      have hsub : e.erase i ⊆ Finset.image f Finset.univ := by
        intro a ha
        have hane : a ≠ i := (Finset.mem_erase.mp ha).1
        have hae : a ∈ insert i (Finset.image f Finset.univ) := he_eq ▸ (Finset.mem_erase.mp ha).2
        exact (Finset.mem_insert.mp hae).resolve_left hane
      have hcard_le : (Finset.image f Finset.univ).card ≤ (e.erase i).card := by
        rw [Finset.card_erase_of_mem hi_e, G.uniform e hmem]
        calc
          (Finset.image f Finset.univ).card ≤ (Finset.univ : Finset (Fin (k - 1))).card :=
            Finset.card_image_le
          _ = k - 1 := by rw [Finset.card_univ, Fintype.card_fin]
      have hfe : Finset.image f Finset.univ = e.erase i :=
        (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
      exact Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_filter.mpr ⟨hmem, hi_e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfe⟩⟩
    have hadj :
        (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ j ∈ e.erase i, x j := by
      calc
        (∑ f : Fin (k - 1) → Fin n,
            Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r))
          = ∑ f ∈ T, Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ T) fun f _ hf => ?_
            rw [h_outside f hf, zero_mul]
        _ = ∑ e ∈ G.edges.filter (fun e => i ∈ e),
              ∑ f ∈ S e, Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r) :=
            Finset.sum_biUnion hdisj
        _ = ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ j ∈ e.erase i, x j :=
            Finset.sum_congr rfl h_edge
    rw [hsplit, hid, hdeg, hadj]
  constructor
  · intro h k n E hk hn hE hunif hcored x mu heig hmu e he i j hi hj _hij hci hcj
    let G : Audit.A2916.KUniformHypergraph k n :=
      { edges := E
        hk := hk
        hn := hn
        uniform := hunif
        nonempty_edges := Finset.nonempty_iff_ne_empty.mpr hE }
    have heig' : Audit.A2916.IsHEigenpair (by have := G.hk; omega)
        (Audit.A2916.laplacianTensor G) mu x := by
      refine ⟨heig.1, fun v => ?_⟩
      rw [h_apply G mu x v, sub_eq_zero, Finset.sum_filter]
      exact heig.2 v
    exact h G hcored mu x heig' hmu e he i hi j hj hci hcj
  · intro h k n G hcored lam x heig hlam e he i hi j hj hci hcj
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, fun _ => rfl⟩
    · have heig' : Audit.A2916s1.laplacianHEigenvector k n G.edges x lam := by
        refine ⟨heig.1, fun v => ?_⟩
        have hv := heig.2 v
        rw [h_apply G lam x v, sub_eq_zero, Finset.sum_filter] at hv
        exact hv
      exact h k n G.edges G.hk G.hn (Finset.nonempty_iff_ne_empty.mp G.nonempty_edges)
        G.uniform hcored x lam heig' hlam e he i j hi hj hij hci hcj

end Sub.S2916s1
