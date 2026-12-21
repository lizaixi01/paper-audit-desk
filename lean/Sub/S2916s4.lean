import Mathlib
import Audit.A2916
import Audit.A2916s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s4

theorem solution : Audit.A2916.claim_4 ↔ Audit.A2916s4.claim_1 := by
  have htensor :
      ∀ {k n : ℕ} (G : Audit.A2916.KUniformHypergraph k n) (lam : ℝ) (x : Fin n → ℝ) (i : Fin n),
        Audit.A2916.tensorApply (by have := G.hk; omega)
          (fun idx => lam * Audit.A2916.idTensor k n idx - Audit.A2916.laplacianTensor G idx) x i =
        lam * x i ^ (k - 1) -
          Audit.A2916s4.lapAct
            ({ edges := G.edges, uniform := G.uniform, nontriv := G.nonempty_edges } :
              Audit.A2916s4.Hyp n k) x i := by
    intro k n G lam x i
    have hk : 1 ≤ k := by have := G.hk; omega
    let cons (f : Fin (k - 1) → Fin n) : Fin k → Fin n :=
      fun j => if h : j.1 = 0 then i else f ⟨j.1 - 1, by omega⟩
    have hconst : ∀ f : Fin (k - 1) → Fin n,
        (∀ a b : Fin k, cons f a = cons f b) ↔ ∀ r : Fin (k - 1), f r = i := by
      intro f
      constructor
      · intro hf r
        have h1 := hf ⟨r.1 + 1, by omega⟩ ⟨0, by omega⟩
        dsimp only [cons] at h1
        rw [dif_neg (Nat.succ_ne_zero r.1), dif_pos rfl] at h1
        exact h1
      · intro hf a b
        have hval : ∀ j : Fin k, cons f j = i := by
          intro j
          by_cases hj : j.1 = 0
          · dsimp only [cons]; exact dif_pos hj
          · dsimp only [cons]; exact (dif_neg hj).trans (hf ⟨j.1 - 1, by omega⟩)
        rw [hval a, hval b]
    have hsplit :
        Audit.A2916.tensorApply hk
          (fun idx => lam * Audit.A2916.idTensor k n idx - Audit.A2916.laplacianTensor G idx) x i =
        (∑ f : Fin (k - 1) → Fin n,
          (if ∀ r : Fin (k - 1), f r = i then lam - (G.degree i : ℝ) else 0) *
            ∏ r : Fin (k - 1), x (f r)) +
        (∑ f : Fin (k - 1) → Fin n,
          (if Finset.image (cons f) Finset.univ ∈ G.edges then
            (1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) else 0) *
            ∏ r : Fin (k - 1), x (f r)) := by
      unfold Audit.A2916.tensorApply Audit.A2916.idTensor Audit.A2916.laplacianTensor
        Audit.A2916.degTensor Audit.A2916.adjTensor
      dsimp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : ∀ r : Fin (k - 1), f r = i
      · have hc : ∀ a b : Fin k,
            (if h : a.1 = 0 then i else f ⟨a.1 - 1, by omega⟩) =
            (if h : b.1 = 0 then i else f ⟨b.1 - 1, by omega⟩) := (hconst f).2 hf
        rw [if_pos hf, if_pos hc, if_pos hc]
        dsimp only [cons]
        rw [dif_pos rfl]
        ring
      · have hc : ¬ ∀ a b : Fin k,
            (if h : a.1 = 0 then i else f ⟨a.1 - 1, by omega⟩) =
            (if h : b.1 = 0 then i else f ⟨b.1 - 1, by omega⟩) := fun h => hf ((hconst f).1 h)
        rw [if_neg hf, if_neg hc, if_neg hc]
        dsimp only [cons]
        ring
    have hdeg :
        (∑ f : Fin (k - 1) → Fin n,
          (if ∀ r : Fin (k - 1), f r = i then lam - (G.degree i : ℝ) else 0) *
            ∏ r : Fin (k - 1), x (f r)) =
        (lam - (G.degree i : ℝ)) * x i ^ (k - 1) := by
      rw [Finset.sum_eq_single_of_mem (fun _ => i) (Finset.mem_univ _)]
      · rw [if_pos (fun _ => rfl)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro f _ hf
        rw [if_neg (fun h => hf (funext h)), zero_mul]
    have hadj :
        (∑ f : Fin (k - 1) → Fin n,
          (if Finset.image (cons f) Finset.univ ∈ G.edges then
            (1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) else 0) *
            ∏ r : Fin (k - 1), x (f r)) =
        ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s := by
      have hcons_img : ∀ f : Fin (k - 1) → Fin n,
          Finset.image (cons f) Finset.univ = insert i (Finset.image f Finset.univ) := by
        intro f
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨j, rfl⟩
          by_cases hj : j.1 = 0
          · left; dsimp only [cons]; exact dif_pos hj
          · right
            refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
            dsimp only [cons]
            rw [dif_neg hj]
        · rintro (rfl | ⟨r, rfl⟩)
          · refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only [cons]
            exact dif_pos rfl
          · refine ⟨⟨r.1 + 1, by omega⟩, ?_⟩
            dsimp only [cons]
            exact dif_neg (Nat.succ_ne_zero r.1)
      have hfib :
          (∑ e ∈ G.edges.filter (fun e => i ∈ e),
            ∑ f ∈ Finset.univ.filter (fun f : Fin (k - 1) → Fin n =>
              Finset.image (cons f) Finset.univ = e),
              ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r)) =
          ∑ f : Fin (k - 1) → Fin n,
            (if Finset.image (cons f) Finset.univ ∈ G.edges then
              (1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) else 0) *
              ∏ r : Fin (k - 1), x (f r) := by
        calc
          (∑ e ∈ G.edges.filter (fun e => i ∈ e),
            ∑ f ∈ Finset.univ.filter (fun f : Fin (k - 1) → Fin n =>
              Finset.image (cons f) Finset.univ = e),
              ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r))
              = ∑ e ∈ G.edges.filter (fun e => i ∈ e),
                  ∑ f : Fin (k - 1) → Fin n,
                    if Finset.image (cons f) Finset.univ = e then
                      ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r)
                    else 0 := by
                refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_filter]
          _ = ∑ f : Fin (k - 1) → Fin n,
                ∑ e ∈ G.edges.filter (fun e => i ∈ e),
                  if Finset.image (cons f) Finset.univ = e then
                    ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r)
                  else 0 := Finset.sum_comm
          _ = ∑ f : Fin (k - 1) → Fin n,
                (if Finset.image (cons f) Finset.univ ∈ G.edges then
                  (1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ) else 0) *
                  ∏ r : Fin (k - 1), x (f r) := by
                refine Finset.sum_congr rfl fun f _ => ?_
                have hmem :
                    Finset.image (cons f) Finset.univ ∈ G.edges.filter (fun e => i ∈ e) ↔
                    Finset.image (cons f) Finset.univ ∈ G.edges := by
                  rw [Finset.mem_filter]
                  exact ⟨And.left, fun he => ⟨he, by
                    rw [hcons_img f]
                    exact Finset.mem_insert_self i _⟩⟩
                by_cases he : Finset.image (cons f) Finset.univ ∈ G.edges
                · have he' : Finset.image (cons f) Finset.univ ∈ G.edges.filter (fun e => i ∈ e) :=
                    hmem.2 he
                  rw [if_pos he,
                    Finset.sum_eq_single_of_mem (Finset.image (cons f) Finset.univ) he']
                  · rw [if_pos rfl]
                  · intro e _ hne
                    exact if_neg (Ne.symm hne)
                · have he' : Finset.image (cons f) Finset.univ ∉ G.edges.filter (fun e => i ∈ e) :=
                    fun h => he (hmem.1 h)
                  rw [if_neg he, zero_mul]
                  refine Finset.sum_eq_zero fun e he_e => ?_
                  exact if_neg (fun h => he' (by rw [h]; exact he_e))
      rw [← hfib]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_edge : e ∈ G.edges := (Finset.mem_filter.1 he).1
      have hi_e : i ∈ e := (Finset.mem_filter.1 he).2
      have hcard : (e.erase i).card = k - 1 := by
        rw [Finset.card_erase_of_mem hi_e, G.uniform e he_edge]
      have hmem_fiber : ∀ f : Fin (k - 1) → Fin n,
          f ∈ Finset.univ.filter (fun f => Finset.image (cons f) Finset.univ = e) ↔
          Finset.image f Finset.univ = e.erase i := by
        intro f
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨_, hcons_eq⟩
          rw [hcons_img f] at hcons_eq
          have hsub : e.erase i ⊆ Finset.image f Finset.univ := by
            intro v hv
            have hvi : v ≠ i := (Finset.mem_erase.1 hv).1
            have hve : v ∈ insert i (Finset.image f Finset.univ) := by
              rw [hcons_eq]; exact (Finset.mem_erase.1 hv).2
            exact (Finset.mem_insert.1 hve).resolve_left hvi
          have hle : (Finset.image f Finset.univ).card ≤ (e.erase i).card := by
            calc (Finset.image f Finset.univ).card
                ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
              _ = k - 1 := by rw [Finset.card_univ, Fintype.card_fin]
              _ = (e.erase i).card := hcard.symm
          exact (Finset.eq_of_subset_of_card_le hsub hle).symm
        · intro hfe
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hcons_img f, hfe, Finset.insert_erase hi_e]
      let e0 : Fin (k - 1) ≃ ↥(e.erase i) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
      have hbij_sum :
          (∑ _σ : Equiv.Perm (Fin (k - 1)),
            ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ s ∈ e.erase i, x s) =
          ∑ f ∈ Finset.univ.filter (fun f : Fin (k - 1) → Fin n =>
            Finset.image (cons f) Finset.univ = e),
            ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r) := by
        refine Finset.sum_bij (fun σ _ => fun r : Fin (k - 1) => (e0 (σ r)).1) ?_ ?_ ?_ ?_
        · intro σ _
          refine (hmem_fiber _).2 ?_
          ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, rfl⟩
            exact (e0 (σ r)).2
          · intro hv
            refine ⟨σ.symm (e0.symm ⟨v, hv⟩), ?_⟩
            have hval : e0 (σ (σ.symm (e0.symm ⟨v, hv⟩))) = ⟨v, hv⟩ := by
              rw [σ.apply_symm_apply, e0.apply_symm_apply]
            exact congrArg Subtype.val hval
        · intro σ₁ _ σ₂ _ h12
          exact Equiv.ext fun r => e0.injective (Subtype.ext (congrFun h12 r))
        · intro f hf
          have hfe : Finset.image f Finset.univ = e.erase i := (hmem_fiber f).1 hf
          have hmem_f : ∀ r : Fin (k - 1), f r ∈ e.erase i := fun r => by
            rw [← hfe]
            exact Finset.mem_image_of_mem f (Finset.mem_univ r)
          let φ : Fin (k - 1) → Fin (k - 1) := fun r => e0.symm ⟨f r, hmem_f r⟩
          have hsurj : Function.Surjective φ := by
            intro j
            have hy : (e0 j).1 ∈ Finset.image f Finset.univ := by
              rw [hfe]
              exact (e0 j).2
            obtain ⟨r, _, hr⟩ := Finset.mem_image.1 hy
            refine ⟨r, ?_⟩
            have heq : (⟨f r, hmem_f r⟩ : ↥(e.erase i)) = e0 j := Subtype.ext hr
            dsimp only [φ]
            rw [heq, e0.symm_apply_apply]
          have hbij : Function.Bijective φ :=
            (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, rfl⟩
          refine ⟨Equiv.ofBijective φ hbij, Finset.mem_univ _, ?_⟩
          funext r
          exact congrArg Subtype.val (e0.apply_symm_apply ⟨f r, hmem_f r⟩)
        · intro σ _
          refine congrArg (fun t : ℝ => ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * t) ?_
          rw [← Finset.prod_coe_sort (e.erase i) x]
          exact (Fintype.prod_equiv (σ.trans e0)
            (fun r => x (e0 (σ r)).1) (fun s => x s.1) (fun _ => rfl)).symm
      rw [← hbij_sum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      have hfac : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      rw [← mul_assoc, mul_one_div, div_self hfac, one_mul]
    rw [hsplit, hdeg, hadj]
    unfold Audit.A2916s4.lapAct Audit.A2916s4.deg Audit.A2916.KUniformHypergraph.degree
      Audit.A2916.KUniformHypergraph.incidentEdges
    dsimp only
    ring
  have heig :
      ∀ {k n : ℕ} (G : Audit.A2916.KUniformHypergraph k n) (lam : ℝ) (x : Fin n → ℝ),
        Audit.A2916.IsHEigenpair (by have := G.hk; omega) (Audit.A2916.laplacianTensor G) lam x ↔
        (x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) =
          Audit.A2916s4.lapAct
            ({ edges := G.edges, uniform := G.uniform, nontriv := G.nonempty_edges } :
              Audit.A2916s4.Hyp n k) x i) := by
    intro k n G lam x
    unfold Audit.A2916.IsHEigenpair
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [htensor G lam x i, sub_eq_zero]
  have hlam :
      ∀ {k n : ℕ} (G : Audit.A2916.KUniformHypergraph k n),
        Audit.A2916.largestHEigenvalue (by have := G.hk; omega) (Audit.A2916.laplacianTensor G) =
        Audit.A2916s4.lamL
          ({ edges := G.edges, uniform := G.uniform, nontriv := G.nonempty_edges } :
            Audit.A2916s4.Hyp n k) := by
    intro k n G
    unfold Audit.A2916.largestHEigenvalue Audit.A2916s4.lamL
    refine congrArg sSup ?_
    ext lam
    unfold Audit.A2916.IsHEigenvalue Audit.A2916s4.isHL
    exact exists_congr fun x => heig G lam x
  constructor
  · intro h4 n k hk hn G hcor x hx heq
    let G' : Audit.A2916.KUniformHypergraph k n :=
      { edges := G.edges, hk := hk, hn := hn, uniform := G.uniform, nonempty_edges := G.nontriv }
    have hG :
        ({ edges := G'.edges, uniform := G'.uniform, nontriv := G'.nonempty_edges } :
          Audit.A2916s4.Hyp n k) = G := rfl
    have hcor' : G'.IsCoredHypergraph := hcor
    have heig' : Audit.A2916.IsHEigenpair (by have := G'.hk; omega)
        (Audit.A2916.laplacianTensor G')
        (Audit.A2916.largestHEigenvalue (by have := G'.hk; omega)
          (Audit.A2916.laplacianTensor G')) x := by
      rw [hlam G', hG]
      exact (heig G' (Audit.A2916s4.lamL G) x).2 ⟨hx, by rw [hG]; exact heq⟩
    exact h4 G' hcor' x heig'
  · intro h1 k n G hcor x heigG
    let G' : Audit.A2916s4.Hyp n k :=
      { edges := G.edges, uniform := G.uniform, nontriv := G.nonempty_edges }
    have hpair := (heig G
      (Audit.A2916.largestHEigenvalue (by have := G.hk; omega)
        (Audit.A2916.laplacianTensor G)) x).1 heigG
    rw [hlam G] at hpair
    exact h1 n k G.hk G.hn G' hcor x hpair.1 hpair.2

end Sub.S2916s4
