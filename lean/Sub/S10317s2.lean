import Mathlib
import Audit.A10317
import Audit.A10317s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10317s2

open scoped Classical

private lemma mem_copies_iff_isCopy {h n : ℕ}
    (H : Audit.A10317.Graph h) (G : Audit.A10317.Graph n)
    (p : Audit.A10317.CopyData n) :
    p ∈ Audit.A10317.copies H G ↔ Audit.A10317s2.isCopy H G p := by
  rcases p with ⟨V₀, E₀⟩
  have h_img_v (u : Fin h → Fin n) :
      Finset.univ.image u = V₀ ↔ ∀ x : Fin n, x ∈ V₀ ↔ ∃ i : Fin h, u i = x := by
    rw [Finset.ext_iff]
    refine forall_congr' fun x => ?_
    have hsub : (∃ i ∈ (Finset.univ : Finset (Fin h)), u i = x) ↔ ∃ i : Fin h, u i = x := by
      constructor
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
    rw [Finset.mem_image, hsub]
    exact iff_comm
  have h_img_e (u : Fin h → Fin n) :
      H.edgeFinset.image (Sym2.map u) = E₀ ↔
        ∀ ed : Sym2 (Fin n), ed ∈ E₀ ↔ ∃ i j : Fin h, H.Adj i j ∧ ed = s(u i, u j) := by
    rw [Finset.ext_iff]
    refine forall_congr' fun ed => ?_
    have hsub : (∃ e' ∈ H.edgeFinset, Sym2.map u e' = ed) ↔
        ∃ i j : Fin h, H.Adj i j ∧ ed = s(u i, u j) := by
      constructor
      · rintro ⟨e', he', rfl⟩
        revert he'
        refine Sym2.ind (fun i j hij => ?_) e'
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hij
        exact ⟨i, j, hij, rfl⟩
      · rintro ⟨i, j, hij, rfl⟩
        refine ⟨s(i, j), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hij
    rw [Finset.mem_image, hsub]
    exact iff_comm
  unfold Audit.A10317.copies Audit.A10317.embeds Audit.A10317s2.isCopy
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨u, ⟨hinj, hadj⟩, hV, hE⟩
    exact ⟨u, hinj, hadj, (h_img_v u).mp hV, (h_img_e u).mp hE⟩
  · rintro ⟨u, hinj, hadj, hV, hE⟩
    exact ⟨u, ⟨hinj, hadj⟩, (h_img_v u).mpr hV, (h_img_e u).mpr hE⟩

private lemma copies_eq_numCopies {h n : ℕ}
    (H : Audit.A10317.Graph h) (G : Audit.A10317.Graph n) :
    (Audit.A10317.copies H G).card = Audit.A10317s2.numCopies H G := by
  unfold Audit.A10317s2.numCopies
  congr 1
  ext p
  rw [Finset.mem_filter, mem_copies_iff_isCopy]
  exact ⟨fun hp => ⟨Finset.mem_univ p, hp⟩, fun hp => hp.2⟩

private lemma coversBy_iff_isEdgePartitionedByCopies {h n : ℕ}
    (H : Audit.A10317.Graph h) (G : Audit.A10317.Graph n) (e : ℝ) :
    Audit.A10317.coversBy H G e ↔
      ∃ m : ℕ, (m : ℝ) = e * (n : ℝ) ^ 2 ∧
        Audit.A10317s2.isEdgePartitionedByCopies H G m := by
  constructor
  · rintro ⟨C, hC_sub, hC_card, hC_ne, hC_disj, hC_cov⟩
    refine ⟨C.card, ?_, C.image Prod.snd, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_pow] using hC_card
    · refine Finset.card_image_of_injOn ?_
      intro c₁ hc₁ c₂ hc₂ heq
      rcases eq_or_ne c₁ c₂ with rfl | hne
      · rfl
      · obtain ⟨x, hx⟩ := hC_ne c₁ hc₁
        exact False.elim (Finset.disjoint_left.mp (hC_disj hc₁ hc₂ hne) hx (heq ▸ hx))
    · rintro E₀ hE₀
      rcases Finset.mem_image.mp hE₀ with ⟨c, hc, rfl⟩
      exact hC_ne c hc
    · rintro E₁ hE₁ E₂ hE₂ hne
      rcases Finset.mem_image.mp hE₁ with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp hE₂ with ⟨c₂, hc₂, rfl⟩
      exact hC_disj hc₁ hc₂ (fun heq => hne (congrArg Prod.snd heq))
    · intro ed
      rw [← SimpleGraph.mem_edgeFinset, ← hC_cov, Finset.mem_biUnion]
      constructor
      · rintro ⟨c, hc, hed⟩
        exact ⟨c.2, Finset.mem_image_of_mem Prod.snd hc, hed⟩
      · rintro ⟨E₀, hE₀, hed⟩
        rcases Finset.mem_image.mp hE₀ with ⟨c, hc, rfl⟩
        exact ⟨c, hc, hed⟩
    · rintro E₀ hE₀
      rcases Finset.mem_image.mp hE₀ with ⟨c, hc, rfl⟩
      exact ⟨c.1, (mem_copies_iff_isCopy H G c).mp (hC_sub hc)⟩
  · rintro ⟨m, hm_eq, PE, hPE_card, hPE_ne, hPE_disj, hPE_cov, hPE_copy⟩
    let pick : Finset (Sym2 (Fin n)) → Audit.A10317.CopyData n :=
      fun E₀ => if hE : E₀ ∈ PE then (Classical.choose (hPE_copy E₀ hE), E₀) else (∅, E₀)
    have hpick_snd : ∀ E₀, (pick E₀).2 = E₀ := fun E₀ => by
      by_cases hE : E₀ ∈ PE
      · dsimp only [pick]; rw [dif_pos hE]
      · dsimp only [pick]; rw [dif_neg hE]
    have hpick_inj : Function.Injective pick := by
      intro E₁ E₂ h12
      rw [← hpick_snd E₁, ← hpick_snd E₂, h12]
    refine ⟨PE.image pick, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨E₀, hE₀, rfl⟩
      rw [mem_copies_iff_isCopy]
      dsimp only [pick]
      rw [dif_pos hE₀]
      exact Classical.choose_spec (hPE_copy E₀ hE₀)
    · rw [Finset.card_image_of_injective PE hpick_inj, hPE_card]
      simpa only [Nat.cast_pow] using hm_eq
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨E₀, hE₀, rfl⟩
      rw [hpick_snd]
      exact hPE_ne E₀ hE₀
    · intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_image.mp hc₁ with ⟨E₁, hE₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨E₂, hE₂, rfl⟩
      change Disjoint (pick E₁).2 (pick E₂).2
      rw [hpick_snd, hpick_snd]
      exact hPE_disj E₁ hE₁ E₂ hE₂ (fun hE => hne (congrArg pick hE))
    · ext ed
      rw [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset, hPE_cov]
      constructor
      · rintro ⟨c, hc, hed⟩
        rcases Finset.mem_image.mp hc with ⟨E₀, hE₀, rfl⟩
        rw [hpick_snd] at hed
        exact ⟨E₀, hE₀, hed⟩
      · rintro ⟨E₀, hE₀, hed⟩
        refine ⟨pick E₀, Finset.mem_image_of_mem pick hE₀, ?_⟩
        rw [hpick_snd]
        exact hed

private lemma partitionOf_iff_isPartition {n : ℕ} (P : Audit.A10317.Parts n) :
    Audit.A10317.partitionOf P ↔ Audit.A10317s2.isPartition P := by
  constructor
  · rintro ⟨hne, hdisj, hcov⟩
    refine ⟨hne, fun A hA B hB hAB => hdisj hA hB hAB, fun v => ?_⟩
    have hv : v ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hv with ⟨A, hA, hvA⟩
    exact ⟨A, hA, hvA⟩
  · rintro ⟨hne, hdisj, hcov⟩
    refine ⟨hne, fun A hA B hB hAB => hdisj A hA B hB hAB, ?_⟩
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hcov v

private lemma image_symm_image {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (A : Finset V₁) :
    (A.image f).image f.symm = A := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    rw [f.symm_apply_apply]
    exact ha
  · intro hx
    exact ⟨f x, ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩

private lemma image_injective {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) :
    Function.Injective (Finset.image f) := by
  intro A B h
  have h' := congrArg (Finset.image f.symm) h
  rw [image_symm_image, image_symm_image] at h'
  exact h'

private lemma image_symm_image_parts {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (P : Finset (Finset V₁)) :
    (P.image (Finset.image f)).image (Finset.image f.symm) = P := by
  ext A
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
    rw [image_symm_image]
    exact hC
  · intro hA
    exact ⟨A.image f, ⟨A, hA, rfl⟩, image_symm_image f A⟩

private lemma image_subset_image_iff {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (A B : Finset V₁) :
    A.image f ⊆ B.image f ↔ A ⊆ B := by
  constructor
  · intro h x hx
    have hx' : f x ∈ B.image f := h (Finset.mem_image_of_mem f hx)
    rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
    rw [← f.injective hyx]
    exact hy
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_image_of_mem f (h hx)

private lemma disjoint_image_iff {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (A B : Finset V₁) :
    Disjoint (A.image f) (B.image f) ↔ Disjoint A B := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h x hxA hxB
    exact h (Finset.mem_image_of_mem f hxA) (Finset.mem_image_of_mem f hxB)
  · intro h y hyA hyB
    rcases Finset.mem_image.mp hyA with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hyB with ⟨x₂, hx₂, heq⟩
    rw [f.injective heq] at hx₂
    exact h hx₁ hx₂

private lemma filter_card_eq_sum_card {V : Type} [Fintype V]
    (P : Finset (Finset V)) (hP : Audit.A10317s2.isPartition P) (r : ℕ)
    {d1 : DecidablePred (fun v : V => ¬ (∃ A ∈ P, v ∈ A ∧ A.card = r))}
    {d2 : DecidablePred (fun A : Finset V => A.card ≠ r)} :
    (@Finset.filter V (fun v : V => ¬ (∃ A ∈ P, v ∈ A ∧ A.card = r)) d1 Finset.univ).card =
      ∑ A ∈ @Finset.filter (Finset V) (fun A : Finset V => A.card ≠ r) d2 P, A.card := by
  have h_eq :
      @Finset.filter V (fun v : V => ¬ (∃ A ∈ P, v ∈ A ∧ A.card = r)) d1 Finset.univ =
        (@Finset.filter (Finset V) (fun A : Finset V => A.card ≠ r) d2 P).biUnion id := by
    ext v
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, id_eq]
    constructor
    · intro hv
      obtain ⟨A, hAP, hvA⟩ := hP.2.2 v
      refine ⟨A, ?_, hvA⟩
      rw [Finset.mem_filter]
      exact ⟨hAP, fun hcard => hv ⟨A, hAP, hvA, hcard⟩⟩
    · rintro ⟨A, hA, hvA⟩ ⟨B, hBP, hvB, hBeq⟩
      rw [Finset.mem_filter] at hA
      by_cases hAB : A = B
      · exact hA.2 (by rw [hAB, hBeq])
      · exact Finset.disjoint_left.mp (hP.2.1 A hA.1 B hBP hAB) hvA hvB
  rw [h_eq]
  refine Finset.card_biUnion ?_
  intro A hA B hB hAB
  rw [Finset.mem_coe, Finset.mem_filter] at hA hB
  exact hP.2.1 A hA.1 B hB.1 hAB

private lemma sum_filter_ne_image {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (P : Finset (Finset V₁)) (r : ℕ)
    {d1 : DecidablePred (fun A' : Finset V₂ => A'.card ≠ r)}
    {d2 : DecidablePred (fun A : Finset V₁ => A.card ≠ r)} :
    ∑ A' ∈ @Finset.filter (Finset V₂) (fun A' : Finset V₂ => A'.card ≠ r) d1
        (P.image (Finset.image f)), A'.card =
      ∑ A ∈ @Finset.filter (Finset V₁) (fun A : Finset V₁ => A.card ≠ r) d2 P, A.card := by
  have hfilt :
      @Finset.filter (Finset V₂) (fun A' : Finset V₂ => A'.card ≠ r) d1
          (P.image (Finset.image f)) =
        (@Finset.filter (Finset V₁) (fun A : Finset V₁ => A.card ≠ r) d2 P).image
          (Finset.image f) := by
    ext A'
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hne⟩
      refine ⟨A, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨hA, ?_⟩
      rwa [Finset.card_image_of_injective A f.injective] at hne
    · rintro ⟨A, hA, rfl⟩
      rw [Finset.mem_filter] at hA
      refine ⟨⟨A, hA.1, rfl⟩, ?_⟩
      rw [Finset.card_image_of_injective A f.injective]
      exact hA.2
  rw [hfilt, Finset.sum_image (fun A _ B _ h => image_injective f h)]
  refine Finset.sum_congr rfl fun A _ => Finset.card_image_of_injective A f.injective

private lemma ent_eq_entropyFn (x : ℝ) (hx : 0 ≤ x) :
    Audit.A10317.ent x = Audit.A10317s2.entropyFn x := by
  unfold Audit.A10317.ent Audit.A10317s2.entropyFn
  rcases lt_or_eq_of_le hx with hx_pos | rfl
  · rw [if_neg (ne_of_gt hx_pos), if_pos hx_pos]
  · rw [if_pos rfl, if_neg (lt_irrefl 0)]

private lemma value_eq_partsEntropy {n : ℕ} (G : Audit.A10317.Graph n)
    (P : Audit.A10317.Parts n) :
    Audit.A10317.value G P = Audit.A10317s2.partsEntropy G P P := by
  unfold Audit.A10317.value Audit.A10317s2.partsEntropy
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold Audit.A10317.area Audit.A10317.density
    Audit.A10317s2.pairEntropy Audit.A10317s2.edgeDensity
  have hcnt : ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card =
      Audit.A10317s2.edgeCount G A B := by
    unfold Audit.A10317s2.edgeCount
    exact congrArg Finset.card (by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter]
      exact Iff.rfl)
  rw [hcnt, Fintype.card_fin n]
  congr 1
  refine ent_eq_entropyFn _ ?_
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private def transportGraph {α β : Type} (e : α ≃ β) (G : SimpleGraph α) : SimpleGraph β where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨by intro x y h; rw [G.adj_comm]; exact h⟩
  loopless := ⟨by intro x; exact G.loopless.irrefl (e.symm x)⟩

private lemma isPartition_image {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (P : Finset (Finset V₁)) :
    Audit.A10317s2.isPartition P →
      Audit.A10317s2.isPartition (P.image (Finset.image f)) := by
  rintro ⟨hne, hdisj, hcov⟩
  refine ⟨?_, ?_, ?_⟩
  · intro A' hA'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases hne A hA with ⟨x, hx⟩
    exact ⟨f x, Finset.mem_image_of_mem f hx⟩
  · intro A' hA' B' hB' hne'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rw [disjoint_image_iff]
    exact hdisj A hA B hB (fun hAB => hne' (congrArg (Finset.image f) hAB))
  · intro y
    obtain ⟨A, hA, hy⟩ := hcov (f.symm y)
    refine ⟨A.image f, Finset.mem_image_of_mem (Finset.image f) hA, ?_⟩
    exact Finset.mem_image.mpr ⟨f.symm y, hy, f.apply_symm_apply y⟩

private lemma isRefinement_image {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (Q P : Finset (Finset V₁)) :
    Audit.A10317s2.isRefinement Q P →
      Audit.A10317s2.isRefinement (Q.image (Finset.image f)) (P.image (Finset.image f)) := by
  intro h B' hB'
  rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
  obtain ⟨A, hA, hBA⟩ := h B hB
  refine ⟨A.image f, Finset.mem_image_of_mem (Finset.image f) hA, ?_⟩
  rw [image_subset_image_iff]
  exact hBA

private lemma edgeCount_image {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hG : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y))
    (A B : Finset V₁) :
    Audit.A10317s2.edgeCount G₂ (A.image f) (B.image f) = Audit.A10317s2.edgeCount G₁ A B := by
  unfold Audit.A10317s2.edgeCount
  have hinj : Function.Injective (fun p : V₁ × V₁ => (f p.1, f p.2)) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) (f.injective h.2)
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext ⟨x', y'⟩
  have mem_prod₁ : ∀ p : V₁ × V₁, p ∈ Finset.product A B ↔ p.1 ∈ A ∧ p.2 ∈ B :=
    fun _ => Finset.mem_product
  have mem_prod₂ : ∀ p : V₂ × V₂, p ∈ Finset.product (A.image f) (B.image f) ↔
      p.1 ∈ A.image f ∧ p.2 ∈ B.image f :=
    fun _ => Finset.mem_product
  rw [Finset.mem_filter, Finset.mem_image, mem_prod₂]
  constructor
  · rintro ⟨⟨hx', hy'⟩, hadj⟩
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_filter, mem_prod₁]
    exact ⟨⟨hx, hy⟩, (hG x y).mpr hadj⟩
  · rintro ⟨⟨x, y⟩, hmem, heq⟩
    rw [Finset.mem_filter, mem_prod₁] at hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨⟨Finset.mem_image_of_mem f hmem.1.1, Finset.mem_image_of_mem f hmem.1.2⟩,
      (hG x y).mp hmem.2⟩

private lemma partsEntropy_image {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hG : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y))
    (P : Finset (Finset V₁)) :
    Audit.A10317s2.partsEntropy G₂ (P.image (Finset.image f)) (P.image (Finset.image f)) =
      Audit.A10317s2.partsEntropy G₁ P P := by
  unfold Audit.A10317s2.partsEntropy
  rw [Finset.sum_image (fun A _ B _ h => image_injective f h)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_image (fun A _ B _ h => image_injective f h)]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold Audit.A10317s2.pairEntropy Audit.A10317s2.edgeDensity
  rw [Finset.card_image_of_injective A f.injective,
    Finset.card_image_of_injective B f.injective,
    edgeCount_image f G₁ G₂ hG A B,
    ← Fintype.card_congr f]

private noncomputable def mapCopy {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂] (f : V₁ ≃ V₂) :
    Finset V₁ × Finset (Sym2 V₁) → Finset V₂ × Finset (Sym2 V₂) :=
  fun p => (p.1.image f, p.2.image (Sym2.map f))

private lemma sym2_map_symm_map {V₁ V₂ : Type} (f : V₁ ≃ V₂) (z : Sym2 V₁) :
    Sym2.map f.symm (Sym2.map f z) = z := by
  refine Sym2.ind (fun x y => ?_) z
  change s(f.symm (f x), f.symm (f y)) = s(x, y)
  rw [f.symm_apply_apply, f.symm_apply_apply]

private lemma sym2_image_symm_image {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ≃ V₂) (E : Finset (Sym2 V₁)) :
    (E.image (Sym2.map f)).image (Sym2.map f.symm) = E := by
  ext e
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e', ⟨e₀, he₀, rfl⟩, rfl⟩
    rw [sym2_map_symm_map]
    exact he₀
  · intro he
    exact ⟨Sym2.map f e, ⟨e, he, rfl⟩, sym2_map_symm_map f e⟩

private lemma mapCopy_symm {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂] (f : V₁ ≃ V₂)
    (p : Finset V₁ × Finset (Sym2 V₁)) :
    mapCopy f.symm (mapCopy f p) = p := by
  rcases p with ⟨V₀, E₀⟩
  simp only [mapCopy, image_symm_image, sym2_image_symm_image]

private lemma mapCopy_apply_symm {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂] (f : V₁ ≃ V₂)
    (q : Finset V₂ × Finset (Sym2 V₂)) :
    mapCopy f (mapCopy f.symm q) = q := by
  have h := mapCopy_symm f.symm q
  rwa [Equiv.symm_symm] at h

private lemma mapCopy_injective {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂] (f : V₁ ≃ V₂) :
    Function.Injective (mapCopy f) := by
  intro p₁ p₂ h
  have h' := congrArg (mapCopy f.symm) h
  rw [mapCopy_symm, mapCopy_symm] at h'
  exact h'

private lemma isCopy_map {VH₁ VH₂ V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (e : VH₁ ≃ VH₂) (f : V₁ ≃ V₂)
    (H₁ : SimpleGraph VH₁) (G₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph VH₂) (G₂ : SimpleGraph V₂)
    (hH : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v))
    (hG : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y))
    (p : Finset V₁ × Finset (Sym2 V₁)) :
    Audit.A10317s2.isCopy H₁ G₁ p → Audit.A10317s2.isCopy H₂ G₂ (mapCopy f p) := by
  rintro ⟨φ, hinj, hadj, hV, hE⟩
  refine ⟨fun i => f (φ (e.symm i)), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (hinj (f.injective hij))
  · intro i j hij
    apply (hG _ _).mp
    apply hadj
    apply (hH _ _).mpr
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hij
  · intro y
    change y ∈ p.1.image f ↔ ∃ i : VH₂, f (φ (e.symm i)) = y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, rfl⟩ := (hV x).mp hx
      exact ⟨e u, by rw [e.symm_apply_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨φ (e.symm i), (hV _).mpr ⟨e.symm i, rfl⟩, rfl⟩
  · intro ed
    change ed ∈ p.2.image (Sym2.map f) ↔
      ∃ i j : VH₂, H₂.Adj i j ∧ ed = s(f (φ (e.symm i)), f (φ (e.symm j)))
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      revert he₀
      refine Sym2.ind (fun x₁ x₂ hx => ?_) e₀
      obtain ⟨u, v, huv, huv_eq⟩ := (hE s(x₁, x₂)).mp hx
      refine ⟨e u, e v, (hH u v).mp huv, ?_⟩
      have hmap := congrArg (Sym2.map f) huv_eq
      change s(f x₁, f x₂) = s(f (φ u), f (φ v)) at hmap
      change s(f x₁, f x₂) = s(f (φ (e.symm (e u))), f (φ (e.symm (e v))))
      rw [hmap, e.symm_apply_apply, e.symm_apply_apply]
    · rintro ⟨i, j, hij, rfl⟩
      refine ⟨s(φ (e.symm i), φ (e.symm j)), ?_, rfl⟩
      refine (hE _).mpr ⟨e.symm i, e.symm j, ?_, rfl⟩
      apply (hH _ _).mpr
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hij

private lemma isCopy_iff_mapCopy {VH₁ VH₂ V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (e : VH₁ ≃ VH₂) (f : V₁ ≃ V₂)
    (H₁ : SimpleGraph VH₁) (G₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph VH₂) (G₂ : SimpleGraph V₂)
    (hH : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v))
    (hG : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y))
    (p : Finset V₁ × Finset (Sym2 V₁)) :
    Audit.A10317s2.isCopy H₁ G₁ p ↔ Audit.A10317s2.isCopy H₂ G₂ (mapCopy f p) := by
  constructor
  · exact isCopy_map e f H₁ G₁ H₂ G₂ hH hG p
  · intro hp
    have hH' : ∀ u v, H₂.Adj u v ↔ H₁.Adj (e.symm u) (e.symm v) := fun u v => by
      rw [hH (e.symm u) (e.symm v), e.apply_symm_apply, e.apply_symm_apply]
    have hG' : ∀ x y, G₂.Adj x y ↔ G₁.Adj (f.symm x) (f.symm y) := fun x y => by
      rw [hG (f.symm x) (f.symm y), f.apply_symm_apply, f.apply_symm_apply]
    have hp' := isCopy_map e.symm f.symm H₂ G₂ H₁ G₁ hH' hG' (mapCopy f p) hp
    rw [mapCopy_symm] at hp'
    exact hp'

private lemma numCopies_eq_transport {VH₁ VH₂ V₁ V₂ : Type}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (e : VH₁ ≃ VH₂) (f : V₁ ≃ V₂)
    (H₁ : SimpleGraph VH₁) (G₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph VH₂) (G₂ : SimpleGraph V₂)
    (hH : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v))
    (hG : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y)) :
    Audit.A10317s2.numCopies H₁ G₁ = Audit.A10317s2.numCopies H₂ G₂ := by
  unfold Audit.A10317s2.numCopies
  rw [← Finset.card_image_of_injective _ (mapCopy_injective f)]
  congr 1
  ext q
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact ⟨Finset.mem_univ _, (isCopy_iff_mapCopy e f H₁ G₁ H₂ G₂ hH hG p).mp hp.2⟩
  · rintro ⟨_, hq⟩
    refine ⟨mapCopy f.symm q, ?_, mapCopy_apply_symm f q⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hq' := (isCopy_iff_mapCopy e f H₁ G₁ H₂ G₂ hH hG (mapCopy f.symm q)).mpr
    rw [mapCopy_apply_symm f q] at hq'
    exact hq' hq

private lemma isEdgePartitionedByCopies_transport {VH₁ VH₂ V₁ V₂ : Type}
    [DecidableEq V₁] [DecidableEq V₂]
    (e : VH₁ ≃ VH₂) (f : V₁ ≃ V₂)
    (H₁ : SimpleGraph VH₁) (G₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph VH₂) (G₂ : SimpleGraph V₂)
    (hH : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v))
    (hG : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y))
    (m : ℕ) :
    Audit.A10317s2.isEdgePartitionedByCopies H₁ G₁ m →
      Audit.A10317s2.isEdgePartitionedByCopies H₂ G₂ m := by
  rintro ⟨PE, hPE_card, hPE_ne, hPE_disj, hPE_cov, hPE_copy⟩
  have hsym2_inj : Function.Injective (Sym2.map f) := by
    intro a b hab
    have hab' := congrArg (Sym2.map f.symm) hab
    rw [sym2_map_symm_map, sym2_map_symm_map] at hab'
    exact hab'
  have himg_inj : Function.Injective (Finset.image (Sym2.map f)) := by
    intro A B hAB
    have hAB' := congrArg (Finset.image (Sym2.map f.symm)) hAB
    rw [sym2_image_symm_image, sym2_image_symm_image] at hAB'
    exact hAB'
  refine ⟨PE.image (Finset.image (Sym2.map f)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ himg_inj, hPE_card]
  · rintro E₀' hE₀'
    rcases Finset.mem_image.mp hE₀' with ⟨E₀, hE₀, rfl⟩
    obtain ⟨ed, hed⟩ := hPE_ne E₀ hE₀
    exact ⟨Sym2.map f ed, Finset.mem_image_of_mem (Sym2.map f) hed⟩
  · rintro E₁' hE₁' E₂' hE₂' hne'
    rcases Finset.mem_image.mp hE₁' with ⟨E₁, hE₁, rfl⟩
    rcases Finset.mem_image.mp hE₂' with ⟨E₂, hE₂, rfl⟩
    rw [Finset.disjoint_left]
    intro ed hed₁ hed₂
    rcases Finset.mem_image.mp hed₁ with ⟨ed₁, hed₁', rfl⟩
    rcases Finset.mem_image.mp hed₂ with ⟨ed₂, hed₂', heq⟩
    rw [hsym2_inj heq] at hed₂'
    exact Finset.disjoint_left.mp
      (hPE_disj E₁ hE₁ E₂ hE₂ (fun h12 => hne' (congrArg (Finset.image (Sym2.map f)) h12)))
      hed₁' hed₂'
  · intro ed
    refine Sym2.ind (fun y₁ y₂ => ?_) ed
    have h1 : s(y₁, y₂) ∈ G₂.edgeSet ↔ s(f.symm y₁, f.symm y₂) ∈ G₁.edgeSet := by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, hG (f.symm y₁) (f.symm y₂),
        f.apply_symm_apply, f.apply_symm_apply]
    rw [h1, hPE_cov]
    constructor
    · rintro ⟨E₀, hE₀, hed⟩
      refine ⟨E₀.image (Sym2.map f), Finset.mem_image_of_mem _ hE₀, ?_⟩
      refine Finset.mem_image.mpr ⟨s(f.symm y₁, f.symm y₂), hed, ?_⟩
      change s(f (f.symm y₁), f (f.symm y₂)) = s(y₁, y₂)
      rw [f.apply_symm_apply, f.apply_symm_apply]
    · rintro ⟨E₀', hE₀', hed'⟩
      rcases Finset.mem_image.mp hE₀' with ⟨E₀, hE₀, rfl⟩
      rcases Finset.mem_image.mp hed' with ⟨e₀, he₀, heq⟩
      refine ⟨E₀, hE₀, ?_⟩
      have heq' := congrArg (Sym2.map f.symm) heq
      change Sym2.map f.symm (Sym2.map f e₀) = s(f.symm y₁, f.symm y₂) at heq'
      rw [sym2_map_symm_map] at heq'
      rw [← heq']
      exact he₀
  · rintro E₀' hE₀'
    rcases Finset.mem_image.mp hE₀' with ⟨E₀, hE₀, rfl⟩
    obtain ⟨V₀, hcopy⟩ := hPE_copy E₀ hE₀
    exact ⟨V₀.image f, isCopy_map e f H₁ G₁ H₂ G₂ hH hG (V₀, E₀) hcopy⟩

private lemma claim_2_to_claim_1 (h2 : Audit.A10317.claim_2) : Audit.A10317s2.claim_1 := by
  intro h VH _ H hVH n V _ G hV ε₀ ⟨m, hm_eq, hpart⟩ n₀ hn₀_pos hn₀_le T P
    hP_part hP_card hP_max hP_unbal hcopies
  let e : VH ≃ Fin h := Fintype.equivFinOfCardEq hVH
  let f : V ≃ Fin n := Fintype.equivFinOfCardEq hV
  let H' : Audit.A10317.Graph h := transportGraph e H
  let G' : Audit.A10317.Graph n := transportGraph f G
  let P' : Audit.A10317.Parts n := P.image (Finset.image f)
  have hH : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v) := fun u v => by
    change H.Adj u v ↔ H.Adj (e.symm (e u)) (e.symm (e v))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hG : ∀ x y, G.Adj x y ↔ G'.Adj (f x) (f y) := fun x y => by
    change G.Adj x y ↔ G.Adj (f.symm (f x)) (f.symm (f y))
    rw [f.symm_apply_apply, f.symm_apply_apply]
  have hcov' : Audit.A10317.coversBy H' G' ε₀ := by
    rw [coversBy_iff_isEdgePartitionedByCopies]
    exact ⟨m, hm_eq, isEdgePartitionedByCopies_transport e f H G H' G' hH hG m hpart⟩
  have hP'_part_s2 : Audit.A10317s2.isPartition P' := isPartition_image f P hP_part
  have hP'_part : Audit.A10317.partitionOf P' := (partitionOf_iff_isPartition P').mpr hP'_part_s2
  have hP'_card : (P'.card : ℝ) ≤ (T : ℝ) := by
    dsimp only [P']
    rw [Finset.card_image_of_injective P (image_injective f)]
    exact Nat.cast_le.mpr hP_card
  have hP'_bal : Audit.A10317.balanced P' n₀ (ε₀ / 8) := by
    refine ⟨?_, ?_⟩
    · intro A' hA'
      dsimp only [P'] at hA'
      rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
      rw [Finset.card_image_of_injective A f.injective]
      exact hP_max A hA
    · refine le_trans (le_of_eq (congrArg (Nat.cast (R := ℝ)) ?_)) hP_unbal
      dsimp only [P']
      exact (sum_filter_ne_image (d2 := fun _ => Classical.propDecidable _) f P n₀).trans
        (filter_card_eq_sum_card (d2 := fun _ => Classical.propDecidable _) P hP_part n₀).symm
  have hcopies' : ((Audit.A10317.copies H' G').card : ℝ) ≤
      ((2 : ℝ) ^ ((40 / ε₀) ^ (h ^ 2)))⁻¹ * ((T : ℝ) ^ h)⁻¹ * (n : ℝ) ^ h := by
    rw [copies_eq_numCopies, ← numCopies_eq_transport e f H G H' G' hH hG]
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← zpow_natCast (T : ℝ) h, ← zpow_neg]
    exact hcopies
  obtain ⟨Q', hQ'_part, hQ'_finer, hQ'_card, hQ'_val, r, hQ'_bal⟩ :=
    h2 h H' n G' ε₀ hcov' n₀ hn₀_pos hn₀_le (T : ℝ) P' hP'_part hP'_card hP'_bal
      (by simpa only [Nat.cast_pow] using hcopies')
  have hQ'_part_s2 : Audit.A10317s2.isPartition Q' := (partitionOf_iff_isPartition Q').mp hQ'_part
  let Q : Finset (Finset V) := Q'.image (Finset.image f.symm)
  have hQ_part : Audit.A10317s2.isPartition Q := isPartition_image f.symm Q' hQ'_part_s2
  refine ⟨Q, hQ_part, ?_, ?_, ?_, r, ?_, ?_⟩
  · have h_ref := isRefinement_image f.symm Q' P' hQ'_finer
    dsimp only [P'] at h_ref
    rw [image_symm_image_parts] at h_ref
    exact h_ref
  · dsimp only [Q]
    rw [Finset.card_image_of_injective Q' (image_injective f.symm)]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) ^ (((50 : ℝ) / ε₀) ^ (h ^ 2)))) T]
    exact hQ'_card
  · rw [← partsEntropy_image f G G' hG P]
    have hG' : ∀ x y, G'.Adj x y ↔ G.Adj (f.symm x) (f.symm y) := fun x y => Iff.rfl
    dsimp only [Q]
    rw [partsEntropy_image f.symm G' G hG' Q']
    rw [← value_eq_partsEntropy G' (P.image (Finset.image f)), ← value_eq_partsEntropy G' Q']
    exact hQ'_val
  · refine le_trans (le_of_eq (congrArg (Nat.cast (R := ℝ)) ?_)) hQ'_bal.2
    exact (filter_card_eq_sum_card (d2 := fun _ => Classical.propDecidable _) Q hQ_part r).trans
      (sum_filter_ne_image (d1 := fun _ => Classical.propDecidable _) f.symm Q' r)
  · intro A hA hne
    dsimp only [Q] at hA
    rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
    rw [Finset.card_image_of_injective A' f.symm.injective] at hne ⊢
    exact lt_of_le_of_ne (hQ'_bal.1 A' hA') hne

private lemma claim_1_to_claim_2 (h1 : Audit.A10317s2.claim_1) : Audit.A10317.claim_2 := by
  intro h H n G e hcov m hm_pos hm_le T P hP_part hP_card hP_bal hcopies
  have hcov' : ∃ k : ℕ, (k : ℝ) = e * (n : ℝ) ^ 2 ∧
      Audit.A10317s2.isEdgePartitionedByCopies H G k :=
    (coversBy_iff_isEdgePartitionedByCopies H G e).mp hcov
  have hP_part' : Audit.A10317s2.isPartition P := (partitionOf_iff_isPartition P).mp hP_part
  have hmul_pos : 0 < e / 4 * (n : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr hm_pos) hm_le
  have hn_ne : (n : ℝ) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hmul_pos)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hn_ne)
  have hP_nonempty : P.Nonempty := by
    have hx : (⟨0, hn_pos⟩ : Fin n) ∈ P.biUnion id := by
      rw [hP_part.2.2]
      exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, _⟩
    exact ⟨A, hA⟩
  have hP_pos : 0 < P.card := hP_nonempty.card_pos
  have hP_real_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_pos
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le hP_real_pos hP_card
  have hpow_le : ∀ k : ℕ, (P.card : ℝ) ^ k ≤ T ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hP_card (Nat.cast_nonneg P.card)
        (pow_nonneg (le_trans (Nat.cast_nonneg P.card) hP_card) k)
  have ha_pos : 0 < (P.card : ℝ) ^ h := pow_pos hP_real_pos h
  have hb_pos : 0 < T ^ h := pow_pos hT_pos h
  have hinv_le : (T ^ h)⁻¹ ≤ ((P.card : ℝ) ^ h)⁻¹ := by
    have h1' : (P.card : ℝ) ^ h * (T ^ h)⁻¹ ≤ 1 := by
      calc (P.card : ℝ) ^ h * (T ^ h)⁻¹
          ≤ T ^ h * (T ^ h)⁻¹ :=
            mul_le_mul_of_nonneg_right (hpow_le h) (inv_nonneg.mpr (le_of_lt hb_pos))
        _ = 1 := by simp [ne_of_gt hb_pos]
    have h2' : ((P.card : ℝ) ^ h)⁻¹ * ((P.card : ℝ) ^ h * (T ^ h)⁻¹) ≤
        ((P.card : ℝ) ^ h)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr (le_of_lt ha_pos))
    rw [← mul_assoc] at h2'
    simpa [ne_of_gt ha_pos] using h2'
  have hcopies' : (Audit.A10317s2.numCopies H G : ℝ) ≤
      (2 : ℝ) ^ (-(((40 : ℝ) / e) ^ (h ^ 2))) * (P.card : ℝ) ^ (-(h : ℤ)) * (n : ℝ) ^ h := by
    rw [← copies_eq_numCopies, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      zpow_neg, zpow_natCast]
    have hcopies_norm : ((Audit.A10317.copies H G).card : ℝ) ≤
        ((2 : ℝ) ^ ((40 / e) ^ (h ^ 2)))⁻¹ * (T ^ h)⁻¹ * (n : ℝ) ^ h := by
      simpa only [Nat.cast_pow] using hcopies
    refine le_trans hcopies_norm ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg n) h)
    exact mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
  obtain ⟨Q, hQ_part', hQ_finer, hQ_card, hQ_val, r, hQ_unbal, hQ_lt⟩ :=
    h1 h H (Fintype.card_fin h) n G (Fintype.card_fin n) e hcov' m hm_pos hm_le
      P.card P hP_part' le_rfl hP_bal.1
      (le_trans (le_of_eq (congrArg (Nat.cast (R := ℝ)) (filter_card_eq_sum_card P hP_part' m)))
        hP_bal.2)
      hcopies'
  have hQ_part : Audit.A10317.partitionOf Q := (partitionOf_iff_isPartition Q).mpr hQ_part'
  refine ⟨Q, hQ_part, hQ_finer, ?_, ?_, r, ?_⟩
  · have hB1 : 1 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((50 / e) ^ (h ^ 2))) :=
      Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    refine le_trans hQ_card ?_
    rw [← Real.rpow_natCast _ P.card]
    exact Real.rpow_le_rpow_of_exponent_le hB1 hP_card
  · rw [value_eq_partsEntropy, value_eq_partsEntropy]
    exact hQ_val
  · refine ⟨fun A hA => ?_, ?_⟩
    · by_cases hcard : A.card = r
      · exact le_of_eq hcard
      · exact le_of_lt (hQ_lt A hA hcard)
    · exact le_trans (le_of_eq (congrArg (Nat.cast (R := ℝ))
        (filter_card_eq_sum_card Q hQ_part' r).symm)) hQ_unbal

theorem solution : Audit.A10317.claim_2 ↔ Audit.A10317s2.claim_1 := by
  exact ⟨claim_2_to_claim_1, claim_1_to_claim_2⟩

end Sub.S10317s2
