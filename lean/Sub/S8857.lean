import Mathlib
import Audit.A5121
import Audit.A5121s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8857

open scoped Classical

private def embL (k h : ℕ) : Fin h ↪ Fin (h + k) :=
  ⟨fun j => ⟨j.val, by omega⟩, fun a b he => Fin.ext (by simpa using congrArg Fin.val he)⟩

private def embR (k h : ℕ) : Fin k ↪ Fin (h + k) :=
  ⟨fun i => ⟨h + i.val, by omega⟩, fun a b he => Fin.ext (by
    have := congrArg Fin.val he
    dsimp at this
    omega)⟩

@[simp] private lemma embL_val (k h : ℕ) (j : Fin h) : (embL k h j).val = j.val := rfl
@[simp] private lemma embR_val (k h : ℕ) (i : Fin k) : (embR k h i).val = h + i.val := rfl

private def symMat {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F) :
    Fin (h + k) → Fin (h + k) → F :=
  fun r t =>
    if hr : r.val < h then
      if ht : h ≤ t.val then c ⟨r.val, hr⟩ ⟨t.val - h, by omega⟩ else 0
    else
      if ht : t.val < h then c ⟨t.val, ht⟩ ⟨r.val - h, by omega⟩ else 0

private lemma symMat_symm {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (r t : Fin (h + k)) : symMat c r t = symMat c t r := by
  unfold symMat
  by_cases hr : r.val < h <;> by_cases ht : t.val < h
  · have h1 : ¬ h ≤ t.val := by omega
    have h2 : ¬ h ≤ r.val := by omega
    simp [hr, ht, h1, h2]
  · have h1 : h ≤ t.val := by omega
    simp [hr, ht, h1]
  · have h2 : h ≤ r.val := by omega
    simp [hr, ht, h2]
  · simp [hr, ht]

private lemma symMat_LR {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (j : Fin h) (i : Fin k) : symMat c (embL k h j) (embR k h i) = c j i := by
  unfold symMat
  have hj : (embL k h j).val < h := j.isLt
  have hi : h ≤ (embR k h i).val := by simp
  simp only [hj, ↓reduceDIte, hi]
  congr 1
  ext
  simp

private lemma symMat_RL {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (i : Fin k) (j : Fin h) : symMat c (embR k h i) (embL k h j) = c j i := by
  rw [symMat_symm, symMat_LR]

private lemma symMat_LL {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (a b : Fin h) : symMat c (embL k h a) (embL k h b) = 0 := by
  unfold symMat
  have ha : (embL k h a).val < h := a.isLt
  have hb : ¬ h ≤ (embL k h b).val := by simp
  simp [hb]

private lemma symMat_RR {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (a b : Fin k) : symMat c (embR k h a) (embR k h b) = 0 := by
  unfold symMat
  have ha : ¬ (embR k h a).val < h := by simp
  simp [ha]

private lemma symMat_reflected {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F) :
    Audit.A5121.reflectedSupport (symMat c) := by
  intro j i hne
  exact ⟨j, i, rfl, rfl, by rwa [symMat_symm]⟩

private lemma det_ne_zero_of_igp_transpose {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) (c : Fin h → Fin k → F)
    (higp : Audit.A5121s26.InGeneralPosition adj c)
    (I : Finset (Fin k)) (J : Finset (Fin h)) (e : I ≃ J)
    (hmatch : ∀ i : I, adj i.val (e i).val) :
    (Matrix.of (fun (i : I) (j : I) => c (e i).val j.val)).det ≠ 0 := by
  have h := higp I J e hmatch
  have htr : Matrix.of (fun (i : I) (j : I) => c (e i).val j.val) =
      (Matrix.of (fun (i : I) (j : I) => c (e j).val i.val)).transpose := by
    ext i j; rfl
  rw [htr, Matrix.det_transpose]
  exact h

private lemma eq_zero_of_mulVec_zero {F : Type} [Field F] [DecidableEq F] {n : Type}
    [Fintype n] [DecidableEq n] (M : Matrix n n F) (hdet : M.det ≠ 0)
    (x : n → F) (hx : ∀ i : n, ∑ j : n, M i j * x j = 0) :
    ∀ j : n, x j = 0 := by
  have hmv : M.mulVec x = 0 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct] using hx i
  have h0 : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  intro j; exact congrFun h0 j

private lemma perfect_symMat_symm {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (I J : Finset (Fin (h + k))) (hp : Audit.A5121.perfect (symMat c) I J) :
    Audit.A5121.perfect (symMat c) J I := by
  obtain ⟨⟨f, hfinj, hfmem⟩, hcard⟩ := hp
  let g : I → J := fun i => ⟨f i, (hfmem i).1⟩
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun a b he => hfinj (congrArg Subtype.val he), by simpa using hcard⟩
  let e : I ≃ J := Equiv.ofBijective g hgbij
  refine ⟨⟨fun j => (e.symm j).val, Subtype.val_injective.comp e.symm.injective, ?_⟩, hcard.symm⟩
  intro j
  refine ⟨(e.symm j).property, ?_⟩
  have hne := (hfmem (e.symm j)).2
  have heq : f (e.symm j) = j.val := congrArg Subtype.val (e.apply_symm_apply j)
  rw [heq] at hne
  rwa [symMat_symm]

private lemma card_split {k h : ℕ} (S : Finset (Fin (h + k))) :
    (Finset.univ.filter (fun a : Fin h => embL k h a ∈ S)).card +
    (Finset.univ.filter (fun a : Fin k => embR k h a ∈ S)).card = S.card := by
  let SL := Finset.univ.filter (fun a : Fin h => embL k h a ∈ S)
  let SR := Finset.univ.filter (fun a : Fin k => embR k h a ∈ S)
  have h1 : SL.card = (S.filter (fun a : Fin (h + k) => a.val < h)).card := by
    refine Finset.card_bij (fun a _ => embL k h a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, a.isLt⟩
    · intro a _ b _ he; exact (embL k h).injective he
    · intro b hb
      obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
      have heq : embL k h ⟨b.val, hlt⟩ = b := Fin.ext rfl
      refine ⟨⟨b.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩, heq⟩
  have h2 : SR.card = (S.filter (fun a : Fin (h + k) => ¬ a.val < h)).card := by
    refine Finset.card_bij (fun a _ => embR k h a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, by simp⟩
    · intro a _ b _ he; exact (embR k h).injective he
    · intro b hb
      obtain ⟨hbS, hge⟩ := Finset.mem_filter.mp hb
      have heq : embR k h ⟨b.val - h, by omega⟩ = b := Fin.ext (by simp; omega)
      refine ⟨⟨b.val - h, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩, heq⟩
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not (fun a : Fin (h + k) => a.val < h)

private lemma symMat_graphGP {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) [DecidableRel adj] (c : Fin h → Fin k → F)
    (hm : Audit.A5121s26.MatchesGraph adj c)
    (higp : Audit.A5121s26.InGeneralPosition adj c) :
    Audit.A5121.graphGP (symMat c) := by
  intro I J hp
  have hne_adj : ∀ (i : Fin k) (j : Fin h), c j i ≠ 0 → adj i j := by
    intro i j hne
    have hmem : i ∈ Audit.A5121s26.vecSupp (c j) := by
      simp [Audit.A5121s26.vecSupp, hne]
    rw [hm j] at hmem
    simpa [Audit.A5121s26.bipartiteNbr] using hmem
  have hcard_eq : Fintype.card ↥I = Fintype.card ↥J := by
    simpa [Fintype.card_coe] using hp.2
  -- Show mulVec : (J → F) → (I → F) is injective using perfect (symMat c) J I
  suffices hinj : Function.Injective (Audit.A5121.submat (symMat c) I J).mulVec by
    let g : I ≃ J := Fintype.equivOfCardEq hcard_eq
    let L : (J → F) →ₗ[F] (J → F) :=
      { toFun := fun x => (Audit.A5121.submat (symMat c) I J).mulVec x ∘ g.symm
        map_add' := fun x y => by simp [Matrix.mulVec_add]; rfl
        map_smul' := fun r x => by simp [Matrix.mulVec_smul]; rfl }
    have hLinj : Function.Injective L := by
      intro x y hxy
      apply hinj
      funext i
      have := congrFun hxy (g i)
      simpa [L] using this
    have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLinj
    refine ⟨hinj, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hLsurj (y ∘ g.symm)
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx (g i)
    simpa [L] using this
  -- Now prove injectivity of mulVec : (J → F) → (I → F)
  obtain ⟨⟨f, hf_inj, hf_mem⟩, hcard_JI⟩ := perfect_symMat_symm c I J hp
  intro x y hxy
  let d : J → F := x - y
  have hd : ∀ i : I, ∑ j : J, symMat c j.val i.val * d j = 0 := by
    intro i
    have h1 := congrFun hxy i
    simp only [Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
    change ∑ j : J, symMat c j.val i.val * (x j - y j) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h1
  let JL : Finset (Fin h) := Finset.univ.filter (fun a => embL k h a ∈ J)
  let JR : Finset (Fin k) := Finset.univ.filter (fun a => embR k h a ∈ J)
  let IL : Finset (Fin h) := Finset.univ.filter (fun a => embL k h a ∈ I)
  let IR : Finset (Fin k) := Finset.univ.filter (fun a => embR k h a ∈ I)
  have hJ_card : JL.card + JR.card = J.card := card_split J
  have hI_card : IL.card + IR.card = I.card := card_split I
  have hf_JL : ∀ a : JL, ∃ b : IR, f ⟨embL k h a.val, (Finset.mem_filter.mp a.property).2⟩ = embR k h b.val := by
    intro a
    have haJ : embL k h a.val ∈ J := (Finset.mem_filter.mp a.property).2
    have ⟨hmem, hne⟩ := hf_mem ⟨embL k h a.val, haJ⟩
    have hge : h ≤ (f ⟨embL k h a.val, haJ⟩).val := by
      by_contra hlt
      push Not at hlt
      have heq : f ⟨embL k h a.val, haJ⟩ = embL k h ⟨(f ⟨embL k h a.val, haJ⟩).val, hlt⟩ := Fin.ext rfl
      rw [heq, symMat_LL] at hne
      exact hne rfl
    let b : Fin k := ⟨(f ⟨embL k h a.val, haJ⟩).val - h, by omega⟩
    have hb_eq : f ⟨embL k h a.val, haJ⟩ = embR k h b := Fin.ext (by simp [b]; omega)
    refine ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hb_eq]⟩⟩, hb_eq⟩
  have hf_JR : ∀ a : JR, ∃ b : IL, f ⟨embR k h a.val, (Finset.mem_filter.mp a.property).2⟩ = embL k h b.val := by
    intro a
    have haJ : embR k h a.val ∈ J := (Finset.mem_filter.mp a.property).2
    have ⟨hmem, hne⟩ := hf_mem ⟨embR k h a.val, haJ⟩
    have hlt : (f ⟨embR k h a.val, haJ⟩).val < h := by
      by_contra hge
      push Not at hge
      have heq : f ⟨embR k h a.val, haJ⟩ = embR k h ⟨(f ⟨embR k h a.val, haJ⟩).val - h, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq, symMat_RR] at hne
      exact hne rfl
    let b : Fin h := ⟨(f ⟨embR k h a.val, haJ⟩).val, hlt⟩
    have hb_eq : f ⟨embR k h a.val, haJ⟩ = embL k h b := Fin.ext rfl
    refine ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hb_eq]⟩⟩, hb_eq⟩
  let g1 : JL → IR := fun a => (hf_JL a).choose
  let g2 : JR → IL := fun a => (hf_JR a).choose
  have hg1_inj : Function.Injective g1 := by
    intro a₁ a₂ heq
    have hfe : f ⟨embL k h a₁.val, (Finset.mem_filter.mp a₁.property).2⟩ =
        f ⟨embL k h a₂.val, (Finset.mem_filter.mp a₂.property).2⟩ := by
      rw [(hf_JL a₁).choose_spec, (hf_JL a₂).choose_spec, show (hf_JL a₁).choose = g1 a₁ from rfl,
        show (hf_JL a₂).choose = g1 a₂ from rfl, heq]
    exact Subtype.ext ((embL k h).injective (congrArg Subtype.val (hf_inj hfe)))
  have hg2_inj : Function.Injective g2 := by
    intro a₁ a₂ heq
    have hfe : f ⟨embR k h a₁.val, (Finset.mem_filter.mp a₁.property).2⟩ =
        f ⟨embR k h a₂.val, (Finset.mem_filter.mp a₂.property).2⟩ := by
      rw [(hf_JR a₁).choose_spec, (hf_JR a₂).choose_spec, show (hf_JR a₁).choose = g2 a₁ from rfl,
        show (hf_JR a₂).choose = g2 a₂ from rfl, heq]
    exact Subtype.ext ((embR k h).injective (congrArg Subtype.val (hf_inj hfe)))
  have hle1 : JL.card ≤ IR.card := by simpa using Fintype.card_le_of_injective g1 hg1_inj
  have hle2 : JR.card ≤ IL.card := by simpa using Fintype.card_le_of_injective g2 hg2_inj
  have heq1 : JL.card = IR.card := by omega
  have heq2 : JR.card = IL.card := by omega
  let e1 : IR ≃ JL := (Equiv.ofBijective g1
    ((Fintype.bijective_iff_injective_and_card g1).mpr ⟨hg1_inj, by simpa using heq1⟩)).symm
  let e2 : JR ≃ IL := Equiv.ofBijective g2
    ((Fintype.bijective_iff_injective_and_card g2).mpr ⟨hg2_inj, by simpa using heq2⟩)
  have hm1 : ∀ b : IR, adj b.val (e1 b).val := by
    intro b
    have hne0 := (hf_mem ⟨embL k h (e1 b).val, (Finset.mem_filter.mp (e1 b).property).2⟩).2
    have hsp := (hf_JL (e1 b)).choose_spec
    have hg : g1 (e1 b) = b :=
      (Equiv.ofBijective g1 ((Fintype.bijective_iff_injective_and_card g1).mpr ⟨hg1_inj, by simpa using heq1⟩)).apply_symm_apply b
    rw [hsp, show (hf_JL (e1 b)).choose = g1 (e1 b) from rfl, hg, symMat_RL] at hne0
    exact hne_adj b.val (e1 b).val hne0
  have hm2 : ∀ a : JR, adj a.val (e2 a).val := by
    intro a
    have hne0 := (hf_mem ⟨embR k h a.val, (Finset.mem_filter.mp a.property).2⟩).2
    have hsp := (hf_JR a).choose_spec
    rw [hsp, show (hf_JR a).choose = e2 a from rfl, symMat_LR] at hne0
    exact hne_adj a.val (e2 a).val hne0
  let dL : JL → F := fun a => d ⟨embL k h a.val, (Finset.mem_filter.mp a.property).2⟩
  let dR : JR → F := fun a => d ⟨embR k h a.val, (Finset.mem_filter.mp a.property).2⟩
  have hsumR : ∀ a : JR, ∑ b : JR, c (e2 a).val b.val * dR b = 0 := by
    intro a
    have h0 := hd ⟨embL k h (e2 a).val, (Finset.mem_filter.mp (e2 a).property).2⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => j.val.val < h)] at h0
    have hzeroL : ∑ j ∈ Finset.univ.filter (fun j : J => j.val.val < h),
        symMat c j.val (embL k h (e2 a).val) * d j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hlt : j.val.val < h := (Finset.mem_filter.mp hj).2
        have heq : j.val = embL k h ⟨j.val.val, hlt⟩ := Fin.ext rfl
        rw [heq, symMat_LL, zero_mul]
    rw [hzeroL, zero_add] at h0
    rw [← h0]
    refine Finset.sum_bij (fun (b : JR) _ => ⟨embR k h b.val, (Finset.mem_filter.mp b.property).2⟩) ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro b₁ _ b₂ _ he; exact Subtype.ext ((embR k h).injective (congrArg Subtype.val he))
    · intro j hj
      have hge : h ≤ j.val.val := by have := (Finset.mem_filter.mp hj).2; omega
      have heq : embR k h ⟨j.val.val - h, by omega⟩ = j.val := Fin.ext (by simp; omega)
      refine ⟨⟨⟨j.val.val - h, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact j.property⟩⟩,
        Finset.mem_univ _, Subtype.ext heq⟩
    · intro b _; simp [dR, symMat_RL]
  have hdR_zero : ∀ b : JR, dR b = 0 :=
    eq_zero_of_mulVec_zero
      (Matrix.of (fun (a : JR) (b : JR) => c (e2 a).val b.val))
      (det_ne_zero_of_igp_transpose adj c higp JR IL e2 hm2)
      dR hsumR
  have hsumL : ∀ b : IR, ∑ a : IR, c (e1 a).val b.val * dL (e1 a) = 0 := by
    intro b
    have h0 := hd ⟨embR k h b.val, (Finset.mem_filter.mp b.property).2⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => j.val.val < h)] at h0
    have hzeroR : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ j.val.val < h),
        symMat c j.val (embR k h b.val) * d j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hge : h ≤ j.val.val := by have := (Finset.mem_filter.mp hj).2; omega
        have heq : j.val = embR k h ⟨j.val.val - h, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, symMat_RR, zero_mul]
    rw [hzeroR, add_zero] at h0
    rw [← h0]
    refine Finset.sum_bij (fun (a : IR) _ => ⟨embL k h (e1 a).val, (Finset.mem_filter.mp (e1 a).property).2⟩) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e1 a).val.isLt⟩
    · intro a₁ _ a₂ _ he; exact e1.injective (Subtype.ext ((embL k h).injective (congrArg Subtype.val he)))
    · intro j hj
      have hlt : j.val.val < h := (Finset.mem_filter.mp hj).2
      let a0 : JL := ⟨⟨j.val.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩
      refine ⟨e1.symm a0, Finset.mem_univ _, Subtype.ext (by rw [e1.apply_symm_apply]; rfl)⟩
    · intro a _; simp [dL, symMat_LR]
  have hdL_zero : ∀ a : IR, dL (e1 a) = 0 :=
    eq_zero_of_mulVec_zero
      (Matrix.of (fun (b : IR) (a : IR) => c (e1 a).val b.val))
      (higp IR JL e1 hm1)
      (fun a => dL (e1 a)) hsumL
  funext j
  have hd_j : d j = 0 := by
    by_cases hlt : j.val.val < h
    · let a0 : JL := ⟨⟨j.val.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩
      have := hdL_zero (e1.symm a0)
      rw [e1.apply_symm_apply] at this
      exact this
    · have heq : embR k h ⟨j.val.val - h, by omega⟩ = j.val := Fin.ext (by simp; omega)
      let b0 : JR := ⟨⟨j.val.val - h, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact j.property⟩⟩
      have := hdR_zero b0
      change d ⟨embR k h ⟨j.val.val - h, by omega⟩, _⟩ = 0 at this
      convert this using 2
      exact Subtype.ext heq.symm
  exact sub_eq_zero.mp hd_j

theorem solution : Audit.A5121.claim_26 ↔ Audit.A5121s26.claim_1 := by
  constructor
  · intro h F _ _ _ k h' adj _ c I J hm higp helim
    have hdisp : Audit.A5121.displayedPosition (symMat c) :=
      (Audit.A5121.displayed_iff (symMat c)).mpr
        ⟨symMat_graphGP adj c hm higp, symMat_reflected c⟩
    obtain ⟨μ, hμ_nz, hI_eq⟩ := helim
    let μ0 : Fin h' → F := fun j => if j ∈ J then μ j else 0
    let μ' : Fin (h' + k) → F := fun r =>
      if hr : r.val < h' then μ0 ⟨r.val, hr⟩ else 0
    let J' : Finset (Fin (h' + k)) := J.map (embL k h')
    let I' : Finset (Fin (h' + k)) := I.map (embR k h')
    have hnz_μ' : Audit.A5121.nz μ' = J' := by
      ext r
      simp only [Audit.A5121.nz, Finset.mem_filter, Finset.mem_univ, true_and, J', Finset.mem_map]
      constructor
      · intro hne
        by_cases hr : r.val < h'
        · simp only [μ', hr, ↓reduceDIte, μ0] at hne
          split_ifs at hne with hmJ
          · exact ⟨⟨r.val, hr⟩, hmJ, Fin.ext rfl⟩
          · exact (hne rfl).elim
        · simp [μ', hr] at hne
      · rintro ⟨j, hj, rfl⟩
        simp only [μ', embL_val, j.isLt, ↓reduceDIte, μ0, hj, ↓reduceIte]
        exact hμ_nz j hj
    have hcomb_R : ∀ i : Fin k, Audit.A5121.combine (symMat c) μ' (embR k h' i) =
        (∑ j ∈ J, μ j • c j) i := by
      intro i
      unfold Audit.A5121.combine
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (h' + k) => r.val < h')]
      have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (h' + k) => ¬ r.val < h'),
          μ' r * symMat c r (embR k h' i) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have : ¬ r.val < h' := (Finset.mem_filter.mp hr).2
          simp [μ', this]
      rw [hz, add_zero]
      have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin (h' + k) => r.val < h'),
          μ' r * symMat c r (embR k h' i) = ∑ j : Fin h', μ0 j * c j i := by
        symm
        refine Finset.sum_bij (fun (j : Fin h') _ => embL k h' j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro a _ b _ he; exact (embL k h').injective he
        · intro r hr
          exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; simp [μ', j.isLt, symMat_LR]
      rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin h' => j ∈ J)]
      have hz2 : ∑ j ∈ Finset.univ.filter (fun j : Fin h' => j ∉ J), μ0 j * c j i = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [μ0, (Finset.mem_filter.mp hj).2]
      rw [hz2, add_zero, show Finset.univ.filter (fun j : Fin h' => j ∈ J) = J by ext j; simp]
      exact Finset.sum_congr rfl fun j hj => by simp [μ0, hj]
    have helim' : Audit.A5121.eliminated (symMat c) I' J' := by
      refine ⟨μ', hnz_μ', ?_⟩
      ext r
      simp only [I', Finset.mem_map, Finset.mem_sdiff, Audit.A5121.unionN, Finset.mem_biUnion,
        Audit.A5121.nz, Finset.mem_filter, Finset.mem_univ, true_and, J']
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hI_eq] at hi
        obtain ⟨hiU, hiN⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hiU
        have hcij : c j i ≠ 0 := by
          have : i ∈ Audit.A5121s26.vecSupp (c j) := by rw [hm j]; exact hij
          exact (Finset.mem_filter.mp this).2
        refine ⟨⟨embL k h' j, ⟨j, hj, rfl⟩, by rwa [symMat_LR]⟩, ?_⟩
        rw [hcomb_R i]
        intro hne
        exact hiN (by simp [Audit.A5121s26.vecSupp]; simpa using hne)
      · rintro ⟨⟨t, ⟨j, hj, rfl⟩, hne⟩, hzero⟩
        have hge : h' ≤ r.val := by
          by_contra hlt
          push Not at hlt
          have heq : r = embL k h' ⟨r.val, hlt⟩ := Fin.ext rfl
          rw [heq, symMat_LL] at hne
          exact hne rfl
        let i : Fin k := ⟨r.val - h', by omega⟩
        have hr_eq : embR k h' i = r := Fin.ext (by simp [i]; omega)
        refine ⟨i, ?_, hr_eq⟩
        rw [hI_eq]
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · apply Finset.mem_biUnion.mpr
          refine ⟨j, hj, ?_⟩
          rw [← hm j]
          rw [← hr_eq, symMat_LR] at hne
          simp [Audit.A5121s26.vecSupp, hne]
        · rw [← hr_eq, hcomb_R i] at hzero
          simp [Audit.A5121s26.vecSupp]
          simpa using hzero
    have hres := h F (h' + k) (h' + k) (symMat c) hdisp I' J' helim'
    simpa [I', J'] using hres
  · intro h K _ _ k h' C hdisp I J helim
    have hgp : Audit.A5121.graphGP C := ((Audit.A5121.displayed_iff C).mp hdisp).1
    let adj : Fin k → Fin h' → Prop := fun i j => C j i ≠ 0
    have hm : Audit.A5121s26.MatchesGraph adj C := fun j => by
      ext i
      simp [Audit.A5121s26.vecSupp, Audit.A5121s26.bipartiteNbr, adj]
    have higp : Audit.A5121s26.InGeneralPosition adj C := by
      intro I0 J0 e he
      have hperf : Audit.A5121.perfect C I0 J0 := by
        refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ⟨(e i).property, he i⟩⟩, ?_⟩
        simpa [Fintype.card_coe] using Fintype.card_congr e
      have hbij := hgp I0 J0 hperf
      let M : Matrix I0 I0 K := Matrix.of fun i j => C (e j).val i.val
      intro hd
      obtain ⟨x, hx0, hmx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      let y : J0 → K := fun j => x (e.symm j)
      have hmy : (Audit.A5121.submat C I0 J0).mulVec y = 0 := by
        funext i
        have h1 := congrFun hmx i
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
        simp only [Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply, y]
        rw [← h1]
        exact Fintype.sum_equiv e.symm _ _ fun j => by simp
      have hy0 : y = 0 := hbij.1 (by simpa using hmy)
      apply hx0
      funext j
      have := congrFun hy0 (e j)
      simpa [y] using this
    obtain ⟨μ, hnz, hIeq⟩ := helim
    have helim' : Audit.A5121s26.IsEliminated adj C I J := by
      refine ⟨μ, fun j hj => by rw [← hnz] at hj; exact (Finset.mem_filter.mp hj).2, ?_⟩
      rw [hIeq]
      have hsum_eq : ∀ i : Fin k, ∑ j : Fin h', μ j * C j i = ∑ j ∈ J, μ j * C j i := by
        intro i
        symm
        apply Finset.sum_subset (Finset.subset_univ J)
        intro j _ hj
        have : μ j = 0 := by
          by_contra hne
          exact hj (by rw [← hnz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [this]
      ext i
      simp only [Finset.mem_sdiff, Audit.A5121.unionN, Finset.mem_biUnion, Audit.A5121.nz,
        Audit.A5121s26.bipartiteNbr, Audit.A5121s26.vecSupp, Finset.mem_filter, Finset.mem_univ,
        true_and, Audit.A5121.combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, adj, hsum_eq]
    exact h K k h' adj C I J hm higp helim'

end Sub.S8857
