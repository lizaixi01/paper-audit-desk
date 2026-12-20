import Mathlib
import Audit.A5121
import Audit.A5121s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8858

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
  simp

private lemma symMat_RR {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F)
    (a b : Fin k) : symMat c (embR k h a) (embR k h b) = 0 := by
  unfold symMat
  have ha : ¬ (embR k h a).val < h := by simp
  simp

private lemma symMat_reflected {F : Type} [Field F] {k h : ℕ} (c : Fin h → Fin k → F) :
    Audit.A5121.reflectedSupport (symMat c) := by
  intro j i hne
  exact ⟨j, i, rfl, rfl, by rwa [symMat_symm]⟩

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

private lemma graphGP_of_printed {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) [DecidableRel adj] (c : Fin h → Fin k → F)
    (higp : Audit.A5121s31.InGeneralPositionPrinted adj c) :
    Audit.A5121.graphGP c := by
  have hne_adj : ∀ (i : Fin k) (j : Fin h), c j i ≠ 0 → adj i j := by
    intro i j hne
    have hmem : i ∈ Audit.A5121s31.vecSupp (c j) := by simp [Audit.A5121s31.vecSupp, hne]
    rw [higp.1 j] at hmem
    simpa [Audit.A5121s31.nbhd] using hmem
  intro I J ⟨⟨f, hf_inj, hf_mem⟩, hcard⟩
  have hcard_eq : Fintype.card ↥I = Fintype.card ↥J := by
    simpa [Fintype.card_coe] using hcard
  let g : I → J := fun i => ⟨f i, (hf_mem i).1⟩
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun a b he => hf_inj (congrArg Subtype.val he), hcard_eq⟩
  let e : J ≃ I := (Equiv.ofBijective g hgbij).symm
  have he_adj : ∀ j : J, adj (e j).val j.val := by
    intro j
    have hne := (hf_mem (e j)).2
    have hfg : f (e j) = j.val := congrArg Subtype.val ((Equiv.ofBijective g hgbij).apply_symm_apply j)
    rw [hfg] at hne
    exact hne_adj (e j).val j.val hne
  have hdet_unit := higp.2 J I ⟨e, he_adj⟩ e
  have hdet_ne : (Matrix.of (fun (a b : J) => c a.val (e b).val)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp hdet_unit
  have hsub_det : (Matrix.of (fun (a b : I) => c (e.symm b).val a.val)).det ≠ 0 := by
    have htr : Matrix.of (fun (a b : I) => c (e.symm b).val a.val) =
        (Matrix.of (fun (a b : I) => c (e.symm a).val b.val)).transpose := by ext; rfl
    rw [htr, Matrix.det_transpose]
    have hre : Matrix.of (fun (a b : I) => c (e.symm a).val b.val) =
        (Matrix.of (fun (a b : J) => c a.val (e b).val)).submatrix e.symm e.symm := by
      ext a b; simp
    rw [hre, Matrix.det_submatrix_equiv_self]
    exact hdet_ne
  let M : Matrix I I F := Matrix.of (fun a b => c (e.symm b).val a.val)
  have hinv_bij : Function.Bijective M.mulVec := by
    have hlinj : Function.Injective M.mulVec := by
      intro x y hxy
      have h0 : M.mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hsub_det h0)
    exact ⟨hlinj, LinearMap.injective_iff_surjective.mp (show Function.Injective M.mulVecLin from hlinj)⟩
  constructor
  · intro x y hxy
    have hxy' : M.mulVec (x ∘ e.symm) = M.mulVec (y ∘ e.symm) := by
      funext a
      have h1 := congrFun hxy a
      simp only [M, Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
      trans ∑ b : J, c b.val a.val * x b
      · exact Fintype.sum_equiv e.symm _ _ fun b => by simp
      · rw [h1]
        symm
        exact Fintype.sum_equiv e.symm _ _ fun b => by simp
    have heq := hinv_bij.1 hxy'
    funext j
    have := congrFun heq (e j)
    simpa using this
  · intro y
    obtain ⟨x, hx⟩ := hinv_bij.2 y
    refine ⟨x ∘ e, funext fun a => ?_⟩
    have h1 := congrFun hx a
    simp only [M, Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    exact Fintype.sum_equiv e _ _ fun b => by simp

private lemma symMat_graphGP_of_gp {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (c : Fin h → Fin k → F) (hgp : Audit.A5121.graphGP c) :
    Audit.A5121.graphGP (symMat c) := by
  intro I J hp
  have hcard_eq : Fintype.card ↥I = Fintype.card ↥J := by
    simpa [Fintype.card_coe] using hp.2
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
  have hperf1 : Audit.A5121.perfect c IR JL := by
    refine ⟨⟨fun b => (e1 b).val, Subtype.val_injective.comp e1.injective, fun b => ?_⟩, heq1.symm⟩
    refine ⟨(e1 b).property, ?_⟩
    have hne0 := (hf_mem ⟨embL k h (e1 b).val, (Finset.mem_filter.mp (e1 b).property).2⟩).2
    have hsp := (hf_JL (e1 b)).choose_spec
    have hg : g1 (e1 b) = b :=
      (Equiv.ofBijective g1 ((Fintype.bijective_iff_injective_and_card g1).mpr ⟨hg1_inj, by simpa using heq1⟩)).apply_symm_apply b
    rw [hsp, show (hf_JL (e1 b)).choose = g1 (e1 b) from rfl, hg, symMat_RL] at hne0
    exact hne0
  have hperf2 : Audit.A5121.perfect c JR IL := by
    refine ⟨⟨fun a => (e2 a).val, Subtype.val_injective.comp e2.injective, fun a => ?_⟩, heq2⟩
    refine ⟨(e2 a).property, ?_⟩
    have hne0 := (hf_mem ⟨embR k h a.val, (Finset.mem_filter.mp a.property).2⟩).2
    have hsp := (hf_JR a).choose_spec
    rw [hsp, show (hf_JR a).choose = e2 a from rfl, symMat_LR] at hne0
    exact hne0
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
  have hdR_zero : ∀ b : JR, dR b = 0 := by
    have hbij2 := hgp JR IL hperf2
    have hdet2 : (Matrix.of (fun (a : JR) (b : JR) => c (e2 a).val b.val)).det ≠ 0 := by
      intro hdz
      have htr : (Matrix.of (fun (a : JR) (b : JR) => c (e2 b).val a.val)).det = 0 := by
        rw [show Matrix.of (fun (a : JR) (b : JR) => c (e2 b).val a.val) =
          (Matrix.of (fun (a : JR) (b : JR) => c (e2 a).val b.val)).transpose by ext; rfl,
          Matrix.det_transpose, hdz]
      obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr
      have hmv' : (Audit.A5121.submat c JR IL).mulVec (v ∘ e2.symm) = 0 := by
        funext a
        have h1 := congrFun hmv a
        simp only [Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
        rw [← h1]
        exact Fintype.sum_equiv e2.symm _ _ fun b => by simp
      have hv'0 : v ∘ e2.symm = 0 := hbij2.1 (by rw [hmv', Matrix.mulVec_zero])
      apply hv0; funext b; have := congrFun hv'0 (e2 b); simpa using this
    exact eq_zero_of_mulVec_zero _ hdet2 dR hsumR
  have hsumL : ∀ b : IR, (Audit.A5121.submat c IR JL).mulVec dL b = 0 := by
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
    simp only [Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← h0]
    refine Finset.sum_bij (fun (a : JL) _ => ⟨embL k h a.val, (Finset.mem_filter.mp a.property).2⟩) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val.isLt⟩
    · intro a₁ _ a₂ _ he; exact Subtype.ext ((embL k h).injective (congrArg Subtype.val he))
    · intro j hj
      have hlt : j.val.val < h := (Finset.mem_filter.mp hj).2
      refine ⟨⟨⟨j.val.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩
    · intro a _; simp [dL, symMat_LR]
  have hdL_zero : dL = 0 := (hgp IR JL hperf1).1 (by
    rw [Matrix.mulVec_zero]
    funext b; exact hsumL b)
  funext j
  have hd_j : d j = 0 := by
    by_cases hlt : j.val.val < h
    · let a0 : JL := ⟨⟨j.val.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩
      exact congrFun hdL_zero a0
    · have heq : embR k h ⟨j.val.val - h, by omega⟩ = j.val := Fin.ext (by simp; omega)
      let b0 : JR := ⟨⟨j.val.val - h, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact j.property⟩⟩
      have := hdR_zero b0
      change d ⟨embR k h ⟨j.val.val - h, by omega⟩, _⟩ = 0 at this
      convert this using 2
      exact Subtype.ext heq.symm
  exact sub_eq_zero.mp hd_j

private lemma exists_quad_ext (F : Type) [Field F] [Fintype F] :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (φ : F →+* L),
      2 * Fintype.card F ≤ Fintype.card L := by
  let q := Fintype.card F
  let p : Polynomial F := Polynomial.X ^ (q ^ 2) - Polynomial.X
  let L := p.SplittingField
  haveI : Finite L := by
    haveI : Module.Finite F L := Polynomial.IsSplittingField.finiteDimensional L p
    exact Module.finite_of_finite F
  letI : Fintype L := Fintype.ofFinite L
  let φ : F →+* L := algebraMap F L
  have hq_zero : ((q : ℕ) : F) = 0 := by
    have : (q : ℕ) = Fintype.card F := rfl
    exact_mod_cast FiniteField.cast_card_eq_zero F
  have hsep : (p.map φ).Separable := by
    have hp_sep : p.Separable := by
      show IsCoprime p (Polynomial.derivative p)
      have hderiv : Polynomial.derivative p = -1 := by
        change Polynomial.derivative (Polynomial.X ^ (q ^ 2) - Polynomial.X : Polynomial F) = -1
        rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
        have hcast : ((q ^ 2 : ℕ) : F) = 0 := by
          rw [Nat.cast_pow, hq_zero, zero_pow (by decide : 2 ≠ 0)]
        rw [hcast, map_zero, zero_mul, zero_sub]
      rw [hderiv]
      exact isCoprime_one_right.neg_right
    exact hp_sep.map
  have hcard_roots : q ^ 2 ≤ (p.map φ).roots.card := by
    have hsplits : (p.map φ).Splits := Polynomial.SplittingField.splits p
    have hdeg : (p.map φ).natDegree = q ^ 2 := by
      have hq2 : 1 < q ^ 2 := by
        have hq : 2 ≤ q := Fintype.one_lt_card
        nlinarith
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective]
      change (Polynomial.X ^ (q ^ 2) - Polynomial.X : Polynomial F).natDegree = q ^ 2
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp; exact Fintype.one_lt_card
    rw [hsplits.natDegree_eq_card_roots] at hdeg
    exact hdeg.ge
  have hroots_le : (p.map φ).roots.card ≤ Fintype.card L := by
    have hnd : (p.map φ).roots.Nodup := Polynomial.nodup_roots hsep
    calc (p.map φ).roots.card = (p.map φ).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card L := Finset.card_univ
  have hq : 2 ≤ q := Fintype.one_lt_card
  exact ⟨L, inferInstance, inferInstance, φ, by nlinarith⟩

private lemma graphGP_map {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    {k h : ℕ} (φ : F →+* L) (c : Fin h → Fin k → F) (hgp : Audit.A5121.graphGP c) :
    Audit.A5121.graphGP (fun j i => φ (c j i)) := by
  let cL : Fin h → Fin k → L := fun j i => φ (c j i)
  intro I J ⟨⟨f, hf_inj, hf_mem⟩, hcard⟩
  have hperfF : Audit.A5121.perfect c I J := by
    refine ⟨⟨f, hf_inj, fun i => ⟨(hf_mem i).1, fun h0 => (hf_mem i).2 (by simp [h0])⟩⟩, hcard⟩
  have hbijF := hgp I J hperfF
  have hcard_eq : Fintype.card ↥I = Fintype.card ↥J := by simpa [Fintype.card_coe] using hcard
  let g : I → J := fun i => ⟨f i, (hf_mem i).1⟩
  let e : I ≃ J := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun a b he => hf_inj (congrArg Subtype.val he), hcard_eq⟩)
  let MF : Matrix I I F := Matrix.of fun i j => c (e j).val i.val
  have hdetF : MF.det ≠ 0 := by
    intro hdz
    obtain ⟨x, hx0, hmx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdz
    have hmx' : (Audit.A5121.submat c I J).mulVec (x ∘ e.symm) = 0 := by
      funext i
      have h1 := congrFun hmx i
      simp only [MF, Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
      rw [← h1]
      exact Fintype.sum_equiv e.symm _ _ fun j => by simp
    have hx'0 : x ∘ e.symm = 0 := hbijF.1 (by rw [hmx', Matrix.mulVec_zero])
    apply hx0; funext j; have := congrFun hx'0 (e j); simpa using this
  let ML : Matrix I I L := MF.map φ
  have hdetL : ML.det ≠ 0 := by
    rw [show ML.det = φ MF.det from (RingHom.map_det φ MF).symm]
    exact (map_ne_zero_iff φ φ.injective).mpr hdetF
  have hML_bij : Function.Bijective ML.mulVec := by
    have hinj : Function.Injective ML.mulVec := fun x y hxy =>
      sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdetL (by rw [Matrix.mulVec_sub, hxy, sub_self]))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp (show Function.Injective ML.mulVecLin from hinj)⟩
  constructor
  · intro x y hxy
    have hxy' : ML.mulVec (x ∘ e) = ML.mulVec (y ∘ e) := by
      funext i
      have h1 := congrFun hxy i
      simp only [ML, MF, Matrix.map_apply, Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
      trans ∑ j : J, φ (c j.val i.val) * x j
      · exact Fintype.sum_equiv e _ _ fun j => by simp
      · rw [h1]
        symm
        exact Fintype.sum_equiv e _ _ fun j => by simp
    have heq := hML_bij.1 hxy'
    funext j; have := congrFun heq (e.symm j); simpa using this
  · intro y
    obtain ⟨x, hx⟩ := hML_bij.2 y
    refine ⟨x ∘ e.symm, funext fun i => ?_⟩
    have h1 := congrFun hx i
    simp only [ML, MF, Matrix.map_apply, Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    exact Fintype.sum_equiv e.symm _ _ fun j => by simp

theorem solution : Audit.A5121.claim_31 ↔ Audit.A5121s31.claim_1 := by
  constructor
  · intro h F _ _ _ n k h' adj _ c hn hq higp V S
    have hgp : Audit.A5121.graphGP c := graphGP_of_printed adj c higp
    constructor
    · rintro ⟨v, hv, hsupp⟩
      obtain ⟨L, _, _, φ, hqL⟩ := exists_quad_ext F
      let cL : Fin h' → Fin k → L := fun j i => φ (c j i)
      have hdispL : Audit.A5121.displayedPosition (symMat cL) :=
        (Audit.A5121.displayed_iff (symMat cL)).mpr
          ⟨symMat_graphGP_of_gp cL (graphGP_map φ c hgp), symMat_reflected cL⟩
      have hEq := h L (2 * (h' + k)) (h' + k) (h' + k) (symMat cL) (by omega)
        (by omega) hdispL
      -- v ∈ span_F (range c) implies vL ∈ span_L (range (symMat cL)) with nz vL = S.map embR
      obtain ⟨μ, hμ⟩ := (Finsupp.mem_span_range_iff_exists_finsupp.mp hv)
      let μ' : Fin (h' + k) → L := fun r =>
        if hr : r.val < h' then φ (μ ⟨r.val, hr⟩) else 0
      let vL : Fin (h' + k) → L := Audit.A5121.combine (symMat cL) μ'
      have hvL_mem : vL ∈ Audit.A5121.space (symMat cL) Finset.univ := by
        unfold vL Audit.A5121.combine Audit.A5121.space
        exact Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, Finset.mem_univ _, rfl⟩)
      have hvL_L : ∀ j : Fin h', vL (embL k h' j) = 0 := by
        intro j
        unfold vL Audit.A5121.combine
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero; intro r _
        by_cases hr : r.val < h'
        · have heq : r = embL k h' ⟨r.val, hr⟩ := Fin.ext rfl
          rw [heq, symMat_LL, mul_zero]
        · simp [μ', hr]
      have hvL_R : ∀ i : Fin k, vL (embR k h' i) = φ (v i) := by
        intro i
        unfold vL Audit.A5121.combine
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (h' + k) => r.val < h')]
        have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (h' + k) => ¬ r.val < h'),
            μ' r * symMat cL r (embR k h' i) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [μ', (Finset.mem_filter.mp hr).2]
        rw [hz, add_zero]
        have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin (h' + k) => r.val < h'),
            μ' r * symMat cL r (embR k h' i) = ∑ j : Fin h', φ (μ j) * φ (c j i) := by
          symm
          refine Finset.sum_bij (fun (j : Fin h') _ => embL k h' j) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro a _ b _ he; exact (embL k h').injective he
          · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _; simp [μ', j.isLt, symMat_LR, cL]
        rw [hbij]
        simp_rw [← map_mul]
        rw [← map_sum, show ∑ j : Fin h', μ j * c j i = v i by
          rw [← hμ]; simp [Finsupp.sum_fintype]]
      have hnz_vL : Audit.A5121.nz vL = S.map (embR k h') := by
        ext r
        simp only [Audit.A5121.nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hne
          have hge : h' ≤ r.val := by
            by_contra hlt
            push Not at hlt
            have heq : r = embL k h' ⟨r.val, hlt⟩ := Fin.ext rfl
            rw [heq, hvL_L] at hne
            exact hne rfl
          let i : Fin k := ⟨r.val - h', by omega⟩
          have hr_eq : embR k h' i = r := Fin.ext (by simp [i]; omega)
          refine ⟨i, ?_, hr_eq⟩
          rw [← hr_eq, hvL_R] at hne
          rw [← hsupp]
          simp [Audit.A5121s31.vecSupp, (map_ne_zero_iff φ φ.injective).mp hne]
        · rintro ⟨i, hi, rfl⟩
          rw [hvL_R]
          rw [← hsupp] at hi
          exact (map_ne_zero_iff φ φ.injective).mpr (Finset.mem_filter.mp hi).2
      have hmem : S.map (embR k h') ∈ Audit.A5121.spanSupports (symMat cL) := ⟨vL, hvL_mem, hnz_vL⟩
      rw [hEq] at hmem
      obtain ⟨J', I', hstrict', hSeq'⟩ := hmem
      let J : Finset (Fin h') := Finset.univ.filter (fun j => embL k h' j ∈ J')
      let I : Finset (Fin k) := Finset.univ.filter (fun i => embR k h' i ∈ I')
      have hstrict : ∀ I'' : Finset (Fin k), I'' ⊆ I → I''.card < (Audit.A5121s31.nbhdIn adj J I'').card := by
        intro I'' hsub
        have hsub' : I''.map (embR k h') ⊆ I' := by
          intro r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
          exact (Finset.mem_filter.mp (hsub hi)).2
        have hlt := hstrict' (I''.map (embR k h')) hsub'
        rw [Finset.card_map] at hlt
        have hcard_eq : (Audit.A5121.nbr (symMat cL) J' (I''.map (embR k h'))).card =
            (Audit.A5121s31.nbhdIn adj J I'').card := by
          symm
          refine Finset.card_bij (fun j _ => embL k h' j) ?_ ?_ ?_
          · intro j hj
            obtain ⟨hjJ, i, hi, hij⟩ := Finset.mem_filter.mp hj
            have hcij : c j i ≠ 0 := by
              have : i ∈ Audit.A5121s31.vecSupp (c j) := by
                rw [higp.1 j]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
              exact (Finset.mem_filter.mp this).2
            refine (Audit.A5121.nbr_mem _).mpr ⟨(Finset.mem_filter.mp hjJ).2, embR k h' i,
              Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
            rw [symMat_LR]
            exact (map_ne_zero_iff φ φ.injective).mpr hcij
          · intro a _ b _ he; exact (embL k h').injective he
          · intro r hr
            obtain ⟨hrJ', t, ht, hne⟩ := (Audit.A5121.nbr_mem _).mp hr
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
            have hlt_r : r.val < h' := by
              by_contra hge
              push Not at hge
              have heq : r = embR k h' ⟨r.val - h', by omega⟩ := Fin.ext (by simp; omega)
              rw [heq, symMat_RR] at hne
              exact hne rfl
            let j : Fin h' := ⟨r.val, hlt_r⟩
            have hr_eq : embL k h' j = r := Fin.ext rfl
            have hcij : c j i ≠ 0 := by
              rw [← hr_eq, symMat_LR] at hne
              exact (map_ne_zero_iff φ φ.injective).mp hne
            have hij : adj i j := by
              have : i ∈ Audit.A5121s31.vecSupp (c j) := by simp [Audit.A5121s31.vecSupp, hcij]
              rw [higp.1 j] at this
              exact (Finset.mem_filter.mp this).2
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hr_eq]⟩,
              ⟨i, hi, hij⟩⟩, hr_eq⟩
        omega
      refine ⟨J, I, ?_, ?_, hstrict⟩
      · intro i hi
        have hlt := hstrict {i} (Finset.singleton_subset_iff.mpr hi)
        rw [Finset.card_singleton] at hlt
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hlt)
        obtain ⟨hjJ, i', hi', hij⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_singleton.mp hi'] at hij
        exact Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      · ext i
        have hmem_map : i ∈ S ↔ embR k h' i ∈ S.map (embR k h') :=
          ⟨fun hi => Finset.mem_map.mpr ⟨i, hi, rfl⟩,
           fun hi => by obtain ⟨i', hi', he⟩ := Finset.mem_map.mp hi; exact (embR k h').injective he ▸ hi'⟩
        rw [hmem_map, hSeq']
        simp only [Finset.mem_sdiff, Audit.A5121.unionN, Finset.mem_biUnion, Audit.A5121.nz,
          Finset.mem_filter, Finset.mem_univ, true_and, I, J]
        constructor
        · rintro ⟨⟨r, hrJ', hne⟩, hnotI⟩
          have hlt_r : r.val < h' := by
            by_contra hge
            push Not at hge
            have heq : r = embR k h' ⟨r.val - h', by omega⟩ := Fin.ext (by simp; omega)
            rw [heq, symMat_RR] at hne
            exact hne rfl
          let j : Fin h' := ⟨r.val, hlt_r⟩
          have hr_eq : embL k h' j = r := Fin.ext rfl
          refine ⟨⟨j, by rwa [hr_eq], ?_⟩, hnotI⟩
          rw [← higp.1 j]
          rw [← hr_eq, symMat_LR] at hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (map_ne_zero_iff φ φ.injective).mp hne⟩
        · rintro ⟨⟨j, hjJ', hij⟩, hnotI⟩
          refine ⟨⟨embL k h' j, hjJ', ?_⟩, hnotI⟩
          rw [symMat_LR]
          rw [← higp.1 j] at hij
          exact (map_ne_zero_iff φ φ.injective).mpr (Finset.mem_filter.mp hij).2
    · rintro ⟨J, I, _, hSeq, hstrict⟩
      have hsh : Audit.A5121.strictHall c I J := by
        intro S' hS' _
        have hlt := hstrict S' hS'
        convert hlt using 2
        ext j
        simp only [Audit.A5121.nbr, Audit.A5121s31.nbhdIn, Finset.mem_filter]
        refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => ?_
        have hiff := congrArg (i ∈ ·) (higp.1 j)
        simp [Audit.A5121s31.vecSupp, Audit.A5121s31.nbhd] at hiff
        exact hiff
      have hmem : S ∈ Audit.A5121.spanSupports c := by
        rw [Audit.A5121.support_matching_family c hgp (by omega)]
        refine ⟨J, I, hsh, ?_⟩
        rw [hSeq]
        congr 1
        ext i
        simp [Audit.A5121.unionN, Audit.A5121.nz, ← higp.1, Audit.A5121s31.vecSupp]
      obtain ⟨v, hv, hsupp⟩ := hmem
      refine ⟨v, ?_, ?_⟩
      · simpa [Audit.A5121.space, Set.image_univ] using hv
      · simpa [Audit.A5121.nz, Audit.A5121s31.vecSupp] using hsupp
  · intro h K _ _ n k h' C hn hq hdisp
    have hgp : Audit.A5121.graphGP C := ((Audit.A5121.displayed_iff C).mp hdisp).1
    let adj : Fin k → Fin h' → Prop := fun i j => C j i ≠ 0
    have higp : Audit.A5121s31.InGeneralPositionPrinted adj C := by
      refine ⟨fun j => by ext i; simp [Audit.A5121s31.vecSupp, Audit.A5121s31.nbhd, adj], ?_⟩
      intro I J ⟨f, hf⟩ g
      have hperf : Audit.A5121.perfect C J I := by
        refine ⟨⟨fun j => (f.symm j).val, Subtype.val_injective.comp f.symm.injective, ?_⟩, ?_⟩
        · intro j; exact ⟨(f.symm j).property, by simpa [adj] using hf (f.symm j)⟩
        · simpa [Fintype.card_coe] using Fintype.card_congr f.symm
      have hbij := hgp J I hperf
      rw [isUnit_iff_ne_zero]
      intro hdz
      have htr : (Matrix.of (fun (a b : I) => C b.val (g a).val)).det = 0 := by
        rw [show Matrix.of (fun (a b : I) => C b.val (g a).val) =
          (Matrix.of (fun (a b : I) => C a.val (g b).val)).transpose by ext; rfl,
          Matrix.det_transpose, hdz]
      obtain ⟨x, hx0, hmx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr
      have hmx' : (Audit.A5121.submat C J I).mulVec x = 0 := by
        funext j
        have h1 := congrFun hmx (g.symm j)
        simp only [Audit.A5121.submat, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1 ⊢
        simpa using h1
      exact hx0 (hbij.1 (by simpa using hmx'))
    ext S
    have hS := h K n k h' adj C hn hq higp S
    constructor
    · rintro ⟨v, hv, hsupp⟩
      have h1 : ∃ v ∈ Submodule.span K (Set.range C), Audit.A5121s31.vecSupp v = S :=
        ⟨v, by simpa [Audit.A5121.space, Set.image_univ] using hv,
         by simpa [Audit.A5121.nz, Audit.A5121s31.vecSupp] using hsupp⟩
      obtain ⟨J, I, _, hSeq, hstrict⟩ := hS.mp h1
      refine ⟨J, I, ?_, ?_⟩
      · intro I' hI'
        simpa [Audit.A5121.nbr, Audit.A5121s31.nbhdIn, adj] using hstrict I' hI'
      · rw [hSeq]
        ext i
        simp [Audit.A5121.unionN, Audit.A5121.nz, Audit.A5121s31.nbhd, adj]
    · rintro ⟨J, I, hstrict, hSeq⟩
      have hIsub : I ⊆ J.biUnion (fun j => Audit.A5121s31.nbhd adj j) := by
        intro i hi
        have hlt := hstrict {i} (Finset.singleton_subset_iff.mpr hi)
        rw [Finset.card_singleton] at hlt
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hlt)
        obtain ⟨hjJ, i', hi', hij⟩ := (Audit.A5121.nbr_mem _).mp hj
        rw [Finset.mem_singleton.mp hi'] at hij
        exact Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      have h2 : ∃ (J : Finset (Fin h')) (I : Finset (Fin k)),
          I ⊆ J.biUnion (fun j => Audit.A5121s31.nbhd adj j) ∧
          S = J.biUnion (fun j => Audit.A5121s31.nbhd adj j) \ I ∧
          ∀ I' : Finset (Fin k), I' ⊆ I → I'.card < (Audit.A5121s31.nbhdIn adj J I').card := by
        refine ⟨J, I, hIsub, ?_, ?_⟩
        · rw [hSeq]
          ext i
          simp [Audit.A5121.unionN, Audit.A5121.nz, Audit.A5121s31.nbhd, adj]
        · intro I' hI'
          simpa [Audit.A5121.nbr, Audit.A5121s31.nbhdIn, adj] using hstrict I' hI'
      obtain ⟨v, hv, hsupp⟩ := hS.mpr h2
      exact ⟨v, by simpa [Audit.A5121.space, Set.image_univ] using hv,
        by simpa [Audit.A5121.nz, Audit.A5121s31.vecSupp] using hsupp⟩

end Sub.S8858
