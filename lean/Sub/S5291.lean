import Mathlib
import Audit.A5082
import Audit.A5082s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5291

private lemma edges_eq_half_sum {n : ℕ} (w g : Fin n → Fin n → ℝ)
    (hw_pos : ∀ i j, 0 < w i j)
    (hg_sym : ∀ i j, g i j = g j i)
    (hg_diag : ∀ i, g i i = 0) :
    Audit.A5082s9.edges w g = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, g i j := by
  unfold Audit.A5082s9.edges
  have hpos : ∀ i j : Fin n, (if i < j ∧ 0 < w i j then g i j else 0) = if i < j then g i j else 0 := by
    intro i j
    simp [hw_pos i j]
  simp_rw [hpos]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, g i j =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hg_diag i]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs <;> [exact hg_sym j i; rfl]
  rw [hsplit, hswap]
  ring

private lemma pair_mem_top_iff {n : ℕ} (i j : Fin n) :
    Finset.image (![i, j] : Fin 2 → Fin n) Finset.univ ∈
      (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))).simplicesOfDim 1 ↔ i ≠ j := by
  classical
  have himg : Finset.image (![i, j] : Fin 2 → Fin n) Finset.univ = ({i, j} : Finset (Fin n)) := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [himg]
  simp only [Audit.A5082.SimplicialComplex.simplicesOfDim, Audit.A5082.cliqueComplex,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hcard⟩ h; subst h; simp at hcard
  · intro hne
    refine ⟨⟨by simp, fun x _ y _ hxy => hxy⟩, Finset.card_pair hne⟩

private lemma vec2_eq {n : ℕ} (t : Fin 2 → Fin n) : t = ![t 0, t 1] := by
  funext k; fin_cases k <;> rfl

private def toC0 {n : ℕ} (s : Fin n → ℝ) :
    Audit.A5082.Cochain (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 0 :=
  ⟨fun t => s (t 0), by
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · have hσ : σ = 1 := by
        ext a; have ha := a.2; have h1 := (σ a).2; omega
      subst hσ; simp
    · exfalso; apply ht
      classical
      have himg : Finset.image t Finset.univ = ({t 0} : Finset (Fin n)) := by
        ext x; simp
      rw [himg]
      simp [Audit.A5082.SimplicialComplex.simplicesOfDim, Audit.A5082.cliqueComplex]⟩

private def toC1 {n : ℕ} (X : Fin n → Fin n → ℝ) (hskew : Audit.A5082s9.skew X) :
    Audit.A5082.Cochain (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 1 :=
  ⟨fun t => X (t 0) (t 1), by
    refine ⟨fun t σ => ?_, fun t ht => ?_⟩
    · by_cases h0 : σ 0 = 0
      · have h1 : σ 1 = 1 := by
          have hne := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          have hlt : (σ 1).val < 2 := (σ 1).2
          have hv : (σ 1).val ≠ 0 := fun hv => hne ((Fin.ext hv).trans h0.symm)
          exact Fin.ext (by change (σ 1).val = 1; omega)
        have hσ : σ = 1 := by ext k; fin_cases k <;> simp [h0, h1]
        subst hσ; simp
      · have hσ0 : σ 0 = 1 := by
          have hlt : (σ 0).val < 2 := (σ 0).2
          have hv : (σ 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
          exact Fin.ext (by change (σ 0).val = 1; omega)
        have hσ1 : σ 1 = 0 := by
          have hne := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          have hlt : (σ 1).val < 2 := (σ 1).2
          have hv : (σ 1).val ≠ 1 := fun hv => hne ((Fin.ext hv).trans hσ0.symm)
          exact Fin.ext (by change (σ 1).val = 0; omega)
        have hσ : σ = Equiv.swap 0 1 := by ext k; fin_cases k <;> simp [hσ0, hσ1]
        subst hσ
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_one_mul]
        exact hskew (t 1) (t 0)
    · rw [vec2_eq t, pair_mem_top_iff, not_not] at ht
      dsimp only
      rw [ht]
      have hdiag := hskew (t 1) (t 1)
      linarith⟩

private lemma ofC1_skew {n : ℕ}
    (X : Audit.A5082.Cochain (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 1) :
    Audit.A5082s9.skew (fun i j => X.1 ![i, j]) := by
  intro i j
  have hswap := X.2.1 ![j, i] (Equiv.swap 0 1)
  have hcomp : (![j, i] : Fin 2 → Fin n) ∘ Equiv.swap 0 1 = ![i, j] := by
    funext k; fin_cases k <;> rfl
  rw [hcomp, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)] at hswap
  simpa using hswap

private lemma grad_top_eval {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) :
    (Audit.A5082.coboundary (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 0 (toC0 s)).1 ![i, j] =
      s j - s i := by
  change Audit.A5082.coboundaryRaw (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 0 (toC0 s).1 ![i, j] = _
  unfold Audit.A5082.coboundaryRaw
  split_ifs with hmem
  · rw [Fin.sum_univ_two]
    have h0 : (![i, j] : Fin 2 → Fin n) ∘ (0 : Fin 2).succAbove = ![j] := by
      funext a; fin_cases a; rfl
    have h1 : (![i, j] : Fin 2 → Fin n) ∘ (1 : Fin 2).succAbove = ![i] := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp [toC0]
    ring
  · have heq : i = j := by
      by_contra hne
      exact hmem ((pair_mem_top_iff i j).mpr hne)
    subst heq; ring

private lemma sum_fin2_eq {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ t : Fin 2 → Fin n, f (t 0) (t 1)) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun t => (t 0, t 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun t => (vec2_eq t).symm
      right_inv := fun p => by cases p; rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma pairing_eq_inner {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_pos : ∀ i j, 0 < w i j)
    (X Y : Fin n → Fin n → ℝ) (hX : Audit.A5082s9.skew X) (hY : Audit.A5082s9.skew Y) :
    Audit.A5082s9.pairing w X Y =
      (Audit.A5082.weightedGraphInnerProd (⊤ : SimpleGraph (Fin n)) w (fun i j _ => hw_pos i j) 1).inner
        (toC1 X hX) (toC1 Y hY) := by
  unfold Audit.A5082s9.pairing
  rw [edges_eq_half_sum w _ hw_pos]
  · change (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i j * X i j * Y i j =
      (1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n, w (t 0) (t 1) * X (t 0) (t 1) * Y (t 0) (t 1)
    rw [sum_fin2_eq (fun i j => w i j * X i j * Y i j)]
  · intro i j
    rw [hw_sym i j, hX i j, hY i j]
    ring
  · intro i
    have hx : X i i = 0 := by have := hX i i; linarith
    simp [hx]

private lemma l1_eq_edges {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_pos : ∀ i j, 0 < w i j)
    (Y : Fin n → Fin n → ℝ) (hY : Audit.A5082s9.skew Y) (s : Fin n → ℝ) :
    Audit.A5082s9.edges w (fun i j => w i j * |s j - s i - Y i j|) =
      Audit.A5082.l1NormWeighted w
        ((Audit.A5082.coboundary (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 0 (toC0 s)) -
          toC1 Y hY).1 := by
  rw [edges_eq_half_sum w _ hw_pos]
  · unfold Audit.A5082.l1NormWeighted
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    change w i j * |s j - s i - Y i j| =
      w i j * |(Audit.A5082.coboundary (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n))) 0 (toC0 s)).1 ![i, j] - Y i j|
    rw [grad_top_eval]
  · intro i j
    rw [hw_sym i j, hY i j]
    have habs : |s j - s i - (-Y j i)| = |s i - s j - Y j i| := by
      rw [← abs_neg (s i - s j - Y j i)]
      congr 1; ring
    rw [habs]
  · intro i
    have hy : Y i i = 0 := by have := hY i i; linarith
    simp [hy]

private lemma div_eq_zero_iff_solenoidal {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_sym : ∀ i j, w i j = w j i) (hw_pos : ∀ i j, 0 < w i j)
    (X : Fin n → Fin n → ℝ) (hX : Audit.A5082s9.skew X) :
    Audit.A5082.divergence (Audit.A5082.cliqueComplex (⊤ : SimpleGraph (Fin n)))
      (Audit.A5082.weightedGraphInnerProd (⊤ : SimpleGraph (Fin n)) w (fun i j _ => hw_pos i j))
      (toC1 X hX) = 0 ↔ Audit.A5082s9.solenoidal w X := by
  let G : SimpleGraph (Fin n) := ⊤
  let K := Audit.A5082.cliqueComplex G
  let ip := Audit.A5082.weightedGraphInnerProd G w (fun i j _ => hw_pos i j)
  have hdiv_eval : ∀ i : Fin n,
      (Audit.A5082.divergence K ip (toC1 X hX)).1 ![i] = ∑ j : Fin n, w i j * X i j := by
    intro i
    let e := Audit.A5082.basis0 G i
    have hinner0 : (ip 0).inner e (Audit.A5082.divergence K ip (toC1 X hX)) =
        (Audit.A5082.divergence K ip (toC1 X hX)).1 ![i] := by
      change (1 / ((0 + 1).factorial : ℝ)) *
          ∑ t : Fin 1 → Fin n, (if t 0 = i then 1 else 0) * (Audit.A5082.divergence K ip (toC1 X hX)).1 t = _
      have heq : (∑ t : Fin 1 → Fin n, (if t 0 = i then (1 : ℝ) else 0) *
          (Audit.A5082.divergence K ip (toC1 X hX)).1 t) =
          ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) *
          (Audit.A5082.divergence K ip (toC1 X hX)).1 ![k] := by
        let eq1 : (Fin 1 → Fin n) ≃ Fin n :=
          { toFun := fun t => t 0
            invFun := fun k => ![k]
            left_inv := fun t => by funext a; fin_cases a; rfl
            right_inv := fun _ => rfl }
        refine Fintype.sum_equiv eq1 _ _ (fun t => ?_)
        have ht : t = ![t 0] := by funext a; fin_cases a; rfl
        conv_lhs => rw [ht]
        rfl
      rw [heq]
      simp
    have hadj : (ip 0).inner e (Audit.A5082.divergence K ip (toC1 X hX)) =
        -((ip 1).inner (Audit.A5082.coboundary K 0 e) (toC1 X hX)) := by
      change (ip 0).inner e (-(Audit.A5082.coboundaryAdjoint K ip 0 (toC1 X hX))) = _
      have hneg : (ip 0).inner e (-(Audit.A5082.coboundaryAdjoint K ip 0 (toC1 X hX))) =
          -(ip 0).inner e (Audit.A5082.coboundaryAdjoint K ip 0 (toC1 X hX)) := by
        rw [← (ip 0).symm, ← neg_one_smul ℝ, (ip 0).smul_left, (ip 0).symm]; ring
      rw [hneg]
      congr 1
      have hdual : (ip 0).toDual (Audit.A5082.coboundaryAdjoint K ip 0 (toC1 X hX)) =
          (Audit.A5082.coboundary K 0).dualMap ((ip 1).toDual (toC1 X hX)) := by
        unfold Audit.A5082.coboundaryAdjoint Audit.A5082.InnerProd.adjoint
        exact (ip 0).toDualEquiv.apply_symm_apply _
      exact congrFun (congrArg DFunLike.coe hdual) e
    rw [← hinner0, hadj]
    have he_c0 : e = toC0 (fun k => if k = i then (1 : ℝ) else 0) := by
      apply Subtype.ext; funext t; rfl
    rw [he_c0]
    change -((1 / 2 : ℝ) * ∑ t : Fin 2 → Fin n,
      w (t 0) (t 1) *
        (Audit.A5082.coboundary K 0 (toC0 (fun k => if k = i then (1 : ℝ) else 0))).1 t *
        X (t 0) (t 1)) = _
    have hsum2 : (∑ t : Fin 2 → Fin n,
        w (t 0) (t 1) *
          (Audit.A5082.coboundary K 0 (toC0 (fun k => if k = i then (1 : ℝ) else 0))).1 t *
          X (t 0) (t 1)) =
        ∑ a : Fin n, ∑ b : Fin n,
          w a b * ((if b = i then (1 : ℝ) else 0) - (if a = i then (1 : ℝ) else 0)) * X a b := by
      rw [← sum_fin2_eq]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have ht := vec2_eq t
      conv_lhs => rw [ht]
      rw [grad_top_eval]
      rfl
    rw [hsum2]
    have hsub : (∑ a : Fin n, ∑ b : Fin n,
        w a b * ((if b = i then (1 : ℝ) else 0) - (if a = i then (1 : ℝ) else 0)) * X a b) =
        (∑ a : Fin n, ∑ b : Fin n, (if b = i then (1 : ℝ) else 0) * (w a b * X a b)) -
        (∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : ℝ) else 0) * (w a b * X a b)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [hsub]
    have hterm1 : (∑ a : Fin n, ∑ b : Fin n, (if b = i then (1 : ℝ) else 0) * (w a b * X a b)) =
        -(∑ j : Fin n, w i j * X i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hw_sym a i, hX a i]; ring
    have hterm2 : (∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : ℝ) else 0) * (w a b * X a b)) =
        ∑ j : Fin n, w i j * X i j := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero]
      have : ∀ a : Fin n, (∑ b : Fin n, if a = i then w a b * X a b else 0) =
          if a = i then ∑ b : Fin n, w a b * X a b else 0 := by
        intro a; split_ifs <;> simp
      simp_rw [this]
      simp
    rw [hterm1, hterm2]
    ring
  constructor
  · intro h i
    rw [← hdiv_eval i, h]; rfl
  · intro h
    apply Subtype.ext
    funext t
    have ht : t = ![t 0] := by funext a; fin_cases a; rfl
    rw [ht, hdiv_eval (t 0)]
    exact h (t 0)

theorem solution : Audit.A5082.claim_9 ↔ Audit.A5082s9.claim_1 := by
  constructor
  · intro h n w Y hw_sym hw_pos hY
    let Ybar := toC1 Y hY
    obtain ⟨s_opt, X_opt, hX_bd, hX_div, hs_min, hX_max, hstrong⟩ := h n w hw_sym hw_pos Ybar
    let s0 : Fin n → ℝ := fun i => s_opt.1 ![i]
    let X0 : Fin n → Fin n → ℝ := fun i j => X_opt.1 ![i, j]
    have hX0_skew : Audit.A5082s9.skew X0 := ofC1_skew X_opt
    have hs_eq : toC0 s0 = s_opt := by
      apply Subtype.ext; funext t
      have ht : t = ![t 0] := by funext a; fin_cases a; rfl
      rw [ht]; rfl
    have hX_eq : toC1 X0 hX0_skew = X_opt := by
      apply Subtype.ext; funext t
      rw [vec2_eq t]; rfl
    refine ⟨Audit.A5082s9.pairing w X0 Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · refine ⟨s0, ?_⟩
      rw [l1_eq_edges w hw_sym hw_pos Y hY s0, hs_eq, hstrong,
        pairing_eq_inner w hw_sym hw_pos X0 Y hX0_skew hY, hX_eq]
    · rintro a ⟨s, rfl⟩
      rw [l1_eq_edges w hw_sym hw_pos Y hY s,
        pairing_eq_inner w hw_sym hw_pos X0 Y hX0_skew hY, hX_eq, ← hstrong]
      exact hs_min (toC0 s)
    · refine ⟨X0, hX0_skew, (div_eq_zero_iff_solenoidal w hw_sym hw_pos X0 hX0_skew).mp (hX_eq ▸ hX_div),
        hX_bd, rfl⟩
    · rintro a ⟨X, hX_sk, hX_sol, hX_b, rfl⟩
      rw [pairing_eq_inner w hw_sym hw_pos X Y hX_sk hY,
        pairing_eq_inner w hw_sym hw_pos X0 Y hX0_skew hY, hX_eq]
      exact hX_max (toC1 X hX_sk) hX_b
        ((div_eq_zero_iff_solenoidal w hw_sym hw_pos X hX_sk).mpr hX_sol)
  · intro h n w hw_sym hw_pos Ybar
    let Y : Fin n → Fin n → ℝ := fun i j => Ybar.1 ![i, j]
    have hY : Audit.A5082s9.skew Y := ofC1_skew Ybar
    have hY_eq : toC1 Y hY = Ybar := by
      apply Subtype.ext; funext t
      rw [vec2_eq t]; rfl
    obtain ⟨v, ⟨⟨s0, hs0_eq⟩, hv_le⟩, ⟨⟨X0, hX0_sk, hX0_sol, hX0_bd, hX0_eq⟩, hv_ge⟩⟩ :=
      h n w Y hw_sym hw_pos hY
    refine ⟨toC0 s0, toC1 X0 hX0_sk, hX0_bd,
      (div_eq_zero_iff_solenoidal w hw_sym hw_pos X0 hX0_sk).mpr hX0_sol, ?_, ?_, ?_⟩
    · intro s
      let sf : Fin n → ℝ := fun i => s.1 ![i]
      have hsf : toC0 sf = s := by
        apply Subtype.ext; funext t
        have ht : t = ![t 0] := by funext a; fin_cases a; rfl
        rw [ht]; rfl
      rw [← hY_eq, ← l1_eq_edges w hw_sym hw_pos Y hY s0, hs0_eq, ← hsf,
        ← l1_eq_edges w hw_sym hw_pos Y hY sf]
      exact hv_le ⟨sf, rfl⟩
    · intro X hX_bd hX_div
      let Xf : Fin n → Fin n → ℝ := fun i j => X.1 ![i, j]
      have hXf_sk : Audit.A5082s9.skew Xf := ofC1_skew X
      have hXf_eq : toC1 Xf hXf_sk = X := by
        apply Subtype.ext; funext t; rw [vec2_eq t]; rfl
      rw [← hY_eq, ← hXf_eq, ← pairing_eq_inner w hw_sym hw_pos Xf Y hXf_sk hY,
        ← pairing_eq_inner w hw_sym hw_pos X0 Y hX0_sk hY, hX0_eq]
      exact hv_ge ⟨Xf, hXf_sk,
        (div_eq_zero_iff_solenoidal w hw_sym hw_pos Xf hXf_sk).mp (hXf_eq ▸ hX_div), hX_bd, rfl⟩
    · rw [← hY_eq, ← l1_eq_edges w hw_sym hw_pos Y hY s0, hs0_eq,
        ← pairing_eq_inner w hw_sym hw_pos X0 Y hX0_sk hY, hX0_eq]

end Sub.S5291
