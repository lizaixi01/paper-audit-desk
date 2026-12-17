import Mathlib
import Audit.A3522

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6465

open Audit.A3522
open scoped BigOperators Matrix
open Classical

-- ============================================================
-- Part 1: Basic Switching, Matrix J/M, and Component Extension Helpers
-- ============================================================

private lemma switched_isEquiangularVecs {d N : ℕ} {α : ℝ} {v : Fin N → Fin d → ℝ}
    (hv : IsEquiangularVecs α v) (s : Fin N → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsEquiangularVecs α (fun i => s i • v i) := by
  have hs_sq : ∀ i, s i * s i = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hs_abs : ∀ i, |s i| = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv.1 i, mul_one, hs_sq i]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      abs_mul, abs_mul, hs_abs i, hs_abs j, one_mul, one_mul, hv.2 i j hij]

private noncomputable def extendComp {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (u : c.supp → ℝ) : V → ℝ :=
  fun v => if hv : v ∈ c.supp then u ⟨v, hv⟩ else 0

private lemma extendComp_dot_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) (u : c.supp → ℝ) :
    extendComp G c u ⬝ᵥ extendComp G c u = u ⬝ᵥ u := by
  simp only [dotProduct]
  have hsub : ∑ v : V, extendComp G c u v * extendComp G c u v =
      ∑ v ∈ Finset.univ.filter (fun v => v ∈ c.supp),
        extendComp G c u v * extendComp G c u v := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun v _ hv => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [extendComp, dif_neg hv, mul_zero]
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun v : c.supp => v.1) ?_ ?_ ?_ ?_
  · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
  · intro v₁ _ v₂ _ h; exact Subtype.ext h
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro v _; simp only [extendComp, dif_pos v.2]

private lemma extendComp_dot_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂)
    (u₁ : c₁.supp → ℝ) (u₂ : c₂.supp → ℝ) :
    extendComp G c₁ u₁ ⬝ᵥ extendComp G c₂ u₂ = 0 := by
  simp only [dotProduct]
  apply Finset.sum_eq_zero
  intro v _
  by_cases h1 : v ∈ c₁.supp
  · have h2 : v ∉ c₂.supp := fun h2 => hne (h1.symm.trans h2)
    simp only [extendComp, dif_neg h2, mul_zero]
  · simp only [extendComp, dif_neg h1, zero_mul]

private lemma extendComp_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) (u : c.supp → ℝ) :
    ∑ v : V, extendComp G c u v = ∑ v : c.supp, u v := by
  have hsub : ∑ v : V, extendComp G c u v =
      ∑ v ∈ Finset.univ.filter (fun v => v ∈ c.supp), extendComp G c u v := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun v _ hv => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [extendComp, dif_neg hv]
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun v : c.supp => v.1) ?_ ?_ ?_ ?_
  · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
  · intro v₁ _ v₂ _ h; exact Subtype.ext h
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro v _; simp only [extendComp, dif_pos v.2]

private lemma extendComp_mulVec_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) (u : c.supp → ℝ) (μ : ℝ)
    (heig : (G.induce c.supp).adjMatrix ℝ *ᵥ u = μ • u) :
    G.adjMatrix ℝ *ᵥ extendComp G c u = μ • extendComp G c u := by
  ext v
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v ∈ c.supp
  · have hrhs : extendComp G c u v = u ⟨v, hv⟩ := dif_pos hv
    rw [hrhs]
    have hsub : ∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * extendComp G c u w =
        ∑ w ∈ Finset.univ.filter (fun w => w ∈ c.supp),
          (if G.Adj v w then (1 : ℝ) else 0) * extendComp G c u w := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [extendComp, dif_neg hw, mul_zero]
    rw [hsub]
    have hbij : ∑ w ∈ Finset.univ.filter (fun w => w ∈ c.supp),
          (if G.Adj v w then (1 : ℝ) else 0) * extendComp G c u w =
        ∑ w : c.supp, (if (G.induce c.supp).Adj ⟨v, hv⟩ w then (1 : ℝ) else 0) * u w := by
      symm
      refine Finset.sum_nbij (fun w : c.supp => w.1) ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨⟨w, hw⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro w _; simp only [extendComp, dif_pos w.2, SimpleGraph.induce_adj]
    rw [hbij]
    have hv_eq := congrFun heig ⟨v, hv⟩
    simpa only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
      smul_eq_mul] using hv_eq
  · have hrhs : extendComp G c u v = 0 := dif_neg hv
    rw [hrhs, mul_zero]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w ∈ c.supp
    · have hna : ¬ G.Adj v w := by
        intro hadj
        apply hv
        change G.connectedComponentMk v = c
        rw [SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable]
        exact hw
      simp [hna]
    · simp only [extendComp, dif_neg hw, mul_zero]

private lemma sum_comp_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun p => p.2.1
      invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by
        subst hv; rfl
      right_inv := fun _ => rfl }

private lemma ones_matrix_mulVec {V : Type*} [Fintype V] (x : V → ℝ) (i : V) :
    (Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ x) i = ∑ j : V, x j := by
  simp [Matrix.mulVec, dotProduct]

private lemma gram_quad_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
        (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))) *ᵥ x) =
      x ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x) +
        (1 / 2 : ℝ) * (∑ j : V, x j) ^ 2 := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2
  simp only [dotProduct, ones_matrix_mulVec, ← Finset.sum_mul, sq]

private lemma gram_quad_nonneg {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (x : V → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [hermitian_quad_eq_sum hM.isHermitian x]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hM.eigenvalues_nonneg i) (sq_nonneg _))

private lemma graphEigMult_eq_sum_components {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    graphEigMult G lam = ∑ c : G.ConnectedComponent, graphEigMult (G.induce c.supp) lam := by
  rw [graphEigMult_eq_finrank_ker, finrank_ker_eq_sum_components]
  apply Finset.sum_congr rfl
  intro c _
  convert (graphEigMult_eq_finrank_ker (G.induce c.supp) lam).symm

-- ============================================================
-- Part 2: Component Spectral Radius and Multiplicity Bounds
-- ============================================================

private lemma comp_eigMult_zero_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) {lam : ℝ}
    (hlt : graphSpectralRadius (G.induce c.supp) < lam) :
    graphEigMult (G.induce c.supp) lam = 0 := by
  unfold graphEigMult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  have hle := graphEigenvalues_le_spectralRadius (G.induce c.supp) i
  linarith

private lemma comp_eigMult_eq_one_of_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) {lam : ℝ}
    (heq : graphSpectralRadius (G.induce c.supp) = lam) :
    graphEigMult (G.induce c.supp) lam = 1 := by
  haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
  have hconn : (G.induce c.supp).Connected := connectedComponent_induce_connected G c
  obtain ⟨u, hu_pos, hu_eig, hu_uniq⟩ := connected_perron_frobenius (G.induce c.supp) hconn
  rw [heq] at hu_eig hu_uniq
  rw [graphEigMult_eq_finrank_ker]
  set K := LinearMap.ker (lam • (1 : Matrix c.supp c.supp ℝ) - (G.induce c.supp).adjMatrix ℝ).mulVecLin
  have hu_mem : u ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    have heig' : (G.induce c.supp).adjMatrix ℝ *ᵥ u = lam • u := by convert hu_eig
    rw [heig', sub_self]
  have hu_ne : u ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty c.supp›
    intro h0
    have := hu_pos v₀
    rw [h0, Pi.zero_apply] at this
    linarith
  have hK_eq : K = Submodule.span ℝ ({u} : Set (c.supp → ℝ)) := by
    apply le_antisymm
    · intro y hy
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at hy
      have hy' : (G.induce c.supp).adjMatrix ℝ *ᵥ y = lam • y := by convert hy.symm
      obtain ⟨t, rfl⟩ := hu_uniq y hy'
      exact Submodule.smul_mem _ t (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hu_mem
  convert (show Module.finrank ℝ K = 1 by rw [hK_eq, finrank_span_singleton hu_ne])

private lemma comp_hasGraphWithSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) {lam : ℝ}
    (heq : graphSpectralRadius (G.induce c.supp) = lam) :
    HasGraphWithSpectralRadius lam (Fintype.card c.supp) := by
  let e : c.supp ≃ Fin (Fintype.card c.supp) := Fintype.equivFin c.supp
  let H : SimpleGraph (Fin (Fintype.card c.supp)) := (G.induce c.supp).comap e.symm
  let iso : G.induce c.supp ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [H] }
  refine ⟨H, ?_⟩
  rw [← graphIso_spectralRadius iso, heq]

private lemma comp_card_ge_of_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) {lam : ℝ} {k₀ : ℕ}
    (hk : spectralRadiusOrder lam = (k₀ : ℕ∞))
    (heq : graphSpectralRadius (G.induce c.supp) = lam) :
    k₀ ≤ Fintype.card c.supp := by
  have hle := spectralRadiusOrder_le_of_graph (comp_hasGraphWithSpectralRadius G c heq)
  rw [hk] at hle
  exact_mod_cast hle

private lemma comp_no_eq_of_top {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) {lam : ℝ}
    (hk : spectralRadiusOrder lam = ⊤)
    (heq : graphSpectralRadius (G.induce c.supp) = lam) : False := by
  have hle := spectralRadiusOrder_le_of_graph (comp_hasGraphWithSpectralRadius G c heq)
  rw [hk] at hle
  simp at hle

private lemma no_other_comp_ge_of_gt {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hM : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).PosSemidef)
    (c₀ : G.ConnectedComponent) (hgt : lam < graphSpectralRadius (G.induce c₀.supp))
    (c : G.ConnectedComponent) (hne : c ≠ c₀) :
    graphSpectralRadius (G.induce c.supp) < lam := by
  by_contra hle
  push_neg at hle
  haveI : Nonempty c₀.supp := c₀.nonempty_supp.to_subtype
  haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
  obtain ⟨u₀, hu₀_pos, hu₀_eig, _⟩ :=
    connected_perron_frobenius (G.induce c₀.supp) (connectedComponent_induce_connected G c₀)
  obtain ⟨u, hu_pos, hu_eig, _⟩ :=
    connected_perron_frobenius (G.induce c.supp) (connectedComponent_induce_connected G c)
  let w₀ := extendComp G c₀ u₀
  let w := extendComp G c u
  let μ₀ := graphSpectralRadius (G.induce c₀.supp)
  let μ := graphSpectralRadius (G.induce c.supp)
  have hw₀_eig : G.adjMatrix ℝ *ᵥ w₀ = μ₀ • w₀ := extendComp_mulVec_adj G c₀ u₀ μ₀ hu₀_eig
  have hw_eig : G.adjMatrix ℝ *ᵥ w = μ • w := extendComp_mulVec_adj G c u μ hu_eig
  have hS₀_pos : 0 < ∑ v : V, w₀ v := by
    rw [extendComp_sum]
    obtain ⟨v₀⟩ := ‹Nonempty c₀.supp›
    exact lt_of_lt_of_le (hu₀_pos v₀)
      (Finset.single_le_sum (fun x _ => (hu₀_pos x).le) (Finset.mem_univ v₀))
  have hS_pos : 0 < ∑ v : V, w v := by
    rw [extendComp_sum]
    obtain ⟨v₁⟩ := ‹Nonempty c.supp›
    exact lt_of_lt_of_le (hu_pos v₁)
      (Finset.single_le_sum (fun x _ => (hu_pos x).le) (Finset.mem_univ v₁))
  have hw₀_norm : 0 < w₀ ⬝ᵥ w₀ := by
    rw [extendComp_dot_self]
    obtain ⟨v₀⟩ := ‹Nonempty c₀.supp›
    exact lt_of_lt_of_le (mul_pos (hu₀_pos v₀) (hu₀_pos v₀))
      (Finset.single_le_sum (fun x _ => mul_self_nonneg (u₀ x)) (Finset.mem_univ v₀))
  have hw_norm : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun v _ => mul_self_nonneg (w v))
  let t : ℝ := (∑ v : V, w₀ v) / (∑ v : V, w v)
  let x : V → ℝ := w₀ - t • w
  have hx_sum : ∑ v : V, x v = 0 := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, t]
    rw [div_mul_cancel₀ _ hS_pos.ne', sub_self]
  have hdisj : w₀ ⬝ᵥ w = 0 := extendComp_dot_disjoint G hne.symm u₀ u
  have hdisj' : w ⬝ᵥ w₀ = 0 := by rw [dotProduct_comm, hdisj]
  have hLw₀ : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w₀ = (lam - μ₀) • w₀ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw₀_eig, sub_smul]
  have hLw : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w = (lam - μ) • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw_eig, sub_smul]
  have hLx : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x =
      (lam - μ₀) • w₀ - (t * (lam - μ)) • w := by
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, hLw₀, hLw, smul_smul]
  have hx_quad : x ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x) =
      (lam - μ₀) * (w₀ ⬝ᵥ w₀) + t ^ 2 * (lam - μ) * (w ⬝ᵥ w) := by
    rw [hLx]
    simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hdisj, hdisj']
    ring
  have hnonneg := gram_quad_nonneg hM x
  rw [gram_quad_eq, hx_quad, hx_sum] at hnonneg
  have h1 : (lam - μ₀) * (w₀ ⬝ᵥ w₀) < 0 := mul_neg_of_neg_of_pos (by linarith) hw₀_norm
  have h2 : t ^ 2 * (lam - μ) * (w ⬝ᵥ w) ≤ 0 := by
    have h2a : t ^ 2 * (lam - μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg h2a hw_norm
  linarith

private lemma second_eig_le_lam_of_gt {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hM : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).PosSemidef)
    (c₀ : G.ConnectedComponent) (hcard : 2 ≤ Fintype.card c₀.supp) :
    graphEigenvalues (G.induce c₀.supp) ⟨1, by omega⟩ ≤ lam := by
  by_contra hlt
  push_neg at hlt
  set H := G.induce c₀.supp
  set hH := adjMatrix_isHermitian H
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card c₀.supp))
  set i0 : c₀.supp := e ⟨0, by omega⟩
  set i1 : c₀.supp := e ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have := e.injective h
    simp at this
  have hlam0 : hH.eigenvalues i0 = graphEigenvalues H ⟨0, by omega⟩ := by
    change hH.eigenvalues₀ (e.symm (e ⟨0, by omega⟩)) = hH.eigenvalues₀ ⟨0, by omega⟩
    rw [Equiv.symm_apply_apply]
  have hlam1 : hH.eigenvalues i1 = graphEigenvalues H ⟨1, by omega⟩ := by
    change hH.eigenvalues₀ (e.symm (e ⟨1, by omega⟩)) = hH.eigenvalues₀ ⟨1, by omega⟩
    rw [Equiv.symm_apply_apply]
  have hlam1_lt : lam < hH.eigenvalues i1 := by rwa [hlam1]
  have hlam0_ge : hH.eigenvalues i1 ≤ hH.eigenvalues i0 := by
    rw [hlam0, hlam1]
    exact hH.eigenvalues₀_antitone (show (⟨0, by omega⟩ : Fin (Fintype.card c₀.supp)) ≤ ⟨1, by omega⟩ by simp [Fin.le_def])
  have hlam0_lt : lam < hH.eigenvalues i0 := lt_of_lt_of_le hlam1_lt hlam0_ge
  let u0 : c₀.supp → ℝ := ⇑(hH.eigenvectorBasis i0)
  let u1 : c₀.supp → ℝ := ⇑(hH.eigenvectorBasis i1)
  have hu0_norm : u0 ⬝ᵥ u0 = 1 := by
    have hn : ‖hH.eigenvectorBasis i0‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
    have hsq : inner ℝ (hH.eigenvectorBasis i0) (hH.eigenvectorBasis i0) = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have hu1_norm : u1 ⬝ᵥ u1 = 1 := by
    have hn : ‖hH.eigenvectorBasis i1‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i1
    have hsq : inner ℝ (hH.eigenvectorBasis i1) (hH.eigenvectorBasis i1) = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have hu01_orth : u0 ⬝ᵥ u1 = 0 := by
    have h0 : inner ℝ (hH.eigenvectorBasis i0) (hH.eigenvectorBasis i1) = 0 :=
      hH.eigenvectorBasis.orthonormal.2 hi01
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h0
    exact h0
  have hu0_eig : H.adjMatrix ℝ *ᵥ u0 = hH.eigenvalues i0 • u0 := hH.mulVec_eigenvectorBasis i0
  have hu1_eig : H.adjMatrix ℝ *ᵥ u1 = hH.eigenvalues i1 • u1 := hH.mulVec_eigenvectorBasis i1
  let s0 : ℝ := ∑ v : c₀.supp, u0 v
  let s1 : ℝ := ∑ v : c₀.supp, u1 v
  obtain ⟨a, b, hab_pos, hab_sum⟩ : ∃ a b : ℝ, 0 < a ^ 2 + b ^ 2 ∧ a * s0 + b * s1 = 0 := by
    by_cases h0 : s0 = 0
    · exact ⟨1, 0, by norm_num, by simp [h0]⟩
    · exact ⟨s1, -s0, by nlinarith [sq_nonneg s1, sq_pos_of_ne_zero h0], by ring⟩
  let y : c₀.supp → ℝ := a • u0 + b • u1
  let w0 := extendComp G c₀ u0
  let w1 := extendComp G c₀ u1
  let x : V → ℝ := a • w0 + b • w1
  have hw0_eig : G.adjMatrix ℝ *ᵥ w0 = hH.eigenvalues i0 • w0 :=
    extendComp_mulVec_adj G c₀ u0 _ hu0_eig
  have hw1_eig : G.adjMatrix ℝ *ᵥ w1 = hH.eigenvalues i1 • w1 :=
    extendComp_mulVec_adj G c₀ u1 _ hu1_eig
  have hw0_norm : w0 ⬝ᵥ w0 = 1 := by rw [extendComp_dot_self, hu0_norm]
  have hw1_norm : w1 ⬝ᵥ w1 = 1 := by rw [extendComp_dot_self, hu1_norm]
  have hw01_orth : w0 ⬝ᵥ w1 = 0 := by
    have hsub : w0 ⬝ᵥ w1 = u0 ⬝ᵥ u1 := by
      simp only [dotProduct]
      have hs : ∑ v : V, w0 v * w1 v =
          ∑ v ∈ Finset.univ.filter (fun v => v ∈ c₀.supp), w0 v * w1 v := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun v _ hv => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [w0, extendComp, dif_neg hv, zero_mul]
      rw [hs]; symm
      refine Finset.sum_nbij (fun v : c₀.supp => v.1) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro v _; simp only [w0, w1, extendComp, dif_pos v.2]
    rw [hsub, hu01_orth]
  have hw10_orth : w1 ⬝ᵥ w0 = 0 := by rw [dotProduct_comm, hw01_orth]
  have hx_sum : ∑ v : V, x v = 0 := by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, w0, w1, extendComp_sum]
    exact hab_sum
  have hLw0 : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w0 = (lam - hH.eigenvalues i0) • w0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw0_eig, sub_smul]
  have hLw1 : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w1 = (lam - hH.eigenvalues i1) • w1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw1_eig, sub_smul]
  have hLx : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x =
      (a * (lam - hH.eigenvalues i0)) • w0 + (b * (lam - hH.eigenvalues i1)) • w1 := by
    simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, hLw0, hLw1, smul_smul]
  have hx_quad : x ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x) =
      a ^ 2 * (lam - hH.eigenvalues i0) + b ^ 2 * (lam - hH.eigenvalues i1) := by
    rw [hLx]
    simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hw0_norm, hw1_norm, hw01_orth, hw10_orth]
    ring
  have hnonneg := gram_quad_nonneg hM x
  rw [gram_quad_eq, hx_quad, hx_sum] at hnonneg
  have hle_max : a ^ 2 * (lam - hH.eigenvalues i0) + b ^ 2 * (lam - hH.eigenvalues i1) ≤
      (a ^ 2 + b ^ 2) * (lam - hH.eigenvalues i1) := by
    have hdiff : lam - hH.eigenvalues i0 ≤ lam - hH.eigenvalues i1 := by linarith
    have : a ^ 2 * (lam - hH.eigenvalues i0) ≤ a ^ 2 * (lam - hH.eigenvalues i1) :=
      mul_le_mul_of_nonneg_left hdiff (sq_nonneg a)
    linarith
  have hneg : (a ^ 2 + b ^ 2) * (lam - hH.eigenvalues i1) < 0 :=
    mul_neg_of_pos_of_neg hab_pos (by linarith)
  linarith

private lemma comp_eigMult_sublinear_of_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hM : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).PosSemidef)
    (c₀ : G.ConnectedComponent) (hgt : lam < graphSpectralRadius (G.induce c₀.supp))
    {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ (n : ℕ) (_ : 3 ≤ n) (_ : 2 ≤ n),
      ∀ H : SimpleGraph (Fin n), H.Connected → (∀ v : Fin n, H.degree v ≤ Δ) →
        (graphEigMult H (graphEigenvalues H ⟨1, by rw [Fintype.card_fin]; omega⟩) : ℝ) ≤
          C * (n : ℝ) / Real.log (Real.log (n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    (graphEigMult (G.induce c₀.supp) lam : ℝ) ≤
      ((max 3 (Nat.ceil (Real.exp (Real.exp (C / δ))) + 1) : ℕ) : ℝ) +
        δ * (Fintype.card V : ℝ) := by
  set n := Fintype.card c₀.supp
  set N₁ := max 3 (Nat.ceil (Real.exp (Real.exp (C / δ))) + 1)
  have hn_le_V : n ≤ Fintype.card V := Fintype.card_subtype_le _
  by_cases hlt : n < N₁
  · have hmult_le : graphEigMult (G.induce c₀.supp) lam ≤ n := by
      unfold graphEigMult
      exact (Finset.card_filter_le _ _).trans (by simp [n])
    have h1 : (graphEigMult (G.induce c₀.supp) lam : ℝ) ≤ (N₁ : ℝ) := by
      exact_mod_cast (hmult_le.trans hlt.le)
    have h2 : 0 ≤ δ * (Fintype.card V : ℝ) := by positivity
    linarith
  · push_neg at hlt
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hlt
    have hn2 : 2 ≤ n := by omega
    by_cases hzero : graphEigMult (G.induce c₀.supp) lam = 0
    · rw [hzero, Nat.cast_zero]
      positivity
    · have hpos : 0 < graphEigMult (G.induce c₀.supp) lam := Nat.pos_of_ne_zero hzero
      unfold graphEigMult at hpos
      obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      have hidx_ne0 : idx.val ≠ 0 := by
        intro h0
        have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
        rw [hidx0] at hidx
        have hsr : graphSpectralRadius (G.induce c₀.supp) =
            graphEigenvalues (G.induce c₀.supp) ⟨0, by omega⟩ := by
          unfold graphSpectralRadius
          rw [dif_pos (show 0 < Fintype.card c₀.supp by omega)]
        linarith
      have hge1 : (⟨1, by omega⟩ : Fin (Fintype.card c₀.supp)) ≤ idx := by
        change 1 ≤ idx.val; omega
      have hle_second : lam ≤ graphEigenvalues (G.induce c₀.supp) ⟨1, by omega⟩ := by
        rw [← hidx]
        exact (adjMatrix_isHermitian (G.induce c₀.supp)).eigenvalues₀_antitone hge1
      have hge_second : graphEigenvalues (G.induce c₀.supp) ⟨1, by omega⟩ ≤ lam :=
        second_eig_le_lam_of_gt G hM c₀ hn2
      have hlam_eq : lam = graphEigenvalues (G.induce c₀.supp) ⟨1, by omega⟩ :=
        le_antisymm hle_second hge_second
      -- Transport G.induce c₀.supp to SimpleGraph (Fin n)
      let e : c₀.supp ≃ Fin n := Fintype.equivFin c₀.supp
      let H : SimpleGraph (Fin n) := (G.induce c₀.supp).comap e.symm
      let iso : G.induce c₀.supp ≃g H :=
        { toEquiv := e
          map_rel_iff' := by intro a b; simp [H] }
      have hH_conn : H.Connected := by
        haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        have hc := connectedComponent_induce_connected G c₀
        exact ⟨fun a b => by
          have h := (hc.preconnected (e.symm a) (e.symm b)).map iso.toHom
          simpa [iso] using h⟩
      have hH_deg : ∀ v : Fin n, H.degree v ≤ Δ := by
        intro v
        have h1 : H.degree v ≤ G.degree (e.symm v).1 := by
          simp only [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn (fun w => (e.symm w).1) ?_ ?_
          · intro w hw
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
            exact hw
          · intro w₁ _ w₂ _ h
            exact e.symm.injective (Subtype.ext h)
        exact h1.trans (hdeg (e.symm v).1)
      have hH_eig1 : graphEigenvalues H ⟨1, by rw [Fintype.card_fin]; omega⟩ = lam := by
        rw [hlam_eq, graphIso_eigenvalues iso ⟨1, by omega⟩]
        congr 1
      have hmult_eq : graphEigMult (G.induce c₀.supp) lam =
          graphEigMult H (graphEigenvalues H ⟨1, by rw [Fintype.card_fin]; omega⟩) := by
        rw [hH_eig1]
        unfold graphEigMult
        refine Finset.card_bij (fun i _ => i.cast (Fintype.card_congr iso.toEquiv)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [← graphIso_eigenvalues iso i, hi]
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.cast (Fintype.card_congr iso.toEquiv).symm, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [graphIso_eigenvalues iso]
          simpa using hj
      have hbound := hC n hn3 hn2 H hH_conn hH_deg
      rw [← hmult_eq] at hbound
      have hexp_le : Real.exp (Real.exp (C / δ)) ≤ (n : ℝ) := by
        have h1 : Nat.ceil (Real.exp (Real.exp (C / δ))) ≤ n :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hlt)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hlog1 : Real.exp (C / δ) ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp (Real.exp (C / δ))]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hlog2 : C / δ ≤ Real.log (Real.log (n : ℝ)) := by
        rw [← Real.log_exp (C / δ)]
        exact Real.log_le_log (Real.exp_pos _) hlog1
      have hlog2_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (div_pos hC_pos hδ) hlog2
      have hfrac : C * (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ δ * (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        have h1 : C ≤ δ * Real.log (Real.log (n : ℝ)) := (div_le_iff₀ hδ).mp hlog2 |>.trans_eq (mul_comm _ _)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hn_real : (n : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_le_V
      have hN1_nn : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg _
      nlinarith

-- ============================================================
-- Part 3: Rank-Nullity Lower Bounds and Component Assembly (Polymorphic over V)
-- ============================================================

private lemma rank_nullity_general {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) (lam : ℝ)
    (hM_rank : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).rank ≤ d) :
    Fintype.card V ≤ graphEigMult G lam + d + 1 := by
  set M : Matrix V V ℝ :=
    lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))
  set L : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hkerM_ge : Fintype.card V ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) + d := by
    have hrg : Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := rfl
    omega
  let φ : LinearMap.ker M.mulVecLin →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ j : V, x.1 j
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [← Finset.mul_sum] }
  have hφ_rn := LinearMap.finrank_range_add_finrank_ker φ
  have hφ_rg : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℝ
  let incl : LinearMap.ker φ →ₗ[ℝ] LinearMap.ker L.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hMx : M *ᵥ x.1.1 = 0 := x.1.2
        have hsum : ∑ j : V, x.1.1 j = 0 := x.2
        have hJx : Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ x.1.1 = 0 := by
          ext i; rw [ones_matrix_mulVec, hsum]; rfl
        simpa only [M, L, Matrix.add_mulVec, Matrix.smul_mulVec, hJx, smul_zero, add_zero] using hMx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun x₁ x₂ h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : LinearMap.ker L.mulVecLin => y.1) h))
  have hkerφ_le : Module.finrank ℝ (LinearMap.ker φ) ≤
      Module.finrank ℝ (LinearMap.ker L.mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective hincl_inj
  have hmult_L : graphEigMult G lam = Module.finrank ℝ (LinearMap.ker L.mulVecLin) :=
    graphEigMult_eq_finrank_ker G lam
  omega

private lemma rank_nullity_psd_all_le {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : SimpleGraph V) (lam : ℝ)
    (hM_rank : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).rank ≤ d)
    (hall : ∀ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) ≤ lam) :
    (graphEigMult G lam = 0 ∧ Fintype.card V ≤ d) ∨
    (0 < graphEigMult G lam ∧ Fintype.card V + 1 ≤ graphEigMult G lam + d) := by
  set M : Matrix V V ℝ :=
    lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))
  set L : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hsr_le : graphSpectralRadius G ≤ lam := by
    obtain ⟨c, hc⟩ := (graphSpectralRadius_components G).2
    rw [← hc]
    exact hall c
  have hL_psd : L.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)).sub (adjMatrix_isHermitian G)
    · simp only [L, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      have hray := graph_rayleigh_le G x
      have hx_nn : 0 ≤ x ⬝ᵥ x := by
        simp only [dotProduct]
        exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
      exact hray.trans (mul_le_mul_of_nonneg_right hsr_le hx_nn)
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hkerM_ge : Fintype.card V ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) + d := by
    have hrg : Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := rfl
    omega
  have hkerM_prop : ∀ x : V → ℝ, M *ᵥ x = 0 → L *ᵥ x = 0 ∧ ∑ j : V, x j = 0 := by
    intro x hx
    have h0 : x ⬝ᵥ (M *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [gram_quad_eq G lam x] at h0
    have h1 : 0 ≤ x ⬝ᵥ (L *ᵥ x) := gram_quad_nonneg hL_psd x
    have h2 : 0 ≤ (1 / 2 : ℝ) * (∑ j : V, x j) ^ 2 := by positivity
    have hL0 : x ⬝ᵥ (L *ᵥ x) = 0 := by linarith
    have hS0 : (∑ j : V, x j) ^ 2 = 0 := by linarith
    exact ⟨(posSemidef_quad_eq_zero_iff hL_psd x).mp hL0, sq_eq_zero_iff.mp hS0⟩
  let ψ : LinearMap.ker L.mulVecLin →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ j : V, x.1 j
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [← Finset.mul_sum] }
  let incl : LinearMap.ker M.mulVecLin →ₗ[ℝ] LinearMap.ker ψ :=
    { toFun := fun x => ⟨⟨x.1, (hkerM_prop x.1 x.2).1⟩, (hkerM_prop x.1 x.2).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun x₁ x₂ h =>
    Subtype.ext (congrArg (fun y : LinearMap.ker ψ => y.1.1) h)
  have hkerM_le : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker ψ) :=
    LinearMap.finrank_le_finrank_of_injective hincl_inj
  have hψ_rn := LinearMap.finrank_range_add_finrank_ker ψ
  have hmult_L : graphEigMult G lam = Module.finrank ℝ (LinearMap.ker L.mulVecLin) :=
    graphEigMult_eq_finrank_ker G lam
  by_cases hmult0 : graphEigMult G lam = 0
  · left
    exact ⟨hmult0, by omega⟩
  · right
    have hmult_pos : 0 < graphEigMult G lam := Nat.pos_of_ne_zero hmult0
    refine ⟨hmult_pos, ?_⟩
    have hsum_pos : 0 < ∑ c : G.ConnectedComponent, graphEigMult (G.induce c.supp) lam := by
      rw [← graphEigMult_eq_sum_components]
      exact hmult_pos
    have hex_c : ∃ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) = lam := by
      by_contra hnone
      push_neg at hnone
      have h0 : ∑ c : G.ConnectedComponent, graphEigMult (G.induce c.supp) lam = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        exact comp_eigMult_zero_of_lt G c (lt_of_le_of_ne (hall c) (hnone c))
      omega
    obtain ⟨c, hc_eq⟩ := hex_c
    haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
    obtain ⟨u, hu_pos, hu_eig, _⟩ :=
      connected_perron_frobenius (G.induce c.supp) (connectedComponent_induce_connected G c)
    rw [hc_eq] at hu_eig
    let w := extendComp G c u
    have hw_adj : G.adjMatrix ℝ *ᵥ w = lam • w := extendComp_mulVec_adj G c u lam hu_eig
    have hw_mem : w ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      simp only [L, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw_adj, sub_self]
    have hw_sum : 0 < ψ ⟨w, hw_mem⟩ := by
      change 0 < ∑ v : V, w v
      rw [extendComp_sum]
      obtain ⟨v₀⟩ := ‹Nonempty c.supp›
      exact lt_of_lt_of_le (hu_pos v₀)
        (Finset.single_le_sum (fun x _ => (hu_pos x).le) (Finset.mem_univ v₀))
    have hrg_pos : 1 ≤ Module.finrank ℝ (LinearMap.range ψ) := by
      have hnt : Nontrivial (LinearMap.range ψ) :=
        ⟨⟨⟨ψ ⟨w, hw_mem⟩, ⟨⟨w, hw_mem⟩, rfl⟩⟩, 0, fun h => by
          have := congrArg Subtype.val h
          simp at this
          linarith⟩⟩
      exact Module.finrank_pos
    omega

private lemma bound_finite_k0 {V : Type*} [Fintype V] [Nonempty V] {d k₀ Δ : ℕ} {lam C : ℝ}
    (G : SimpleGraph V) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hM_psd : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).PosSemidef)
    (hM_rank : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).rank ≤ d)
    (hk : spectralRadiusOrder lam = (k₀ : ℕ∞)) (hk₀_ge2 : 2 ≤ k₀)
    (hC_pos : 0 < C)
    (hC : ∀ (n : ℕ) (_ : 3 ≤ n) (_ : 2 ≤ n),
      ∀ H : SimpleGraph (Fin n), H.Connected → (∀ v : Fin n, H.degree v ≤ Δ) →
        (graphEigMult H (graphEigenvalues H ⟨1, by rw [Fintype.card_fin]; omega⟩) : ℝ) ≤
          C * (n : ℝ) / Real.log (Real.log (n : ℝ)))
    (hd : (2 * k₀ - 1) + 2 * (k₀ - 1) *
      (max 3 (Nat.ceil (Real.exp (Real.exp (C / (1 / (2 * (k₀ : ℝ)))))) + 1) + 1) + 1 < d) :
    Fintype.card V ≤ (k₀ * (d - 1)) / (k₀ - 1) := by
  set N := Fintype.card V
  set δ : ℝ := 1 / (2 * (k₀ : ℝ))
  have hδ : 0 < δ := by positivity
  set N₁ : ℕ := max 3 (Nat.ceil (Real.exp (Real.exp (C / δ))) + 1)
  have hd1 : 1 ≤ d := by omega
  by_cases hgt : ∃ c₀ : G.ConnectedComponent, lam < graphSpectralRadius (G.induce c₀.supp)
  · obtain ⟨c₀, hc₀⟩ := hgt
    have hmult_eq_c₀ : graphEigMult G lam = graphEigMult (G.induce c₀.supp) lam := by
      rw [graphEigMult_eq_sum_components]
      rw [Finset.sum_eq_single c₀]
      · intro c _ hne
        exact comp_eigMult_zero_of_lt G c (no_other_comp_ge_of_gt G hM_psd c₀ hc₀ c hne)
      · intro hnot; exact (hnot (Finset.mem_univ c₀)).elim
    have hrn := rank_nullity_general G lam hM_rank
    have hsub := comp_eigMult_sublinear_of_gt G hdeg hM_psd c₀ hc₀ hC_pos hC hδ
    rw [← hmult_eq_c₀] at hsub
    have hN_real : (N : ℝ) ≤ (N₁ : ℝ) + δ * (N : ℝ) + (d : ℝ) + 1 := by
      have hrn_r : (N : ℝ) ≤ (graphEigMult G lam : ℝ) + (d : ℝ) + 1 := by exact_mod_cast hrn
      linarith
    have hmul_k : (2 * (k₀ : ℝ) - 1) * (N : ℝ) ≤ 2 * (k₀ : ℝ) * ((d : ℝ) + (N₁ : ℝ) + 1) := by
      have hkpos : (0 : ℝ) < 2 * (k₀ : ℝ) := by positivity
      have h1 : (1 - δ) * (N : ℝ) ≤ (d : ℝ) + (N₁ : ℝ) + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hkpos.le
      have h3 : 2 * (k₀ : ℝ) * (1 - δ) = 2 * (k₀ : ℝ) - 1 := by
        dsimp [δ]; field_simp
      rw [← mul_assoc, h3] at h2
      exact h2
    have hmul_nat : (2 * k₀ - 1) * N ≤ 2 * k₀ * (d + N₁ + 1) := by
      have hcast : ((2 * k₀ - 1 : ℕ) : ℝ) * (N : ℝ) ≤
          (2 * k₀ : ℕ) * ((d + N₁ + 1 : ℕ) : ℝ) := by
        have hsub_cast : ((2 * k₀ - 1 : ℕ) : ℝ) = 2 * (k₀ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub_cast]; push_cast; linarith
      exact_mod_cast hcast
    have hstep : 2 * (k₀ - 1) * (d + N₁ + 1) ≤ (2 * k₀ - 1) * (d - 1) := by
      have hd' : (2 * k₀ - 1) + 2 * (k₀ - 1) * (N₁ + 1) + 1 < d := hd
      zify [show 1 ≤ k₀ by omega, show 1 ≤ 2 * k₀ by omega, show 1 ≤ d by omega] at hd' ⊢
      nlinarith
    have hprod : (2 * k₀ - 1) * ((k₀ - 1) * N) ≤ (2 * k₀ - 1) * (k₀ * (d - 1)) := by
      calc (2 * k₀ - 1) * ((k₀ - 1) * N)
          = (k₀ - 1) * ((2 * k₀ - 1) * N) := by ring
        _ ≤ (k₀ - 1) * (2 * k₀ * (d + N₁ + 1)) := Nat.mul_le_mul_left _ hmul_nat
        _ = k₀ * (2 * (k₀ - 1) * (d + N₁ + 1)) := by ring
        _ ≤ k₀ * ((2 * k₀ - 1) * (d - 1)) := Nat.mul_le_mul_left _ hstep
        _ = (2 * k₀ - 1) * (k₀ * (d - 1)) := by ring
    have hmul_le : (k₀ - 1) * N ≤ k₀ * (d - 1) :=
      Nat.le_of_mul_le_mul_left hprod (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_le)
  · push_neg at hgt
    have hmult_le_N : k₀ * graphEigMult G lam ≤ N := by
      rw [graphEigMult_eq_sum_components, Finset.mul_sum]
      calc ∑ c : G.ConnectedComponent, k₀ * graphEigMult (G.induce c.supp) lam
          ≤ ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
            apply Finset.sum_le_sum
            intro c _
            rcases lt_or_eq_of_le (hgt c) with hlt | heq
            · rw [comp_eigMult_zero_of_lt G c hlt, mul_zero]
              exact Nat.zero_le _
            · rw [comp_eigMult_eq_one_of_eq G c heq, mul_one]
              exact comp_card_ge_of_eq G c hk heq
        _ = N := sum_comp_card G
    rcases rank_nullity_psd_all_le G lam hM_rank hgt with ⟨_, hNd⟩ | ⟨_, hN1_le⟩
    · have hle : d ≤ (k₀ * (d - 1)) / (k₀ - 1) := by
        have hk₀_le_d : k₀ ≤ d := by
          have : 0 ≤ 2 * (k₀ - 1) * (N₁ + 1) := Nat.zero_le _
          omega
        rw [Nat.le_div_iff_mul_le (by omega)]
        zify [show 1 ≤ k₀ by omega, show 1 ≤ d by omega]
        have hk₀_le_d_z : (k₀ : ℤ) ≤ (d : ℤ) := by exact_mod_cast hk₀_le_d
        nlinarith
      exact hNd.trans hle
    · have hmul_le : (k₀ - 1) * N ≤ k₀ * (d - 1) := by
        zify [show 1 ≤ k₀ by omega, show 1 ≤ d by omega]
        have h1 : (k₀ : ℤ) * (graphEigMult G lam : ℤ) ≤ (N : ℤ) := by exact_mod_cast hmult_le_N
        have h2 : (N : ℤ) + 1 ≤ (graphEigMult G lam : ℤ) + (d : ℤ) := by exact_mod_cast hN1_le
        nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_le)

private lemma bound_top_k {V : Type*} [Fintype V] [Nonempty V] {d Δ : ℕ} {lam C ε : ℝ}
    (G : SimpleGraph V) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hM_psd : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).PosSemidef)
    (hM_rank : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ))).rank ≤ d)
    (hk : spectralRadiusOrder lam = ⊤) (hε : 0 < ε)
    (hC_pos : 0 < C)
    (hC : ∀ (n : ℕ) (_ : 3 ≤ n) (_ : 2 ≤ n),
      ∀ H : SimpleGraph (Fin n), H.Connected → (∀ v : Fin n, H.degree v ≤ Δ) →
        (graphEigMult H (graphEigenvalues H ⟨1, by rw [Fintype.card_fin]; omega⟩) : ℝ) ≤
          C * (n : ℝ) / Real.log (Real.log (n : ℝ)))
    (hd : max 1 (Nat.ceil (2 * ((max 3 (Nat.ceil (Real.exp (Real.exp (C / (ε / (2 * (1 + ε)))))) + 1) : ℕ) + 1 : ℝ) / ε) + 1) ≤ d) :
    (Fintype.card V : ℝ) ≤ (1 + ε) * (d : ℝ) := by
  set N := Fintype.card V
  set δ : ℝ := ε / (2 * (1 + ε))
  have hδ : 0 < δ := by positivity
  have h1mδ : 0 < 1 - δ := by
    dsimp [δ]
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  set N₁ : ℕ := max 3 (Nat.ceil (Real.exp (Real.exp (C / δ))) + 1)
  by_cases hgt : ∃ c₀ : G.ConnectedComponent, lam < graphSpectralRadius (G.induce c₀.supp)
  · obtain ⟨c₀, hc₀⟩ := hgt
    have hmult_eq_c₀ : graphEigMult G lam = graphEigMult (G.induce c₀.supp) lam := by
      rw [graphEigMult_eq_sum_components]
      rw [Finset.sum_eq_single c₀]
      · intro c _ hne
        exact comp_eigMult_zero_of_lt G c (no_other_comp_ge_of_gt G hM_psd c₀ hc₀ c hne)
      · intro hnot; exact (hnot (Finset.mem_univ c₀)).elim
    have hrn := rank_nullity_general G lam hM_rank
    have hsub := comp_eigMult_sublinear_of_gt G hdeg hM_psd c₀ hc₀ hC_pos hC hδ
    rw [← hmult_eq_c₀] at hsub
    have h1 : (1 - δ) * (N : ℝ) ≤ (d : ℝ) + (N₁ : ℝ) + 1 := by
      have hrn_r : (N : ℝ) ≤ (graphEigMult G lam : ℝ) + (d : ℝ) + 1 := by exact_mod_cast hrn
      linarith
    have hd_ge : 2 * ((N₁ : ℝ) + 1) / ε ≤ (d : ℝ) := by
      have hceil : Nat.ceil (2 * ((N₁ : ℝ) + 1) / ε) ≤ d :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hd)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hN1_le : (N₁ : ℝ) + 1 ≤ (ε / 2) * (d : ℝ) := by
      have := (div_le_iff₀ hε).mp hd_ge
      linarith
    have hprod_eq : (1 - δ) * ((1 + ε) * (d : ℝ)) = (d : ℝ) + (ε / 2) * (d : ℝ) := by
      dsimp [δ]; field_simp; ring
    have h2 : (1 - δ) * (N : ℝ) ≤ (1 - δ) * ((1 + ε) * (d : ℝ)) := by
      rw [hprod_eq]; linarith
    exact le_of_mul_le_mul_left h2 h1mδ
  · push_neg at hgt
    have hmult0 : graphEigMult G lam = 0 := by
      rw [graphEigMult_eq_sum_components]
      apply Finset.sum_eq_zero
      intro c _
      rcases lt_or_eq_of_le (hgt c) with hlt | heq
      · exact comp_eigMult_zero_of_lt G c hlt
      · exact (comp_no_eq_of_top G c hk heq).elim
    rcases rank_nullity_psd_all_le G lam hM_rank hgt with ⟨_, hNd⟩ | ⟨hpos, _⟩
    · have hNd_r : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hNd
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · omega

-- ============================================================
-- Part 4: Main Theorem (Audit.A3522.claim_1)
-- ============================================================

theorem solution : Audit.A3522.claim_1 := by
  intro α hα0 hα1
  dsimp only
  set lam : ℝ := (1 - α) / (2 * α)
  have hlam : 0 < lam := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    positivity
  obtain ⟨Δ, hΔ⟩ := prove_claim_3 α hα0 hα1
  obtain ⟨C, hC_pos, hC⟩ := prove_claim_4 2 (by omega) Δ
  have h_deg_and_M : ∀ {d N : ℕ}, HasEquiangularLines d α N →
      ∃ G : SimpleGraph (Fin N), (∀ i : Fin N, G.degree i ≤ Δ) ∧
        (lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
          (1 / 2 : ℝ) • Matrix.of (fun _ _ : Fin N => (1 : ℝ))).PosSemidef ∧
        (lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
          (1 / 2 : ℝ) • Matrix.of (fun _ _ : Fin N => (1 : ℝ))).rank ≤ d := by
    intro d N ⟨v, hv⟩
    obtain ⟨s, hs, hs_deg⟩ := hΔ d N v hv
    let w : Fin N → Fin d → ℝ := fun i => s i • v i
    have hw : IsEquiangularVecs α w := switched_isEquiangularVecs hv s hs
    refine ⟨assocGraph α w, ?_, assocGraph_matrix_posSemidef hα0 w hw⟩
    intro i
    have hcard : (assocGraph α w).degree i =
        (Finset.univ.filter (fun j : Fin N => j ≠ i ∧ w i ⬝ᵥ w j = -α)).card := by
      simp only [SimpleGraph.degree]
      congr 1
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp [assocGraph, ne_comm]
    rw [hcard]
    exact hs_deg i
  constructor
  · intro k₀ hk
    have hk₀_ge2 : 2 ≤ k₀ := spectralRadiusOrder_ge_two hlam hk
    let d₀ : ℕ := (2 * k₀ - 1) + 2 * (k₀ - 1) *
      (max 3 (Nat.ceil (Real.exp (Real.exp (C / (1 / (2 * (k₀ : ℝ)))))) + 1) + 1) + 1
    refine ⟨d₀, fun d hd => ?_⟩
    have hd1 : 1 ≤ d := by omega
    have hlower : (k₀ * (d - 1)) / (k₀ - 1) ≤ maxEquiangular d α :=
      (prove_claim_6 α hα0 hα1 d hd1).2 k₀ hk
    apply le_antisymm _ hlower
    apply maxEquiangular_le
    intro N hN
    by_cases hN0 : N = 0
    · rw [hN0]; exact Nat.zero_le _
    haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
    obtain ⟨G, hG_deg, hM_psd, hM_rank⟩ := h_deg_and_M hN
    have hle := bound_finite_k0 (V := Fin N) G hG_deg (by convert hM_psd) (by convert hM_rank)
      hk hk₀_ge2 hC_pos hC hd
    simpa [Fintype.card_fin] using hle
  · intro hk ε hε
    let d₀ : ℕ := max 1 (Nat.ceil (2 *
      ((max 3 (Nat.ceil (Real.exp (Real.exp (C / (ε / (2 * (1 + ε)))))) + 1) : ℕ) + 1 : ℝ) / ε) + 1)
    refine ⟨d₀, fun d hd => ?_⟩
    have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
    have hlower : d ≤ maxEquiangular d α := (prove_claim_6 α hα0 hα1 d hd1).1
    have hupper : (maxEquiangular d α : ℝ) ≤ (1 + ε) * (d : ℝ) := by
      set N := maxEquiangular d α
      have hN : HasEquiangularLines d α N := hasEquiangularLines_maxEquiangular hα0 hα1
      by_cases hN0 : N = 0
      · rw [hN0, Nat.cast_zero]; positivity
      haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
      obtain ⟨G, hG_deg, hM_psd, hM_rank⟩ := h_deg_and_M hN
      have hle := bound_top_k (V := Fin N) G hG_deg (by convert hM_psd) (by convert hM_rank)
        hk hε hC_pos hC hd
      simpa [Fintype.card_fin] using hle
    have hlower_r : (d : ℝ) ≤ (maxEquiangular d α : ℝ) := by exact_mod_cast hlower
    rw [abs_of_nonneg (by linarith)]
    linarith

end Sub.S6465
