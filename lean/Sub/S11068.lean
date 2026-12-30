import Mathlib
import Audit.A3522

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11068

open Audit.A3522 Finset Filter Topology Matrix
open scoped Classical Matrix

noncomputable def kmMat {V : Type} [Fintype V] (G : SimpleGraph V) (l : ℝ) : Matrix V V ℝ :=
  l • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1/2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))

def kmControl (Δ : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (_ : 2 ≤ n), ∀ G : SimpleGraph (Fin n),
    G.Connected → (∀ v : Fin n, G.degree v ≤ Δ) →
    (graphEigMult G (graphEigenvalues G ⟨2 - 1, by rw [Fintype.card_fin]; omega⟩) : ℝ) ≤
      C * n / Real.log (Real.log (n : ℝ))

theorem kmASum {V : Type} [Fintype V] {G : SimpleGraph V} (c : G.ConnectedComponent) (f : V → ℝ)
    (hf : ∀ i, i ∉ c.supp → f i = 0) : ∑ i, f i = ∑ i : c.supp, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ c.supp) f]
  refine add_eq_left.mpr ?_
  exact Finset.sum_eq_zero (fun i _ => hf i i.property)

theorem kmExtend {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.ConnectedComponent) :
    ∃ u : V → ℝ, 0 < ∑ i, u i ∧ G.adjMatrix ℝ *ᵥ u =
        graphSpectralRadius (G.induce c.supp) • u ∧ ∀ i, i ∉ c.supp → u i = 0 := by
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  obtain ⟨u, hu, he, _⟩ := connected_perron_frobenius (G.induce c.supp)
    (connectedComponent_induce_connected G c)
  let w : V → ℝ := fun i => if hi : i ∈ c.supp then u ⟨i, hi⟩ else 0
  have hw : ∀ i, i ∉ c.supp → w i = 0 := fun i hi => dite_eq_right hi
  have hw' (i : c.supp) : w i.val = u i := dite_eq_left i.property
  refine ⟨w, ?_, ?_, hw⟩
  · rw [kmASum c w hw]
    simp_rw [hw']
    exact Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  funext i
  change (∑ j, G.adjMatrix ℝ i j * w j) = _
  rw [kmASum c _ (fun j hj => mul_eq_zero_of_right _ (hw j hj))]
  simp_rw [hw']
  by_cases hi : i ∈ c.supp
  · have he' := congrFun he ⟨i, hi⟩
    simpa only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
      SimpleGraph.induce_adj, Pi.smul_apply, w, dite_eq_left hi] using he'
  · simp only [Pi.smul_apply, hw i hi, smul_zero]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hn : ¬ G.Adj i j.val := by
      intro ha
      exact hi ((SimpleGraph.ConnectedComponent.eq.mpr ha.reachable).trans j.property)
    simp [SimpleGraph.adjMatrix_apply, hn]

theorem kmUnique {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}
    (hp : (kmMat G l).PosSemidef) (c : G.ConnectedComponent)
    (hc : l < graphSpectralRadius (G.induce c.supp)) (b : G.ConnectedComponent)
    (hb : b ≠ c) : graphSpectralRadius (G.induce b.supp) < l := by
  by_contra! hx
  obtain ⟨u, hu, heu, hsu⟩ := kmExtend G c
  obtain ⟨v, hv, hev, hsv⟩ := kmExtend G b
  have huv : u ⬝ᵥ v = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : i ∈ c.supp
    · have hi' : i ∉ b.supp := fun h => hb ((show G.connectedComponentMk i = b from h).symm.trans hi)
      exact mul_eq_zero_of_right _ (hsv i hi')
    · exact mul_eq_zero_of_left (hsu i hi) _
  have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans huv
  have huu : 0 < u ⬝ᵥ u := by
    have hne : u ≠ 0 := by
      intro he
      simp [he] at hu
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact (mul_self_pos.mpr hi).trans_le
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i))
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  let w := (∑ i, v i) • u - (∑ i, u i) • v
  have hw : ∑ i, w i = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hJ : Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ w = 0 := by
    funext i
    simp [Matrix.mulVec, dotProduct, hw]
  have hq := hp.dotProduct_mulVec_nonneg w
  simp only [star_trivial, kmMat, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hJ, smul_zero, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
  simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, heu, hev, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, huv, hvu, mul_zero, zero_sub, sub_zero] at hq
  have h1 := mul_pos (mul_pos (sub_pos.mpr hc) (mul_pos hv hv)) huu
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (mul_self_nonneg (∑ i, u i))) hvv
  linarith only [h1, h2, hq]

noncomputable def kmRJ (V : Type) : Matrix V V ℝ :=
  (1/2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))

theorem kmRJ_apply {V : Type} [Fintype V] (x : V → ℝ) :
    kmRJ V *ᵥ x = fun _ => (1/2 : ℝ) * ∑ i, x i := by
  ext i
  simp [kmRJ, mulVec, dotProduct, Finset.mul_sum]

theorem kmRDim {V : Type} [Fintype V] (B : Matrix V V ℝ) :
    B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) = Fintype.card V := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

theorem kmRBound {V : Type} [Fintype V] (B : Matrix V V ℝ) :
    B.rank ≤ (B + kmRJ V).rank + 1 := by
  have hj : (kmRJ V).rank ≤ 1 := by
    have h : kmRJ V = Matrix.vecMulVec (fun _ : V => (1/2 : ℝ)) (fun _ : V => (1 : ℝ)) := by
      ext i j
      simp [kmRJ, Matrix.vecMulVec]
    rw [h]
    exact Matrix.rank_vecMulVec_le _ _
  have hle : LinearMap.range B.mulVecLin ≤
      LinearMap.range (B + kmRJ V).mulVecLin ⊔ LinearMap.range (kmRJ V).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨y, rfl⟩, _, ⟨-y, rfl⟩, ?_⟩
    rw [map_neg, Matrix.mulVecLin_add, LinearMap.add_apply]
    abel
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hj _))

theorem kmRank {V : Type} [Fintype V] (G : SimpleGraph V) (l : ℝ) :
    Fintype.card V ≤ (kmMat G l).rank + graphEigMult G l + 1 := by
  let B := l • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  rw [graphEigMult_eq_finrank_ker]
  change Fintype.card V ≤ (B + kmRJ V).rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) + 1
  have hd := kmRDim B
  have hb := kmRBound B
  omega

theorem kmRKer {V : Type} [Fintype V] {B : Matrix V V ℝ} (hB : B.IsSymm)
    (u : V → ℝ) (hu : 0 < ∑ i, u i) (he : B *ᵥ u = 0) :
    LinearMap.ker (B + kmRJ V).mulVecLin < LinearMap.ker B.mulVecLin := by
  have hs (y : V → ℝ) (hy : y ∈ LinearMap.ker (B + kmRJ V).mulVecLin) : ∑ i, y i = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec] at hy
    have h := congrArg (fun z => u ⬝ᵥ z) hy
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hB.eq, he, zero_dotProduct, zero_add, dotProduct_zero, kmRJ_apply] at h
    change (∑ i, u i * ((1/2 : ℝ) * ∑ j, y j)) = 0 at h
    rw [← Finset.sum_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hu.ne')).resolve_left (by norm_num)
  refine lt_of_le_not_ge ?_ ?_
  · intro y hy
    have hz := hs y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, kmRJ_apply, hz] at hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simp only [mul_zero] at hy
    change B *ᵥ y + (0 : V → ℝ) = 0 at hy
    rwa [add_zero] at hy
  · intro h
    exact hu.ne' (hs u (h (LinearMap.mem_ker.mpr he)))

theorem kmStrict {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}
    (u : V → ℝ) (hu : 0 < ∑ i, u i) (he : G.adjMatrix ℝ *ᵥ u = l • u) :
    Fintype.card V + 1 ≤ (kmMat G l).rank + graphEigMult G l := by
  let B := l • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hB : B.IsSymm := (Matrix.isSymm_one.smul l).sub G.isSymm_adjMatrix
  have hBu : B *ᵥ u = 0 := by
    unfold B
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]
  have hk := Submodule.finrank_lt_finrank_of_lt (kmRKer hB u hu hBu)
  have hd := kmRDim (B + kmRJ V)
  rw [graphEigMult_eq_finrank_ker]
  change Fintype.card V + 1 ≤ (B + kmRJ V).rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin)
  omega

theorem kmHray {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}
    (hp : (kmMat G l).PosSemidef) (x : V → ℝ) (hx : ∑ i, x i = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ l * (x ⬝ᵥ x) := by
  have hj : Matrix.of (fun _ _ : V => (1:ℝ)) *ᵥ x = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, hx]
  have h := hp.dotProduct_mulVec_nonneg x
  rw [star_trivial, kmMat, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hj, smul_zero, add_zero,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

theorem kmHBound {V : Type} [Fintype V] {G : SimpleGraph V} {l a b : ℝ}
    (hp : (kmMat G l).PosSemidef) (u v : V → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (eu : G.adjMatrix ℝ *ᵥ u = a • u) (ev : G.adjMatrix ℝ *ᵥ v = b • v)
    (ha : l < a) : b ≤ l := by
  have hn : ∑ i, u i ≠ 0 := by
    intro h
    have hc := kmHray hp u h
    rw [eu, dotProduct_smul, smul_eq_mul, hu, mul_one, mul_one] at hc
    exact ha.not_ge hc
  let c := (∑ i, v i) / (∑ i, u i)
  have he : ∑ i, (v - c • u) i = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, c]
    rw [div_mul_cancel₀ _ hn, sub_self]
  have h := kmHray hp _ he
  have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans huv
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, eu, ev, dotProduct_sub,
    sub_dotProduct, smul_dotProduct, dotProduct_smul, hu, hv, huv, hvu, smul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right ha.le (sq_nonneg c)]

theorem kmHsecond {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}
    (hp : (kmMat G l).PosSemidef) (hr : l < graphSpectralRadius G)
    (hm : 0 < graphEigMult G l) (hn : 3 ≤ Fintype.card V) :
    graphEigenvalues G ⟨1, by omega⟩ = l := by
  let i : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hi : l < graphEigenvalues G i := by
    simpa only [graphSpectralRadius, show 0 < Fintype.card V by omega, dite_true, i] using hr
  apply le_antisymm
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let s := adjMatrix_isHermitian G
    let u (k : Fin (Fintype.card V)) : V → ℝ := ⇑(s.eigenvectorBasis (e k))
    have hnorm (k : Fin (Fintype.card V)) : u k ⬝ᵥ u k = 1 := by
      have h : inner ℝ (s.eigenvectorBasis (e k)) (s.eigenvectorBasis (e k)) = 1 := by
        rw [real_inner_self_eq_norm_sq, s.eigenvectorBasis.orthonormal.1 (e k), one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    have hort : u i ⬝ᵥ u j = 0 := by
      have h : inner ℝ (s.eigenvectorBasis (e j)) (s.eigenvectorBasis (e i)) = 0 :=
        s.eigenvectorBasis.orthonormal.2 (e.injective.ne (by simp [i, j]))
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    have heig (k : Fin (Fintype.card V)) :
        G.adjMatrix ℝ *ᵥ u k = graphEigenvalues G k • u k := by
      simpa [u, graphEigenvalues, Matrix.IsHermitian.eigenvalues, e] using
        s.mulVec_eigenvectorBasis (e k)
    exact kmHBound hp _ _ (hnorm i) (hnorm j) hort (heig i) (heig j) hi
  · obtain ⟨k, hk⟩ := card_pos.mp hm
    have hkl : graphEigenvalues G k = l := (mem_filter.mp hk).2
    have hk0 : k ≠ i := by
      intro h
      rw [h] at hkl
      exact hi.ne hkl.symm
    have hkj : j ≤ k := by
      change 0 < k.val
      exact Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
    rw [← hkl]
    exact (adjMatrix_isHermitian G).eigenvalues₀_antitone hkj

theorem kmHigh {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ} {Δ : ℕ} {C : ℝ}
    (hp : (kmMat G l).PosSemidef) (hc : G.Connected) (hd : ∀ v, G.degree v ≤ Δ)
    (hr : l < graphSpectralRadius G) (hm : 0 < graphEigMult G l)
    (hn : 3 ≤ Fintype.card V) (hC : kmControl Δ C) :
    (graphEigMult G l : ℝ) ≤ C * Fintype.card V / Real.log (Real.log (Fintype.card V : ℝ)) := by
  let f := Fintype.equivFin V
  let H := G.map f
  let e : G ≃g H := SimpleGraph.Iso.map f G
  have hc' : H.Connected := (SimpleGraph.Iso.connected_iff e).mp hc
  let _ : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  have hd' : ∀ v, H.degree v ≤ Δ := by
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [SimpleGraph.Iso.degree_eq e]
    exact hd u
  let j : Fin (Fintype.card (Fin (Fintype.card V))) :=
    ⟨1, by rw [Fintype.card_fin]; omega⟩
  have he : graphEigenvalues H j = l := by
    exact (graphIso_eigenvalues e ⟨1, by omega⟩).symm.trans (kmHsecond hp hr hm hn)
  have hmul : graphEigMult G l ≤ graphEigMult H (graphEigenvalues H j) := by
    rw [he]
    unfold graphEigMult
    let d := finCongr (Fintype.card_congr e.toEquiv)
    apply card_le_card_of_injOn d _ d.injective.injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (graphIso_eigenvalues e i).symm.trans (mem_filter.mp hi).2⟩
  exact (Nat.cast_le.mpr hmul).trans (hC _ hn (by omega) H hc' hd')

theorem kmMax {V : Type} [Fintype V] (G : SimpleGraph V) :
    graphSpectralRadius G ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
  graphSpectralRadius_le_maxDegree G _ (fun v => by
    have := G.degree_lt_card_verts v
    omega)

theorem kmSize {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (h : (k : ℝ)-1 ≤ graphSpectralRadius G) : k ≤ Fintype.card V := by
  have ht : (k : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) + 1 := by linarith [kmMax G]
  have hh : k ≤ (Fintype.card V - 1) + 1 := by exact_mod_cast ht
  omega

theorem kmOrder {k : ℕ} (hk : 2 ≤ k) : spectralRadiusOrder ((k : ℝ)-1) = k := by
  let G : SimpleGraph (Fin k) := ⊤
  have ha : graphSpectralRadius G = (k : ℝ)-1 := by
    have h1 : 1 ≤ k := by omega
    apply le_antisymm
    · simpa [Nat.cast_sub h1] using kmMax G
    · have h := graph_rayleigh_le G (fun _ => 1)
      have he : ∀ i, (G.adjMatrix ℝ *ᵥ (fun _ => 1)) i = (k : ℝ)-1 := by
        intro i
        rw [G.adjMatrix_mulVec_apply]
        simp [G, SimpleGraph.neighborFinset_top, card_compl, Nat.cast_sub h1]
      have hk' : 0 < (k : ℝ) := by positivity
      simp only [dotProduct, he, one_mul, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      exact (mul_le_mul_iff_right₀ hk').mp (by linarith)
  apply le_antisymm (spectralRadiusOrder_le_of_graph ⟨G, ha⟩)
  apply le_sInf
  rintro _ ⟨m,rfl,J,hJ⟩
  exact ENat.natCast_le_natCast.mpr (by simpa using kmSize J hk hJ.ge)

theorem kmZero {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}
    (h : graphSpectralRadius G < l) : graphEigMult G l = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem (fun i hi =>
    ((graphEigenvalues_le_spectralRadius G i).trans_lt h).ne (mem_filter.mp hi).2)

theorem kmLow {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hc : G.Connected) (h : graphSpectralRadius G ≤ (k:ℝ)-1) :
    k * graphEigMult G ((k:ℝ)-1) ≤ Fintype.card V := by
  rcases h.lt_or_eq with hh|hh
  · simp [kmZero hh]
  have hsize := kmSize G hk hh.ge
  rw [← hh, graphEigMult_eq_finrank_ker]
  obtain ⟨u,hu,_,hs⟩ := connected_perron_frobenius G hc
  have hsub : LinearMap.ker (graphSpectralRadius G • (1 : Matrix V V ℝ) -
      G.adjMatrix ℝ).mulVecLin ≤ Submodule.span ℝ {u} := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hx
    obtain ⟨c,he⟩ := hs x hx.symm
    exact Submodule.mem_span_singleton.mpr ⟨c,he.symm⟩
  have h₁ := Submodule.finrank_mono hsub
  have hu' : u ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact fun eq => (hu i).ne' (congrFun eq i)
  rw [finrank_span_singleton hu'] at h₁
  exact (Nat.mul_le_mul_left k h₁).trans (by simpa using hsize)

theorem kmCards {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
  let e : ((c : G.ConnectedComponent) × c.supp) ≃ V := {
    toFun := fun z => z.2.val
    invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
    left_inv := by
      rintro ⟨c, ⟨v,hv⟩⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
      subst c
      rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_sigma] using Fintype.card_congr e

theorem kmSplit {V : Type} [Fintype V] (G : SimpleGraph V) (l : ℝ) :
    graphEigMult G l =
      ∑ c : G.ConnectedComponent, graphEigMult (G.induce c.supp) l := by
  simp_rw [graphEigMult_eq_finrank_ker]
  rw [finrank_ker_eq_sum_components]
  apply sum_congr rfl
  intro c _
  have he : (fun a b : c.supp => Subtype.instDecidableEq a b) =
      (fun a b : c.supp => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [he]
  rfl

theorem kmSub {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}
    (hp : (kmMat G l).PosSemidef) (S : Set V) [DecidablePred (· ∈ S)] :
    (kmMat (G.induce S) l).PosSemidef := by
  have he : kmMat (G.induce S) l =
      (kmMat G l).submatrix (fun i : S => i.val) (fun i : S => i.val) := by
    ext i j
    simp [kmMat, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
      Subtype.ext_iff]
  rw [he]
  exact hp.submatrix _

theorem kmDeg {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) [DecidablePred (· ∈ S)] (v : S) :
    (G.induce S).degree v ≤ G.degree v.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn Subtype.val
  · exact fun x hx => (G.mem_neighborFinset _ _).mpr
      (((G.induce S).mem_neighborFinset _ _).mp hx)
  · exact Subtype.val_injective.injOn

theorem kmNoBig {V : Type} [Fintype V] {k d : ℕ} (G : SimpleGraph V) (hk : 2 ≤ k) (hd : 2*k ≤ d)
    (hr : (kmMat G ((k:ℝ)-1)).rank ≤ d)
    (h : ∀ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) ≤ (k:ℝ)-1) :
    Fintype.card V ≤ (k * (d - 1)) / (k - 1) := by
  let N := Fintype.card V
  have hh : k * graphEigMult G ((k:ℝ)-1) ≤ N := by
    rw [kmSplit, mul_sum]
    calc
      _ ≤ ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
        apply sum_le_sum
        intro c _
        have : Nonempty c.supp := c.nonempty_supp.to_subtype
        exact kmLow hk (connectedComponent_induce_connected G c) (h c)
      _ = N := kmCards G
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
    Nat.mul_one, Nat.mul_one]
  change N*k - N ≤ k*d - k
  by_cases he : ∃ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) = (k:ℝ)-1
  · obtain ⟨c,hc⟩ := he
    obtain ⟨u,hu,hue,_⟩ := kmExtend G c
    rw [hc] at hue
    have ht := kmStrict u hu hue
    have hbh := Nat.mul_le_mul_left k (ht.trans (Nat.add_le_add_right hr _))
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hbh
    rw [Nat.mul_comm N]
    have heq : Fintype.card V = N := rfl
    rw [heq] at hbh
    omega
  · have hg : graphEigMult G ((k:ℝ)-1) = 0 := by
      rw [kmSplit]
      exact sum_eq_zero fun c _ => kmZero ((h c).lt_of_ne fun hc => he ⟨c,hc⟩)
    have hb := kmRank G ((k:ℝ)-1)
    rw [hg] at hb
    have ht := Nat.mul_le_mul_right (k-1) (show N ≤ d+1 by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
      Nat.mul_one, Nat.mul_one, Nat.mul_comm d] at ht
    refine ht.trans ?_
    have hkd := Nat.mul_le_mul_left d (show 1 ≤ k by omega)
    rw [Nat.mul_one, Nat.mul_comm d] at hkd
    omega

theorem kmBound {k Δ : ℕ} {C : ℝ} (hk : 2 ≤ k) (hc : 0 < C) (hC : kmControl Δ C) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → (∀ v, G.degree v ≤ Δ) →
      (kmMat G ((k:ℝ)-1)).PosSemidef → (k:ℝ)-1 < graphSpectralRadius G →
      2*k * graphEigMult G ((k:ℝ)-1) ≤ max (2*k*B) (Fintype.card V) := by
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 * k * C)))
  refine ⟨max M 3, by omega, ?_⟩
  intro V _ G hcon hdeg hp hg
  by_cases h : Fintype.card V < max M 3
  · have he : graphEigMult G ((k:ℝ)-1) ≤ Fintype.card V := by
      unfold graphEigMult
      exact (card_filter_le _ _).trans (by simp)
    exact le_max_of_le_left (Nat.mul_le_mul_left _ (he.trans h.le))
  apply le_max_of_le_right
  by_cases hm : 0 < graphEigMult G ((k:ℝ)-1)
  · have hlog := hM (Fintype.card V) (by omega)
    have hl : 0 < Real.log (Real.log (Fintype.card V : ℝ)) :=
      lt_of_lt_of_le (by positivity) hlog
    have hmul := (le_div_iff₀ hl).mp (kmHigh hp hcon hdeg hg hm (by omega) hC)
    have htr := (mul_le_mul_of_nonneg_left hlog
      (Nat.cast_nonneg (α := ℝ) (graphEigMult G ((k:ℝ)-1)))).trans hmul
    have hres : 2 * (k:ℝ) * graphEigMult G ((k:ℝ)-1) ≤ Fintype.card V := by
      apply (mul_le_mul_iff_right₀ hc).mp
      linarith only [htr]
    exact_mod_cast hres
  · simp [Nat.eq_zero_of_not_pos hm]

theorem kmAll {V : Type} [Fintype V] {k d Δ B : ℕ} (G : SimpleGraph V) (hk : 2 ≤ k)
    (hd : 2*k ≤ d) (hn : 4*k ≤ Fintype.card V) (hn' : 2*k*B ≤ Fintype.card V)
    (hp : (kmMat G ((k:ℝ)-1)).PosSemidef) (hr : (kmMat G ((k:ℝ)-1)).rank ≤ d)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hB : ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
      H.Connected → (∀ v, H.degree v ≤ Δ) →
      (kmMat H ((k:ℝ)-1)).PosSemidef → (k:ℝ)-1 < graphSpectralRadius H →
      2*k * graphEigMult H ((k:ℝ)-1) ≤ max (2*k*B) (Fintype.card W)) :
    Fintype.card V ≤ (k * (d - 1)) / (k - 1) := by
  by_cases h : ∀ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) ≤ (k:ℝ)-1
  · exact kmNoBig G hk hd hr h
  push Not at h
  obtain ⟨c,hc⟩ := h
  have hm : graphEigMult G ((k:ℝ)-1) = graphEigMult (G.induce c.supp) ((k:ℝ)-1) := by
    rw [kmSplit, sum_eq_single c]
    · intro b _ hb
      exact kmZero (kmUnique hp c hc b hb)
    · simp
  have hl : 2*k * graphEigMult G ((k:ℝ)-1) ≤ Fintype.card V := by
    rw [hm]
    have hcard : Fintype.card c.supp ≤ Fintype.card V :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact (hB (G.induce c.supp) (connectedComponent_induce_connected G c)
      (fun v => (kmDeg G _ v).trans (hdeg _)) (kmSub hp c.supp) hc).trans (max_le hn' hcard)
  have ht := kmRank G ((k:ℝ)-1)
  have hmul := Nat.mul_le_mul_left k (ht.trans (Nat.add_le_add_right (Nat.add_le_add_right hr _) _))
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
  rw [mul_assoc] at hl
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h₁ : 1 ≤ d := by omega
  have h₂ : 1 ≤ k := by omega
  zify [h₁,h₂] at hmul hl hn ⊢
  linarith only [hmul, hl, hn]

theorem kmGraph {N d : ℕ} {a : ℝ} (_ha : 0 < a) (v : Fin N → Fin d → ℝ)
    (hv : IsEquiangularVecs a v) (s : Fin N → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsEquiangularVecs a (fun i => s i • v i) := by
  constructor
  · intro i
    rcases hs i with h|h <;> simp [h, hv.1, neg_dotProduct, dotProduct_neg]
  · intro i j hne
    rcases hs i with h|h <;> rcases hs j with g|g <;>
      simp [h, g, hv.2 i j hne, neg_dotProduct, dotProduct_neg]

-- [REPAIR] L110-114 uses the integer floor for counts. We give a direct component argument in this integer-radius case, deriving the minimal order via K_k and keeping all sufficiently large dimensions.
theorem prove_claim_2 : claim_2 := by
  intro k hk
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  let a : ℝ := 1 / (2 * (k:ℝ) - 1)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have hb : a < 1 := (div_lt_one (by linarith : 0 < 2 * (k:ℝ) - 1)).mpr (by linarith)
  have he : (1-a)/(2*a) = (k:ℝ)-1 := by
    unfold a
    have : 0 < 2 * (k:ℝ)-1 := by linarith
    field_simp
    ring
  obtain ⟨Δ,hΔ⟩ := prove_claim_3 a ha hb
  obtain ⟨C,hc,hC⟩ := prove_claim_4 2 (by decide) Δ
  obtain ⟨B,_,hB⟩ := kmBound hk hc (show kmControl Δ C from hC)
  refine ⟨max (4*k) (2*k*B), ?_⟩
  intro d hd
  have hlow := prove_claim_6 a ha hb d (by omega)
  let N := maxEquiangular d a
  have hn : d ≤ N := hlow.1
  apply le_antisymm _ (hlow.2 k (by rw [he, kmOrder hk]))
  obtain ⟨v,hv⟩ := hasEquiangularLines_maxEquiangular (d := d) ha hb
  obtain ⟨s,hs,hdeg⟩ := hΔ d N v hv
  let v' := fun i => s i • v i
  let G := assocGraph a v'
  have hdeg' : ∀ i, G.degree i ≤ Δ := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have heq : univ.filter (fun j => G.Adj i j) =
        univ.filter (fun j => j ≠ i ∧ v' i ⬝ᵥ v' j = -a) := by
      ext j
      simp [G, assocGraph, ne_comm]
    rw [heq]
    exact hdeg i
  have hmat : (kmMat G ((k:ℝ)-1)).PosSemidef ∧ (kmMat G ((k:ℝ)-1)).rank ≤ d := by
    rw [← he]
    unfold kmMat
    have hei : (fun i j : Fin N => Classical.propDecidable (i = j)) =
        (fun i j : Fin N => instDecidableEqFin N i j) := Subsingleton.elim _ _
    rw [hei]
    exact assocGraph_matrix_posSemidef ha v' (kmGraph ha v hv s hs)
  have ht := kmAll G hk (show 2*k ≤ d by omega)
    (by rw [Fintype.card_fin]; omega) (B := B) (by rw [Fintype.card_fin]; omega)
    hmat.1 hmat.2 hdeg' hB
  rw [Fintype.card_fin] at ht
  exact ht

end Sub.S11068
