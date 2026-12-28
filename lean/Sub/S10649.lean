import Mathlib
import Audit.A9073

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10649

open scoped BigOperators Matrix

private lemma aMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u v : V) : 0 ≤ Audit.A9073.aMatrix G α u v := by
  simp only [Audit.A9073.aMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have h1 : 0 ≤ α * (if u = v then (G.degree u : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg hα0 (Nat.cast_nonneg _)
    · simp
  have h2 : 0 ≤ (1 - α) * (if G.Adj u v then (1 : ℝ) else 0) := by
    split_ifs
    · linarith
    · simp
  linarith

private lemma inner_toEuclideanLin {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    inner ℝ x ((Matrix.toEuclideanLin M) x) = dotProduct x.ofLp (M.mulVec x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial]
  rw [show (Matrix.toEuclideanLin M) x = Matrix.toLpLin 2 2 M x from rfl, Matrix.toLpLin_apply]

private lemma norm_sq_eq_dotProduct {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl ?_
  intro v _
  simp [Real.norm_eq_abs, sq]

private lemma dotProduct_pos_of_ne_zero {V : Type*} [Fintype V] {x : V → ℝ}
    (hx : x ≠ 0) : 0 < dotProduct x x := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  have hnn : ∀ u ∈ (Finset.univ : Finset V), 0 ≤ x u * x u := fun u _ => mul_self_nonneg _
  exact lt_of_lt_of_le (mul_self_pos.mpr hv) (Finset.single_le_sum hnn (Finset.mem_univ v))

private lemma quad_le_eig0 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (x : V → ℝ) :
    dotProduct x (M.mulVec x) ≤
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * dotProduct x x := by
  let n := Fintype.card V
  let E := EuclideanSpace ℝ V
  let T : E →ₗ[ℝ] E := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hn : Module.finrank ℝ E = n := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis hn
  let xe : E := WithLp.toLp 2 x
  have hinner : inner ℝ xe (T xe) =
      ∑ i : Fin n, hM.eigenvalues₀ i * ((b.repr xe).ofLp i) ^ 2 := by
    calc inner ℝ xe (T xe)
        = inner ℝ (b.repr xe) (b.repr (T xe)) := (b.repr.inner_map_map xe (T xe)).symm
      _ = ∑ i : Fin n, (b.repr (T xe)).ofLp i * (b.repr xe).ofLp i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct]
      _ = ∑ i : Fin n, (hM.eigenvalues₀ i * (b.repr xe).ofLp i) * (b.repr xe).ofLp i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hc := hT.eigenvectorBasis_apply_self_apply hn xe i
          change (b.repr (T xe)).ofLp i * (b.repr xe).ofLp i =
            (hM.eigenvalues₀ i * (b.repr xe).ofLp i) * (b.repr xe).ofLp i
          simpa [b, Matrix.IsHermitian.eigenvalues₀] using congrArg (· * (b.repr xe).ofLp i) hc
      _ = ∑ i : Fin n, hM.eigenvalues₀ i * ((b.repr xe).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
  have hnorm : ‖xe‖ ^ 2 = ∑ i : Fin n, ((b.repr xe).ofLp i) ^ 2 := by
    have h1 : ‖xe‖ ^ 2 = ‖b.repr xe‖ ^ 2 := by rw [b.repr.norm_map]
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Real.norm_eq_abs, sq_abs]
  have hle : inner ℝ xe (T xe) ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖xe‖ ^ 2 := by
    rw [hinner, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    have h0i : (⟨0, Fintype.card_pos⟩ : Fin n) ≤ i := Fin.zero_le i
    exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone h0i) (sq_nonneg _)
  rwa [inner_toEuclideanLin M xe, norm_sq_eq_dotProduct xe] at hle

private lemma lambdaMax_eq_eig0 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    Audit.A9073.lambdaMax M = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  unfold Audit.A9073.lambdaMax
  let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let v0 : V := e.symm k0
  have hmem : hM.eigenvalues₀ k0 ∈ Audit.A9073.eigenSet M := by
    refine ⟨⇑(hM.eigenvectorBasis v0), ?_, ?_⟩
    · intro hz
      have h0vec : hM.eigenvectorBasis v0 = 0 := WithLp.ofLp_injective 2 hz
      have hnorm := hM.eigenvectorBasis.orthonormal.1 v0
      rw [h0vec, norm_zero] at hnorm
      norm_num at hnorm
    · have hv := hM.mulVec_eigenvectorBasis v0
      have heig : hM.eigenvalues v0 = hM.eigenvalues₀ k0 := by
        change hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm (e.symm k0)) = _
        have he : (Fintype.equivOfCardEq (Fintype.card_fin _)).symm = e := rfl
        rw [he]
        simp
      rwa [heig] at hv
  have hbdd : ∀ μ ∈ Audit.A9073.eigenSet M, μ ≤ hM.eigenvalues₀ k0 := by
    rintro μ ⟨x, hxne, hμx⟩
    have hdot : dotProduct x (M.mulVec x) = μ * dotProduct x x := by
      rw [hμx, dotProduct_smul, smul_eq_mul]
    have hq := quad_le_eig0 hM x
    have hpos := dotProduct_pos_of_ne_zero hxne
    exact le_of_mul_le_mul_right (hdot ▸ hq) hpos
  exact le_antisymm (csSup_le ⟨hM.eigenvalues₀ k0, hmem⟩ hbdd)
    (le_csSup ⟨hM.eigenvalues₀ k0, hbdd⟩ hmem)

private lemma exists_eigenvector_lambdaMax {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = Audit.A9073.lambdaMax M • x := by
  rw [lambdaMax_eq_eig0 hM]
  let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let v0 : V := e.symm k0
  refine ⟨⇑(hM.eigenvectorBasis v0), ?_, ?_⟩
  · intro hz
    have h0vec : hM.eigenvectorBasis v0 = 0 := WithLp.ofLp_injective 2 hz
    have hnorm := hM.eigenvectorBasis.orthonormal.1 v0
    rw [h0vec, norm_zero] at hnorm
    norm_num at hnorm
  · have hv := hM.mulVec_eigenvectorBasis v0
    have heig : hM.eigenvalues v0 = hM.eigenvalues₀ k0 := by
      change hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm (e.symm k0)) = _
      have he : (Fintype.equivOfCardEq (Fintype.card_fin _)).symm = e := rfl
      rw [he]
      simp
    rwa [heig] at hv

private lemma mulVec_eq_of_quad_eq_lambdaMax {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {x : V → ℝ}
    (heq : dotProduct x (M.mulVec x) = Audit.A9073.lambdaMax M * dotProduct x x) :
    M.mulVec x = Audit.A9073.lambdaMax M • x := by
  rw [lambdaMax_eq_eig0 hM] at heq ⊢
  let n := Fintype.card V
  let E := EuclideanSpace ℝ V
  let T : E →ₗ[ℝ] E := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hn : Module.finrank ℝ E = n := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis hn
  let xe : E := WithLp.toLp 2 x
  let lam0 : ℝ := hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hinner : inner ℝ xe (T xe) =
      ∑ i : Fin n, hM.eigenvalues₀ i * ((b.repr xe).ofLp i) ^ 2 := by
    calc inner ℝ xe (T xe)
        = inner ℝ (b.repr xe) (b.repr (T xe)) := (b.repr.inner_map_map xe (T xe)).symm
      _ = ∑ i : Fin n, (b.repr (T xe)).ofLp i * (b.repr xe).ofLp i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct]
      _ = ∑ i : Fin n, (hM.eigenvalues₀ i * (b.repr xe).ofLp i) * (b.repr xe).ofLp i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hc := hT.eigenvectorBasis_apply_self_apply hn xe i
          change (b.repr (T xe)).ofLp i * (b.repr xe).ofLp i =
            (hM.eigenvalues₀ i * (b.repr xe).ofLp i) * (b.repr xe).ofLp i
          simpa [b, Matrix.IsHermitian.eigenvalues₀] using congrArg (· * (b.repr xe).ofLp i) hc
      _ = ∑ i : Fin n, hM.eigenvalues₀ i * ((b.repr xe).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
  have hnorm : ‖xe‖ ^ 2 = ∑ i : Fin n, ((b.repr xe).ofLp i) ^ 2 := by
    have h1 : ‖xe‖ ^ 2 = ‖b.repr xe‖ ^ 2 := by rw [b.repr.norm_map]
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Real.norm_eq_abs, sq_abs]
  have hsum0 : ∑ i : Fin n, (lam0 - hM.eigenvalues₀ i) * ((b.repr xe).ofLp i) ^ 2 = 0 := by
    have h1 : ∑ i : Fin n, (lam0 - hM.eigenvalues₀ i) * ((b.repr xe).ofLp i) ^ 2 =
        lam0 * ‖xe‖ ^ 2 - inner ℝ xe (T xe) := by
      rw [hnorm, hinner, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [h1, inner_toEuclideanLin M xe, norm_sq_eq_dotProduct xe]
    change lam0 * dotProduct x x - dotProduct x (M.mulVec x) = 0
    linarith [heq]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (lam0 - hM.eigenvalues₀ i) * ((b.repr xe).ofLp i) ^ 2 := by
    intro i _
    have h0i : (⟨0, Fintype.card_pos⟩ : Fin n) ≤ i := Fin.zero_le i
    exact mul_nonneg (sub_nonneg.mpr (hM.eigenvalues₀_antitone h0i)) (sq_nonneg _)
  have hTeq : T xe = lam0 • xe := by
    apply b.repr.injective
    apply WithLp.ofLp_injective 2
    funext i
    have hcoord : (b.repr (T xe)).ofLp i = hM.eigenvalues₀ i * (b.repr xe).ofLp i := by
      simpa [b, Matrix.IsHermitian.eigenvalues₀] using
        hT.eigenvectorBasis_apply_self_apply hn xe i
    rw [hcoord, map_smul]
    change hM.eigenvalues₀ i * (b.repr xe).ofLp i = lam0 * (b.repr xe).ofLp i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hsub | hsq
    · have : hM.eigenvalues₀ i = lam0 := by linarith
      rw [this]
    · have : (b.repr xe).ofLp i = 0 := sq_eq_zero_iff.mp hsq
      simp [this]
  have h1 := congrArg WithLp.ofLp hTeq
  rw [show (T xe).ofLp = M.mulVec x from by
    rw [show T xe = Matrix.toLpLin 2 2 M xe from rfl, Matrix.toLpLin_apply]] at h1
  exact h1

private lemma pos_of_adj_of_hasNonnegEigen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {x : V → ℝ} (hx : Audit.A9073.HasNonnegEigen (Audit.A9073.aMatrix G α) μ x)
    {u w : V} (hadj : G.Adj u w) (hu : 0 < x u) : 0 < x w := by
  by_contra hnot
  have hxw0 : x w = 0 := le_antisymm (not_lt.mp hnot) (hx.2.1 w)
  have hrow := congr_fun hx.2.2 w
  simp only [Pi.smul_apply, smul_eq_mul, hxw0, mul_zero] at hrow
  have hnn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ Audit.A9073.aMatrix G α w j * x j := fun j _ =>
    mul_nonneg (aMatrix_nonneg G hα0 (le_of_lt hα1) w j) (hx.2.1 j)
  have hge : Audit.A9073.aMatrix G α w u * x u ≤
      ((Audit.A9073.aMatrix G α).mulVec x) w := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.single_le_sum hnn (Finset.mem_univ u)
  have hwu : Audit.A9073.aMatrix G α w u = 1 - α := by
    have hne : w ≠ u := (G.ne_of_adj hadj).symm
    have hadj' : G.Adj w u := hadj.symm
    simp [Audit.A9073.aMatrix, SimpleGraph.degMatrix, hne,
      SimpleGraph.adjMatrix_apply, hadj']
  rw [hwu, hrow] at hge
  have hpos : 0 < (1 - α) * x u := mul_pos (by linarith) hu
  linarith

private lemma pos_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hconn : G.Connected) {x : V → ℝ}
    (hx : Audit.A9073.HasNonnegEigen (Audit.A9073.aMatrix G α) μ x) :
    ∀ v : V, 0 < x v := by
  obtain ⟨u0, hu0ne⟩ := Function.ne_iff.mp hx.1
  have hu0 : 0 < x u0 := lt_of_le_of_ne (hx.2.1 u0) (Ne.symm hu0ne)
  have hwalk : ∀ {a b : V}, G.Walk a b → 0 < x a → 0 < x b := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih (pos_of_adj_of_hasNonnegEigen G hα0 hα1 hx h ha)
  intro v
  exact hwalk (hconn u0 v).some hu0

-- [REPAIR] NON_DEGENERACY: Added H.verts.Nonempty in part (d) to exclude the
-- empty subgraph (whose matrix is 0x0 with sSup = 0, which could fail
-- < lambda(A_alpha(G)) for an isolated-vertex graph G).
theorem prove_claim_3 : Audit.A9073.claim_3 := by
  intro V instF instD G instAdj α hα0 hα1 x hx
  let _ : Fintype V := instF
  let _ : DecidableEq V := instD
  let _ : DecidableRel G.Adj := instAdj
  let M : Matrix V V ℝ := Audit.A9073.aMatrix G α
  let hM : M.IsHermitian := Audit.A9073.aMatrix_isHermitian G α
  let lam0 : ℝ := Audit.A9073.lambdaMaxG G α
  -- Part (a)
  have hPartA : G.Connected →
      (∀ v : V, 0 < x v) ∧
      (∀ y : V → ℝ, Audit.A9073.HasNonnegEigen M lam0 y → ∃ c : ℝ, c ≠ 0 ∧ y = c • x) := by
    intro hconn
    have hxpos : ∀ v : V, 0 < x v := pos_of_connected G hα0 hα1 hconn hx
    refine ⟨hxpos, ?_⟩
    intro y hy
    have hypos : ∀ v : V, 0 < y v := pos_of_connected G hα0 hα1 hconn hy
    haveI : Nonempty V := hconn.nonempty
    obtain ⟨v0, _, hv0min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset V) (fun v => y v / x v) Finset.univ_nonempty
    let c : ℝ := y v0 / x v0
    have hcpos : 0 < c := div_pos (hypos v0) (hxpos v0)
    refine ⟨c, ne_of_gt hcpos, ?_⟩
    let z : V → ℝ := y - c • x
    have hznn : ∀ v : V, 0 ≤ z v := by
      intro v
      have hle : c ≤ y v / x v := hv0min v (Finset.mem_univ v)
      have hmul : c * x v ≤ y v := (le_div_iff₀ (hxpos v)).mp hle
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hzeig : M.mulVec z = lam0 • z := by
      have hMx : M.mulVec x = lam0 • x := hx.2.2
      simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hy.2.2, hMx, smul_sub]
      rw [smul_comm]
    have hzv0 : z v0 = 0 := by
      simp only [z, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ (ne_of_gt (hxpos v0)), sub_self]
    have hz0 : z = 0 := by
      by_contra hzne
      have hzp := pos_of_connected G hα0 hα1 hconn ⟨hzne, hznn, hzeig⟩ v0
      linarith
    funext v
    have hzv : y v - c * x v = 0 := by
      have := congr_fun hz0 v
      simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  -- Part (b)
  have hPartB : ¬ G.Connected →
      let P : Set V := Audit.A9073.positiveSet x
      letI : Fintype P := Fintype.ofFinite P
      letI : DecidableEq P := Classical.decEq P
      letI : DecidableRel (G.induce P).Adj := Classical.decRel _
      ∀ C : (G.induce P).ConnectedComponent,
        Maximal (fun s : Set V => (G.induce s).Connected) (Subtype.val '' C.supp) ∧
        Audit.A9073.componentLambdaMax (G.induce P) C α = lam0 := by
    intro _ P C
    let _ : Fintype P := Fintype.ofFinite P
    let _ : DecidableEq P := Classical.decEq P
    let _ : DecidableRel (G.induce P).Adj := Classical.decRel _
    let S : Set V := Subtype.val '' C.supp
    have hclosed : ∀ u w : V, u ∈ S → G.Adj u w → w ∈ S := by
      rintro u w ⟨u', hu'C, rfl⟩ hadj
      have huP : 0 < x u'.val := u'.property
      have hwP : 0 < x w := pos_of_adj_of_hasNonnegEigen G hα0 hα1 hx hadj huP
      let w' : P := ⟨w, hwP⟩
      have hadjP : (G.induce P).Adj u' w' := hadj
      have hw'C : w' ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu'C ⊢
        rw [← hu'C]
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadjP).symm
      exact ⟨w', hw'C, rfl⟩
    have hCne : Nonempty C := by
      obtain ⟨u', hu'⟩ := C.nonempty_supp
      exact ⟨⟨u', hu'⟩⟩
    have hSconn : (G.induce S).Connected := by
      let f : C.toSimpleGraph →g G.induce S :=
        { toFun := fun u => ⟨u.val.val, ⟨u.val, u.property, rfl⟩⟩
          map_rel' := fun h => h }
      have hsurj : Function.Surjective f := by
        rintro ⟨v, ⟨u', hu'C, rfl⟩⟩
        exact ⟨⟨u', hu'C⟩, rfl⟩
      refine SimpleGraph.Connected.mk ?_
      intro a b
      obtain ⟨a0, rfl⟩ := hsurj a
      obtain ⟨b0, rfl⟩ := hsurj b
      exact SimpleGraph.Reachable.map f (C.connected_toSimpleGraph a0 b0)
    have hMax : Maximal (fun s : Set V => (G.induce s).Connected) S := by
      refine ⟨hSconn, ?_⟩
      intro T hTconn hST
      intro t htT
      obtain ⟨⟨u0, hu0C⟩⟩ := hCne
      have hs0 : u0.val ∈ S := ⟨u0, hu0C, rfl⟩
      have hs0T : u0.val ∈ T := hST hs0
      have hwalk : ∀ {a b : T}, (G.induce T).Walk a b → a.val ∈ S → b.val ∈ S := by
        intro a b p haS
        induction p with
        | nil => exact haS
        | cons h _ ih => exact ih (hclosed _ _ haS h)
      exact hwalk (hTconn ⟨u0.val, hs0T⟩ ⟨t, htT⟩).some hs0
    refine ⟨hMax, ?_⟩
    -- Now prove componentLambdaMax (G.induce P) C α = lam0
    unfold Audit.A9073.componentLambdaMax
    let _ : Fintype C := Fintype.ofFinite C
    let _ : DecidableEq C := Classical.decEq C
    let _ : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    let MC : Matrix C C ℝ := Audit.A9073.aMatrix C.toSimpleGraph α
    have hdeg_eq : ∀ u : C, C.toSimpleGraph.degree u = G.degree u.val.val := by
      intro u
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_bij (fun w _ => w.val.val) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw
      · intro w1 _ w2 _ h
        exact Subtype.ext (Subtype.ext h)
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        have hvS : v ∈ S := hclosed u.val.val v ⟨u.val, u.property, rfl⟩ hv
        rcases hvS with ⟨v', hv'C, rfl⟩
        refine ⟨⟨v', hv'C⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hv
    have hmul_restrict : ∀ (f : V → ℝ) (u : C),
        (MC.mulVec (fun w : C => f w.val.val)) u = (M.mulVec f) u.val.val := by
      intro f u
      unfold MC M Audit.A9073.aMatrix
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hdeg_eq u]
      congr 1
      congr 1
      have hsum_eq :
          ∑ w : C, SimpleGraph.adjMatrix ℝ C.toSimpleGraph u w * f w.val.val =
            ∑ v : V, SimpleGraph.adjMatrix ℝ G u.val.val v * f v := by
        have h1 :
            ∑ w : C, SimpleGraph.adjMatrix ℝ C.toSimpleGraph u w * f w.val.val =
              ∑ w ∈ C.toSimpleGraph.neighborFinset u, f w.val.val := by
          simp_rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext w
          simp [SimpleGraph.mem_neighborFinset]
        have h2 :
            ∑ v : V, SimpleGraph.adjMatrix ℝ G u.val.val v * f v =
              ∑ v ∈ G.neighborFinset u.val.val, f v := by
          simp_rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp [SimpleGraph.mem_neighborFinset]
        rw [h1, h2]
        refine Finset.sum_bij (fun w _ => w.val.val) ?_ ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
        · intro w1 _ w2 _ h
          exact Subtype.ext (Subtype.ext h)
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          have hvS : v ∈ S := hclosed u.val.val v ⟨u.val, u.property, rfl⟩ hv
          rcases hvS with ⟨v', hv'C, rfl⟩
          exact ⟨⟨v', hv'C⟩, by rwa [SimpleGraph.mem_neighborFinset], rfl⟩
        · intro w _; rfl
      exact hsum_eq
    have hlam0_mem : lam0 ∈ Audit.A9073.eigenSet MC := by
      let xC : C → ℝ := fun w => x w.val.val
      refine ⟨xC, ?_, ?_⟩
      · obtain ⟨u0⟩ := hCne
        intro h0
        have hzero : x u0.val.val = 0 := congr_fun h0 u0
        have hpos : 0 < x u0.val.val := u0.val.property
        linarith
      · funext u
        rw [hmul_restrict x u]
        have := congr_fun hx.2.2 u.val.val
        simpa [xC] using this
    have hVne : Nonempty V := by
      obtain ⟨u0⟩ := hCne
      exact ⟨u0.val.val⟩
    have hbdd_M : ∀ μ ∈ Audit.A9073.eigenSet M, μ ≤ lam0 := by
      intro μ hμ
      change μ ≤ Audit.A9073.lambdaMax M
      rw [lambdaMax_eq_eig0 hM]
      rcases hμ with ⟨z, hzne, hzeq⟩
      have hdot : dotProduct z (M.mulVec z) = μ * dotProduct z z := by
        rw [hzeq, dotProduct_smul, smul_eq_mul]
      exact le_of_mul_le_mul_right (hdot ▸ quad_le_eig0 hM z) (dotProduct_pos_of_ne_zero hzne)
    have hsub_eig : Audit.A9073.eigenSet MC ⊆ Audit.A9073.eigenSet M := by
      rintro μ ⟨y, hyne, hyeq⟩
      classical
      let yext : V → ℝ := fun v =>
        if h : ∃ u : C, u.val.val = v then y h.choose else 0
      have hyext_on : ∀ u : C, yext u.val.val = y u := by
        intro u
        have hex : ∃ w : C, w.val.val = u.val.val := ⟨u, rfl⟩
        simp only [yext, dif_pos hex]
        congr 1
        exact Subtype.ext (Subtype.ext hex.choose_spec)
      have hyext_off : ∀ v : V, v ∉ S → yext v = 0 := by
        intro v hv
        have hnex : ¬ ∃ u : C, u.val.val = v := by
          rintro ⟨u, rfl⟩
          exact hv ⟨u.val, u.property, rfl⟩
        exact dif_neg hnex
      refine ⟨yext, ?_, ?_⟩
      · obtain ⟨u0, hu0⟩ := Function.ne_iff.mp hyne
        intro h0
        have := congr_fun h0 u0.val.val
        rw [hyext_on u0] at this
        exact hu0 this
      · funext v
        by_cases hv : v ∈ S
        · rcases hv with ⟨v', hv'C, rfl⟩
          let u : C := ⟨v', hv'C⟩
          have h1 : (M.mulVec yext) u.val.val = (MC.mulVec (fun w : C => yext w.val.val)) u :=
            (hmul_restrict yext u).symm
          have hfun : (fun w : C => yext w.val.val) = y := funext hyext_on
          rw [h1, hfun, hyeq]
          change (μ • y) u = (μ • yext) u.val.val
          simp only [Pi.smul_apply, smul_eq_mul, hyext_on u]
        · rw [Pi.smul_apply, smul_eq_mul, hyext_off v hv, mul_zero]
          unfold M Audit.A9073.aMatrix
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            SimpleGraph.degMatrix, Matrix.diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hyext_off v hv, mul_zero]
          have hsum0 : ∑ w : V, SimpleGraph.adjMatrix ℝ G v w * yext w = 0 := by
            refine Finset.sum_eq_zero ?_
            intro w _
            by_cases hw : w ∈ S
            · have hnotadj : ¬ G.Adj v w := fun hadj => hv (hclosed w v hw hadj.symm)
              simp [SimpleGraph.adjMatrix_apply, hnotadj]
            · simp [hyext_off w hw]
          rw [hsum0]
          ring
    unfold Audit.A9073.lambdaMax
    exact le_antisymm
      (csSup_le ⟨lam0, hlam0_mem⟩ (fun μ hμ => hbdd_M μ (hsub_eig hμ)))
      (le_csSup ⟨lam0, fun μ hμ => hbdd_M μ (hsub_eig hμ)⟩ hlam0_mem)
  -- Part (c)
  have hPartC : G.Connected →
      ∀ μ : ℝ, ∀ y : V → ℝ, Audit.A9073.HasNonnegEigen M μ y → μ = lam0 := by
    intro hconn μ y hy
    have hxpos : ∀ v : V, 0 < x v := (hPartA hconn).1
    have hsymm : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM
    have hcomm : dotProduct (M.mulVec x) y = dotProduct x (M.mulVec y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
    rw [hx.2.2, hy.2.2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcomm
    obtain ⟨v0, hv0ne⟩ := Function.ne_iff.mp hy.1
    have hv0pos : 0 < y v0 := lt_of_le_of_ne (hy.2.1 v0) (Ne.symm hv0ne)
    have hxy_pos : 0 < dotProduct x y := by
      have hnn : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ x v * y v := fun v _ =>
        mul_nonneg (le_of_lt (hxpos v)) (hy.2.1 v)
      exact lt_of_lt_of_le (mul_pos (hxpos v0) hv0pos)
        (Finset.single_le_sum hnn (Finset.mem_univ v0))
    exact (mul_right_cancel₀ (ne_of_gt hxy_pos) hcomm).symm
  -- Part (d)
  have hPartD : G.Connected →
      ∀ H : G.Subgraph, H ≠ ⊤ → H.verts.Nonempty →
        Audit.A9073.subgraphLambdaMax G H α < lam0 := by
    intro hconn H hHtop hHne
    unfold Audit.A9073.subgraphLambdaMax
    let _ : Fintype H.verts := Fintype.ofFinite H.verts
    let _ : DecidableEq H.verts := Classical.decEq H.verts
    let _ : DecidableRel H.coe.Adj := Classical.decRel _
    haveI : Nonempty H.verts := hHne.to_subtype
    haveI : Nonempty V := hconn.nonempty
    let MH : Matrix H.verts H.verts ℝ := Audit.A9073.aMatrix H.coe α
    let hMH : MH.IsHermitian := Audit.A9073.aMatrix_isHermitian H.coe α
    let μ : ℝ := Audit.A9073.lambdaMax MH
    obtain ⟨y, hyne, hyeq⟩ := exists_eigenvector_lambdaMax hMH
    let z : H.verts → ℝ := fun v => |y v|
    have hzne : z ≠ 0 := by
      obtain ⟨v0, hv0⟩ := Function.ne_iff.mp hyne
      intro hz0
      have := congr_fun hz0 v0
      exact hv0 (abs_eq_zero.mp this)
    have hznn : ∀ v : H.verts, 0 ≤ z v := fun v => abs_nonneg _
    have hzz_eq : dotProduct z z = dotProduct y y := by
      simp only [dotProduct, z]
      refine Finset.sum_congr rfl ?_
      intro v _
      exact abs_mul_abs_self (y v)
    have hμ_le_z : μ * dotProduct z z ≤ dotProduct z (MH.mulVec z) := by
      have hy_quad : μ * dotProduct z z = dotProduct y (MH.mulVec y) := by
        rw [hzz_eq, hyeq, dotProduct_smul, smul_eq_mul]
      rw [hy_quad]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro u _
      refine Finset.sum_le_sum ?_
      intro v _
      have hMH_nn : 0 ≤ MH u v := aMatrix_nonneg H.coe hα0 (le_of_lt hα1) u v
      have habs : y u * (MH u v * y v) ≤ |y u| * (MH u v * |y v|) := by
        have h1 : y u * y v ≤ |y u| * |y v| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : MH u v * (y u * y v) ≤ MH u v * (|y u| * |y v|) :=
          mul_le_mul_of_nonneg_left h1 hMH_nn
        linarith
      simpa [z] using habs
    classical
    let zext : V → ℝ := fun v => if hv : v ∈ H.verts then z ⟨v, hv⟩ else 0
    have hzext_ne : zext ≠ 0 := by
      obtain ⟨v0, hv0⟩ := Function.ne_iff.mp hzne
      intro h0
      have := congr_fun h0 v0.val
      simp [zext, dif_pos v0.property] at this
      exact hv0 this
    have hzext_nn : ∀ v : V, 0 ≤ zext v := by
      intro v
      by_cases hv : v ∈ H.verts
      · simp [zext, dif_pos hv, hznn]
      · simp [zext, dif_neg hv]
    have hzzext : dotProduct zext zext = dotProduct z z := by
      simp only [dotProduct]
      have h1 : ∑ v : V, zext v * zext v = ∑ v ∈ Finset.univ.filter (· ∈ H.verts), zext v * zext v := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro v _ hnv
        have hv : v ∉ H.verts := by simpa using hnv
        simp [zext, dif_neg hv]
      rw [h1]
      refine Finset.sum_bij (fun (v : V) (hv : v ∈ Finset.univ.filter (· ∈ H.verts)) =>
          (⟨v, (Finset.mem_filter.mp hv).2⟩ : H.verts)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v1 _ v2 _ h; exact congrArg Subtype.val h
      · intro u _; exact ⟨u.val, by simp [u.property], rfl⟩
      · intro v hv
        have hvH : v ∈ H.verts := (Finset.mem_filter.mp hv).2
        simp [zext, dif_pos hvH]
    have hdeg_sub : ∀ u : H.verts, H.coe.degree u ≤ G.degree u.val := by
      intro u
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
        exact H.adj_sub hw
      · intro w1 _ w2 _ h; exact Subtype.ext h
    have hquad_H : dotProduct z (MH.mulVec z) =
        α * ∑ u : H.verts, (H.coe.degree u : ℝ) * z u ^ 2 +
        (1 - α) * ∑ u : H.verts, ∑ v : H.verts,
          SimpleGraph.adjMatrix ℝ H.coe u v * (z u * z v) := by
      unfold MH Audit.A9073.aMatrix
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      · congr 1
        simp [dotProduct, Matrix.mulVec, SimpleGraph.degMatrix, Matrix.diagonal]
        refine Finset.sum_congr rfl ?_
        intro u _; ring
      · congr 1
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
    have hquad_G : dotProduct zext (M.mulVec zext) =
        α * ∑ u : V, (G.degree u : ℝ) * zext u ^ 2 +
        (1 - α) * ∑ u : V, ∑ v : V,
          SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v) := by
      unfold M Audit.A9073.aMatrix
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      · congr 1
        simp [dotProduct, Matrix.mulVec, SimpleGraph.degMatrix, Matrix.diagonal]
        refine Finset.sum_congr rfl ?_
        intro u _; ring
      · congr 1
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
    have hdeg_sum_le :
        ∑ u : H.verts, (H.coe.degree u : ℝ) * z u ^ 2 ≤
          ∑ u : V, (G.degree u : ℝ) * zext u ^ 2 := by
      have hsub_sum : ∑ u : V, (G.degree u : ℝ) * zext u ^ 2 =
          ∑ u : H.verts, (G.degree u.val : ℝ) * z u ^ 2 := by
        have h1 : ∑ u : V, (G.degree u : ℝ) * zext u ^ 2 =
            ∑ u ∈ Finset.univ.filter (· ∈ H.verts), (G.degree u : ℝ) * zext u ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro u _ hnu
          have hu : u ∉ H.verts := by simpa using hnu
          simp [zext, dif_neg hu]
        rw [h1]
        refine Finset.sum_bij (fun (u : V) (hu : u ∈ Finset.univ.filter (· ∈ H.verts)) =>
            (⟨u, (Finset.mem_filter.mp hu).2⟩ : H.verts)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u1 _ u2 _ h; exact congrArg Subtype.val h
        · intro u _; exact ⟨u.val, by simp [u.property], rfl⟩
        · intro u hu
          have huH : u ∈ H.verts := (Finset.mem_filter.mp hu).2
          simp [zext, dif_pos huH]
      rw [hsub_sum]
      refine Finset.sum_le_sum ?_
      intro u _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg_sub u)) (sq_nonneg _)
    have hadj_sum_rewrite :
        ∑ u : V, ∑ v : V, SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v) =
          ∑ u : H.verts, ∑ v : H.verts, SimpleGraph.adjMatrix ℝ G u.val v.val * (z u * z v) := by
      have houter : ∀ f : V → ℝ, (∀ u, u ∉ H.verts → f u = 0) →
          ∑ u : V, f u = ∑ u : H.verts, f u.val := by
        intro f hf
        have h1 : ∑ u : V, f u = ∑ u ∈ Finset.univ.filter (· ∈ H.verts), f u := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro u _ hnu
          exact hf u (by simpa using hnu)
        rw [h1]
        refine Finset.sum_bij (fun (u : V) (hu : u ∈ Finset.univ.filter (· ∈ H.verts)) =>
            (⟨u, (Finset.mem_filter.mp hu).2⟩ : H.verts)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u1 _ u2 _ h; exact congrArg Subtype.val h
        · intro u _; exact ⟨u.val, by simp [u.property], rfl⟩
        · intro u _; rfl
      rw [houter (fun u => ∑ v : V, SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v)) (by
        intro u hu
        simp [zext, dif_neg hu])]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [houter (fun v => SimpleGraph.adjMatrix ℝ G u.val v * (zext u.val * zext v)) (by
        intro v hv
        simp [zext, dif_neg hv])]
      refine Finset.sum_congr rfl ?_
      intro v _
      simp [zext, dif_pos u.property, dif_pos v.property]
    have hadj_sum_le :
        ∑ u : H.verts, ∑ v : H.verts, SimpleGraph.adjMatrix ℝ H.coe u v * (z u * z v) ≤
          ∑ u : V, ∑ v : V, SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v) := by
      rw [hadj_sum_rewrite]
      refine Finset.sum_le_sum ?_
      intro u _
      refine Finset.sum_le_sum ?_
      intro v _
      have ha : SimpleGraph.adjMatrix ℝ H.coe u v ≤ SimpleGraph.adjMatrix ℝ G u.val v.val := by
        simp only [SimpleGraph.adjMatrix_apply]
        by_cases hH : H.coe.Adj u v
        · rw [if_pos hH, if_pos (H.adj_sub hH)]
        · rw [if_neg hH]; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right ha (mul_nonneg (hznn u) (hznn v))
    have hquad_le : dotProduct z (MH.mulVec z) ≤ dotProduct zext (M.mulVec zext) := by
      rw [hquad_H, hquad_G]
      have h1 : α * ∑ u : H.verts, (H.coe.degree u : ℝ) * z u ^ 2 ≤
          α * ∑ u : V, (G.degree u : ℝ) * zext u ^ 2 :=
        mul_le_mul_of_nonneg_left hdeg_sum_le hα0
      have h2 : (1 - α) * ∑ u : H.verts, ∑ v : H.verts,
            SimpleGraph.adjMatrix ℝ H.coe u v * (z u * z v) ≤
          (1 - α) * ∑ u : V, ∑ v : V,
            SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v) :=
        mul_le_mul_of_nonneg_left hadj_sum_le (by linarith)
      linarith
    have hqG_le : dotProduct zext (M.mulVec zext) ≤ lam0 * dotProduct zext zext := by
      change dotProduct zext (M.mulVec zext) ≤ Audit.A9073.lambdaMax M * dotProduct zext zext
      rw [lambdaMax_eq_eig0 hM]
      exact quad_le_eig0 hM zext
    have hzz_pos : 0 < dotProduct zext zext := dotProduct_pos_of_ne_zero hzext_ne
    have hμ_le : μ ≤ lam0 := by
      have hchain : μ * dotProduct zext zext ≤ lam0 * dotProduct zext zext := by
        calc μ * dotProduct zext zext = μ * dotProduct z z := by rw [hzzext]
          _ ≤ dotProduct z (MH.mulVec z) := hμ_le_z
          _ ≤ dotProduct zext (M.mulVec zext) := hquad_le
          _ ≤ lam0 * dotProduct zext zext := hqG_le
      exact le_of_mul_le_mul_right hchain hzz_pos
    apply lt_of_le_of_ne hμ_le
    intro hμ_eq
    have hq_eq : dotProduct zext (M.mulVec zext) = lam0 * dotProduct zext zext := by
      have h1 : lam0 * dotProduct zext zext ≤ dotProduct zext (M.mulVec zext) := by
        rw [← hμ_eq, hzzext]
        exact hμ_le_z.trans hquad_le
      exact le_antisymm hqG_le h1
    have hquad_eq : dotProduct z (MH.mulVec z) = dotProduct zext (M.mulVec zext) := by
      have h1 : lam0 * dotProduct zext zext ≤ dotProduct z (MH.mulVec z) := by
        rw [← hμ_eq, hzzext]
        exact hμ_le_z
      linarith [hquad_le, hq_eq]
    have hzext_eig : M.mulVec zext = lam0 • zext :=
      mulVec_eq_of_quad_eq_lambdaMax hM hq_eq
    have hzext_pos : ∀ v : V, 0 < zext v :=
      pos_of_connected G hα0 hα1 hconn ⟨hzext_ne, hzext_nn, hzext_eig⟩
    have hHverts : H.verts = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      by_contra hv
      have h0 : zext v = 0 := by simp [zext, dif_neg hv]
      linarith [hzext_pos v]
    have hex_miss : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
      by_contra hnone
      push_neg at hnone
      apply hHtop
      refine SimpleGraph.Subgraph.ext hHverts ?_
      funext u v
      apply propext
      constructor
      · intro h; exact H.adj_sub h
      · intro h; exact hnone u v h
    obtain ⟨u0, v0, hGadj, hnotHadj⟩ := hex_miss
    have hu0H : u0 ∈ H.verts := hHverts ▸ Set.mem_univ u0
    have hv0H : v0 ∈ H.verts := hHverts ▸ Set.mem_univ v0
    let u0' : H.verts := ⟨u0, hu0H⟩
    let v0' : H.verts := ⟨v0, hv0H⟩
    have hzu0_pos : 0 < z u0' := by
      have := hzext_pos u0
      simpa [zext, dif_pos hu0H] using this
    have hzv0_pos : 0 < z v0' := by
      have := hzext_pos v0
      simpa [zext, dif_pos hv0H] using this
    have hadj_strict :
        ∑ u : H.verts, ∑ v : H.verts, SimpleGraph.adjMatrix ℝ H.coe u v * (z u * z v) <
          ∑ u : V, ∑ v : V, SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v) := by
      rw [hadj_sum_rewrite]
      refine Finset.sum_lt_sum ?_ ?_
      · intro u _
        refine Finset.sum_le_sum ?_
        intro v _
        have ha : SimpleGraph.adjMatrix ℝ H.coe u v ≤ SimpleGraph.adjMatrix ℝ G u.val v.val := by
          simp only [SimpleGraph.adjMatrix_apply]
          by_cases hH : H.coe.Adj u v
          · rw [if_pos hH, if_pos (H.adj_sub hH)]
          · rw [if_neg hH]; split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right ha (mul_nonneg (hznn u) (hznn v))
      · refine ⟨u0', Finset.mem_univ u0', ?_⟩
        refine Finset.sum_lt_sum ?_ ?_
        · intro v _
          have ha : SimpleGraph.adjMatrix ℝ H.coe u0' v ≤ SimpleGraph.adjMatrix ℝ G u0'.val v.val := by
            simp only [SimpleGraph.adjMatrix_apply]
            by_cases hH : H.coe.Adj u0' v
            · rw [if_pos hH, if_pos (H.adj_sub hH)]
            · rw [if_neg hH]; split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_right ha (mul_nonneg (hznn u0') (hznn v))
        · refine ⟨v0', Finset.mem_univ v0', ?_⟩
          have h0 : SimpleGraph.adjMatrix ℝ H.coe u0' v0' = 0 := by
            rw [SimpleGraph.adjMatrix_apply]
            exact if_neg (show ¬ H.coe.Adj u0' v0' from hnotHadj)
          have h1 : SimpleGraph.adjMatrix ℝ G u0'.val v0'.val = 1 := by
            rw [SimpleGraph.adjMatrix_apply]
            exact if_pos hGadj
          rw [h0, h1, zero_mul, one_mul]
          exact mul_pos hzu0_pos hzv0_pos
    have hquad_strict : dotProduct z (MH.mulVec z) < dotProduct zext (M.mulVec zext) := by
      rw [hquad_H, hquad_G]
      have h1 : α * ∑ u : H.verts, (H.coe.degree u : ℝ) * z u ^ 2 ≤
          α * ∑ u : V, (G.degree u : ℝ) * zext u ^ 2 :=
        mul_le_mul_of_nonneg_left hdeg_sum_le hα0
      have h2 : (1 - α) * ∑ u : H.verts, ∑ v : H.verts,
            SimpleGraph.adjMatrix ℝ H.coe u v * (z u * z v) <
          (1 - α) * ∑ u : V, ∑ v : V,
            SimpleGraph.adjMatrix ℝ G u v * (zext u * zext v) :=
        mul_lt_mul_of_pos_left hadj_strict (by linarith)
      linarith
    linarith [hquad_eq, hquad_strict]
  exact ⟨hPartA, hPartB, hPartC, hPartD⟩

end Sub.S10649
