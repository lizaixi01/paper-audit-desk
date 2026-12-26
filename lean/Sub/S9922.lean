import Mathlib
import Audit.A7690

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9922

noncomputable def aux675Quad {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, M.mulVec x i * x i

def aux675Unit {V : Type*} [Fintype V] (x : V → ℝ) : Prop := ∑ i, (x i) ^ 2 = 1

noncomputable def aux675Dot {V : Type*} [Fintype V] (u v : V → ℝ) : ℝ :=
  ∑ j, u j * v j

noncomputable def aux675Coeff {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) : ℝ :=
  aux675Dot (hM.eigenvectorBasis i).ofLp x

theorem aux675_dot_basis_basis {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i j : V) :
    aux675Dot (hM.eigenvectorBasis i).ofLp (hM.eigenvectorBasis j).ofLp =
      if i = j then 1 else 0 := by
  have h1 : @inner ℝ _ _ (hM.eigenvectorBasis i) (hM.eigenvectorBasis j) =
      if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simp only [star_trivial] at h1
  unfold aux675Dot
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aux675_coeff_eq_repr {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) :
    aux675Coeff M hM x i =
      (hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i := by
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  unfold aux675Coeff aux675Dot
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem aux675_x_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    x = ∑ i, aux675Coeff M hM x i • (hM.eigenvectorBasis i).ofLp := by
  have h := hM.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)
  funext j
  have hj := congrArg (fun y : EuclideanSpace ℝ V => y.ofLp j) h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hj
  rw [← hj]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [aux675_coeff_eq_repr]

theorem aux675_mulVec_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    Matrix.mulVec M x =
      ∑ i, (hM.eigenvalues i * aux675Coeff M hM x i) •
        (hM.eigenvectorBasis i).ofLp := by
  conv_lhs => rw [aux675_x_eq_sum M hM x]
  rw [← Matrix.mulVecLin_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.mulVecLin_apply]
  have hbasis := hM.mulVec_eigenvectorBasis i
  rw [hbasis, smul_smul, mul_comm (aux675Coeff M hM x i) (hM.eigenvalues i)]

theorem aux675_dot_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (c : V → ℝ) (w : V → V → ℝ) :
    aux675Dot u (∑ i, c i • w i) = ∑ i, c i * aux675Dot u (w i) := by
  unfold aux675Dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux675_eigenSet_eq_range {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    Audit.A7690.eigenSet M = Set.range hM.eigenvalues := by
  ext mu
  constructor
  · rintro ⟨x, hx, hMx⟩
    have hcoeff : ∃ i, aux675Coeff M hM x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hx
      rw [aux675_x_eq_sum M hM x]
      simp [hcon]
    obtain ⟨i, hi⟩ := hcoeff
    refine ⟨i, ?_⟩
    have hdot : aux675Dot (hM.eigenvectorBasis i).ofLp (Matrix.mulVec M x) =
        hM.eigenvalues i * aux675Coeff M hM x i := by
      rw [aux675_mulVec_eq_sum M hM x, aux675_dot_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [aux675_dot_basis_basis]
        simp
      · intro k _ hk
        rw [aux675_dot_basis_basis M hM i k]
        simp [show ¬ i = k from fun h => hk h.symm]
      · simp
    rw [hMx] at hdot
    have hdot2 : aux675Dot (hM.eigenvectorBasis i).ofLp (mu • x) =
        mu * aux675Coeff M hM x i := by
      simp only [aux675Dot, aux675Coeff, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdot2] at hdot
    have : (hM.eigenvalues i - mu) * aux675Coeff M hM x i = 0 := by
      linarith [hdot]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hi
  · rintro ⟨i, rfl⟩
    refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, hM.mulVec_eigenvectorBasis i⟩
    intro hzero
    have h1 := aux675_dot_basis_basis M hM i i
    rw [hzero] at h1
    simp [aux675Dot] at h1

theorem aux675_lambdaMax_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    Audit.A7690.lambdaMax M =
      Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := by
  unfold Audit.A7690.lambdaMax
  rw [aux675_eigenSet_eq_range M hM]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues
    Finset.univ_nonempty
  have hgreat : IsGreatest (Set.range hM.eigenvalues)
      (Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues) := by
    constructor
    · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues
        Finset.univ_nonempty
      refine ⟨j, ?_⟩
      apply le_antisymm
      · exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ j)
      · exact Finset.sup'_le Finset.univ_nonempty hM.eigenvalues fun k _ => hj k (Finset.mem_univ k)
    · rintro _ ⟨j, rfl⟩
      exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ j)
  exact hgreat.csSup_eq


theorem aux675_basis_unit {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    aux675Unit (hM.eigenvectorBasis i).ofLp := by
  unfold aux675Unit
  have h := aux675_dot_basis_basis M hM i i
  simp only [eq_self_iff_true, if_true] at h
  unfold aux675Dot at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux675_basis_quad {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    aux675Quad M (hM.eigenvectorBasis i).ofLp =
      hM.eigenvalues i := by
  have hunit : ∑ j, (hM.eigenvectorBasis i).ofLp j ^ 2 = 1 :=
    aux675_basis_unit M hM i
  unfold aux675Quad
  rw [hM.mulVec_eigenvectorBasis i]
  calc (∑ j, (hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp) j *
        (hM.eigenvectorBasis i).ofLp j)
      = hM.eigenvalues i * (∑ j, (hM.eigenvectorBasis i).ofLp j ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Pi.smul_apply, smul_eq_mul]
        ring
    _ = hM.eigenvalues i := by rw [hunit, mul_one]


theorem aux675_exists_maximizer {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    ∃ x : V → ℝ, aux675Unit x ∧
      aux675Quad M x = Audit.A7690.lambdaMax M := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues
    Finset.univ_nonempty
  refine ⟨(hM.eigenvectorBasis i).ofLp, aux675_basis_unit M hM i, ?_⟩
  rw [aux675_basis_quad M hM i, aux675_lambdaMax_eq M hM]
  apply le_antisymm
  · exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (Finset.mem_univ k)


theorem aux675_aMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) (i : V) :
    Matrix.mulVec (Audit.A7690.aMatrix G alpha) x i =
      alpha * (G.degree i : ℝ) * x i +
        (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x j) := by
  simp only [Audit.A7690.aMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdeg : Matrix.mulVec (G.degMatrix ℝ) x i = (G.degree i : ℝ) * x i := by
    unfold SimpleGraph.degMatrix
    rw [Matrix.mulVec_diagonal]
  have hadj : Matrix.mulVec (G.adjMatrix ℝ) x i =
      ∑ j, (G.adjMatrix ℝ) i j * x j := rfl
  rw [hdeg, hadj]
  ring

theorem aux675_quad_aMatrix_expand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    aux675Quad (Audit.A7690.aMatrix G alpha) x =
      alpha * (∑ i, (G.degree i : ℝ) * x i ^ 2) +
        (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * x i * x j) := by
  unfold aux675Quad
  rw [Finset.sum_congr rfl (fun i _ => by rw [aux675_aMatrix_apply G alpha x i])]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hS : ((1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x j)) * x i =
      (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x i * x j) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [add_mul, hS]
  congr 1
  ring

theorem aux675_adjMatrix_sum_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (∑ j, (G.adjMatrix ℝ) i j * x j) =
      ∑ j ∈ G.neighborFinset i, x j := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [SimpleGraph.adjMatrix, h]
  · simp [SimpleGraph.adjMatrix, h]


theorem aux675_adjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ (G.adjMatrix ℝ) i j := by
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix, h]

theorem aux675_adjMatrix_apply_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (h : G.Adj i j) :
    (G.adjMatrix ℝ) i j = 1 := by
  simp [SimpleGraph.adjMatrix, h]

theorem aux675_sum_adjMatrix_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (∑ j, (G.adjMatrix ℝ) i j) = (G.degree i : ℝ) := by
  have h := aux675_adjMatrix_sum_apply G (fun _ => (1 : ℝ)) i
  simp only [mul_one] at h
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]


theorem aux675_psd {a d b mu U Uu : ℝ} (ha : a ≤ mu) (hd : d ≤ mu)
    (hprod : (mu - a) * (mu - d) = b ^ 2) :
    a * U ^ 2 + d * Uu ^ 2 + 2 * b * U * Uu ≤ mu * (U ^ 2 + Uu ^ 2) := by
  rcases eq_or_lt_of_le ha with h | h
  · have hb : b = 0 := by
      have : b ^ 2 = 0 := by rw [← hprod, ← h]; ring
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this
    rw [h, hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg Uu)]
  · have hpos : 0 < mu - a := sub_pos.mpr h
    have key : (mu - a) * (a * U ^ 2 + d * Uu ^ 2 + 2 * b * U * Uu)
        ≤ (mu - a) * (mu * (U ^ 2 + Uu ^ 2)) := by
      nlinarith [sq_nonneg ((mu - a) * U - b * Uu), hprod]
    exact le_of_mul_le_mul_left key hpos

theorem aux675_quad_adj_le_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (x : V → ℝ) :
    (∑ v, ∑ u, (G.adjMatrix ℝ) v u * x v * x u) ≤ (r : ℝ) * ∑ v, x v ^ 2 := by
  have hrow : ∀ v : V, (∑ u, (G.adjMatrix ℝ) v u) = (r : ℝ) := by
    intro v
    rw [aux675_sum_adjMatrix_row G v, hG.degree_eq v]
  have hsymm : ∀ v u : V, (G.adjMatrix ℝ) v u = (G.adjMatrix ℝ) u v := by
    intro v u
    by_cases h : G.Adj v u
    · rw [aux675_adjMatrix_apply_adj G h,
        aux675_adjMatrix_apply_adj G (G.adj_symm h)]
    · have h' : ¬ G.Adj u v := fun hh => h (G.adj_symm hh)
      simp [SimpleGraph.adjMatrix, h, h']
  have h1 : (∑ v, ∑ u, (G.adjMatrix ℝ) v u * x v ^ 2)
      = (r : ℝ) * ∑ v, x v ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, hrow v]
  have h2 : (∑ v, ∑ u, (G.adjMatrix ℝ) v u * x u ^ 2)
      = (r : ℝ) * ∑ v, x v ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : (∑ v, (G.adjMatrix ℝ) v u * x u ^ 2)
        = (∑ v, (G.adjMatrix ℝ) u v) * x u ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsymm v u]
    rw [this, hrow u]
  calc (∑ v, ∑ u, (G.adjMatrix ℝ) v u * x v * x u)
      ≤ ∑ v, ∑ u, (G.adjMatrix ℝ) v u * (x v ^ 2 + x u ^ 2) / 2 := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
        have hnn := aux675_adjMatrix_nonneg G v u
        have hle : x v * x u ≤ (x v ^ 2 + x u ^ 2) / 2 := by
          nlinarith [sq_nonneg (x v - x u)]
        calc (G.adjMatrix ℝ) v u * x v * x u
            = (G.adjMatrix ℝ) v u * (x v * x u) := by ring
          _ ≤ (G.adjMatrix ℝ) v u * ((x v ^ 2 + x u ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hle hnn
          _ = (G.adjMatrix ℝ) v u * (x v ^ 2 + x u ^ 2) / 2 := by ring
    _ = (r : ℝ) * ∑ v, x v ^ 2 := by
        simp only [← Finset.sum_div]
        have hexp : (∑ v, ∑ u, (G.adjMatrix ℝ) v u * (x v ^ 2 + x u ^ 2))
            = (∑ v, ∑ u, (G.adjMatrix ℝ) v u * x v ^ 2)
              + ∑ v, ∑ u, (G.adjMatrix ℝ) v u * x u ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
        rw [hexp, h1, h2]
        ring

theorem aux675_join_adj_inl_inl {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v u : V) :
    (G.sum H ⊔ completeBipartiteGraph V W).Adj (Sum.inl v) (Sum.inl u)
      ↔ G.Adj v u := by
  simp [SimpleGraph.sum_adj, completeBipartiteGraph_adj]

theorem aux675_join_adj_inr_inr {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v u : W) :
    (G.sum H ⊔ completeBipartiteGraph V W).Adj (Sum.inr v) (Sum.inr u)
      ↔ H.Adj v u := by
  simp [SimpleGraph.sum_adj, completeBipartiteGraph_adj]

theorem aux675_join_adj_inl_inr {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (u : W) :
    (G.sum H ⊔ completeBipartiteGraph V W).Adj (Sum.inl v) (Sum.inr u) := by
  simp [SimpleGraph.sum_adj, completeBipartiteGraph_adj]

theorem aux675_join_adj_inr_inl {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : W) (u : V) :
    (G.sum H ⊔ completeBipartiteGraph V W).Adj (Sum.inr v) (Sum.inl u) := by
  simp [SimpleGraph.sum_adj, completeBipartiteGraph_adj]

theorem aux675_join_adjMatrix_inl_inl {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.sum H ⊔ completeBipartiteGraph V W).Adj] (v u : V) :
    ((G.sum H ⊔ completeBipartiteGraph V W).adjMatrix ℝ) (Sum.inl v) (Sum.inl u)
      = (G.adjMatrix ℝ) v u := by
  by_cases h : G.Adj v u
  · rw [aux675_adjMatrix_apply_adj _ ((aux675_join_adj_inl_inl G H v u).mpr h),
      aux675_adjMatrix_apply_adj G h]
  · have h' : ¬ (G.sum H ⊔ completeBipartiteGraph V W).Adj
        (Sum.inl v) (Sum.inl u) :=
      fun hh => h ((aux675_join_adj_inl_inl G H v u).mp hh)
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp [h, h']

theorem aux675_join_adjMatrix_inr_inr {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.sum H ⊔ completeBipartiteGraph V W).Adj] (v u : W) :
    ((G.sum H ⊔ completeBipartiteGraph V W).adjMatrix ℝ) (Sum.inr v) (Sum.inr u)
      = (H.adjMatrix ℝ) v u := by
  by_cases h : H.Adj v u
  · rw [aux675_adjMatrix_apply_adj _ ((aux675_join_adj_inr_inr G H v u).mpr h),
      aux675_adjMatrix_apply_adj H h]
  · have h' : ¬ (G.sum H ⊔ completeBipartiteGraph V W).Adj
        (Sum.inr v) (Sum.inr u) :=
      fun hh => h ((aux675_join_adj_inr_inr G H v u).mp hh)
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp [h, h']

theorem aux675_join_degree_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.sum H ⊔ completeBipartiteGraph V W).Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (v : V) :
    ((G.sum H ⊔ completeBipartiteGraph V W).degree (Sum.inl v) : ℝ)
      = (r : ℝ) + Fintype.card W := by
  rw [SimpleGraph.degree_eq_sum_if_adj, Fintype.sum_sum_type]
  have h1 : (∑ u : V, if (G.sum H ⊔ completeBipartiteGraph V W).Adj
        (Sum.inl v) (Sum.inl u) then (1 : ℝ) else 0) = (r : ℝ) := by
    have hdeg : (G.degree v : ℝ) = ∑ u : V, if G.Adj v u then (1 : ℝ) else 0 :=
      SimpleGraph.degree_eq_sum_if_adj G v
    rw [hG.degree_eq v] at hdeg
    rw [hdeg]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj v u
    · simp [h, (aux675_join_adj_inl_inl G H v u).mpr h]
    · have h' : ¬ (G.sum H ⊔ completeBipartiteGraph V W).Adj
          (Sum.inl v) (Sum.inl u) :=
        fun hh => h ((aux675_join_adj_inl_inl G H v u).mp hh)
      simp [h, h']
  have h2 : (∑ u : W, if (G.sum H ⊔ completeBipartiteGraph V W).Adj
        (Sum.inl v) (Sum.inr u) then (1 : ℝ) else 0)
      = Fintype.card W := by
    simp [aux675_join_adj_inl_inr G H v]
  rw [h1, h2]

theorem aux675_join_degree_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.sum H ⊔ completeBipartiteGraph V W).Adj]
    {s : ℕ} (hH : H.IsRegularOfDegree s) (v : W) :
    ((G.sum H ⊔ completeBipartiteGraph V W).degree (Sum.inr v) : ℝ)
      = (s : ℝ) + Fintype.card V := by
  rw [SimpleGraph.degree_eq_sum_if_adj, Fintype.sum_sum_type]
  have h1 : (∑ u : V, if (G.sum H ⊔ completeBipartiteGraph V W).Adj
        (Sum.inr v) (Sum.inl u) then (1 : ℝ) else 0)
      = Fintype.card V := by
    simp [aux675_join_adj_inr_inl G H v]
  have h2 : (∑ u : W, if (G.sum H ⊔ completeBipartiteGraph V W).Adj
        (Sum.inr v) (Sum.inr u) then (1 : ℝ) else 0) = (s : ℝ) := by
    have hdeg : (H.degree v : ℝ) = ∑ u : W, if H.Adj v u then (1 : ℝ) else 0 :=
      SimpleGraph.degree_eq_sum_if_adj H v
    rw [hH.degree_eq v] at hdeg
    rw [hdeg]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : H.Adj v u
    · simp [h, (aux675_join_adj_inr_inr G H v u).mpr h]
    · have h' : ¬ (G.sum H ⊔ completeBipartiteGraph V W).Adj
          (Sum.inr v) (Sum.inr u) :=
        fun hh => h ((aux675_join_adj_inr_inr G H v u).mp hh)
      simp [h, h']
  rw [h1, h2, add_comm]

theorem prove_claim_12 : Audit.A7690.claim_12 := by
  intro V W _ _ _ _ _ _ G H _ _ r s hG hH alpha hα0 hα1
  classical
  set J := G.sum H ⊔ completeBipartiteGraph V W with hJ
  set n1 : ℝ := (Fintype.card V : ℝ) with hn1
  set n2 : ℝ := (Fintype.card W : ℝ) with hn2
  set a : ℝ := (r : ℝ) + alpha * n2 with ha
  set d : ℝ := (s : ℝ) + alpha * n1 with hd
  set c : ℝ := (1 - alpha) ^ 2 * n1 * n2 with hc
  set mu : ℝ := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * c)) / 2 with hmu
  have hn1pos : 0 < n1 := by
    rw [hn1]; exact_mod_cast Fintype.card_pos
  have hn2pos : 0 < n2 := by
    rw [hn2]; exact_mod_cast Fintype.card_pos
  have hcnn : 0 ≤ c := by
    rw [hc]
    positivity
  have hΔ : 0 ≤ (a - d) ^ 2 + 4 * c := by positivity
  have hsqrt_sq : Real.sqrt ((a - d) ^ 2 + 4 * c) ^ 2
      = (a - d) ^ 2 + 4 * c := Real.sq_sqrt hΔ
  have habs : |a - d| ≤ Real.sqrt ((a - d) ^ 2 + 4 * c) := by
    apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hsqrt_sq]
    nlinarith [hcnn]
  have hmu_a : a ≤ mu := by
    rw [hmu]
    have h := neg_abs_le (a - d)
    linarith [abs_le.mp habs |>.2]
  have hmu_d : d ≤ mu := by
    rw [hmu]
    have h := le_abs_self (a - d)
    linarith [abs_le.mp habs |>.1]
  have hprod : (mu - a) * (mu - d) = c := by
    rw [hmu]
    nlinarith [hsqrt_sq]
  have hprod_exp : (mu - ((r : ℝ) + alpha * n2))
      * (mu - ((s : ℝ) + alpha * n1)) = (1 - alpha) ^ 2 * n1 * n2 := by
    rw [← ha, ← hd, ← hc]
    exact hprod
  -- lambdaMax of the quotient matrix equals mu
  have hQ : Audit.A7690.lambdaMax
        (Audit.A7690.joinQuotientMatrix (r : ℝ) (s : ℝ) n1 n2 alpha) = mu := by
    have hmem : mu ∈ Audit.A7690.eigenSet
        (Audit.A7690.joinQuotientMatrix (r : ℝ) (s : ℝ) n1 n2 alpha) := by
      refine ⟨fun i => if i = 0 then mu - d else 1, ?_, ?_⟩
      · intro hzero
        have h1 := congrFun hzero 1
        simp at h1
      · funext i
        fin_cases i
        · simp [Audit.A7690.joinQuotientMatrix, Matrix.mulVec,
            Fin.sum_univ_two, hd]
          linear_combination -hprod_exp
        · simp [Audit.A7690.joinQuotientMatrix, Matrix.mulVec,
            Fin.sum_univ_two, hd]
    have hbound : ∀ t ∈ Audit.A7690.eigenSet
        (Audit.A7690.joinQuotientMatrix (r : ℝ) (s : ℝ) n1 n2 alpha),
        t ≤ mu := by
      rintro t ⟨x, hx, hMx⟩
      have h0 := congrFun hMx 0
      have h1 := congrFun hMx 1
      simp only [Audit.A7690.joinQuotientMatrix, Matrix.mulVec,
        Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
      norm_num at h0 h1
      have hx1 : x 1 ≠ 0 := by
        intro hx1
        apply hx
        funext i
        fin_cases i
        · simp only [Pi.zero_apply]
          rw [hx1] at h1
          simpa using h1
        · simp [hx1]
      have hx0 : x 0 = (t - ((s : ℝ) + alpha * n1)) * x 1 := by
        linear_combination h1
      have htc : (t - a) * (t - d) = c := by
        rw [hx0] at h0
        have key : ((t - ((r : ℝ) + alpha * n2))
            * (t - ((s : ℝ) + alpha * n1))
            - (1 - alpha) ^ 2 * n1 * n2) * x 1 = 0 := by
          linear_combination -h0
        rcases mul_eq_zero.mp key with h | h
        · rw [← ha, ← hd, ← hc] at h
          linarith
        · exact absurd h hx1
      by_contra hgt
      push_neg at hgt
      have hpos : 0 < (t - mu) * (t + mu - a - d) :=
        mul_pos (sub_pos.mpr hgt) (by linarith [hmu_a, hmu_d])
      nlinarith [hprod, htc, hpos]
    unfold Audit.A7690.lambdaMax
    apply le_antisymm
    · exact csSup_le ⟨mu, hmem⟩ hbound
    · exact le_csSup ⟨mu, hbound⟩ hmem
  -- upper bound for the join
  haveI : Nonempty (V ⊕ W) := ⟨Sum.inl (Classical.choice inferInstance)⟩
  have hHerm : (Audit.A7690.aMatrix J alpha).IsHermitian :=
    Audit.A7690.aMatrix_isHermitian J alpha
  obtain ⟨x, hxunit, hxquad⟩ := aux675_exists_maximizer
    (Audit.A7690.aMatrix J alpha) hHerm
  set SV : ℝ := ∑ v : V, x (Sum.inl v) ^ 2 with hSV
  set SW : ℝ := ∑ w : W, x (Sum.inr w) ^ 2 with hSW
  set P : ℝ := ∑ v : V, x (Sum.inl v) with hP
  set Q : ℝ := ∑ w : W, x (Sum.inr w) with hQdef
  have hunit_split : SV + SW = 1 := by
    have h := hxunit
    unfold aux675Unit at h
    rw [Fintype.sum_sum_type] at h
    exact h
  have hSVnn : 0 ≤ SV := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hSWnn : 0 ≤ SW := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hquad_expand : aux675Quad (Audit.A7690.aMatrix J alpha) x
      = alpha * ((r : ℝ) + n2) * SV + alpha * ((s : ℝ) + n1) * SW
        + (1 - alpha) * ((∑ v : V, ∑ u : V, (G.adjMatrix ℝ) v u
              * x (Sum.inl v) * x (Sum.inl u))
            + (∑ w : W, ∑ u : W, (H.adjMatrix ℝ) w u
              * x (Sum.inr w) * x (Sum.inr u))
            + 2 * P * Q) := by
    have hdeg_sum : (∑ i : V ⊕ W, (J.degree i : ℝ) * x i ^ 2)
        = ((r : ℝ) + n2) * SV + ((s : ℝ) + n1) * SW := by
      rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [show (J.degree (Sum.inl v) : ℝ) = (r : ℝ) + Fintype.card W from aux675_join_degree_inl G H hG v]
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [show (J.degree (Sum.inr w) : ℝ) = (s : ℝ) + Fintype.card V from aux675_join_degree_inr G H hH w]
    have hadj_sum : (∑ i : V ⊕ W, ∑ j : V ⊕ W,
          (J.adjMatrix ℝ) i j * x i * x j)
        = (∑ v : V, ∑ u : V, (G.adjMatrix ℝ) v u
              * x (Sum.inl v) * x (Sum.inl u))
            + (∑ w : W, ∑ u : W, (H.adjMatrix ℝ) w u
              * x (Sum.inr w) * x (Sum.inr u))
            + 2 * P * Q := by
      rw [Fintype.sum_sum_type]
      have hinl : ∀ v : V, (∑ j : V ⊕ W, (J.adjMatrix ℝ) (Sum.inl v) j
            * x (Sum.inl v) * x j)
          = (∑ u : V, (G.adjMatrix ℝ) v u * x (Sum.inl v) * x (Sum.inl u))
            + x (Sum.inl v) * Q := by
        intro v
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [show (J.adjMatrix ℝ) (Sum.inl v) (Sum.inl u) = (G.adjMatrix ℝ) v u from aux675_join_adjMatrix_inl_inl G H v u]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hadj : (J.adjMatrix ℝ) (Sum.inl v) (Sum.inr w) = 1 :=
            aux675_adjMatrix_apply_adj J
              (show J.Adj (Sum.inl v) (Sum.inr w) from
                aux675_join_adj_inl_inr G H v w)
          rw [hadj]
          ring
      have hinr : ∀ w : W, (∑ j : V ⊕ W, (J.adjMatrix ℝ) (Sum.inr w) j
            * x (Sum.inr w) * x j)
          = (∑ v : V, x (Sum.inr w) * x (Sum.inl v))
            + ∑ u : W, (H.adjMatrix ℝ) w u * x (Sum.inr w) * x (Sum.inr u) := by
        intro w
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => ?_
          have hadj : (J.adjMatrix ℝ) (Sum.inr w) (Sum.inl v) = 1 :=
            aux675_adjMatrix_apply_adj J
              (show J.Adj (Sum.inr w) (Sum.inl v) from
                aux675_join_adj_inr_inl G H w v)
          rw [hadj]
          ring
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [show (J.adjMatrix ℝ) (Sum.inr w) (Sum.inr u) = (H.adjMatrix ℝ) w u from aux675_join_adjMatrix_inr_inr G H w u]
      rw [Finset.sum_congr rfl (fun v _ => hinl v),
        Finset.sum_congr rfl (fun w _ => hinr w),
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hPQ1 : (∑ v : V, x (Sum.inl v) * Q) = P * Q := by
        rw [← Finset.sum_mul]
      have hPQ2 : (∑ w : W, ∑ v : V, x (Sum.inr w) * x (Sum.inl v))
          = P * Q := by
        rw [Finset.sum_comm]
        calc (∑ v : V, ∑ w : W, x (Sum.inr w) * x (Sum.inl v))
            = ∑ v : V, x (Sum.inl v) * Q := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              ring
          _ = P * Q := by rw [← Finset.sum_mul]
      rw [hPQ1, hPQ2]
      ring
    rw [aux675_quad_aMatrix_expand J alpha x, hdeg_sum, hadj_sum]
    ring
  have hboundG := aux675_quad_adj_le_regular G hG (fun v => x (Sum.inl v))
  have hboundH := aux675_quad_adj_le_regular H hH (fun w => x (Sum.inr w))
  have hP2 : P ^ 2 ≤ n1 * SV := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : V => (1 : ℝ)) (fun v => x (Sum.inl v))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    rw [hn1]
    exact h
  have hQ2 : Q ^ 2 ≤ n2 * SW := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : W => (1 : ℝ)) (fun w => x (Sum.inr w))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    rw [hn2]
    exact h
  set U : ℝ := Real.sqrt SV with hU
  set Uu : ℝ := Real.sqrt SW with hUu
  have hU2 : U ^ 2 = SV := Real.sq_sqrt hSVnn
  have hUu2 : Uu ^ 2 = SW := Real.sq_sqrt hSWnn
  have hPabs : |P| ≤ Real.sqrt n1 * U := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn1pos), hU2]
    exact hP2
  have hQabs : |Q| ≤ Real.sqrt n2 * Uu := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn2pos), hUu2]
    exact hQ2
  set b : ℝ := (1 - alpha) * Real.sqrt (n1 * n2) with hb
  have hb2 : b ^ 2 = c := by
    rw [hb, hc, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hPQ : 2 * (1 - alpha) * P * Q ≤ 2 * b * U * Uu := by
    have h1 : P * Q ≤ |P| * |Q| := le_trans (le_abs_self _)
      (le_of_eq (abs_mul P Q))
    have h2 : |P| * |Q| ≤ (Real.sqrt n1 * U) * (Real.sqrt n2 * Uu) :=
      mul_le_mul hPabs hQabs (abs_nonneg _) (by positivity)
    have h3 : (Real.sqrt n1 * U) * (Real.sqrt n2 * Uu)
        = Real.sqrt (n1 * n2) * U * Uu := by
      rw [Real.sqrt_mul (le_of_lt hn1pos)]
      ring
    have h4 : P * Q ≤ Real.sqrt (n1 * n2) * U * Uu := by
      rw [← h3]; exact le_trans h1 h2
    have h5 : (1 - alpha) * (P * Q)
        ≤ (1 - alpha) * (Real.sqrt (n1 * n2) * U * Uu) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    rw [hb]
    linarith [h5]
  have hupper : Audit.A7690.lambdaMax (Audit.A7690.aMatrix J alpha) ≤ mu := by
    rw [← hxquad, hquad_expand]
    have hpsd := aux675_psd hmu_a hmu_d (b := b) (U := U) (Uu := Uu)
      (by rw [hprod, hb2])
    rw [hU2, hUu2, hunit_split, mul_one] at hpsd
    have hαnn : 0 ≤ alpha := hα0
    have h1αnn : 0 ≤ 1 - alpha := by linarith
    nlinarith [hboundG, hboundH, hPQ, hpsd, hαnn, h1αnn,
      mul_le_mul_of_nonneg_left hboundG h1αnn,
      mul_le_mul_of_nonneg_left hboundH h1αnn]
  -- lower bound: constant eigenvector
  have heigen_of_const : ∀ p q : ℝ,
      a * p + (1 - alpha) * n2 * q = mu * p →
      (1 - alpha) * n1 * p + d * q = mu * q →
      (p ≠ 0 ∨ q ≠ 0) →
      mu ∈ Audit.A7690.eigenSet (Audit.A7690.aMatrix J alpha) := by
    intro p q hpq1 hpq2 hne
    refine ⟨Sum.elim (fun _ : V => p) (fun _ : W => q), ?_, ?_⟩
    · intro hzero
      rcases hne with hp | hq
      · exact hp (by
          have h := congrFun hzero (Sum.inl (Classical.choice inferInstance))
          simpa using h)
      · exact hq (by
          have h := congrFun hzero (Sum.inr (Classical.choice inferInstance))
          simpa using h)
    · funext i
      cases i with
      | inl v =>
        rw [aux675_aMatrix_apply J alpha _ (Sum.inl v)]
        have hdeg : (J.degree (Sum.inl v) : ℝ) = (r : ℝ) + n2 := by
          rw [show (J.degree (Sum.inl v) : ℝ) = (r : ℝ) + Fintype.card W from aux675_join_degree_inl G H hG v]
        have hadj : (∑ j : V ⊕ W, (J.adjMatrix ℝ) (Sum.inl v) j
              * Sum.elim (fun _ : V => p) (fun _ : W => q) j)
            = (r : ℝ) * p + n2 * q := by
          rw [Fintype.sum_sum_type]
          have h1 : (∑ u : V, (J.adjMatrix ℝ) (Sum.inl v) (Sum.inl u)
                * Sum.elim (fun _ : V => p) (fun _ : W => q) (Sum.inl u))
              = (r : ℝ) * p := by
            have hrow : (∑ u : V, (G.adjMatrix ℝ) v u) = (r : ℝ) := by
              rw [aux675_sum_adjMatrix_row G v, hG.degree_eq v]
            calc (∑ u : V, (J.adjMatrix ℝ) (Sum.inl v) (Sum.inl u)
                  * Sum.elim (fun _ : V => p) (fun _ : W => q) (Sum.inl u))
                = (∑ u : V, (G.adjMatrix ℝ) v u) * p := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [show (J.adjMatrix ℝ) (Sum.inl v) (Sum.inl u) = (G.adjMatrix ℝ) v u from aux675_join_adjMatrix_inl_inl G H v u]
                  simp
              _ = (r : ℝ) * p := by rw [hrow]
          have h2 : (∑ w : W, (J.adjMatrix ℝ) (Sum.inl v) (Sum.inr w)
                * Sum.elim (fun _ : V => p) (fun _ : W => q) (Sum.inr w))
              = n2 * q := by
            rw [Finset.sum_congr rfl (g := fun _ : W => q) (fun w _ => ?_)]
            · simp [hn2, Finset.sum_const, nsmul_eq_mul]
            · have hadj1 : (J.adjMatrix ℝ) (Sum.inl v) (Sum.inr w) = 1 :=
                aux675_adjMatrix_apply_adj J
                  (show J.Adj (Sum.inl v) (Sum.inr w) from
                    aux675_join_adj_inl_inr G H v w)
              rw [hadj1]
              simp
          rw [h1, h2]
        rw [hdeg, hadj]
        simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
        rw [ha] at hpq1
        linear_combination hpq1
      | inr w =>
        rw [aux675_aMatrix_apply J alpha _ (Sum.inr w)]
        have hdeg : (J.degree (Sum.inr w) : ℝ) = (s : ℝ) + n1 := by
          rw [show (J.degree (Sum.inr w) : ℝ) = (s : ℝ) + Fintype.card V from aux675_join_degree_inr G H hH w]
        have hadj : (∑ j : V ⊕ W, (J.adjMatrix ℝ) (Sum.inr w) j
              * Sum.elim (fun _ : V => p) (fun _ : W => q) j)
            = n1 * p + (s : ℝ) * q := by
          rw [Fintype.sum_sum_type]
          have h1 : (∑ v : V, (J.adjMatrix ℝ) (Sum.inr w) (Sum.inl v)
                * Sum.elim (fun _ : V => p) (fun _ : W => q) (Sum.inl v))
              = n1 * p := by
            rw [Finset.sum_congr rfl (g := fun _ : V => p) (fun v _ => ?_)]
            · simp [hn1, Finset.sum_const, nsmul_eq_mul]
            · have hadj1 : (J.adjMatrix ℝ) (Sum.inr w) (Sum.inl v) = 1 :=
                aux675_adjMatrix_apply_adj J
                  (show J.Adj (Sum.inr w) (Sum.inl v) from
                    aux675_join_adj_inr_inl G H w v)
              rw [hadj1]
              simp
          have h2 : (∑ u : W, (J.adjMatrix ℝ) (Sum.inr w) (Sum.inr u)
                * Sum.elim (fun _ : V => p) (fun _ : W => q) (Sum.inr u))
              = (s : ℝ) * q := by
            have hrow : (∑ u : W, (H.adjMatrix ℝ) w u) = (s : ℝ) := by
              rw [aux675_sum_adjMatrix_row H w, hH.degree_eq w]
            calc (∑ u : W, (J.adjMatrix ℝ) (Sum.inr w) (Sum.inr u)
                  * Sum.elim (fun _ : V => p) (fun _ : W => q) (Sum.inr u))
                = (∑ u : W, (H.adjMatrix ℝ) w u) * q := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [show (J.adjMatrix ℝ) (Sum.inr w) (Sum.inr u) = (H.adjMatrix ℝ) w u from aux675_join_adjMatrix_inr_inr G H w u]
                  simp
              _ = (s : ℝ) * q := by rw [hrow]
          rw [h1, h2]
        rw [hdeg, hadj]
        simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [hd] at hpq2
        linear_combination hpq2
  have hmem : mu ∈ Audit.A7690.eigenSet (Audit.A7690.aMatrix J alpha) := by
    by_cases hcase : mu - d = 0 ∧ (1 - alpha) * n1 = 0
    · obtain ⟨hmd, hαn⟩ := hcase
      have hα : alpha = 1 := by
        rcases mul_eq_zero.mp hαn with h | h
        · linarith
        · linarith [hn1pos]
      apply heigen_of_const 0 1
      · rw [hα]; simp
      · rw [hα]
        simp only [sub_self, zero_mul, zero_add, mul_one]
        linarith [hmd]
      · exact Or.inr one_ne_zero
    · apply heigen_of_const (mu - d) ((1 - alpha) * n1)
      · rw [ha] at ⊢
        rw [ha, hc] at hprod
        linear_combination -hprod
      · ring
      · by_contra hcon
        push_neg at hcon
        exact hcase ⟨hcon.1, hcon.2⟩
  have hlower : mu ≤ Audit.A7690.lambdaMax (Audit.A7690.aMatrix J alpha) := by
    rw [aux675_eigenSet_eq_range _ hHerm] at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [aux675_lambdaMax_eq _ hHerm, ← hi]
    exact Finset.le_sup' _ (Finset.mem_univ i)
  unfold Audit.A7690.lambdaMaxG
  rw [hQ]
  exact le_antisymm hupper hlower

end Sub.S9922
