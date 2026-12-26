import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9925

open Finset SimpleGraph Matrix Audit.A6993
noncomputable def dt {V : Type*} [Fintype V] (u v : V → ℝ) : ℝ :=
  ∑ j, u j * v j
noncomputable def cf {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) : ℝ :=
  dt (hM.eigenvectorBasis i).ofLp x
theorem a_dot_basis_basis {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i j : V) :
    dt (hM.eigenvectorBasis i).ofLp (hM.eigenvectorBasis j).ofLp =
      if i = j then 1 else 0 := by
  have h1 : @inner ℝ _ _ (hM.eigenvectorBasis i) (hM.eigenvectorBasis j) =
      if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simp only [star_trivial] at h1
  unfold dt
  rw [← h1]
  exact sum_congr rfl fun k _ => mul_comm _ _
theorem a_coeff_eq_repr {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) :
    cf M hM x i =
      (hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i := by
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  unfold cf dt
  exact sum_congr rfl fun k _ => by simp [mul_comm]
theorem a_x_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    x = ∑ i, cf M hM x i • (hM.eigenvectorBasis i).ofLp := by
  have h := hM.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)
  funext j
  have hj := congrArg (fun y : EuclideanSpace ℝ V => y.ofLp j) h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hj
  rw [← hj]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => by
    rw [a_coeff_eq_repr]
theorem a_mulVec_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    mulVec M x =
      ∑ i, (hM.eigenvalues i * cf M hM x i) •
        (hM.eigenvectorBasis i).ofLp := by
  conv_lhs => rw [a_x_eq_sum M hM x]
  rw [← mulVecLin_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, mulVecLin_apply]
  have hbasis := hM.mulVec_eigenvectorBasis i
  rw [hbasis, smul_smul, mul_comm (cf M hM x i) (hM.eigenvalues i)]
theorem a_dot_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (c : V → ℝ) (w : V → V → ℝ) :
    dt u (∑ i, c i • w i) = ∑ i, c i * dt u (w i) := by
  unfold dt
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  ring
theorem a_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    quadratic M x =
      ∑ i, hM.eigenvalues i * (cf M hM x i) ^ 2 := by
  unfold quadratic
  rw [a_mulVec_eq_sum M hM x]
  have hswap : (∑ j, (∑ i, (hM.eigenvalues i * cf M hM x i) •
        (hM.eigenvectorBasis i).ofLp) j * x j) =
      ∑ i, (hM.eigenvalues i * cf M hM x i) *
        dt (hM.eigenvectorBasis i).ofLp x := by
    unfold dt
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul,
      Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  unfold cf
  ring
theorem a_dot_sum_left {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (c : V → ℝ) (w : V → V → ℝ) :
    dt (∑ i, c i • w i) u = ∑ i, c i * dt (w i) u := by
  unfold dt
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul,
    Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  ring
theorem a_coeff_sq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    ∑ i, (cf M hM x i) ^ 2 = ∑ j, x j ^ 2 := by
  calc ∑ i, (cf M hM x i) ^ 2
      = ∑ i, cf M hM x i * dt (hM.eigenvectorBasis i).ofLp x := by
        refine sum_congr rfl fun i _ => ?_
        unfold cf
        ring
    _ = dt (∑ i, cf M hM x i • (hM.eigenvectorBasis i).ofLp) x :=
        (a_dot_sum_left x (cf M hM x)
          (fun i => (hM.eigenvectorBasis i).ofLp)).symm
    _ = dt x x := by rw [← a_x_eq_sum M hM x]
    _ = ∑ j, x j ^ 2 := by
        unfold dt
        refine sum_congr rfl fun j _ => ?_
        ring
theorem a_eigenSet_eq_range {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    eigenSet M = Set.range hM.eigenvalues := by
  ext mu
  constructor
  · rintro ⟨x, hx, hMx⟩
    have hcoeff : ∃ i, cf M hM x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hx
      rw [a_x_eq_sum M hM x]
      simp [hcon]
    obtain ⟨i, hi⟩ := hcoeff
    refine ⟨i, ?_⟩
    have hdot : dt (hM.eigenvectorBasis i).ofLp (mulVec M x) =
        hM.eigenvalues i * cf M hM x i := by
      rw [a_mulVec_eq_sum M hM x, a_dot_sum_right]
      rw [sum_eq_single i]
      · rw [a_dot_basis_basis]
        simp
      · intro k _ hk
        rw [a_dot_basis_basis M hM i k]
        simp [show ¬ i = k from fun h => hk h.symm]
      · simp
    rw [hMx] at hdot
    have hdot2 : dt (hM.eigenvectorBasis i).ofLp (mu • x) =
        mu * cf M hM x i := by
      simp only [dt, cf, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hdot2] at hdot
    have : (hM.eigenvalues i - mu) * cf M hM x i = 0 := by
      linarith [hdot]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hi
  · rintro ⟨i, rfl⟩
    refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, hM.mulVec_eigenvectorBasis i⟩
    intro hzero
    have h1 := a_dot_basis_basis M hM i i
    rw [hzero] at h1
    simp [dt] at h1
theorem a_lambdaMax_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    lambdaMax M =
      univ.sup' Finset.univ_nonempty hM.eigenvalues := by
  unfold lambdaMax
  rw [a_eigenSet_eq_range M hM]
  obtain ⟨i, -, hi⟩ := exists_max_image univ hM.eigenvalues
    Finset.univ_nonempty
  have hgreat : IsGreatest (Set.range hM.eigenvalues)
      (univ.sup' Finset.univ_nonempty hM.eigenvalues) := by
    constructor
    · obtain ⟨j, -, hj⟩ := exists_max_image univ hM.eigenvalues
        Finset.univ_nonempty
      refine ⟨j, ?_⟩
      apply le_antisymm
      · exact le_sup' hM.eigenvalues (mem_univ j)
      · exact sup'_le Finset.univ_nonempty hM.eigenvalues fun k _ => hj k (mem_univ k)
    · rintro _ ⟨j, rfl⟩
      exact le_sup' hM.eigenvalues (mem_univ j)
  exact hgreat.csSup_eq
theorem a_quad_le_lambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ)
    (hx : unitLen x) :
    quadratic M x ≤ lambdaMax M := by
  rw [a_quad_eq M hM x, a_lambdaMax_eq M hM]
  have hsum : ∑ i, (cf M hM x i) ^ 2 = 1 := by
    rw [a_coeff_sq_sum]
    exact hx
  calc ∑ i, hM.eigenvalues i * (cf M hM x i) ^ 2
      ≤ ∑ i, (univ.sup' Finset.univ_nonempty hM.eigenvalues) *
          (cf M hM x i) ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (le_sup' hM.eigenvalues (mem_univ i)) (sq_nonneg _)
    _ = univ.sup' Finset.univ_nonempty hM.eigenvalues := by
        rw [← Finset.mul_sum, hsum, mul_one]
theorem a_basis_unit {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    unitLen (hM.eigenvectorBasis i).ofLp := by
  unfold unitLen
  have h := a_dot_basis_basis M hM i i
  simp only [eq_self_iff_true, if_true] at h
  unfold dt at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  ring
theorem a_basis_quad {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    quadratic M (hM.eigenvectorBasis i).ofLp =
      hM.eigenvalues i := by
  have hunit : ∑ j, (hM.eigenvectorBasis i).ofLp j ^ 2 = 1 :=
    a_basis_unit M hM i
  unfold quadratic
  rw [hM.mulVec_eigenvectorBasis i]
  calc (∑ j, (hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp) j *
        (hM.eigenvectorBasis i).ofLp j)
      = hM.eigenvalues i * (∑ j, (hM.eigenvectorBasis i).ofLp j ^ 2) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp [Pi.smul_apply, smul_eq_mul]
        ring
    _ = hM.eigenvalues i := by rw [hunit, mul_one]
theorem a_eigenvector_of_quad_max {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ)
    (hx : unitLen x)
    (hquad : lambdaMax M = quadratic M x) :
    vectorFor M (lambdaMax M) x := by
  have hsum : ∑ i, (cf M hM x i) ^ 2 = 1 := by
    rw [a_coeff_sq_sum]
    exact hx
  have hzero : ∑ i, (lambdaMax M - hM.eigenvalues i) *
      (cf M hM x i) ^ 2 = 0 := by
    have h1 : ∑ i, (lambdaMax M - hM.eigenvalues i) *
        (cf M hM x i) ^ 2 =
        lambdaMax M * (∑ i, (cf M hM x i) ^ 2) -
          ∑ i, hM.eigenvalues i * (cf M hM x i) ^ 2 := by
      rw [Finset.mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum, mul_one, ← a_quad_eq, ← hquad, sub_self]
  have hterm : ∀ i, (lambdaMax M - hM.eigenvalues i) *
      (cf M hM x i) ^ 2 = 0 := by
    have hnonneg : ∀ i ∈ univ, 0 ≤
        (lambdaMax M - hM.eigenvalues i) *
          (cf M hM x i) ^ 2 := by
      intro i _
      apply mul_nonneg _ (sq_nonneg _)
      rw [a_lambdaMax_eq M hM]
      have := le_sup' hM.eigenvalues (mem_univ i)
      linarith
    exact fun i => (sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (mem_univ i)
  unfold vectorFor
  refine ⟨?_, ?_⟩
  · intro hx0
    rw [hx0] at hx
    simp [unitLen] at hx
  · rw [a_mulVec_eq_sum M hM x]
    conv_rhs => rw [a_x_eq_sum M hM x]
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases mul_eq_zero.mp (hterm i) with h | h
    · have hmu : hM.eigenvalues i = lambdaMax M := by linarith
      rw [hmu, smul_smul]
    · have hc : cf M hM x i = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h
      simp [hc]
theorem a_exists_maximizer {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    ∃ x : V → ℝ, unitLen x ∧
      quadratic M x = lambdaMax M := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ hM.eigenvalues
    Finset.univ_nonempty
  refine ⟨(hM.eigenvectorBasis i).ofLp, a_basis_unit M hM i, ?_⟩
  rw [a_basis_quad M hM i, a_lambdaMax_eq M hM]
  apply le_antisymm
  · exact le_sup' hM.eigenvalues (mem_univ i)
  · exact sup'_le Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (mem_univ k)
theorem a_aMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) (i : V) :
    mulVec (aMatrix G alpha) x i =
      alpha * (G.degree i : ℝ) * x i +
        (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x j) := by
  simp only [aMatrix, add_mulVec, smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdeg : mulVec (G.degMatrix ℝ) x i = (G.degree i : ℝ) * x i := by
    unfold degMatrix
    rw [mulVec_diagonal]
  have hadj : mulVec (G.adjMatrix ℝ) x i =
      ∑ j, (G.adjMatrix ℝ) i j * x j := rfl
  rw [hdeg, hadj]
  ring
theorem a_quad_aMatrix_expand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    quadratic (aMatrix G alpha) x =
      alpha * (∑ i, (G.degree i : ℝ) * x i ^ 2) +
        (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * x i * x j) := by
  unfold quadratic
  rw [sum_congr rfl (fun i _ => by rw [a_aMatrix_apply G alpha x i])]
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hS : ((1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x j)) * x i =
      (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x i * x j) := by
    rw [Finset.mul_sum, sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [add_mul, hS]
  congr 1
  ring
theorem a_adjMatrix_sum_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (∑ j, (G.adjMatrix ℝ) i j * x j) =
      ∑ j ∈ G.neighborFinset i, x j := by
  rw [neighborFinset_eq_filter]
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [adjMatrix, h]
  · simp [adjMatrix, h]
theorem d_row_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (alpha mu : ℝ)
    {y : V → ℝ}
    (hy : vectorFor (aMatrix H alpha) mu y)
    (i : V) :
    mu * y i = alpha * (H.degree i : ℝ) * y i +
      (1 - alpha) * (∑ j ∈ H.neighborFinset i, y j) := by
  obtain ⟨-, hMx⟩ := hy
  have h := congrFun hMx i
  rw [a_aMatrix_apply H alpha y i,
    a_adjMatrix_sum_apply H y i] at h
  rw [show (mu • y) i = mu * y i from rfl] at h
  linarith
theorem b_adj_toSimpleGraph {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (u w : C) :
    C.toSimpleGraph.Adj u w ↔ G.Adj u.val w.val := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨w, hw⟩ := w
  exact ConnectedComponent.toSimpleGraph_adj C hu hw
theorem b_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj]
    (z : V → ℝ) (u : C) :
    (∑ w ∈ C.toSimpleGraph.neighborFinset u, z w.val) =
      ∑ j ∈ G.neighborFinset u.val, z j := by
  refine sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact (b_adj_toSimpleGraph G C u w).mp hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro j hj
    rw [mem_neighborFinset] at hj
    have hjC : j ∈ C :=
      ConnectedComponent.mem_supp_of_adj_mem_supp C u.property hj
    refine ⟨⟨j, hjC⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact (b_adj_toSimpleGraph G C u ⟨j, hjC⟩).mpr hj
  · intro w _
    rfl
theorem b_degree_toSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] (u : C) :
    C.toSimpleGraph.degree u = G.degree u.val := by
  have h := b_neighbor_sum G C (fun _ => (1 : ℝ)) u
  simp only [sum_const, nsmul_one] at h
  show (C.toSimpleGraph.neighborFinset u).card =
    (G.neighborFinset u.val).card
  exact_mod_cast h
theorem b_row_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj]
    (alpha : ℝ) (z : V → ℝ) (u : C) :
    mulVec (aMatrix C.toSimpleGraph alpha)
        (fun w => z w.val) u =
      mulVec (aMatrix G alpha) z u.val := by
  rw [a_aMatrix_apply C.toSimpleGraph alpha (fun w => z w.val) u,
    a_aMatrix_apply G alpha z u.val,
    a_adjMatrix_sum_apply C.toSimpleGraph (fun w => z w.val) u,
    a_adjMatrix_sum_apply G z u.val,
    b_degree_toSimpleGraph G C u,
    b_neighbor_sum G C z u]
open Classical in
noncomputable def be {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (y : C → ℝ) : V → ℝ :=
  fun v => if h : v ∈ C then y ⟨v, h⟩ else 0
theorem b_ext_apply_mem {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (y : C → ℝ) (u : C) :
    be G C y u.val = y u := by
  unfold be
  rw [dif_pos u.property]
theorem b_ext_apply_not_mem {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (y : C → ℝ) {v : V} (hv : v ∉ C) :
    be G C y v = 0 := by
  unfold be
  rw [dif_neg hv]
theorem b_sum_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) [Fintype C]
    (F : V → ℝ) (hF : ∀ v : V, v ∉ C → F v = 0) :
    (∑ v, F v) = ∑ u : C, F u.val := by
  classical
  calc (∑ v, F v)
      = ∑ v ∈ univ.filter (fun v => v ∈ C), F v := by
        refine (sum_subset (filter_subset _ _) ?_).symm
        intro v _ hv
        refine hF v ?_
        simp only [mem_filter, mem_univ, true_and] at hv
        exact hv
    _ = ∑ u : C, F u.val := by
        refine sum_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_ ?_
        · exact (mem_filter.mp hv).2
        · intro v _
          exact mem_univ _
        · intro v₁ _ v₂ _ h
          exact Subtype.ext_iff.mp h
        · intro u _
          refine ⟨u.val, ?_, Subtype.ext rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, u.property⟩
        · intro v _
          rfl
theorem b_unit_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) [Fintype C]
    (y : C → ℝ) (hy : unitLen y) :
    unitLen (be G C y) := by
  unfold unitLen at hy ⊢
  rw [b_sum_ext G C (fun v => be G C y v ^ 2) ?_]
  · rw [← hy]
    refine sum_congr rfl fun u _ => ?_
    rw [b_ext_apply_mem]
  · intro v hv
    rw [b_ext_apply_not_mem G C y hv]
    norm_num
theorem b_quad_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj]
    (alpha : ℝ) (y : C → ℝ) :
    quadratic (aMatrix G alpha) (be G C y) =
      quadratic (aMatrix C.toSimpleGraph alpha) y := by
  unfold quadratic
  rw [b_sum_ext G C
    (fun v => mulVec (aMatrix G alpha)
      (be G C y) v * be G C y v) ?_]
  · refine sum_congr rfl fun u _ => ?_
    rw [b_ext_apply_mem]
    have hrow := b_row_restrict G C alpha (be G C y) u
    have hfun : (fun w => be G C y w.val) = y := by
      funext w
      exact b_ext_apply_mem G C y w
    rw [hfun] at hrow
    rw [← hrow]
  · intro v hv
    rw [b_ext_apply_not_mem G C y hv, mul_zero]
theorem b_eigen_le_lambdaMax {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (M : Matrix W W ℝ) (hM : M.IsHermitian) {mu : ℝ}
    (hmu : mu ∈ eigenSet M) :
    mu ≤ lambdaMax M := by
  rw [a_eigenSet_eq_range M hM] at hmu
  obtain ⟨i, rfl⟩ := hmu
  rw [a_lambdaMax_eq M hM]
  exact le_sup' hM.eigenvalues (mem_univ i)
theorem c_prop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {alpha : ℝ} (h1 : alpha < 1)
    {mu : ℝ} {y : V → ℝ}
    (hy : HasNonnegEigen (aMatrix G alpha) mu y)
    {u v : V} (huv : G.Adj u v) (hu : 0 < y u) : 0 < y v := by
  obtain ⟨hy0, hynn, hyMx⟩ := hy
  by_contra hv
  push_neg at hv
  have hvy : y v = 0 := le_antisymm hv (hynn v)
  have hrow := d_row_eq G alpha mu ⟨hy0, hyMx⟩ v
  rw [hvy] at hrow
  simp only [mul_zero, zero_add] at hrow
  have hmem : u ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]
    exact G.adj_symm huv
  have hsum : y u ≤ ∑ j ∈ G.neighborFinset v, y j :=
    single_le_sum (fun j _ => hynn j) hmem
  have hpos : 0 < (1 - alpha) * (∑ j ∈ G.neighborFinset v, y j) :=
    mul_pos (by linarith) (lt_of_lt_of_le hu hsum)
  linarith
theorem c_walk_pos {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    (hprop : ∀ u v : V, G.Adj u v → 0 < x u → 0 < x v) :
    ∀ {u v : V}, G.Walk u v → 0 < x u → 0 < x v := by
  intro u v p
  induction p with
  | nil => intro hu; exact hu
  | cons h p ih => intro hu; exact ih (hprop _ _ h hu)
theorem c_pos_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {alpha : ℝ} (h1 : alpha < 1)
    (hG : G.Connected) {mu : ℝ} {y : V → ℝ}
    (hy : HasNonnegEigen (aMatrix G alpha) mu y) :
    ∀ v : V, 0 < y v := by
  obtain ⟨hy0, hynn, hyMx⟩ := hy
  obtain ⟨u0, hu0⟩ : ∃ u : V, y u ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hy0 (funext hcon)
  have hu0pos : 0 < y u0 := lt_of_le_of_ne (hynn u0) (Ne.symm hu0)
  intro v
  obtain ⟨p⟩ := hG.preconnected u0 v
  exact c_walk_pos
    (fun a b hab ha => c_prop G h1 ⟨hy0, hynn, hyMx⟩ hab ha) p hu0pos
theorem c_reachable_induce {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    (hprop : ∀ u v : V, G.Adj u v → 0 < x u → 0 < x v) :
    ∀ {u v : V}, G.Walk u v → ∀ hu : 0 < x u,
      ∃ hv : 0 < x v,
        (G.induce {w : V | 0 < x w}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro u v p
  induction p with
  | nil =>
      intro hu
      exact ⟨hu, ⟨Walk.nil⟩⟩
  | cons h p ih =>
      intro hu
      have hb := hprop _ _ h hu
      obtain ⟨hv, hreach⟩ := ih hb
      obtain ⟨q⟩ := hreach
      exact ⟨hv, ⟨Walk.cons (induce_adj.mpr h) q⟩⟩
theorem c_reachable_of_induce {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u v : S} (h : (G.induce S).Reachable u v) :
    G.Reachable u.val v.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨Walk.nil⟩
  | cons h p ih =>
      obtain ⟨q⟩ := ih
      exact ⟨Walk.cons (induce_adj.mp h) q⟩
theorem c_sum_subtype {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) [Fintype S] (F : V → ℝ) (hF : ∀ v : V, v ∉ S → F v = 0) :
    (∑ v, F v) = ∑ u : S, F u.val := by
  classical
  calc (∑ v, F v)
      = ∑ v ∈ univ.filter (fun v => v ∈ S), F v := by
        refine (sum_subset (filter_subset _ _) ?_).symm
        intro v _ hv
        refine hF v ?_
        simp only [mem_filter, mem_univ, true_and] at hv
        exact hv
    _ = ∑ u : S, F u.val := by
        refine sum_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_ ?_
        · exact (mem_filter.mp hv).2
        · intro v _
          exact mem_univ _
        · intro v₁ _ v₂ _ h
          exact Subtype.ext_iff.mp h
        · intro u _
          refine ⟨u.val, ?_, Subtype.ext rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, u.property⟩
        · intro v _
          rfl
open Classical in
noncomputable def ce {V : Type*} (S : Set V) (y : S → ℝ) : V → ℝ :=
  fun v => if h : v ∈ S then y ⟨v, h⟩ else 0
theorem c_ext_apply_mem {V : Type*} (S : Set V) (y : S → ℝ) (u : S) :
    ce S y u.val = y u := by
  unfold ce
  rw [dif_pos u.property]
theorem c_ext_apply_not_mem {V : Type*} (S : Set V) (y : S → ℝ)
    {v : V} (hv : v ∉ S) : ce S y v = 0 := by
  unfold ce
  rw [dif_neg hv]
theorem c_abs_ext_unit {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) [Fintype S] (y : S → ℝ) (hy : unitLen y) :
    unitLen (fun v => |ce S y v|) := by
  unfold unitLen at hy ⊢
  rw [c_sum_subtype S (fun v => |ce S y v| ^ 2) ?_]
  · rw [← hy]
    refine sum_congr rfl fun u _ => ?_
    rw [c_ext_apply_mem, sq_abs]
  · intro v hv
    rw [c_ext_apply_not_mem S y hv]
    norm_num
theorem c_neighbor_sum_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    [DecidableRel (G.induce S).Adj] (z : V → ℝ) (u : S)
    (hneigh : ∀ j : V, G.Adj u.val j → j ∈ S) :
    (∑ w ∈ (G.induce S).neighborFinset u, z w.val) =
      ∑ j ∈ G.neighborFinset u.val, z j := by
  refine sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact induce_adj.mp hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro j hj
    rw [mem_neighborFinset] at hj
    refine ⟨⟨j, hneigh j hj⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact induce_adj.mpr hj
  · intro w _
    rfl
theorem c_row_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    [DecidableEq S] [DecidableRel (G.induce S).Adj] (alpha : ℝ)
    (z : V → ℝ) (u : S) (hneigh : ∀ j : V, G.Adj u.val j → j ∈ S) :
    mulVec (aMatrix (G.induce S) alpha)
        (fun w : S => z w.val) u =
      mulVec (aMatrix G alpha) z u.val := by
  have hdeg : (G.induce S).degree u = G.degree u.val := by
    have h := c_neighbor_sum_induce G S (fun _ => (1 : ℝ)) u hneigh
    simp only [sum_const, nsmul_one] at h
    show ((G.induce S).neighborFinset u).card =
      (G.neighborFinset u.val).card
    exact_mod_cast h
  rw [a_aMatrix_apply (G.induce S) alpha (fun w : S => z w.val) u,
    a_aMatrix_apply G alpha z u.val,
    a_adjMatrix_sum_apply (G.induce S) (fun w : S => z w.val) u,
    a_adjMatrix_sum_apply G z u.val, hdeg,
    c_neighbor_sum_induce G S z u hneigh]
theorem c_quad_ext_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    [DecidableEq S] (K : SimpleGraph S) [DecidableRel K.Adj]
    (hadj : ∀ u w : S, K.Adj u w → G.Adj u.val w.val)
    {alpha : ℝ} (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (z : S → ℝ) :
    quadratic (aMatrix K alpha) z ≤
      quadratic (aMatrix G alpha)
        (fun v => |ce S z v|) ∧
    ∃ D O : ℝ,
      quadratic (aMatrix G alpha)
          (fun v => |ce S z v|) -
        quadratic (aMatrix K alpha) z =
        alpha * D + (1 - alpha) * O ∧
      0 ≤ D ∧
      O = ∑ u : S, ∑ w : S,
        ((G.adjMatrix ℝ) u.val w.val * |z u| * |z w| -
          (K.adjMatrix ℝ) u w * z u * z w) ∧
      ∀ u w : S, 0 ≤ (G.adjMatrix ℝ) u.val w.val * |z u| * |z w| -
        (K.adjMatrix ℝ) u w * z u * z w := by
  have hdeg_le : ∀ u : S, K.degree u ≤ G.degree u.val := by
    intro u
    show (K.neighborFinset u).card ≤ (G.neighborFinset u.val).card
    refine card_le_card_of_injOn (fun w => w.val) ?_ ?_
    · intro w hw
      simp only [mem_coe, mem_neighborFinset] at hw ⊢
      exact hadj u w hw
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
  have hdiagG : (∑ i, (G.degree i : ℝ) * |ce S z i| ^ 2) =
      ∑ u : S, (G.degree u.val : ℝ) * (z u) ^ 2 := by
    rw [c_sum_subtype S
      (fun i => (G.degree i : ℝ) * |ce S z i| ^ 2) ?_]
    · refine sum_congr rfl fun u _ => ?_
      rw [c_ext_apply_mem, sq_abs]
    · intro v hv
      rw [c_ext_apply_not_mem S z hv]
      simp
  have hoffG : (∑ i, ∑ j, (G.adjMatrix ℝ) i j * |ce S z i| *
        |ce S z j|) =
      ∑ u : S, ∑ w : S, (G.adjMatrix ℝ) u.val w.val * |z u| * |z w| := by
    rw [c_sum_subtype S
      (fun i => ∑ j, (G.adjMatrix ℝ) i j * |ce S z i| *
        |ce S z j|) ?_]
    · refine sum_congr rfl fun u _ => ?_
      rw [c_sum_subtype S
        (fun j => (G.adjMatrix ℝ) u.val j * |ce S z u.val| *
          |ce S z j|) ?_]
      · refine sum_congr rfl fun w _ => ?_
        rw [c_ext_apply_mem, c_ext_apply_mem]
      · intro j hj
        rw [c_ext_apply_not_mem S z hj]
        simp
    · intro i hi
      rw [c_ext_apply_not_mem S z hi]
      simp
  have hterm : ∀ u w : S, 0 ≤ (G.adjMatrix ℝ) u.val w.val * |z u| * |z w| -
      (K.adjMatrix ℝ) u w * z u * z w := by
    intro u w
    by_cases hK : K.Adj u w
    · have hG : G.Adj u.val w.val := hadj u w hK
      have h1' : (G.adjMatrix ℝ) u.val w.val = 1 := by
        simp [adjMatrix, hG]
      have h2' : (K.adjMatrix ℝ) u w = 1 := by
        simp [adjMatrix, hK]
      rw [h1', h2']
      have hprod : z u * z w ≤ |z u| * |z w| :=
        le_trans (le_abs_self _) (by rw [← abs_mul])
      simp only [one_mul]
      linarith
    · have h2' : (K.adjMatrix ℝ) u w = 0 := by
        simp [adjMatrix, hK]
      rw [h2']
      simp only [zero_mul, sub_zero]
      have hadjnn : 0 ≤ (G.adjMatrix ℝ) u.val w.val := by
        by_cases h : G.Adj u.val w.val <;> simp [adjMatrix, h]
      positivity
  set D : ℝ := (∑ u : S, (G.degree u.val : ℝ) * (z u) ^ 2) -
    ∑ u : S, (K.degree u : ℝ) * (z u) ^ 2 with hDdef
  set O : ℝ := (∑ u : S, ∑ w : S,
      (G.adjMatrix ℝ) u.val w.val * |z u| * |z w|) -
    ∑ u : S, ∑ w : S, (K.adjMatrix ℝ) u w * z u * z w with hOdef
  have hDnn : 0 ≤ D := by
    rw [hDdef, sub_nonneg]
    refine sum_le_sum fun u _ => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast hdeg_le u
  have hOeq : O = ∑ u : S, ∑ w : S,
      ((G.adjMatrix ℝ) u.val w.val * |z u| * |z w| -
        (K.adjMatrix ℝ) u w * z u * z w) := by
    rw [hOdef, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
  have hOnn : 0 ≤ O := by
    rw [hOeq]
    exact sum_nonneg fun u _ =>
      sum_nonneg fun w _ => hterm u w
  have hdiff : quadratic (aMatrix G alpha)
        (fun v => |ce S z v|) -
      quadratic (aMatrix K alpha) z =
      alpha * D + (1 - alpha) * O := by
    rw [a_quad_aMatrix_expand G alpha (fun v => |ce S z v|),
      a_quad_aMatrix_expand K alpha z, hdiagG, hoffG, hDdef, hOdef]
    ring
  refine ⟨?_, D, O, hdiff, hDnn, hOeq, hterm⟩
  have : 0 ≤ alpha * D + (1 - alpha) * O :=
    add_nonneg (mul_nonneg h0 hDnn) (mul_nonneg (by linarith) hOnn)
  linarith [hdiff, this]
theorem c_bilinear {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (y x : V → ℝ) :
    (∑ v, y v * mulVec (aMatrix G alpha) x v) =
      alpha * (∑ v, (G.degree v : ℝ) * (y v * x v)) +
        (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (y i * x j)) := by
  have hterm : ∀ i : V, y i * mulVec (aMatrix G alpha) x i =
      alpha * ((G.degree i : ℝ) * (y i * x i)) +
        (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * (y i * x j)) := by
    intro i
    rw [a_aMatrix_apply G alpha x i, Finset.mul_sum]
    rw [mul_add]
    congr 1
    · ring
    · simp only [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
  calc (∑ v, y v * mulVec (aMatrix G alpha) x v)
      = ∑ i, (alpha * ((G.degree i : ℝ) * (y i * x i)) +
          (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * (y i * x j))) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = alpha * (∑ v, (G.degree v : ℝ) * (y v * x v)) +
          (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (y i * x j)) := by
        rw [sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
theorem c_bilinear_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (y x : V → ℝ) :
    (∑ v, y v * mulVec (aMatrix G alpha) x v) =
      ∑ v, x v * mulVec (aMatrix G alpha) y v := by
  rw [c_bilinear G alpha y x, c_bilinear G alpha x y]
  congr 1
  · congr 1
    refine sum_congr rfl fun v _ => ?_
    ring
  · congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => ?_
    have hsymm : (G.adjMatrix ℝ) i j = (G.adjMatrix ℝ) j i := by
      by_cases h : G.Adj i j
      · simp [adjMatrix, h, G.adj_symm h]
      · have h' : ¬ G.Adj j i := fun hh => h (G.adj_symm hh)
        simp [adjMatrix, h, h']
    rw [hsymm]
    ring
theorem prove_claim_11 : claim_11 := by
  intro V _ _ G _ alpha h0 h1 x hx
  obtain ⟨hx0, hxnn, hxMx⟩ := hx
  have hprop : ∀ u v : V, G.Adj u v → 0 < x u → 0 < x v :=
    fun u v huv hu => c_prop G h1 ⟨hx0, hxnn, hxMx⟩ huv hu
  obtain ⟨u0, hu0⟩ : ∃ u : V, x u ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx0 (funext hcon)
  have hu0pos : 0 < x u0 := lt_of_le_of_ne (hxnn u0) (Ne.symm hu0)
  haveI : Nonempty V := ⟨u0⟩
  set lam : ℝ := lambdaMaxG G alpha with hlamdef
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hG
    have hxpos : ∀ v : V, 0 < x v :=
      c_pos_connected G h1 hG ⟨hx0, hxnn, hxMx⟩
    refine ⟨hxpos, ?_⟩
    intro y hy
    obtain ⟨hy0, hynn, hyMx⟩ := hy
    have hypos : ∀ v : V, 0 < y v :=
      c_pos_connected G h1 hG ⟨hy0, hynn, hyMx⟩
    obtain ⟨v0, -, hv0min⟩ := exists_min_image univ
      (fun v => y v / x v) Finset.univ_nonempty
    set t : ℝ := y v0 / x v0 with htdef
    set z : V → ℝ := y - t • x with hzdef
    have hznn : ∀ v : V, 0 ≤ z v := by
      intro v
      have hle : t ≤ y v / x v := hv0min v (mem_univ v)
      have hmul : t * x v ≤ y v := by
        rw [le_div_iff₀ (hxpos v)] at hle
        linarith [hle]
      show 0 ≤ y v - t * x v
      linarith
    have hzv0 : z v0 = 0 := by
      show y v0 - t * x v0 = 0
      rw [htdef, div_mul_cancel₀ _ (ne_of_gt (hxpos v0)), sub_self]
    have hzMx : mulVec (aMatrix G alpha) z = lam • z := by
      rw [hzdef, mulVec_sub, mulVec_smul, hyMx, hxMx,
        smul_sub, smul_comm t lam x]
    have hz0 : z = 0 := by
      by_contra hz0
      have hzpos := c_pos_connected G h1 hG ⟨hz0, hznn, hzMx⟩ v0
      rw [hzv0] at hzpos
      exact lt_irrefl 0 hzpos
    have hyx : y = t • x := sub_eq_zero.mp hz0
    have ht0 : t ≠ 0 := by
      intro ht
      apply hy0
      rw [hyx, ht, zero_smul]
    exact ⟨t, ht0, hyx⟩
  · intro _hnot
    set S : Set V := positiveSet x with hSdef
    intro C
    obtain ⟨s0, hs0C⟩ := ConnectedComponent.nonempty_supp C
    have hv0pos : 0 < x s0.val := s0.property
    have hmk_s0 : (G.induce S).connectedComponentMk s0 = C :=
      (ConnectedComponent.mem_supp_iff C s0).mp hs0C
    refine ⟨⟨G.connectedComponentMk s0.val, ?_⟩, ?_⟩
    · ext v
      constructor
      · intro hv
        have hmk : G.connectedComponentMk v =
            G.connectedComponentMk s0.val :=
          (ConnectedComponent.mem_supp_iff
            (G.connectedComponentMk s0.val) v).mp hv
        have hreach : G.Reachable s0.val v :=
          (ConnectedComponent.eq.mp hmk.symm)
        obtain ⟨p⟩ := hreach
        obtain ⟨hvpos, hreach_ind⟩ := c_reachable_induce hprop p hv0pos
        have hmemC : (⟨v, hvpos⟩ : S) ∈ (C : Set S) := by
          show (⟨v, hvpos⟩ : S) ∈ C.supp
          rw [ConnectedComponent.mem_supp_iff]
          have h1' : (G.induce S).connectedComponentMk ⟨s0.val, hv0pos⟩ =
              (G.induce S).connectedComponentMk ⟨v, hvpos⟩ :=
            ConnectedComponent.eq.mpr hreach_ind
          have hs0eq : (⟨s0.val, hv0pos⟩ : S) = s0 := Subtype.ext rfl
          rw [hs0eq, hmk_s0] at h1'
          exact h1'.symm
        exact ⟨⟨v, hvpos⟩, hmemC, rfl⟩
      · intro hv
        obtain ⟨s, hsC, rfl⟩ := hv
        show s.val ∈ (G.connectedComponentMk s0.val).supp
        rw [ConnectedComponent.mem_supp_iff,
          ConnectedComponent.eq]
        have hmk_s : (G.induce S).connectedComponentMk s = C :=
          (ConnectedComponent.mem_supp_iff C s).mp hsC
        have hreach_ind : (G.induce S).Reachable s s0 :=
          ConnectedComponent.eq.mp (hmk_s.trans hmk_s0.symm)
        exact c_reachable_of_induce hreach_ind
    · letI : Fintype S := Fintype.ofFinite S
      letI : DecidableEq S := Classical.decEq S
      letI : DecidableRel (G.induce S).Adj := Classical.decRel _
      letI : Fintype C := Fintype.ofFinite C
      letI : DecidableEq C := Classical.decEq C
      letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
      haveI : Nonempty S := ⟨s0⟩
      haveI : Nonempty C := ⟨⟨s0, hs0C⟩⟩
      have hcomp : componentLambdaMax (G.induce S) C alpha =
          lambdaMax (aMatrix C.toSimpleGraph alpha) :=
        rfl
      show componentLambdaMax (G.induce S) C alpha = lam
      rw [hcomp]
      apply le_antisymm
      · have hle_ind : lambdaMax
              (aMatrix C.toSimpleGraph alpha) ≤
            lambdaMaxG (G.induce S) alpha := by
          obtain ⟨y, hyunit, hyquad⟩ := a_exists_maximizer
            (aMatrix C.toSimpleGraph alpha)
            (aMatrix_isHermitian C.toSimpleGraph alpha)
          rw [← hyquad, ← b_quad_ext (G.induce S) C alpha y]
          exact a_quad_le_lambdaMax
            (aMatrix (G.induce S) alpha)
            (aMatrix_isHermitian (G.induce S) alpha)
            (be (G.induce S) C y)
            (b_unit_ext (G.induce S) C y hyunit)
        have hle_G : lambdaMaxG (G.induce S) alpha ≤ lam := by
          obtain ⟨z, hzunit, hzquad⟩ := a_exists_maximizer
            (aMatrix (G.induce S) alpha)
            (aMatrix_isHermitian (G.induce S) alpha)
          have hge := (c_quad_ext_ge G S (G.induce S)
            (fun u w h => induce_adj.mp h) h0
            (le_of_lt h1) z).1
          have hle := a_quad_le_lambdaMax
            (aMatrix G alpha)
            (aMatrix_isHermitian G alpha)
            (fun v => |ce S z v|)
            (c_abs_ext_unit S z hzunit)
          show lambdaMax
              (aMatrix (G.induce S)
                alpha) ≤ lam
          rw [← hzquad]
          exact le_trans hge hle
        exact le_trans hle_ind hle_G
      · have hz0 : (fun w : C => x w.val.val) ≠ 0 := by
          intro hzero
          have h := congrFun hzero ⟨s0, hs0C⟩
          simp only [Pi.zero_apply] at h
          exact ne_of_gt hv0pos h
        have hzMx : mulVec (aMatrix C.toSimpleGraph alpha)
            (fun w : C => x w.val.val) =
            lam • (fun w : C => x w.val.val) := by
          funext w
          have hrow1 := b_row_restrict (G.induce S) C alpha
            (fun s : S => x s.val) w
          have hneigh : ∀ j : V, G.Adj w.val.val j → j ∈ S :=
            fun j hj => hprop w.val.val j hj w.val.property
          have hrow2 := c_row_induce G S alpha x w.val hneigh
          have hrow3 := congrFun hxMx w.val.val
          rw [hrow1, hrow2, hrow3]
          rfl
        exact b_eigen_le_lambdaMax
          (aMatrix C.toSimpleGraph alpha)
          (aMatrix_isHermitian C.toSimpleGraph alpha)
          ⟨fun w : C => x w.val.val, hz0, hzMx⟩
  · intro hG mu y hy
    obtain ⟨hy0, hynn, hyMx⟩ := hy
    have hxpos : ∀ v : V, 0 < x v :=
      c_pos_connected G h1 hG ⟨hx0, hxnn, hxMx⟩
    have hypos : ∀ v : V, 0 < y v :=
      c_pos_connected G h1 hG ⟨hy0, hynn, hyMx⟩
    set Ssum : ℝ := ∑ v, x v * y v with hSdef
    have hSpos : 0 < Ssum := by
      rw [hSdef]
      refine sum_pos (fun v _ => mul_pos (hxpos v) (hypos v)) ?_
      exact ⟨u0, mem_univ u0⟩
    have heq1 : (∑ v, x v *
        mulVec (aMatrix G alpha) y v) = mu * Ssum := by
      rw [hSdef, Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [congrFun hyMx v]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have heq2 : (∑ v, y v *
        mulVec (aMatrix G alpha) x v) = lam * Ssum := by
      rw [hSdef, Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [congrFun hxMx v]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hsymm := c_bilinear_symm G alpha y x
    rw [heq2, heq1] at hsymm
    have hmu : mu * Ssum = lam * Ssum := hsymm.symm
    have hdiff : (mu - lam) * Ssum = 0 := by
      rw [sub_mul, hmu, sub_self]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (ne_of_gt hSpos)
  · intro hG H hHne hHtop
    obtain ⟨v0, hv0⟩ := hHne
    letI : Fintype H.verts := Fintype.ofFinite H.verts
    letI : DecidableEq H.verts := Classical.decEq H.verts
    letI : DecidableRel H.coe.Adj := Classical.decRel _
    haveI : Nonempty H.verts := ⟨⟨v0, hv0⟩⟩
    have hsub : subgraphLambdaMax G H alpha =
        lambdaMax (aMatrix H.coe alpha) := rfl
    rw [hsub]
    obtain ⟨z, hzunit, hzquad⟩ := a_exists_maximizer
      (aMatrix H.coe alpha)
      (aMatrix_isHermitian H.coe alpha)
    have hadj : ∀ u w : H.verts, H.coe.Adj u w → G.Adj u.val w.val := by
      intro u w h
      rw [Subgraph.coe_adj] at h
      exact H.adj_sub h
    obtain ⟨hge, D, O, hdiff, hDnn, hOeq, hterm⟩ :=
      c_quad_ext_ge G H.verts H.coe hadj h0 (le_of_lt h1) z
    set w : V → ℝ := fun v => |ce H.verts z v| with hwdef
    have hwunit : unitLen w := c_abs_ext_unit H.verts z hzunit
    have hle : quadratic (aMatrix G alpha) w ≤ lam :=
      a_quad_le_lambdaMax (aMatrix G alpha)
        (aMatrix_isHermitian G alpha) w hwunit
    rw [← hzquad]
    refine lt_of_le_of_ne (le_trans hge hle) ?_
    intro heq
    have hquadw : quadratic (aMatrix G alpha) w =
        lam := le_antisymm hle (heq ▸ hge)
    have hwvec := a_eigenvector_of_quad_max
      (aMatrix G alpha)
      (aMatrix_isHermitian G alpha) w hwunit hquadw.symm
    obtain ⟨hw0, hwMx⟩ := hwvec
    have hwnn : ∀ v : V, 0 ≤ w v := fun v => abs_nonneg _
    have hwpos : ∀ v : V, 0 < w v :=
      c_pos_connected G h1 hG ⟨hw0, hwnn, hwMx⟩
    have hverts : ∀ v : V, v ∈ H.verts := by
      intro v
      by_contra hv
      have hzero : w v = 0 := by
        rw [hwdef]
        show |ce H.verts z v| = 0
        rw [c_ext_apply_not_mem H.verts z hv, abs_zero]
      have hposv := hwpos v
      rw [hzero] at hposv
      exact lt_irrefl 0 hposv
    obtain ⟨a, b, hab, hnab⟩ : ∃ a b : V, G.Adj a b ∧ ¬ H.Adj a b := by
      by_contra hcon
      push_neg at hcon
      apply hHtop
      refine Subgraph.ext ?_ ?_
      · ext v
        simp [hverts v]
      · funext a b
        apply propext
        constructor
        · intro h
          exact H.adj_sub h
        · intro h
          exact hcon a b h
    have hdiff0 : alpha * D + (1 - alpha) * O = 0 := by
      have h1' : quadratic (aMatrix G alpha) w -
          quadratic (aMatrix H.coe alpha) z = 0 := by
        rw [hquadw, heq, sub_self]
      rw [← hdiff]
      exact h1'
    have hOnn : 0 ≤ O := by
      rw [hOeq]
      exact sum_nonneg fun u _ =>
        sum_nonneg fun w' _ => hterm u w'
    have hO0 : O = 0 := by
      have haD : 0 ≤ alpha * D := mul_nonneg h0 hDnn
      have hbO : 0 ≤ (1 - alpha) * O := mul_nonneg (by linarith) hOnn
      have : (1 - alpha) * O = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have hterm0 := (sum_eq_zero_iff_of_nonneg
      (s := univ) (f := fun u : H.verts => ∑ w' : H.verts,
        ((G.adjMatrix ℝ) u.val w'.val * |z u| * |z w'| -
          (H.coe.adjMatrix ℝ) u w' * z u * z w'))
      (fun u _ => sum_nonneg fun w' _ => hterm u w')).mp
      (by rw [← hOeq, hO0]) ⟨a, hverts a⟩ (mem_univ _)
    have hterm_ab := (sum_eq_zero_iff_of_nonneg
      (s := univ) (f := fun w' : H.verts =>
        ((G.adjMatrix ℝ) a w'.val * |z ⟨a, hverts a⟩| * |z w'| -
          (H.coe.adjMatrix ℝ) ⟨a, hverts a⟩ w' * z ⟨a, hverts a⟩ * z w'))
      (fun w' _ => hterm ⟨a, hverts a⟩ w')).mp hterm0
      ⟨b, hverts b⟩ (mem_univ _)
    have hza : 0 < |z ⟨a, hverts a⟩| := by
      have h := hwpos a
      rw [hwdef] at h
      change 0 < |ce H.verts z a| at h
      have hext : ce H.verts z a = z ⟨a, hverts a⟩ :=
        c_ext_apply_mem H.verts z ⟨a, hverts a⟩
      rwa [hext] at h
    have hzb : 0 < |z ⟨b, hverts b⟩| := by
      have h := hwpos b
      rw [hwdef] at h
      change 0 < |ce H.verts z b| at h
      have hext : ce H.verts z b = z ⟨b, hverts b⟩ :=
        c_ext_apply_mem H.verts z ⟨b, hverts b⟩
      rwa [hext] at h
    have hadjG : (G.adjMatrix ℝ) a b = 1 := by
      simp [adjMatrix, hab]
    have hadjH : (H.coe.adjMatrix ℝ) ⟨a, hverts a⟩ ⟨b, hverts b⟩ = 0 := by
      have hnot : ¬ H.coe.Adj ⟨a, hverts a⟩ ⟨b, hverts b⟩ := by
        rw [Subgraph.coe_adj]
        exact hnab
      simp only [adjMatrix, of_apply,
        Subgraph.coe_adj, hnab, if_false]
    rw [hadjG, hadjH] at hterm_ab
    simp only [one_mul, zero_mul, sub_zero] at hterm_ab
    have : 0 < |z ⟨a, hverts a⟩| * |z ⟨b, hverts b⟩| := mul_pos hza hzb
    linarith

end Sub.S9925
