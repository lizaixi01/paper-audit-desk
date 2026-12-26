import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9832

noncomputable def aux645Dot {V : Type*} [Fintype V] (u v : V → ℝ) : ℝ :=
  ∑ j, u j * v j

noncomputable def aux645Coeff {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) : ℝ :=
  aux645Dot (hM.eigenvectorBasis i).ofLp x

theorem aux645_dot_basis_basis {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i j : V) :
    aux645Dot (hM.eigenvectorBasis i).ofLp (hM.eigenvectorBasis j).ofLp =
      if i = j then 1 else 0 := by
  have h1 : @inner ℝ _ _ (hM.eigenvectorBasis i) (hM.eigenvectorBasis j) =
      if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simp only [star_trivial] at h1
  unfold aux645Dot
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aux645_coeff_eq_repr {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) :
    aux645Coeff M hM x i =
      (hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i := by
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  unfold aux645Coeff aux645Dot
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem aux645_x_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    x = ∑ i, aux645Coeff M hM x i • (hM.eigenvectorBasis i).ofLp := by
  have h := hM.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)
  funext j
  have hj := congrArg (fun y : EuclideanSpace ℝ V => y.ofLp j) h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hj
  rw [← hj]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [aux645_coeff_eq_repr]

theorem aux645_mulVec_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    Matrix.mulVec M x =
      ∑ i, (hM.eigenvalues i * aux645Coeff M hM x i) •
        (hM.eigenvectorBasis i).ofLp := by
  conv_lhs => rw [aux645_x_eq_sum M hM x]
  rw [← Matrix.mulVecLin_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.mulVecLin_apply]
  have hbasis := hM.mulVec_eigenvectorBasis i
  rw [hbasis, smul_smul, mul_comm (aux645Coeff M hM x i) (hM.eigenvalues i)]

theorem aux645_dot_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (c : V → ℝ) (w : V → V → ℝ) :
    aux645Dot u (∑ i, c i • w i) = ∑ i, c i * aux645Dot u (w i) := by
  unfold aux645Dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux645_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    Audit.A6993.quadratic M x =
      ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2 := by
  unfold Audit.A6993.quadratic
  rw [aux645_mulVec_eq_sum M hM x]
  have hswap : (∑ j, (∑ i, (hM.eigenvalues i * aux645Coeff M hM x i) •
        (hM.eigenvectorBasis i).ofLp) j * x j) =
      ∑ i, (hM.eigenvalues i * aux645Coeff M hM x i) *
        aux645Dot (hM.eigenvectorBasis i).ofLp x := by
    unfold aux645Dot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold aux645Coeff
  ring

theorem aux645_dot_sum_left {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (c : V → ℝ) (w : V → V → ℝ) :
    aux645Dot (∑ i, c i • w i) u = ∑ i, c i * aux645Dot (w i) u := by
  unfold aux645Dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux645_coeff_sq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
    ∑ i, (aux645Coeff M hM x i) ^ 2 = ∑ j, x j ^ 2 := by
  calc ∑ i, (aux645Coeff M hM x i) ^ 2
      = ∑ i, aux645Coeff M hM x i * aux645Dot (hM.eigenvectorBasis i).ofLp x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold aux645Coeff
        ring
    _ = aux645Dot (∑ i, aux645Coeff M hM x i • (hM.eigenvectorBasis i).ofLp) x :=
        (aux645_dot_sum_left x (aux645Coeff M hM x)
          (fun i => (hM.eigenvectorBasis i).ofLp)).symm
    _ = aux645Dot x x := by rw [← aux645_x_eq_sum M hM x]
    _ = ∑ j, x j ^ 2 := by
        unfold aux645Dot
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem aux645_eigenSet_eq_range {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    Audit.A6993.eigenSet M = Set.range hM.eigenvalues := by
  ext mu
  constructor
  · rintro ⟨x, hx, hMx⟩
    have hcoeff : ∃ i, aux645Coeff M hM x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hx
      rw [aux645_x_eq_sum M hM x]
      simp [hcon]
    obtain ⟨i, hi⟩ := hcoeff
    refine ⟨i, ?_⟩
    have hdot : aux645Dot (hM.eigenvectorBasis i).ofLp (Matrix.mulVec M x) =
        hM.eigenvalues i * aux645Coeff M hM x i := by
      rw [aux645_mulVec_eq_sum M hM x, aux645_dot_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [aux645_dot_basis_basis]
        simp
      · intro k _ hk
        rw [aux645_dot_basis_basis M hM i k]
        simp [show ¬ i = k from fun h => hk h.symm]
      · simp
    rw [hMx] at hdot
    have hdot2 : aux645Dot (hM.eigenvectorBasis i).ofLp (mu • x) =
        mu * aux645Coeff M hM x i := by
      simp only [aux645Dot, aux645Coeff, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdot2] at hdot
    have : (hM.eigenvalues i - mu) * aux645Coeff M hM x i = 0 := by
      linarith [hdot]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hi
  · rintro ⟨i, rfl⟩
    refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, hM.mulVec_eigenvectorBasis i⟩
    intro hzero
    have h1 := aux645_dot_basis_basis M hM i i
    rw [hzero] at h1
    simp [aux645Dot] at h1

theorem aux645_lambdaMax_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    Audit.A6993.lambdaMax M =
      Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := by
  unfold Audit.A6993.lambdaMax
  rw [aux645_eigenSet_eq_range M hM]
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

theorem aux645_lambdaMin_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    Audit.A6993.lambdaMin M =
      Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues := by
  unfold Audit.A6993.lambdaMin
  rw [aux645_eigenSet_eq_range M hM]
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues
    Finset.univ_nonempty
  have hleast : IsLeast (Set.range hM.eigenvalues)
      (Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues) := by
    constructor
    · refine ⟨i, ?_⟩
      apply le_antisymm
      · exact Finset.le_inf' Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (Finset.mem_univ k)
      · exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)
    · rintro _ ⟨j, rfl⟩
      exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ j)
  exact hleast.csInf_eq

theorem aux645_quad_le_lambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ)
    (hx : Audit.A6993.unitLen x) :
    Audit.A6993.quadratic M x ≤ Audit.A6993.lambdaMax M := by
  rw [aux645_quad_eq M hM x, aux645_lambdaMax_eq M hM]
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hx
  calc ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2
      ≤ ∑ i, (Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues) *
          (aux645Coeff M hM x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
    _ = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := by
        rw [← Finset.mul_sum, hsum, mul_one]

theorem aux645_lambdaMin_le_quad {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ)
    (hx : Audit.A6993.unitLen x) :
    Audit.A6993.lambdaMin M ≤ Audit.A6993.quadratic M x := by
  rw [aux645_quad_eq M hM x, aux645_lambdaMin_eq M hM]
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hx
  calc Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
      = ∑ i, (Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues) *
          (aux645Coeff M hM x i) ^ 2 := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

theorem aux645_basis_unit {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    Audit.A6993.unitLen (hM.eigenvectorBasis i).ofLp := by
  unfold Audit.A6993.unitLen
  have h := aux645_dot_basis_basis M hM i i
  simp only [eq_self_iff_true, if_true] at h
  unfold aux645Dot at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux645_basis_quad {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    Audit.A6993.quadratic M (hM.eigenvectorBasis i).ofLp =
      hM.eigenvalues i := by
  have hunit : ∑ j, (hM.eigenvectorBasis i).ofLp j ^ 2 = 1 :=
    aux645_basis_unit M hM i
  unfold Audit.A6993.quadratic
  rw [hM.mulVec_eigenvectorBasis i]
  calc (∑ j, (hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp) j *
        (hM.eigenvectorBasis i).ofLp j)
      = hM.eigenvalues i * (∑ j, (hM.eigenvectorBasis i).ofLp j ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Pi.smul_apply, smul_eq_mul]
        ring
    _ = hM.eigenvalues i := by rw [hunit, mul_one]

theorem aux645_eigenvector_of_quad_max {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ)
    (hx : Audit.A6993.unitLen x)
    (hquad : Audit.A6993.lambdaMax M = Audit.A6993.quadratic M x) :
    Audit.A6993.vectorFor M (Audit.A6993.lambdaMax M) x := by
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hx
  have hzero : ∑ i, (Audit.A6993.lambdaMax M - hM.eigenvalues i) *
      (aux645Coeff M hM x i) ^ 2 = 0 := by
    have h1 : ∑ i, (Audit.A6993.lambdaMax M - hM.eigenvalues i) *
        (aux645Coeff M hM x i) ^ 2 =
        Audit.A6993.lambdaMax M * (∑ i, (aux645Coeff M hM x i) ^ 2) -
          ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum, mul_one, ← aux645_quad_eq, ← hquad, sub_self]
  have hterm : ∀ i, (Audit.A6993.lambdaMax M - hM.eigenvalues i) *
      (aux645Coeff M hM x i) ^ 2 = 0 := by
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤
        (Audit.A6993.lambdaMax M - hM.eigenvalues i) *
          (aux645Coeff M hM x i) ^ 2 := by
      intro i _
      apply mul_nonneg _ (sq_nonneg _)
      rw [aux645_lambdaMax_eq M hM]
      have := Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
      linarith
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
  unfold Audit.A6993.vectorFor
  refine ⟨?_, ?_⟩
  · intro hx0
    rw [hx0] at hx
    simp [Audit.A6993.unitLen] at hx
  · rw [aux645_mulVec_eq_sum M hM x]
    conv_rhs => rw [aux645_x_eq_sum M hM x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases mul_eq_zero.mp (hterm i) with h | h
    · have hmu : hM.eigenvalues i = Audit.A6993.lambdaMax M := by linarith
      rw [hmu, smul_smul]
    · have hc : aux645Coeff M hM x i = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h
      simp [hc]

theorem aux645_exists_maximizer {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    ∃ x : V → ℝ, Audit.A6993.unitLen x ∧
      Audit.A6993.quadratic M x = Audit.A6993.lambdaMax M := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues
    Finset.univ_nonempty
  refine ⟨(hM.eigenvectorBasis i).ofLp, aux645_basis_unit M hM i, ?_⟩
  rw [aux645_basis_quad M hM i, aux645_lambdaMax_eq M hM]
  apply le_antisymm
  · exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (Finset.mem_univ k)

theorem aux645_exists_minimizer {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    ∃ x : V → ℝ, Audit.A6993.unitLen x ∧
      Audit.A6993.quadratic M x = Audit.A6993.lambdaMin M := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues
    Finset.univ_nonempty
  refine ⟨(hM.eigenvectorBasis i).ofLp, aux645_basis_unit M hM i, ?_⟩
  rw [aux645_basis_quad M hM i, aux645_lambdaMin_eq M hM]
  apply le_antisymm
  · exact Finset.le_inf' Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (Finset.mem_univ k)
  · exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)

theorem aux645_aMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) (i : V) :
    Matrix.mulVec (Audit.A6993.aMatrix G alpha) x i =
      alpha * (G.degree i : ℝ) * x i +
        (1 - alpha) * (∑ j, (G.adjMatrix ℝ) i j * x j) := by
  simp only [Audit.A6993.aMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdeg : Matrix.mulVec (G.degMatrix ℝ) x i = (G.degree i : ℝ) * x i := by
    unfold SimpleGraph.degMatrix
    rw [Matrix.mulVec_diagonal]
  have hadj : Matrix.mulVec (G.adjMatrix ℝ) x i =
      ∑ j, (G.adjMatrix ℝ) i j * x j := rfl
  rw [hdeg, hadj]
  ring

theorem aux645_quad_aMatrix_expand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) x =
      alpha * (∑ i, (G.degree i : ℝ) * x i ^ 2) +
        (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * x i * x j) := by
  unfold Audit.A6993.quadratic
  rw [Finset.sum_congr rfl (fun i _ => by rw [aux645_aMatrix_apply G alpha x i])]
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

theorem aux645_adjMatrix_sum_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (∑ j, (G.adjMatrix ℝ) i j * x j) =
      ∑ j ∈ G.neighborFinset i, x j := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [SimpleGraph.adjMatrix, h]
  · simp [SimpleGraph.adjMatrix, h]

theorem aux652_adjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ (G.adjMatrix ℝ) i j := by
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix, h]

theorem aux652_adjMatrix_apply_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (h : G.Adj i j) :
    (G.adjMatrix ℝ) i j = 1 := by
  simp [SimpleGraph.adjMatrix, h]

theorem aux652_sum_adjMatrix_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (∑ j, (G.adjMatrix ℝ) i j) = (G.degree i : ℝ) := by
  have h := aux645_adjMatrix_sum_apply G (fun _ => (1 : ℝ)) i
  simp only [mul_one] at h
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem aux652_quad_degMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    Audit.A6993.quadratic (G.degMatrix ℝ) x =
      ∑ i, (G.degree i : ℝ) * (x i) ^ 2 := by
  unfold Audit.A6993.quadratic
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimpleGraph.degMatrix_mulVec_apply]
  ring

theorem aux652_quad_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    Audit.A6993.quadratic (G.adjMatrix ℝ) x =
      ∑ i, ∑ j, (G.adjMatrix ℝ) i j * x i * x j := by
  unfold Audit.A6993.quadratic Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux652_quad_aMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) x =
      alpha * Audit.A6993.quadratic (G.degMatrix ℝ) x +
        (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ) x := by
  rw [aux645_quad_aMatrix_expand G alpha x, aux652_quad_degMatrix G x,
    aux652_quad_adjMatrix G x]

theorem aux652_deg_sub_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    Audit.A6993.quadratic (G.degMatrix ℝ) x -
        Audit.A6993.quadratic (G.adjMatrix ℝ) x =
      (1 / 2) * ∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x i - x j) ^ 2 := by
  have hsymm : ∀ i j : V, (G.adjMatrix ℝ) i j = (G.adjMatrix ℝ) j i := by
    intro i j
    by_cases h : G.Adj i j
    · rw [aux652_adjMatrix_apply_adj G h,
        aux652_adjMatrix_apply_adj G (G.adj_symm h)]
    · have h' : ¬ G.Adj j i := fun hh => h (G.adj_symm hh)
      simp [SimpleGraph.adjMatrix, h, h']
  have h1 : (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x i) ^ 2) =
      ∑ i, (G.degree i : ℝ) * (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, aux652_sum_adjMatrix_row G i]
  have h2 : (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x j) ^ 2) =
      ∑ i, (G.degree i : ℝ) * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrow : (∑ i, (G.adjMatrix ℝ) i j) = (G.degree j : ℝ) := by
      rw [Finset.sum_congr rfl (fun i _ => hsymm i j)]
      exact aux652_sum_adjMatrix_row G j
    rw [← Finset.sum_mul, hrow]
  rw [aux652_quad_degMatrix G x, aux652_quad_adjMatrix G x]
  have hexp : (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x i - x j) ^ 2) =
      (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x i) ^ 2) +
        (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x j) ^ 2) -
        2 * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * x i * x j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, h1, h2]
  ring

theorem aux652_quad_adj_le_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    Audit.A6993.quadratic (G.adjMatrix ℝ) x ≤
      Audit.A6993.quadratic (G.degMatrix ℝ) x := by
  have h := aux652_deg_sub_adj G x
  have hnonneg : 0 ≤ (1 / 2 : ℝ) *
      ∑ i, ∑ j, (G.adjMatrix ℝ) i j * (x i - x j) ^ 2 := by
    apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (aux652_adjMatrix_nonneg G i j) (sq_nonneg _)
  linarith

theorem aux652_quad_aMatrix_le_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {alpha : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (x : V → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) x ≤
      Audit.A6993.quadratic (G.degMatrix ℝ) x := by
  rw [aux652_quad_aMatrix_eq G alpha x]
  have hle := aux652_quad_adj_le_deg G x
  have hmul : (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ) x ≤
      (1 - alpha) * Audit.A6993.quadratic (G.degMatrix ℝ) x :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

theorem aux653_row_eq {V : Type*} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (alpha mu : ℝ)
  {y : V → ℝ}
  (hy : Audit.A6993.vectorFor (Audit.A6993.aMatrix H alpha) mu y)
  (i : V) :
  mu * y i = alpha * (H.degree i : ℝ) * y i + (1 - alpha) * (∑ j ∈ H.neighborFinset i, y j) := by
 obtain ⟨-, hMx⟩ := hy
 have h := congrFun hMx i
 rw [aux645_aMatrix_apply H alpha y i, aux645_adjMatrix_sum_apply H y i] at h
 simp only [Pi.smul_apply, smul_eq_mul] at h
 linarith
theorem aux653_const_unit {V : Type*} [Fintype V] [Nonempty V] :
  Audit.A6993.unitLen
   (fun _ : V => (Real.sqrt (Fintype.card V : ℝ))⁻¹) := by
 have hcard : (0 : ℝ) < Fintype.card V := by
  exact_mod_cast Fintype.card_pos
 unfold Audit.A6993.unitLen
 rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt (le_of_lt hcard)]
 exact mul_inv_cancel₀ (ne_of_gt hcard)
theorem aux653_quad_aMatrix_const {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (alpha c : ℝ) :
  Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) (fun _ : V => c) = (∑ i, (G.degree i : ℝ)) * c ^ 2 := by
 have hdeg : Audit.A6993.quadratic (G.degMatrix ℝ) (fun _ : V => c) = (∑ i, (G.degree i : ℝ)) * c ^ 2 := by
  rw [aux652_quad_degMatrix, Finset.sum_mul]
 have hadj : Audit.A6993.quadratic (G.adjMatrix ℝ) (fun _ : V => c) = (∑ i, (G.degree i : ℝ)) * c ^ 2 := by
  rw [aux652_quad_adjMatrix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (∑ j, (G.adjMatrix ℝ) i j * c * c) = (∑ j, (G.adjMatrix ℝ) i j) * c ^ 2 := by
   rw [Finset.sum_mul]
   refine Finset.sum_congr rfl fun j _ => ?_
   ring
  rw [h1, aux652_sum_adjMatrix_row G i]
 rw [aux652_quad_aMatrix_eq G alpha, hdeg, hadj]
 ring
theorem aux653_quad_deg_regular {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
  (hreg : G.IsRegularOfDegree d) {y : V → ℝ}
  (hy : Audit.A6993.unitLen y) :
  Audit.A6993.quadratic (G.degMatrix ℝ) y = (d : ℝ) := by
 rw [aux652_quad_degMatrix G y]
 have h1 : ∑ i, (y i) ^ 2 = 1 := hy
 calc (∑ i, (G.degree i : ℝ) * (y i) ^ 2)
     = ∑ i, (d : ℝ) * (y i) ^ 2 := by
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [hreg i]
   _ = (d : ℝ) := by
       rw [← Finset.mul_sum, h1, mul_one]
theorem aux653_lambda_eq_of_regular {V : Type*} [Fintype V]
  [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {alpha : ℝ} (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) {d : ℕ}
  (hreg : G.IsRegularOfDegree d) :
  Audit.A6993.lambdaMaxG G alpha = (d : ℝ) := by
 apply le_antisymm
 ·
  obtain ⟨y, hyunit, hyquad⟩ := aux645_exists_maximizer
   (Audit.A6993.aMatrix G alpha)
   (Audit.A6993.aMatrix_isHermitian G alpha)
  have hle := aux652_quad_aMatrix_le_deg G h0 h1 y
  rw [aux653_quad_deg_regular G hreg hyunit] at hle
  unfold Audit.A6993.lambdaMaxG
  linarith
 ·
  set c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹ with hcdef
  have hle := aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha)
   (Audit.A6993.aMatrix_isHermitian G alpha) (fun _ : V => c)
   aux653_const_unit
  have hsumdeg : (∑ i, (G.degree i : ℝ)) = (Fintype.card V : ℝ) * (d : ℝ) := by
   rw [Finset.sum_congr rfl (fun i _ => by rw [hreg i]), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc2 : c ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
   rw [hcdef, inv_pow, Real.sq_sqrt (by positivity)]
  rw [aux653_quad_aMatrix_const G alpha c, hsumdeg, hc2] at hle
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
   exact_mod_cast Nat.pos_iff_ne_zero.mp Fintype.card_pos
  have hcancel : (Fintype.card V : ℝ) * (d : ℝ) * (Fintype.card V : ℝ)⁻¹ =
      (d : ℝ) := by field_simp
  rw [hcancel] at hle
  exact hle
theorem aux653_quad_abs_add {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] {alpha : ℝ}
  (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (y : V → ℝ) :
  Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha)
    (fun i => |y i|) + Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y = 2 * alpha * (∑ i, (G.degree i : ℝ) * (y i) ^ 2) + (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (|y i| * |y j| + y i * y j)) ∧ 0 ≤ ∑ i, ∑ j, (G.adjMatrix ℝ) i j * (|y i| * |y j| + y i * y j) := by
 constructor
 ·
  rw [aux645_quad_aMatrix_expand G alpha (fun i => |y i|), aux645_quad_aMatrix_expand G alpha y]
  have hdiag : (∑ i, (G.degree i : ℝ) * |y i| ^ 2) = ∑ i, (G.degree i : ℝ) * (y i) ^ 2 := Finset.sum_congr rfl fun i _ => by rw [sq_abs]
  have hoff : (∑ i, ∑ j, (G.adjMatrix ℝ) i j * |y i| * |y j|) + (∑ i, ∑ j, (G.adjMatrix ℝ) i j * y i * y j) = ∑ i, ∑ j, (G.adjMatrix ℝ) i j * (|y i| * |y j| + y i * y j) := by
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun j _ => ?_
   ring
  rw [hdiag]
  linear_combination (1 - alpha) * hoff
 ·
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  apply mul_nonneg (aux652_adjMatrix_nonneg G i j)
  have h1' : -(y i * y j) ≤ |y i| * |y j| := by
   calc -(y i * y j) ≤ |y i * y j| := neg_le_abs _
    _ = |y i| * |y j| := abs_mul _ _
  linarith
theorem aux653_abs_unit {V : Type*} [Fintype V] {y : V → ℝ}
  (hy : Audit.A6993.unitLen y) :
  Audit.A6993.unitLen (fun i => |y i|) := by
 unfold Audit.A6993.unitLen at hy ⊢
 rw [← hy]
 exact Finset.sum_congr rfl fun i _ => by rw [sq_abs]
theorem aux653_lambdaMin_ge {V : Type*} [Fintype V] [DecidableEq V]
  [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {alpha : ℝ}
  (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
  -Audit.A6993.lambdaMaxG G alpha ≤ Audit.A6993.lambdaMinG G alpha := by
 obtain ⟨y, hyunit, hyquad⟩ := aux645_exists_minimizer
  (Audit.A6993.aMatrix G alpha)
  (Audit.A6993.aMatrix_isHermitian G alpha)
 have habsunit := aux653_abs_unit hyunit
 have hle := aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha)
  (Audit.A6993.aMatrix_isHermitian G alpha) (fun i => |y i|) habsunit
 obtain ⟨hid, hoff⟩ := aux653_quad_abs_add G h0 h1 y
 have hdiag : 0 ≤ ∑ i, (G.degree i : ℝ) * (y i) ^ 2 := Finset.sum_nonneg fun i _ =>
   mul_nonneg (by exact_mod_cast Nat.zero_le _) (sq_nonneg _)
 have hsum : 0 ≤ Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha)
    (fun i => |y i|) + Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y := by
  rw [hid]
  have h1' : 0 ≤ 2 * alpha * (∑ i, (G.degree i : ℝ) * (y i) ^ 2) := mul_nonneg (mul_nonneg (by norm_num) h0) hdiag
  have h2' : 0 ≤ (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (|y i| * |y j| + y i * y j)) := mul_nonneg (by linarith) hoff
  linarith
 unfold Audit.A6993.lambdaMaxG Audit.A6993.lambdaMinG at *
 linarith
theorem aux653_lambdaMin_gt {V : Type*} [Fintype V] [DecidableEq V]
  [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {alpha : ℝ}
  (h0 : 0 < alpha) (h1 : alpha ≤ 1)
  (hlam : 0 < Audit.A6993.lambdaMaxG G alpha) :
  -Audit.A6993.lambdaMaxG G alpha < Audit.A6993.lambdaMinG G alpha := by
 have hge := aux653_lambdaMin_ge G (le_of_lt h0) h1
 apply lt_of_le_of_ne hge
 intro heq
 obtain ⟨y, hyunit, hyquad⟩ := aux645_exists_minimizer
  (Audit.A6993.aMatrix G alpha)
  (Audit.A6993.aMatrix_isHermitian G alpha)
 have habsunit := aux653_abs_unit hyunit
 have hle := aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha)
  (Audit.A6993.aMatrix_isHermitian G alpha) (fun i => |y i|) habsunit
 obtain ⟨hid, hoff⟩ := aux653_quad_abs_add G (le_of_lt h0) h1 y
 have hdiag : 0 ≤ ∑ i, (G.degree i : ℝ) * (y i) ^ 2 := Finset.sum_nonneg fun i _ =>
   mul_nonneg (by exact_mod_cast Nat.zero_le _) (sq_nonneg _)
 have hsum0 : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha)
    (fun i => |y i|) + Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y = 0 := by
  have hnonneg : 0 ≤ Audit.A6993.quadratic
     (Audit.A6993.aMatrix G alpha) (fun i => |y i|) + Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y := by
   rw [hid]
   have h1' : 0 ≤ 2 * alpha * (∑ i, (G.degree i : ℝ) * (y i) ^ 2) := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt h0)) hdiag
   have h2' : 0 ≤ (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (|y i| * |y j| + y i * y j)) := mul_nonneg (by linarith) hoff
   linarith
  unfold Audit.A6993.lambdaMaxG Audit.A6993.lambdaMinG at *
  linarith
 rw [hid] at hsum0
 have hdiag0 : (∑ i, (G.degree i : ℝ) * (y i) ^ 2) = 0 := by
  have h1' : 0 ≤ 2 * alpha * (∑ i, (G.degree i : ℝ) * (y i) ^ 2) := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt h0)) hdiag
  have h2' : 0 ≤ (1 - alpha) * (∑ i, ∑ j, (G.adjMatrix ℝ) i j * (|y i| * |y j| + y i * y j)) := mul_nonneg (by linarith) hoff
  have h3' : 2 * alpha * (∑ i, (G.degree i : ℝ) * (y i) ^ 2) = 0 := by
   linarith
  rcases mul_eq_zero.mp h3' with h | h
  ·
   rcases mul_eq_zero.mp h with h | h
   ·
    norm_num at h
   ·
    linarith
  ·
   exact h
 have hquaddeg : Audit.A6993.quadratic (G.degMatrix ℝ) y = 0 := by
  rw [aux652_quad_degMatrix]
  exact hdiag0
 have hquadle : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y ≤ 0 := by
  rw [aux652_quad_aMatrix_eq G alpha y, hquaddeg]
  have hadj := aux652_quad_adj_le_deg G y
  rw [hquaddeg] at hadj
  have hmul : (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ) y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hadj
  linarith
 have hdegabs : Audit.A6993.quadratic (G.degMatrix ℝ) (fun i => |y i|) = 0 := by
  rw [aux652_quad_degMatrix,
    Finset.sum_congr rfl (fun i _ => by rw [sq_abs])]
  exact hdiag0
 have hadjabs : Audit.A6993.quadratic (G.adjMatrix ℝ) (fun i => |y i|) ≤ 0 :=
  le_trans (aux652_quad_adj_le_deg G (fun i => |y i|)) (le_of_eq hdegabs)
 have hquadabs : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha)
     (fun i => |y i|) ≤ 0 := by
  rw [aux652_quad_aMatrix_eq G alpha (fun i => |y i|), hdegabs]
  have hmul : (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ)
      (fun i => |y i|) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hadjabs
  linarith
 unfold Audit.A6993.lambdaMaxG Audit.A6993.lambdaMinG at *
 linarith
theorem aux653_coeff_mulVec {V : Type*} [Fintype V] [DecidableEq V]
  (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) (i : V) :
  aux645Coeff M hM (Matrix.mulVec M x) i = hM.eigenvalues i * aux645Coeff M hM x i := by
 unfold aux645Coeff
 rw [aux645_mulVec_eq_sum M hM x, aux645_dot_sum_right]
 rw [Finset.sum_eq_single i]
 ·
  rw [aux645_dot_basis_basis]
  rw [if_pos rfl, mul_one]
  rfl
 ·
  intro k _ hk
  rw [aux645_dot_basis_basis M hM i k]
  simp [show ¬ i = k from fun h => hk h.symm]
 ·
  simp
theorem aux653_sum_mulVec_sq {V : Type*} [Fintype V] [DecidableEq V]
  (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ) :
  (∑ i, (Matrix.mulVec M x i) ^ 2) = ∑ i, (hM.eigenvalues i) ^ 2 * (aux645Coeff M hM x i) ^ 2 := by
 have h := aux645_coeff_sq_sum M hM (Matrix.mulVec M x)
 rw [← h]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [aux653_coeff_mulVec M hM x i]
 ring
theorem prove_claim_17 : Audit.A6993.claim_17 := by
 intro V _ _ _ G _ alpha h0 h1
 obtain ⟨i0⟩ := ‹Nonempty V›
 set lam := Audit.A6993.lambdaMaxG G alpha with hlamdef
 set hM := Audit.A6993.aMatrix_isHermitian G alpha with hMdef
 set cf := aux645Coeff (Audit.A6993.aMatrix G alpha) hM
  (fun _ : V => (1 : ℝ)) with hcfdef
 have hcardpos : (0 : ℝ) < Fintype.card V := by
  exact_mod_cast Fintype.card_pos
 have hcardne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcardpos
 set c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹ with hcdef
 have hcne : c ≠ 0 := by
  rw [hcdef]
  exact inv_ne_zero (Real.sqrt_ne_zero'.mpr hcardpos)
 have hc2 : c ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
  rw [hcdef, inv_pow, Real.sq_sqrt (le_of_lt hcardpos)]
 have hsumdeg : (∑ i, (G.degree i : ℝ)) = 2 * (G.edgeSet.ncard : ℝ) := by
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
   simp [← SimpleGraph.coe_edgeFinset]
  have h3 : (∑ i, (G.degree i : ℝ)) = ((∑ i, G.degree i : ℕ) : ℝ) := by
   exact_mod_cast rfl
  rw [h3, h1, h2]
  exact_mod_cast rfl
 have hquadc : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha)
    (fun _ : V => c) = 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) := by
  rw [aux653_quad_aMatrix_const G alpha c, hsumdeg, hc2, div_eq_mul_inv]
 have havg_le : 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ≤ lam := by
  have hle := aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha)
   hM (fun _ : V => c)
   aux653_const_unit
  rw [hquadc] at hle
  exact hle
 have hlam_nonneg : 0 ≤ lam := le_trans (by positivity) havg_le
 have hregular_of_avg : lam = 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) → ∃ d : ℕ, G.IsRegularOfDegree d := by
  intro hlam
  have hvec : Audit.A6993.vectorFor (Audit.A6993.aMatrix G alpha)
    lam (fun _ : V => c) := by
   apply aux645_eigenvector_of_quad_max (Audit.A6993.aMatrix G alpha) hM
     (fun _ : V => c) aux653_const_unit
   show lam = Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha)
     (fun _ : V => c)
   rw [hlam, hquadc]
  have hdegval : ∀ i : V, (G.degree i : ℝ) = lam := by
   intro i
   have hrow := aux653_row_eq G alpha _ hvec i
   have hsum : (∑ j ∈ G.neighborFinset i, (fun _ : V => c) j) = (G.degree i : ℝ) * c := by
    show (∑ j ∈ G.neighborFinset i, c) = (G.degree i : ℝ) * c
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
   rw [hsum] at hrow
   have hid : alpha * (G.degree i : ℝ) * c + (1 - alpha) * ((G.degree i : ℝ) * c) = (G.degree i : ℝ) * c := by ring
   rw [hid] at hrow
   exact mul_right_cancel₀ hcne hrow.symm
  refine ⟨G.degree i0, fun i => ?_⟩
  have hcast : (G.degree i : ℝ) = (G.degree i0 : ℝ) := by
   rw [hdegval i, hdegval i0]
  exact_mod_cast hcast
 have havg_of_regular : ∀ d : ℕ, G.IsRegularOfDegree d → lam = 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) := by
  intro d hreg
  rw [hlamdef, aux653_lambda_eq_of_regular G h0 h1 hreg]
  have hsum : (∑ i, (G.degree i : ℝ)) = (Fintype.card V : ℝ) * (d : ℝ) := by
   rw [Finset.sum_congr rfl (fun i _ => by rw [hreg i]), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsumdeg] at hsum
  rw [eq_div_iff hcardne, mul_comm]
  exact hsum.symm
 have hsqrt_of_regular : ∀ d : ℕ, G.IsRegularOfDegree d → lam = Real.sqrt ((1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ 2) := by
  intro d hreg
  rw [hlamdef, aux653_lambda_eq_of_regular G h0 h1 hreg]
  have hsum : (∑ u : V, (G.degree u : ℝ) ^ 2) = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by
   rw [Finset.sum_congr rfl (fun i _ => by rw [hreg i]), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  have h1' : (1 / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) * (d : ℝ) ^ 2) = (d : ℝ) ^ 2 := by
   rw [one_div, ← mul_assoc, inv_mul_cancel₀ hcardne, one_mul]
  rw [h1', Real.sqrt_sq (by exact_mod_cast Nat.zero_le d)]
 have hmvec_one : ∀ i : V, Matrix.mulVec (Audit.A6993.aMatrix G alpha) (fun _ : V => (1 : ℝ)) i = (G.degree i : ℝ) := by
  intro i
  rw [aux645_aMatrix_apply G alpha _ i, aux645_adjMatrix_sum_apply G _ i]
  have hsum : (∑ j ∈ G.neighborFinset i, (fun _ : V => (1 : ℝ)) j) = (G.degree i : ℝ) := by
   show (∑ j ∈ G.neighborFinset i, (1 : ℝ)) = (G.degree i : ℝ)
   rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  rw [hsum]
  ring
 have hnorm : (∑ i, (G.degree i : ℝ) ^ 2) = ∑ i, (hM.eigenvalues i) ^ 2 * (cf i) ^ 2 := by
  have h := aux653_sum_mulVec_sq (Audit.A6993.aMatrix G alpha)
   hM (fun _ : V => (1 : ℝ))
  rw [Finset.sum_congr rfl (fun i _ => by rw [hmvec_one i])] at h
  exact h
 have hcoeff_one : (∑ i, (cf i) ^ 2) = (Fintype.card V : ℝ) := by
  show (∑ i, (aux645Coeff (Audit.A6993.aMatrix G alpha) hM
      (fun _ : V => (1 : ℝ)) i) ^ 2) = (Fintype.card V : ℝ)
  rw [aux645_coeff_sq_sum]
  simp
 have heigen_sq_le : ∀ i : V, (hM.eigenvalues i) ^ 2 ≤ lam ^ 2 := by
  intro i
  have hle : hM.eigenvalues i ≤ lam := by
   have h := aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha) hM
    (hM.eigenvectorBasis i).ofLp
    (aux645_basis_unit (Audit.A6993.aMatrix G alpha) hM i)
   rwa [aux645_basis_quad] at h
  have hge : Audit.A6993.lambdaMinG G alpha ≤ hM.eigenvalues i := by
   have h := aux645_lambdaMin_le_quad (Audit.A6993.aMatrix G alpha) hM
    (hM.eigenvectorBasis i).ofLp
    (aux645_basis_unit (Audit.A6993.aMatrix G alpha) hM i)
   rwa [aux645_basis_quad] at h
  have hmin := aux653_lambdaMin_ge G h0 h1
  rw [← hlamdef] at hmin
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
   (show (0 : ℝ) ≤ lam + hM.eigenvalues i by
    linarith)]
 have hS2_le : (∑ i, (G.degree i : ℝ) ^ 2) ≤ lam ^ 2 * (Fintype.card V : ℝ) := by
  rw [hnorm]
  calc (∑ i, (hM.eigenvalues i) ^ 2 * (cf i) ^ 2)
    ≤ ∑ i, lam ^ 2 * (cf i) ^ 2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (heigen_sq_le i) (sq_nonneg _)
   _ = lam ^ 2 * (Fintype.card V : ℝ) := by
     rw [← Finset.mul_sum, hcoeff_one]
 have hsqrt_le : Real.sqrt ((1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ 2) ≤ lam := by
  have h1' : (1 / (Fintype.card V : ℝ)) * (∑ u : V, (G.degree u : ℝ) ^ 2) ≤ lam ^ 2 := by
   rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hcardpos]
   linarith [hS2_le]
  calc Real.sqrt ((1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ 2)
    ≤ Real.sqrt (lam ^ 2) := Real.sqrt_le_sqrt h1'
   _ = lam := Real.sqrt_sq hlam_nonneg
 refine ⟨hsqrt_le, havg_le, ⟨hregular_of_avg, fun ⟨d, hreg⟩ =>
  havg_of_regular d hreg⟩, ?_⟩
 intro hαpos
 constructor
 ·
  intro hlam
  have hS2_eq : (∑ i, (G.degree i : ℝ) ^ 2) = lam ^ 2 * (Fintype.card V : ℝ) := by
   have hsq : lam ^ 2 = (1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    rw [hlam, Real.sq_sqrt]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
   have hsq2 : lam ^ 2 * (Fintype.card V : ℝ) =
       ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    rw [hsq, one_div, inv_mul_eq_div, div_mul_cancel₀ _ hcardne]
   exact hsq2.symm
  by_cases hlam0 : lam = 0
  ·
   refine ⟨0, fun i => ?_⟩
   rw [hlam0] at hS2_eq
   simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hS2_eq
   have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg ((G.degree i : ℝ)))).mp hS2_eq i
    (Finset.mem_univ i)
   have hdeg0 : (G.degree i : ℝ) = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hterm
   exact_mod_cast hdeg0
  ·
   have hlampos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
   have hzero : ∑ i, (lam ^ 2 - (hM.eigenvalues i) ^ 2) * (cf i) ^ 2 = 0 := by
    have h1' : ∑ i, (lam ^ 2 - (hM.eigenvalues i) ^ 2) * (cf i) ^ 2 = lam ^ 2 * (∑ i, (cf i) ^ 2) - ∑ i, (hM.eigenvalues i) ^ 2 * (cf i) ^ 2 := by
     rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun i _ => ?_
     ring
    rw [h1', hcoeff_one, ← hnorm, hS2_eq, sub_self]
   have hterm : ∀ i, (lam ^ 2 - (hM.eigenvalues i) ^ 2) * (cf i) ^ 2 = 0 := by
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ (lam ^ 2 - (hM.eigenvalues i) ^ 2) * (cf i) ^ 2 := fun i _ => mul_nonneg (sub_nonneg.mpr (heigen_sq_le i))
      (sq_nonneg _)
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i
     (Finset.mem_univ i)
   have hmin_gt := aux653_lambdaMin_gt G hαpos h1 hlampos
   rw [← hlamdef] at hmin_gt
   have hsupport : ∀ i, cf i = 0 ∨ hM.eigenvalues i = lam := by
    intro i
    rcases mul_eq_zero.mp (hterm i) with h | h
    ·
     right
     have hge : Audit.A6993.lambdaMinG G alpha ≤ hM.eigenvalues i := by
      have h := aux645_lambdaMin_le_quad (Audit.A6993.aMatrix G alpha) hM
       (hM.eigenvectorBasis
        i).ofLp (aux645_basis_unit (Audit.A6993.aMatrix G alpha) hM i)
      rwa [aux645_basis_quad] at h
     have hfactor : (lam - hM.eigenvalues i) * (lam + hM.eigenvalues i) = 0 := by
      have h2 : lam ^ 2 = (hM.eigenvalues i) ^ 2 := by
       linarith
      nlinarith [h2]
     rcases mul_eq_zero.mp hfactor with h3 | h3
     ·
      linarith
     ·
      exfalso
      linarith
    ·
     left
     exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
   have hmvec : Matrix.mulVec (Audit.A6993.aMatrix G alpha)
      (fun _ : V => (1 : ℝ)) = lam • (fun _ : V => (1 : ℝ)) := by
    rw [aux645_mulVec_eq_sum (Audit.A6993.aMatrix G alpha) hM
      (fun _ : V => (1 : ℝ))]
    conv_rhs => rw [aux645_x_eq_sum (Audit.A6993.aMatrix G alpha) hM
      (fun _ : V => (1 : ℝ))]
    rw [Finset.smul_sum, ← hcfdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hsupport i with hc | heig
    ·
     simp [hc]
    ·
     rw [heig, smul_smul]
   have hdegval : ∀ i : V, (G.degree i : ℝ) = lam := by
    intro i
    have h := congrFun hmvec i
    rw [hmvec_one i] at h
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h
    exact h
   refine ⟨G.degree i0, fun i => ?_⟩
   have hcast : (G.degree i : ℝ) = (G.degree i0 : ℝ) := by
    rw [hdegval i, hdegval i0]
   exact_mod_cast hcast
 ·
  rintro ⟨d, hreg⟩
  exact hsqrt_of_regular d hreg

end Sub.S9832
