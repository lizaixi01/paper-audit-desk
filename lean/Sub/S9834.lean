import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9834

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

theorem aux645_eigenvector_of_quad_min {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian) (x : V → ℝ)
    (hx : Audit.A6993.unitLen x)
    (hquad : Audit.A6993.lambdaMin M = Audit.A6993.quadratic M x) :
    Audit.A6993.vectorFor M (Audit.A6993.lambdaMin M) x := by
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hx
  have hzero : ∑ i, (hM.eigenvalues i - Audit.A6993.lambdaMin M) *
      (aux645Coeff M hM x i) ^ 2 = 0 := by
    have h1 : ∑ i, (hM.eigenvalues i - Audit.A6993.lambdaMin M) *
        (aux645Coeff M hM x i) ^ 2 =
        (∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2) -
          Audit.A6993.lambdaMin M * (∑ i, (aux645Coeff M hM x i) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum, mul_one, ← aux645_quad_eq, ← hquad, sub_self]
  have hterm : ∀ i, (hM.eigenvalues i - Audit.A6993.lambdaMin M) *
      (aux645Coeff M hM x i) ^ 2 = 0 := by
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤
        (hM.eigenvalues i - Audit.A6993.lambdaMin M) *
          (aux645Coeff M hM x i) ^ 2 := by
      intro i _
      apply mul_nonneg _ (sq_nonneg _)
      rw [aux645_lambdaMin_eq M hM]
      have := Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)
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
    · have hmu : hM.eigenvalues i = Audit.A6993.lambdaMin M := by linarith
      rw [hmu, smul_smul]
    · have hc : aux645Coeff M hM x i = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h
      simp [hc]

theorem aux645_quad_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (mu : ℝ) (x : V → ℝ)
    (hx : Audit.A6993.unitLen x)
    (hvec : Audit.A6993.vectorFor M mu x) :
    mu = Audit.A6993.quadratic M x := by
  obtain ⟨-, hMx⟩ := hvec
  have hunit : ∑ i, x i ^ 2 = 1 := hx
  calc mu = mu * (∑ i, x i ^ 2) := by rw [hunit, mul_one]
    _ = Audit.A6993.quadratic M x := by
        unfold Audit.A6993.quadratic
        rw [hMx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Pi.smul_apply, smul_eq_mul]
        ring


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

theorem aux645_quad_abs_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (halpha : alpha ≤ 1)
    (y : V → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y ≤
      Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) (fun i => |y i|) := by
  rw [aux645_quad_aMatrix_expand G alpha y, aux645_quad_aMatrix_expand G alpha (fun i => |y i|)]
  have hdiag : (∑ i, (G.degree i : ℝ) * y i ^ 2) =
      ∑ i, (G.degree i : ℝ) * |y i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_abs]
  rw [hdiag]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hadj : 0 ≤ (G.adjMatrix ℝ) i j := by
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix, h]
  have hprod : y i * y j ≤ |y i| * |y j| := le_trans (le_abs_self _)
    (by rw [← abs_mul])
  calc (G.adjMatrix ℝ) i j * y i * y j
      = (G.adjMatrix ℝ) i j * (y i * y j) := by ring
    _ ≤ (G.adjMatrix ℝ) i j * (|y i| * |y j|) :=
        mul_le_mul_of_nonneg_left hprod hadj
    _ = (G.adjMatrix ℝ) i j * |y i| * |y j| := by ring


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

theorem aux653_row_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (alpha mu : ℝ)
    {y : V → ℝ}
    (hy : Audit.A6993.vectorFor (Audit.A6993.aMatrix H alpha) mu y)
    (i : V) :
    mu * y i = alpha * (H.degree i : ℝ) * y i +
      (1 - alpha) * (∑ j ∈ H.neighborFinset i, y j) := by
  obtain ⟨-, hMx⟩ := hy
  have h := congrFun hMx i
  rw [aux645_aMatrix_apply H alpha y i,
    aux645_adjMatrix_sum_apply H y i] at h
  rw [show (mu • y) i = mu * y i from rfl] at h
  linarith

theorem aux669_adj_toSimpleGraph {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (u w : C) :
    C.toSimpleGraph.Adj u w ↔ G.Adj u.val w.val := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨w, hw⟩ := w
  exact SimpleGraph.ConnectedComponent.toSimpleGraph_adj C hu hw

theorem aux669_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj]
    (z : V → ℝ) (u : C) :
    (∑ w ∈ C.toSimpleGraph.neighborFinset u, z w.val) =
      ∑ j ∈ G.neighborFinset u.val, z j := by
  refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact (aux669_adj_toSimpleGraph G C u w).mp hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    have hjC : j ∈ C :=
      SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C u.property hj
    refine ⟨⟨j, hjC⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (aux669_adj_toSimpleGraph G C u ⟨j, hjC⟩).mpr hj
  · intro w _
    rfl

theorem aux669_degree_toSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] (u : C) :
    C.toSimpleGraph.degree u = G.degree u.val := by
  have h := aux669_neighbor_sum G C (fun _ => (1 : ℝ)) u
  simp only [Finset.sum_const, nsmul_one] at h
  show (C.toSimpleGraph.neighborFinset u).card =
    (G.neighborFinset u.val).card
  exact_mod_cast h

theorem aux669_row_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj]
    (alpha : ℝ) (z : V → ℝ) (u : C) :
    Matrix.mulVec (Audit.A6993.aMatrix C.toSimpleGraph alpha)
        (fun w => z w.val) u =
      Matrix.mulVec (Audit.A6993.aMatrix G alpha) z u.val := by
  rw [aux645_aMatrix_apply C.toSimpleGraph alpha (fun w => z w.val) u,
    aux645_aMatrix_apply G alpha z u.val,
    aux645_adjMatrix_sum_apply C.toSimpleGraph (fun w => z w.val) u,
    aux645_adjMatrix_sum_apply G z u.val,
    aux669_degree_toSimpleGraph G C u,
    aux669_neighbor_sum G C z u]

open Classical in
noncomputable def aux669Ext {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (y : C → ℝ) : V → ℝ :=
  fun v => if h : v ∈ C then y ⟨v, h⟩ else 0

theorem aux669_ext_apply_mem {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (y : C → ℝ) (u : C) :
    aux669Ext G C y u.val = y u := by
  unfold aux669Ext
  rw [dif_pos u.property]

theorem aux669_ext_apply_not_mem {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (y : C → ℝ) {v : V} (hv : v ∉ C) :
    aux669Ext G C y v = 0 := by
  unfold aux669Ext
  rw [dif_neg hv]

theorem aux669_sum_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) [Fintype C]
    (F : V → ℝ) (hF : ∀ v : V, v ∉ C → F v = 0) :
    (∑ v, F v) = ∑ u : C, F u.val := by
  classical
  calc (∑ v, F v)
      = ∑ v ∈ Finset.univ.filter (fun v => v ∈ C), F v := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro v _ hv
        refine hF v ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv
    _ = ∑ u : C, F u.val := by
        refine Finset.sum_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_ ?_
        · exact (Finset.mem_filter.mp hv).2
        · intro v _
          exact Finset.mem_univ _
        · intro v₁ _ v₂ _ h
          exact Subtype.ext_iff.mp h
        · intro u _
          refine ⟨u.val, ?_, Subtype.ext rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩
        · intro v _
          rfl

theorem aux669_unit_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) [Fintype C]
    (y : C → ℝ) (hy : Audit.A6993.unitLen y) :
    Audit.A6993.unitLen (aux669Ext G C y) := by
  unfold Audit.A6993.unitLen at hy ⊢
  rw [aux669_sum_ext G C (fun v => aux669Ext G C y v ^ 2) ?_]
  · rw [← hy]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [aux669_ext_apply_mem]
  · intro v hv
    rw [aux669_ext_apply_not_mem G C y hv]
    norm_num

theorem aux669_quad_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj]
    (alpha : ℝ) (y : C → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) (aux669Ext G C y) =
      Audit.A6993.quadratic (Audit.A6993.aMatrix C.toSimpleGraph alpha) y := by
  unfold Audit.A6993.quadratic
  rw [aux669_sum_ext G C
    (fun v => Matrix.mulVec (Audit.A6993.aMatrix G alpha)
      (aux669Ext G C y) v * aux669Ext G C y v) ?_]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [aux669_ext_apply_mem]
    have hrow := aux669_row_restrict G C alpha (aux669Ext G C y) u
    have hfun : (fun w => aux669Ext G C y w.val) = y := by
      funext w
      exact aux669_ext_apply_mem G C y w
    rw [hfun] at hrow
    rw [← hrow]
  · intro v hv
    rw [aux669_ext_apply_not_mem G C y hv, mul_zero]

theorem aux669_eigen_le_lambdaMax {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (M : Matrix W W ℝ) (hM : M.IsHermitian) {mu : ℝ}
    (hmu : mu ∈ Audit.A6993.eigenSet M) :
    mu ≤ Audit.A6993.lambdaMax M := by
  rw [aux645_eigenSet_eq_range M hM] at hmu
  obtain ⟨i, rfl⟩ := hmu
  rw [aux645_lambdaMax_eq M hM]
  exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)

theorem aux669_lambdaMin_le_eigen {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (M : Matrix W W ℝ) (hM : M.IsHermitian) {mu : ℝ}
    (hmu : mu ∈ Audit.A6993.eigenSet M) :
    Audit.A6993.lambdaMin M ≤ mu := by
  rw [aux645_eigenSet_eq_range M hM] at hmu
  obtain ⟨i, rfl⟩ := hmu
  rw [aux645_lambdaMin_eq M hM]
  exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)

theorem prove_claim_2 : Audit.A6993.claim_2 := by
  intro V _ _ _ G _ alpha _ _
  have hupper : ∀ C : G.ConnectedComponent,
      Audit.A6993.componentLambdaMax G C alpha ≤
        Audit.A6993.lambdaMaxG G alpha := by
    intro C
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    haveI : Nonempty C := by
      obtain ⟨v, hv⟩ := SimpleGraph.ConnectedComponent.nonempty_supp C
      exact ⟨⟨v, hv⟩⟩
    obtain ⟨y, hyunit, hyquad⟩ := aux645_exists_maximizer
      (Audit.A6993.aMatrix C.toSimpleGraph alpha)
      (Audit.A6993.aMatrix_isHermitian C.toSimpleGraph alpha)
    have hcomp : Audit.A6993.componentLambdaMax G C alpha =
        Audit.A6993.lambdaMax (Audit.A6993.aMatrix C.toSimpleGraph alpha) :=
      rfl
    rw [hcomp, ← hyquad, ← aux669_quad_ext G C alpha y]
    exact aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.aMatrix_isHermitian G alpha) (aux669Ext G C y)
      (aux669_unit_ext G C y hyunit)
  have hlower : ∀ C : G.ConnectedComponent,
      Audit.A6993.lambdaMinG G alpha ≤
        Audit.A6993.componentLambdaMin G C alpha := by
    intro C
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    haveI : Nonempty C := by
      obtain ⟨v, hv⟩ := SimpleGraph.ConnectedComponent.nonempty_supp C
      exact ⟨⟨v, hv⟩⟩
    obtain ⟨y, hyunit, hyquad⟩ := aux645_exists_minimizer
      (Audit.A6993.aMatrix C.toSimpleGraph alpha)
      (Audit.A6993.aMatrix_isHermitian C.toSimpleGraph alpha)
    have hcomp : Audit.A6993.componentLambdaMin G C alpha =
        Audit.A6993.lambdaMin (Audit.A6993.aMatrix C.toSimpleGraph alpha) :=
      rfl
    rw [hcomp, ← hyquad, ← aux669_quad_ext G C alpha y]
    exact aux645_lambdaMin_le_quad (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.aMatrix_isHermitian G alpha) (aux669Ext G C y)
      (aux669_unit_ext G C y hyunit)
  have hmem_max : ∃ C : G.ConnectedComponent,
      Audit.A6993.componentLambdaMax G C alpha =
        Audit.A6993.lambdaMaxG G alpha := by
    obtain ⟨x, hxunit, hxquad⟩ := aux645_exists_maximizer
      (Audit.A6993.aMatrix G alpha) (Audit.A6993.aMatrix_isHermitian G alpha)
    have hxvec := aux645_eigenvector_of_quad_max (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.aMatrix_isHermitian G alpha) x hxunit hxquad.symm
    obtain ⟨hx0, hMx⟩ := hxvec
    obtain ⟨v, hv⟩ : ∃ v : V, x v ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hx0 (funext hcon)
    refine ⟨G.connectedComponentMk v, ?_⟩
    set C := G.connectedComponentMk v with hCdef
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    have hvC : v ∈ C := by
      rw [hCdef]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff
        (G.connectedComponentMk v) v).mpr rfl
    haveI : Nonempty C := ⟨⟨v, hvC⟩⟩
    have hy0 : (fun u : C => x u.val) ≠ 0 := by
      intro hzero
      have h := congrFun hzero ⟨v, hvC⟩
      simp only [Pi.zero_apply] at h
      exact hv h
    have hMy : Matrix.mulVec (Audit.A6993.aMatrix C.toSimpleGraph alpha)
        (fun u : C => x u.val) =
        Audit.A6993.lambdaMaxG G alpha • (fun u : C => x u.val) := by
      funext u
      rw [aux669_row_restrict G C alpha x u]
      have h := congrFun hMx u.val
      rw [h]
      rfl
    have heigen : Audit.A6993.lambdaMaxG G alpha ∈
        Audit.A6993.eigenSet (Audit.A6993.aMatrix C.toSimpleGraph alpha) :=
      ⟨fun u : C => x u.val, hy0, hMy⟩
    have hle := aux669_eigen_le_lambdaMax
      (Audit.A6993.aMatrix C.toSimpleGraph alpha)
      (Audit.A6993.aMatrix_isHermitian C.toSimpleGraph alpha) heigen
    have hcomp : Audit.A6993.componentLambdaMax G C alpha =
        Audit.A6993.lambdaMax (Audit.A6993.aMatrix C.toSimpleGraph alpha) :=
      rfl
    exact le_antisymm (hupper C) (by rw [hcomp]; exact hle)
  have hmem_min : ∃ C : G.ConnectedComponent,
      Audit.A6993.componentLambdaMin G C alpha =
        Audit.A6993.lambdaMinG G alpha := by
    obtain ⟨x, hxunit, hxquad⟩ := aux645_exists_minimizer
      (Audit.A6993.aMatrix G alpha) (Audit.A6993.aMatrix_isHermitian G alpha)
    have hxvec := aux645_eigenvector_of_quad_min (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.aMatrix_isHermitian G alpha) x hxunit hxquad.symm
    obtain ⟨hx0, hMx⟩ := hxvec
    obtain ⟨v, hv⟩ : ∃ v : V, x v ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hx0 (funext hcon)
    refine ⟨G.connectedComponentMk v, ?_⟩
    set C := G.connectedComponentMk v with hCdef
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    have hvC : v ∈ C := by
      rw [hCdef]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff
        (G.connectedComponentMk v) v).mpr rfl
    haveI : Nonempty C := ⟨⟨v, hvC⟩⟩
    have hy0 : (fun u : C => x u.val) ≠ 0 := by
      intro hzero
      have h := congrFun hzero ⟨v, hvC⟩
      simp only [Pi.zero_apply] at h
      exact hv h
    have hMy : Matrix.mulVec (Audit.A6993.aMatrix C.toSimpleGraph alpha)
        (fun u : C => x u.val) =
        Audit.A6993.lambdaMinG G alpha • (fun u : C => x u.val) := by
      funext u
      rw [aux669_row_restrict G C alpha x u]
      have h := congrFun hMx u.val
      rw [h]
      rfl
    have heigen : Audit.A6993.lambdaMinG G alpha ∈
        Audit.A6993.eigenSet (Audit.A6993.aMatrix C.toSimpleGraph alpha) :=
      ⟨fun u : C => x u.val, hy0, hMy⟩
    have hle := aux669_lambdaMin_le_eigen
      (Audit.A6993.aMatrix C.toSimpleGraph alpha)
      (Audit.A6993.aMatrix_isHermitian C.toSimpleGraph alpha) heigen
    have hcomp : Audit.A6993.componentLambdaMin G C alpha =
        Audit.A6993.lambdaMin (Audit.A6993.aMatrix C.toSimpleGraph alpha) :=
      rfl
    exact le_antisymm (by rw [hcomp]; exact hle) (hlower C)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hmem_max
    exact ⟨C, hC⟩
  · rintro _ ⟨C, rfl⟩
    exact hupper C
  · obtain ⟨C, hC⟩ := hmem_min
    exact ⟨C, hC⟩
  · rintro _ ⟨C, rfl⟩
    exact hlower C

end Sub.S9834
