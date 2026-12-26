import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9814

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

open Classical in
theorem prove_claim_13 : Audit.A6993.claim_13 := by
  intro V _ _ G _ alpha h0 hlt u v w huv hnot x hxunit hxvec hxu hquadge
  haveI : Nonempty V := ⟨u⟩
  have huvne : u ≠ v := G.ne_of_adj huv
  have hwv : w ≠ v := by
    rintro rfl
    exact hnot huv
  have hlamx : Audit.A6993.lambdaMaxG G alpha =
      Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) x :=
    aux645_quad_of_eigenvector _ _ x hxunit hxvec
  by_contra hcon
  push_neg at hcon
  have hquadx' : Audit.A6993.quadratic
        (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha) x =
      Audit.A6993.lambdaMaxG (Audit.A6993.switchEdge G u v w) alpha := by
    apply le_antisymm
    · exact aux645_quad_le_lambdaMax (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha) (Audit.A6993.aMatrix_isHermitian _ _) x hxunit
    · linarith
  have hxvec' : Audit.A6993.vectorFor
      (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha)
      (Audit.A6993.lambdaMaxG (Audit.A6993.switchEdge G u v w) alpha)
      x :=
    aux645_eigenvector_of_quad_max (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha) (Audit.A6993.aMatrix_isHermitian _ _) x hxunit hquadx'.symm
  have hlameq : Audit.A6993.lambdaMaxG
        (Audit.A6993.switchEdge G u v w) alpha =
      Audit.A6993.lambdaMaxG G alpha := by
    apply le_antisymm hcon
    linarith
  set z : V → ℝ := fun i => |x i| with hzdef
  have hzunit : Audit.A6993.unitLen z := by
    unfold Audit.A6993.unitLen at hxunit ⊢
    rw [← hxunit]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [hzdef]
      rw [sq_abs]
  have hzquad' : Audit.A6993.quadratic
        (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha) z =
      Audit.A6993.lambdaMaxG (Audit.A6993.switchEdge G u v w) alpha := by
    apply le_antisymm
    · exact aux645_quad_le_lambdaMax (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha) (Audit.A6993.aMatrix_isHermitian _ _) z hzunit
    · have hge := aux645_quad_abs_ge (Audit.A6993.switchEdge G u v w)
        alpha (le_of_lt hlt) x
      linarith
  have hzvec' : Audit.A6993.vectorFor
      (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha)
      (Audit.A6993.lambdaMaxG (Audit.A6993.switchEdge G u v w) alpha)
      z :=
    aux645_eigenvector_of_quad_max (Audit.A6993.aMatrix (Audit.A6993.switchEdge G u v w) alpha) (Audit.A6993.aMatrix_isHermitian _ _) z hzunit hzquad'.symm
  have hzquad : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) z =
      Audit.A6993.lambdaMaxG G alpha := by
    apply le_antisymm
    · exact aux645_quad_le_lambdaMax (Audit.A6993.aMatrix G alpha) (Audit.A6993.aMatrix_isHermitian _ _) z hzunit
    · have hge := aux645_quad_abs_ge G alpha (le_of_lt hlt) x
      linarith
  have hzvec : Audit.A6993.vectorFor (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.lambdaMaxG G alpha) z :=
    aux645_eigenvector_of_quad_max (Audit.A6993.aMatrix G alpha) (Audit.A6993.aMatrix_isHermitian _ _) z hzunit hzquad.symm
  have hzu : z u = x u := by
    simp only [hzdef]
    exact abs_of_pos hxu
  by_cases hw : w = u
  · rw [hw] at hzvec' hxvec' hlameq
    have hneigh : (Audit.A6993.switchEdge G u v u).neighborFinset u =
        (G.neighborFinset u).erase v := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      show (u ≠ j ∧ ((G.Adj u j ∧ s(u, j) ≠ s(u, v)) ∨
          s(u, j) = s(u, u))) ↔ j ≠ v ∧ G.Adj u j
      constructor
      · rintro ⟨huj, h⟩
        cases h with
        | inl h => exact ⟨fun hjv => h.2 (by rw [hjv]), h.1⟩
        | inr h =>
            exfalso
            cases Sym2.eq.mp h with
            | refl => exact huj rfl
            | swap => exact huj rfl
      · rintro ⟨hjv, hadj⟩
        refine ⟨G.ne_of_adj hadj, Or.inl ⟨hadj, ?_⟩⟩
        intro heq
        cases Sym2.eq.mp heq with
        | refl => exact hjv rfl
        | swap => exact huvne rfl
    have hvne : v ∈ G.neighborFinset u :=
      by simpa using huv
    have hdeg' : (Audit.A6993.switchEdge G u v u).degree u =
        G.degree u - 1 := by
      show ((Audit.A6993.switchEdge G u v u).neighborFinset u).card =
        (G.neighborFinset u).card - 1
      rw [hneigh, Finset.card_erase_of_mem hvne]
    have hsum' : (∑ j ∈ (Audit.A6993.switchEdge G u v u).neighborFinset u,
          z j) = (∑ j ∈ G.neighborFinset u, z j) - z v := by
      rw [hneigh]
      exact Finset.sum_erase_eq_sub hvne
    have hdegpos : 1 ≤ G.degree u := by
      show 1 ≤ (G.neighborFinset u).card
      exact Finset.card_pos.mpr ⟨v, hvne⟩
    have heqorig := aux653_row_eq G alpha _ hzvec u
    have heqsw := aux653_row_eq (Audit.A6993.switchEdge G u v u) alpha _
      hzvec' u
    rw [hlameq, hdeg', hsum', Nat.cast_sub hdegpos] at heqsw
    simp only [Nat.cast_one] at heqsw
    have hexp1 : alpha * ((G.degree u : ℝ) - 1) * z u =
        alpha * (G.degree u : ℝ) * z u - alpha * z u := by ring
    have hexp2 : (1 - alpha) * ((∑ j ∈ G.neighborFinset u, z j) - z v) =
        (1 - alpha) * (∑ j ∈ G.neighborFinset u, z j) -
          (1 - alpha) * z v := by ring
    rw [hexp1, hexp2] at heqsw
    have hkey : alpha * z u + (1 - alpha) * z v = 0 := by linarith
    by_cases ha : alpha = 0
    · subst ha
      simp only [zero_mul, sub_zero, one_mul, zero_add] at hkey
      have heqv := aux653_row_eq G 0 _ hzvec v
      simp only [zero_mul, sub_zero, one_mul, zero_add] at heqv
      have hle : z u ≤ ∑ j ∈ G.neighborFinset v, z j := by
        apply Finset.single_le_sum (fun j _ => abs_nonneg (x j))
        simpa using G.adj_symm huv
      rw [hkey, mul_zero] at heqv
      linarith
    · have hapos : 0 < alpha := lt_of_le_of_ne h0 (Ne.symm ha)
      have h1 : 0 < alpha * z u := by
        rw [hzu]
        exact mul_pos hapos hxu
      have h2 : 0 ≤ (1 - alpha) * z v :=
        mul_nonneg (by linarith) (abs_nonneg _)
      linarith
  · have hneigh : (Audit.A6993.switchEdge G u v w).neighborFinset w =
        insert u (G.neighborFinset w) := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
      show (w ≠ j ∧ ((G.Adj w j ∧ s(w, j) ≠ s(u, v)) ∨
          s(w, j) = s(u, w))) ↔ j = u ∨ G.Adj w j
      constructor
      · rintro ⟨hwj, h⟩
        cases h with
        | inl h => exact Or.inr h.1
        | inr h =>
            cases Sym2.eq.mp h with
            | refl => exact absurd rfl hw
            | swap => exact Or.inl rfl
      · rintro h
        cases h with
        | inl h =>
            subst h
            exact ⟨hw, Or.inr Sym2.eq_swap⟩
        | inr hadj =>
            refine ⟨G.ne_of_adj hadj, Or.inl ⟨hadj, ?_⟩⟩
            intro heq
            cases Sym2.eq.mp heq with
            | refl => exact hw rfl
            | swap => exact hwv rfl
    have hunot : u ∉ G.neighborFinset w := by
      rw [SimpleGraph.mem_neighborFinset]
      exact fun h => hnot (G.adj_symm h)
    have hdeg' : (Audit.A6993.switchEdge G u v w).degree w =
        G.degree w + 1 := by
      show ((Audit.A6993.switchEdge G u v w).neighborFinset w).card =
        (G.neighborFinset w).card + 1
      rw [hneigh, Finset.card_insert_of_notMem hunot]
    have hsum' : ∀ y : V → ℝ,
        (∑ j ∈ (Audit.A6993.switchEdge G u v w).neighborFinset w, y j) =
          y u + ∑ j ∈ G.neighborFinset w, y j := by
      intro y
      rw [hneigh, Finset.sum_insert hunot]
    have heqxorig := aux653_row_eq G alpha _ hxvec w
    have heqxsw := aux653_row_eq (Audit.A6993.switchEdge G u v w) alpha _
      hxvec' w
    rw [hlameq, hdeg', hsum' x] at heqxsw
    push_cast at heqxsw
    have hexp1 : alpha * ((G.degree w : ℝ) + 1) * x w =
        alpha * (G.degree w : ℝ) * x w + alpha * x w := by ring
    have hexp2 : (1 - alpha) * (x u + ∑ j ∈ G.neighborFinset w, x j) =
        (1 - alpha) * (∑ j ∈ G.neighborFinset w, x j) +
          (1 - alpha) * x u := by ring
    rw [hexp1, hexp2] at heqxsw
    have hkey1 : alpha * x w + (1 - alpha) * x u = 0 := by linarith
    by_cases ha : alpha = 0
    · subst ha
      simp only [zero_mul, sub_zero, one_mul, zero_add] at hkey1
      linarith
    · have hapos : 0 < alpha := lt_of_le_of_ne h0 (Ne.symm ha)
      have hxwneg : x w < 0 := by
        have h1 : alpha * x w < 0 := by
          have h2 : 0 < (1 - alpha) * x u :=
            mul_pos (by linarith) hxu
          linarith
        by_contra hcon2
        push_neg at hcon2
        have h3 : 0 ≤ alpha * x w :=
          mul_nonneg (le_of_lt hapos) hcon2
        linarith
      have hzw : z w = -x w := by
        simp only [hzdef]
        exact abs_of_neg hxwneg
      have heqzsw := aux653_row_eq (Audit.A6993.switchEdge G u v w) alpha _
        hzvec' w
      have heqxsw2 := aux653_row_eq (Audit.A6993.switchEdge G u v w) alpha _
        hxvec' w
      rw [hlameq, hdeg', hsum' z] at heqzsw
      rw [hlameq, hdeg', hsum' x] at heqxsw2
      push_cast at heqzsw heqxsw2
      have hsum0 : z w + x w = 0 := by rw [hzw]; ring
      have hkey2 : (1 - alpha) * ((z u + ∑ j ∈ G.neighborFinset w, z j) +
          (x u + ∑ j ∈ G.neighborFinset w, x j)) = 0 := by
        linear_combination -heqzsw - heqxsw2 +
          (Audit.A6993.lambdaMaxG G alpha -
            alpha * ((G.degree w : ℝ) + 1)) * hsum0
      have hkey3 : (z u + ∑ j ∈ G.neighborFinset w, z j) +
          (x u + ∑ j ∈ G.neighborFinset w, x j) = 0 := by
        rcases mul_eq_zero.mp hkey2 with h | h
        · exfalso
          linarith
        · exact h
      have hnonneg : 0 ≤ (∑ j ∈ G.neighborFinset w, z j) +
          (∑ j ∈ G.neighborFinset w, x j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        have h1 : z j = |x j| := rfl
        rw [h1]
        have h2 := neg_abs_le (x j)
        linarith
      linarith

end Sub.S9814
