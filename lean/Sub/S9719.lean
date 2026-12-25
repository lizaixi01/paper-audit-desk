import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9719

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

theorem prove_claim_1 : Audit.A6993.claim_1 := by
  intro V _ _ _ G _ alpha _ _
  set M := Audit.A6993.aMatrix G alpha with hMdef
  have hM : M.IsHermitian := Audit.A6993.aMatrix_isHermitian G alpha
  have hmaxmem : Audit.A6993.lambdaMaxG G alpha ∈
      {s : ℝ | ∃ x : V → ℝ, Audit.A6993.unitLen x ∧
        Audit.A6993.quadratic M x = s} := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues
      Finset.univ_nonempty
    refine ⟨(hM.eigenvectorBasis i).ofLp, aux645_basis_unit M hM i, ?_⟩
    rw [aux645_basis_quad]
    unfold Audit.A6993.lambdaMaxG
    rw [← hMdef, aux645_lambdaMax_eq]
    apply le_antisymm
    · exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
    · exact Finset.sup'_le Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (Finset.mem_univ k)
  have hminmem : Audit.A6993.lambdaMinG G alpha ∈
      {s : ℝ | ∃ x : V → ℝ, Audit.A6993.unitLen x ∧
        Audit.A6993.quadratic M x = s} := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues
      Finset.univ_nonempty
    refine ⟨(hM.eigenvectorBasis i).ofLp, aux645_basis_unit M hM i, ?_⟩
    rw [aux645_basis_quad]
    unfold Audit.A6993.lambdaMinG
    rw [← hMdef, aux645_lambdaMin_eq]
    apply le_antisymm
    · exact Finset.le_inf' Finset.univ_nonempty hM.eigenvalues fun k _ => hi k (Finset.mem_univ k)
    · exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)
  refine ⟨⟨hmaxmem, ?_⟩, ⟨hminmem, ?_⟩, ?_⟩
  · rintro s ⟨x, hx, rfl⟩
    exact aux645_quad_le_lambdaMax M hM x hx
  · rintro s ⟨x, hx, rfl⟩
    exact aux645_lambdaMin_le_quad M hM x hx
  · intro x hx
    constructor
    · constructor
      · intro hquad
        exact aux645_eigenvector_of_quad_max M hM x hx hquad
      · intro hvec
        exact aux645_quad_of_eigenvector M _ x hx hvec
    · constructor
      · intro hquad
        exact aux645_eigenvector_of_quad_min M hM x hx hquad
      · intro hvec
        exact aux645_quad_of_eigenvector M _ x hx hvec

end Sub.S9719
