import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9722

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

theorem aux645_aMatrix_comb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b t s : ℝ) (h : t + s = 1) :
    Audit.A6993.aMatrix G (t * a + s * b) =
      t • Audit.A6993.aMatrix G a + s • Audit.A6993.aMatrix G b := by
  ext i j
  simp only [Audit.A6993.aMatrix, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hs : s = 1 - t := by linarith
  rw [hs]
  ring

theorem aux645_quad_add {V : Type*} [Fintype V] (M N : Matrix V V ℝ)
    (x : V → ℝ) :
    Audit.A6993.quadratic (M + N) x =
      Audit.A6993.quadratic M x + Audit.A6993.quadratic N x := by
  unfold Audit.A6993.quadratic
  rw [Matrix.add_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply]
  ring

theorem aux645_quad_smul {V : Type*} [Fintype V] (c : ℝ) (M : Matrix V V ℝ)
    (x : V → ℝ) :
    Audit.A6993.quadratic (c • M) x = c * Audit.A6993.quadratic M x := by
  unfold Audit.A6993.quadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux645_quad_aMatrix_comb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b t s : ℝ) (h : t + s = 1)
    (x : V → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G (t * a + s * b)) x =
      t * Audit.A6993.quadratic (Audit.A6993.aMatrix G a) x +
        s * Audit.A6993.quadratic (Audit.A6993.aMatrix G b) x := by
  rw [aux645_aMatrix_comb G a b t s h, aux645_quad_add, aux645_quad_smul,
    aux645_quad_smul]

theorem aux645_convex_lambdaMaxG {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ConvexOn ℝ (Set.Icc 0 1) (fun alpha => Audit.A6993.lambdaMaxG G alpha) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro a _ b _ t s ht hs hts
  obtain ⟨x, hxunit, hxquad⟩ := aux645_exists_maximizer
    (Audit.A6993.aMatrix G (t * a + s * b))
    (Audit.A6993.aMatrix_isHermitian G _)
  have hle1 : Audit.A6993.quadratic (Audit.A6993.aMatrix G a) x ≤
      Audit.A6993.lambdaMaxG G a :=
    aux645_quad_le_lambdaMax _ (Audit.A6993.aMatrix_isHermitian G a) x hxunit
  have hle2 : Audit.A6993.quadratic (Audit.A6993.aMatrix G b) x ≤
      Audit.A6993.lambdaMaxG G b :=
    aux645_quad_le_lambdaMax _ (Audit.A6993.aMatrix_isHermitian G b) x hxunit
  have heq : Audit.A6993.lambdaMaxG G (t • a + s • b) =
      t * Audit.A6993.quadratic (Audit.A6993.aMatrix G a) x +
        s * Audit.A6993.quadratic (Audit.A6993.aMatrix G b) x := by
    have hsmul : t • a + s • b = t * a + s * b := by
      simp [smul_eq_mul]
    rw [hsmul]
    unfold Audit.A6993.lambdaMaxG
    rw [← hxquad, aux645_quad_aMatrix_comb G a b t s hts x]
  show Audit.A6993.lambdaMaxG G (t • a + s • b) ≤
    t • Audit.A6993.lambdaMaxG G a + s • Audit.A6993.lambdaMaxG G b
  rw [heq]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 ht)
    (mul_le_mul_of_nonneg_left hle2 hs)

theorem aux645_concave_lambdaMinG {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ConcaveOn ℝ (Set.Icc 0 1) (fun alpha => Audit.A6993.lambdaMinG G alpha) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro a _ b _ t s ht hs hts
  obtain ⟨x, hxunit, hxquad⟩ := aux645_exists_minimizer
    (Audit.A6993.aMatrix G (t * a + s * b))
    (Audit.A6993.aMatrix_isHermitian G _)
  have hle1 : Audit.A6993.lambdaMinG G a ≤
      Audit.A6993.quadratic (Audit.A6993.aMatrix G a) x :=
    aux645_lambdaMin_le_quad _ (Audit.A6993.aMatrix_isHermitian G a) x hxunit
  have hle2 : Audit.A6993.lambdaMinG G b ≤
      Audit.A6993.quadratic (Audit.A6993.aMatrix G b) x :=
    aux645_lambdaMin_le_quad _ (Audit.A6993.aMatrix_isHermitian G b) x hxunit
  have heq : Audit.A6993.lambdaMinG G (t • a + s • b) =
      t * Audit.A6993.quadratic (Audit.A6993.aMatrix G a) x +
        s * Audit.A6993.quadratic (Audit.A6993.aMatrix G b) x := by
    have hsmul : t • a + s • b = t * a + s * b := by
      simp [smul_eq_mul]
    rw [hsmul]
    unfold Audit.A6993.lambdaMinG
    rw [← hxquad, aux645_quad_aMatrix_comb G a b t s hts x]
  show t • Audit.A6993.lambdaMinG G a + s • Audit.A6993.lambdaMinG G b ≤
    Audit.A6993.lambdaMinG G (t • a + s • b)
  rw [heq]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 ht)
    (mul_le_mul_of_nonneg_left hle2 hs)
theorem aux645_aMatrix_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℝ) :
    Audit.A6993.aMatrix G a - Audit.A6993.aMatrix G b =
      (a - b) • (G.degMatrix ℝ - G.adjMatrix ℝ) := by
  ext i j
  simp only [Audit.A6993.aMatrix, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def aux646Sigma (V : Type*) [Fintype V] :
    V ≃ Fin (Fintype.card V) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

theorem aux646_eigenvalues_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    hM.eigenvalues i = hM.eigenvalues₀ (aux646Sigma V i) := rfl

noncomputable def aux646Span {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (s : Finset V) :
    Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ ((fun i => (hM.eigenvectorBasis i).ofLp) '' ↑s)

theorem aux646_finrank_span {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (s : Finset V) :
    Module.finrank ℝ (aux646Span M hM s) = s.card := by
  have hli : LinearIndependent ℝ
      (fun i : s => (hM.eigenvectorBasis i.val).ofLp) := by
    have h1 : LinearIndependent ℝ
        (fun i : s => hM.eigenvectorBasis i.val) :=
      hM.eigenvectorBasis.orthonormal.linearIndependent.comp
        (fun i : s => i.val) Subtype.val_injective
    have h2 := (LinearMap.linearIndependent_iff
        (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap
        (LinearMap.ker_eq_bot.mpr (LinearEquiv.injective _))).mpr h1
    exact h2
  have hrange : Set.range (fun i : s => (hM.eigenvectorBasis i.val).ofLp) =
      (fun i => (hM.eigenvectorBasis i).ofLp) '' ↑s := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  unfold aux646Span
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

theorem aux646_exists_mem_inf {V : Type*} [Fintype V]
    (p q : Submodule ℝ (V → ℝ))
    (h : Fintype.card V <
      Module.finrank ℝ p + Module.finrank ℝ q) :
    ∃ x : V → ℝ, x ≠ 0 ∧ x ∈ p ∧ x ∈ q := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p q
  have hle : Module.finrank ℝ ↥(p ⊔ q) ≤ Fintype.card V := by
    calc Module.finrank ℝ ↥(p ⊔ q)
        ≤ Module.finrank ℝ ↥(⊤ : Submodule ℝ (V → ℝ)) :=
          Submodule.finrank_mono le_top
      _ = Module.finrank ℝ (V → ℝ) := finrank_top ℝ (V → ℝ)
      _ = Fintype.card V := Module.finrank_fintype_fun_eq_card ℝ
  have hpos : 0 < Module.finrank ℝ ↥(p ⊓ q) := by omega
  have hne : p ⊓ q ≠ ⊥ := by
    intro hbot
    rw [hbot] at hpos
    simp at hpos
  obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hxne, (Submodule.mem_inf.mp hxmem).1,
    (Submodule.mem_inf.mp hxmem).2⟩

theorem aux646_coeff_add {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (x y : V → ℝ) (i : V) :
    aux645Coeff M hM (x + y) i =
      aux645Coeff M hM x i + aux645Coeff M hM y i := by
  unfold aux645Coeff aux645Dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.add_apply]
  ring

theorem aux646_coeff_smul {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (c : ℝ) (x : V → ℝ) (i : V) :
    aux645Coeff M hM (c • x) i = c * aux645Coeff M hM x i := by
  unfold aux645Coeff aux645Dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.smul_apply, smul_eq_mul]
  ring

theorem aux646_coeff_eq_zero_of_mem_span {V : Type*} [Fintype V]
    [DecidableEq V] (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (s : Finset V) {x : V → ℝ} (hx : x ∈ aux646Span M hM s)
    {i : V} (hi : i ∉ s) : aux645Coeff M hM x i = 0 := by
  unfold aux646Span at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := by
        rintro rfl
        exact hi (Finset.mem_coe.mp hj)
      unfold aux645Coeff
      rw [aux645_dot_basis_basis M hM i j]
      simp [hij]
  | zero =>
      unfold aux645Coeff aux645Dot
      simp
  | add y z _ _ ihy ihz =>
      rw [aux646_coeff_add, ihy, ihz, add_zero]
  | smul c y _ ihy =>
      rw [aux646_coeff_smul, ihy, mul_zero]

theorem aux646_quad_ge {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) {x : V → ℝ}
    (hxunit : Audit.A6993.unitLen x)
    (hx : x ∈ aux646Span M hM
      (Finset.image (aux646Sigma V).symm (Finset.Iic k))) :
    hM.eigenvalues₀ k ≤ Audit.A6993.quadratic M x := by
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hxunit
  rw [aux645_quad_eq M hM x]
  calc hM.eigenvalues₀ k
      = ∑ i, hM.eigenvalues₀ k * (aux645Coeff M hM x i) ^ 2 := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ Finset.image (aux646Sigma V).symm (Finset.Iic k)
        · rw [Finset.mem_image] at hi
          obtain ⟨j, hj, hji⟩ := hi
          rw [Finset.mem_Iic] at hj
          have hsig : aux646Sigma V i = j := by
            rw [← hji]
            simp
          have hle : hM.eigenvalues₀ k ≤ hM.eigenvalues i := by
            rw [aux646_eigenvalues_eq M hM i, hsig]
            exact hM.eigenvalues₀_antitone hj
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · have hcoeff := aux646_coeff_eq_zero_of_mem_span M hM _ hx hi
          rw [hcoeff]
          simp

theorem aux646_quad_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) {x : V → ℝ}
    (hxunit : Audit.A6993.unitLen x)
    (hx : x ∈ aux646Span M hM
      (Finset.image (aux646Sigma V).symm (Finset.Ici k))) :
    Audit.A6993.quadratic M x ≤ hM.eigenvalues₀ k := by
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hxunit
  rw [aux645_quad_eq M hM x]
  calc ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2
      ≤ ∑ i, hM.eigenvalues₀ k * (aux645Coeff M hM x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ Finset.image (aux646Sigma V).symm (Finset.Ici k)
        · rw [Finset.mem_image] at hi
          obtain ⟨j, hj, hji⟩ := hi
          rw [Finset.mem_Ici] at hj
          have hsig : aux646Sigma V i = j := by
            rw [← hji]
            simp
          have hle : hM.eigenvalues i ≤ hM.eigenvalues₀ k := by
            rw [aux646_eigenvalues_eq M hM i, hsig]
            exact hM.eigenvalues₀_antitone hj
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · have hcoeff := aux646_coeff_eq_zero_of_mem_span M hM _ hx hi
          rw [hcoeff]
          simp
    _ = hM.eigenvalues₀ k := by
        rw [← Finset.mul_sum, hsum, mul_one]


theorem aux649_exists_unit_mem_inf {V : Type*} [Fintype V]
    (p q : Submodule ℝ (V → ℝ))
    (h : Fintype.card V <
      Module.finrank ℝ p + Module.finrank ℝ q) :
    ∃ y : V → ℝ, Audit.A6993.unitLen y ∧ y ∈ p ∧ y ∈ q := by
  obtain ⟨x, hxne, hxp, hxq⟩ := aux646_exists_mem_inf p q h
  have hsumpos : 0 < ∑ i, (x i) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hxne (funext hcon)
    calc (0 : ℝ) < (x i) ^ 2 := sq_pos_of_ne_zero hi
      _ ≤ ∑ j, (x j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x j))
            (Finset.mem_univ i)
  set c := Real.sqrt (∑ i, (x i) ^ 2) with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr hsumpos
  refine ⟨c⁻¹ • x, ?_, Submodule.smul_mem p c⁻¹ hxp,
    Submodule.smul_mem q c⁻¹ hxq⟩
  unfold Audit.A6993.unitLen
  have h1 : ∑ i, ((c⁻¹ • x) i) ^ 2 = (c⁻¹) ^ 2 * ∑ i, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  have hc2 : c ^ 2 = ∑ i, (x i) ^ 2 := by
    rw [hc]
    exact Real.sq_sqrt (le_of_lt hsumpos)
  rw [h1, inv_pow, ← hc2]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hcpos))

theorem aux649_quad_aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) x =
      alpha * Audit.A6993.quadratic (G.degMatrix ℝ) x +
        (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ) x := by
  unfold Audit.A6993.aMatrix
  rw [aux645_quad_add, aux645_quad_smul, aux645_quad_smul]

theorem aux649_quad_degMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    Audit.A6993.quadratic (G.degMatrix ℝ) x =
      ∑ i, (G.degree i : ℝ) * (x i) ^ 2 := by
  unfold Audit.A6993.quadratic
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimpleGraph.degMatrix_mulVec_apply]
  ring

theorem aux649_quad_degMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : Audit.A6993.unitLen x) :
    Audit.A6993.quadratic (G.degMatrix ℝ) x ≤ (G.maxDegree : ℝ) := by
  rw [aux649_quad_degMatrix G x]
  calc ∑ i, (G.degree i : ℝ) * (x i) ^ 2
      ≤ ∑ i, (G.maxDegree : ℝ) * (x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast G.degree_le_maxDegree i) (sq_nonneg _)
    _ = (G.maxDegree : ℝ) := by
        rw [← Finset.mul_sum, hx, mul_one]

theorem aux649_le_quad_degMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : Audit.A6993.unitLen x) :
    (G.minDegree : ℝ) ≤ Audit.A6993.quadratic (G.degMatrix ℝ) x := by
  rw [aux649_quad_degMatrix G x]
  calc (G.minDegree : ℝ)
      = ∑ i, (G.minDegree : ℝ) * (x i) ^ 2 := by
        rw [← Finset.mul_sum, hx, mul_one]
    _ ≤ ∑ i, (G.degree i : ℝ) * (x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast G.minDegree_le_degree i) (sq_nonneg _)

theorem aux649_dim {V : Type*} [Fintype V] [DecidableEq V]
    (M N : Matrix V V ℝ) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (k : Fin (Fintype.card V)) :
    Fintype.card V <
      Module.finrank ℝ (aux646Span M hM
        (Finset.image (aux646Sigma V).symm (Finset.Iic k))) +
      Module.finrank ℝ (aux646Span N hN
        (Finset.image (aux646Sigma V).symm (Finset.Ici k))) := by
  rw [aux646_finrank_span, aux646_finrank_span,
    Finset.card_image_of_injective _ (aux646Sigma V).symm.injective,
    Finset.card_image_of_injective _ (aux646Sigma V).symm.injective,
    Fin.card_Iic, Fin.card_Ici]
  have hk := k.isLt
  omega

theorem prove_claim_8 : Audit.A6993.claim_8 := by
  intro V _ _ G _ alpha h0 h1 k
  have h1a : 0 ≤ 1 - alpha := by linarith
  constructor
  · obtain ⟨y, hyunit, hyp, hyq⟩ := aux649_exists_unit_mem_inf
      (aux646Span (G.adjMatrix ℝ) (Audit.A6993.adjMatrix_isHermitian G)
        (Finset.image (aux646Sigma V).symm (Finset.Iic k)))
      (aux646Span (Audit.A6993.aMatrix G alpha)
        (Audit.A6993.aMatrix_isHermitian G alpha)
        (Finset.image (aux646Sigma V).symm (Finset.Ici k)))
      (aux649_dim _ _ _ _ k)
    have hge : Audit.A6993.lambdaKAdj G k ≤
        Audit.A6993.quadratic (G.adjMatrix ℝ) y :=
      aux646_quad_ge _ (Audit.A6993.adjMatrix_isHermitian G) k hyunit hyp
    have hle : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y ≤
        Audit.A6993.lambdaKG G alpha k :=
      aux646_quad_le _ (Audit.A6993.aMatrix_isHermitian G alpha) k hyunit hyq
    have hdeg := aux649_le_quad_degMatrix G hyunit
    rw [aux649_quad_aMatrix G alpha y] at hle
    have hmul1 : alpha * (G.minDegree : ℝ) ≤
        alpha * Audit.A6993.quadratic (G.degMatrix ℝ) y :=
      mul_le_mul_of_nonneg_left hdeg h0
    have hmul2 : (1 - alpha) * Audit.A6993.lambdaKAdj G k ≤
        (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ) y :=
      mul_le_mul_of_nonneg_left hge h1a
    linarith
  · obtain ⟨y, hyunit, hyp, hyq⟩ := aux649_exists_unit_mem_inf
      (aux646Span (Audit.A6993.aMatrix G alpha)
        (Audit.A6993.aMatrix_isHermitian G alpha)
        (Finset.image (aux646Sigma V).symm (Finset.Iic k)))
      (aux646Span (G.adjMatrix ℝ) (Audit.A6993.adjMatrix_isHermitian G)
        (Finset.image (aux646Sigma V).symm (Finset.Ici k)))
      (aux649_dim _ _ _ _ k)
    have hge : Audit.A6993.lambdaKG G alpha k ≤
        Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y :=
      aux646_quad_ge _ (Audit.A6993.aMatrix_isHermitian G alpha) k hyunit hyp
    have hle : Audit.A6993.quadratic (G.adjMatrix ℝ) y ≤
        Audit.A6993.lambdaKAdj G k :=
      aux646_quad_le _ (Audit.A6993.adjMatrix_isHermitian G) k hyunit hyq
    have hdeg := aux649_quad_degMatrix_le G hyunit
    rw [aux649_quad_aMatrix G alpha y] at hge
    have hmul1 : alpha * Audit.A6993.quadratic (G.degMatrix ℝ) y ≤
        alpha * (G.maxDegree : ℝ) :=
      mul_le_mul_of_nonneg_left hdeg h0
    have hmul2 : (1 - alpha) * Audit.A6993.quadratic (G.adjMatrix ℝ) y ≤
        (1 - alpha) * Audit.A6993.lambdaKAdj G k :=
      mul_le_mul_of_nonneg_left hle h1a
    linarith

end Sub.S9722
