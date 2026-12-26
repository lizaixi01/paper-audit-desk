import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9792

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

theorem aux653_quad_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} {y : V → ℝ}
    (hy : Audit.A6993.unitLen y)
    (hterm : ∀ i : V, (G.degree i : ℝ) * (y i) ^ 2 ≤ (t : ℝ) * (y i) ^ 2) :
    Audit.A6993.quadratic (G.degMatrix ℝ) y ≤ (t : ℝ) := by
  rw [aux652_quad_degMatrix G y]
  calc (∑ i, (G.degree i : ℝ) * (y i) ^ 2)
      ≤ ∑ i, (t : ℝ) * (y i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (t : ℝ) := by
        rw [← Finset.mul_sum]
        have h1 : ∑ i, (y i) ^ 2 = 1 := hy
        rw [h1, mul_one]

theorem aux653_card_high_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Fin (Fintype.card V)) :
    (Finset.univ.filter
      (fun i => Audit.A6993.degreeK G k < G.degree i)).card ≤ k.val := by
  set L := Audit.A6993.degreeList G with hL
  set t := Audit.A6993.degreeK G k with htdef
  have hlen : L.length = Fintype.card V := Audit.A6993.degreeList_length G
  have hklt : k.val < L.length := by
    rw [hlen]
    exact k.isLt
  have ht : t = L[k.val]'hklt := by
    simp only [htdef, Audit.A6993.degreeK, List.get_eq_getElem, hL]
    congr 1
    have cast_val : ∀ {n m : ℕ} (h : Fin n = Fin m) (i : Fin m),
        ((h.mpr i : Fin n) : ℕ) = i.val := by
      intro n m h i
      have hnm : n = m := by
        have hc := congrArg Nat.card h
        simpa using hc
      subst hnm
      cases h
      rfl
    exact cast_val _ k
  have hsorted : L.Pairwise (fun a b => b ≤ a) := by
    rw [hL]
    unfold Audit.A6993.degreeList
    exact Multiset.pairwise_sort _ _
  have hdrop : ∀ x ∈ L.drop k.val, x ≤ t := by
    intro x hx
    obtain ⟨i, hi_len, hi⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hi_len
    have hxi : x = L[k.val + i]'(by omega) := by
      rw [List.getElem_drop] at hi
      exact hi.symm
    rw [hxi, ht]
    by_cases hik : i = 0
    · simp [hik]
    · have hlt : k.val < k.val + i := by omega
      have hrel := hsorted.rel_get_of_lt (a := ⟨k.val, hklt⟩)
        (b := ⟨k.val + i, by omega⟩) hlt
      simpa [List.get_eq_getElem] using hrel
  have hfilter : (L.filter (fun d => t < d)).length ≤ k.val := by
    have hsplit : L.filter (fun d => t < d) =
        (L.take k.val).filter (fun d => t < d) ++
          (L.drop k.val).filter (fun d => t < d) := by
      rw [← List.filter_append, List.take_append_drop]
    have hnil : (L.drop k.val).filter (fun d => t < d) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [decide_eq_true_eq]
      exact not_lt.mpr (hdrop x hx)
    rw [hsplit, hnil, List.append_nil]
    exact le_trans (List.length_filter_le _ _) (by
      rw [List.length_take]
      exact Nat.min_le_left _ _)
  have hcard : (Finset.univ.filter
        (fun i => t < G.degree i)).card =
      (L.filter (fun d => t < d)).length := by
    have hcoe : ((L.filter (fun d => t < d) : List ℕ) : Multiset ℕ) =
        ((Finset.univ.filter (fun i => t < G.degree i)).val).map
          (fun v => G.degree v) := by
      rw [← Multiset.filter_coe]
      have hLcoe : (L : Multiset ℕ) =
          Finset.univ.val.map (fun v => G.degree v) := by
        rw [hL]
        unfold Audit.A6993.degreeList
        rw [Multiset.sort_eq]
      rw [hLcoe, Multiset.filter_map]
      rfl
    calc (Finset.univ.filter (fun i => t < G.degree i)).card
        = ((Finset.univ.filter (fun i => t < G.degree i)).val.map
            (fun v => G.degree v)).card := by
          rw [Multiset.card_map, Finset.card_def]
      _ = ((L.filter (fun d => t < d) : List ℕ) : Multiset ℕ).card := by
          rw [hcoe]
      _ = (L.filter (fun d => t < d)).length := Multiset.coe_card _
  rw [hcard]
  exact hfilter

theorem prove_claim_7 : Audit.A6993.claim_7 := by
  intro V _ _ _ G _ alpha h0 h1
  constructor
  · intro k
    set t := Audit.A6993.degreeK G k with htdef
    set S := Finset.univ.filter (fun i => G.degree i ≤ t) with hSdef
    have hhigh := aux653_card_high_le G k
    rw [← htdef] at hhigh
    have hScard : S.card + (Finset.univ.filter
        (fun i => t < G.degree i)).card = Fintype.card V := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun i => G.degree i ≤ t)
      have hcong : Finset.univ.filter (fun i => ¬ G.degree i ≤ t) =
          Finset.univ.filter (fun i => t < G.degree i) := by
        apply Finset.filter_congr
        intro i _
        simp [not_le]
      rw [hcong] at h
      rw [Finset.card_univ] at h
      exact h
    set p := Submodule.span ℝ
      ((fun i => (Pi.single i (1 : ℝ) : V → ℝ)) '' (↑S : Set V)) with hpdef
    set q := aux646Span (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.aMatrix_isHermitian G alpha)
      (Finset.image (aux646Sigma V).symm (Finset.Iic k)) with hqdef
    have hfinp : Module.finrank ℝ p = S.card := by
      have hli : LinearIndependent ℝ
          (fun i : S => (Pi.single i.val (1 : ℝ) : V → ℝ)) := by
        have h1 : LinearIndependent ℝ
            (fun i : S => Pi.basisFun ℝ V i.val) :=
          (Pi.basisFun ℝ V).linearIndependent.comp
            (fun i : S => i.val) Subtype.val_injective
        have h2 : (fun i : S => Pi.basisFun ℝ V i.val) =
            (fun i : S => (Pi.single i.val (1 : ℝ) : V → ℝ)) := by
          funext i
          rw [Pi.basisFun_apply]
        rw [h2] at h1
        exact h1
      have hrange : Set.range (fun i : S => (Pi.single i.val (1 : ℝ) : V → ℝ)) =
          (fun i => (Pi.single i (1 : ℝ) : V → ℝ)) '' (↑S : Set V) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.val, i.property, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, rfl⟩
      rw [hpdef, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    have hfinq : Module.finrank ℝ q = k.val + 1 := by
      rw [hqdef, aux646_finrank_span,
        Finset.card_image_of_injective _
          (Equiv.injective _), Fin.card_Iic]
    have hdim : Fintype.card V <
        Module.finrank ℝ p + Module.finrank ℝ q := by
      rw [hfinp, hfinq]
      omega
    obtain ⟨y, hyunit, hyp, hyq⟩ := aux649_exists_unit_mem_inf p q hdim
    have hlam : Audit.A6993.lambdaKG G alpha k ≤
        Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y :=
      aux646_quad_ge (Audit.A6993.aMatrix G alpha)
        (Audit.A6993.aMatrix_isHermitian G alpha) k hyunit hyq
    have hsupp : ∀ i : V, t < G.degree i → y i = 0 := by
      intro i hi
      have hiS : i ∉ S := by
        rw [hSdef]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_le.mpr hi
      have hmem : y ∈ Submodule.span ℝ
          ((fun j => (Pi.single j (1 : ℝ) : V → ℝ)) '' (↑S : Set V)) := hyp
      have key : ∀ z ∈ Submodule.span ℝ
          ((fun j => (Pi.single j (1 : ℝ) : V → ℝ)) '' (↑S : Set V)),
          z i = 0 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
            obtain ⟨j, hj, rfl⟩ := hz
            have hij : i ≠ j := by
              rintro rfl
              exact hiS (Finset.mem_coe.mp hj)
            simp [Pi.single_apply, hij]
        | zero => simp
        | add z w _ _ ihz ihw => simp only [Pi.add_apply, ihz, ihw, add_zero]
        | smul c z _ ihz => simp only [Pi.smul_apply, smul_eq_mul, ihz, mul_zero]
      exact key y hmem
    have hdeg : Audit.A6993.quadratic (G.degMatrix ℝ) y ≤ (t : ℝ) := by
      apply aux653_quad_deg_le G hyunit
      intro i
      by_cases hi : G.degree i ≤ t
      · exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hi) (sq_nonneg _)
      · have hyi : y i = 0 := hsupp i (not_le.mp hi)
        rw [hyi]
        simp
    have hquad := aux652_quad_aMatrix_le_deg G h0 h1 y
    linarith
  · obtain ⟨y, hyunit, hyquad⟩ := aux645_exists_maximizer
      (Audit.A6993.aMatrix G alpha)
      (Audit.A6993.aMatrix_isHermitian G alpha)
    have hdeg : Audit.A6993.quadratic (G.degMatrix ℝ) y ≤
        (G.maxDegree : ℝ) := by
      apply aux653_quad_deg_le G hyunit
      intro i
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast G.degree_le_maxDegree i) (sq_nonneg _)
    have hquad := aux652_quad_aMatrix_le_deg G h0 h1 y
    unfold Audit.A6993.lambdaMaxG
    linarith

end Sub.S9792
