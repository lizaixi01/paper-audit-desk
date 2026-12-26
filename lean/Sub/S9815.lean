import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9815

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

theorem aux652_edge_eq_of_deg_sub_adj_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (h : Audit.A6993.quadratic (G.degMatrix ℝ) x =
      Audit.A6993.quadratic (G.adjMatrix ℝ) x)
    {i j : V} (hij : G.Adj i j) : x i = x j := by
  have hsum : (∑ a, ∑ b, (G.adjMatrix ℝ) a b * (x a - x b) ^ 2) = 0 := by
    have hd := aux652_deg_sub_adj G x
    rw [h, sub_self] at hd
    linarith
  have hterm : ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ,
      0 ≤ (G.adjMatrix ℝ) a b * (x a - x b) ^ 2 := by
    intro a _ b _
    exact mul_nonneg (aux652_adjMatrix_nonneg G a b) (sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => Finset.sum_nonneg (fun b hb => hterm a ha b hb))).mp hsum i
    (Finset.mem_univ i)
  have hijterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b hb => hterm i (Finset.mem_univ i) b hb)).mp hi j (Finset.mem_univ j)
  rw [aux652_adjMatrix_apply_adj G hij, one_mul] at hijterm
  have : x i - x j = 0 :=
    pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hijterm
  linarith

theorem aux652_const_of_connected {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) {x : V → ℝ}
    (hedge : ∀ i j : V, G.Adj i j → x i = x j) (i j : V) : x i = x j := by
  obtain ⟨p⟩ := hconn.preconnected i j
  induction p with
  | nil => rfl
  | cons hadj p ih => exact (hedge _ _ hadj).trans ih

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
  simp only [Pi.smul_apply, smul_eq_mul] at h
  linarith

theorem aux653_eigenvector_of_span {V : Type*} [Fintype V]
    [DecidableEq V] (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) {x : V → ℝ}
    (hxunit : Audit.A6993.unitLen x)
    (hx : x ∈ aux646Span M hM
      (Finset.image (aux646Sigma V).symm (Finset.Ici k)))
    (hquad : Audit.A6993.quadratic M x = hM.eigenvalues₀ k) :
    Matrix.mulVec M x = hM.eigenvalues₀ k • x := by
  have hsum : ∑ i, (aux645Coeff M hM x i) ^ 2 = 1 := by
    rw [aux645_coeff_sq_sum]
    exact hxunit
  have hzero : ∑ i, (hM.eigenvalues₀ k - hM.eigenvalues i) *
      (aux645Coeff M hM x i) ^ 2 = 0 := by
    have h1 : ∑ i, (hM.eigenvalues₀ k - hM.eigenvalues i) *
        (aux645Coeff M hM x i) ^ 2 =
        hM.eigenvalues₀ k * (∑ i, (aux645Coeff M hM x i) ^ 2) -
          ∑ i, hM.eigenvalues i * (aux645Coeff M hM x i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum, mul_one, ← aux645_quad_eq, hquad, sub_self]
  have hterm : ∀ i, (hM.eigenvalues₀ k - hM.eigenvalues i) *
      (aux645Coeff M hM x i) ^ 2 = 0 := by
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤
        (hM.eigenvalues₀ k - hM.eigenvalues i) *
          (aux645Coeff M hM x i) ^ 2 := by
      intro i _
      by_cases hi : i ∈ Finset.image (aux646Sigma V).symm (Finset.Ici k)
      · apply mul_nonneg _ (sq_nonneg _)
        rw [Finset.mem_image] at hi
        obtain ⟨j, hj, hji⟩ := hi
        rw [Finset.mem_Ici] at hj
        have hsig : aux646Sigma V i = j := by
          rw [← hji]
          simp
        have hle : hM.eigenvalues i ≤ hM.eigenvalues₀ k := by
          rw [aux646_eigenvalues_eq M hM i, hsig]
          exact hM.eigenvalues₀_antitone hj
        linarith
      · have hcoeff := aux646_coeff_eq_zero_of_mem_span M hM _ hx hi
        rw [hcoeff]
        simp
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i
      (Finset.mem_univ i)
  rw [aux645_mulVec_eq_sum M hM x]
  conv_rhs => rw [aux645_x_eq_sum M hM x]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases mul_eq_zero.mp (hterm i) with h | h
  · have hmu : hM.eigenvalues i = hM.eigenvalues₀ k := by linarith
    rw [hmu, smul_smul]
  · have hc : aux645Coeff M hM x i = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
    simp [hc]

theorem aux653_lambdaMax_eq_eigen0 {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hcard : 0 < Fintype.card V) :
    Audit.A6993.lambdaMax M = hM.eigenvalues₀ ⟨0, hcard⟩ := by
  rw [aux645_lambdaMax_eq M hM]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [aux646_eigenvalues_eq M hM i]
    apply hM.eigenvalues₀_antitone
    exact Fin.zero_le _
  · have hle := Finset.le_sup' hM.eigenvalues
      (Finset.mem_univ ((aux646Sigma V).symm ⟨0, hcard⟩))
    have heq : hM.eigenvalues ((aux646Sigma V).symm ⟨0, hcard⟩) =
        hM.eigenvalues₀ ⟨0, hcard⟩ := by
      rw [aux646_eigenvalues_eq]
      simp
    rw [heq] at hle
    exact hle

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

theorem prove_claim_3 : Audit.A6993.claim_3 := by
  intro V _ _ G _ alpha beta hα1 hβα hβ0 k
  have hcard : 0 < Fintype.card V := by
    have h := k.isLt
    omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp hcard
  obtain ⟨i0⟩ := ‹Nonempty V›
  have hα0 : 0 ≤ alpha := by linarith
  set p := aux646Span (Audit.A6993.aMatrix G beta)
    (Audit.A6993.aMatrix_isHermitian G beta)
    (Finset.image (aux646Sigma V).symm (Finset.Iic k)) with hpdef
  set q := aux646Span (Audit.A6993.aMatrix G alpha)
    (Audit.A6993.aMatrix_isHermitian G alpha)
    (Finset.image (aux646Sigma V).symm (Finset.Ici k)) with hqdef
  have hfinp : Module.finrank ℝ p = k.val + 1 := by
    rw [hpdef, aux646_finrank_span,
      Finset.card_image_of_injective _ (Equiv.injective _), Fin.card_Iic]
  have hfinq : Module.finrank ℝ q = Fintype.card V - k.val := by
    rw [hqdef, aux646_finrank_span,
      Finset.card_image_of_injective _ (Equiv.injective _), Fin.card_Ici]
  have hdim : Fintype.card V <
      Module.finrank ℝ p + Module.finrank ℝ q := by
    rw [hfinp, hfinq]
    have h := k.isLt
    omega
  obtain ⟨y, hyunit, hyp, hyq⟩ := aux649_exists_unit_mem_inf p q hdim
  have h1 : Audit.A6993.lambdaKG G beta k ≤
      Audit.A6993.quadratic (Audit.A6993.aMatrix G beta) y :=
    aux646_quad_ge _ _ k hyunit hyp
  have h2 : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y ≤
      Audit.A6993.lambdaKG G alpha k :=
    aux646_quad_le _ _ k hyunit hyq
  have hdiff : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y -
        Audit.A6993.quadratic (Audit.A6993.aMatrix G beta) y =
      (alpha - beta) * (Audit.A6993.quadratic (G.degMatrix ℝ) y -
        Audit.A6993.quadratic (G.adjMatrix ℝ) y) := by
    rw [aux652_quad_aMatrix_eq G alpha y,
      aux652_quad_aMatrix_eq G beta y]
    ring
  have h3 : Audit.A6993.quadratic (Audit.A6993.aMatrix G beta) y ≤
      Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y := by
    have hmul : 0 ≤ (alpha - beta) *
        (Audit.A6993.quadratic (G.degMatrix ℝ) y -
          Audit.A6993.quadratic (G.adjMatrix ℝ) y) :=
      mul_nonneg (by linarith)
        (sub_nonneg.mpr (aux652_quad_adj_le_deg G y))
    linarith
  constructor
  · linarith
  · intro hconn hnotreg
    by_contra hcon
    push_neg at hcon
    have hquadα : Audit.A6993.quadratic (Audit.A6993.aMatrix G alpha) y =
        Audit.A6993.lambdaKG G alpha k := le_antisymm h2 (by linarith)
    have hquadβ : Audit.A6993.quadratic (Audit.A6993.aMatrix G beta) y =
        Audit.A6993.lambdaKG G beta k := le_antisymm (by linarith) h1
    have hdeg_eq : Audit.A6993.quadratic (G.degMatrix ℝ) y =
        Audit.A6993.quadratic (G.adjMatrix ℝ) y := by
      have hmul0 : (alpha - beta) *
          (Audit.A6993.quadratic (G.degMatrix ℝ) y -
            Audit.A6993.quadratic (G.adjMatrix ℝ) y) = 0 := by
        rw [← hdiff, hquadα, hquadβ]
        have hle : Audit.A6993.lambdaKG G alpha k =
            Audit.A6993.lambdaKG G beta k := le_antisymm hcon (by linarith)
        rw [hle, sub_self]
      rcases mul_eq_zero.mp hmul0 with h | h
      · exfalso
        linarith
      · linarith
    have hedge : ∀ i j : V, G.Adj i j → y i = y j :=
      fun i j hij =>
        aux652_edge_eq_of_deg_sub_adj_eq_zero G hdeg_eq hij
    have hconst : ∀ i : V, y i = y i0 :=
      fun i => aux652_const_of_connected G hconn hedge i i0
    have hyne : y ≠ 0 := by
      intro hzero
      rw [hzero] at hyunit
      simp [Audit.A6993.unitLen] at hyunit
    have hcne : y i0 ≠ 0 := by
      intro hc
      apply hyne
      funext i
      rw [hconst i, hc]
      simp
    have hvecα : Audit.A6993.vectorFor (Audit.A6993.aMatrix G alpha)
        (Audit.A6993.lambdaKG G alpha k) y :=
      ⟨hyne, aux653_eigenvector_of_span _ _ k hyunit hyq hquadα⟩
    have hdegval : ∀ i : V, (G.degree i : ℝ) =
        Audit.A6993.lambdaKG G alpha k := by
      intro i
      have hrow := aux653_row_eq G alpha _ hvecα i
      have hsum : (∑ j ∈ G.neighborFinset i, y j) =
          (G.degree i : ℝ) * y i0 := by
        rw [Finset.sum_congr rfl (fun j _ => hconst j), Finset.sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      rw [hconst i, hsum] at hrow
      have hid : alpha * (G.degree i : ℝ) * y i0 +
          (1 - alpha) * ((G.degree i : ℝ) * y i0) =
          (G.degree i : ℝ) * y i0 := by ring
      rw [hid] at hrow
      exact mul_right_cancel₀ hcne hrow.symm
    have hreg : G.IsRegularOfDegree (G.degree i0) := by
      intro i
      have hcast : (G.degree i : ℝ) = (G.degree i0 : ℝ) := by
        rw [hdegval i, hdegval i0]
      exact_mod_cast hcast
    have hkne : k.val ≠ 0 := by
      intro hk0
      exact hnotreg ⟨hk0, G.degree i0, hreg⟩
    have hdlamα : Audit.A6993.lambdaKG G alpha k =
        (G.degree i0 : ℝ) := (hdegval i0).symm
    have hdlamβ : Audit.A6993.lambdaKG G beta k =
        (G.degree i0 : ℝ) := by
      have hle : Audit.A6993.lambdaKG G alpha k =
          Audit.A6993.lambdaKG G beta k := le_antisymm hcon (by linarith)
      rw [← hle, hdlamα]
    set q2 := aux646Span (G.adjMatrix ℝ)
      (Audit.A6993.adjMatrix_isHermitian G)
      (Finset.image (aux646Sigma V).symm (Finset.Ici k)) with hq2def
    have hfinq2 : Module.finrank ℝ q2 = Fintype.card V - k.val := by
      rw [hq2def, aux646_finrank_span,
        Finset.card_image_of_injective _ (Equiv.injective _), Fin.card_Ici]
    have hdim2 : Fintype.card V <
        Module.finrank ℝ p + Module.finrank ℝ q2 := by
      rw [hfinp, hfinq2]
      have h := k.isLt
      omega
    obtain ⟨y2, hy2unit, hy2p, hy2q⟩ :=
      aux649_exists_unit_mem_inf p q2 hdim2
    have hbeta2 : Audit.A6993.lambdaKG G beta k ≤
        Audit.A6993.quadratic (Audit.A6993.aMatrix G beta) y2 :=
      aux646_quad_ge _ _ k hy2unit hy2p
    have hadj2 : Audit.A6993.quadratic (G.adjMatrix ℝ) y2 ≤
        Audit.A6993.lambdaKAdj G k :=
      aux646_quad_le _ _ k hy2unit hy2q
    have hdeg2 : Audit.A6993.quadratic (G.degMatrix ℝ) y2 =
        (G.degree i0 : ℝ) := aux653_quad_deg_regular G hreg hy2unit
    have hbound : (G.degree i0 : ℝ) ≤
        beta * (G.degree i0 : ℝ) +
          (1 - beta) * Audit.A6993.lambdaKAdj G k := by
      have hexp := aux652_quad_aMatrix_eq G beta y2
      rw [hdeg2] at hexp
      have hmul : (1 - beta) * Audit.A6993.quadratic (G.adjMatrix ℝ) y2 ≤
          (1 - beta) * Audit.A6993.lambdaKAdj G k :=
        mul_le_mul_of_nonneg_left hadj2 (by linarith)
      linarith
    have hd_le_ladj : (G.degree i0 : ℝ) ≤ Audit.A6993.lambdaKAdj G k := by
      by_contra hlt2
      push_neg at hlt2
      have hmul : (1 - beta) * Audit.A6993.lambdaKAdj G k <
          (1 - beta) * (G.degree i0 : ℝ) :=
        mul_lt_mul_of_pos_left hlt2 (by linarith)
      linarith
    have hbasis_quad : ∀ j : Fin (Fintype.card V),
        Audit.A6993.quadratic (G.adjMatrix ℝ)
            ((Audit.A6993.adjMatrix_isHermitian G).eigenvectorBasis
              ((aux646Sigma V).symm j)).ofLp =
          Audit.A6993.lambdaKAdj G j := by
      intro j
      rw [aux645_basis_quad]
      show (Audit.A6993.adjMatrix_isHermitian G).eigenvalues
          ((aux646Sigma V).symm j) = _
      rw [aux646_eigenvalues_eq]
      simp [Audit.A6993.lambdaKAdj]
    have hbasis_unit : ∀ j : Fin (Fintype.card V),
        Audit.A6993.unitLen
          ((Audit.A6993.adjMatrix_isHermitian G).eigenvectorBasis
            ((aux646Sigma V).symm j)).ofLp :=
      fun j => aux645_basis_unit _ _ _
    have hladj_le_d : ∀ j : Fin (Fintype.card V),
        Audit.A6993.lambdaKAdj G j ≤ (G.degree i0 : ℝ) := by
      intro j
      have hle := aux652_quad_adj_le_deg G
        ((Audit.A6993.adjMatrix_isHermitian G).eigenvectorBasis
          ((aux646Sigma V).symm j)).ofLp
      rw [hbasis_quad j,
        aux653_quad_deg_regular G hreg (hbasis_unit j)] at hle
      exact hle
    have hladjk : Audit.A6993.lambdaKAdj G k = (G.degree i0 : ℝ) :=
      le_antisymm (hladj_le_d k) hd_le_ladj
    have hladj0 : Audit.A6993.lambdaKAdj G ⟨0, hcard⟩ =
        (G.degree i0 : ℝ) := by
      apply le_antisymm (hladj_le_d _)
      set c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹ with hcdef
      have hc2 : c ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
        rw [hcdef, inv_pow, Real.sq_sqrt (by positivity)]
      have hy0unit : Audit.A6993.unitLen (fun _ : V => c) := by
        unfold Audit.A6993.unitLen
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc2]
        exact mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard))
      have hquad0 : Audit.A6993.quadratic (G.adjMatrix ℝ)
          (fun _ : V => c) = (G.degree i0 : ℝ) := by
        rw [aux652_quad_adjMatrix]
        have hinner : ∀ i : V,
            (∑ j, (G.adjMatrix ℝ) i j * c * c) =
              (G.degree i0 : ℝ) * c ^ 2 := by
          intro i
          have h1 : (∑ j, (G.adjMatrix ℝ) i j * c * c) =
              (∑ j, (G.adjMatrix ℝ) i j) * c ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [h1, aux652_sum_adjMatrix_row G i, hreg i]
        rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hc2, mul_comm (G.degree i0 : ℝ)
            (Fintype.card V : ℝ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀
            (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard)), one_mul]
      have hle := aux645_quad_le_lambdaMax (G.adjMatrix ℝ)
        (Audit.A6993.adjMatrix_isHermitian G) (fun _ : V => c) hy0unit
      rw [hquad0, aux653_lambdaMax_eq_eigen0 _ _ hcard] at hle
      exact hle
    set b0 := ((Audit.A6993.adjMatrix_isHermitian G).eigenvectorBasis
      ((aux646Sigma V).symm ⟨0, hcard⟩)).ofLp with hb0def
    set bk := ((Audit.A6993.adjMatrix_isHermitian G).eigenvectorBasis
      ((aux646Sigma V).symm k)).ofLp with hbkdef
    have hconst_of : ∀ (b : V → ℝ) (j : Fin (Fintype.card V)),
        b = ((Audit.A6993.adjMatrix_isHermitian G).eigenvectorBasis
          ((aux646Sigma V).symm j)).ofLp →
        Audit.A6993.lambdaKAdj G j = (G.degree i0 : ℝ) →
        ∀ i : V, b i = b i0 := by
      intro b j hb hj i
      have hdeg_eq_b : Audit.A6993.quadratic (G.degMatrix ℝ) b =
          Audit.A6993.quadratic (G.adjMatrix ℝ) b := by
        rw [hb, aux653_quad_deg_regular G hreg (hbasis_unit j),
          hbasis_quad j, hj]
      have hedge_b : ∀ a e : V, G.Adj a e → b a = b e :=
        fun a e hae =>
          aux652_edge_eq_of_deg_sub_adj_eq_zero G hdeg_eq_b hae
      exact aux652_const_of_connected G hconn hedge_b i i0
    have hb0const := hconst_of b0 ⟨0, hcard⟩ rfl hladj0
    have hbkconst := hconst_of bk k rfl hladjk
    have hb0ne : b0 i0 ≠ 0 := by
      intro hc
      have hunit := hbasis_unit ⟨0, hcard⟩
      rw [← hb0def] at hunit
      unfold Audit.A6993.unitLen at hunit
      have hall : ∀ i : V, b0 i = 0 := by
        intro i
        rw [hb0const i, hc]
      simp [hall] at hunit
    have hbkne : bk i0 ≠ 0 := by
      intro hc
      have hunit := hbasis_unit k
      rw [← hbkdef] at hunit
      unfold Audit.A6993.unitLen at hunit
      have hall : ∀ i : V, bk i = 0 := by
        intro i
        rw [hbkconst i, hc]
      simp [hall] at hunit
    have hdot : aux645Dot b0 bk = 0 := by
      rw [hb0def, hbkdef, aux645_dot_basis_basis]
      have hne : (aux646Sigma V).symm ⟨0, hcard⟩ ≠
          (aux646Sigma V).symm k := by
        intro h
        have h2 := (aux646Sigma V).symm.injective h
        apply hkne
        have h3 := congrArg Fin.val h2
        exact h3.symm
      rw [if_neg hne]
    have hdot2 : aux645Dot b0 bk =
        (Fintype.card V : ℝ) * (b0 i0 * bk i0) := by
      unfold aux645Dot
      rw [Finset.sum_congr rfl (fun i _ => by
        rw [hb0const i, hbkconst i]), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hdot2] at hdot
    rcases mul_eq_zero.mp hdot with h | h
    · have hcardne : (Fintype.card V : ℝ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hcard
      exact hcardne h
    · rcases mul_eq_zero.mp h with h | h
      · exact hb0ne h
      · exact hbkne h

end Sub.S9815
