import Mathlib
import Audit.A8889
import Audit.A8889s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9419

open Finset Matrix Audit.A8889

set_option maxHeartbeats 1000000 in
/-- A-矩阵：对角 a·deg(i)（邻居 filter 计数），邻接处 1-a，其余 0。
与第二版 aMatrix/delMatrix 逐元一致。 -/
noncomputable def matOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then a * ((univ.filter fun w => G.Adj i w).card : ℝ)
    else if G.Adj i j then 1 - a else 0

set_option maxHeartbeats 1000000 in
def w518_IsEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : ℝ) : Prop :=
  ∃ v : V → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v

set_option maxHeartbeats 1000000 in
def w518_IsLeastEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : ℝ) : Prop :=
  w518_IsEigenvalue M μ ∧ ∀ ν : ℝ, w518_IsEigenvalue M ν → μ ≤ ν

set_option maxHeartbeats 1000000 in
lemma w518_mass30_nonneg {n : ℕ} (x : V30 n) : 0 ≤ mass30 x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

set_option maxHeartbeats 1000000 in
lemma w518_mass30_pos {n : ℕ} {x : V30 n} (hx : x ≠ 0) : 0 < mass30 x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  apply Finset.sum_pos' (fun j _ => sq_nonneg (x j))
  exact ⟨i, Finset.mem_univ i, by positivity⟩


set_option maxHeartbeats 1000000 in
lemma w518_isHermitian_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact (hM.apply j i).symm

set_option maxHeartbeats 1000000 in
lemma w518_eigenvalue_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (i : V) :
    w518_IsEigenvalue M ((w518_isHermitian_of_isSymm hM).eigenvalues i) := by
  set hA := w518_isHermitian_of_isSymm hM with hAdef
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, hA.mulVec_eigenvectorBasis i⟩
  intro h
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hzero : hA.eigenvectorBasis i = 0 := by
    have h2 := congrArg (WithLp.toLp 2) h
    simpa using h2
  rw [hzero] at hnorm
  simp at hnorm

set_option maxHeartbeats 1000000 in
lemma w518_spectral_quad {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) :
    ∃ (lam : V → ℝ) (y : V → ℝ), (∀ i, w518_IsEigenvalue M (lam i))
      ∧ (∑ i, x i ^ 2) = ∑ i, y i ^ 2
      ∧ (∑ i, x i * M.mulVec x i) = ∑ i, lam i * y i ^ 2 := by
  classical
  set hA := w518_isHermitian_of_isSymm hM with hAdef
  set b := hA.eigenvectorBasis with hbdef
  set xhat : EuclideanSpace ℝ V := WithLp.toLp 2 x with hxhat
  refine ⟨hA.eigenvalues, fun i => inner ℝ (b i) xhat, ?_, ?_, ?_⟩
  · intro i
    exact w518_eigenvalue_eigenvalues hM i
  · calc (∑ i, x i ^ 2) = ‖xhat‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          apply Finset.sum_congr rfl
          intro i _
          simp [hxhat, Real.norm_eq_abs, sq_abs]
      _ = ∑ i, inner ℝ xhat (b i) ^ 2 := (b.sum_sq_inner_left xhat).symm
      _ = ∑ i, inner ℝ (b i) xhat ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_comm]
  · have hgen : ∀ z : EuclideanSpace ℝ V,
        (Matrix.toEuclideanLin M z).ofLp = M.mulVec z.ofLp := by
      intro z
      ext i
      simp [Matrix.toEuclideanLin]
    have hinner : (∑ i, x i * M.mulVec x i)
        = inner ℝ xhat (Matrix.toEuclideanLin M xhat) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, hgen]
      simp [dotProduct, mul_comm, hxhat]
    have hTb : ∀ i, Matrix.toEuclideanLin M (b i)
        = hA.eigenvalues i • b i := by
      intro i
      have h := hA.mulVec_eigenvectorBasis i
      ext k
      have hk := congrFun (hgen (b i)) k
      rw [hk]
      exact congrFun h k
    rw [hinner]
    have hx : xhat = ∑ i, inner ℝ (b i) xhat • b i := by
      conv_lhs => rw [← b.sum_repr xhat]
      apply Finset.sum_congr rfl
      intro i _
      rw [b.repr_apply_apply]
    have hTx : Matrix.toEuclideanLin M xhat
        = ∑ i, (hA.eigenvalues i * inner ℝ (b i) xhat) • b i := by
      conv_lhs => rw [hx]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hTb i, smul_smul, mul_comm]
    rw [hTx]
    nth_rewrite 1 [hx]
    calc inner ℝ (∑ i, inner ℝ (b i) xhat • b i)
          (∑ i, (hA.eigenvalues i * inner ℝ (b i) xhat) • b i)
        = ∑ i, inner ℝ (b i) xhat
            * (hA.eigenvalues i * inner ℝ (b i) xhat) := by
          simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
            orthonormal_iff_ite.mp b.orthonormal]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i, hA.eigenvalues i * inner ℝ (b i) xhat ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          ring

set_option maxHeartbeats 1000000 in
lemma w518_least_psd {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) {μ : ℝ}
    (hμ : w518_IsLeastEigenvalue M μ) (x : V → ℝ) :
    μ * (∑ i, x i ^ 2) ≤ ∑ i, x i * M.mulVec x i := by
  obtain ⟨lam, y, heig, hmass, hquad⟩ := w518_spectral_quad hM x
  rw [hquad, hmass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hμ.2 (lam i) (heig i)) (sq_nonneg _)


set_option maxHeartbeats 1000000 in
lemma w518_exists_least_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm) :
    ∃ μ, w518_IsLeastEigenvalue M μ := by
  classical
  set hA := w518_isHermitian_of_isSymm hM with hAdef
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues
    ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  refine ⟨hA.eigenvalues i0, ?_, ?_⟩
  · exact w518_eigenvalue_eigenvalues hM i0
  · intro ν hν
    obtain ⟨v, hv0, hv⟩ := hν
    have hHas : Module.End.HasEigenvalue (Matrix.toLin' M) ν :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by
          rw [Matrix.toLin'_apply]; exact hv), hv0⟩
    have hspec : ν ∈ spectrum ℝ M := by
      have h := hHas.mem_spectrum
      rwa [Matrix.spectrum_toLin'] at h
    rw [hA.spectrum_real_eq_range_eigenvalues] at hspec
    obtain ⟨j, rfl⟩ := hspec
    exact hi0 j (Finset.mem_univ j)


set_option maxHeartbeats 1000000 in
lemma w518_matOf_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) : (matOf G a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matOf]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji, G.adj_comm]

set_option maxHeartbeats 1000000 in
lemma w518_q30_eq_quad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (x : V30 n) :
    q30 G a x = ∑ i, x i * (matOf G a).mulVec x i := by
  unfold q30
  apply Finset.sum_congr rfl
  intro i _
  have hdeg : ((univ.filter fun w => G.Adj i w).card : ℝ)
      = ∑ j, if G.Adj i j then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  calc (∑ j, if G.Adj i j then a * x i ^ 2 + (1 - a) * x i * x j else 0)
      = (∑ j, if G.Adj i j then a * x i ^ 2 else 0)
        + ∑ j, if G.Adj i j then (1 - a) * x i * x j else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
    _ = a * x i ^ 2 * ((univ.filter fun w => G.Adj i w).card : ℝ)
        + ∑ j, if G.Adj i j then (1 - a) * x i * x j else 0 := by
        congr 1
        rw [hdeg, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
    _ = x i * (matOf G a).mulVec x i := by
        symm
        show x i * (∑ j, matOf G a i j * x j) = _
        rw [Finset.mul_sum]
        have hterm : ∀ j : Fin n, x i * (matOf G a i j * x j)
            = (if j = i then a * x i ^ 2 * ((univ.filter fun w => G.Adj i w).card : ℝ)
                else 0)
              + (if G.Adj i j then (1 - a) * x i * x j else 0) := by
          intro j
          simp only [matOf]
          by_cases hji : j = i
          · subst hji
            simp
            ring
          · have hij : i ≠ j := fun h => hji h.symm
            by_cases hadj : G.Adj i j <;> simp [hij, hji, hadj] <;> ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
        simp

set_option maxHeartbeats 1000000 in
lemma w518_quad_eigen {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {x : Fin n → ℝ} (hx : M.mulVec x = μ • x) :
    (∑ i, x i * M.mulVec x i) = μ * ∑ i, x i ^ 2 := by
  rw [hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply]
  ring

set_option maxHeartbeats 1000000 in
/-- 对称矩阵的谱下确界是最小特征值：有特征向量、Rayleigh 下界、
且 ≤ 任一特征值。 -/
lemma w518_sInf_least {n : ℕ} [Nonempty (Fin n)] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ M.mulVec x = sInf (spectrum ℝ M) • x
      ∧ (∀ ν : ℝ, w518_IsEigenvalue M ν → sInf (spectrum ℝ M) ≤ ν)
      ∧ ∀ y : Fin n → ℝ, sInf (spectrum ℝ M) * (∑ i, y i ^ 2)
          ≤ ∑ i, y i * M.mulVec y i := by
  obtain ⟨μ, hμ⟩ := w518_exists_least_eigenvalue hM
  have hμmem : μ ∈ spectrum ℝ M := by
    obtain ⟨v, hv0, hv⟩ := hμ.1
    have hHas : Module.End.HasEigenvalue (Matrix.toLin' M) μ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by
          rw [Matrix.toLin'_apply]; exact hv), hv0⟩
    have h := hHas.mem_spectrum
    rwa [Matrix.spectrum_toLin'] at h
  have hμle : ∀ ν ∈ spectrum ℝ M, μ ≤ ν := by
    intro ν hν
    have hA := w518_isHermitian_of_isSymm hM
    rw [hA.spectrum_real_eq_range_eigenvalues] at hν
    obtain ⟨j, rfl⟩ := hν
    exact hμ.2 _ (w518_eigenvalue_eigenvalues hM j)
  have hsInf : sInf (spectrum ℝ M) = μ :=
    le_antisymm (csInf_le ⟨μ, hμle⟩ hμmem)
      (le_csInf ⟨μ, hμmem⟩ hμle)
  obtain ⟨x, hx0, hx⟩ := hμ.1
  refine ⟨x, hx0, by rw [hsInf]; exact hx, ?_, ?_⟩
  · intro ν hν
    rw [hsInf]
    exact hμ.2 ν hν
  · intro y
    rw [hsInf]
    exact w518_least_psd hM hμ y

set_option maxHeartbeats 1000000 in
lemma w518_mulVec_matOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (matOf G a).mulVec x i
      = a * ((univ.filter fun w => G.Adj i w).card : ℝ) * x i
        + (1 - a) * ∑ j ∈ univ.filter (fun w => G.Adj i w), x j := by
  show (∑ j, matOf G a i j * x j) = _
  have hterm : ∀ j : Fin n, matOf G a i j * x j
      = (if j = i then a * ((univ.filter fun w => G.Adj i w).card : ℝ) * x i else 0)
        + (if G.Adj i j then (1 - a) * x j else 0) := by
    intro j
    simp only [matOf]
    by_cases hji : j = i
    · subst hji
      simp
    · have hij : i ≠ j := fun h => hji h.symm
      by_cases hadj : G.Adj i j <;> simp [hij, hji, hadj]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [mul_assoc]

set_option maxHeartbeats 1000000 in
/-- 完整平衡二部的谱下确界 = best30。
下界用 completeValue30 的 lower30 作用于最小特征向量；
上界用 scalar30 的两值向量直接验为特征向量（值 val30 = best30）。 -/
lemma w518_sInf_matOf_complete {n : ℕ} (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hs : both30 S) (hg : fullB30 S G) (hbal : bal30 S.card Sᶜ.card)
    (a : ℝ) (ha : 1 / 2 < a) (hb : a < 1) :
    sInf (spectrum ℝ (matOf G a)) = best30 n a := by
  classical
  obtain ⟨i0, hi0⟩ := hs.1
  haveI : Nonempty (Fin n) := ⟨i0⟩
  have hval : val30 a S.card Sᶜ.card = best30 n a := by
    have h := balance30 a ha (bcard30 S)
    exact le_antisymm h.1 (h.2.mpr hbal)
  have hlower := (completeValue30 S G hs hg a ha hb).1
  obtain ⟨x, hx0, hxeig, hleast, -⟩ := w518_sInf_least (w518_matOf_isSymm G a)
  have hmass : 0 < mass30 x := w518_mass30_pos hx0
  have hge : best30 n a ≤ sInf (spectrum ℝ (matOf G a)) := by
    have h1 := hlower x
    rw [hval, w518_q30_eq_quad, w518_quad_eigen hxeig] at h1
    have h2 : mass30 x = ∑ i, x i ^ 2 := rfl
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 (by rw [← h2]; exact hmass)
  have hle : sInf (spectrum ℝ (matOf G a)) ≤ best30 n a := by
    obtain ⟨u, v, hu, hv, e, f⟩ := scalar30 (Finset.card_pos.mpr hs.1)
      (Finset.card_pos.mpr hs.2) a ha hb
    set y : Fin n → ℝ := fun i => if i ∈ S then u else -v with hydef
    have hy0 : y ≠ 0 := by
      intro h
      have hcon := congrFun h i0
      simp only [hydef, Pi.zero_apply, if_pos hi0] at hcon
      exact ne_of_gt hu hcon
    have heig : (matOf G a).mulVec y = val30 a S.card Sᶜ.card • y := by
      funext i
      rw [w518_mulVec_matOf]
      have hfilter : univ.filter (fun w => G.Adj i w) = if i ∈ S then Sᶜ else S := by
        ext w
        simp only [mem_filter, mem_univ, true_and, hg i w, across30,
          Finset.mem_compl]
        by_cases hi : i ∈ S <;> simp [hi]
      by_cases hi : i ∈ S
      · rw [hfilter, if_pos hi]
        have hsum : (∑ j ∈ Sᶜ, y j) = (Sᶜ.card : ℝ) * (-v) := by
          have hcong : (∑ j ∈ Sᶜ, y j) = ∑ _j ∈ Sᶜ, (-v) :=
            Finset.sum_congr rfl (fun j hj => by
              simp only [hydef, if_neg (Finset.mem_compl.mp hj)])
          rw [hcong, Finset.sum_const, nsmul_eq_mul]
        have hyi : y i = u := if_pos hi
        rw [hsum, hyi]
        simp only [Pi.smul_apply, hyi, smul_eq_mul]
        linear_combination e
      · rw [hfilter, if_neg hi]
        have hsum : (∑ j ∈ S, y j) = (S.card : ℝ) * u := by
          have hcong : (∑ j ∈ S, y j) = ∑ _j ∈ S, u :=
            Finset.sum_congr rfl (fun j hj => by
              simp only [hydef, if_pos hj])
          rw [hcong, Finset.sum_const, nsmul_eq_mul]
        have hyi : y i = -v := if_neg hi
        rw [hsum, hyi]
        simp only [Pi.smul_apply, hyi, smul_eq_mul]
        linear_combination -f
    have := hleast _ ⟨y, hy0, heig⟩
    rwa [hval] at this
  exact le_antisymm hle hge

set_option maxHeartbeats 1000000 in
/-- 中间谱命题：任意平衡分割删一边后谱下确界 < best30。 -/
def Spec10 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)), bal30 S.card Sᶜ.card →
    ∀ u v, u ∈ S → v ∉ S →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ i j, G.Adj i j ↔ across30 S i j
        ∧ ¬ (i = u ∧ j = v) ∧ ¬ (i = v ∧ j = u)) →
      ∀ a : ℝ, 1 / 2 < a → a < 1 →
        sInf (spectrum ℝ (matOf G a)) < best30 n a

set_option maxHeartbeats 1000000 in
lemma w518_spec10_of_claim10 (h : Audit.A8889.claim_10) : Spec10 := by
  intro n S bal u v hu hv G _ hg a ha hb
  haveI : Nonempty (Fin n) := ⟨u⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hx0, hxq⟩ := h n S bal u v hu hv G hg a ha hb
  obtain ⟨-, -, -, -, hray⟩ := w518_sInf_least (w518_matOf_isSymm G a)
  have h1 := hray x
  rw [← w518_q30_eq_quad] at h1
  have hmass : mass30 x = ∑ i, x i ^ 2 := rfl
  have h2 : best30 n a * mass30 x ≤ sInf (spectrum ℝ (matOf G a)) * mass30 x :=
    mul_le_mul_of_nonneg_right hlt (w518_mass30_nonneg x)
  rw [hmass] at h2 hxq
  linarith

set_option maxHeartbeats 1000000 in
lemma w518_claim10_of_spec10 (h : Spec10) : Audit.A8889.claim_10 := by
  intro n S bal u v hu hv G _ hg a ha hb
  haveI : Nonempty (Fin n) := ⟨u⟩
  have hlt := h n S bal u v hu hv G hg a ha hb
  obtain ⟨x, hx0, hxeig, -, -⟩ := w518_sInf_least (w518_matOf_isSymm G a)
  refine ⟨x, hx0, ?_⟩
  rw [w518_q30_eq_quad, w518_quad_eigen hxeig]
  have hmass : (0 : ℝ) < ∑ i, x i ^ 2 := w518_mass30_pos hx0
  have : mass30 x = ∑ i, x i ^ 2 := rfl
  rw [this]
  exact mul_lt_mul_of_pos_right hlt hmass

set_option maxHeartbeats 1000000 in
/-- 第二版的 side 分割集。 -/
def sideSet (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => v.val < (n + 1) / 2)

set_option maxHeartbeats 1000000 in
lemma w518_card_sideSet {n : ℕ} (hn : 1 ≤ n) : (sideSet n).card = (n + 1) / 2 := by
  have hk : (n + 1) / 2 ≤ n := by omega
  have himg : sideSet n
      = univ.image (Fin.castLE hk : Fin ((n + 1) / 2) → Fin n) := by
    ext v
    simp only [sideSet, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hv
      exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨w, -, rfl⟩
      exact w.isLt
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

set_option maxHeartbeats 1000000 in
lemma w518_bal_sideSet {n : ℕ} (hn : 2 ≤ n) :
    bal30 (sideSet n).card (sideSet n)ᶜ.card := by
  have h1 := w518_card_sideSet (by omega : 1 ≤ n)
  have h2 := bcard30 (sideSet n)
  unfold bal30
  omega

set_option maxHeartbeats 1000000 in
lemma w518_both_sideSet {n : ℕ} (hn : 2 ≤ n) : both30 (sideSet n) := by
  constructor
  · exact ⟨⟨0, by omega⟩, by simp [sideSet]; omega⟩
  · exact ⟨⟨n - 1, by omega⟩, by
      rw [Finset.mem_compl]
      simp only [sideSet, mem_filter, mem_univ, true_and, not_lt]
      omega⟩

set_option maxHeartbeats 1000000 in
/-- 由关系构造简单图（对称 + 无自环）。 -/
def graphOf {n : ℕ} (r : Fin n → Fin n → Prop)
    (hsymm : ∀ i j, r i j → r j i) (hloop : ∀ i, ¬ r i i) :
    SimpleGraph (Fin n) :=
  ⟨r, ⟨fun {i j} h => hsymm i j h⟩, ⟨hloop⟩⟩

set_option maxHeartbeats 1000000 in
lemma w518_across_symm {n : ℕ} (S : Finset (Fin n)) {i j : Fin n}
    (h : across30 S i j) : across30 S j i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

set_option maxHeartbeats 1000000 in
lemma w518_across_irrefl {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    ¬ across30 S i i := by
  show ¬ ((i ∈ S ∧ i ∉ S) ∨ (i ∉ S ∧ i ∈ S))
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h2 h1
  · exact h1 h2

set_option maxHeartbeats 1000000 in
lemma w518_across_compl {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    across30 Sᶜ i j ↔ across30 S i j := by
  simp only [across30, Finset.mem_compl]
  tauto

set_option maxHeartbeats 1000000 in
/-- 第二版 adj 谓词（side Bool 不等）。 -/
abbrev adjSide {n : ℕ} (i j : Fin n) : Prop :=
  i ≠ j ∧ decide (i.val < (n + 1) / 2) ≠ decide (j.val < (n + 1) / 2)

set_option maxHeartbeats 1000000 in
lemma w518_adjSide_iff {n : ℕ} (i j : Fin n) :
    adjSide i j ↔ across30 (sideSet n) i j := by
  constructor
  · rintro ⟨-, hdec⟩
    by_cases hi : i ∈ sideSet n <;> by_cases hj : j ∈ sideSet n
    · exfalso
      apply hdec
      simp only [sideSet, mem_filter, mem_univ, true_and] at hi hj
      simp [hi, hj]
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hi, hj⟩
    · exfalso
      apply hdec
      simp only [sideSet, mem_filter, mem_univ, true_and, not_lt] at hi hj
      simp [show ¬ i.val < (n + 1) / 2 by omega,
        show ¬ j.val < (n + 1) / 2 by omega]
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · refine ⟨fun h => by subst h; exact hj hi, ?_⟩
      simp only [sideSet, mem_filter, mem_univ, true_and] at hi
      simp only [sideSet, mem_filter, mem_univ, true_and, not_lt] at hj
      simp [hi, show ¬ j.val < (n + 1) / 2 by omega]
    · refine ⟨fun h => by subst h; exact hi hj, ?_⟩
      simp only [sideSet, mem_filter, mem_univ, true_and] at hj
      simp only [sideSet, mem_filter, mem_univ, true_and, not_lt] at hi
      simp [hj, show ¬ i.val < (n + 1) / 2 by omega]

set_option maxHeartbeats 1000000 in
/-- 谓词矩阵：对角 a·(谓词邻居数)，谓词处 1-a。 -/
def predMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then a * ((univ.filter fun w => r i w).card : ℝ)
    else if r i j then 1 - a else 0

set_option maxHeartbeats 1000000 in
/-- 显式谓词矩阵的谱下确界 = matOf 的谱下确界（谓词与邻接等价时）。 -/
lemma w518_sInf_explicit_eq {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : ∀ i j, r i j ↔ G.Adj i j) (a : ℝ) :
    sInf (spectrum ℝ (predMatrix r a))
      = sInf (spectrum ℝ (matOf G a)) := by
  classical
  have hmat : predMatrix r a = matOf G a := by
    funext i j
    show (if i = j then a * ((univ.filter fun w => r i w).card : ℝ)
      else if r i j then 1 - a else 0) = matOf G a i j
    simp only [matOf]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      congr 2
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact hr i w
    · rw [if_neg hij, if_neg hij]
      by_cases h : r i j
      · rw [if_pos h, if_pos ((hr i j).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hr i j).mpr h'))]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => sInf (spectrum ℝ M)) hmat

set_option maxHeartbeats 1000000 in
lemma w518_claim1_of_spec10 (h : Spec10) : Audit.A8889s10.claim_1 := by
  classical
  intro n hn α hα1 hα2 side adj x y hxy
  have hxy' : adjSide x y := hxy
  have hacross : across30 (sideSet n) x y := (w518_adjSide_iff x y).mp hxy'
  set Gd := graphOf (fun i j => across30 (sideSet n) i j
    ∧ ¬ (i = x ∧ j = y) ∧ ¬ (i = y ∧ j = x))
    (fun i j hij => ⟨w518_across_symm _ hij.1,
      fun h' => hij.2.2 ⟨h'.2, h'.1⟩, fun h' => hij.2.1 ⟨h'.2, h'.1⟩⟩)
    (fun i hij => w518_across_irrefl _ i hij.1) with hGd
  set Gc := graphOf (across30 (sideSet n))
    (fun i j hij => w518_across_symm _ hij)
    (fun i hij => w518_across_irrefl _ i hij) with hGc
  have hkey : sInf (spectrum ℝ (matOf Gd α))
      < sInf (spectrum ℝ (matOf Gc α)) := by
    rw [w518_sInf_matOf_complete (sideSet n) Gc (w518_both_sideSet hn)
      (fun i j => Iff.rfl) (w518_bal_sideSet hn) α hα1 hα2]
    rcases hacross with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact h n (sideSet n) (w518_bal_sideSet hn) x y hx hy Gd
        (fun i j => Iff.rfl) α hα1 hα2
    · exact h n (sideSet n) (w518_bal_sideSet hn) y x hx hy Gd
        (fun i j => ⟨fun hij => ⟨hij.1, hij.2.2, hij.2.1⟩,
          fun hij => ⟨hij.1, hij.2.2, hij.2.1⟩⟩) α hα1 hα2
  show sInf (spectrum ℝ (predMatrix
        (fun u v => adjSide u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) α))
      < sInf (spectrum ℝ (predMatrix adjSide α))
  have e1 := w518_sInf_explicit_eq
    (fun u v => adjSide u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) Gd
    (fun i j => by
      show (adjSide i j ∧ ¬ ((i = x ∧ j = y) ∨ (i = y ∧ j = x))) ↔ Gd.Adj i j
      rw [w518_adjSide_iff, not_or]
      exact Iff.rfl) α
  have e2 := w518_sInf_explicit_eq adjSide Gc
    (fun i j => w518_adjSide_iff i j) α
  calc sInf (spectrum ℝ (predMatrix
          (fun u v => adjSide u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) α))
      = sInf (spectrum ℝ (matOf Gd α)) := e1
    _ < sInf (spectrum ℝ (matOf Gc α)) := hkey
    _ = sInf (spectrum ℝ (predMatrix adjSide α)) := e2.symm

set_option maxHeartbeats 1000000 in
/-- 等势 Finset 间的保成员双射（S 与补集分别等势拼装）。 -/
lemma w518_equiv_of_card_eq {n : ℕ} {S T : Finset (Fin n)}
    (hcard : S.card = T.card) :
    ∃ e : Fin n ≃ Fin n, ∀ i, i ∈ S ↔ e i ∈ T := by
  classical
  have hcardc : Sᶜ.card = Tᶜ.card := by
    have h1 := bcard30 S
    have h2 := bcard30 T
    omega
  let e1 : ↥S ≃ ↥T :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let e2 : ↥Sᶜ ≃ ↥Tᶜ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardc])).symm
  set f : Fin n → Fin n := fun i =>
    if h : i ∈ S then (e1 ⟨i, h⟩).1
    else (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 with hfdef
  set g : Fin n → Fin n := fun j =>
    if h : j ∈ T then (e1.symm ⟨j, h⟩).1
    else (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).1 with hgdef
  have hfS : ∀ i (h : i ∈ S), f i = (e1 ⟨i, h⟩).1 := fun i h => dif_pos h
  have hfSc : ∀ i (h : i ∉ S), f i = (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 :=
    fun i h => dif_neg h
  have hgT : ∀ j (h : j ∈ T), g j = (e1.symm ⟨j, h⟩).1 := fun j h => dif_pos h
  have hgTc : ∀ j (h : j ∉ T), g j = (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).1 :=
    fun j h => dif_neg h
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · have hmem : f i ∈ T := by rw [hfS i hi]; exact (e1 ⟨i, hi⟩).2
      rw [hgT (f i) hmem]
      have hsub : (⟨f i, hmem⟩ : ↥T) = e1 ⟨i, hi⟩ := Subtype.ext (hfS i hi)
      rw [hsub]
      simp
    · have hmem : f i ∈ Tᶜ := by rw [hfSc i hi]; exact (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
      rw [hgTc (f i) (Finset.mem_compl.mp hmem)]
      have hsub : (⟨f i, Finset.mem_compl.mpr (Finset.mem_compl.mp hmem)⟩ : ↥Tᶜ)
          = e2 ⟨i, Finset.mem_compl.mpr hi⟩ := Subtype.ext (hfSc i hi)
      rw [hsub]
      simp
  · intro j
    by_cases hj : j ∈ T
    · have hmem : g j ∈ S := by rw [hgT j hj]; exact (e1.symm ⟨j, hj⟩).2
      rw [hfS (g j) hmem]
      have hsub : (⟨g j, hmem⟩ : ↥S) = e1.symm ⟨j, hj⟩ := Subtype.ext (hgT j hj)
      rw [hsub]
      simp
    · have hmem : g j ∈ Sᶜ := by
        rw [hgTc j hj]; exact (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
      rw [hfSc (g j) (Finset.mem_compl.mp hmem)]
      have hsub : (⟨g j, Finset.mem_compl.mpr (Finset.mem_compl.mp hmem)⟩ : ↥Sᶜ)
          = e2.symm ⟨j, Finset.mem_compl.mpr hj⟩ := Subtype.ext (hgTc j hj)
      rw [hsub]
      simp
  · intro i
    show i ∈ S ↔ f i ∈ T
    by_cases hi : i ∈ S
    · exact ⟨fun _ => by rw [hfS i hi]; exact (e1 ⟨i, hi⟩).2, fun _ => hi⟩
    · have hnot : f i ∉ T := by
        rw [hfSc i hi]
        exact Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
      exact ⟨fun h => absurd h hi, fun h => absurd h hnot⟩

set_option maxHeartbeats 1000000 in
lemma w518_spec10_of_claim1 (h : Audit.A8889s10.claim_1) : Spec10 := by
  classical
  intro n S bal u v hu hv G _ hg a ha hb
  haveI : Nonempty (Fin n) := ⟨u⟩
  have huv : u ≠ v := fun h' => hv (h' ▸ hu)
  have hn2 : 2 ≤ n := by
    have hle := Finset.card_le_univ ({u, v} : Finset (Fin n))
    simp only [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- 通用运输：T 与 S 等势且 across30 T ↔ adjSide 时结论成立
  have transport : ∀ T : Finset (Fin n), T.card = S.card →
      (∀ i j, across30 T i j ↔ adjSide i j) →
      sInf (spectrum ℝ (matOf G a)) < best30 n a := by
    intro T hTcard hTadj
    obtain ⟨e, he⟩ := w518_equiv_of_card_eq hTcard.symm
    set GdT := graphOf (fun i j => across30 T i j
      ∧ ¬ (i = e u ∧ j = e v) ∧ ¬ (i = e v ∧ j = e u))
      (fun i j hij => ⟨w518_across_symm _ hij.1,
        fun h' => hij.2.2 ⟨h'.2, h'.1⟩, fun h' => hij.2.1 ⟨h'.2, h'.1⟩⟩)
      (fun i hij => w518_across_irrefl _ i hij.1) with hGdT
    set Gc := graphOf (across30 (sideSet n))
      (fun i j hij => w518_across_symm _ hij)
      (fun i hij => w518_across_irrefl _ i hij) with hGc
    have heu : e u ∈ T := (he u).mp hu
    have hev : e v ∉ T := fun h' => hv ((he v).mpr h')
    have hadj : adjSide (e u) (e v) :=
      (hTadj (e u) (e v)).mp (Or.inl ⟨heu, hev⟩)
    have hclaim := h n hn2 a ha hb (e u) (e v) hadj
    have hdel : sInf (spectrum ℝ (matOf GdT a)) < best30 n a := by
      have hclaim' : sInf (spectrum ℝ (predMatrix
            (fun u' v' => adjSide u' v'
              ∧ ¬ ((u' = e u ∧ v' = e v) ∨ (u' = e v ∧ v' = e u))) a))
          < sInf (spectrum ℝ (predMatrix adjSide a)) := hclaim
      have e1 := w518_sInf_explicit_eq
        (fun u' v' => adjSide u' v'
          ∧ ¬ ((u' = e u ∧ v' = e v) ∨ (u' = e v ∧ v' = e u))) GdT
        (fun i j => by
          show (adjSide i j
            ∧ ¬ ((i = e u ∧ j = e v) ∨ (i = e v ∧ j = e u))) ↔ GdT.Adj i j
          rw [← hTadj i j, not_or]
          exact Iff.rfl) a
      have e2 := w518_sInf_explicit_eq adjSide Gc
        (fun i j => w518_adjSide_iff i j) a
      have e3 := w518_sInf_matOf_complete (sideSet n) Gc (w518_both_sideSet hn2)
        (fun i j => Iff.rfl) (w518_bal_sideSet hn2) a ha hb
      calc sInf (spectrum ℝ (matOf GdT a))
          = sInf (spectrum ℝ (predMatrix
              (fun u' v' => adjSide u' v'
                ∧ ¬ ((u' = e u ∧ v' = e v) ∨ (u' = e v ∧ v' = e u))) a)) := e1.symm
        _ < sInf (spectrum ℝ (predMatrix adjSide a)) := hclaim'
        _ = best30 n a := by rw [e2, e3]
    -- 置换运输：matOf G 与 matOf GdT 沿 e 逐元相等
    have hadj_iff : ∀ i j, G.Adj i j ↔ GdT.Adj (e i) (e j) := by
      intro i j
      have hacross : across30 S i j ↔ across30 T (e i) (e j) := by
        simp only [across30, he i, he j]
      have hneg1 : ¬ (i = u ∧ j = v) ↔ ¬ (e i = e u ∧ e j = e v) := by
        constructor
        · intro h' ⟨h1, h2⟩
          exact h' ⟨e.injective h1, e.injective h2⟩
        · intro h' ⟨h1, h2⟩
          exact h' ⟨by rw [h1], by rw [h2]⟩
      have hneg2 : ¬ (i = v ∧ j = u) ↔ ¬ (e i = e v ∧ e j = e u) := by
        constructor
        · intro h' ⟨h1, h2⟩
          exact h' ⟨e.injective h1, e.injective h2⟩
        · intro h' ⟨h1, h2⟩
          exact h' ⟨by rw [h1], by rw [h2]⟩
      exact (hg i j).trans (and_congr hacross (and_congr hneg1 hneg2))
    have hentry : ∀ i j, matOf G a i j = matOf GdT a (e i) (e j) := by
      intro i j
      simp only [matOf]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        have himg : univ.filter (fun w => GdT.Adj (e i) w)
            = (univ.filter (fun w => G.Adj i w)).image e := by
          ext w
          simp only [mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hw
            exact ⟨e.symm w, (hadj_iff i (e.symm w)).mpr (by simpa using hw),
              by simp⟩
          · rintro ⟨w', hw', rfl⟩
            exact (hadj_iff i w').mp hw'
        rw [himg, Finset.card_image_of_injective _ e.injective]
      · have heij : e i ≠ e j := fun h' => hij (e.injective h')
        rw [if_neg hij, if_neg heij]
        by_cases h' : G.Adj i j
        · rw [if_pos h', if_pos ((hadj_iff i j).mp h')]
        · rw [if_neg h', if_neg (fun h'' => h' ((hadj_iff i j).mpr h''))]
    obtain ⟨y, hy0, hyeig, -, -⟩ := w518_sInf_least (w518_matOf_isSymm GdT a)
    obtain ⟨-, -, -, -, hray⟩ := w518_sInf_least (w518_matOf_isSymm G a)
    have hmulVec : ∀ i, (matOf G a).mulVec (y ∘ e) i
        = (matOf GdT a).mulVec y (e i) := by
      intro i
      show (∑ j, matOf G a i j * (y ∘ e) j)
        = ∑ k, matOf GdT a (e i) k * y k
      rw [← Equiv.sum_comp e (fun k => matOf GdT a (e i) k * y k)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hentry i j]
      rfl
    have hquad : (∑ i, (y ∘ e) i * (matOf G a).mulVec (y ∘ e) i)
        = sInf (spectrum ℝ (matOf GdT a)) * ∑ i, y i ^ 2 := by
      have h1 : (∑ i, (y ∘ e) i * (matOf G a).mulVec (y ∘ e) i)
          = ∑ k, y k * (matOf GdT a).mulVec y k := by
        rw [← Equiv.sum_comp e (fun k => y k * (matOf GdT a).mulVec y k)]
        apply Finset.sum_congr rfl
        intro i _
        rw [hmulVec i]
        rfl
      rw [h1, w518_quad_eigen hyeig]
    have hmass_eq : (∑ i, (y ∘ e) i ^ 2) = ∑ i, y i ^ 2 :=
      Equiv.sum_comp e (fun k => y k ^ 2)
    have hmass_pos : (0 : ℝ) < ∑ i, y i ^ 2 := w518_mass30_pos hy0
    have hle : sInf (spectrum ℝ (matOf G a))
        ≤ sInf (spectrum ℝ (matOf GdT a)) := by
      have h1 := hray (y ∘ e)
      rw [hmass_eq, hquad] at h1
      exact le_of_mul_le_mul_right h1 hmass_pos
    exact lt_of_le_of_lt hle hdel
  have hcardS : S.card = (n + 1) / 2 ∨ S.card = n - (n + 1) / 2 := by
    have h1 := bcard30 S
    unfold bal30 at bal
    omega
  rcases hcardS with hcase | hcase
  · exact transport (sideSet n)
      (by rw [w518_card_sideSet (by omega : 1 ≤ n), hcase])
      (fun i j => (w518_adjSide_iff i j).symm)
  · refine transport (sideSet n)ᶜ ?_ (fun i j => ?_)
    · have h1 := w518_card_sideSet (by omega : 1 ≤ n)
      have h2 := bcard30 (sideSet n)
      omega
    · rw [w518_across_compl]
      exact (w518_adjSide_iff i j).symm

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A8889.claim_10 ↔ Audit.A8889s10.claim_1 :=
  ⟨fun h => w518_claim1_of_spec10 (w518_spec10_of_claim10 h),
   fun h => w518_claim10_of_spec10 (w518_spec10_of_claim1 h)⟩

end Sub.S9419
