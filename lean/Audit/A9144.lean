import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9144

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=4, max_chunk=625, total_lines=1743)

-- === MODULE: M00_Core.lean ===
/-- Stationary Markov policy over finite transient state space `Fin m` and action space `Fin n`. -/
def IsPolicy {m n : ℕ} (π : Fin m → Fin n → ℝ) : Prop :=
  (∀ x a, 0 ≤ π x a) ∧ (∀ x, ∑ a, π x a = 1)

/-- Action distribution at a single state (element of the probability simplex). -/
def IsActionDist {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Sub-stochastic transition matrix on transient states induced by policy `π`. -/
def policyMat {m n : ℕ} (P : Fin m → Fin n → Fin m → ℝ) (π : Fin m → Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun x x' => ∑ a, π x a * P x a x'

/-- Expected immediate cost vector induced by policy `π`. -/
def policyCost {m n : ℕ} (c : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) : Fin m → ℝ :=
  fun x => ∑ a, π x a * c x a

/-- Uniform pathwise first-hitting time bound `T* ≤ T_bar` (Section 2, line 168):
    there exists a natural number `K ≤ T_bar` such that `Q ^ K = 0` on transient states,
    so every trajectory reaches the terminal state within `K ≤ T_bar` steps with probability 1.
    This is strictly stronger than the expected-visits bound `∑' t, ∑ x', (Q^t) x x' ≤ T_bar`. -/
def IsTransientMat {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (T_bar : ℝ) : Prop :=
  ∃ K : ℕ, (K : ℝ) ≤ T_bar ∧ Q ^ K = 0

/-- Constrained Markov Decision problem (CMDP) from Section 2 of Chow et al. (2018).
    The full state space is `Option (Fin m)`, with `some x` transient and `none` terminal.
    Both `0 < D_max` (excluding degenerate `0/0` divisions in Assumption 1) and the uniform
    pathwise first-hitting time bound `IsTransientMat (policyMat P π) T_bar` are enforced. -/
structure CMDP (m n : ℕ) where
  hm : 0 < m
  hn : 0 < n
  P : Fin m → Fin n → Fin m → ℝ
  hP_nonneg : ∀ x a x', 0 ≤ P x a x'
  hP_sum_le : ∀ x a, ∑ x', P x a x' ≤ 1
  c : Fin m → Fin n → ℝ
  C_max : ℝ
  hC_max : 0 ≤ C_max
  hc_nonneg : ∀ x a, 0 ≤ c x a
  hc_le : ∀ x a, c x a ≤ C_max
  d : Fin m → ℝ
  D_max : ℝ
  hD_max : 0 < D_max
  hd_nonneg : ∀ x, 0 ≤ d x
  hd_le : ∀ x, d x ≤ D_max
  x0 : Fin m
  d0 : ℝ
  hd0 : 0 ≤ d0
  T_bar : ℝ
  hT_bar : 1 ≤ T_bar
  hTransient : ∀ π, IsPolicy π → IsTransientMat (policyMat P π) T_bar

/-- Neumann-series resolvent (I - Q)⁻¹ = ∑' t, Q ^ t. -/
noncomputable def matResolvent {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun x x' => ∑' t : ℕ, (Q ^ t) x x'

lemma matPow_nonneg {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') : ∀ (t : ℕ) (x x' : Fin m), 0 ≤ (Q ^ t) x x'
  | 0, x, x' => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | t + 1, x, x' => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hQ x y) (matPow_nonneg hQ t y x')

lemma matPow_row_sum_le {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hrow : ∀ x, ∑ x', Q x x' ≤ 1) :
    ∀ (t : ℕ) (x : Fin m), ∑ x', (Q ^ t) x x' ≤ 1
  | 0, x => by
    simp [pow_zero, Matrix.one_apply]
  | t + 1, x => by
    have ih := matPow_row_sum_le hQ hrow t
    calc ∑ x', (Q ^ (t + 1)) x x'
        = ∑ x', ∑ y, Q x y * (Q ^ t) y x' := by
          congr 1; ext x'; rw [pow_succ', Matrix.mul_apply]
      _ = ∑ y, Q x y * ∑ x', (Q ^ t) y x' := by
          rw [Finset.sum_comm]; congr 1; ext y; rw [← Finset.mul_sum]
      _ ≤ ∑ y, Q x y * 1 := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hQ x y)
      _ = ∑ y, Q x y := by simp
      _ ≤ 1 := hrow x

lemma matPow_eq_zero_of_ge {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {K t : ℕ}
    (hK : Q ^ K = 0) (ht : K ≤ t) : Q ^ t = 0 := by
  have heq : t = K + (t - K) := (Nat.add_sub_cancel' ht).symm
  rw [heq, pow_add, hK, zero_mul]

/-- The uniform pathwise hitting-time bound implies the weaker expected-visits bound
    `∑' t, ∑ x', (Q ^ t) x x' ≤ T_bar`. -/
lemma isTransientMat_exp_visits {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hrow : ∀ x, ∑ x', Q x x' ≤ 1)
    (hT : IsTransientMat Q T_bar) (x : Fin m) :
    Summable (fun t : ℕ => ∑ x' : Fin m, (Q ^ t) x x') ∧
      ∑' t : ℕ, ∑ x' : Fin m, (Q ^ t) x x' ≤ T_bar := by
  rcases hT with ⟨K, hKle, hKzero⟩
  have hzero : ∀ t : ℕ, t ∉ Finset.range K → ∑ x' : Fin m, (Q ^ t) x x' = 0 := by
    intro t ht
    rw [Finset.mem_range, not_lt] at ht
    rw [matPow_eq_zero_of_ge hKzero ht]
    simp
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  calc ∑ t ∈ Finset.range K, ∑ x' : Fin m, (Q ^ t) x x'
      ≤ ∑ _t ∈ Finset.range K, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => matPow_row_sum_le hQ hrow t x
    _ = (K : ℝ) := by simp
    _ ≤ T_bar := hKle

/-- Strictness witness: the 1×1 matrix `[9/10]` has expected total visits `10 ≤ 10`,
    but violates the uniform pathwise bound `IsTransientMat` for every `T_bar`. -/
theorem isTransientMat_strictly_stronger :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (9 / 10 : ℝ)
    (Summable (fun t : ℕ => ∑ x' : Fin 1, (Q ^ t) 0 x') ∧
      ∑' t : ℕ, ∑ x' : Fin 1, (Q ^ t) 0 x' ≤ 10) ∧
    ¬ IsTransientMat Q 10 := by
  intro Q
  have hpow : ∀ t : ℕ, (Q ^ t) 0 0 = (9 / 10 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_one, ih]
      change (9 / 10 : ℝ) * (9 / 10 : ℝ) ^ t = (9 / 10 : ℝ) ^ (t + 1)
      rw [pow_succ']
  have hsum_eq : (fun t : ℕ => ∑ x' : Fin 1, (Q ^ t) 0 x') = fun t => (9 / 10 : ℝ) ^ t := by
    ext t; rw [Fin.sum_univ_one, hpow t]
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]
    refine ⟨summable_geometric_of_lt_one (by norm_num) (by norm_num), ?_⟩
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · rintro ⟨K, _, hK⟩
    have h0 : (Q ^ K) 0 0 = 0 := by rw [hK]; rfl
    rw [hpow K] at h0
    have hpos : (0 : ℝ) < (9 / 10 : ℝ) ^ K := pow_pos (by norm_num) K
    linarith

lemma policyMat_nonneg {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π) :
    ∀ x x', 0 ≤ policyMat M.P π x x' := by
  intro x x'
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hπ.1 x a) (M.hP_nonneg x a x')

lemma policyMat_row_sum_le {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π) :
    ∀ x, ∑ x', policyMat M.P π x x' ≤ 1 := by
  intro x
  unfold policyMat
  rw [Finset.sum_comm]
  calc ∑ a, ∑ x', π x a * M.P x a x'
      = ∑ a, π x a * ∑ x', M.P x a x' := by
        congr 1; ext a; rw [Finset.mul_sum]
    _ ≤ ∑ a, π x a * 1 := by
        gcongr with a
        · exact hπ.1 x a
        · exact M.hP_sum_le x a
    _ = 1 := by simpa using hπ.2 x

lemma summable_matPow_entry {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) (x x' : Fin m) :
    Summable (fun t : ℕ => (Q ^ t) x x') := by
  rcases hT with ⟨K, _, hKzero⟩
  refine summable_of_ne_finset_zero (s := Finset.range K) fun t ht => ?_
  rw [Finset.mem_range, not_lt] at ht
  rw [matPow_eq_zero_of_ge hKzero ht]
  rfl

lemma matResolvent_eq_finset_sum {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {K : ℕ}
    (hK : Q ^ K = 0) (x x' : Fin m) :
    matResolvent Q x x' = ∑ t ∈ Finset.range K, (Q ^ t) x x' := by
  unfold matResolvent
  exact tsum_eq_sum fun t ht => by
    rw [Finset.mem_range, not_lt] at ht
    rw [matPow_eq_zero_of_ge hK ht]
    rfl

lemma matResolvent_nonneg {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (x x' : Fin m) : 0 ≤ matResolvent Q x x' :=
  tsum_nonneg fun t => matPow_nonneg hQ t x x'

lemma matResolvent_diag_ge_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x : Fin m) :
    1 ≤ matResolvent Q x x := by
  unfold matResolvent
  have hsum := summable_matPow_entry hT x x
  have h0 : (Q ^ 0) x x = 1 := by simp
  rw [hsum.tsum_eq_zero_add, h0]
  have : 0 ≤ ∑' t : ℕ, (Q ^ (t + 1)) x x :=
    tsum_nonneg fun t => matPow_nonneg hQ (t + 1) x x
  linarith

lemma matResolvent_row_sum_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) (x : Fin m) :
    ∑ x', matResolvent Q x x' = ∑' t : ℕ, ∑ x', (Q ^ t) x x' := by
  unfold matResolvent
  exact (Summable.tsum_finsetSum fun x' _ => summable_matPow_entry hT x x').symm

lemma matResolvent_row_sum_le {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hrow : ∀ x, ∑ x', Q x x' ≤ 1)
    (hT : IsTransientMat Q T_bar) (x : Fin m) :
    ∑ x', matResolvent Q x x' ≤ T_bar := by
  rw [matResolvent_row_sum_eq hT x]
  exact (isTransientMat_exp_visits hQ hrow hT x).2

lemma matResolvent_row_sum_ge_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x : Fin m) :
    1 ≤ ∑ x', matResolvent Q x x' := by
  calc (1 : ℝ) ≤ matResolvent Q x x := matResolvent_diag_ge_one hQ hT x
    _ ≤ ∑ x', matResolvent Q x x' :=
      Finset.single_le_sum (fun y _ => matResolvent_nonneg hQ x y) (Finset.mem_univ x)

lemma matResolvent_eq_one_add_mul {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) :
    matResolvent Q = 1 + Q * matResolvent Q := by
  ext x x'
  change (∑' t : ℕ, (Q ^ t) x x') = (1 : Matrix (Fin m) (Fin m) ℝ) x x' +
    ∑ y, Q x y * ∑' t : ℕ, (Q ^ t) y x'
  rw [(summable_matPow_entry hT x x').tsum_eq_zero_add]
  congr 1
  have hstep : ∀ t : ℕ, (Q ^ (t + 1)) x x' = ∑ y, Q x y * (Q ^ t) y x' := fun t => by
    rw [pow_succ', Matrix.mul_apply]
  simp_rw [hstep]
  rw [Summable.tsum_finsetSum fun y _ => (summable_matPow_entry hT y x').mul_left (Q x y)]
  congr 1; ext y
  exact tsum_mul_left

lemma matResolvent_eq_one_add_mul_right {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) :
    matResolvent Q = 1 + matResolvent Q * Q := by
  ext x x'
  change (∑' t : ℕ, (Q ^ t) x x') = (1 : Matrix (Fin m) (Fin m) ℝ) x x' +
    ∑ y, (∑' t : ℕ, (Q ^ t) x y) * Q y x'
  rw [(summable_matPow_entry hT x x').tsum_eq_zero_add]
  congr 1
  have hstep : ∀ t : ℕ, (Q ^ (t + 1)) x x' = ∑ y, (Q ^ t) x y * Q y x' := fun t => by
    rw [pow_succ, Matrix.mul_apply]
  simp_rw [hstep]
  rw [Summable.tsum_finsetSum fun y _ => (summable_matPow_entry hT x y).mul_right (Q y x')]
  congr 1; ext y
  exact tsum_mul_right

lemma one_sub_mul_matResolvent {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) :
    (1 - Q) * matResolvent Q = 1 := by
  rw [sub_mul, one_mul]
  have h := matResolvent_eq_one_add_mul hT
  calc matResolvent Q - Q * matResolvent Q
      = (1 + Q * matResolvent Q) - Q * matResolvent Q := by rw [← h]
    _ = 1 := by abel

lemma matResolvent_mul_one_sub {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) :
    matResolvent Q * (1 - Q) = 1 := by
  rw [mul_sub, mul_one]
  have h := matResolvent_eq_one_add_mul_right hT
  calc matResolvent Q - matResolvent Q * Q
      = (1 + matResolvent Q * Q) - matResolvent Q * Q := by rw [← h]
    _ = 1 := by abel

lemma matResolvent_eq_inv {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) :
    matResolvent Q = (1 - Q)⁻¹ :=
  (Matrix.inv_eq_right_inv (one_sub_mul_matResolvent hT)).symm

lemma isUnit_one_sub_of_transient {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) :
    IsUnit (1 - Q) :=
  ⟨⟨1 - Q, matResolvent Q, one_sub_mul_matResolvent hT, matResolvent_mul_one_sub hT⟩, rfl⟩

lemma matResolvent_mulVec_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hT : IsTransientMat Q T_bar) (h : Fin m → ℝ) :
    Matrix.mulVec (matResolvent Q) h = h + Matrix.mulVec Q (Matrix.mulVec (matResolvent Q) h) := by
  have heq := matResolvent_eq_one_add_mul hT
  calc Matrix.mulVec (matResolvent Q) h
      = Matrix.mulVec (1 + Q * matResolvent Q) h := by rw [← heq]
    _ = Matrix.mulVec 1 h + Matrix.mulVec (Q * matResolvent Q) h := Matrix.add_mulVec _ _ _
    _ = h + Matrix.mulVec Q (Matrix.mulVec (matResolvent Q) h) := by
        rw [Matrix.one_mulVec, Matrix.mulVec_mulVec]

lemma mulVec_nonneg_of_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ}
    (hA : ∀ x y, 0 ≤ A x y) (hv : ∀ y, 0 ≤ v y) (x : Fin m) :
    0 ≤ Matrix.mulVec A v x := by
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hA x y) (hv y)

lemma mulVec_mono_of_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hA : ∀ x y, 0 ≤ A x y) (huv : ∀ y, u y ≤ v y) (x : Fin m) :
    Matrix.mulVec A u x ≤ Matrix.mulVec A v x := by
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (huv y) (hA x y)

lemma le_partial_sum_of_le {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {h v : Fin m → ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y)
    (hv : ∀ x, v x ≤ h x + Matrix.mulVec Q v x) :
    ∀ (k : ℕ) (x : Fin m),
      v x ≤ (∑ t ∈ Finset.range k, Matrix.mulVec (Q ^ t) h x) + Matrix.mulVec (Q ^ k) v x
  | 0, x => by simp [pow_zero, Matrix.one_mulVec]
  | k + 1, x => by
    have ih := le_partial_sum_of_le hQ hv k
    have h1 : Matrix.mulVec Q v x ≤
        Matrix.mulVec Q (fun y => (∑ t ∈ Finset.range k, Matrix.mulVec (Q ^ t) h y) +
          Matrix.mulVec (Q ^ k) v y) x :=
      mulVec_mono_of_nonneg hQ ih x
    have h2 : Matrix.mulVec Q (fun y => (∑ t ∈ Finset.range k, Matrix.mulVec (Q ^ t) h y) +
          Matrix.mulVec (Q ^ k) v y) x =
        (∑ t ∈ Finset.range k, Matrix.mulVec (Q ^ (t + 1)) h x) +
          Matrix.mulVec (Q ^ (k + 1)) v x := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; ext t
        have : Matrix.mulVec (Q ^ (t + 1)) h x = Matrix.mulVec Q (Matrix.mulVec (Q ^ t) h) x := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
        unfold Matrix.mulVec dotProduct at this
        simpa [Finset.mul_sum] using this.symm
      · have : Matrix.mulVec (Q ^ (k + 1)) v x = Matrix.mulVec Q (Matrix.mulVec (Q ^ k) v) x := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
        unfold Matrix.mulVec dotProduct at this
        exact this.symm
    have hrange : ∑ t ∈ Finset.range (k + 1), Matrix.mulVec (Q ^ t) h x =
        h x + ∑ t ∈ Finset.range k, Matrix.mulVec (Q ^ (t + 1)) h x := by
      rw [Finset.sum_range_succ']
      simp [pow_zero, Matrix.one_mulVec, add_comm]
    linarith [hv x, h1, h2, hrange]

lemma le_matResolvent_mulVec_of_le {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    {h v : Fin m → ℝ} (hQ : ∀ x y, 0 ≤ Q x y) (hT : IsTransientMat Q T_bar)
    (hv : ∀ x, v x ≤ h x + Matrix.mulVec Q v x) (x : Fin m) :
    v x ≤ Matrix.mulVec (matResolvent Q) h x := by
  rcases hT with ⟨K, _, hKzero⟩
  have hps := le_partial_sum_of_le hQ hv K x
  rw [hKzero, Matrix.zero_mulVec, Pi.zero_apply, add_zero] at hps
  have hsum_eq : ∑ t ∈ Finset.range K, Matrix.mulVec (Q ^ t) h x =
      Matrix.mulVec (matResolvent Q) h x := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, matResolvent_eq_finset_sum hKzero x y]
  linarith

lemma matResolvent_mulVec_le_of_le {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    {h v : Fin m → ℝ} (hQ : ∀ x y, 0 ≤ Q x y) (hT : IsTransientMat Q T_bar)
    (hv : ∀ x, h x + Matrix.mulVec Q v x ≤ v x) (x : Fin m) :
    Matrix.mulVec (matResolvent Q) h x ≤ v x := by
  have hneg : ∀ y, (-v) y ≤ (-h) y + Matrix.mulVec Q (-v) y := fun y => by
    simp only [Pi.neg_apply, Matrix.mulVec_neg]
    linarith [hv y]
  have := le_matResolvent_mulVec_of_le hQ hT hneg x
  simp only [Pi.neg_apply, Matrix.mulVec_neg] at this
  linarith

lemma eq_matResolvent_mulVec_of_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    {h v : Fin m → ℝ} (hQ : ∀ x y, 0 ≤ Q x y) (hT : IsTransientMat Q T_bar)
    (hv : ∀ x, v x = h x + Matrix.mulVec Q v x) (x : Fin m) :
    v x = Matrix.mulVec (matResolvent Q) h x :=
  le_antisymm
    (le_matResolvent_mulVec_of_le hQ hT (fun y => (hv y).le) x)
    (matResolvent_mulVec_le_of_le hQ hT (fun y => (hv y).ge) x)

/-- Cost value function `C_π` on `X = Option (Fin m)` (`none` is terminal). -/
noncomputable def costVal {m n : ℕ} (M : CMDP m n) (π : Fin m → Fin n → ℝ) :
    Option (Fin m) → ℝ
  | none => 0
  | some x => Matrix.mulVec (matResolvent (policyMat M.P π)) (policyCost M.c π) x

/-- Constraint value function `D_π` on `X = Option (Fin m)` (`none` is terminal). -/
noncomputable def constrVal {m n : ℕ} (M : CMDP m n) (π : Fin m → Fin n → ℝ) :
    Option (Fin m) → ℝ
  | none => 0
  | some x => Matrix.mulVec (matResolvent (policyMat M.P π)) M.d x

/-- Generic one-step Bellman operator `T_{p, h}[V](x)` at a transient state `x`. -/
def bellmanStep {m n : ℕ} (P : Fin m → Fin n → Fin m → ℝ) (h : Fin m → Fin n → ℝ)
    (p : Fin n → ℝ) (V : Option (Fin m) → ℝ) (x : Fin m) : ℝ :=
  ∑ a, p a * (h x a + ∑ x', P x a x' * V (some x'))

/-- Feasible policy for problem OPT. -/
def IsFeasible {m n : ℕ} (M : CMDP m n) (π : Fin m → Fin n → ℝ) : Prop :=
  IsPolicy π ∧ constrVal M π (some M.x0) ≤ M.d0

/-- Optimal policy for problem OPT. -/
def IsOptimal {m n : ℕ} (M : CMDP m n) (π : Fin m → Fin n → ℝ) : Prop :=
  IsFeasible M π ∧ ∀ π', IsFeasible M π' → costVal M π (some M.x0) ≤ costVal M π' (some M.x0)

/-- Lyapunov function set `L_{π_B}(x_0, d_0)` (Equation 1). -/
def InLyapSet {m n : ℕ} (M : CMDP m n) (πB : Fin m → Fin n → ℝ)
    (L : Option (Fin m) → ℝ) : Prop :=
  (∀ x, 0 ≤ L x) ∧
  L none = 0 ∧
  (∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (πB x) L x ≤ L (some x)) ∧
  L (some M.x0) ≤ M.d0

/-- `L`-induced feasible action distributions `F_L(x)` at transient state `x`. -/
def FL {m n : ℕ} (M : CMDP m n) (L : Option (Fin m) → ℝ) (x : Fin m) : Set (Fin n → ℝ) :=
  { p | IsActionDist p ∧ bellmanStep M.P (fun x' _ => M.d x') p L x ≤ L (some x) }

/-- Cost-shaped Lyapunov function candidate `L_ε` w.r.t. baseline policy `π_B`. -/
noncomputable def lyapEps {m n : ℕ} (M : CMDP m n) (πB : Fin m → Fin n → ℝ)
    (ε : Fin m → ℝ) : Option (Fin m) → ℝ
  | none => 0
  | some x => Matrix.mulVec (matResolvent (policyMat M.P πB)) (fun y => M.d y + ε y) x

/-- Total variation distance `D_TV(p || q) = (1/2) * ∑_a |q(a) - p(a)|`. -/
noncomputable def dtv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |q a - p a|

/-- Auxiliary constraint cost bound `ε*(x) = 2 * T_bar * D_max * D_TV(π* || π_B)(x)`. -/
noncomputable def epsStar {m n : ℕ} (M : CMDP m n) (πStar πB : Fin m → Fin n → ℝ)
    (x : Fin m) : ℝ :=
  2 * M.T_bar * M.D_max * dtv (πStar x) (πB x)

/-- Maximum constraint cost `D_bar = max_{x ∈ X'} max_{π ∈ Δ} D_π(x)`. -/
noncomputable def dBar {m n : ℕ} (M : CMDP m n) : ℝ :=
  sSup { v : ℝ | ∃ (π : Fin m → Fin n → ℝ) (x : Fin m), IsPolicy π ∧ v = constrVal M π (some x) }

/-- Assumption 1 (closeness of baseline policy `π_B` to optimal policy `π*`).
    All denominators (`T_bar * D_max` and `T_bar * D_max + dBar M`) are explicitly
    required to be strictly positive so no degenerate `0/0` divisions occur. -/
def Assumption1 {m n : ℕ} (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ) : Prop :=
  0 < M.D_max ∧ 0 < M.T_bar * M.D_max ∧ 0 < M.T_bar * M.D_max + dBar M ∧
  IsFeasible M πB ∧ IsOptimal M πStar ∧
  ∀ x : Fin m, epsStar M πStar πB x ≤
    M.D_max * min ((M.d0 - constrVal M πB (some M.x0)) / (M.T_bar * M.D_max))
                  ((M.T_bar * M.D_max - dBar M) / (M.T_bar * M.D_max + dBar M))

/-- Safe Bellman operator `T[V]` (Equation 3) induced by Lyapunov function `L`. -/
noncomputable def safeBellman {m n : ℕ} (M : CMDP m n) (L : Option (Fin m) → ℝ)
    (V : Option (Fin m) → ℝ) : Option (Fin m) → ℝ
  | none => 0
  | some x => sInf ((fun p => bellmanStep M.P M.c p V x) '' FL M L x)

/-- True weighted sup-norm `‖V‖_ρ = max_{x ∈ X} |V(x)| / ρ(x)` for positive weights `ρ`. -/
noncomputable def weightedNorm {m : ℕ} (ρ : Option (Fin m) → ℝ) (V : Option (Fin m) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Option (Fin m) => |V x| / ρ x)

/-- Printed weighted quantity from Proposition 3 (Appendix C.3, line 838) WITHOUT absolute value:
    `‖V‖_ρ = max_{x ∈ X} V(x) / ρ(x)`. -/
noncomputable def weightedNormNoAbs {m : ℕ} (ρ : Option (Fin m) → ℝ)
    (V : Option (Fin m) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Option (Fin m) => V x / ρ x)

-- === MODULE: M01_Helpers.lean ===
-- =========================================================================
-- Helper lemmas linking Bellman operators, value functions, and compactness
-- =========================================================================

lemma bellmanStep_eq_mulVec {m n : ℕ} (P : Fin m → Fin n → Fin m → ℝ)
    (h : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) (V : Option (Fin m) → ℝ) (x : Fin m) :
    bellmanStep P h (π x) V x =
      policyCost h π x + Matrix.mulVec (policyMat P π) (fun y => V (some y)) x := by
  unfold bellmanStep policyCost policyMat Matrix.mulVec dotProduct
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1; ext x'
  congr 1; ext a
  ring

lemma bellmanStep_d_eq {m n : ℕ} (M : CMDP m n) {p : Fin n → ℝ} (hp : IsActionDist p)
    (V : Option (Fin m) → ℝ) (x : Fin m) :
    bellmanStep M.P (fun x' _ => M.d x') p V x =
      M.d x + ∑ a, p a * ∑ x', M.P x a x' * V (some x') := by
  unfold bellmanStep
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]

lemma constrVal_eq_bellman {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Fin m) :
    constrVal M π (some x) = bellmanStep M.P (fun x' _ => M.d x') (π x) (constrVal M π) x := by
  rw [bellmanStep_eq_mulVec]
  have hd : policyCost (fun x' _ => M.d x') π = M.d := by
    ext y; unfold policyCost; rw [← Finset.sum_mul, hπ.2 y, one_mul]
  rw [hd]
  exact congrFun (matResolvent_mulVec_eq (M.hTransient π hπ) M.d) x

lemma costVal_eq_bellman {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Fin m) :
    costVal M π (some x) = bellmanStep M.P M.c (π x) (costVal M π) x := by
  rw [bellmanStep_eq_mulVec]
  exact congrFun (matResolvent_mulVec_eq (M.hTransient π hπ) (policyCost M.c π)) x

lemma costVal_nonneg {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Option (Fin m)) : 0 ≤ costVal M π x := by
  cases x with
  | none => simp [costVal]
  | some x =>
    exact mulVec_nonneg_of_nonneg (matResolvent_nonneg (policyMat_nonneg M hπ))
      (fun y => Finset.sum_nonneg fun a _ => mul_nonneg (hπ.1 y a) (M.hc_nonneg y a)) x

lemma constrVal_nonneg {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Option (Fin m)) : 0 ≤ constrVal M π x := by
  cases x with
  | none => simp [constrVal]
  | some x =>
    exact mulVec_nonneg_of_nonneg (matResolvent_nonneg (policyMat_nonneg M hπ)) M.hd_nonneg x

lemma constrVal_le_T_bar_D_max {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Fin m) : constrVal M π (some x) ≤ M.T_bar * M.D_max := by
  change ∑ y, matResolvent (policyMat M.P π) x y * M.d y ≤ M.T_bar * M.D_max
  calc ∑ y, matResolvent (policyMat M.P π) x y * M.d y
      ≤ ∑ y, matResolvent (policyMat M.P π) x y * M.D_max := by
        refine Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (M.hd_le y) (matResolvent_nonneg (policyMat_nonneg M hπ) x y)
    _ = (∑ y, matResolvent (policyMat M.P π) x y) * M.D_max := by rw [← Finset.sum_mul]
    _ ≤ M.T_bar * M.D_max :=
        mul_le_mul_of_nonneg_right
          (matResolvent_row_sum_le (policyMat_nonneg M hπ) (policyMat_row_sum_le M hπ)
            (M.hTransient π hπ) x) M.hD_max.le

lemma dBar_nonneg {m n : ℕ} (M : CMDP m n) : 0 ≤ dBar M := by
  let a0 : Fin n := ⟨0, M.hn⟩
  let π0 : Fin m → Fin n → ℝ := fun _ a => if a = a0 then 1 else 0
  have hπ0 : IsPolicy π0 := by
    refine ⟨fun x a => by dsimp [π0]; split_ifs <;> norm_num, fun x => ?_⟩
    simp [π0]
  have hbdd : BddAbove { v : ℝ | ∃ (π : Fin m → Fin n → ℝ) (x : Fin m),
      IsPolicy π ∧ v = constrVal M π (some x) } := by
    refine ⟨M.T_bar * M.D_max, ?_⟩
    rintro v ⟨π, x, hπ, rfl⟩
    exact constrVal_le_T_bar_D_max M hπ x
  exact le_trans (constrVal_nonneg M hπ0 (some M.x0)) (le_csSup hbdd ⟨π0, M.x0, hπ0, rfl⟩)

lemma constrVal_le_dBar {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Fin m) : constrVal M π (some x) ≤ dBar M := by
  have hbdd : BddAbove { v : ℝ | ∃ (π' : Fin m → Fin n → ℝ) (x' : Fin m),
      IsPolicy π' ∧ v = constrVal M π' (some x') } := by
    refine ⟨M.T_bar * M.D_max, ?_⟩
    rintro v ⟨π', x', hπ', rfl⟩
    exact constrVal_le_T_bar_D_max M hπ' x'
  exact le_csSup hbdd ⟨π, x, hπ, rfl⟩

lemma dBar_le_T_bar_D_max {m n : ℕ} (M : CMDP m n) : dBar M ≤ M.T_bar * M.D_max := by
  let a0 : Fin n := ⟨0, M.hn⟩
  let π0 : Fin m → Fin n → ℝ := fun _ a => if a = a0 then 1 else 0
  have hπ0 : IsPolicy π0 := by
    refine ⟨fun x a => by dsimp [π0]; split_ifs <;> norm_num, fun x => ?_⟩
    simp [π0]
  refine csSup_le ⟨constrVal M π0 (some M.x0), π0, M.x0, hπ0, rfl⟩ ?_
  rintro v ⟨π, x, hπ, rfl⟩
  exact constrVal_le_T_bar_D_max M hπ x

lemma dtv_nonneg {n : ℕ} (p q : Fin n → ℝ) : 0 ≤ dtv p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma lyapEps_bellman_eq {m n : ℕ} (M : CMDP m n) {πB : Fin m → Fin n → ℝ} (hπB : IsPolicy πB)
    (ε : Fin m → ℝ) (x : Fin m) :
    lyapEps M πB ε (some x) =
      bellmanStep M.P (fun x' _ => M.d x') (πB x) (lyapEps M πB ε) x + ε x := by
  rw [bellmanStep_eq_mulVec]
  have hd : policyCost (fun x' _ => M.d x') πB = M.d := by
    ext y; unfold policyCost; rw [← Finset.sum_mul, hπB.2 y, one_mul]
  rw [hd]
  have h := congrFun (matResolvent_mulVec_eq (M.hTransient πB hπB) (fun y => M.d y + ε y)) x
  dsimp [lyapEps]
  have h' : Matrix.mulVec (matResolvent (policyMat M.P πB)) (fun y => M.d y + ε y) x =
      M.d x + ε x +
        Matrix.mulVec (policyMat M.P πB)
          (Matrix.mulVec (matResolvent (policyMat M.P πB)) (fun y => M.d y + ε y)) x := h
  linarith [h']

lemma constrVal_le_of_lyap_ineq {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ}
    {L : Option (Fin m) → ℝ} (hπ : IsPolicy π)
    (hL : ∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (π x) L x ≤ L (some x))
    (x : Fin m) : constrVal M π (some x) ≤ L (some x) := by
  exact matResolvent_mulVec_le_of_le (v := fun y => L (some y))
    (policyMat_nonneg M hπ) (M.hTransient π hπ) (fun y => by
      have hy := hL y
      rw [bellmanStep_eq_mulVec] at hy
      have hd : policyCost (fun x' _ => M.d x') π = M.d := by
        ext z; unfold policyCost; rw [← Finset.sum_mul, hπ.2 z, one_mul]
      rwa [hd] at hy) x

lemma costVal_le_of_bellman_le {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ}
    {V : Option (Fin m) → ℝ} (hπ : IsPolicy π)
    (hV : ∀ x : Fin m, bellmanStep M.P M.c (π x) V x ≤ V (some x))
    (x : Fin m) : costVal M π (some x) ≤ V (some x) := by
  exact matResolvent_mulVec_le_of_le (v := fun y => V (some y))
    (policyMat_nonneg M hπ) (M.hTransient π hπ) (fun y => by
      have hy := hV y
      rwa [bellmanStep_eq_mulVec] at hy) x

lemma le_costVal_of_le_bellman {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ}
    {V : Option (Fin m) → ℝ} (hπ : IsPolicy π)
    (hV : ∀ x : Fin m, V (some x) ≤ bellmanStep M.P M.c (π x) V x)
    (x : Fin m) : V (some x) ≤ costVal M π (some x) := by
  exact le_matResolvent_mulVec_of_le (v := fun y => V (some y))
    (policyMat_nonneg M hπ) (M.hTransient π hπ) (fun y => by
      have hy := hV y
      rwa [bellmanStep_eq_mulVec] at hy) x

lemma eq_costVal_of_eq_bellman {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ}
    {V : Option (Fin m) → ℝ} (hπ : IsPolicy π)
    (hV : ∀ x : Fin m, V (some x) = bellmanStep M.P M.c (π x) V x)
    (x : Fin m) : V (some x) = costVal M π (some x) :=
  le_antisymm
    (le_costVal_of_le_bellman M hπ (fun y => (hV y).le) x)
    (costVal_le_of_bellman_le M hπ (fun y => (hV y).ge) x)

lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma contOn_finset_sum {α ι : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isCompact_actionDist {n : ℕ} : IsCompact { p : Fin n → ℝ | IsActionDist p } := by
  have hsub : { p : Fin n → ℝ | IsActionDist p } ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro p hp a _
    refine ⟨hp.1 a, ?_⟩
    calc p a ≤ ∑ b, p b := Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)
      _ = 1 := hp.2
  have hclosed : IsClosed { p : Fin n → ℝ | IsActionDist p } := by
    have h1 : IsClosed { p : Fin n → ℝ | ∀ a, 0 ≤ p a } := by
      have : { p : Fin n → ℝ | ∀ a, 0 ≤ p a } = ⋂ a : Fin n, { p : Fin n → ℝ | 0 ≤ p a } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed { p : Fin n → ℝ | ∑ a, p a = 1 } :=
      isClosed_eq (cont_finset_sum _ _ fun a _ => continuous_apply a) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma isCompact_FL {m n : ℕ} (M : CMDP m n) (L : Option (Fin m) → ℝ) (x : Fin m) :
    IsCompact (FL M L x) := by
  have hcont : Continuous (fun p : Fin n → ℝ => bellmanStep M.P (fun x' _ => M.d x') p L x) := by
    unfold bellmanStep
    exact cont_finset_sum _ _ fun a _ => (continuous_apply a).mul continuous_const
  exact isCompact_actionDist.inter_right (isClosed_le hcont continuous_const)

lemma continuous_bellmanStep {m n : ℕ} (P : Fin m → Fin n → Fin m → ℝ)
    (h : Fin m → Fin n → ℝ) (V : Option (Fin m) → ℝ) (x : Fin m) :
    Continuous (fun p : Fin n → ℝ => bellmanStep P h p V x) := by
  unfold bellmanStep
  exact cont_finset_sum _ _ fun a _ => (continuous_apply a).mul continuous_const

lemma safeBellman_attained {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    (hne : ∀ x : Fin m, (FL M L x).Nonempty) (V : Option (Fin m) → ℝ) (x : Fin m) :
    ∃ p ∈ FL M L x, IsMinOn (fun q => bellmanStep M.P M.c q V x) (FL M L x) p ∧
      bellmanStep M.P M.c p V x = safeBellman M L V (some x) := by
  have hcomp := isCompact_FL M L x
  have hcont := continuous_bellmanStep M.P M.c V x
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn (hne x) hcont.continuousOn
  refine ⟨p, hp, hmin, ?_⟩
  unfold safeBellman
  have hleast : IsLeast ((fun q => bellmanStep M.P M.c q V x) '' FL M L x)
      (bellmanStep M.P M.c p V x) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmin hq
  exact hleast.csInf_eq.symm

lemma safeBellman_le_step {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    {V : Option (Fin m) → ℝ} {x : Fin m} {p : Fin n → ℝ} (hp : p ∈ FL M L x) :
    safeBellman M L V (some x) ≤ bellmanStep M.P M.c p V x := by
  have hbdd : BddBelow ((fun q => bellmanStep M.P M.c q V x) '' FL M L x) :=
    ((isCompact_FL M L x).image (continuous_bellmanStep M.P M.c V x)).bddBelow
  exact csInf_le hbdd ⟨p, hp, rfl⟩

/-- Exact cost-shaping function (correcting the sign typo in Appendix C.1 eq. (eq:eps_exact),
    where `π* - π_B` is needed rather than `π_B - π*`). -/
noncomputable def exactEps {m n : ℕ} (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ)
    (x : Fin m) : ℝ :=
  ∑ a, (πStar x a - πB x a) * ∑ x', M.P x a x' * constrVal M πStar (some x')

lemma lem1_identity {m n : ℕ} (M : CMDP m n) {πB πStar : Fin m → Fin n → ℝ}
    (hB : IsPolicy πB) (hS : IsPolicy πStar) :
    ∀ x : Fin m, lyapEps M πB (exactEps M πB πStar) (some x) = constrVal M πStar (some x) := by
  have hfix : ∀ y : Fin m, constrVal M πStar (some y) =
      (M.d y + exactEps M πB πStar y) +
        Matrix.mulVec (policyMat M.P πB) (fun z => constrVal M πStar (some z)) y := by
    intro y
    have hbell := constrVal_eq_bellman M hS y
    rw [bellmanStep_d_eq M ⟨hS.1 y, hS.2 y⟩] at hbell
    have hex : exactEps M πB πStar y =
        ∑ a, πStar y a * (∑ x', M.P y a x' * constrVal M πStar (some x')) -
        ∑ a, πB y a * (∑ x', M.P y a x' * constrVal M πStar (some x')) := by
      unfold exactEps
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hmv : Matrix.mulVec (policyMat M.P πB) (fun z => constrVal M πStar (some z)) y =
        ∑ a, πB y a * ∑ x', M.P y a x' * constrVal M πStar (some x') := by
      unfold policyMat Matrix.mulVec dotProduct
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x' _ => by ring
    linarith [hbell, hmv, hex]
  intro x
  exact (eq_matResolvent_mulVec_of_eq (policyMat_nonneg M hB) (M.hTransient πB hB) hfix x).symm

lemma lem1_eps_bound_dBar {m n : ℕ} (M : CMDP m n) {πB πStar : Fin m → Fin n → ℝ}
    (hS : IsPolicy πStar) (x : Fin m) :
    |exactEps M πB πStar x| ≤ 2 * dBar M * dtv (πStar x) (πB x) := by
  unfold exactEps dtv
  calc |∑ a, (πStar x a - πB x a) * ∑ x', M.P x a x' * constrVal M πStar (some x')|
      ≤ ∑ a, |(πStar x a - πB x a) * ∑ x', M.P x a x' * constrVal M πStar (some x')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |πB x a - πStar x a| * |∑ x', M.P x a x' * constrVal M πStar (some x')| := by
        congr 1; ext a; rw [abs_mul, abs_sub_comm]
    _ ≤ ∑ a, |πB x a - πStar x a| * dBar M := by
        refine Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hnn : 0 ≤ ∑ x', M.P x a x' * constrVal M πStar (some x') :=
          Finset.sum_nonneg fun x' _ => mul_nonneg (M.hP_nonneg x a x') (constrVal_nonneg M hS _)
        rw [abs_of_nonneg hnn]
        calc ∑ x', M.P x a x' * constrVal M πStar (some x')
            ≤ ∑ x', M.P x a x' * dBar M :=
              Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left (constrVal_le_dBar M hS x') (M.hP_nonneg x a x')
          _ = (∑ x', M.P x a x') * dBar M := by rw [← Finset.sum_mul]
          _ ≤ 1 * dBar M := mul_le_mul_of_nonneg_right (M.hP_sum_le x a) (dBar_nonneg M)
          _ = dBar M := one_mul _
    _ = 2 * dBar M * ((1 / 2 : ℝ) * ∑ a, |πB x a - πStar x a|) := by
        rw [← Finset.sum_mul]; ring

lemma lem1_eps_bound_epsStar {m n : ℕ} (M : CMDP m n) {πB πStar : Fin m → Fin n → ℝ}
    (hS : IsPolicy πStar) (x : Fin m) :
    |exactEps M πB πStar x| ≤ epsStar M πStar πB x := by
  calc |exactEps M πB πStar x|
      ≤ 2 * dBar M * dtv (πStar x) (πB x) := lem1_eps_bound_dBar M hS x
    _ ≤ 2 * (M.T_bar * M.D_max) * dtv (πStar x) (πB x) := by
        have hdtv := dtv_nonneg (πStar x) (πB x)
        have hdb := dBar_le_T_bar_D_max M
        nlinarith
    _ = epsStar M πStar πB x := by unfold epsStar; ring

-- === MODULE: M02_Claim1_Claim2.lean ===
-- =========================================================================
-- Claim 1: Lemma 1 (lem:existence_L) with Lyapunov-set membership L_ε ∈ L_{π_B}(x_0, d_0)
-- =========================================================================

/-- Lemma 1 (lem:existence_L) strengthened as stated in its introducing paragraph:
    there exists `ε : X' → ℝ` such that `L_ε = D_{π*}`, `L_ε(x_Term) = 0`, AND
    `L_ε ∈ L_{π_B}(x_0, d_0)` (in particular `T_{π_B, d}[L_ε] ≤ L_ε` and `L_ε(x_0) ≤ d_0`). -/
def claim_1 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ),
    IsFeasible M πB → IsOptimal M πStar →
    ∃ ε : Fin m → ℝ,
      (∀ x : Fin m, lyapEps M πB ε (some x) = constrVal M πStar (some x)) ∧
      lyapEps M πB ε none = 0 ∧
      InLyapSet M πB (lyapEps M πB ε)

-- 2-state, 2-action finite-horizon DAG counterexample (`0 -> 1 -> term`, so `Q^2 = 0`, `T_bar = 2`):
--   d(0) = 0, d(1) = 1, D_max = 1 > 0, d0 = 2.
--   State 1 always terminates with cost 0; so D_π(1) = 1 for every policy π.
--   State 0: action 0 goes to state 1 with cost 1; action 1 terminates with cost 0.
--   πStar plays action 1 at state 0: C_{π*}(0) = 0 (optimal), D_{π*}(0) = 0, D_{π*}(1) = 1.
--   πB puts prob 1/100 on action 0 and 99/100 on action 1 at state 0: feasible (and even satisfies
--   Assumption 1!), yet T_{π_B, d}[D_{π*}](0) = 0 + 1/100 = 1/100 > 0 = D_{π*}(0).

def lem1CE_P : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun x a x' => if x = 0 ∧ a = 0 ∧ x' = 1 then 1 else 0

lemma lem1CE_pow2 (π : Fin 2 → Fin 2 → ℝ) : (policyMat lem1CE_P π) ^ 2 = 0 := by
  ext x y
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;>
    simp [policyMat, lem1CE_P]

noncomputable def lem1CE : CMDP 2 2 where
  hm := by norm_num
  hn := by norm_num
  P := lem1CE_P
  hP_nonneg := fun x a x' => by dsimp [lem1CE_P]; split_ifs <;> norm_num
  hP_sum_le := fun x a => by
    rw [Fin.sum_univ_two]; fin_cases x <;> fin_cases a <;> simp [lem1CE_P]
  c := fun x a => if x = 0 ∧ a = 0 then 1 else 0
  C_max := 1
  hC_max := by norm_num
  hc_nonneg := fun x a => by split_ifs <;> norm_num
  hc_le := fun x a => by split_ifs <;> norm_num
  d := fun x => if x = 1 then 1 else 0
  D_max := 1
  hD_max := by norm_num
  hd_nonneg := fun x => by split_ifs <;> norm_num
  hd_le := fun x => by split_ifs <;> norm_num
  x0 := 0
  d0 := 2
  hd0 := by norm_num
  T_bar := 2
  hT_bar := by norm_num
  hTransient := fun π _ => ⟨2, by norm_num, lem1CE_pow2 π⟩

noncomputable def lem1CE_πB : Fin 2 → Fin 2 → ℝ :=
  fun x a => if x = 0 then (if a = 0 then (1 / 100 : ℝ) else 99 / 100) else (if a = 1 then 1 else 0)

def lem1CE_πStar : Fin 2 → Fin 2 → ℝ :=
  fun _ a => if a = 1 then 1 else 0

lemma lem1CE_πB_policy : IsPolicy lem1CE_πB := by
  refine ⟨fun x a => by fin_cases x <;> fin_cases a <;> norm_num [lem1CE_πB], fun x => ?_⟩
  rw [Fin.sum_univ_two]; fin_cases x <;> norm_num [lem1CE_πB]

lemma lem1CE_πStar_policy : IsPolicy lem1CE_πStar := by
  refine ⟨fun x a => by fin_cases a <;> norm_num [lem1CE_πStar], fun x => ?_⟩
  rw [Fin.sum_univ_two]; norm_num [lem1CE_πStar]

lemma lem1CE_constrVal_eq (π : Fin 2 → Fin 2 → ℝ) (hπ : IsPolicy π) :
    constrVal lem1CE π (some 0) = π 0 0 ∧ constrVal lem1CE π (some 1) = 1 := by
  have h1 : constrVal lem1CE π (some 1) = 1 := by
    rw [constrVal_eq_bellman lem1CE hπ 1, bellmanStep_d_eq lem1CE ⟨hπ.1 1, hπ.2 1⟩]
    simp [lem1CE, lem1CE_P]
  have h0 : constrVal lem1CE π (some 0) = π 0 0 := by
    rw [constrVal_eq_bellman lem1CE hπ 0, bellmanStep_d_eq lem1CE ⟨hπ.1 0, hπ.2 0⟩]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h1]
    simp [lem1CE, lem1CE_P]
  exact ⟨h0, h1⟩

lemma lem1CE_πB_feasible : IsFeasible lem1CE lem1CE_πB := by
  refine ⟨lem1CE_πB_policy, ?_⟩
  change constrVal lem1CE lem1CE_πB (some 0) ≤ 2
  rw [(lem1CE_constrVal_eq lem1CE_πB lem1CE_πB_policy).1]
  norm_num [lem1CE_πB]

lemma lem1CE_πStar_optimal : IsOptimal lem1CE lem1CE_πStar := by
  have hfeas : IsFeasible lem1CE lem1CE_πStar := by
    refine ⟨lem1CE_πStar_policy, ?_⟩
    change constrVal lem1CE lem1CE_πStar (some 0) ≤ 2
    rw [(lem1CE_constrVal_eq lem1CE_πStar lem1CE_πStar_policy).1]
    norm_num [lem1CE_πStar]
  have hcost0 : costVal lem1CE lem1CE_πStar (some 0) = 0 := by
    have h1 : costVal lem1CE lem1CE_πStar (some 1) = 0 := by
      rw [costVal_eq_bellman lem1CE lem1CE_πStar_policy 1]
      simp [bellmanStep, lem1CE, lem1CE_P, lem1CE_πStar]
    rw [costVal_eq_bellman lem1CE lem1CE_πStar_policy 0]
    unfold bellmanStep
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h1]
    simp [lem1CE, lem1CE_P, lem1CE_πStar]
  refine ⟨hfeas, fun π' hπ' => ?_⟩
  change costVal lem1CE lem1CE_πStar (some 0) ≤ costVal lem1CE π' (some 0)
  rw [hcost0]
  exact costVal_nonneg lem1CE hπ'.1 (some 0)

/-- The counterexample to Lemma 1 even satisfies Assumption 1 (and strict feasibility `D_{π_B}(x_0) < d_0`),
    proving that `L_ε ∈ L_{π_B}(x_0, d_0)` with `L_ε = D_{π*}` fails even under all hypotheses of Theorem 1. -/
theorem lem1CE_satisfies_assumption1 : Assumption1 lem1CE lem1CE_πB lem1CE_πStar := by
  have hdBar_eq : dBar lem1CE = 1 := by
    have hle : dBar lem1CE ≤ 1 := by
      refine csSup_le ⟨constrVal lem1CE lem1CE_πStar (some 1), lem1CE_πStar, 1,
        lem1CE_πStar_policy, rfl⟩ ?_
      rintro v ⟨π, x, hπ, rfl⟩
      have ⟨h0, h1⟩ := lem1CE_constrVal_eq π hπ
      fin_cases x
      · change constrVal lem1CE π (some 0) ≤ 1
        rw [h0]
        have := Finset.single_le_sum (fun a _ => hπ.1 0 a) (Finset.mem_univ (0 : Fin 2))
        linarith [hπ.2 0]
      · change constrVal lem1CE π (some 1) ≤ 1
        rw [h1]
    have hge : 1 ≤ dBar lem1CE := by
      have := constrVal_le_dBar lem1CE lem1CE_πStar_policy 1
      rwa [(lem1CE_constrVal_eq lem1CE_πStar lem1CE_πStar_policy).2] at this
    exact le_antisymm hle hge
  refine ⟨by norm_num [lem1CE], by norm_num [lem1CE], by rw [hdBar_eq]; norm_num [lem1CE],
    lem1CE_πB_feasible, lem1CE_πStar_optimal, fun x => ?_⟩
  have hx0 : lem1CE.x0 = 0 := rfl
  rw [hdBar_eq, hx0, (lem1CE_constrVal_eq lem1CE_πB lem1CE_πB_policy).1]
  unfold epsStar dtv
  fin_cases x <;> norm_num [lem1CE, lem1CE_πB, lem1CE_πStar, Fin.sum_univ_two]

/-- Refutation of Lemma 1 (`claim_1`) when `L_ε ∈ L_{π_B}(x_0, d_0)` is included in its conclusion. -/
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨ε, hEq, _, hInL⟩ := h 2 2 lem1CE lem1CE_πB lem1CE_πStar lem1CE_πB_feasible lem1CE_πStar_optimal
  have hLyap0 := hInL.2.2.1 0
  have hL0 : lyapEps lem1CE lem1CE_πB ε (some 0) = 0 := by
    rw [hEq 0, (lem1CE_constrVal_eq lem1CE_πStar lem1CE_πStar_policy).1]
    norm_num [lem1CE_πStar]
  have hL1 : lyapEps lem1CE lem1CE_πB ε (some 1) = 1 := by
    rw [hEq 1, (lem1CE_constrVal_eq lem1CE_πStar lem1CE_πStar_policy).2]
  rw [bellmanStep_d_eq lem1CE ⟨lem1CE_πB_policy.1 0, lem1CE_πB_policy.2 0⟩, hL0] at hLyap0
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hL1] at hLyap0
  simp [lem1CE, lem1CE_P, lem1CE_πB] at hLyap0
  norm_num at hLyap0

-- =========================================================================
-- Claim 2: Theorem 1 (thm:L_star) — MAIN
-- =========================================================================

lemma lyapEps_star_baseline_props {m n : ℕ} (M : CMDP m n) {πB πStar : Fin m → Fin n → ℝ}
    (hB : IsPolicy πB) (hS : IsPolicy πStar) :
    let L := lyapEps M πB (epsStar M πStar πB)
    (∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (πB x) L x ≤ L (some x)) ∧
    (∀ x : Fin m, max (constrVal M πStar (some x)) (constrVal M πB (some x)) ≤ L (some x)) ∧
    (∀ x : Fin m, 0 ≤ max (constrVal M πStar (some x)) (constrVal M πB (some x))) := by
  intro L
  have hε_nn : ∀ x, 0 ≤ epsStar M πStar πB x := fun x =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [M.hT_bar])) M.hD_max.le)
      (dtv_nonneg _ _)
  have h1 : ∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (πB x) L x ≤ L (some x) := by
    intro x
    have heq := lyapEps_bellman_eq M hB (epsStar M πStar πB) x
    linarith [hε_nn x]
  have hgeB : ∀ x : Fin m, constrVal M πB (some x) ≤ L (some x) :=
    fun x => constrVal_le_of_lyap_ineq M hB h1 x
  have hgeS : ∀ x : Fin m, constrVal M πStar (some x) ≤ L (some x) := by
    intro x
    rw [← lem1_identity M hB hS x]
    refine mulVec_mono_of_nonneg (matResolvent_nonneg (policyMat_nonneg M hB)) ?_ x
    intro y
    have hbd := (abs_le.mp (lem1_eps_bound_epsStar M (πB := πB) hS y)).2
    linarith
  exact ⟨h1, fun x => max_le (hgeS x) (hgeB x),
    fun x => le_trans (constrVal_nonneg M hB (some x)) (le_max_right _ _)⟩

/-- Theorem 1 (thm:L_star): Under Assumption 1 (with strictly positive denominators and
    uniform pathwise hitting-time bound `T* ≤ T_bar`), `L_{ε*}` satisfies (2), (3), belongs to
    `L_{π_B}(x_0, d_0)`, and `F_{L_{ε*}}` contains an optimal policy. -/
def claim_2 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ),
    Assumption1 M πB πStar →
    let L := lyapEps M πB (epsStar M πStar πB)
    (∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (πB x) L x ≤ L (some x)) ∧
    (∀ x : Fin m, max (constrVal M πStar (some x)) (constrVal M πB (some x)) ≤ L (some x)) ∧
    (∀ x : Fin m, 0 ≤ max (constrVal M πStar (some x)) (constrVal M πB (some x))) ∧
    (∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (πStar x) L x ≤ L (some x)) ∧
    L (some M.x0) ≤ M.d0 ∧
    InLyapSet M πB L ∧
    (∃ πOpt : Fin m → Fin n → ℝ, IsOptimal M πOpt ∧ ∀ x : Fin m, πOpt x ∈ FL M L x)

theorem prove_claim_2 : claim_2 := by
  intro m n M πB πStar hA
  rcases hA with ⟨hDp, hTDp, hdenom_pos, hBfeas, hSopt, hcond⟩
  have hB : IsPolicy πB := hBfeas.1
  have hS : IsPolicy πStar := hSopt.1.1
  have hTp : 0 < M.T_bar := by linarith [M.hT_bar]
  intro L
  have ⟨hBase1, hBase2, hBase3⟩ := lyapEps_star_baseline_props M hB hS
  have hLx0 : L (some M.x0) ≤ M.d0 := by
    have hsplit : L (some M.x0) =
        constrVal M πB (some M.x0) +
          Matrix.mulVec (matResolvent (policyMat M.P πB)) (epsStar M πStar πB) M.x0 := by
      dsimp [L, lyapEps, constrVal]
      exact congrFun (Matrix.mulVec_add _ M.d (epsStar M πStar πB)) M.x0
    have hDbound : ∀ x : Fin m, epsStar M πStar πB x ≤
        (M.d0 - constrVal M πB (some M.x0)) / M.T_bar := by
      intro x
      have hx := le_trans (hcond x) (mul_le_mul_of_nonneg_left (min_le_left _ _) hDp.le)
      have heq : M.D_max * ((M.d0 - constrVal M πB (some M.x0)) / (M.T_bar * M.D_max)) =
          (M.d0 - constrVal M πB (some M.x0)) / M.T_bar := by
        field_simp [hDp.ne', hTp.ne']
      rwa [heq] at hx
    have hTsum : ∑ y, matResolvent (policyMat M.P πB) M.x0 y ≤ M.T_bar :=
      matResolvent_row_sum_le (policyMat_nonneg M hB) (policyMat_row_sum_le M hB)
        (M.hTransient πB hB) M.x0
    have hslack_nn : 0 ≤ M.d0 - constrVal M πB (some M.x0) := by linarith [hBfeas.2]
    have hterm : Matrix.mulVec (matResolvent (policyMat M.P πB)) (epsStar M πStar πB) M.x0 ≤
        M.d0 - constrVal M πB (some M.x0) := by
      change ∑ y, matResolvent (policyMat M.P πB) M.x0 y * epsStar M πStar πB y ≤ _
      calc ∑ y, matResolvent (policyMat M.P πB) M.x0 y * epsStar M πStar πB y
          ≤ ∑ y, matResolvent (policyMat M.P πB) M.x0 y *
              ((M.d0 - constrVal M πB (some M.x0)) / M.T_bar) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hDbound y) (matResolvent_nonneg (policyMat_nonneg M hB) _ _)
        _ = (∑ y, matResolvent (policyMat M.P πB) M.x0 y) *
              ((M.d0 - constrVal M πB (some M.x0)) / M.T_bar) := by rw [← Finset.sum_mul]
        _ ≤ M.T_bar * ((M.d0 - constrVal M πB (some M.x0)) / M.T_bar) :=
            mul_le_mul_of_nonneg_right hTsum (div_nonneg hslack_nn hTp.le)
        _ = M.d0 - constrVal M πB (some M.x0) := by field_simp [hTp.ne']
    linarith [hsplit, hterm]
  have hOptBell : ∀ x : Fin m,
      bellmanStep M.P (fun x' _ => M.d x') (πStar x) L x ≤ L (some x) := by
    intro x
    have hdb_nn : 0 ≤ dBar M := dBar_nonneg M
    have hdb_le : dBar M ≤ M.T_bar * M.D_max := dBar_le_T_bar_D_max M
    let ε := exactEps M πB πStar
    let g : Fin m → ℝ := fun y => epsStar M πStar πB y - ε y
    let w : Fin m → ℝ := Matrix.mulVec (matResolvent (policyMat M.P πB)) g
    have hL_eq : ∀ y : Fin m, L (some y) = constrVal M πStar (some y) + w y := by
      intro y
      rw [← lem1_identity M hB hS y]
      dsimp [L, lyapEps, w, g]
      have hvec : (fun z => M.d z + epsStar M πStar πB z) =
          (fun z => M.d z + ε z) + (fun z => epsStar M πStar πB z - ε z) := by
        ext z; simp
      rw [hvec, Matrix.mulVec_add]
      rfl
    have hε_bound : ∀ y : Fin m, |ε y| ≤ 2 * dBar M * dtv (πStar y) (πB y) :=
      fun y => lem1_eps_bound_dBar M hS y
    have hg_lo : ∀ y : Fin m,
        2 * (M.T_bar * M.D_max - dBar M) * dtv (πStar y) (πB y) ≤ g y := by
      intro y
      have h1 := (abs_le.mp (hε_bound y)).2
      dsimp [g, epsStar]
      linarith
    have hg_hi : ∀ y : Fin m,
        g y ≤ 2 * (M.T_bar * M.D_max + dBar M) * dtv (πStar y) (πB y) := by
      intro y
      have h1 := (abs_le.mp (hε_bound y)).1
      dsimp [g, epsStar]
      linarith
    have hg_nn : ∀ y : Fin m, 0 ≤ g y := fun y =>
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (dtv_nonneg _ _)) (hg_lo y)
    have hw_nn : ∀ y : Fin m, 0 ≤ w y := fun y =>
      mulVec_nonneg_of_nonneg (matResolvent_nonneg (policyMat_nonneg M hB)) hg_nn y
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨M.x0, Finset.mem_univ M.x0⟩
    let gMax : ℝ := Finset.univ.sup' hne g
    have hg_le_max : ∀ y : Fin m, g y ≤ gMax := fun y =>
      Finset.le_sup' g (Finset.mem_univ y)
    have hgMax_nn : 0 ≤ gMax := le_trans (hg_nn M.x0) (hg_le_max M.x0)
    have hw_le : ∀ y : Fin m, w y ≤ M.T_bar * gMax := by
      intro y
      change ∑ z, matResolvent (policyMat M.P πB) y z * g z ≤ M.T_bar * gMax
      calc ∑ z, matResolvent (policyMat M.P πB) y z * g z
          ≤ ∑ z, matResolvent (policyMat M.P πB) y z * gMax :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hg_le_max z)
                (matResolvent_nonneg (policyMat_nonneg M hB) _ _)
        _ = (∑ z, matResolvent (policyMat M.P πB) y z) * gMax := by rw [← Finset.sum_mul]
        _ ≤ M.T_bar * gMax :=
            mul_le_mul_of_nonneg_right
              (matResolvent_row_sum_le (policyMat_nonneg M hB) (policyMat_row_sum_le M hB)
                (M.hTransient πB hB) y) hgMax_nn
    have hdtv_bound : ∀ y : Fin m,
        2 * M.T_bar * dtv (πStar y) (πB y) ≤
          (M.T_bar * M.D_max - dBar M) / (M.T_bar * M.D_max + dBar M) := by
      intro y
      have hy := le_trans (hcond y)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hDp.le)
      have hmul : M.D_max * (2 * M.T_bar * dtv (πStar y) (πB y)) ≤
          M.D_max * ((M.T_bar * M.D_max - dBar M) / (M.T_bar * M.D_max + dBar M)) := by
        unfold epsStar at hy; linarith
      exact le_of_mul_le_mul_left hmul hDp
    have hgMax_bound : 2 * M.T_bar * gMax * dtv (πStar x) (πB x) ≤ g x := by
      obtain ⟨y0, _, hy0⟩ := Finset.exists_mem_eq_sup' hne g
      have h1 : gMax ≤ 2 * (M.T_bar * M.D_max + dBar M) * dtv (πStar y0) (πB y0) := by
        change Finset.univ.sup' hne g ≤ _
        rw [hy0]; exact hg_hi y0
      have h2 : 2 * M.T_bar * gMax ≤ 2 * (M.T_bar * M.D_max - dBar M) := by
        have hmul : (2 * M.T_bar * dtv (πStar y0) (πB y0)) * (M.T_bar * M.D_max + dBar M) ≤
            M.T_bar * M.D_max - dBar M :=
          (le_div_iff₀ hdenom_pos).mp (hdtv_bound y0)
        nlinarith [h1, hmul]
      calc 2 * M.T_bar * gMax * dtv (πStar x) (πB x)
          ≤ 2 * (M.T_bar * M.D_max - dBar M) * dtv (πStar x) (πB x) :=
            mul_le_mul_of_nonneg_right h2 (dtv_nonneg _ _)
        _ ≤ g x := hg_lo x
    have hbellS : bellmanStep M.P (fun x' _ => M.d x') (πStar x) L x =
        constrVal M πStar (some x) +
          Matrix.mulVec (policyMat M.P πStar) w x := by
      rw [bellmanStep_eq_mulVec]
      have hdS : policyCost (fun x' _ => M.d x') πStar = M.d := by
        funext z; unfold policyCost; rw [← Finset.sum_mul, hS.2 z, one_mul]
      rw [hdS]
      have hsplit : (fun z => L (some z)) = (fun z => constrVal M πStar (some z)) + w := by
        ext z; exact hL_eq z
      rw [hsplit, Matrix.mulVec_add]
      have hcS := congrFun (matResolvent_mulVec_eq (M.hTransient πStar hS) M.d) x
      have h1 : constrVal M πStar (some x) =
          M.d x + Matrix.mulVec (policyMat M.P πStar) (fun z => constrVal M πStar (some z)) x :=
        hcS
      rw [Pi.add_apply, ← add_assoc, ← h1]
    have hw_eq : w x = g x + Matrix.mulVec (policyMat M.P πB) w x :=
      congrFun (matResolvent_mulVec_eq (M.hTransient πB hB) g) x
    have hdiff_bound :
        Matrix.mulVec (policyMat M.P πStar) w x - Matrix.mulVec (policyMat M.P πB) w x ≤
          2 * M.T_bar * gMax * dtv (πStar x) (πB x) := by
      have hrewrite :
          Matrix.mulVec (policyMat M.P πStar) w x - Matrix.mulVec (policyMat M.P πB) w x =
            ∑ a, (πStar x a - πB x a) * ∑ x', M.P x a x' * w x' := by
        unfold policyMat Matrix.mulVec dotProduct
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1 <;>
        · simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; ext a; congr 1; ext x'; ring
      rw [hrewrite]
      calc ∑ a, (πStar x a - πB x a) * ∑ x', M.P x a x' * w x'
          ≤ ∑ a, |(πStar x a - πB x a) * ∑ x', M.P x a x' * w x'| :=
            Finset.sum_le_sum fun a _ => le_abs_self _
        _ = ∑ a, |πB x a - πStar x a| * |∑ x', M.P x a x' * w x'| := by
            congr 1; ext a; rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ a, |πB x a - πStar x a| * (M.T_bar * gMax) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hnn : 0 ≤ ∑ x', M.P x a x' * w x' :=
              Finset.sum_nonneg fun x' _ => mul_nonneg (M.hP_nonneg x a x') (hw_nn x')
            rw [abs_of_nonneg hnn]
            calc ∑ x', M.P x a x' * w x'
                ≤ ∑ x', M.P x a x' * (M.T_bar * gMax) :=
                  Finset.sum_le_sum fun x' _ =>
                    mul_le_mul_of_nonneg_left (hw_le x') (M.hP_nonneg x a x')
              _ = (∑ x', M.P x a x') * (M.T_bar * gMax) := by rw [← Finset.sum_mul]
              _ ≤ 1 * (M.T_bar * gMax) :=
                  mul_le_mul_of_nonneg_right (M.hP_sum_le x a) (mul_nonneg hTp.le hgMax_nn)
              _ = M.T_bar * gMax := one_mul _
        _ = 2 * M.T_bar * gMax * dtv (πStar x) (πB x) := by
            unfold dtv; rw [← Finset.sum_mul]; ring
    linarith [hL_eq x, hbellS, hw_eq, hdiff_bound, hgMax_bound]
  have hInL : InLyapSet M πB L := by
    refine ⟨?_, rfl, hBase1, hLx0⟩
    intro x; cases x with
    | none => simp [L, lyapEps]
    | some z => exact le_trans (hBase3 z) (hBase2 z)
  have hmemS : ∀ x : Fin m, πStar x ∈ FL M L x :=
    fun x => ⟨⟨hS.1 x, hS.2 x⟩, hOptBell x⟩
  exact ⟨hBase1, hBase2, hBase3, hOptBell, hLx0, hInL, ⟨πStar, hSopt, hmemS⟩⟩

-- === MODULE: M03_Claim3_Claim5.lean ===
-- =========================================================================
-- Safe Bellman operator properties & Claim 5 (Proposition 3, Appendix C.3)
-- =========================================================================

lemma isCompact_FL_pi {m n : ℕ} (M : CMDP m n) (L : Option (Fin m) → ℝ) :
    IsCompact { π : Fin m → Fin n → ℝ | ∀ x : Fin m, π x ∈ FL M L x } := by
  have : { π : Fin m → Fin n → ℝ | ∀ x : Fin m, π x ∈ FL M L x } =
      Set.pi Set.univ (fun x => FL M L x) := by
    ext π; simp
  rw [this]
  exact isCompact_univ_pi fun x => isCompact_FL M L x

lemma continuous_policyMat {m n : ℕ} (P : Fin m → Fin n → Fin m → ℝ) :
    Continuous (fun π : Fin m → Fin n → ℝ => policyMat P π) := by
  refine continuous_pi fun x => continuous_pi fun x' => ?_
  unfold policyMat
  exact cont_finset_sum _ _ fun a _ =>
    (Continuous.comp (f := fun π : Fin m → Fin n → ℝ => π x) (g := fun p : Fin n → ℝ => p a)
      (continuous_apply a) (continuous_apply x)).mul continuous_const

lemma continuous_inv_on_transient {m n : ℕ} (M : CMDP m n)
    (S : Set (Fin m → Fin n → ℝ)) (hS : ∀ π ∈ S, IsPolicy π) :
    ContinuousOn (fun π : Fin m → Fin n → ℝ => (1 - policyMat M.P π)⁻¹) S := by
  intro π hπ
  have hu : IsUnit (1 - policyMat M.P π) :=
    isUnit_one_sub_of_transient (M.hTransient π (hS π hπ))
  have hdet_ne : (1 - policyMat M.P π).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hmat_cont : Continuous (fun π' : Fin m → Fin n → ℝ => 1 - policyMat M.P π') :=
    continuous_const.sub (continuous_policyMat M.P)
  have hinv_eq : ∀ π' : Fin m → Fin n → ℝ,
      (1 - policyMat M.P π')⁻¹ =
        ((1 - policyMat M.P π').det)⁻¹ • (1 - policyMat M.P π').adjugate := fun π' => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  simp_rw [hinv_eq]
  have hdet_cont : Continuous (fun π' : Fin m → Fin n → ℝ => (1 - policyMat M.P π').det) :=
    hmat_cont.matrix_det
  have hadj_cont : Continuous (fun π' : Fin m → Fin n → ℝ => (1 - policyMat M.P π').adjugate) :=
    hmat_cont.matrix_adjugate
  exact ((hdet_cont.continuousAt.inv₀ hdet_ne).smul hadj_cont.continuousAt).continuousWithinAt

lemma exists_set_weight_vector {m n : ℕ} (M : CMDP m n)
    (Fx : Fin m → Set (Fin n → ℝ))
    (hFx_comp : ∀ x : Fin m, IsCompact (Fx x))
    (hFx_sub : ∀ (x : Fin m) (p : Fin n → ℝ), p ∈ Fx x → IsActionDist p)
    (hne : ∀ x : Fin m, (Fx x).Nonempty) :
    ∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ (x : Fin m) (p : Fin n → ℝ), p ∈ Fx x →
        ∑ a, p a * ∑ x', M.P x a x' * ρ (some x') ≤ γ * ρ (some x) := by
  let S : Set (Fin m → Fin n → ℝ) := { π | ∀ x : Fin m, π x ∈ Fx x }
  have hS_comp : IsCompact S := by
    have : S = Set.pi Set.univ Fx := by ext π; simp [S]
    rw [this]; exact isCompact_univ_pi hFx_comp
  have hS_pol : ∀ π ∈ S, IsPolicy π := fun π hπ =>
    ⟨fun x a => (hFx_sub x (π x) (hπ x)).1 a, fun x => (hFx_sub x (π x) (hπ x)).2⟩
  have hS_ne : S.Nonempty := by
    choose π0 hπ0 using hne
    exact ⟨π0, hπ0⟩
  let obj : (Fin m → Fin n → ℝ) → ℝ :=
    fun π => ∑ x : Fin m, Matrix.mulVec (1 - policyMat M.P π)⁻¹ (fun _ => 1) x
  have hobj_cont : ContinuousOn obj S := by
    have hinv := continuous_inv_on_transient M S hS_pol
    refine contOn_finset_sum _ _ fun x _ => ?_
    change ContinuousOn (fun π => ∑ y, (1 - policyMat M.P π)⁻¹ x y * 1) S
    refine contOn_finset_sum _ _ fun y _ => ?_
    have he : ContinuousOn (fun π => (1 - policyMat M.P π)⁻¹ x y) S :=
      (Continuous.comp (f := fun A : Matrix (Fin m) (Fin m) ℝ => A x) (g := fun r : Fin m → ℝ => r y)
        (continuous_apply y) (continuous_apply x)).comp_continuousOn hinv
    exact he.mul continuousOn_const
  obtain ⟨πMax, hπMax_mem, hπMax_max⟩ := hS_comp.exists_isMaxOn hS_ne hobj_cont
  have hπMax_pol : IsPolicy πMax := hS_pol πMax hπMax_mem
  have hN_eq : ∀ π ∈ S, matResolvent (policyMat M.P π) = (1 - policyMat M.P π)⁻¹ :=
    fun π hπ => matResolvent_eq_inv (M.hTransient π (hS_pol π hπ))
  let w : Fin m → ℝ := Matrix.mulVec (matResolvent (policyMat M.P πMax)) (fun _ => 1)
  have hw_ge1 : ∀ x : Fin m, 1 ≤ w x := fun x => by
    simpa [w, Matrix.mulVec, dotProduct] using
      matResolvent_row_sum_ge_one (policyMat_nonneg M hπMax_pol) (M.hTransient πMax hπMax_pol) x
  have hw_leT : ∀ x : Fin m, w x ≤ M.T_bar := fun x => by
    simpa [w, Matrix.mulVec, dotProduct] using
      matResolvent_row_sum_le (policyMat_nonneg M hπMax_pol) (policyMat_row_sum_le M hπMax_pol)
        (M.hTransient πMax hπMax_pol) x
  have hw_eq : ∀ x : Fin m, w x = 1 + Matrix.mulVec (policyMat M.P πMax) w x := fun x =>
    congrFun (matResolvent_mulVec_eq (M.hTransient πMax hπMax_pol) (fun _ => 1)) x
  let ρ : Option (Fin m) → ℝ
    | none => 1
    | some x => w x
  have hstep_le : ∀ (x : Fin m) (p : Fin n → ℝ), p ∈ Fx x →
      1 + ∑ a, p a * ∑ x', M.P x a x' * w x' ≤ w x := by
    intro x0 p0 hp0
    by_contra hlt
    push Not at hlt
    let π' : Fin m → Fin n → ℝ := Function.update πMax x0 p0
    have hπ'_mem : π' ∈ S := by
      intro x
      by_cases hx : x = x0
      · subst hx; simpa [π'] using hp0
      · simpa [π', hx] using hπMax_mem x
    have hπ'_pol : IsPolicy π' := hS_pol π' hπ'_mem
    let w' : Fin m → ℝ := Matrix.mulVec (matResolvent (policyMat M.P π')) (fun _ => 1)
    let δ : Fin m → ℝ := fun x => 1 + Matrix.mulVec (policyMat M.P π') w x - w x
    have hδ_eq : ∀ x, (x = x0 → 0 < δ x) ∧ (x ≠ x0 → δ x = 0) := by
      intro x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · subst hx
        have hmv : Matrix.mulVec (policyMat M.P π') w x =
            ∑ a, p0 a * ∑ x', M.P x a x' * w x' := by
          unfold policyMat Matrix.mulVec dotProduct
          simp only [π', Function.update_self]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x' _ => by ring
        change 0 < 1 + Matrix.mulVec (policyMat M.P π') w x - w x
        linarith [hmv, hlt]
      · have hmv : Matrix.mulVec (policyMat M.P π') w x =
            Matrix.mulVec (policyMat M.P πMax) w x := by
          unfold policyMat Matrix.mulVec dotProduct
          simp [π', hx]
        change 1 + Matrix.mulVec (policyMat M.P π') w x - w x = 0
        linarith [hmv, hw_eq x]
    have hδ_nn : ∀ x, 0 ≤ δ x := fun x => by
      by_cases hx : x = x0
      · exact ((hδ_eq x).1 hx).le
      · rw [(hδ_eq x).2 hx]
    have hdiff_eq : ∀ x, w' x - w x =
        Matrix.mulVec (matResolvent (policyMat M.P π')) δ x := by
      intro x
      have h1 : Matrix.mulVec (1 - policyMat M.P π') w' = fun _ => 1 := by
        dsimp [w']
        rw [Matrix.mulVec_mulVec, one_sub_mul_matResolvent (M.hTransient π' hπ'_pol),
          Matrix.one_mulVec]
      have h2 : Matrix.mulVec (1 - policyMat M.P π') w = (fun _ => 1) - δ := by
        ext y
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, δ]
        ring
      have h3 : Matrix.mulVec (1 - policyMat M.P π') (w' - w) = δ := by
        rw [Matrix.mulVec_sub, h1, h2]; ext y; simp
      have h4 : w' - w = Matrix.mulVec (matResolvent (policyMat M.P π')) δ := by
        rw [← h3, Matrix.mulVec_mulVec, matResolvent_mul_one_sub (M.hTransient π' hπ'_pol),
          Matrix.one_mulVec]
      exact congrFun h4 x
    have hdiff_nn : ∀ x, w x ≤ w' x := fun x => by
      have := mulVec_nonneg_of_nonneg (matResolvent_nonneg (policyMat_nonneg M hπ'_pol)) hδ_nn x
      linarith [hdiff_eq x]
    have hdiff_pos : w x0 < w' x0 := by
      have hsingle : matResolvent (policyMat M.P π') x0 x0 * δ x0 ≤
          Matrix.mulVec (matResolvent (policyMat M.P π')) δ x0 := by
        unfold Matrix.mulVec dotProduct
        exact Finset.single_le_sum
          (fun y _ => mul_nonneg (matResolvent_nonneg (policyMat_nonneg M hπ'_pol) x0 y) (hδ_nn y))
          (Finset.mem_univ x0)
      have hdiag : 0 < matResolvent (policyMat M.P π') x0 x0 :=
        lt_of_lt_of_le zero_lt_one
          (matResolvent_diag_ge_one (policyMat_nonneg M hπ'_pol) (M.hTransient π' hπ'_pol) x0)
      have hpos : 0 < matResolvent (policyMat M.P π') x0 x0 * δ x0 :=
        mul_pos hdiag ((hδ_eq x0).1 rfl)
      linarith [hdiff_eq x0, hsingle, hpos]
    have hsum_gt : ∑ x, w x < ∑ x, w' x :=
      Finset.sum_lt_sum (fun x _ => hdiff_nn x) ⟨x0, Finset.mem_univ x0, hdiff_pos⟩
    have hmax_le : obj π' ≤ obj πMax := hπMax_max hπ'_mem
    have ho1 : obj π' = ∑ x, w' x := by
      dsimp [obj, w']; rw [hN_eq π' hπ'_mem]
    have ho2 : obj πMax = ∑ x, w x := by
      dsimp [obj, w]; rw [hN_eq πMax hπMax_mem]
    linarith [hsum_gt, hmax_le, ho1, ho2]
  let γ : ℝ := max (1 / 2) ((M.T_bar - 1) / M.T_bar)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγ_lt1 : γ < 1 := by
    refine max_lt (by norm_num) ?_
    rw [div_lt_one (by linarith [M.hT_bar])]
    linarith
  refine ⟨ρ, γ, ?_, hγ_pos, hγ_lt1, ?_⟩
  · intro x; cases x with
    | none => norm_num [ρ]
    | some z => dsimp [ρ]; linarith [hw_ge1 z]
  · intro x p hp
    have h1 := hstep_le x p hp
    have h2 : w x - 1 ≤ γ * w x := by
      have hw_p : 0 < w x := by linarith [hw_ge1 x]
      have hTp : 0 < M.T_bar := by linarith [M.hT_bar]
      have hratio : (w x - 1) / w x ≤ (M.T_bar - 1) / M.T_bar := by
        rw [div_le_div_iff₀ hw_p hTp]
        nlinarith [hw_leT x]
      have hle_γ : (w x - 1) / w x ≤ γ := le_trans hratio (le_max_right _ _)
      exact (div_le_iff₀ hw_p).mp hle_γ
    dsimp [ρ]; linarith [h1, h2]

lemma exists_lyap_weight_vector {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    (hne : ∀ x : Fin m, (FL M L x).Nonempty) :
    ∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ (x : Fin m) (p : Fin n → ℝ), p ∈ FL M L x →
        ∑ a, p a * ∑ x', M.P x a x' * ρ (some x') ≤ γ * ρ (some x) :=
  exists_set_weight_vector M (FL M L) (isCompact_FL M L) (fun _ _ hp => hp.1) hne

lemma safeBellman_contract_and_mono {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    (hne : ∀ x : Fin m, (FL M L x).Nonempty) :
    (∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ V W : Option (Fin m) → ℝ,
        weightedNorm ρ (fun x => safeBellman M L V x - safeBellman M L W x) ≤
          γ * weightedNorm ρ (fun x => V x - W x)) ∧
    (∀ V W : Option (Fin m) → ℝ, (∀ x, V x ≤ W x) →
      ∀ x, safeBellman M L V x ≤ safeBellman M L W x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, hcontr⟩ := exists_lyap_weight_vector M hne
    refine ⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, fun V W => ?_⟩
    have honeside : ∀ (U1 U2 : Option (Fin m) → ℝ) (x : Fin m),
        safeBellman M L U1 (some x) - safeBellman M L U2 (some x) ≤
          γ * weightedNorm ρ (fun y => U1 y - U2 y) * ρ (some x) := by
      intro U1 U2 x
      obtain ⟨p2, hp2, _, hEq2⟩ := safeBellman_attained M hne U2 x
      have hle1 := safeBellman_le_step M (V := U1) hp2
      have hdiff : bellmanStep M.P M.c p2 U1 x - bellmanStep M.P M.c p2 U2 x =
          ∑ a, p2 a * ∑ x', M.P x a x' * (U1 (some x') - U2 (some x')) := by
        unfold bellmanStep
        rw [← Finset.sum_sub_distrib]
        congr 1; ext a
        rw [← mul_sub]
        congr 1
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        congr 1; ext x'; ring
      let N := weightedNorm ρ (fun y => U1 y - U2 y)
      have hbound : ∀ x' : Fin m, U1 (some x') - U2 (some x') ≤ N * ρ (some x') := fun x' => by
        have h1 : |U1 (some x') - U2 (some x')| / ρ (some x') ≤ N :=
          Finset.le_sup' (fun y => |U1 y - U2 y| / ρ y) (Finset.mem_univ (some x'))
        have h2 : |U1 (some x') - U2 (some x')| ≤ N * ρ (some x') :=
          (div_le_iff₀ (hρ_pos (some x'))).mp h1
        exact le_trans (le_abs_self _) h2
      have hN_nn : 0 ≤ N :=
        le_trans (div_nonneg (abs_nonneg _) (hρ_pos none).le)
          (Finset.le_sup' (fun y => |U1 y - U2 y| / ρ y) (Finset.mem_univ none))
      calc safeBellman M L U1 (some x) - safeBellman M L U2 (some x)
          ≤ bellmanStep M.P M.c p2 U1 x - bellmanStep M.P M.c p2 U2 x := by linarith [hle1, hEq2]
        _ = ∑ a, p2 a * ∑ x', M.P x a x' * (U1 (some x') - U2 (some x')) := hdiff
        _ ≤ ∑ a, p2 a * ∑ x', M.P x a x' * (N * ρ (some x')) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left (hbound x') (M.hP_nonneg x a x')) (hp2.1.1 a)
        _ = N * ∑ a, p2 a * ∑ x', M.P x a x' * ρ (some x') := by
            calc ∑ a, p2 a * ∑ x', M.P x a x' * (N * ρ (some x'))
                = ∑ a, N * (p2 a * ∑ x', M.P x a x' * ρ (some x')) :=
                  Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun x' _ => by ring
              _ = N * ∑ a, p2 a * ∑ x', M.P x a x' * ρ (some x') := (Finset.mul_sum _ _ _).symm
        _ ≤ N * (γ * ρ (some x)) := mul_le_mul_of_nonneg_left (hcontr x p2 hp2) hN_nn
        _ = γ * N * ρ (some x) := by ring
    refine Finset.sup'_le _ _ fun x _ => ?_
    rw [div_le_iff₀ (hρ_pos x)]
    cases x with
    | none =>
      simp only [safeBellman, sub_self, abs_zero]
      have hN_nn : 0 ≤ weightedNorm ρ (fun y => V y - W y) :=
        le_trans (div_nonneg (abs_nonneg _) (hρ_pos none).le)
          (Finset.le_sup' (fun y => |V y - W y| / ρ y) (Finset.mem_univ none))
      exact mul_nonneg (mul_nonneg hγ_pos.le hN_nn) (hρ_pos none).le
    | some z =>
      have h1 := honeside V W z
      have h2 := honeside W V z
      have hsym : weightedNorm ρ (fun y => W y - V y) = weightedNorm ρ (fun y => V y - W y) := by
        unfold weightedNorm
        congr 1; ext y; rw [abs_sub_comm]
      rw [hsym] at h2
      rw [abs_le]
      exact ⟨by linarith [h2], h1⟩
  · intro V W hVW x
    cases x with
    | none => simp [safeBellman]
    | some z =>
      obtain ⟨pW, hpW, _, hEqW⟩ := safeBellman_attained M hne W z
      have hleV := safeBellman_le_step M (V := V) hpW
      have hmono : bellmanStep M.P M.c pW V z ≤ bellmanStep M.P M.c pW W z :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left
            (add_le_add_right (Finset.sum_le_sum fun x' _ =>
              mul_le_mul_of_nonneg_left (hVW (some x')) (M.hP_nonneg z a x')) _ |> fun h => by linarith) (hpW.1.1 a)
      linarith [hleV, hmono, hEqW]

/-- Auxiliary positive theorem: with the absolute value restored, Proposition 3 holds. -/
theorem prop3_holds_with_abs (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ)
    (hB : IsFeasible M πB) (hS : IsOptimal M πStar) :
    let L := lyapEps M πB (epsStar M πStar πB)
    (∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ V W : Option (Fin m) → ℝ,
        weightedNorm ρ (fun x => safeBellman M L V x - safeBellman M L W x) ≤
          γ * weightedNorm ρ (fun x => V x - W x)) ∧
    (∀ V W : Option (Fin m) → ℝ,
      (∀ x, V x ≤ W x) →
      ∀ x, safeBellman M L V x ≤ safeBellman M L W x) := by
  have hbase := (lyapEps_star_baseline_props M hB.1 hS.1.1).1
  exact safeBellman_contract_and_mono M fun x => ⟨πB x, ⟨hB.1.1 x, hB.1.2 x⟩, hbase x⟩

/-- Auxiliary positive theorem: without absolute value, the inequality STILL holds
    when restricted to value functions vanishing at the terminal state `none`. -/
theorem prop3_no_abs_holds_of_terminal_zero (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ)
    (hB : IsFeasible M πB) (hS : IsOptimal M πStar) :
    let L := lyapEps M πB (epsStar M πStar πB)
    ∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ V W : Option (Fin m) → ℝ, V none = 0 → W none = 0 →
        weightedNormNoAbs ρ (fun x => safeBellman M L V x - safeBellman M L W x) ≤
          γ * weightedNormNoAbs ρ (fun x => V x - W x) := by
  intro L
  have hbase := (lyapEps_star_baseline_props M hB.1 hS.1.1).1
  have hne : ∀ x : Fin m, (FL M L x).Nonempty :=
    fun x => ⟨πB x, ⟨hB.1.1 x, hB.1.2 x⟩, hbase x⟩
  obtain ⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, hcontr⟩ := exists_lyap_weight_vector M hne
  refine ⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, fun V W hVn hWn => ?_⟩
  let N := weightedNormNoAbs ρ (fun y => V y - W y)
  have hN_nn : 0 ≤ N := by
    have h0 : (V none - W none) / ρ none ≤ N :=
      Finset.le_sup' (fun y : Option (Fin m) => (V y - W y) / ρ y) (Finset.mem_univ none)
    rw [hVn, hWn, sub_self, zero_div] at h0
    exact h0
  refine Finset.sup'_le _ _ fun x _ => ?_
  rw [div_le_iff₀ (hρ_pos x)]
  cases x with
  | none =>
    simp only [safeBellman, sub_self]
    exact mul_nonneg (mul_nonneg hγ_pos.le hN_nn) (hρ_pos none).le
  | some z =>
    obtain ⟨p2, hp2, _, hEq2⟩ := safeBellman_attained M hne W z
    have hle1 := safeBellman_le_step M (V := V) hp2
    have hdiff : bellmanStep M.P M.c p2 V z - bellmanStep M.P M.c p2 W z =
        ∑ a, p2 a * ∑ x', M.P z a x' * (V (some x') - W (some x')) := by
      unfold bellmanStep
      rw [← Finset.sum_sub_distrib]
      congr 1; ext a; rw [← mul_sub]; congr 1
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      congr 1; ext x'; ring
    have hbound : ∀ x' : Fin m, V (some x') - W (some x') ≤ N * ρ (some x') := fun x' =>
      (div_le_iff₀ (hρ_pos (some x'))).mp
        (Finset.le_sup' (fun y => (V y - W y) / ρ y) (Finset.mem_univ (some x')))
    calc safeBellman M L V (some z) - safeBellman M L W (some z)
        ≤ bellmanStep M.P M.c p2 V z - bellmanStep M.P M.c p2 W z := by linarith [hle1, hEq2]
      _ = ∑ a, p2 a * ∑ x', M.P z a x' * (V (some x') - W (some x')) := hdiff
      _ ≤ ∑ a, p2 a * ∑ x', M.P z a x' * (N * ρ (some x')) := by
          refine Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ =>
              mul_le_mul_of_nonneg_left (hbound x') (M.hP_nonneg z a x')) (hp2.1.1 a)
      _ = N * ∑ a, p2 a * ∑ x', M.P z a x' * ρ (some x') := by
          calc ∑ a, p2 a * ∑ x', M.P z a x' * (N * ρ (some x'))
              = ∑ a, N * (p2 a * ∑ x', M.P z a x' * ρ (some x')) :=
                Finset.sum_congr rfl fun a _ => by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun x' _ => by ring
            _ = N * ∑ a, p2 a * ∑ x', M.P z a x' * ρ (some x') := (Finset.mul_sum _ _ _).symm
      _ ≤ N * (γ * ρ (some z)) := mul_le_mul_of_nonneg_left (hcontr z p2 hp2) hN_nn
      _ = γ * N * ρ (some z) := by ring

/-- Proposition 3 (Appendix C.3) faithfully formalized as printed:
    using `weightedNormNoAbs` (`max_{x ∈ X} V(x) / ρ(x)` without absolute value) and assuming
    `π*` is an optimal policy of OPT. -/
def claim_4 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ),
    IsFeasible M πB → IsOptimal M πStar →
    let L := lyapEps M πB (epsStar M πStar πB)
    (∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ V W : Option (Fin m) → ℝ,
        weightedNormNoAbs ρ (fun x => safeBellman M L V x - safeBellman M L W x) ≤
          γ * weightedNormNoAbs ρ (fun x => V x - W x)) ∧
    (∀ V W : Option (Fin m) → ℝ,
      (∀ x, V x ≤ W x) →
      ∀ x, safeBellman M L V x ≤ safeBellman M L W x)

noncomputable def prop3CE : CMDP 1 1 where
  hm := by norm_num
  hn := by norm_num
  P := fun _ _ _ => 0
  hP_nonneg := fun _ _ _ => le_rfl
  hP_sum_le := fun _ _ => by simp
  c := fun _ _ => 0
  C_max := 0
  hC_max := le_rfl
  hc_nonneg := fun _ _ => le_rfl
  hc_le := fun _ _ => le_rfl
  d := fun _ => 1
  D_max := 1
  hD_max := by norm_num
  hd_nonneg := fun _ => by norm_num
  hd_le := fun _ => le_rfl
  x0 := 0
  d0 := 1
  hd0 := by norm_num
  T_bar := 1
  hT_bar := le_rfl
  hTransient := fun π _ => ⟨1, by norm_num, by
    ext x y; simp [policyMat]⟩

def prop3CE_π : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

lemma prop3CE_optimal : IsOptimal prop3CE prop3CE_π := by
  have hpol : IsPolicy prop3CE_π := ⟨fun _ _ => by norm_num [prop3CE_π], fun _ => by simp [prop3CE_π]⟩
  have hfeas : IsFeasible prop3CE prop3CE_π := by
    refine ⟨hpol, ?_⟩
    change constrVal prop3CE prop3CE_π (some 0) ≤ 1
    rw [constrVal_eq_bellman prop3CE hpol 0, bellmanStep_d_eq prop3CE ⟨hpol.1 0, hpol.2 0⟩]
    simp [prop3CE]
  refine ⟨hfeas, fun π' hπ' => ?_⟩
  have hc0 : costVal prop3CE prop3CE_π (some 0) = 0 := by
    rw [costVal_eq_bellman prop3CE hpol 0]
    simp [bellmanStep, prop3CE]
  change costVal prop3CE prop3CE_π (some 0) ≤ costVal prop3CE π' (some 0)
  rw [hc0]
  exact costVal_nonneg prop3CE hπ'.1 (some 0)

/-- Refutation of Proposition 3 (`claim_4`) as printed:
    for `V ≡ -1` and `W ≡ 0`, the printed `max_{x ∈ X} (T[V](x) - T[W](x)) / ρ(x) ≥ 0`
    while `γ * max_{x ∈ X} (V(x) - W(x)) / ρ(x) = γ * max_{x ∈ X} (-1 / ρ(x)) < 0`. -/
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  obtain ⟨⟨ρ, γ, hρ_pos, hγ_pos, _, hcontr⟩, _⟩ :=
    h 1 1 prop3CE prop3CE_π prop3CE_π prop3CE_optimal.1 prop3CE_optimal
  have hbad := hcontr (fun _ => -1) (fun _ => 0)
  have hlhs : 0 ≤ weightedNormNoAbs ρ
      (fun x => safeBellman prop3CE (lyapEps prop3CE prop3CE_π (epsStar prop3CE prop3CE_π prop3CE_π))
        (fun _ => -1) x -
      safeBellman prop3CE (lyapEps prop3CE prop3CE_π (epsStar prop3CE prop3CE_π prop3CE_π))
        (fun _ => 0) x) := by
    let f : Option (Fin 1) → ℝ := fun x =>
      (safeBellman prop3CE (lyapEps prop3CE prop3CE_π (epsStar prop3CE prop3CE_π prop3CE_π))
        (fun _ => -1) x -
      safeBellman prop3CE (lyapEps prop3CE prop3CE_π (epsStar prop3CE prop3CE_π prop3CE_π))
        (fun _ => 0) x) / ρ x
    have h0 : f none ≤ weightedNormNoAbs ρ
      (fun x => safeBellman prop3CE (lyapEps prop3CE prop3CE_π (epsStar prop3CE prop3CE_π prop3CE_π))
        (fun _ => -1) x -
      safeBellman prop3CE (lyapEps prop3CE prop3CE_π (epsStar prop3CE prop3CE_π prop3CE_π))
        (fun _ => 0) x) := Finset.le_sup' f (Finset.mem_univ none)
    have hfn : f none = 0 := by simp [f, safeBellman]
    linarith
  have hrhs : weightedNormNoAbs ρ (fun _ : Option (Fin 1) => (-1 : ℝ) - 0) < 0 := by
    unfold weightedNormNoAbs
    rw [Finset.sup'_lt_iff]
    intro x _
    have hpos := hρ_pos x
    have : ((-1 : ℝ) - 0) / ρ x = - (1 / ρ x) := by ring
    rw [this]
    linarith [div_pos zero_lt_one hpos]
  nlinarith

-- =========================================================================
-- Claim 3: Theorem 2 (thm:safe_opt) — MAIN
-- =========================================================================

lemma safeBellman_exists_unique_fixedPoint {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    (hne : ∀ x : Fin m, (FL M L x).Nonempty) :
    ∃ VStar : Option (Fin m) → ℝ,
      (∀ x, safeBellman M L VStar x = VStar x) ∧
      (∀ W, (∀ x, safeBellman M L W x = W x) → W = VStar) := by
  obtain ⟨⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, hcontr⟩, _⟩ := safeBellman_contract_and_mono M hne
  let T : (Option (Fin m) → ℝ) → (Option (Fin m) → ℝ) := safeBellman M L
  have huniq : ∀ V1 V2, (∀ x, T V1 x = V1 x) → (∀ x, T V2 x = V2 x) → V1 = V2 := by
    intro V1 V2 h1 h2
    have hle := hcontr V1 V2
    have heq : (fun x => T V1 x - T V2 x) = (fun x => V1 x - V2 x) := by
      ext x; rw [h1 x, h2 x]
    rw [heq] at hle
    have hN_nn : 0 ≤ weightedNorm ρ (fun x => V1 x - V2 x) :=
      le_trans (div_nonneg (abs_nonneg _) (hρ_pos none).le)
        (Finset.le_sup' (fun y => |V1 y - V2 y| / ρ y) (Finset.mem_univ none))
    have hN_zero : weightedNorm ρ (fun x => V1 x - V2 x) = 0 := by nlinarith
    ext x
    have hx : |V1 x - V2 x| / ρ x ≤ 0 := by
      rw [← hN_zero]
      exact Finset.le_sup' (fun y => |V1 y - V2 y| / ρ y) (Finset.mem_univ x)
    have hax : |V1 x - V2 x| ≤ 0 := by
      have htmp := (div_le_iff₀ (hρ_pos x)).mp hx
      linarith
    have := abs_nonpos_iff.mp hax
    linarith
  let seq : ℕ → Option (Fin m) → ℝ := fun k => T^[k] 0
  have hstep : ∀ k : ℕ, weightedNorm ρ (fun x => seq (k + 1) x - seq k x) ≤
      γ ^ k * weightedNorm ρ (fun x => seq 1 x - seq 0 x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : seq (k + 2) = T (seq (k + 1)) := Function.iterate_succ_apply' T (k + 1) 0
      have h2 : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k 0
      calc weightedNorm ρ (fun x => seq (k + 2) x - seq (k + 1) x)
          = weightedNorm ρ (fun x => T (seq (k + 1)) x - T (seq k) x) := by rw [h1, h2]
        _ ≤ γ * weightedNorm ρ (fun x => seq (k + 1) x - seq k x) := hcontr _ _
        _ ≤ γ * (γ ^ k * weightedNorm ρ (fun x => seq 1 x - seq 0 x)) :=
            mul_le_mul_of_nonneg_left ih hγ_pos.le
        _ = γ ^ (k + 1) * weightedNorm ρ (fun x => seq 1 x - seq 0 x) := by ring
  let D0 : ℝ := weightedNorm ρ (fun x => seq 1 x - seq 0 x)
  have hD0_nn : 0 ≤ D0 :=
    le_trans (div_nonneg (abs_nonneg _) (hρ_pos none).le)
      (Finset.le_sup' (fun y => |seq 1 y - seq 0 y| / ρ y) (Finset.mem_univ none))
  let ρMax : ℝ := Finset.univ.sup' Finset.univ_nonempty ρ
  have hρ_le_max : ∀ x, ρ x ≤ ρMax := fun x => Finset.le_sup' ρ (Finset.mem_univ x)
  have hdist_step : ∀ (x : Option (Fin m)) (k : ℕ),
      dist (seq k x) (seq (k + 1) x) ≤ (D0 * ρMax) * γ ^ k := by
    intro x k
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : |seq (k + 1) x - seq k x| / ρ x ≤ γ ^ k * D0 :=
      le_trans (Finset.le_sup' (fun y => |seq (k + 1) y - seq k y| / ρ y) (Finset.mem_univ x))
        (hstep k)
    have h2 : |seq (k + 1) x - seq k x| ≤ γ ^ k * D0 * ρ x :=
      (div_le_iff₀ (hρ_pos x)).mp h1
    calc |seq (k + 1) x - seq k x|
        ≤ γ ^ k * D0 * ρ x := h2
      _ ≤ γ ^ k * D0 * ρMax :=
          mul_le_mul_of_nonneg_left (hρ_le_max x) (mul_nonneg (pow_nonneg hγ_pos.le k) hD0_nn)
      _ = (D0 * ρMax) * γ ^ k := by ring
  have hcauchy : ∀ x : Option (Fin m), CauchySeq (fun k => seq k x) := fun x =>
    cauchySeq_of_le_geometric γ (D0 * ρMax) hγ_lt1 (hdist_step x)
  have hex_lim : ∀ x : Option (Fin m), ∃ v : ℝ, Filter.Tendsto (fun k => seq k x) Filter.atTop (nhds v) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  choose VStar hVStar using hex_lim
  have hT_cont : ∀ x : Option (Fin m),
      Filter.Tendsto (fun k => T (seq k) x) Filter.atTop (nhds (T VStar x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hρx_pos : 0 < ρ x := hρ_pos x
    have hall : ∀ y : Option (Fin m), ∃ N : ℕ, ∀ k ≥ N,
        |seq k y - VStar y| < (ε / (2 * ρ x)) * ρ y := by
      intro y
      have hδ : 0 < (ε / (2 * ρ x)) * ρ y :=
        mul_pos (div_pos hε (by linarith)) (hρ_pos y)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hVStar y) _ hδ
      exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
    choose Nf hNf using hall
    refine ⟨Finset.univ.sup' Finset.univ_nonempty Nf, fun k hk => ?_⟩
    have hbound_N : weightedNorm ρ (fun y => seq k y - VStar y) ≤ ε / (2 * ρ x) := by
      refine Finset.sup'_le _ _ fun y _ => ?_
      rw [div_le_iff₀ (hρ_pos y)]
      exact (hNf y k (le_trans (Finset.le_sup' Nf (Finset.mem_univ y)) hk)).le
    have hTV := hcontr (seq k) VStar
    have hdiv : |T (seq k) x - T VStar x| / ρ x ≤ γ * (ε / (2 * ρ x)) := by
      refine le_trans (Finset.le_sup' (fun y => |T (seq k) y - T VStar y| / ρ y)
        (Finset.mem_univ x)) (le_trans hTV (mul_le_mul_of_nonneg_left hbound_N hγ_pos.le))
    have habs : |T (seq k) x - T VStar x| ≤ γ * (ε / 2) := by
      have := (div_le_iff₀ hρx_pos).mp hdiv
      have heq : γ * (ε / (2 * ρ x)) * ρ x = γ * (ε / 2) := by field_simp [hρx_pos.ne']
      linarith
    rw [Real.dist_eq]
    nlinarith
  have hfp : ∀ x : Option (Fin m), T VStar x = VStar x := by
    intro x
    have hshift : Filter.Tendsto (fun k => seq (k + 1) x) Filter.atTop (nhds (VStar x)) :=
      (hVStar x).comp (Filter.tendsto_add_atTop_nat 1)
    have hshift' : Filter.Tendsto (fun k => T (seq k) x) Filter.atTop (nhds (VStar x)) := by
      have : (fun k => T (seq k) x) = (fun k => seq (k + 1) x) := by
        ext k; exact congrFun (Function.iterate_succ_apply' T k 0).symm x
      rwa [this]
    exact tendsto_nhds_unique (hT_cont x) hshift'
  exact ⟨VStar, hfp, fun W hW => huniq W VStar hW hfp⟩

/-- Theorem 2 (thm:safe_opt): Under Assumption 1 (with strictly positive denominators and
    uniform pathwise hitting-time bound `T* ≤ T_bar`), the unique fixed point `V*` of the safe
    Bellman operator attains the optimal value of OPT and any greedy policy in `F_{L_{ε*}}` is optimal. -/
def claim_3 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ),
    Assumption1 M πB πStar →
    let L := lyapEps M πB (epsStar M πStar πB)
    ∃ VStar : Option (Fin m) → ℝ,
      (∀ x, safeBellman M L VStar x = VStar x) ∧
      (∀ W, (∀ x, safeBellman M L W x = W x) → W = VStar) ∧
      VStar (some M.x0) = costVal M πStar (some M.x0) ∧
      (∃ πBar : Fin m → Fin n → ℝ,
        (∀ x : Fin m, πBar x ∈ FL M L x ∧
          IsMinOn (fun p => bellmanStep M.P M.c p VStar x) (FL M L x) (πBar x))) ∧
      (∀ πBar : Fin m → Fin n → ℝ,
        (∀ x : Fin m, πBar x ∈ FL M L x ∧
          IsMinOn (fun p => bellmanStep M.P M.c p VStar x) (FL M L x) (πBar x)) →
        IsOptimal M πBar)

theorem prove_claim_3 : claim_3 := by
  intro m n M πB πStar hA L
  have ⟨_, _, _, hOptBell, hLx0, hInL, _⟩ := prove_claim_2 m n M πB πStar hA
  have hS : IsPolicy πStar := hA.2.2.2.2.1.1.1
  have hB : IsPolicy πB := hA.2.2.2.1.1
  have hne : ∀ x : Fin m, (FL M L x).Nonempty :=
    fun x => ⟨πB x, ⟨hB.1 x, hB.2 x⟩, hInL.2.2.1 x⟩
  obtain ⟨VStar, hfp, huniq⟩ := safeBellman_exists_unique_fixedPoint M hne
  have hgreedy_ex : ∃ πBar : Fin m → Fin n → ℝ,
      ∀ x : Fin m, πBar x ∈ FL M L x ∧
        IsMinOn (fun p => bellmanStep M.P M.c p VStar x) (FL M L x) (πBar x) := by
    have h := fun x => safeBellman_attained M hne VStar x
    choose πBar hπBar using h
    exact ⟨πBar, fun x => ⟨(hπBar x).1, (hπBar x).2.1⟩⟩
  have hgreedy_opt : ∀ πBar : Fin m → Fin n → ℝ,
      (∀ x : Fin m, πBar x ∈ FL M L x ∧
        IsMinOn (fun p => bellmanStep M.P M.c p VStar x) (FL M L x) (πBar x)) →
      IsOptimal M πBar ∧ costVal M πBar (some M.x0) = VStar (some M.x0) := by
    intro πBar hπBar
    have hpol : IsPolicy πBar := ⟨fun x a => (hπBar x).1.1.1 a, fun x => (hπBar x).1.1.2⟩
    have hfeas : IsFeasible M πBar := by
      refine ⟨hpol, le_trans ?_ hLx0⟩
      exact constrVal_le_of_lyap_ineq M hpol (fun x => (hπBar x).1.2) M.x0
    have hV_eq_C : ∀ x : Fin m, VStar (some x) = costVal M πBar (some x) := by
      refine eq_costVal_of_eq_bellman M hpol fun x => ?_
      have h1 : safeBellman M L VStar (some x) ≤ bellmanStep M.P M.c (πBar x) VStar x :=
        safeBellman_le_step M (hπBar x).1
      have h2 : bellmanStep M.P M.c (πBar x) VStar x ≤ safeBellman M L VStar (some x) := by
        obtain ⟨p0, hp0, _, heq0⟩ := safeBellman_attained M hne VStar x
        rw [← heq0]
        exact (hπBar x).2 hp0
      linarith [h1, h2, hfp (some x)]
    have hV_le_S : VStar (some M.x0) ≤ costVal M πStar (some M.x0) := by
      refine le_costVal_of_le_bellman M hS (fun x => ?_) M.x0
      have hmemS : πStar x ∈ FL M L x := ⟨⟨hS.1 x, hS.2 x⟩, hOptBell x⟩
      have hle := safeBellman_le_step M (V := VStar) hmemS
      linarith [hle, hfp (some x)]
    have hopt : IsOptimal M πBar := by
      refine ⟨hfeas, fun π' hπ' => ?_⟩
      calc costVal M πBar (some M.x0)
          = VStar (some M.x0) := (hV_eq_C M.x0).symm
        _ ≤ costVal M πStar (some M.x0) := hV_le_S
        _ ≤ costVal M π' (some M.x0) := hA.2.2.2.2.1.2 π' hπ'
    exact ⟨hopt, (hV_eq_C M.x0).symm⟩
  obtain ⟨π0, hπ0⟩ := hgreedy_ex
  have ⟨hopt0, hval0⟩ := hgreedy_opt π0 hπ0
  have hval_eq : VStar (some M.x0) = costVal M πStar (some M.x0) := by
    rw [← hval0]
    exact le_antisymm (hopt0.2 πStar hA.2.2.2.2.1.1) (hA.2.2.2.2.1.2 π0 hopt0.1)
  exact ⟨VStar, hfp, huniq, hval_eq, ⟨π0, hπ0⟩, fun πBar hπBar => (hgreedy_opt πBar hπBar).1⟩

end Audit.A9144
