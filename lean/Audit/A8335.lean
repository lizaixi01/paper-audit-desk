import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8335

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

/-- Transient matrix condition: total expected visiting time from every transient state
    is summable and uniformly bounded above by `T_bar`. -/
def IsTransientMat {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (T_bar : ℝ) : Prop :=
  ∀ x : Fin m, Summable (fun t : ℕ => ∑ x' : Fin m, (Q ^ t) x x') ∧
    ∑' t : ℕ, ∑ x' : Fin m, (Q ^ t) x x' ≤ T_bar

/-- Constrained Markov Decision problem (CMDP) from Section 2 of Chow et al. (2018).
    The full state space is `Option (Fin m)`, with `some x` transient and `none` terminal. -/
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
  hD_max : 0 ≤ D_max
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
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x x' : Fin m) :
    Summable (fun t : ℕ => (Q ^ t) x x') := by
  refine Summable.of_nonneg_of_le (fun t => matPow_nonneg hQ t x x') ?_ (hT x).1
  intro t
  exact Finset.single_le_sum (fun y _ => matPow_nonneg hQ t x y) (Finset.mem_univ x')

lemma matResolvent_nonneg {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (x x' : Fin m) : 0 ≤ matResolvent Q x x' :=
  tsum_nonneg fun t => matPow_nonneg hQ t x x'

lemma matResolvent_diag_ge_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x : Fin m) :
    1 ≤ matResolvent Q x x := by
  unfold matResolvent
  have hsum := summable_matPow_entry hQ hT x x
  have h0 : (Q ^ 0) x x = 1 := by simp
  rw [hsum.tsum_eq_zero_add, h0]
  have : 0 ≤ ∑' t : ℕ, (Q ^ (t + 1)) x x :=
    tsum_nonneg fun t => matPow_nonneg hQ (t + 1) x x
  linarith

lemma matResolvent_row_sum_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x : Fin m) :
    ∑ x', matResolvent Q x x' = ∑' t : ℕ, ∑ x', (Q ^ t) x x' := by
  unfold matResolvent
  exact (Summable.tsum_finsetSum fun x' _ => summable_matPow_entry hQ hT x x').symm

lemma matResolvent_row_sum_le {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x : Fin m) :
    ∑ x', matResolvent Q x x' ≤ T_bar := by
  rw [matResolvent_row_sum_eq hQ hT x]
  exact (hT x).2

lemma matResolvent_row_sum_ge_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (x : Fin m) :
    1 ≤ ∑ x', matResolvent Q x x' := by
  calc (1 : ℝ) ≤ matResolvent Q x x := matResolvent_diag_ge_one hQ hT x
    _ ≤ ∑ x', matResolvent Q x x' :=
      Finset.single_le_sum (fun y _ => matResolvent_nonneg hQ x y) (Finset.mem_univ x)

lemma matResolvent_eq_one_add_mul {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) :
    matResolvent Q = 1 + Q * matResolvent Q := by
  ext x x'
  change (∑' t : ℕ, (Q ^ t) x x') = (1 : Matrix (Fin m) (Fin m) ℝ) x x' +
    ∑ y, Q x y * ∑' t : ℕ, (Q ^ t) y x'
  rw [(summable_matPow_entry hQ hT x x').tsum_eq_zero_add]
  congr 1
  · have hstep : ∀ t : ℕ, (Q ^ (t + 1)) x x' = ∑ y, Q x y * (Q ^ t) y x' := fun t => by
      rw [pow_succ', Matrix.mul_apply]
    simp_rw [hstep]
    rw [Summable.tsum_finsetSum fun y _ => (summable_matPow_entry hQ hT y x').mul_left (Q x y)]
    congr 1; ext y
    exact tsum_mul_left

lemma matResolvent_eq_one_add_mul_right {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) :
    matResolvent Q = 1 + matResolvent Q * Q := by
  ext x x'
  change (∑' t : ℕ, (Q ^ t) x x') = (1 : Matrix (Fin m) (Fin m) ℝ) x x' +
    ∑ y, (∑' t : ℕ, (Q ^ t) x y) * Q y x'
  rw [(summable_matPow_entry hQ hT x x').tsum_eq_zero_add]
  congr 1
  · have hstep : ∀ t : ℕ, (Q ^ (t + 1)) x x' = ∑ y, (Q ^ t) x y * Q y x' := fun t => by
      rw [pow_succ, Matrix.mul_apply]
    simp_rw [hstep]
    rw [Summable.tsum_finsetSum fun y _ => (summable_matPow_entry hQ hT x y).mul_right (Q y x')]
    congr 1; ext y
    exact tsum_mul_right

lemma one_sub_mul_matResolvent {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) :
    (1 - Q) * matResolvent Q = 1 := by
  rw [sub_mul, one_mul]
  have h := matResolvent_eq_one_add_mul hQ hT
  calc matResolvent Q - Q * matResolvent Q
      = (1 + Q * matResolvent Q) - Q * matResolvent Q := by rw [← h]
    _ = 1 := by abel

lemma matResolvent_mul_one_sub {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) :
    matResolvent Q * (1 - Q) = 1 := by
  rw [mul_sub, mul_one]
  have h := matResolvent_eq_one_add_mul_right hQ hT
  calc matResolvent Q - matResolvent Q * Q
      = (1 + matResolvent Q * Q) - matResolvent Q * Q := by rw [← h]
    _ = 1 := by abel

lemma matResolvent_eq_inv {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) :
    matResolvent Q = (1 - Q)⁻¹ :=
  (Matrix.inv_eq_right_inv (one_sub_mul_matResolvent hQ hT)).symm

lemma isUnit_one_sub_of_transient {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) :
    IsUnit (1 - Q) :=
  ⟨⟨1 - Q, matResolvent Q, one_sub_mul_matResolvent hQ hT, matResolvent_mul_one_sub hQ hT⟩, rfl⟩

lemma matResolvent_mulVec_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (h : Fin m → ℝ) :
    Matrix.mulVec (matResolvent Q) h = h + Matrix.mulVec Q (Matrix.mulVec (matResolvent Q) h) := by
  have heq := matResolvent_eq_one_add_mul hQ hT
  calc Matrix.mulVec (matResolvent Q) h
      = Matrix.mulVec (1 + Q * matResolvent Q) h := by rw [← heq]
    _ = Matrix.mulVec 1 h + Matrix.mulVec (Q * matResolvent Q) h := Matrix.add_mulVec _ _ _
    _ = h + Matrix.mulVec Q (Matrix.mulVec (matResolvent Q) h) := by
        rw [Matrix.one_mulVec, Matrix.mulVec_mulVec]

lemma matPow_mulVec_tendsto_zero {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ : ∀ x x', 0 ≤ Q x x') (hT : IsTransientMat Q T_bar) (v : Fin m → ℝ) (x : Fin m) :
    Filter.Tendsto (fun t : ℕ => Matrix.mulVec (Q ^ t) v x) Filter.atTop (nhds 0) := by
  have hsum : ∀ (s : Finset (Fin m)),
      Filter.Tendsto (fun t : ℕ => ∑ y ∈ s, (Q ^ t) x y * v y) Filter.atTop (nhds 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h1 : (fun t : ℕ => ∑ y ∈ insert i s, (Q ^ t) x y * v y) =
          fun t => (Q ^ t) x i * v i + ∑ y ∈ s, (Q ^ t) x y * v y := by
        ext t; exact Finset.sum_insert hi
      rw [h1]
      have hi_t := (summable_matPow_entry hQ hT x i).tendsto_atTop_zero.mul_const (v i)
      simpa using hi_t.add ih
  simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ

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
  have hsum_eq : Matrix.mulVec (matResolvent Q) h x = ∑' t : ℕ, Matrix.mulVec (Q ^ t) h x := by
    simp only [Matrix.mulVec, dotProduct, matResolvent]
    rw [Summable.tsum_finsetSum fun y _ => (summable_matPow_entry hQ hT x y).mul_right (h y)]
    congr 1; ext y
    exact tsum_mul_right.symm
  have hsumm : Summable (fun t : ℕ => Matrix.mulVec (Q ^ t) h x) := by
    simp only [Matrix.mulVec, dotProduct]
    exact summable_sum fun y _ => (summable_matPow_entry hQ hT x y).mul_right (h y)
  have htend_rhs : Filter.Tendsto
      (fun k : ℕ => (∑ t ∈ Finset.range k, Matrix.mulVec (Q ^ t) h x) + Matrix.mulVec (Q ^ k) v x)
      Filter.atTop (nhds (Matrix.mulVec (matResolvent Q) h x + 0)) := by
    rw [hsum_eq]
    exact hsumm.hasSum.tendsto_sum_nat.add (matPow_mulVec_tendsto_zero hQ hT v x)
  rw [add_zero] at htend_rhs
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall fun k => le_partial_sum_of_le hQ hv k x)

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

lemma matResolvent_sub {m : ℕ} {Q1 Q2 : Matrix (Fin m) (Fin m) ℝ} {T_bar : ℝ}
    (hQ1 : ∀ x y, 0 ≤ Q1 x y) (hT1 : IsTransientMat Q1 T_bar)
    (hQ2 : ∀ x y, 0 ≤ Q2 x y) (hT2 : IsTransientMat Q2 T_bar) :
    matResolvent Q1 - matResolvent Q2 =
      matResolvent Q2 * (Q1 - Q2) * matResolvent Q1 := by
  have hl2 := matResolvent_mul_one_sub hQ2 hT2
  have hr1 := one_sub_mul_matResolvent hQ1 hT1
  have hl1 := matResolvent_mul_one_sub hQ1 hT1
  have hr2 := one_sub_mul_matResolvent hQ2 hT2
  calc matResolvent Q1 - matResolvent Q2
      = matResolvent Q2 * ((1 - Q2) * matResolvent Q1) -
        (matResolvent Q2 * (1 - Q1)) * matResolvent Q1 := by
        rw [← Matrix.mul_assoc, hl2, Matrix.one_mul, Matrix.mul_assoc, hr1, Matrix.mul_one]
    _ = matResolvent Q2 * (1 - Q2) * matResolvent Q1 -
        matResolvent Q2 * (1 - Q1) * matResolvent Q1 := by rw [← Matrix.mul_assoc]
    _ = matResolvent Q2 * ((1 - Q2) - (1 - Q1)) * matResolvent Q1 := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = matResolvent Q2 * (Q1 - Q2) * matResolvent Q1 := by
        congr 2; abel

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

/-- Expected hitting time `E[T* | x, π]` starting at transient state `x`. -/
noncomputable def expHitTime {m n : ℕ} (M : CMDP m n) (π : Fin m → Fin n → ℝ)
    (x : Fin m) : ℝ :=
  Matrix.mulVec (matResolvent (policyMat M.P π)) (fun _ => 1) x

/-- State-action Q-value `Q^π(x, a) = c(x, a) + ∑_{x' ∈ X'} P(x'|x, a) C_π(x')`. -/
noncomputable def qVal {m n : ℕ} (M : CMDP m n) (π : Fin m → Fin n → ℝ)
    (x : Fin m) (a : Fin n) : ℝ :=
  M.c x a + ∑ x', M.P x a x' * costVal M π (some x')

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

/-- Assumption 1 (closeness of baseline policy `π_B` to optimal policy `π*`). -/
def Assumption1 {m n : ℕ} (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ) : Prop :=
  IsFeasible M πB ∧ IsOptimal M πStar ∧
  ∀ x : Fin m, epsStar M πStar πB x ≤
    M.D_max * min ((M.d0 - constrVal M πB (some M.x0)) / (M.T_bar * M.D_max))
                  ((M.T_bar * M.D_max - dBar M) / (M.T_bar * M.D_max + dBar M))

/-- Safe Bellman operator `T[V]` (Equation 3) induced by Lyapunov function `L`. -/
noncomputable def safeBellman {m n : ℕ} (M : CMDP m n) (L : Option (Fin m) → ℝ)
    (V : Option (Fin m) → ℝ) : Option (Fin m) → ℝ
  | none => 0
  | some x => sInf ((fun p => bellmanStep M.P M.c p V x) '' FL M L x)

/-- Weighted sup-norm `‖V‖_ρ = max_{x ∈ X} |V(x)| / ρ(x)` for positive weights `ρ`. -/
noncomputable def weightedNorm {m : ℕ} (ρ : Option (Fin m) → ℝ) (V : Option (Fin m) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Option (Fin m) => |V x| / ρ x)

/-- Advantage function `A^{π, π'}(x) = E_{a ~ π'(·|x)}[Q^π(x, a)] - V^π(x)`. -/
noncomputable def advVal {m n : ℕ} (M : CMDP m n) (π π' : Fin m → Fin n → ℝ)
    (x : Fin m) : ℝ :=
  (∑ a, π' x a * qVal M π x a) - costVal M π (some x)

/-- Performance-difference surrogate `Λ(π, π')` (Lemma 2, non-singular expectation form). -/
noncomputable def lambdaPerf {m n : ℕ} (M : CMDP m n) (π π' : Fin m → Fin n → ℝ) : ℝ :=
  Matrix.mulVec (matResolvent (policyMat M.P π)) (advVal M π π') M.x0

/-- Total-variation error term `E^{π, π'}_TV` in Lemma 2. -/
noncomputable def errTV {m n : ℕ} (M : CMDP m n) (π π' : Fin m → Fin n → ℝ) : ℝ :=
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨M.x0, Finset.mem_univ M.x0⟩
  let deltaP := Finset.univ.sup' hne (fun x : Fin m => |advVal M π π' x|)
  let maxT := Finset.univ.sup' hne (fun z : Fin m => expHitTime M π' z)
  let sumTV := Matrix.mulVec (matResolvent (policyMat M.P π)) (fun x => dtv (π' x) (π x)) M.x0
  2 * deltaP * maxT * sumTV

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
  exact congrFun (matResolvent_mulVec_eq (policyMat_nonneg M hπ) (M.hTransient π hπ) M.d) x

lemma costVal_eq_bellman {m n : ℕ} (M : CMDP m n) {π : Fin m → Fin n → ℝ} (hπ : IsPolicy π)
    (x : Fin m) :
    costVal M π (some x) = bellmanStep M.P M.c (π x) (costVal M π) x := by
  rw [bellmanStep_eq_mulVec]
  exact congrFun
    (matResolvent_mulVec_eq (policyMat_nonneg M hπ) (M.hTransient π hπ) (policyCost M.c π)) x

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
          (matResolvent_row_sum_le (policyMat_nonneg M hπ) (M.hTransient π hπ) x) M.hD_max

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
  have h := congrFun
    (matResolvent_mulVec_eq (policyMat_nonneg M hπB) (M.hTransient πB hπB) (fun y => M.d y + ε y)) x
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

-- Compactness of action simplex and `FL`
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

-- Helper to bound `safeBellman` from above by any feasible action distribution
lemma safeBellman_le_step {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    {V : Option (Fin m) → ℝ} {x : Fin m} {p : Fin n → ℝ} (hp : p ∈ FL M L x) :
    safeBellman M L V (some x) ≤ bellmanStep M.P M.c p V x := by
  have hbdd : BddBelow ((fun q => bellmanStep M.P M.c q V x) '' FL M L x) :=
    ((isCompact_FL M L x).image (continuous_bellmanStep M.P M.c V x)).bddBelow
  exact csInf_le hbdd ⟨p, hp, rfl⟩

-- =========================================================================
-- Claim 1: Lemma 1 (lem:existence_L)
-- =========================================================================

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

/-- Lemma 1 (lem:existence_L): Existence of cost-shaping `ε : X' → ℝ` with `L_ε = D_{π*}`. -/
def claim_1 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ),
    IsFeasible M πB → IsOptimal M πStar →
    ∃ ε : Fin m → ℝ,
      (∀ x : Fin m, lyapEps M πB ε (some x) = constrVal M πStar (some x)) ∧
      lyapEps M πB ε none = 0

theorem prove_claim_1 : claim_1 := by
  intro m n M πB πStar hB hS
  exact ⟨exactEps M πB πStar, lem1_identity M hB.1 hS.1.1, rfl⟩

-- =========================================================================
-- Claim 2: Theorem 1 (thm:L_star)
-- =========================================================================

lemma lyapEps_star_baseline_props {m n : ℕ} (M : CMDP m n) {πB πStar : Fin m → Fin n → ℝ}
    (hB : IsPolicy πB) (hS : IsPolicy πStar) :
    let L := lyapEps M πB (epsStar M πStar πB)
    (∀ x : Fin m, bellmanStep M.P (fun x' _ => M.d x') (πB x) L x ≤ L (some x)) ∧
    (∀ x : Fin m, max (constrVal M πStar (some x)) (constrVal M πB (some x)) ≤ L (some x)) ∧
    (∀ x : Fin m, 0 ≤ max (constrVal M πStar (some x)) (constrVal M πB (some x))) := by
  intro L
  have hε_nn : ∀ x, 0 ≤ epsStar M πStar πB x := fun x =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [M.hT_bar])) M.hD_max)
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

/-- Theorem 1 (thm:L_star): Under Assumption 1, `L_{ε*}` satisfies (2), (3), belongs to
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
  rcases hA with ⟨hBfeas, hSopt, hcond⟩
  have hB : IsPolicy πB := hBfeas.1
  have hS : IsPolicy πStar := hSopt.1.1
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
      have hx := le_trans (hcond x) (mul_le_mul_of_nonneg_left (min_le_left _ _) M.hD_max)
      by_cases hD0 : M.D_max = 0
      · unfold epsStar
        rw [hD0]
        simp only [mul_zero, zero_mul]
        exact div_nonneg (by linarith [hBfeas.2]) (by linarith [M.hT_bar])
      · have hDp : 0 < M.D_max := lt_of_le_of_ne M.hD_max (Ne.symm hD0)
        have heq : M.D_max * ((M.d0 - constrVal M πB (some M.x0)) / (M.T_bar * M.D_max)) =
            (M.d0 - constrVal M πB (some M.x0)) / M.T_bar := by
          field_simp [hD0, show M.T_bar ≠ 0 by linarith [M.hT_bar]]
        rwa [heq] at hx
    have hTsum : ∑ y, matResolvent (policyMat M.P πB) M.x0 y ≤ M.T_bar :=
      matResolvent_row_sum_le (policyMat_nonneg M hB) (M.hTransient πB hB) M.x0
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
            mul_le_mul_of_nonneg_right hTsum (div_nonneg hslack_nn (by linarith [M.hT_bar]))
        _ = M.d0 - constrVal M πB (some M.x0) := by
            field_simp [show M.T_bar ≠ 0 by linarith [M.hT_bar]]
    linarith [hsplit, hterm]
  have hOptBell : ∀ x : Fin m,
      bellmanStep M.P (fun x' _ => M.d x') (πStar x) L x ≤ L (some x) := by
    intro x
    by_cases hD0 : M.D_max = 0
    · have hε0 : ∀ y, epsStar M πStar πB y = 0 := fun y => by
        unfold epsStar; rw [hD0]; ring
      have hd0 : ∀ y, M.d y = 0 := fun y => le_antisymm (hD0 ▸ M.hd_le y) (M.hd_nonneg y)
      have hL0 : ∀ y, L y = 0 := by
        intro y; cases y with
        | none => rfl
        | some z =>
          dsimp [L, lyapEps]
          have : (fun w => M.d w + epsStar M πStar πB w) = 0 := by
            ext w; simp [hd0 w, hε0 w]
          rw [this, Matrix.mulVec_zero]; rfl
      rw [hL0 (some x)]
      unfold bellmanStep
      simp [hd0, hL0]
    · have hDp : 0 < M.D_max := lt_of_le_of_ne M.hD_max (Ne.symm hD0)
      have hTp : 0 < M.T_bar := by linarith [M.hT_bar]
      have hTDp : 0 < M.T_bar * M.D_max := mul_pos hTp hDp
      have hdb_nn : 0 ≤ dBar M := dBar_nonneg M
      have hdb_le : dBar M ≤ M.T_bar * M.D_max := dBar_le_T_bar_D_max M
      have hdenom_pos : 0 < M.T_bar * M.D_max + dBar M := by linarith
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
      have hw_le : ∀ y : Fin m, w y ≤ M.T_bar * gMax := by
        intro y
        change ∑ z, matResolvent (policyMat M.P πB) y z * g z ≤ M.T_bar * gMax
        have hgMax_nn : 0 ≤ gMax := le_trans (hg_nn M.x0) (hg_le_max M.x0)
        calc ∑ z, matResolvent (policyMat M.P πB) y z * g z
            ≤ ∑ z, matResolvent (policyMat M.P πB) y z * gMax :=
              Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left (hg_le_max z)
                  (matResolvent_nonneg (policyMat_nonneg M hB) _ _)
          _ = (∑ z, matResolvent (policyMat M.P πB) y z) * gMax := by rw [← Finset.sum_mul]
          _ ≤ M.T_bar * gMax :=
              mul_le_mul_of_nonneg_right
                (matResolvent_row_sum_le (policyMat_nonneg M hB) (M.hTransient πB hB) y) hgMax_nn
      -- Bound `gMax` via Assumption 1
      have hdtv_bound : ∀ y : Fin m,
          2 * M.T_bar * dtv (πStar y) (πB y) ≤
            (M.T_bar * M.D_max - dBar M) / (M.T_bar * M.D_max + dBar M) := by
        intro y
        have hy := le_trans (hcond y)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) M.hD_max)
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
          have hb := hdtv_bound y0
          have hmul : (2 * M.T_bar * dtv (πStar y0) (πB y0)) * (M.T_bar * M.D_max + dBar M) ≤
              M.T_bar * M.D_max - dBar M := by
            exact (le_div_iff₀ hdenom_pos).mp hb
          nlinarith [h1, hmul]
        calc 2 * M.T_bar * gMax * dtv (πStar x) (πB x)
            ≤ 2 * (M.T_bar * M.D_max - dBar M) * dtv (πStar x) (πB x) :=
              mul_le_mul_of_nonneg_right h2 (dtv_nonneg _ _)
          _ ≤ g x := hg_lo x
      -- Expand `L(x) - T_{π*, d}[L](x)` = `g(x) + (P_B - P*) w(x)`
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
        have hcS := congrFun
          (matResolvent_mulVec_eq (policyMat_nonneg M hS) (M.hTransient πStar hS) M.d) x
        have h1 : constrVal M πStar (some x) =
            M.d x + Matrix.mulVec (policyMat M.P πStar) (fun z => constrVal M πStar (some z)) x :=
          hcS
        rw [Pi.add_apply, ← add_assoc, ← h1]
      have hw_eq : w x = g x + Matrix.mulVec (policyMat M.P πB) w x :=
        congrFun (matResolvent_mulVec_eq (policyMat_nonneg M hB) (M.hTransient πB hB) g) x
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
        have hgMax_nn : 0 ≤ gMax := le_trans (hg_nn M.x0) (hg_le_max M.x0)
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

-- =========================================================================
-- Claim 6: Proposition 3 (Appendix C.3, Properties of Safe Bellman Operator)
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
    isUnit_one_sub_of_transient (policyMat_nonneg M (hS π hπ)) (M.hTransient π (hS π hπ))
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
    fun π hπ => matResolvent_eq_inv (policyMat_nonneg M (hS_pol π hπ)) (M.hTransient π (hS_pol π hπ))
  let w : Fin m → ℝ := Matrix.mulVec (matResolvent (policyMat M.P πMax)) (fun _ => 1)
  have hw_ge1 : ∀ x : Fin m, 1 ≤ w x := fun x => by
    simpa [w, Matrix.mulVec, dotProduct] using
      matResolvent_row_sum_ge_one (policyMat_nonneg M hπMax_pol) (M.hTransient πMax hπMax_pol) x
  have hw_leT : ∀ x : Fin m, w x ≤ M.T_bar := fun x => by
    simpa [w, Matrix.mulVec, dotProduct] using
      matResolvent_row_sum_le (policyMat_nonneg M hπMax_pol) (M.hTransient πMax hπMax_pol) x
  have hw_eq : ∀ x : Fin m, w x = 1 + Matrix.mulVec (policyMat M.P πMax) w x := fun x =>
    congrFun (matResolvent_mulVec_eq (policyMat_nonneg M hπMax_pol)
      (M.hTransient πMax hπMax_pol) (fun _ => 1)) x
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
        rw [Matrix.mulVec_mulVec, one_sub_mul_matResolvent (policyMat_nonneg M hπ'_pol)
          (M.hTransient π' hπ'_pol), Matrix.one_mulVec]
      have h2 : Matrix.mulVec (1 - policyMat M.P π') w = (fun _ => 1) - δ := by
        ext y
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, δ]
        ring
      have h3 : Matrix.mulVec (1 - policyMat M.P π') (w' - w) = δ := by
        rw [Matrix.mulVec_sub, h1, h2]; ext y; simp
      have h4 : w' - w = Matrix.mulVec (matResolvent (policyMat M.P π')) δ := by
        rw [← h3, Matrix.mulVec_mulVec, matResolvent_mul_one_sub (policyMat_nonneg M hπ'_pol)
          (M.hTransient π' hπ'_pol), Matrix.one_mulVec]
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

lemma exists_uniform_weight_vector {m n : ℕ} (M : CMDP m n) :
    ∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ (x : Fin m) (p : Fin n → ℝ), IsActionDist p →
        ∑ a, p a * ∑ x', M.P x a x' * ρ (some x') ≤ γ * ρ (some x) :=
  exists_set_weight_vector M (fun _ => { p | IsActionDist p })
    (fun _ => isCompact_actionDist) (fun _ _ hp => hp)
    (fun _ => ⟨fun a => if a = ⟨0, M.hn⟩ then 1 else 0,
      fun a => by dsimp; split_ifs <;> norm_num, by simp⟩)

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

/-- Proposition 3 (Appendix C.3): Contraction and monotonicity of the safe Bellman operator. -/
def claim_6 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (πB πStar : Fin m → Fin n → ℝ),
    IsFeasible M πB → IsPolicy πStar →
    let L := lyapEps M πB (epsStar M πStar πB)
    (∃ (ρ : Option (Fin m) → ℝ) (γ : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < γ ∧ γ < 1 ∧
      ∀ V W : Option (Fin m) → ℝ,
        weightedNorm ρ (fun x => safeBellman M L V x - safeBellman M L W x) ≤
          γ * weightedNorm ρ (fun x => V x - W x)) ∧
    (∀ V W : Option (Fin m) → ℝ,
      (∀ x, V x ≤ W x) →
      ∀ x, safeBellman M L V x ≤ safeBellman M L W x)

theorem prove_claim_6 : claim_6 := by
  intro m n M πB πStar hB hS
  have hbase := (lyapEps_star_baseline_props M hB.1 hS).1
  exact safeBellman_contract_and_mono M fun x => ⟨πB x, ⟨hB.1.1 x, hB.1.2 x⟩, hbase x⟩

-- =========================================================================
-- Claim 3: Theorem 2 (thm:safe_opt)
-- =========================================================================

lemma safeBellman_exists_unique_fixedPoint {m n : ℕ} (M : CMDP m n) {L : Option (Fin m) → ℝ}
    (hne : ∀ x : Fin m, (FL M L x).Nonempty) :
    ∃ VStar : Option (Fin m) → ℝ,
      (∀ x, safeBellman M L VStar x = VStar x) ∧
      (∀ W, (∀ x, safeBellman M L W x = W x) → W = VStar) := by
  obtain ⟨⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, hcontr⟩, _⟩ := safeBellman_contract_and_mono M hne
  let T : (Option (Fin m) → ℝ) → (Option (Fin m) → ℝ) := safeBellman M L
  -- Uniqueness helper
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
  -- Existence via geometric Cauchy sequence `seq k = T^[k] 0`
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
    have hρ_min_pos : ∀ y : Option (Fin m), 0 < ρ y := hρ_pos
    have hall : ∀ y : Option (Fin m), ∃ N : ℕ, ∀ k ≥ N,
        |seq k y - VStar y| < (ε / (2 * ρ x)) * ρ y := by
      intro y
      have hδ : 0 < (ε / (2 * ρ x)) * ρ y :=
        mul_pos (div_pos hε (by linarith)) (hρ_min_pos y)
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

/-- Theorem 2 (thm:safe_opt): Fixed point `V*` of safe Bellman operator attains the optimal
    value of OPT and any greedy policy in `F_{L_{ε*}}` is optimal. -/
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
  have hS : IsPolicy πStar := hA.2.1.1.1
  have hB : IsPolicy πB := hA.1.1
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
        _ ≤ costVal M π' (some M.x0) := hA.2.1.2 π' hπ'
    exact ⟨hopt, (hV_eq_C M.x0).symm⟩
  obtain ⟨π0, hπ0⟩ := hgreedy_ex
  have ⟨hopt0, hval0⟩ := hgreedy_opt π0 hπ0
  have hval_eq : VStar (some M.x0) = costVal M πStar (some M.x0) := by
    rw [← hval0]
    exact le_antisymm (hopt0.2 πStar hA.2.1.1) (hA.2.1.2 π0 hopt0.1)
  exact ⟨VStar, hfp, huniq, hval_eq, ⟨π0, hπ0⟩, fun πBar hπBar => (hgreedy_opt πBar hπBar).1⟩

-- =========================================================================
-- Claim 7: Lemma 2 (lem:perf_improve)
-- =========================================================================

/-- Lemma 2 (lem:perf_improve): Performance difference bound between any two policies. -/
def claim_7 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (π π' : Fin m → Fin n → ℝ),
    IsPolicy π → IsPolicy π' →
    lambdaPerf M π π' - errTV M π π' ≤ costVal M π' (some M.x0) - costVal M π (some M.x0) ∧
    costVal M π' (some M.x0) - costVal M π (some M.x0) ≤ lambdaPerf M π π' + errTV M π π'

theorem prove_claim_7 : claim_7 := by
  intro m n M π π' hπ hπ'
  let Pπ := policyMat M.P π
  let Pπ' := policyMat M.P π'
  let Nπ := matResolvent Pπ
  let Nπ' := matResolvent Pπ'
  have hQπ : ∀ x y, 0 ≤ Pπ x y := policyMat_nonneg M hπ
  have hQπ' : ∀ x y, 0 ≤ Pπ' x y := policyMat_nonneg M hπ'
  have hTπ : IsTransientMat Pπ M.T_bar := M.hTransient π hπ
  have hTπ' : IsTransientMat Pπ' M.T_bar := M.hTransient π' hπ'
  -- Step 1: exact performance difference `C_{π'} - C_π = N_{π'} *ᵥ advVal`
  have hadv_eq : advVal M π π' =
      policyCost M.c π' - Matrix.mulVec (1 - Pπ') (fun y => costVal M π (some y)) := by
    ext x
    have hq : ∑ a, π' x a * qVal M π x a =
        policyCost M.c π' x + Matrix.mulVec Pπ' (fun y => costVal M π (some y)) x := by
      unfold qVal policyCost Pπ' policyMat Matrix.mulVec dotProduct
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; ext x'; congr 1; ext a; ring
    simp only [advVal, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    linarith [hq]
  have hpdl : costVal M π' (some M.x0) - costVal M π (some M.x0) =
      Matrix.mulVec Nπ' (advVal M π π') M.x0 := by
    rw [hadv_eq, Matrix.mulVec_sub]
    have h1 : Matrix.mulVec Nπ' (Matrix.mulVec (1 - Pπ') (fun y => costVal M π (some y))) M.x0 =
        costVal M π (some M.x0) := by
      rw [Matrix.mulVec_mulVec, matResolvent_mul_one_sub hQπ' hTπ', Matrix.one_mulVec]
    change costVal M π' (some M.x0) - costVal M π (some M.x0) =
      Matrix.mulVec Nπ' (policyCost M.c π') M.x0 -
        Matrix.mulVec Nπ' (Matrix.mulVec (1 - Pπ') (fun y => costVal M π (some y))) M.x0
    rw [h1]; rfl
  -- Step 2: difference `C_{π'} - C_π - Λ = (N_π * (P_{π'} - P_π) * N_{π'}) *ᵥ advVal`
  have hdiff : costVal M π' (some M.x0) - costVal M π (some M.x0) - lambdaPerf M π π' =
      Matrix.mulVec (Nπ * (Pπ' - Pπ) * Nπ') (advVal M π π') M.x0 := by
    rw [hpdl]
    unfold lambdaPerf
    change (Matrix.mulVec Nπ' (advVal M π π') - Matrix.mulVec Nπ (advVal M π π')) M.x0 = _
    rw [← Matrix.sub_mulVec, matResolvent_sub hQπ' hTπ' hQπ hTπ]
  -- Step 3: bound `|(u^T * N_{π'} * advVal)| ≤ Δ^{π'} * maxT * ‖u‖_1`
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨M.x0, Finset.mem_univ M.x0⟩
  let deltaP : ℝ := Finset.univ.sup' hne (fun x : Fin m => |advVal M π π' x|)
  let maxT : ℝ := Finset.univ.sup' hne (fun z : Fin m => expHitTime M π' z)
  let sumTV : ℝ := Matrix.mulVec Nπ (fun x => dtv (π' x) (π x)) M.x0
  have hdelta_nn : 0 ≤ deltaP :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun x => |advVal M π π' x|) (Finset.mem_univ M.x0))
  have hmaxT_nn : 0 ≤ maxT :=
    le_trans (mulVec_nonneg_of_nonneg (matResolvent_nonneg hQπ') (fun _ => by norm_num) M.x0)
      (Finset.le_sup' (fun z => expHitTime M π' z) (Finset.mem_univ M.x0))
  let u : Fin m → ℝ := fun z => ∑ x : Fin m, Nπ M.x0 x * (Pπ' x z - Pπ x z)
  have hprod_eq : Matrix.mulVec (Nπ * (Pπ' - Pπ) * Nπ') (advVal M π π') M.x0 =
      ∑ y : Fin m, (∑ z : Fin m, u z * Nπ' z y) * advVal M π π' y := by
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun y _ => ?_
    have hent : (Nπ * (Pπ' - Pπ) * Nπ') M.x0 y = ∑ z : Fin m, u z * Nπ' z y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : (Nπ * (Pπ' - Pπ)) M.x0 z = u z := by
        rw [Matrix.mul_apply]; rfl
      rw [h1]
    dsimp only
    rw [hent]
  have hu_l1 : ∑ z : Fin m, |u z| ≤ 2 * sumTV := by
    calc ∑ z : Fin m, |u z|
        ≤ ∑ z : Fin m, ∑ x : Fin m, |Nπ M.x0 x * (Pπ' x z - Pπ x z)| :=
          Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin m, Nπ M.x0 x * ∑ z : Fin m, |Pπ' x z - Pπ x z| := by
          rw [Finset.sum_comm]
          congr 1; ext x
          rw [Finset.mul_sum]
          congr 1; ext z
          rw [abs_mul, abs_of_nonneg (matResolvent_nonneg hQπ M.x0 x)]
      _ ≤ ∑ x : Fin m, Nπ M.x0 x * (2 * dtv (π' x) (π x)) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left ?_ (matResolvent_nonneg hQπ M.x0 x)
          have hPdiff : ∀ z : Fin m, Pπ' x z - Pπ x z =
              ∑ a, (π' x a - π x a) * M.P x a z := fun z => by
            dsimp [Pπ', Pπ, policyMat]
            rw [← Finset.sum_sub_distrib]
            congr 1; ext a; ring
          calc ∑ z : Fin m, |Pπ' x z - Pπ x z|
              = ∑ z : Fin m, |∑ a, (π' x a - π x a) * M.P x a z| := by
                congr 1; ext z; rw [hPdiff z]
            _ ≤ ∑ z : Fin m, ∑ a, |(π' x a - π x a) * M.P x a z| :=
                Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ a, |π x a - π' x a| * ∑ z : Fin m, M.P x a z := by
                rw [Finset.sum_comm]
                congr 1; ext a
                rw [Finset.mul_sum]
                congr 1; ext z
                rw [abs_mul, abs_sub_comm, abs_of_nonneg (M.hP_nonneg x a z)]
            _ ≤ ∑ a, |π x a - π' x a| * 1 :=
                Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left (M.hP_sum_le x a) (abs_nonneg _)
            _ = 2 * dtv (π' x) (π x) := by
                simp only [mul_one, dtv]; ring
      _ = 2 * sumTV := by
          dsimp [sumTV, Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          congr 1; ext x; ring
  have habs_bound :
      |costVal M π' (some M.x0) - costVal M π (some M.x0) - lambdaPerf M π π'| ≤
        errTV M π π' := by
    rw [hdiff, hprod_eq]
    calc |∑ y : Fin m, (∑ z : Fin m, u z * Nπ' z y) * advVal M π π' y|
        ≤ ∑ y : Fin m, |(∑ z : Fin m, u z * Nπ' z y) * advVal M π π' y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin m, |∑ z : Fin m, u z * Nπ' z y| * |advVal M π π' y| := by
          congr 1; ext y; exact abs_mul _ _
      _ ≤ ∑ y : Fin m, |∑ z : Fin m, u z * Nπ' z y| * deltaP :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun w => |advVal M π π' w|) (Finset.mem_univ y)) (abs_nonneg _)
      _ = deltaP * ∑ y : Fin m, |∑ z : Fin m, u z * Nπ' z y| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ deltaP * ∑ y : Fin m, ∑ z : Fin m, |u z| * Nπ' z y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hdelta_nn
          calc |∑ z : Fin m, u z * Nπ' z y|
              ≤ ∑ z : Fin m, |u z * Nπ' z y| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ z : Fin m, |u z| * Nπ' z y := by
                congr 1; ext z; rw [abs_mul, abs_of_nonneg (matResolvent_nonneg hQπ' z y)]
      _ = deltaP * ∑ z : Fin m, |u z| * expHitTime M π' z := by
          congr 1
          calc ∑ y : Fin m, ∑ z : Fin m, |u z| * Nπ' z y
              = ∑ z : Fin m, ∑ y : Fin m, |u z| * Nπ' z y := Finset.sum_comm
            _ = ∑ z : Fin m, |u z| * ∑ y : Fin m, Nπ' z y := by
                congr 1; ext z; rw [Finset.mul_sum]
            _ = ∑ z : Fin m, |u z| * expHitTime M π' z := by
                congr 1; ext z; congr 1
                simp [expHitTime, Nπ', Pπ', Matrix.mulVec, dotProduct]
      _ ≤ deltaP * ∑ z : Fin m, |u z| * maxT :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun w => expHitTime M π' w) (Finset.mem_univ z)) (abs_nonneg _))
            hdelta_nn
      _ = deltaP * maxT * ∑ z : Fin m, |u z| := by rw [← Finset.sum_mul]; ring
      _ ≤ deltaP * maxT * (2 * sumTV) :=
          mul_le_mul_of_nonneg_left hu_l1 (mul_nonneg hdelta_nn hmaxT_nn)
      _ = errTV M π π' := by
          dsimp [errTV]; ring
  have h := abs_le.mp habs_bound
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

-- =========================================================================
-- LP (eq:opt_eps_baseline), Claim 4 (Proposition 1), Claim 5 (Proposition 2)
-- =========================================================================

/-- Feasibility in the auxiliary-cost LP (eq:opt_eps_baseline) w.r.t. baseline policy `πB`. -/
def IsLPFeas {m n : ℕ} (M : CMDP m n) (πB : Fin m → Fin n → ℝ) (ε : Fin m → ℝ) : Prop :=
  (∀ x, 0 ≤ ε x) ∧
  Matrix.mulVec (matResolvent (policyMat M.P πB)) ε M.x0 ≤
    M.d0 - constrVal M πB (some M.x0)

/-- Optimality in the auxiliary-cost LP (eq:opt_eps_baseline) w.r.t. baseline policy `πB`. -/
def IsLPSol {m n : ℕ} (M : CMDP m n) (πB : Fin m → Fin n → ℝ) (ε : Fin m → ℝ) : Prop :=
  IsLPFeas M πB ε ∧ ∀ ε', IsLPFeas M πB ε' → ∑ x, ε' x ≤ ∑ x, ε x

/-- Optimality in the regularized auxiliary-cost optimization problem. -/
def IsRegLPSol {m n : ℕ} (M : CMDP m n) (r : (Fin m → ℝ) → ℝ)
    (πB : Fin m → Fin n → ℝ) (ε : Fin m → ℝ) : Prop :=
  IsLPFeas M πB ε ∧ ∀ ε', IsLPFeas M πB ε' → (∑ x, ε' x) + r ε' ≤ (∑ x, ε x) + r ε

/-- One unregularized iteration of Safe Policy Iteration (Algorithm 1). -/
def IsSPIStep {m n : ℕ} (M : CMDP m n) (πk πk1 : Fin m → Fin n → ℝ)
    (L : Option (Fin m) → ℝ) (εk : Fin m → ℝ) : Prop :=
  IsLPSol M πk εk ∧
  L = lyapEps M πk εk ∧
  (∀ x : Fin m, πk1 x ∈ FL M L x ∧
    IsMinOn (fun p => bellmanStep M.P M.c p (costVal M πk) x) (FL M L x) (πk1 x))

/-- One regularized iteration of Safe Policy Iteration (Proposition 1 (iii)). -/
def IsRegSPIStep {m n : ℕ} (M : CMDP m n) (r : (Fin m → ℝ) → ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (πk πk1 : Fin m → Fin n → ℝ) (L : Option (Fin m) → ℝ) (εk : Fin m → ℝ) : Prop :=
  IsRegLPSol M r πk εk ∧
  L = lyapEps M πk εk ∧
  (∀ x : Fin m, πk1 x ∈ FL M L x ∧
    IsMinOn (fun p => bellmanStep M.P M.c p (costVal M πk) x + ψ p) (FL M L x) (πk1 x))

lemma lyapEps_mem_inLyapSet_of_LPFeas {m n : ℕ} (M : CMDP m n) {πB : Fin m → Fin n → ℝ}
    {ε : Fin m → ℝ} (hB : IsFeasible M πB) (hε : IsLPFeas M πB ε) :
    InLyapSet M πB (lyapEps M πB ε) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro x; cases x with
    | none => simp [lyapEps]
    | some z =>
      exact mulVec_nonneg_of_nonneg (matResolvent_nonneg (policyMat_nonneg M hB.1))
        (fun y => add_nonneg (M.hd_nonneg y) (hε.1 y)) z
  · intro x
    have heq := lyapEps_bellman_eq M hB.1 ε x
    linarith [hε.1 x]
  · have hsplit : lyapEps M πB ε (some M.x0) =
        constrVal M πB (some M.x0) +
          Matrix.mulVec (matResolvent (policyMat M.P πB)) ε M.x0 := by
      dsimp [lyapEps, constrVal]
      exact congrFun (Matrix.mulVec_add _ M.d ε) M.x0
    linarith [hsplit, hε.2]

/-- Helper theorem proving Proposition 1 (i): Consistent Feasibility of SPI. -/
theorem prop1_part_i {m n : ℕ} (M : CMDP m n) (πk πk1 : Fin m → Fin n → ℝ)
    (L : Option (Fin m) → ℝ) (εk : Fin m → ℝ)
    (hfeas : IsFeasible M πk) (hstep : IsSPIStep M πk πk1 L εk) :
    IsFeasible M πk1 := by
  rcases hstep with ⟨hε, rfl, hupd⟩
  have hInL := lyapEps_mem_inLyapSet_of_LPFeas M hfeas hε.1
  have hpol1 : IsPolicy πk1 := ⟨fun x a => (hupd x).1.1.1 a, fun x => (hupd x).1.1.2⟩
  refine ⟨hpol1, le_trans ?_ hInL.2.2.2⟩
  exact constrVal_le_of_lyap_ineq M hpol1 (fun x => (hupd x).1.2) M.x0

/-- Helper theorem proving Proposition 1 (ii): Monotonic Policy Improvement of SPI. -/
theorem prop1_part_ii {m n : ℕ} (M : CMDP m n) (πk πk1 : Fin m → Fin n → ℝ)
    (L : Option (Fin m) → ℝ) (εk : Fin m → ℝ)
    (hfeas : IsFeasible M πk) (hstep : IsSPIStep M πk πk1 L εk) (x : Fin m) :
    costVal M πk1 (some x) ≤ costVal M πk (some x) := by
  rcases hstep with ⟨hε, rfl, hupd⟩
  have hInL := lyapEps_mem_inLyapSet_of_LPFeas M hfeas hε.1
  have hpol1 : IsPolicy πk1 := ⟨fun y a => (hupd y).1.1.1 a, fun y => (hupd y).1.1.2⟩
  refine costVal_le_of_bellman_le M hpol1 (fun y => ?_) x
  have hmemk : πk y ∈ FL M (lyapEps M πk εk) y :=
    ⟨⟨hfeas.1.1 y, hfeas.1.2 y⟩, hInL.2.2.1 y⟩
  have hmin : bellmanStep M.P M.c (πk1 y) (costVal M πk) y ≤
      bellmanStep M.P M.c (πk y) (costVal M πk) y :=
    (hupd y).2 hmemk
  have hfix : bellmanStep M.P M.c (πk y) (costVal M πk) y = costVal M πk (some y) :=
    (costVal_eq_bellman M hfeas.1 y).symm
  linarith [hmin, hfix]

/-- Proposition 1 (prop:properties_safe_PI): Consistent feasibility, monotonic policy
    improvement, and asymptotic policy convergence with arbitrary strictly concave /
    strictly convex regularizers. -/
def claim_4 : Prop :=
  (∀ (m n : ℕ) (M : CMDP m n) (πk πk1 : Fin m → Fin n → ℝ)
      (L : Option (Fin m) → ℝ) (εk : Fin m → ℝ),
    IsFeasible M πk → IsSPIStep M πk πk1 L εk → IsFeasible M πk1) ∧
  (∀ (m n : ℕ) (M : CMDP m n) (πk πk1 : Fin m → Fin n → ℝ)
      (L : Option (Fin m) → ℝ) (εk : Fin m → ℝ),
    IsFeasible M πk → IsSPIStep M πk πk1 L εk →
    ∀ x : Fin m, costVal M πk1 (some x) ≤ costVal M πk (some x)) ∧
  (∀ (m n : ℕ) (M : CMDP m n)
      (r : (Fin m → ℝ) → ℝ) (ψ : (Fin n → ℝ) → ℝ)
      (π_seq : ℕ → Fin m → Fin n → ℝ)
      (L_seq : ℕ → Option (Fin m) → ℝ)
      (ε_seq : ℕ → Fin m → ℝ),
    StrictConcaveOn ℝ { ε : Fin m → ℝ | ∀ x, 0 ≤ ε x } r →
    StrictConvexOn ℝ { p : Fin n → ℝ | IsActionDist p } ψ →
    IsFeasible M (π_seq 0) →
    (∀ k : ℕ, IsRegSPIStep M r ψ (π_seq k) (π_seq (k + 1)) (L_seq k) (ε_seq k)) →
    ∃ πStar : Fin m → Fin n → ℝ,
      ∀ (x : Fin m) (a : Fin n),
        Filter.Tendsto (fun k : ℕ => π_seq k x a) Filter.atTop (nhds (πStar x a)))

-- Counterexample to Proposition 1 (iii): 1-state, 2-action transient CMDP with
-- r(ε) = -ε(0)^2 (strictly concave) and ψ(p) = KL(p || q) (canonical strictly convex
-- nonnegative regularizer vanishing at an interior distribution q ∈ Δ_2).

lemma spiCE_isTransient :
    ∀ π : Fin 1 → Fin 2 → ℝ, IsPolicy π →
      IsTransientMat (policyMat (fun (_ : Fin 1) (a : Fin 2) (_ : Fin 1) =>
        if a = 0 then (9 / 10 : ℝ) else 0) π) 10 := by
  intro π hπ x
  have hx0 : x = 0 := Fin.eq_zero x
  subst hx0
  let α : ℝ := π 0 0 * (9 / 10 : ℝ)
  have hα_nn : 0 ≤ α := mul_nonneg (hπ.1 0 0) (by norm_num)
  have hp0_le1 : π 0 0 ≤ 1 := by
    have := Finset.single_le_sum (fun a _ => hπ.1 0 a) (Finset.mem_univ (0 : Fin 2))
    linarith [hπ.2 0]
  have hα_le : α ≤ 9 / 10 := by dsimp [α]; linarith
  have hpow : ∀ t : ℕ,
      (policyMat (fun (_ : Fin 1) (a : Fin 2) (_ : Fin 1) =>
        if a = 0 then (9 / 10 : ℝ) else 0) π ^ t) 0 0 = α ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_one, ih]
      have hmat : policyMat (fun (_ : Fin 1) (a : Fin 2) (_ : Fin 1) =>
          if a = 0 then (9 / 10 : ℝ) else 0) π 0 0 = α := by
        unfold policyMat
        rw [Fin.sum_univ_two]
        simp [α]
      rw [hmat, pow_succ']
  have hsum_eq : ∀ t : ℕ, ∑ x' : Fin 1,
      (policyMat (fun (_ : Fin 1) (a : Fin 2) (_ : Fin 1) =>
        if a = 0 then (9 / 10 : ℝ) else 0) π ^ t) 0 x' = α ^ t := fun t => by
    rw [Fin.sum_univ_one, hpow t]
  have hfun : (fun t : ℕ => ∑ x' : Fin 1,
      (policyMat (fun (_ : Fin 1) (a : Fin 2) (_ : Fin 1) =>
        if a = 0 then (9 / 10 : ℝ) else 0) π ^ t) 0 x') = fun t => α ^ t := funext hsum_eq
  rw [show (fun t : ℕ => ∑ x' : Fin 1,
      (policyMat (fun (_ : Fin 1) (a : Fin 2) (_ : Fin 1) =>
        if a = 0 then (9 / 10 : ℝ) else 0) π ^ t) 0 x') = fun t => α ^ t from hfun]
  refine ⟨summable_geometric_of_lt_one hα_nn (by linarith), ?_⟩
  rw [tsum_geometric_of_lt_one hα_nn (by linarith)]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

noncomputable def spiCE : CMDP 1 2 where
  hm := by norm_num
  hn := by norm_num
  P := fun _ a _ => if a = 0 then (9 / 10 : ℝ) else 0
  hP_nonneg := fun _ a _ => by split_ifs <;> norm_num
  hP_sum_le := fun _ a => by rw [Fin.sum_univ_one]; split_ifs <;> norm_num
  c := fun _ a => if a = 0 then (10 : ℝ) else 0
  C_max := 10
  hC_max := by norm_num
  hc_nonneg := fun _ a => by split_ifs <;> norm_num
  hc_le := fun _ a => by split_ifs <;> norm_num
  d := fun _ => 0
  D_max := 0
  hD_max := by norm_num
  hd_nonneg := fun _ => by norm_num
  hd_le := fun _ => by norm_num
  x0 := 0
  d0 := 0
  hd0 := by norm_num
  T_bar := 10
  hT_bar := by norm_num
  hTransient := spiCE_isTransient

noncomputable def spiCE_r (ε : Fin 1 → ℝ) : ℝ := -(ε 0) ^ 2

noncomputable def spiCE_q0 : ℝ := Real.exp 20 / (1 + Real.exp 20)
noncomputable def spiCE_q1 : ℝ := 1 / (1 + Real.exp 20)

noncomputable def spiCE_ψ (p : Fin 2 → ℝ) : ℝ :=
  p 0 * Real.log (p 0 / spiCE_q0) + p 1 * Real.log (p 1 / spiCE_q1)

lemma spiCE_q0_pos : 0 < spiCE_q0 :=
  div_pos (Real.exp_pos 20) (by linarith [Real.exp_pos 20])

lemma spiCE_q1_pos : 0 < spiCE_q1 :=
  div_pos zero_lt_one (by linarith [Real.exp_pos 20])

lemma spiCE_r_strictConcave : StrictConcaveOn ℝ { ε : Fin 1 → ℝ | ∀ x, 0 ≤ ε x } spiCE_r := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv a b ha hb _ x
    exact add_nonneg (mul_nonneg ha (hu x)) (mul_nonneg hb (hv x))
  · intro u _ v _ huv a b ha hb hab
    have hne : u 0 ≠ v 0 := fun h => huv (by ext x; fin_cases x; exact h)
    have hdiff_pos : 0 < (u 0 - v 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    change a * (-(u 0) ^ 2) + b * (-(v 0) ^ 2) < -(a * u 0 + b * v 0) ^ 2
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    nlinarith [mul_pos ha (show 0 < 1 - a by linarith), hdiff_pos]

lemma spiCE_ψ_eq_mul_log {p : Fin 2 → ℝ} :
    spiCE_ψ p =
      (p 0 * Real.log (p 0) + p 1 * Real.log (p 1)) -
        p 0 * Real.log spiCE_q0 - p 1 * Real.log spiCE_q1 := by
  unfold spiCE_ψ
  have hterm : ∀ (t q : ℝ), 0 < q → t * Real.log (t / q) = t * Real.log t - t * Real.log q := by
    intro t q hq
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.log_div ht hq.ne']; ring
  rw [hterm (p 0) spiCE_q0 spiCE_q0_pos, hterm (p 1) spiCE_q1 spiCE_q1_pos]
  ring

lemma spiCE_ψ_strictConvex : StrictConvexOn ℝ { p : Fin 2 → ℝ | IsActionDist p } spiCE_ψ := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu.2, hv.2, mul_one, hab]
  · intro u hu v hv huv a b ha hb hab
    have hsum_mem : IsActionDist (a • u + b • v) := by
      refine ⟨fun i => add_nonneg (mul_nonneg ha.le (hu.1 i)) (mul_nonneg hb.le (hv.1 i)), ?_⟩
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hu.2, hv.2, mul_one, hab]
    have h0ne : u 0 ≠ v 0 := by
      intro h0
      apply huv; ext i; fin_cases i
      · exact h0
      · have hu' := hu.2; rw [Fin.sum_univ_two] at hu'
        have hv' := hv.2; rw [Fin.sum_univ_two] at hv'
        change u 1 = v 1
        linarith [h0, hu', hv']
    have hsc0 := Real.strictConvexOn_mul_log.2 (hu.1 0) (hv.1 0) h0ne ha hb hab
    have hc1 := Real.convexOn_mul_log.2 (hu.1 1) (hv.1 1) ha.le hb.le hab
    rw [spiCE_ψ_eq_mul_log, spiCE_ψ_eq_mul_log, spiCE_ψ_eq_mul_log]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsc0 hc1 ⊢
    have hlin : (a * u 0 + b * v 0) * Real.log spiCE_q0 + (a * u 1 + b * v 1) * Real.log spiCE_q1 =
        a * (u 0 * Real.log spiCE_q0 + u 1 * Real.log spiCE_q1) +
        b * (v 0 * Real.log spiCE_q0 + v 1 * Real.log spiCE_q1) := by ring
    linarith [hsc0, hc1, hlin]

noncomputable def spiCE_slope (p : ℝ) : ℝ := 10 / (1 - (9 / 10 : ℝ) * p)

noncomputable def spiCE_nextP (p : ℝ) : ℝ := 1 / (1 + Real.exp (spiCE_slope p - 20))

lemma spiCE_costVal (π : Fin 1 → Fin 2 → ℝ) (hπ : IsPolicy π) :
    costVal spiCE π (some 0) = 10 * π 0 0 / (1 - (9 / 10 : ℝ) * π 0 0) := by
  have hp0_le : π 0 0 ≤ 1 := by
    have := Finset.single_le_sum (fun a _ => hπ.1 0 a) (Finset.mem_univ (0 : Fin 2))
    linarith [hπ.2 0]
  have hden_pos : 0 < 1 - (9 / 10 : ℝ) * π 0 0 := by linarith
  symm
  refine eq_costVal_of_eq_bellman (V := fun
    | none => 0
    | some _ => 10 * π 0 0 / (1 - (9 / 10 : ℝ) * π 0 0)) spiCE hπ (fun x => ?_) 0
  fin_cases x
  change 10 * π 0 0 / (1 - (9 / 10 : ℝ) * π 0 0) =
    ∑ a : Fin 2, π 0 a * ((if a = 0 then (10 : ℝ) else 0) +
      ∑ _ : Fin 1, (if a = 0 then (9 / 10 : ℝ) else 0) * (10 * π 0 0 / (1 - (9 / 10 : ℝ) * π 0 0)))
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, add_zero]
  have h10 : 10 - π 0 0 * 9 ≠ 0 := by linarith
  field_simp [hden_pos.ne', h10]
  ring

lemma spiCE_nextP_isMin {π : Fin 1 → Fin 2 → ℝ} (hπ : IsPolicy π) :
    let pStar := spiCE_nextP (π 0 0)
    let pVec : Fin 2 → ℝ := fun a => if a = 0 then pStar else 1 - pStar
    IsActionDist pVec ∧
    IsMinOn (fun p => bellmanStep spiCE.P spiCE.c p (costVal spiCE π) 0 + spiCE_ψ p)
      { p | IsActionDist p } pVec := by
  intro pStar pVec
  set s : ℝ := spiCE_slope (π 0 0)
  have he_pos : 0 < Real.exp (s - 20) := Real.exp_pos _
  have hpS_pos : 0 < pStar := div_pos zero_lt_one (by linarith)
  have hpS_lt1 : pStar < 1 := by
    dsimp [pStar, spiCE_nextP]
    rw [div_lt_one (by linarith)]
    linarith
  have h1mpS_pos : 0 < 1 - pStar := by linarith
  have hpVec_dist : IsActionDist pVec := by
    refine ⟨fun a => by fin_cases a <;> simp [pVec] <;> linarith, ?_⟩
    rw [Fin.sum_univ_two]; simp [pVec]
  refine ⟨hpVec_dist, fun p hp => ?_⟩
  have hbell_eval : ∀ q : Fin 2 → ℝ, IsActionDist q →
      bellmanStep spiCE.P spiCE.c q (costVal spiCE π) 0 = q 0 * s := by
    intro q _
    have hV := spiCE_costVal π hπ
    have hp0_le : π 0 0 ≤ 1 := by
      have := Finset.single_le_sum (fun a _ => hπ.1 0 a) (Finset.mem_univ (0 : Fin 2))
      linarith [hπ.2 0]
    have hden_ne : 1 - (9 / 10 : ℝ) * π 0 0 ≠ 0 := by linarith
    change ∑ a : Fin 2, q a * ((if a = 0 then (10 : ℝ) else 0) +
      ∑ x' : Fin 1, (if a = 0 then (9 / 10 : ℝ) else 0) * costVal spiCE π (some x')) = q 0 * s
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hV]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, add_zero, mul_zero]
    congr 1
    dsimp [s, spiCE_slope]
    rw [eq_div_iff hden_ne]
    have hmc : (10 * π 0 0 / (1 - (9 / 10 : ℝ) * π 0 0)) * (1 - (9 / 10 : ℝ) * π 0 0) =
        10 * π 0 0 := div_mul_cancel₀ _ hden_ne
    linarith [hmc]
  change bellmanStep spiCE.P spiCE.c pVec (costVal spiCE π) 0 + spiCE_ψ pVec ≤
    bellmanStep spiCE.P spiCE.c p (costVal spiCE π) 0 + spiCE_ψ p
  rw [hbell_eval pVec hpVec_dist, hbell_eval p hp]
  have hZ_pos : 0 < (1 + Real.exp (20 - s)) / (1 + Real.exp 20) :=
    div_pos (by linarith [Real.exp_pos (20 - s)]) (by linarith [Real.exp_pos 20])
  have hpS_eq : pStar = Real.exp (20 - s) / (1 + Real.exp (20 - s)) := by
    dsimp [pStar, spiCE_nextP]
    have hinv : Real.exp (s - 20) = (Real.exp (20 - s))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    field_simp [(Real.exp_pos (20 - s)).ne',
      show (1 + Real.exp (20 - s)) ≠ 0 by linarith [Real.exp_pos (20 - s)]]
    ring
  have h1mpS_eq : 1 - pStar = 1 / (1 + Real.exp (20 - s)) := by
    rw [hpS_eq]
    field_simp [show (1 + Real.exp (20 - s)) ≠ 0 by linarith [Real.exp_pos (20 - s)]]
    ring
  have hlog0 : Real.log spiCE_q0 = Real.log pStar + s +
      Real.log ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) := by
    have hr : spiCE_q0 = pStar * Real.exp s * ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) := by
      rw [hpS_eq]; unfold spiCE_q0
      have hexp : Real.exp (20 - s) * Real.exp s = Real.exp 20 := by
        rw [← Real.exp_add]; congr 1; ring
      field_simp [show (1 + Real.exp (20 - s)) ≠ 0 by linarith [Real.exp_pos (20 - s)],
        show (1 + Real.exp 20) ≠ 0 by linarith [Real.exp_pos 20]]
      linarith [hexp]
    rw [hr, Real.log_mul (mul_pos hpS_pos (Real.exp_pos s)).ne' hZ_pos.ne',
      Real.log_mul hpS_pos.ne' (Real.exp_pos s).ne', Real.log_exp]
  have hlog1 : Real.log spiCE_q1 = Real.log (1 - pStar) +
      Real.log ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) := by
    have hr : spiCE_q1 = (1 - pStar) * ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) := by
      rw [h1mpS_eq]; unfold spiCE_q1
      field_simp [show (1 + Real.exp (20 - s)) ≠ 0 by linarith [Real.exp_pos (20 - s)],
        show (1 + Real.exp 20) ≠ 0 by linarith [Real.exp_pos 20]]
    rw [hr, Real.log_mul h1mpS_pos.ne' hZ_pos.ne']
  have hpVec0 : pVec 0 = pStar := by simp [pVec]
  have hpVec1 : pVec 1 = 1 - pStar := by simp [pVec]
  have hkl_nonneg : ∀ (t u : ℝ), 0 ≤ t → 0 < u → t - u ≤ t * Real.log (t / u) := by
    intro t u ht hu
    by_cases ht0 : t = 0
    · simp [ht0]; linarith
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hu htp)
      have hneg : Real.log (u / t) = -Real.log (t / u) := by
        rw [Real.log_div hu.ne' htp.ne', Real.log_div htp.ne' hu.ne']; ring
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog htp.le
      have hsimp : t * (u / t - 1) = u - t := by field_simp [htp.ne']
      linarith [hmul, hsimp]
  have hp_sum : p 0 + p 1 = 1 := by have := hp.2; rwa [Fin.sum_univ_two] at this
  have h0 := hkl_nonneg (p 0) pStar (hp.1 0) hpS_pos
  have h1 := hkl_nonneg (p 1) (1 - pStar) (hp.1 1) h1mpS_pos
  have hrw_p := spiCE_ψ_eq_mul_log (p := p)
  have hrw_S := spiCE_ψ_eq_mul_log (p := pVec)
  rw [hpVec0, hpVec1] at hrw_S
  have hlog_div : ∀ (t u : ℝ), 0 < u → t * Real.log t - t * Real.log u = t * Real.log (t / u) := by
    intro t u hu
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.log_div ht hu.ne']; ring
  have hL : p 0 * s + spiCE_ψ p =
      p 0 * Real.log (p 0 / pStar) + p 1 * Real.log (p 1 / (1 - pStar)) -
        Real.log ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) := by
    rw [hrw_p, hlog0, hlog1]
    have d0 := hlog_div (p 0) pStar hpS_pos
    have d1 := hlog_div (p 1) (1 - pStar) h1mpS_pos
    linear_combination d0 + d1 - Real.log ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) * hp_sum
  have hR : pStar * s + spiCE_ψ pVec =
      -Real.log ((1 + Real.exp (20 - s)) / (1 + Real.exp 20)) := by
    rw [hrw_S, hlog0, hlog1]
    ring
  rw [hpVec0]
  linarith [hL, hR, h0, h1, hp_sum]

noncomputable def spiCE_seq : ℕ → Fin 1 → Fin 2 → ℝ
  | 0, _, a => if a = 0 then 0 else 1
  | k + 1, _, a => if a = 0 then spiCE_nextP (spiCE_seq k 0 0) else 1 - spiCE_nextP (spiCE_seq k 0 0)

theorem refute_claim_4 : ¬ claim_4 := by
  intro ⟨_, _, hconv⟩
  have hfeas : ∀ k : ℕ, IsFeasible spiCE (spiCE_seq k) := by
    intro k
    have hpol : IsPolicy (spiCE_seq k) := by
      cases k with
      | zero =>
        refine ⟨fun _ a => by fin_cases a <;> simp [spiCE_seq], fun _ => ?_⟩
        rw [Fin.sum_univ_two]; simp [spiCE_seq]
      | succ k =>
        have he := Real.exp_pos (spiCE_slope (spiCE_seq k 0 0) - 20)
        have hpos : 0 < spiCE_nextP (spiCE_seq k 0 0) := div_pos zero_lt_one (by linarith)
        have hlt1 : spiCE_nextP (spiCE_seq k 0 0) < 1 := by
          unfold spiCE_nextP; rw [div_lt_one (by linarith)]; linarith
        refine ⟨fun _ a => by fin_cases a <;> simp [spiCE_seq] <;> linarith, fun _ => ?_⟩
        rw [Fin.sum_univ_two]; simp [spiCE_seq]
    refine ⟨hpol, ?_⟩
    simp [constrVal, spiCE, Matrix.mulVec, dotProduct]
  have hstep : ∀ k : ℕ, IsRegSPIStep spiCE spiCE_r spiCE_ψ
      (spiCE_seq k) (spiCE_seq (k + 1)) (lyapEps spiCE (spiCE_seq k) 0) 0 := by
    intro k
    have hpolk := (hfeas k).1
    have hε0 : IsRegLPSol spiCE spiCE_r (spiCE_seq k) 0 := by
      have hD0 : constrVal spiCE (spiCE_seq k) (some 0) = 0 := by
        simp [constrVal, spiCE, Matrix.mulVec, dotProduct]
      refine ⟨⟨fun _ => le_rfl, ?_⟩, fun ε' hε' => ?_⟩
      · change Matrix.mulVec (matResolvent (policyMat spiCE.P (spiCE_seq k))) 0 0 ≤
          0 - constrVal spiCE (spiCE_seq k) (some 0)
        rw [hD0]; simp [Matrix.mulVec, dotProduct]
      · have hle : Matrix.mulVec (matResolvent (policyMat spiCE.P (spiCE_seq k))) ε' 0 ≤ 0 := by
          have h2 : Matrix.mulVec (matResolvent (policyMat spiCE.P (spiCE_seq k))) ε' 0 ≤
              0 - constrVal spiCE (spiCE_seq k) (some 0) := hε'.2
          rw [hD0] at h2; linarith
        have hdiag := matResolvent_diag_ge_one (policyMat_nonneg spiCE hpolk)
          (spiCE.hTransient (spiCE_seq k) hpolk) 0
        have hmul : matResolvent (policyMat spiCE.P (spiCE_seq k)) 0 0 * ε' 0 ≤ 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hle
        have hε'0 : ε' 0 = 0 := le_antisymm (by nlinarith [hε'.1 0, hdiag, hmul]) (hε'.1 0)
        have hε'eq : ε' = 0 := funext fun x => by rw [Fin.eq_zero x]; exact hε'0
        rw [hε'eq]
    have hFL_eq : FL spiCE (lyapEps spiCE (spiCE_seq k) 0) 0 = { p | IsActionDist p } := by
      ext p
      simp only [FL, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      have hL0 : lyapEps spiCE (spiCE_seq k) 0 = fun _ => 0 := funext fun x => by
        cases x with
        | none => rfl
        | some z => simp [lyapEps, spiCE, Matrix.mulVec, dotProduct]
      rw [hL0]
      simp [bellmanStep, spiCE]
    refine ⟨hε0, rfl, fun x => ?_⟩
    have hx0 : x = 0 := Fin.eq_zero x
    subst hx0
    have hmin := spiCE_nextP_isMin hpolk
    have hp_eq : spiCE_seq (k + 1) 0 =
        fun a : Fin 2 => if a = 0 then spiCE_nextP (spiCE_seq k 0 0) else
          1 - spiCE_nextP (spiCE_seq k 0 0) := by
      ext a; rfl
    rw [hFL_eq, hp_eq]
    exact hmin
  obtain ⟨πStar, hlim⟩ := hconv 1 2 spiCE spiCE_r spiCE_ψ spiCE_seq
    (fun k => lyapEps spiCE (spiCE_seq k) 0) (fun _ => 0)
    spiCE_r_strictConcave spiCE_ψ_strictConvex (hfeas 0) hstep
  have hosc : ∀ k : ℕ,
      (Even k → spiCE_seq k 0 0 < 1 / 10) ∧ (Odd k → 9 / 10 < spiCE_seq k 0 0) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ => by norm_num [spiCE_seq], fun h => by simp at h⟩
    | succ k ih =>
      have hk_nn : 0 ≤ spiCE_seq k 0 0 := (hfeas k).1.1 0 0
      have hk_le1 : spiCE_seq k 0 0 ≤ 1 := by
        have := Finset.single_le_sum (fun a _ => (hfeas k).1.1 0 a) (Finset.mem_univ (0 : Fin 2))
        linarith [(hfeas k).1.2 0]
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hok : Odd k := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
        have hgt := ih.2 hok
        have hs_gt : 52 < spiCE_slope (spiCE_seq k 0 0) := by
          unfold spiCE_slope
          rw [lt_div_iff₀ (by linarith)]
          linarith
        have hexp_gt : 9 < Real.exp (spiCE_slope (spiCE_seq k 0 0) - 20) := by
          have := Real.add_one_le_exp (spiCE_slope (spiCE_seq k 0 0) - 20)
          linarith
        change 1 / (1 + Real.exp (spiCE_slope (spiCE_seq k 0 0) - 20)) < 1 / 10
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      · have hek : Even k := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
        have hlt := ih.1 hek
        have hs_lt : spiCE_slope (spiCE_seq k 0 0) < 12 := by
          unfold spiCE_slope
          rw [div_lt_iff₀ (by linarith)]
          linarith
        have hexp_lt : Real.exp (spiCE_slope (spiCE_seq k 0 0) - 20) < 1 / 9 := by
          have h1 : 9 < Real.exp 8 := by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
          have h2 : Real.exp (spiCE_slope (spiCE_seq k 0 0) - 20) < Real.exp (-8) :=
            Real.exp_lt_exp.mpr (by linarith)
          rw [Real.exp_neg] at h2
          calc Real.exp (spiCE_slope (spiCE_seq k 0 0) - 20)
              < (Real.exp 8)⁻¹ := h2
            _ < (9 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h1
            _ = 1 / 9 := by norm_num
        change 9 / 10 < 1 / (1 + Real.exp (spiCE_slope (spiCE_seq k 0 0) - 20))
        rw [div_lt_div_iff₀ (by norm_num) (by linarith [Real.exp_pos (spiCE_slope (spiCE_seq k 0 0) - 20)])]
        linarith
  have hlim0 := hlim 0 0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 (1 / 4) (by norm_num)
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  rw [Real.dist_eq] at h1 h2
  have hev := (hosc (2 * N)).1 ⟨N, by omega⟩
  have hod := (hosc (2 * N + 1)).2 ⟨N, by omega⟩
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  linarith

-- =========================================================================
-- Claim 5: Proposition 2 (prop:properties_safe_VI)
-- =========================================================================

/-- Algorithm 2 (Safe Value Iteration, SVI) transition relation. -/
def IsSVISeq {m n : ℕ} (M : CMDP m n)
    (π_init : Fin m → Fin n → ℝ)
    (Q_seq : ℕ → Fin m → Fin n → ℝ)
    (V_seq : ℕ → Fin m → ℝ)
    (π_seq : ℕ → Fin m → Fin n → ℝ)
    (L_seq : ℕ → Option (Fin m) → ℝ)
    (ε_seq : ℕ → Fin m → ℝ) : Prop :=
  IsFeasible M π_init ∧
  ε_seq 0 = 0 ∧
  L_seq 0 = lyapEps M π_init (ε_seq 0) ∧
  (∀ k : ℕ,
    (∀ x : Fin m,
      π_seq k x ∈ FL M (L_seq k) x ∧
      IsMinOn (fun p => ∑ a, p a * Q_seq k x a) (FL M (L_seq k) x) (π_seq k x) ∧
      V_seq k x = ∑ a, π_seq k x a * Q_seq k x a) ∧
    (∀ (x : Fin m) (a : Fin n),
      Q_seq (k + 1) x a = M.c x a + ∑ x', M.P x a x' * V_seq k x') ∧
    IsLPSol M (π_seq k) (ε_seq (k + 1)) ∧
    L_seq (k + 1) = lyapEps M (π_seq k) (ε_seq (k + 1)))

/-- Proposition 2 (prop:properties_safe_VI): Consistent feasibility and asymptotic convergence
    of value and Q-function iterates in Safe Value Iteration (Algorithm 2). -/
def claim_5 : Prop :=
  ∀ (m n : ℕ) (M : CMDP m n) (π_init : Fin m → Fin n → ℝ)
      (Q_seq : ℕ → Fin m → Fin n → ℝ) (V_seq : ℕ → Fin m → ℝ)
      (π_seq : ℕ → Fin m → Fin n → ℝ) (L_seq : ℕ → Option (Fin m) → ℝ)
      (ε_seq : ℕ → Fin m → ℝ),
    IsSVISeq M π_init Q_seq V_seq π_seq L_seq ε_seq →
    (∀ k : ℕ, IsFeasible M (π_seq k)) ∧
    (∃ (VStar : Fin m → ℝ) (QStar : Fin m → Fin n → ℝ),
      (∀ x : Fin m, Filter.Tendsto (fun k : ℕ => V_seq k x) Filter.atTop (nhds (VStar x))) ∧
      (∀ (x : Fin m) (a : Fin n),
        Filter.Tendsto (fun k : ℕ => Q_seq k x a) Filter.atTop (nhds (QStar x a))))

theorem prove_claim_5 : claim_5 := by
  intro m n M π_init Q_seq V_seq π_seq L_seq ε_seq hSVI
  rcases hSVI with ⟨hinit, hε0, hL0, hstep⟩
  -- Part (i): Consistent Feasibility by induction
  have hfeas : ∀ k : ℕ, IsFeasible M (π_seq k) := by
    intro k
    induction k with
    | zero =>
      have hInL0 : InLyapSet M π_init (L_seq 0) := by
        rw [hL0, hε0]
        exact lyapEps_mem_inLyapSet_of_LPFeas M hinit ⟨fun _ => le_rfl, by
          simp only [Matrix.mulVec_zero, Pi.zero_apply]; linarith [hinit.2]⟩
      have hpol0 : IsPolicy (π_seq 0) :=
        ⟨fun x a => ((hstep 0).1 x).1.1.1 a, fun x => ((hstep 0).1 x).1.1.2⟩
      refine ⟨hpol0, le_trans ?_ hInL0.2.2.2⟩
      exact constrVal_le_of_lyap_ineq M hpol0 (fun x => ((hstep 0).1 x).1.2) M.x0
    | succ k ih =>
      have hεk1 := (hstep k).2.2.1
      have hLk1 := (hstep k).2.2.2
      have hInLk1 : InLyapSet M (π_seq k) (L_seq (k + 1)) := by
        rw [hLk1]
        exact lyapEps_mem_inLyapSet_of_LPFeas M ih hεk1.1
      have hpolk1 : IsPolicy (π_seq (k + 1)) :=
        ⟨fun x a => ((hstep (k + 1)).1 x).1.1.1 a, fun x => ((hstep (k + 1)).1 x).1.1.2⟩
      refine ⟨hpolk1, le_trans ?_ hInLk1.2.2.2⟩
      exact constrVal_le_of_lyap_ineq M hpolk1 (fun x => ((hstep (k + 1)).1 x).1.2) M.x0
  -- Part (ii): Unconditional convergence of `V_seq` and `Q_seq`
  refine ⟨hfeas, ?_⟩
  obtain ⟨ρ, γ, hρ_pos, hγ_pos, hγ_lt1, hcontr⟩ := exists_uniform_weight_vector M
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨M.x0, Finset.mem_univ M.x0⟩
  -- Lower bound `B ≤ V_seq k x` for all `k, x`
  let B : ℝ := min 0 (Finset.univ.inf' hne fun x : Fin m =>
    Finset.univ.inf' ⟨⟨0, M.hn⟩, Finset.mem_univ _⟩ fun a : Fin n => Q_seq 0 x a)
  have hB_le0 : B ≤ 0 := min_le_left _ _
  have hB_le_Q0 : ∀ x a, B ≤ Q_seq 0 x a := fun x a =>
    le_trans (min_le_right _ _)
      (le_trans (Finset.inf'_le _ (Finset.mem_univ x)) (Finset.inf'_le _ (Finset.mem_univ a)))
  have hV_ge_B : ∀ (k : ℕ) (x : Fin m), B ≤ V_seq k x := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [((hstep 0).1 x).2.2]
      calc B = (∑ a, π_seq 0 x a) * B := by rw [((hstep 0).1 x).1.1.2, one_mul]
        _ = ∑ a, π_seq 0 x a * B := Finset.sum_mul _ _ _
        _ ≤ ∑ a, π_seq 0 x a * Q_seq 0 x a :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hB_le_Q0 x a) (((hstep 0).1 x).1.1.1 a)
    | succ k ih =>
      intro x
      have hQ_ge_B : ∀ a : Fin n, B ≤ Q_seq (k + 1) x a := fun a => by
        rw [(hstep k).2.1 x a]
        have hsum_ge : B ≤ ∑ x', M.P x a x' * V_seq k x' := by
          calc B = 1 * B := (one_mul B).symm
            _ ≤ (∑ x', M.P x a x') * B := mul_le_mul_of_nonpos_right (M.hP_sum_le x a) hB_le0
            _ = ∑ x', M.P x a x' * B := Finset.sum_mul _ _ _
            _ ≤ ∑ x', M.P x a x' * V_seq k x' :=
              Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left (ih x') (M.hP_nonneg x a x')
        linarith [M.hc_nonneg x a, hsum_ge]
      rw [((hstep (k + 1)).1 x).2.2]
      calc B = (∑ a, π_seq (k + 1) x a) * B := by rw [((hstep (k + 1)).1 x).1.1.2, one_mul]
        _ = ∑ a, π_seq (k + 1) x a * B := Finset.sum_mul _ _ _
        _ ≤ ∑ a, π_seq (k + 1) x a * Q_seq (k + 1) x a :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hQ_ge_B a) (((hstep (k + 1)).1 x).1.1.1 a)
  -- Upper bound on positive increments: `V_{k+2} x - V_{k+1} x ≤ γ * M_k * ρ x`
  let posInc : ℕ → ℝ := fun k =>
    Finset.univ.sup' hne (fun x : Fin m => max 0 (V_seq (k + 1) x - V_seq k x) / ρ (some x))
  have hposInc_nn : ∀ k : ℕ, 0 ≤ posInc k := fun k =>
    le_trans (div_nonneg (le_max_left _ _) (hρ_pos (some M.x0)).le)
      (Finset.le_sup' (fun x : Fin m => max 0 (V_seq (k + 1) x - V_seq k x) / ρ (some x))
        (Finset.mem_univ M.x0))
  have hposInc_step : ∀ k : ℕ, posInc (k + 1) ≤ γ * posInc k := by
    intro k
    refine Finset.sup'_le _ _ fun x _ => ?_
    rw [div_le_iff₀ (hρ_pos (some x))]
    have hbound_x : V_seq (k + 2) x - V_seq (k + 1) x ≤ γ * posInc k * ρ (some x) := by
      have hmem_prev : π_seq (k + 1) x ∈ FL M (L_seq (k + 2)) x := by
        have hInL := lyapEps_mem_inLyapSet_of_LPFeas M (hfeas (k + 1)) (hstep (k + 1)).2.2.1.1
        rw [(hstep (k + 1)).2.2.2]
        exact ⟨⟨(hfeas (k + 1)).1.1 x, (hfeas (k + 1)).1.2 x⟩, hInL.2.2.1 x⟩
      have hV2_le : V_seq (k + 2) x ≤ ∑ a, π_seq (k + 1) x a * Q_seq (k + 2) x a := by
        rw [((hstep (k + 2)).1 x).2.2]
        exact ((hstep (k + 2)).1 x).2.1 hmem_prev
      have hV1_eq : V_seq (k + 1) x = ∑ a, π_seq (k + 1) x a * Q_seq (k + 1) x a :=
        ((hstep (k + 1)).1 x).2.2
      calc V_seq (k + 2) x - V_seq (k + 1) x
          ≤ ∑ a, π_seq (k + 1) x a * (Q_seq (k + 2) x a - Q_seq (k + 1) x a) := by
            have hsub : ∑ a, π_seq (k + 1) x a * Q_seq (k + 2) x a -
                ∑ a, π_seq (k + 1) x a * Q_seq (k + 1) x a =
                ∑ a, π_seq (k + 1) x a * (Q_seq (k + 2) x a - Q_seq (k + 1) x a) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ => by ring
            linarith [hV2_le, hV1_eq, hsub]
        _ = ∑ a, π_seq (k + 1) x a * ∑ x', M.P x a x' * (V_seq (k + 1) x' - V_seq k x') := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            rw [(hstep (k + 1)).2.1 x a, (hstep k).2.1 x a, add_sub_add_left_eq_sub,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x' _ => by ring
        _ ≤ ∑ a, π_seq (k + 1) x a * ∑ x', M.P x a x' * (posInc k * ρ (some x')) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left ?_ (M.hP_nonneg x a x')) ((hfeas (k + 1)).1.1 x a)
            have hle := Finset.le_sup'
              (fun y : Fin m => max 0 (V_seq (k + 1) y - V_seq k y) / ρ (some y))
              (Finset.mem_univ x')
            have hmul := (div_le_iff₀ (hρ_pos (some x'))).mp hle
            exact le_trans (le_max_right _ _) hmul
        _ = posInc k * ∑ a, π_seq (k + 1) x a * ∑ x', M.P x a x' * ρ (some x') := by
            calc ∑ a, π_seq (k + 1) x a * ∑ x', M.P x a x' * (posInc k * ρ (some x'))
                = ∑ a, posInc k * (π_seq (k + 1) x a * ∑ x', M.P x a x' * ρ (some x')) :=
                  Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun x' _ => by ring
              _ = posInc k * ∑ a, π_seq (k + 1) x a * ∑ x', M.P x a x' * ρ (some x') :=
                  (Finset.mul_sum _ _ _).symm
        _ ≤ posInc k * (γ * ρ (some x)) :=
            mul_le_mul_of_nonneg_left (hcontr x (π_seq (k + 1) x)
              ⟨(hfeas (k + 1)).1.1 x, (hfeas (k + 1)).1.2 x⟩) (hposInc_nn k)
        _ = γ * posInc k * ρ (some x) := by ring
    exact max_le (mul_nonneg (mul_nonneg hγ_pos.le (hposInc_nn k)) (hρ_pos (some x)).le) hbound_x
  have hposInc_geom : ∀ k : ℕ, posInc k ≤ γ ^ k * posInc 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc posInc (k + 1)
          ≤ γ * posInc k := hposInc_step k
        _ ≤ γ * (γ ^ k * posInc 0) := mul_le_mul_of_nonneg_left ih hγ_pos.le
        _ = γ ^ (k + 1) * posInc 0 := by ring
  -- Define antitone bounded-below auxiliary sequence `U k x = V k x + ρ (some x) * posInc 0 * γ^k / (1 - γ)`
  have h1mγ_pos : 0 < 1 - γ := by linarith
  let U : Fin m → ℕ → ℝ := fun x k =>
    V_seq k x + ρ (some x) * posInc 0 * γ ^ k / (1 - γ)
  have hU_anti : ∀ x : Fin m, Antitone (U x) := fun x =>
    antitone_nat_of_succ_le fun k => by
      have hinc : V_seq (k + 1) x - V_seq k x ≤ posInc k * ρ (some x) := by
        have hle := Finset.le_sup'
          (fun y : Fin m => max 0 (V_seq (k + 1) y - V_seq k y) / ρ (some y))
          (Finset.mem_univ x)
        exact le_trans (le_max_right _ _) ((div_le_iff₀ (hρ_pos (some x))).mp hle)
      have hgeom : posInc k * ρ (some x) ≤ ρ (some x) * posInc 0 * γ ^ k := by
        have := mul_le_mul_of_nonneg_right (hposInc_geom k) (hρ_pos (some x)).le
        linarith
      have hdiff : ρ (some x) * posInc 0 * γ ^ k / (1 - γ) -
          ρ (some x) * posInc 0 * γ ^ (k + 1) / (1 - γ) =
          ρ (some x) * posInc 0 * γ ^ k := by
        field_simp [h1mγ_pos.ne']
        ring
      dsimp [U]
      linarith [hinc, hgeom, hdiff]
  have hU_bdd : ∀ x : Fin m, BddBelow (Set.range (U x)) := fun x => by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hrem : 0 ≤ ρ (some x) * posInc 0 * γ ^ k / (1 - γ) :=
      div_nonneg (mul_nonneg (mul_nonneg (hρ_pos (some x)).le (hposInc_nn 0))
        (pow_nonneg hγ_pos.le k)) h1mγ_pos.le
    dsimp [U]; linarith [hV_ge_B k x, hrem]
  have hV_lim : ∀ x : Fin m, ∃ v : ℝ, Filter.Tendsto (fun k : ℕ => V_seq k x) Filter.atTop (nhds v) := by
    intro x
    refine ⟨⨅ k, U x k, ?_⟩
    have hU_tend := tendsto_atTop_ciInf (hU_anti x) (hU_bdd x)
    have hrem_tend : Filter.Tendsto
        (fun k : ℕ => ρ (some x) * posInc 0 * γ ^ k / (1 - γ)) Filter.atTop (nhds 0) := by
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ_lt1
      have := (hg.const_mul (ρ (some x) * posInc 0)).div_const (1 - γ)
      simpa using this
    have := hU_tend.sub hrem_tend
    simpa [U] using this
  choose VStar hVStar using hV_lim
  let QStar : Fin m → Fin n → ℝ := fun x a => M.c x a + ∑ x', M.P x a x' * VStar x'
  refine ⟨VStar, QStar, hVStar, fun x a => ?_⟩
  have hshift : Filter.Tendsto (fun k : ℕ => Q_seq (k + 1) x a) Filter.atTop (nhds (QStar x a)) := by
    have heq : (fun k : ℕ => Q_seq (k + 1) x a) =
        fun k => M.c x a + ∑ x', M.P x a x' * V_seq k x' := by
      ext k; exact (hstep k).2.1 x a
    rw [heq]
    have hsum_tend : ∀ (s : Finset (Fin m)),
        Filter.Tendsto (fun k : ℕ => ∑ x' ∈ s, M.P x a x' * V_seq k x') Filter.atTop
          (nhds (∑ x' ∈ s, M.P x a x' * VStar x')) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have h1 : (fun k : ℕ => ∑ x' ∈ insert i s, M.P x a x' * V_seq k x') =
            fun k => M.P x a i * V_seq k i + ∑ x' ∈ s, M.P x a x' * V_seq k x' := by
          ext k; exact Finset.sum_insert hi
        rw [h1, Finset.sum_insert hi]
        exact ((hVStar i).const_mul (M.P x a i)).add ih
    exact tendsto_const_nhds.add (hsum_tend Finset.univ)
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

end Audit.A8335
