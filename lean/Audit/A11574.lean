import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11574

open Finset BigOperators

/-- Real l^p-norm (sum_j |x_j|^p)^(1/p) on Fin n -> R (Section 1, L128). -/
noncomputable def lpNorm {n : ℕ} (p : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, |x j| ^ p) ^ ((1 : ℝ) / (p : ℝ))

/-- Signed power used in the norm gradient and singular vector equations. -/
-- [REPAIR] TYPO_FIX: L277-278 omit absolute values. Use sgn(x)*|x|^m as required by
-- the gradient (L290-296) and the p=2 specialization (L363-367). L289's parity remark
-- also conflicts with the gradient and is not used as a premise.
noncomputable def phiPow (m : ℕ) (x : ℝ) : ℝ :=
  Real.sign x * |x| ^ m

/-- Multilinear functional A(x_1, ..., x_k) = sum_{j_1,...,j_k} A_{j_1...j_k} x_1(j_1)...x_k(j_k) (L203). -/
def tensorEval {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (x : ∀ i : Fin k, Fin (d i) → ℝ) : ℝ :=
  ∑ idx : (∀ i : Fin k, Fin (d i)), A idx * ∏ i : Fin k, x i (idx i)

/-- Mode-i contraction A(x_1, ..., I_{d_i}, ..., x_k)_j (Section 2-3, L206/L326). -/
def modeContract {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (x : ∀ i : Fin k, Fin (d i) → ℝ)
    (i : Fin k) (j : Fin (d i)) : ℝ := by
  classical
  exact ∑ idx : (∀ r : Fin k, Fin (d r)),
    if idx i = j then A idx * ∏ r ∈ Finset.univ.erase i, x r (idx r) else 0

/-- An l^{p_1,...,p_k}-singular tuple (x_1, ..., x_k, sigma) of A (L326-L346). -/
def IsSingularPair {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (p : Fin k → ℕ)
    (x : ∀ i : Fin k, Fin (d i) → ℝ) (σ : ℝ) : Prop :=
  (∀ i : Fin k, lpNorm (p i) (x i) = 1) ∧
  (∀ (i : Fin k) (j : Fin (d i)), modeContract A x i j = σ * phiPow (p i - 1) (x i j))

/-- Induced multilinear functional norm ||A||_{p_1,...,p_k} (Section 2, L261-L267). -/
noncomputable def tensorNorm {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (p : Fin k → ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : (∀ i : Fin k, Fin (d i) → ℝ),
    (∀ i, x i ≠ 0) ∧ r = |tensorEval A x| / (∏ i : Fin k, lpNorm (p i) (x i))}

-- [REPAIR] IMPLICIT_GUARD: Requires 0 < k, forall i, 0 < d i (nonempty tensor modes) and forall i, 2 <= p i (integer p > 1 per L136/L148); fixes the L277 print typo sgn(x) x^p -> sgn(x) |x|^p in phiPow per L290-296/L366.
def claim_1 : Prop :=
  ∀ (k : ℕ), 0 < k →
  ∀ (d : Fin k → ℕ), (∀ i, 0 < d i) →
  ∀ (p : Fin k → ℕ), (∀ i, 2 ≤ p i) →
  ∀ (A : (∀ i : Fin k, Fin (d i)) → ℝ),
    IsGreatest {σ : ℝ | ∃ x, IsSingularPair A p x σ} (tensorNorm A p)

/-- Mode-1 contraction A(I_n, x, ..., x)_i of a cubical order-k tensor A in R^{n x ... x n} (L493). -/
def mode1Contract {k n : ℕ} (hk : 0 < k)
    (A : (Fin k → Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ idx : (Fin k → Fin n),
    if idx ⟨0, hk⟩ = i then A idx * ∏ r ∈ Finset.univ.erase ⟨0, hk⟩, x (idx r) else 0

/-- Mode-1 l^k-eigenpair (x, mu) of a cubical order-k tensor A (Section 5, L493-L503). -/
def IsMode1LkEigenpair {k n : ℕ} (hk : 0 < k)
    (A : (Fin k → Fin n) → ℝ) (x : Fin n → ℝ) (μ : ℝ) : Prop :=
  lpNorm k x = 1 ∧ ∀ i : Fin n, mode1Contract hk A x i = μ * phiPow (k - 1) (x i)

/-- Entrywise nonnegativity A >= 0 (Section 6, L549). -/
def TensorNonneg {k n : ℕ} (A : (Fin k → Fin n) → ℝ) : Prop :=
  ∀ idx : Fin k → Fin n, 0 ≤ A idx

/-- Reducibility by simultaneous permutation of the modes (L553-592). -/
-- [REPAIR] TYPO_FIX: L579 uses 1,...,n-m. The zero corner B_{10...0} in L587-592,
-- L676 and L742 uses first index m+1,...,n and all other indices 1,...,m.
def TensorReducible {k n : ℕ} (hk : 0 < k) (A : (Fin k → Fin n) → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (m : ℕ), 1 ≤ m ∧ m < n ∧
    ∀ idx : Fin k → Fin n,
      m ≤ (idx ⟨0, hk⟩).val →
      (∀ r : Fin k, r ≠ ⟨0, hk⟩ → (idx r).val < m) →
      A (fun r => σ (idx r)) = 0

/-- Irreducibility: not reducible (Section 6, L594). -/
def TensorIrreducible {k n : ℕ} (hk : 0 < k) (A : (Fin k → Fin n) → ℝ) : Prop :=
  ¬ TensorReducible hk A

-- [REPAIR] IMPLICIT_GUARD: k >= 2 is the standing integer p=k>1 (L136-148).
-- The unit sphere needs positive dimension. No extra n>=2 or nonzero premise
-- occurs in the definition at L553-595 or in the theorem at L597-613.
-- [REPAIR] TYPO_FIX: Use the intended corner and signed powers explained above
-- (L587-592, L290-296). Neither correction affects the one-dimensional example.
-- Vector uniqueness is on the nonnegative unit sphere (L616-618).
def claim_2 : Prop :=
  ∀ (k n : ℕ) (hk : 2 ≤ k), 0 < n →
  ∀ (A : (Fin k → Fin n) → ℝ),
    TensorNonneg A →
    TensorIrreducible (by omega : 0 < k) A →
    (∃ (μ : ℝ) (x : Fin n → ℝ),
      0 < μ ∧ (∀ i, 0 < x i) ∧ IsMode1LkEigenpair (by omega : 0 < k) A x μ) ∧
    (∀ (μ₁ μ₂ : ℝ) (x₁ x₂ : Fin n → ℝ),
      (∀ i, 0 ≤ x₁ i) → (∀ i, 0 ≤ x₂ i) →
      IsMode1LkEigenpair (by omega : 0 < k) A x₁ μ₁ →
      IsMode1LkEigenpair (by omega : 0 < k) A x₂ μ₂ →
      x₁ = x₂)

/-! ### Helper lemmas for Proposition 1 (`claim_1`) -/

private lemma lpNorm_nonneg {n : ℕ} (p : ℕ) (x : Fin n → ℝ) : 0 ≤ lpNorm p x := by
  unfold lpNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) _) _

private lemma lpNorm_pow_eq {n : ℕ} {p : ℕ} (hp : 0 < p) (x : Fin n → ℝ) :
    (lpNorm p x) ^ p = ∑ j : Fin n, |x j| ^ p := by
  unfold lpNorm
  have hS : 0 ≤ ∑ j : Fin n, |x j| ^ p :=
    Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  rw [one_div_mul_cancel hp0, Real.rpow_one]

private lemma lpNorm_eq_one_iff {n : ℕ} {p : ℕ} (hp : 0 < p) (x : Fin n → ℝ) :
    lpNorm p x = 1 ↔ ∑ j : Fin n, |x j| ^ p = 1 := by
  constructor
  · intro h
    rw [← lpNorm_pow_eq hp x, h, one_pow]
  · intro h
    unfold lpNorm
    rw [h, Real.one_rpow]

private lemma lpNorm_pos_iff {n : ℕ} {p : ℕ} (hp : 0 < p) (x : Fin n → ℝ) :
    0 < lpNorm p x ↔ x ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    have : lpNorm p (0 : Fin n → ℝ) = 0 := by
      unfold lpNorm
      have hp0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp))
      simp [zero_pow (Nat.pos_iff_ne_zero.mp hp), Real.zero_rpow hp0]
    linarith
  · intro hx
    have hS : 0 < ∑ j : Fin n, |x j| ^ p := by
      have hex : ∃ j : Fin n, x j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.sum_pos' (fun j _ => pow_nonneg (abs_nonneg _) _)
        ⟨j₀, Finset.mem_univ _, pow_pos (abs_pos.mpr hj₀) _⟩
    unfold lpNorm
    exact Real.rpow_pos_of_pos hS _

private lemma lpNorm_smul {n : ℕ} {p : ℕ} (hp : 0 < p) (c : ℝ) (x : Fin n → ℝ) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  have h1 : lpNorm p (c • x) ^ p = (|c| * lpNorm p x) ^ p := by
    rw [lpNorm_pow_eq hp, mul_pow, lpNorm_pow_eq hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [abs_mul, mul_pow]
  have hnn1 : 0 ≤ lpNorm p (c • x) := lpNorm_nonneg p _
  have hnn2 : 0 ≤ |c| * lpNorm p x := mul_nonneg (abs_nonneg _) (lpNorm_nonneg p _)
  exact (pow_left_inj₀ hnn1 hnn2 (Nat.pos_iff_ne_zero.mp hp)).mp h1

private lemma lpNorm_neg {n : ℕ} {p : ℕ} (hp : 0 < p) (x : Fin n → ℝ) :
    lpNorm p (-x) = lpNorm p x := by
  have h := lpNorm_smul hp (-1) x
  simpa using h

private lemma abs_le_lpNorm {n : ℕ} {p : ℕ} (hp : 0 < p) (x : Fin n → ℝ) (j : Fin n) :
    |x j| ≤ lpNorm p x := by
  have h1 : |x j| ^ p ≤ lpNorm p x ^ p := by
    rw [lpNorm_pow_eq hp]
    exact Finset.single_le_sum (f := fun i => |x i| ^ p)
      (fun i _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)
  exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hp) (lpNorm_nonneg p x) h1

private lemma phiPow_mul_self {m : ℕ} (x : ℝ) :
    phiPow m x * x = |x| ^ (m + 1) := by
  unfold phiPow
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, pow_succ]
    ring
  · simp [Real.sign_zero, pow_succ]
  · rw [Real.sign_of_pos hx, abs_of_pos hx, pow_succ]
    ring

private lemma tensorEval_eq_sum_modeContract {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (x : ∀ i : Fin k, Fin (d i) → ℝ) (i : Fin k) :
    tensorEval A x = ∑ j : Fin (d i), modeContract A x i j * x i j := by
  classical
  unfold tensorEval modeContract
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (idx i)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [mul_assoc, ← Finset.mul_prod_erase Finset.univ (fun r => x r (idx r)) (Finset.mem_univ i)]
  ring

private lemma tensorEval_update_eq {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (x : ∀ i : Fin k, Fin (d i) → ℝ)
    (i : Fin k) (y : Fin (d i) → ℝ) :
    tensorEval A (Function.update x i y) = ∑ j : Fin (d i), modeContract A x i j * y j := by
  classical
  rw [tensorEval_eq_sum_modeContract A (Function.update x i y) i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  congr 1
  unfold modeContract
  refine Finset.sum_congr rfl fun idx _ => ?_
  split_ifs with h
  · congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  · rfl

private lemma tensorEval_scale_all {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) (c : Fin k → ℝ) (x : ∀ i : Fin k, Fin (d i) → ℝ) :
    tensorEval A (fun i => c i • x i) = (∏ i : Fin k, c i) * tensorEval A x := by
  unfold tensorEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  ring

private lemma continuous_lpNorm {n : ℕ} (p : ℕ) : Continuous (lpNorm (n := n) p) := by
  unfold lpNorm
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  exact continuous_finsetSum _ fun j _ => ((continuous_apply j).abs).pow p

private lemma continuous_tensorEval {k : ℕ} {d : Fin k → ℕ}
    (A : (∀ i : Fin k, Fin (d i)) → ℝ) :
    Continuous (fun x : (∀ i : Fin k, Fin (d i) → ℝ) => tensorEval A x) := by
  unfold tensorEval
  refine continuous_finsetSum Finset.univ fun idx _ => Continuous.mul continuous_const ?_
  exact continuous_finsetProd (f := fun i (x : ∀ r : Fin k, Fin (d r) → ℝ) => x i (idx i))
    Finset.univ fun i _ => (continuous_apply (idx i)).comp (continuous_apply i)

private lemma isCompact_unitSphere {n : ℕ} {p : ℕ} (hp : 0 < p) :
    IsCompact {x : Fin n → ℝ | lpNorm p x = 1} := by
  have hsub : {x : Fin n → ℝ | lpNorm p x = 1} ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    intro x hx j _
    have hle : |x j| ≤ 1 := by
      calc |x j| ≤ lpNorm p x := abs_le_lpNorm hp x j
        _ = 1 := hx
    exact abs_le.mp hle
  have hclosed : IsClosed {x : Fin n → ℝ | lpNorm p x = 1} :=
    isClosed_eq (continuous_lpNorm p) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma young_eq_iff {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : a * b = a ^ p / p + b ^ q / q) :
    a ^ p = b ^ q := by
  by_contra hne
  have hlt : a * b < a ^ p / p + b ^ q / q := by
    have hconj : p.HolderConjugate q :=
      ⟨by simpa [one_div] using hpq, by linarith, by linarith⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, Real.zero_rpow (by linarith : p ≠ 0), zero_div, zero_add] at heq hne ⊢
      have hb' : 0 < b := lt_of_le_of_ne hb (by
        intro h0; subst h0
        simp [Real.zero_rpow (by linarith : q ≠ 0)] at hne)
      exact div_pos (Real.rpow_pos_of_pos hb' q) (by linarith)
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [mul_zero, Real.zero_rpow (by linarith : q ≠ 0), zero_div, add_zero] at heq hne ⊢
        exact div_pos (Real.rpow_pos_of_pos ha' p) (by linarith)
      · have h1 : a ^ p ≠ b ^ q := hne
        have hpos_a : 0 < a ^ p := Real.rpow_pos_of_pos ha' p
        have hpos_b : 0 < b ^ q := Real.rpow_pos_of_pos hb' q
        have hp_pos : 0 < 1 / p := one_div_pos.mpr (by linarith)
        have hq_pos : 0 < 1 / q := one_div_pos.mpr (by linarith)
        have hconv := strictConvexOn_exp.2 (Set.mem_univ (Real.log (a ^ p)))
          (Set.mem_univ (Real.log (b ^ q)))
          (fun hlog => h1 ((Real.log_injOn_pos hpos_a hpos_b) hlog))
          hp_pos hq_pos hpq
        simp only [smul_eq_mul] at hconv
        rw [Real.exp_log hpos_a, Real.exp_log hpos_b] at hconv
        have hlhs : Real.exp (1 / p * Real.log (a ^ p) + 1 / q * Real.log (b ^ q)) = a * b := by
          rw [Real.exp_add, Real.log_rpow ha', Real.log_rpow hb']
          have hpa : 1 / p * (p * Real.log a) = Real.log a := by
            field_simp [show p ≠ 0 by linarith]
          have hqb : 1 / q * (q * Real.log b) = Real.log b := by
            field_simp [show q ≠ 0 by linarith]
          rw [hpa, hqb, Real.exp_log ha', Real.exp_log hb']
        rw [hlhs] at hconv
        have hrew : 1 / p * a ^ p + 1 / q * b ^ q = a ^ p / p + b ^ q / q := by ring
        linarith
  linarith

private lemma holder_maximizer_eq {n p : ℕ} (hp : 2 ≤ p)
    (v x : Fin n → ℝ) (M : ℝ) (hM : 0 < M)
    (hx : lpNorm p x = 1)
    (heq : ∑ j : Fin n, v j * x j = M)
    (hmax : ∀ y : Fin n → ℝ, lpNorm p y = 1 → ∑ j : Fin n, v j * y j ≤ M) :
    ∀ j : Fin n, v j = M * phiPow (p - 1) (x j) := by
  have hp_pos : 0 < p := by omega
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_sub_pos : 0 < (p : ℝ) - 1 := by linarith
  set q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq_gt1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div hp_sub_pos]
    linarith
  have hpq : 1 / (p : ℝ) + 1 / q = 1 := by
    dsimp [q]
    field_simp [show (p : ℝ) ≠ 0 by linarith, hp_sub_pos.ne']
    ring
  have hq_sub : q - 1 = 1 / ((p : ℝ) - 1) := by
    dsimp [q]
    field_simp [hp_sub_pos.ne']
    ring
  have hqp : (q - 1) * (p : ℝ) = q := by
    rw [hq_sub]
    dsimp [q]
    field_simp [hp_sub_pos.ne']
  set S_q : ℝ := ∑ j : Fin n, |v j| ^ q
  have hSq_pos : 0 < S_q := by
    have hv_ne : ∃ j : Fin n, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ j : Fin n, v j * x j = 0 := by simp [hall]
      linarith
    obtain ⟨j₀, hj₀⟩ := hv_ne
    exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      ⟨j₀, Finset.mem_univ _, Real.rpow_pos_of_pos (abs_pos.mpr hj₀) _⟩
  set Nq : ℝ := S_q ^ (1 / q)
  have hNq_pos : 0 < Nq := Real.rpow_pos_of_pos hSq_pos _
  have hNq_pow : Nq ^ q = S_q := by
    dsimp [Nq]
    rw [← Real.rpow_mul hSq_pos.le, one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one]
  -- Construct test vector y attaining Nq
  let y : Fin n → ℝ := fun j => Real.sign (v j) * (|v j| / Nq) ^ (q - 1)
  have hy_norm : lpNorm p y = 1 := by
    rw [lpNorm_eq_one_iff hp_pos]
    have hterm : ∀ j : Fin n, |y j| ^ p = |v j| ^ q / S_q := by
      intro j
      dsimp [y]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hNq_pos.le) _)]
      rcases eq_or_ne (v j) 0 with hv0 | hv0
      · simp [hv0, Real.sign_zero, zero_pow (Nat.pos_iff_ne_zero.mp hp_pos),
          Real.zero_rpow (by linarith : q ≠ 0)]
      · have hsgn : |Real.sign (v j)| = 1 := by
          rcases lt_or_gt_of_ne hv0 with hlt | hgt
          · simp [Real.sign_of_neg hlt]
          · simp [Real.sign_of_pos hgt]
        rw [hsgn, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hNq_pos.le),
          hqp, Real.div_rpow (abs_nonneg _) hNq_pos.le, hNq_pow]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hSq_pos.ne'
  have hNq_le_M : Nq ≤ M := by
    have hdot : ∑ j : Fin n, v j * y j = Nq := by
      have hterm : ∀ j : Fin n, v j * y j = |v j| ^ q / Nq ^ (q - 1) := by
        intro j
        dsimp [y]
        rw [Real.div_rpow (abs_nonneg _) hNq_pos.le]
        rcases lt_trichotomy (v j) 0 with hlt | h0 | hgt
        · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
          have hmul : v j * (-1 * ((-v j) ^ (q - 1) / Nq ^ (q - 1))) =
              (-v j) * (-v j) ^ (q - 1) / Nq ^ (q - 1) := by ring
          rw [hmul, ← Real.rpow_one_add' (by linarith) (by linarith)]
          congr 2; ring
        · simp [h0, Real.sign_zero, Real.zero_rpow (by linarith : q ≠ 0)]
        · rw [Real.sign_of_pos hgt, abs_of_pos hgt]
          have hmul : v j * (1 * (v j ^ (q - 1) / Nq ^ (q - 1))) =
              v j * v j ^ (q - 1) / Nq ^ (q - 1) := by ring
          rw [hmul, ← Real.rpow_one_add' hgt.le (by linarith)]
          congr 2; ring
      simp_rw [hterm, ← Finset.sum_div]
      change S_q / Nq ^ (q - 1) = Nq
      rw [← hNq_pow, div_eq_iff (Real.rpow_pos_of_pos hNq_pos _).ne',
        mul_comm, ← Real.rpow_add_one hNq_pos.ne']
      congr 1; ring
    rw [← hdot]
    exact hmax y hy_norm
  -- Upper bound via Young's inequality
  have hconj : (p : ℝ).HolderConjugate q :=
    ⟨by simpa [one_div] using hpq, by linarith, by linarith⟩
  have hyoung_pt : ∀ j : Fin n,
      |x j| * (|v j| / Nq) ≤ |x j| ^ (p : ℝ) / (p : ℝ) + (|v j| / Nq) ^ q / q := fun j =>
    Real.young_inequality_of_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) hNq_pos.le) hconj
  have hsum_x : ∑ j : Fin n, |x j| ^ (p : ℝ) = 1 := by
    simp_rw [Real.rpow_natCast]
    exact (lpNorm_eq_one_iff hp_pos x).mp hx
  have hsum_v : ∑ j : Fin n, (|v j| / Nq) ^ q = 1 := by
    have : ∀ j : Fin n, (|v j| / Nq) ^ q = |v j| ^ q / S_q := fun j => by
      rw [Real.div_rpow (abs_nonneg _) hNq_pos.le, hNq_pow]
    simp_rw [this, ← Finset.sum_div]
    exact div_self hSq_pos.ne'
  have hchain_sum : ∑ j : Fin n, |x j| * (|v j| / Nq) ≤ 1 := by
    calc ∑ j : Fin n, |x j| * (|v j| / Nq)
        ≤ ∑ j : Fin n, (|x j| ^ (p : ℝ) / (p : ℝ) + (|v j| / Nq) ^ q / q) :=
          Finset.sum_le_sum fun j _ => hyoung_pt j
      _ = (∑ j : Fin n, |x j| ^ (p : ℝ)) / (p : ℝ) + (∑ j : Fin n, (|v j| / Nq) ^ q) / q := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 / (p : ℝ) + 1 / q := by rw [hsum_x, hsum_v]
      _ = 1 := hpq
  have hM_le_Nq : M ≤ Nq := by
    calc M = ∑ j : Fin n, v j * x j := heq.symm
      _ ≤ ∑ j : Fin n, |v j| * |x j| :=
          Finset.sum_le_sum fun j _ => by
            calc v j * x j ≤ |v j * x j| := le_abs_self _
              _ = |v j| * |x j| := abs_mul _ _
      _ = Nq * ∑ j : Fin n, |x j| * (|v j| / Nq) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hNq_pos.ne']
      _ ≤ Nq * 1 := mul_le_mul_of_nonneg_left hchain_sum hNq_pos.le
      _ = Nq := mul_one _
  have hNq_eq_M : Nq = M := le_antisymm hNq_le_M hM_le_Nq
  -- Force equality at every coordinate
  have hsum_abs_eq : ∑ j : Fin n, v j * x j = ∑ j : Fin n, |v j| * |x j| := by
    have h1 : ∑ j : Fin n, v j * x j ≤ ∑ j : Fin n, |v j| * |x j| :=
      Finset.sum_le_sum fun j _ => (le_abs_self _).trans_eq (abs_mul _ _)
    have h2 : ∑ j : Fin n, |v j| * |x j| ≤ M := by
      calc ∑ j : Fin n, |v j| * |x j|
          = Nq * ∑ j : Fin n, |x j| * (|v j| / Nq) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [hNq_pos.ne']
        _ ≤ Nq * 1 := mul_le_mul_of_nonneg_left hchain_sum hNq_pos.le
        _ = M := by rw [mul_one, hNq_eq_M]
    linarith
  have hsum_young_eq :
      ∑ j : Fin n, |x j| * (|v j| / Nq) =
        ∑ j : Fin n, (|x j| ^ (p : ℝ) / (p : ℝ) + (|v j| / Nq) ^ q / q) := by
    have h1 : ∑ j : Fin n, |x j| * (|v j| / Nq) = 1 := by
      have : Nq * ∑ j : Fin n, |x j| * (|v j| / Nq) = Nq := by
        calc Nq * ∑ j : Fin n, |x j| * (|v j| / Nq)
            = ∑ j : Fin n, |v j| * |x j| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              field_simp [hNq_pos.ne']
          _ = M := by linarith
          _ = Nq := hNq_eq_M.symm
      exact mul_left_cancel₀ hNq_pos.ne' (by linarith)
    have h2 : ∑ j : Fin n, (|x j| ^ (p : ℝ) / (p : ℝ) + (|v j| / Nq) ^ q / q) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum_x, hsum_v, hpq]
    linarith
  have hpt_abs : ∀ j : Fin n, v j * x j = |v j| * |x j| := fun j =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => (le_abs_self _).trans_eq (abs_mul _ _))).mp
      hsum_abs_eq j (Finset.mem_univ j)
  have hpt_young : ∀ j : Fin n,
      |x j| * (|v j| / Nq) = |x j| ^ (p : ℝ) / (p : ℝ) + (|v j| / Nq) ^ q / q := fun j =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hyoung_pt i)).mp
      hsum_young_eq j (Finset.mem_univ j)
  intro j
  have hpow_eq : |x j| ^ (p : ℝ) = (|v j| / Nq) ^ q :=
    young_eq_iff hp_gt1 hq_gt1 hpq (abs_nonneg _) (div_nonneg (abs_nonneg _) hNq_pos.le) (hpt_young j)
  have habs_v : |v j| = M * |x j| ^ (p - 1) := by
    have h1 : (|v j| / Nq) = |x j| ^ ((p : ℝ) / q) := by
      have hq0 : q ≠ 0 := by linarith
      calc |v j| / Nq
          = ((|v j| / Nq) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hNq_pos.le), mul_one_div_cancel hq0,
              Real.rpow_one]
        _ = (|x j| ^ (p : ℝ)) ^ (1 / q) := by rw [hpow_eq]
        _ = |x j| ^ ((p : ℝ) / q) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div]
    have hpq_div : (p : ℝ) / q = ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      dsimp [q]
      field_simp [show (p : ℝ) ≠ 0 by linarith, hp_sub_pos.ne']
    rw [hpq_div, Real.rpow_natCast, div_eq_iff hNq_pos.ne', hNq_eq_M] at h1
    linarith
  unfold phiPow
  rcases lt_trichotomy (x j) 0 with hxlt | hx0 | hxgt
  · rw [Real.sign_of_neg hxlt]
    have hvle : v j ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := hpt_abs j
      rw [abs_of_pos hpos, abs_of_neg hxlt] at this
      nlinarith
    rw [abs_of_nonpos hvle] at habs_v
    linarith
  · rw [hx0, Real.sign_zero, zero_mul, mul_zero]
    rw [hx0, abs_zero, zero_pow (by omega : p - 1 ≠ 0), mul_zero] at habs_v
    exact abs_eq_zero.mp habs_v
  · rw [Real.sign_of_pos hxgt]
    have hvge : 0 ≤ v j := by
      by_contra hneg
      push Not at hneg
      have := hpt_abs j
      rw [abs_of_neg hneg, abs_of_pos hxgt] at this
      nlinarith
    rw [abs_of_nonneg hvge] at habs_v
    linarith

theorem prove_claim_1 : claim_1 := by
  intro k hk d hd p hp A
  have hp_pos : ∀ i, 0 < p i := fun i => by have := hp i; omega
  let S : Set (∀ i : Fin k, Fin (d i) → ℝ) :=
    Set.pi Set.univ (fun i => {y : Fin (d i) → ℝ | lpNorm (p i) y = 1})
  have hS_compact : IsCompact S := isCompact_univ_pi fun i => isCompact_unitSphere (hp_pos i)
  let e0 : ∀ i : Fin k, Fin (d i) → ℝ := fun i j => if j = ⟨0, hd i⟩ then 1 else 0
  have he0_mem : e0 ∈ S := by
    intro i _
    change lpNorm (p i) (e0 i) = 1
    rw [lpNorm_eq_one_iff (hp_pos i)]
    have : ∑ j : Fin (d i), |e0 i j| ^ p i = |e0 i ⟨0, hd i⟩| ^ p i := by
      refine Finset.sum_eq_single (⟨0, hd i⟩ : Fin (d i)) ?_ ?_
      · intro j _ hj; simp [e0, hj, zero_pow (Nat.pos_iff_ne_zero.mp (hp_pos i))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [this]; simp [e0]
  have hS_nonempty : S.Nonempty := ⟨e0, he0_mem⟩
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty (continuous_tensorEval A).continuousOn
  set M : ℝ := tensorEval A xStar
  have hxStar_norm : ∀ i, lpNorm (p i) (xStar i) = 1 := fun i => hxStar_mem i (Set.mem_univ i)
  have hM_nonneg : 0 ≤ M := by
    let i0 : Fin k := ⟨0, hk⟩
    let y : ∀ i : Fin k, Fin (d i) → ℝ := Function.update xStar i0 (-xStar i0)
    have hy_mem : y ∈ S := by
      intro i _
      change lpNorm (p i) (y i) = 1
      by_cases hi : i = i0
      · rw [hi]; simp [y, lpNorm_neg (hp_pos i0), hxStar_norm i0]
      · simp [y, hi, hxStar_norm i]
    have hval : tensorEval A y = -M := by
      dsimp [y, M]
      rw [tensorEval_update_eq, tensorEval_eq_sum_modeContract A xStar i0]
      simp [Finset.sum_neg_distrib]
    have hle : tensorEval A y ≤ M := hxStar_max hy_mem
    linarith
  -- Show tensorNorm A p = M
  have hNorm_eq : tensorNorm A p = M := by
    unfold tensorNorm
    apply le_antisymm
    · apply csSup_le
      · refine ⟨|tensorEval A e0| / ∏ i, lpNorm (p i) (e0 i), e0, ?_, rfl⟩
        intro i
        exact (lpNorm_pos_iff (hp_pos i) (e0 i)).mp (by rw [he0_mem i (Set.mem_univ i)]; norm_num)
      · rintro r ⟨y, hy_ne, rfl⟩
        let c : Fin k → ℝ := fun i => (lpNorm (p i) (y i))⁻¹
        let u : ∀ i : Fin k, Fin (d i) → ℝ := fun i => c i • y i
        have hpos_i : ∀ i, 0 < lpNorm (p i) (y i) := fun i => (lpNorm_pos_iff (hp_pos i) (y i)).mpr (hy_ne i)
        have hu_mem : u ∈ S := by
          intro i _
          dsimp [u, c]
          rw [lpNorm_smul (hp_pos i), abs_of_pos (inv_pos.mpr (hpos_i i)),
            inv_mul_cancel₀ (hpos_i i).ne']
        have heval_u : |tensorEval A u| = |tensorEval A y| / ∏ i, lpNorm (p i) (y i) := by
          dsimp [u]
          rw [tensorEval_scale_all, abs_mul]
          have hc_prod : |∏ i : Fin k, c i| = (∏ i : Fin k, lpNorm (p i) (y i))⁻¹ := by
            rw [abs_of_pos (Finset.prod_pos fun i _ => inv_pos.mpr (hpos_i i)), Finset.prod_inv_distrib]
          rw [hc_prod, div_eq_inv_mul]
        rw [← heval_u]
        rcases le_or_gt 0 (tensorEval A u) with h0 | h0
        · rw [abs_of_nonneg h0]
          exact hxStar_max hu_mem
        · let i0 : Fin k := ⟨0, hk⟩
          let u' : ∀ i : Fin k, Fin (d i) → ℝ := Function.update u i0 (-u i0)
          have hu'_mem : u' ∈ S := by
            intro i _
            change lpNorm (p i) (u' i) = 1
            by_cases hi : i = i0
            · rw [hi]; simp only [u', Function.update_self, lpNorm_neg (hp_pos i0)]
              exact hu_mem i0 (Set.mem_univ i0)
            · simp only [u', Function.update_of_ne hi]
              exact hu_mem i (Set.mem_univ i)
          have hu'_eval : tensorEval A u' = -tensorEval A u := by
            dsimp [u']
            rw [tensorEval_update_eq, tensorEval_eq_sum_modeContract A u i0]
            simp [Finset.sum_neg_distrib]
          rw [abs_of_neg h0, ← hu'_eval]
          exact hxStar_max hu'_mem
    · apply le_csSup
      · refine ⟨M, ?_⟩
        rintro r ⟨y, hy_ne, rfl⟩
        let c : Fin k → ℝ := fun i => (lpNorm (p i) (y i))⁻¹
        let u : ∀ i : Fin k, Fin (d i) → ℝ := fun i => c i • y i
        have hpos_i : ∀ i, 0 < lpNorm (p i) (y i) := fun i => (lpNorm_pos_iff (hp_pos i) (y i)).mpr (hy_ne i)
        have hu_mem : u ∈ S := by
          intro i _
          dsimp [u, c]
          rw [lpNorm_smul (hp_pos i), abs_of_pos (inv_pos.mpr (hpos_i i)),
            inv_mul_cancel₀ (hpos_i i).ne']
        have heval_u : |tensorEval A u| = |tensorEval A y| / ∏ i, lpNorm (p i) (y i) := by
          dsimp [u]
          rw [tensorEval_scale_all, abs_mul]
          have hc_prod : |∏ i : Fin k, c i| = (∏ i : Fin k, lpNorm (p i) (y i))⁻¹ := by
            rw [abs_of_pos (Finset.prod_pos fun i _ => inv_pos.mpr (hpos_i i)), Finset.prod_inv_distrib]
          rw [hc_prod, div_eq_inv_mul]
        rw [← heval_u]
        rcases le_or_gt 0 (tensorEval A u) with h0 | h0
        · rw [abs_of_nonneg h0]; exact hxStar_max hu_mem
        · let i0 : Fin k := ⟨0, hk⟩
          let u' : ∀ i : Fin k, Fin (d i) → ℝ := Function.update u i0 (-u i0)
          have hu'_mem : u' ∈ S := by
            intro i _
            change lpNorm (p i) (u' i) = 1
            by_cases hi : i = i0
            · rw [hi]; simp only [u', Function.update_self, lpNorm_neg (hp_pos i0)]
              exact hu_mem i0 (Set.mem_univ i0)
            · simp only [u', Function.update_of_ne hi]
              exact hu_mem i (Set.mem_univ i)
          have hu'_eval : tensorEval A u' = -tensorEval A u := by
            dsimp [u']
            rw [tensorEval_update_eq, tensorEval_eq_sum_modeContract A u i0]
            simp [Finset.sum_neg_distrib]
          rw [abs_of_neg h0, ← hu'_eval]; exact hxStar_max hu'_mem
      · refine ⟨xStar, fun i => (lpNorm_pos_iff (hp_pos i) (xStar i)).mp (by rw [hxStar_norm i]; norm_num), ?_⟩
        simp [M, hxStar_norm, abs_of_nonneg hM_nonneg]
  rw [hNorm_eq]
  constructor
  · -- Attainment: xStar is a singular tuple with singular value M
    refine ⟨xStar, hxStar_norm, ?_⟩
    intro i
    have hdot_eq : ∑ j : Fin (d i), modeContract A xStar i j * xStar i j = M := by
      rw [← tensorEval_eq_sum_modeContract A xStar i]
    have hdot_max : ∀ y : Fin (d i) → ℝ, lpNorm (p i) y = 1 →
        ∑ j : Fin (d i), modeContract A xStar i j * y j ≤ M := by
      intro y hy
      rw [← tensorEval_update_eq A xStar i y]
      apply hxStar_max
      intro r _
      by_cases hr : r = i
      · subst hr; simpa using hy
      · simp [hr, hxStar_norm r]
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
    · intro j
      rw [← hM0, zero_mul]
      let ej : Fin (d i) → ℝ := fun r => if r = j then 1 else 0
      have hej_norm : lpNorm (p i) ej = 1 := by
        rw [lpNorm_eq_one_iff (hp_pos i)]
        have : ∑ r : Fin (d i), |ej r| ^ p i = |ej j| ^ p i := by
          refine Finset.sum_eq_single j ?_ ?_
          · intro r _ hr; simp [ej, hr, zero_pow (Nat.pos_iff_ne_zero.mp (hp_pos i))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [this]; simp [ej]
      have h1 : modeContract A xStar i j ≤ 0 := by
        have := hdot_max ej hej_norm
        have hsum : ∑ r : Fin (d i), modeContract A xStar i r * ej r = modeContract A xStar i j := by
          rw [Finset.sum_eq_single j]
          · simp [ej]
          · intro r _ hr; simp [ej, hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith
      have h2 : -modeContract A xStar i j ≤ 0 := by
        have := hdot_max (-ej) (by rw [lpNorm_neg (hp_pos i)]; exact hej_norm)
        have hsum : ∑ r : Fin (d i), modeContract A xStar i r * (-ej) r = -modeContract A xStar i j := by
          rw [Finset.sum_eq_single j]
          · simp [ej]
          · intro r _ hr; simp [ej, hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith
      linarith
    · exact holder_maximizer_eq (hp i) (modeContract A xStar i) (xStar i) M hMpos
        (hxStar_norm i) hdot_eq hdot_max
  · -- Upper bound: every singular value sigma <= M
    rintro σ ⟨x, hx_norm, hx_eq⟩
    let i0 : Fin k := ⟨0, hk⟩
    have hval : tensorEval A x = σ := by
      rw [tensorEval_eq_sum_modeContract A x i0]
      have hterm : ∀ j : Fin (d i0), modeContract A x i0 j * x i0 j = σ * |x i0 j| ^ p i0 := by
        intro j
        rw [hx_eq i0 j, mul_assoc, phiPow_mul_self]
        have : p i0 - 1 + 1 = p i0 := by have := hp i0; omega
        rw [this]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [(lpNorm_eq_one_iff (hp_pos i0) (x i0)).mp (hx_norm i0), mul_one]
    rw [← hval]
    exact hxStar_max (fun i _ => hx_norm i)

/-! ### Helper lemmas for Theorem 1 (`claim_2`, Multilinear Perron-Frobenius) -/

private lemma phiPow_of_nonneg {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    phiPow m x = x ^ m := by
  unfold phiPow
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.sign_zero, zero_pow (Nat.pos_iff_ne_zero.mp hm)]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

/-- The unit sphere in the nonnegative orthant has the point x=1.
At order 3 in dimension 1 no proper block split exists, and the zero
tensor has contraction 0. The eigen-equation would give 0 = μ x₀²
with both factors on the right positive. -/
theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let A : (Fin 3 → Fin 1) → ℝ := fun _ => 0
  have hnn : TensorNonneg A := fun _ => le_rfl
  have hirr : TensorIrreducible (by decide : 0 < 3) A := by
    rintro ⟨σ, m, hm, hlt, _⟩
    omega
  obtain ⟨μ, x, hμ, hx, _, he⟩ := (h 3 1 (by decide) (by decide) A hnn hirr).1
  have hz : mode1Contract (by decide : 0 < 3) A x 0 = 0 := by
    simp [mode1Contract, A]
  have he0 := he 0
  rw [hz, phiPow_of_nonneg (by decide) (hx 0).le] at he0
  exact (mul_pos hμ (pow_pos (hx 0) _)).ne he0

end Audit.A11574
