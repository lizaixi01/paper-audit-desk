import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11536

open BigOperators Matrix

/-- Discrete Fourier kernel e^{2pi i omega (t - s) / N} on ZMod N. -/
noncomputable def fourierKernel (N : ℕ) [NeZero N] (ω t s : ZMod N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω.val : ℂ) *
    ((t.val : ℂ) - (s.val : ℂ)) / (N : ℂ))

/-- The operator H : l^2(T) -> l^2(Z_N) defined in eq. (2.4) (T-def, L1033). -/
noncomputable def H_op (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (v : T → ℂ) (t : ZMod N) : ℂ :=
  -∑ ω ∈ Ω, ∑ t' : T, if t'.val = t then 0 else fourierKernel N ω t t'.val * v t'

/-- The |T| x |T| matrix H_0 = iota^* H restricted to T (L1131, eq. (2.4) / (4.1)). -/
noncomputable def H0_mat (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) : Matrix T T ℂ :=
  fun t s => if t = s then 0 else -∑ ω ∈ Ω, fourierKernel N ω t.val s.val

/-- Expectation under the i.i.d. Bernoulli(tau) random frequency model (eqs. (1.7)-(1.8), L501-L511). -/
noncomputable def E_bernoulli (N : ℕ) [NeZero N] (τ : ℝ)
    (F : Finset (ZMod N) → ℂ) : ℂ :=
  ∑ Ω : Finset (ZMod N),
    ((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) * F Ω

/-- c_tau := e log((1 - tau) / tau) from Theorem 3.1 (L1132). -/
noncomputable def c_tau (τ : ℝ) : ℝ :=
  Real.exp 1 * Real.log ((1 - τ) / τ)

/-- Golden ratio phi := (1 + sqrt 5) / 2 from Theorem 3.1 / eq. (3.2) (L1149). -/
noncomputable def phi : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- a_n = (2n - 1)^{2n} c_tau^{-(2n - 1)} N |T|^{2n} from Theorem 3.1 (L1134). -/
noncomputable def a_n (N T_card n : ℕ) (τ : ℝ) : ℝ :=
  ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n) / c_tau τ ^ (2 * n - 1) *
    (N : ℝ) * (T_card : ℝ) ^ (2 * n)

/-- b_n = ((2n)! / (n! 2^n)) (tau / (1 - tau))^n N^n |T|^{n + 1} from Theorem 3.1 (L1134-L1136). -/
noncomputable def b_n (N T_card n : ℕ) (τ : ℝ) : ℝ :=
  ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n) *
    (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T_card : ℝ) ^ (n + 1)

/-- gamma^2 = 2 phi^2 / (1 - tau) from eq. (3.2) (L1155). -/
noncomputable def gamma_sq (τ : ℝ) : ℝ :=
  2 * phi ^ 2 / (1 - τ)

/-- Condition (3.3) (eq:n-small, L1160-L1163): a_n <= 2^{n+1} e^{-n} n^n (tau/(1-tau))^n N^n |T|^n. -/
def eq_n_small (N T_card n : ℕ) (τ : ℝ) : Prop :=
  a_n N T_card n τ ≤
    (2 : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n *
      (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T_card : ℝ) ^ n

/-- Support supp(f) = {t in Z_N : f(t) != 0} of a discrete signal f : Z_N -> C. -/
noncomputable def supp {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter (fun t => f t ≠ 0)

/-- Sign vector sgn(f)(t) := f(t) / |f(t)| for t in supp(f) and 0 otherwise (Lemma 2.1, L904-L906). -/
noncomputable def sgnVec {N : ℕ} (f : ZMod N → ℂ) (t : ZMod N) : ℂ := by
  classical
  exact if f t = 0 then 0 else f t / (‖f t‖ : ℂ)

/-- Iterated operator X_m = (H iota^*)^m sgn(f) (Section 3.3, L1365). -/
noncomputable def X_iter (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : ℕ → ZMod N → ℂ
  | 0 => sgnVec f
  | m + 1 => H_op N T Ω (fun t => X_iter N T Ω f m t.val)

-- [REPAIR] IMPLICIT_GUARD: Restricts 0 < tau < 1/2 (as explicitly assumed throughout Section 4, Lemmas 4.2-4.3 L1850/L1889, so c_tau = e log((1-tau)/tau) > 0 is well-defined and avoids division-by-zero collapse at tau = 1/2 and negative c_tau for tau > 1/2), and 1 <= N, 1 <= n for positive signal length and positive moment index 2n.
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) [NeZero N], 1 ≤ N →
  ∀ (T : Finset (ZMod N)) (n : ℕ), 1 ≤ n →
  ∀ (τ : ℝ), 0 < τ → τ < 1 / 2 →
    (E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace)).re ≤
      (n : ℝ) * phi ^ (2 * n) * max (a_n N T.card n τ) (b_n N T.card n τ)

-- [REPAIR] IMPLICIT_GUARD: Restricts 0 < tau < 1/2 (per Section 4 Lemmas 4.2-4.3 L1850/L1889 so c_tau = e log((1-tau)/tau) > 0 and a_n avoids division-by-zero collapse at tau = 1/2), T.Nonempty (so |T|^{-1} in eq. (3.9) is non-degenerate), 1 <= k, 1 <= m, and 2 <= N (so t_0 notin T is non-vacuous); attaches eq. (3.3) (eq_n_small) as hypothesis to the second display (3.10) per following (3.2) (L1158-L1163, L1379).
noncomputable def claim_2 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N →
  ∀ (f : ZMod N → ℂ) (T : Finset (ZMod N)),
    T = supp f → T.Nonempty →
  ∀ (t₀ : ZMod N), t₀ ∉ T →
  ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
  ∀ (τ : ℝ), 0 < τ → τ < 1 / 2 →
    let n := k * m
    let moment : ℝ :=
      (E_bernoulli N τ (fun Ω => ((‖X_iter N T Ω f m t₀‖ ^ (2 * k) : ℝ) : ℂ))).re
    moment ≤ (T.card : ℝ)⁻¹ * (n : ℝ) * phi ^ (2 * n) *
      max (a_n N T.card n τ) (b_n N T.card n τ) ∧
    (eq_n_small N T.card n τ →
      moment ≤ 2 * Real.exp (-(n : ℝ)) * gamma_sq τ ^ n *
        (n : ℝ) ^ (n + 1) * (T.card : ℝ) ^ n * (τ * (N : ℝ)) ^ n)

end Audit.A11536
