import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s7

noncomputable def Stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => (k + 1) * Stirling2 m (k + 1) + Stirling2 m k

noncomputable def FFn (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (Nat.factorial (k - 1) : ℝ) * (Stirling2 n k : ℝ) *
      ((-1 : ℝ) ^ (n - k)) * τ ^ k

def succIdx {m : ℕ} (j : Fin m) : Fin m :=
  if h : j.val + 1 < m then ⟨j.val + 1, h⟩
  else ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩

noncomputable def tClass {m N : ℕ} [NeZero N] (t : Fin m → ZMod N)
    (C : Finset (Fin m)) : ZMod N :=
  ∑ a ∈ C, (t a - t (succIdx a))

noncomputable def cFourier (N : ℕ) (Ω : Finset (Fin N)) (u : ZMod N) : ℂ :=
  ∑ ω ∈ Ω, Complex.exp (Complex.I * (2 * Real.pi * (ω.val : ℝ) * (u.val : ℝ) / (N : ℝ)))

noncomputable def H0Entry (N : ℕ) (Ω : Finset (Fin N)) (t t' : ZMod N) : ℂ :=
  if t = t' then 0 else cFourier N Ω (t - t')

noncomputable def trH0Pow {N : ℕ} [NeZero N] (n : ℕ) (T : Finset (ZMod N))
    (Ω : Finset (Fin N)) : ℂ :=
  ∑ t : Fin (2 * n) → ZMod N,
    if (∀ j, t j ∈ T) ∧ (∀ j, t j ≠ t (succIdx j)) then
      ∏ j : Fin (2 * n), H0Entry N Ω (t j) (t (succIdx j))
    else 0

noncomputable def expTrH0Pow {N : ℕ} [NeZero N] (n : ℕ) (T : Finset (ZMod N))
    (τ : ℝ) : ℂ :=
  ∑ Ω : Finset (Fin N),
    ((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) * trH0Pow n T Ω

def claim_1 : Prop :=
  ∀ (n N : ℕ) (hn : 0 < n) [NeZero N] (T : Finset (ZMod N)) (τ : ℝ),
    0 < τ → τ < 1 →
    expTrH0Pow n T τ =
      ((∑ C ∈ Finset.univ.filter (fun C : Finset (Finset (Fin (2 * n))) =>
          ∀ a : Fin (2 * n), ∃ B ∈ C, a ∈ B ∧ ∀ B' ∈ C, a ∈ B' → B' = B),
        ∑ t : Fin (2 * n) → ZMod N,
          if (∀ j, t j ∈ T) ∧ (∀ j, t j ≠ t (succIdx j)) ∧
              (∀ B ∈ C, tClass t B = 0) then
            (N : ℝ) ^ C.card * ∏ B ∈ C, FFn B.card τ
          else 0) : ℝ)

end Audit.A3370s7
