import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s28

open scoped BigOperators

def matVec {n p : ℕ} (X : Fin n → Fin p → ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin p, X i j * v j

noncomputable def ell1 {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, |v j|

noncomputable def l2Sq {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, (v j) ^ 2

noncomputable def l2Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (l2Sq v)

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

noncomputable def delta {n p : ℕ} (X : Fin n → Fin p → ℝ) (S : ℕ) : ℝ :=
  sInf { d : ℝ |
    0 ≤ d ∧
    ∀ (T : Finset (Fin p)) (c : Fin p → ℝ),
      T.card ≤ S →
      (∀ j : Fin p, j ∉ T → c j = 0) →
        (1 - d) * l2Sq c ≤ l2Sq (matVec X c) ∧
        l2Sq (matVec X c) ≤ (1 + d) * l2Sq c }

noncomputable def theta {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (S S' : ℕ) : ℝ :=
  sInf { d : ℝ |
    0 ≤ d ∧
    ∀ (T T' : Finset (Fin p)) (c c' : Fin p → ℝ),
      T.card ≤ S →
      T'.card ≤ S' →
      (∀ j : Fin p, j ∈ T → j ∈ T' → False) →
      (∀ j : Fin p, j ∉ T → c j = 0) →
      (∀ j : Fin p, j ∉ T' → c' j = 0) →
        |dot (matVec X c) (matVec X c')| ≤
          d * l2Norm c * l2Norm c' }

def HasDecay {p : ℕ} (β : Fin p → ℝ) (R s : ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin p),
    (∀ i j : Fin p, i ≤ j → |β (π i)| ≥ |β (π j)|) ∧
    (∀ k : Fin p,
      |β (π k)| ≤
        R * Real.rpow ((k.val + 1 : ℕ) : ℝ) (-(1 / s)))

def DSFeasible {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (lam sig : ℝ) (bt : Fin p → ℝ) : Prop :=
  ∀ j : Fin p,
    |∑ i : Fin n, X i j * (y i - matVec X bt i)| ≤ lam * sig

def IsDantzigSelector {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) (sig lam : ℝ) (bh : Fin p → ℝ) : Prop :=
  DSFeasible X y lam sig bh ∧
    ∀ bt : Fin p → ℝ,
      DSFeasible X y lam sig bt → ell1 bh ≤ ell1 bt

noncomputable def lambdaP (p : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (p : ℝ))

def claim_1 : Prop :=
  ∀ (p n : ℕ), 2 ≤ p → 0 < n →
  ∀ (X : Fin n → Fin p → ℝ),
    (∀ j : Fin p, l2Sq (fun i : Fin n => X i j) = 1) →
  ∀ (Sstar : ℕ), 0 < Sstar → 3 * Sstar ≤ p →
    delta X (2 * Sstar) + theta X Sstar (2 * Sstar) < 1 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (β : Fin p → ℝ) (R s σ : ℝ),
      0 < R → 0 < s → s ≤ 1 → 0 < σ →
      HasDecay β R s →
      (Sstar : ℝ) ≤ Real.rpow (R / σ) (1 / s) →
      ∀ (z : Fin n → ℝ),
        (∀ j : Fin p,
          |∑ i : Fin n, X i j * z i| ≤ lambdaP p * σ) →
        ∀ (βhat : Fin p → ℝ),
          IsDantzigSelector X
            (fun i : Fin n => matVec X β i + z i)
            σ (lambdaP p) βhat →
          l2Sq (fun j : Fin p => βhat j - β j) ≤
            C * Real.log (p : ℝ) *
              (R ^ 2 * Real.rpow (Sstar : ℝ) (-2 * (1 / s - 1 / 2)) +
                (Sstar : ℝ) * σ ^ 2)

end Audit.A10232s28
