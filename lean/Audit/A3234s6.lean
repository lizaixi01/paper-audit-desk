import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s6

open Classical in
noncomputable def matchingsK (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).powerset.filter fun H =>
    ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

noncomputable def matchingPolyK (n : ℕ) (lam : ℝ) : ℝ :=
  (matchingsK n).sum fun H => lam ^ H.card

noncomputable def alphaMK (d : ℕ) (lam : ℝ) : ℝ :=
  ((matchingsK d).sum fun H => (H.card : ℝ) * lam ^ H.card) /
    ((d : ℝ) ^ 2 * matchingPolyK d lam)

noncomputable def beta (t : ℕ) (lam : ℝ) : ℝ :=
  1 + (t : ℝ) * lam

def equalityDC (d : ℕ) (lam : ℝ) (Lam : ℕ → ℝ) (i : ℕ) : Prop :=
  alphaMK d lam * beta i lam * (beta i lam + (i : ℝ) * lam / ((d : ℝ) - 1)) -
    (i : ℝ) * lam * beta i lam / ((d : ℝ) - 1) +
    Lam (i - 1) * ((i : ℝ) ^ 2 * lam / ((d : ℝ) - 1)) -
    Lam i * (((d : ℝ) - 1 - (i : ℝ) + (i : ℝ) ^ 2 * lam) / ((d : ℝ) - 1)) +
    Lam (i + 1) * (((d : ℝ) - 1 - (i : ℝ)) / ((d : ℝ) - 1)) = 0

noncomputable def Fval (d : ℕ) (lam : ℝ) (Lam : ℕ → ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * (lam * (1 - (d : ℝ) * alphaMK d lam) + Lam t - Lam (t - 1))

/-- Claim 2 of arXiv 1508.04675v4: explicit formula for F_d(t). -/
def claim_1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (lam : ℝ), 0 < lam →
      ∀ (Lam : ℕ → ℝ),
        Lam (d - 1) = 0 →
        (∀ i : ℕ, 1 ≤ i → i ≤ d - 1 → equalityDC d lam Lam i) →
        ∀ (t : ℕ), 1 ≤ t → t ≤ d - 1 →
          Fval d lam Lam t =
            ((t : ℝ) * ((d : ℝ) - 1) / matchingPolyK d lam) *
              ((Finset.Icc (t - 1) (d - 2)).sum (fun l =>
                ((Nat.factorial (d - 1 - t) : ℝ) / (Nat.factorial (l + 1 - t) : ℝ)) *
                  lam ^ (d - l) * matchingPolyK l lam))

end Audit.A3234s6
