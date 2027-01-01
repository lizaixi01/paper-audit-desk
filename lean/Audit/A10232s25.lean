import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s25

open scoped Classical BigOperators

def IsSortedAbs {p : ℕ} (β a : Fin p → ℝ) : Prop :=
  (∃ π : Equiv.Perm (Fin p), ∀ k : Fin p, a k = |β (π k)|) ∧
    (∀ i j : Fin p, i.val < j.val → a j ≤ a i)

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, (0 : ℝ) < C ∧
    ∀ (p : ℕ), (0 : ℕ) < p →
    ∀ (β : Fin p → ℝ) (a : Fin p → ℝ) (R s σ : ℝ),
      (0 : ℝ) < R →
      (0 : ℝ) < s →
      s ≤ (1 : ℝ) →
      (0 : ℝ) < σ →
      IsSortedAbs β a →
      (∀ k : Fin p,
        a k ≤ R * Real.rpow (((k.val + 1 : ℕ) : ℝ)) ((-1 : ℝ) / s)) →
      ∀ (S : ℕ),
        S = (Finset.univ.filter (fun i : Fin p => σ < |β i|)).card →
        (0 : ℕ) < S →
        ∀ (r : ℝ),
          r = (1 : ℝ) / s - ((1 : ℝ) / 2) →
          ((∑ i : Fin p, min ((β i) ^ 2) (σ ^ 2)) =
              (S : ℝ) * σ ^ 2 +
                ∑ k : Fin p,
                  if S ≤ k.val then (a k) ^ 2 else (0 : ℝ)) ∧
            ((∑ i : Fin p, min ((β i) ^ 2) (σ ^ 2)) ≤
              C * ((S : ℝ) * σ ^ 2 +
                R ^ 2 * Real.rpow (S : ℝ) ((-2 : ℝ) * r)))

end Audit.A10232s25
