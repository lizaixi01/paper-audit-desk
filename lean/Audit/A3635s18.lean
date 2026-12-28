import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s18

def hypergraphLinear {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

def edgeNeighbors {n : ℕ} (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  H.filter (fun f => f ≠ e ∧ 0 < (e ∩ f).card)

def claim_1 : Prop :=
  ∀ (n : ℕ) (alpha1 alpha2 tau : ℝ) (H : Finset (Finset (Fin n)))
    (e : Finset (Fin n)) (F1 F2 : Finset (Finset (Fin n))),
    0 ≤ alpha1 → 0 ≤ alpha2 → 0 ≤ tau →
    hypergraphLinear H →
    (∀ f ∈ H, (1 : ℝ) + alpha2 ≤ (f.card : ℝ)) →
    e ∈ H →
    F1 ⊆ edgeNeighbors H e →
    (∀ f ∈ F1, (1 + alpha1) * (e.card : ℝ) ≤ (f.card : ℝ)) →
    F2 ⊆ edgeNeighbors H e →
    (∀ f ∈ F2, (e.card : ℝ) / (1 + alpha2) ≤ (f.card : ℝ) ∧
      (f.card : ℝ) < (1 + alpha1) * (e.card : ℝ)) →
    let r : ℝ := (e.card : ℝ)
    let m1 : ℝ := (F1.card : ℝ)
    let m2 : ℝ := (F2.card : ℝ)
    r > 1 + alpha2 →
      ((1 + alpha1) * m1 + m2 / (1 + alpha2) ≤
        (n : ℝ) + ((1 + alpha2) * (n : ℝ)) / (r - 1 - alpha2)) ∧
      (((1 - tau) * (n : ℝ) ≤ m1 + m2) → 0 < alpha1 →
        m1 ≤ (tau + ((1 + alpha2) * (1 + alpha2 * r)) / (r - 1 - alpha2)) *
          (n : ℝ) / alpha1)

end Audit.A3635s18
