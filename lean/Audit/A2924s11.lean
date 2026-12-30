import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s11

def IsEquiNSquare (n : ℕ) (S : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j : Fin n, S i j ∈ Finset.Icc 1 n) ∧
  (∀ k ∈ Finset.Icc 1 n,
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p : Fin n × Fin n => S p.1 p.2 = k)).card = n)

def IsPartTransversal (n : ℕ) (S : Fin n → Fin n → ℕ) (T : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ S p.1 p.2 ≠ S q.1 q.2

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ f : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop f (fun n : ℕ => (n : ℝ)) →
      Filter.Eventually
        (fun n : ℕ =>
          ∀ S : Fin n → Fin n → ℕ,
            IsEquiNSquare n S →
            (∀ i : Fin n, ∀ k ∈ Finset.Icc 1 n,
              (((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => S i j = k)).card : ℝ) ≤ f n) →
            (∀ j : Fin n, ∀ k ∈ Finset.Icc 1 n,
              (((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => S i j = k)).card : ℝ) ≤ f n) →
            ∃ T : Finset (Fin n × Fin n),
              IsPartTransversal n S T ∧ (1 - ε) * (n : ℝ) ≤ (T.card : ℝ))
        Filter.atTop

end Audit.A2924s11
