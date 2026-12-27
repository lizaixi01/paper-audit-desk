import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s2

def SymbolCount (n : ℕ) (A : Fin n → Fin n → Fin n) : Prop :=
  ∀ s : Fin n, (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = s)).card = n

def IsTransversal (n : ℕ) (A : Fin n → Fin n → Fin n)
    (T : Finset (Fin n × Fin n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
    x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ A x.1 x.2 ≠ A y.1 y.2

noncomputable def claim_1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Fin n → Fin n → Fin n,
    SymbolCount n A ∧
    ∀ T : Finset (Fin n × Fin n),
      IsTransversal n A T →
      (T.card : ℝ) ≤ (n : ℝ) - (Real.log (n : ℝ)) / 42

end Audit.A2924s2
