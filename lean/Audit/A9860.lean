import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9860

open scoped BigOperators

def pat132 : Fin 3 → ℕ := ![1, 3, 2]

def pat1234 : Fin 4 → ℕ := ![1, 2, 3, 4]

def pat1342 : Fin 4 → ℕ := ![1, 3, 4, 2]

def ContainsPattern {n k : ℕ} (p : Equiv.Perm (Fin n)) (q : Fin k → ℕ) : Prop :=
  ∃ e : Fin k → Fin n, StrictMono e ∧
    ∀ i j : Fin k, (p (e i) : ℕ) < (p (e j) : ℕ) ↔ q i < q j

def Avoids {n k : ℕ} (p : Equiv.Perm (Fin n)) (q : Fin k → ℕ) : Prop :=
  ¬ ContainsPattern p q

noncomputable def Sn {k : ℕ} (n : ℕ) (q : Fin k → ℕ) : ℕ := by
  classical
  exact Fintype.card {p : Equiv.Perm (Fin n) // Avoids p q}

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → Sn n pat1342 < 8 ^ n

end Audit.A9860
