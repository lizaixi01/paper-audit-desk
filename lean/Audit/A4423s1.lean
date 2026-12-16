import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4423s1

def rooted {n : ℕ} (p : Fin n → Fin n) (r : Fin n) : Prop :=
  p r = r ∧ ∀ i, ∃ k : ℕ, p^[k] i = r

def below {n : ℕ} (p : Fin n → Fin n) (i j : Fin n) : Prop :=
  ∃ k : ℕ, p^[k] i = j

noncomputable def hookLen {n : ℕ} (p : Fin n → Fin n) (j : Fin n) : ℕ :=
  Set.ncard {i | below p i j}

def incLabel {n : ℕ} (p : Fin n → Fin n) (v : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, below p i j → v j ≤ v i

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin n) (r : Fin n), rooted p r →
    Set.ncard {v | incLabel p v} * (∏ j, hookLen p j) = n.factorial

end Audit.A4423s1
