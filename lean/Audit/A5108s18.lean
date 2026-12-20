import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5108s18

def toggle {n : ℕ} (w : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !w j else w j

def localSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f (toggle w i) ≠ f w)).card

def unaryEntry {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) (i j : ℕ) : Prop :=
  j ≤ (Finset.univ.filter (fun k : Fin n => k.val < i ∧ f (toggle w k) = true)).card

def claim_1 : Prop :=
  ∀ (n s : ℕ), s < n → ∀ f : (Fin n → Bool) → Bool,
    (∀ w, localSensitivity f w ≤ s) ↔
      ∀ w, (f w = false ∧ ¬ unaryEntry f w (s+1) n) ∨
        (f w = true ∧ unaryEntry f w (n-s) n)

end Audit.A5108s18
