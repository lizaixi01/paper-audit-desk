import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2220

def step (mu m x : ℕ) : ℕ := (mu*x*(x+1))%m

def orbit (mu m x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => step mu m (orbit mu m x n)

def periodicFrom (mu m x b : ℕ) : Prop :=
  ∃ p : ℕ, 0<p ∧ ∀ t : ℕ, b≤t → orbit mu m x (t+p)=orbit mu m x t

def claim_1 : Prop := ∀ mu n x : ℕ, 0<n → x<3^n → mu<3^n → mu%3≠0 → x%3=1 →
  periodicFrom mu (3^n) x 2 ∧ ∀ b : ℕ, b<2 → ¬ periodicFrom mu (3^n) x b

theorem orbitAtOne : ∀ t : ℕ, orbit 2 3 1 t = 1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,ih]
    decide +kernel

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hp := h 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  apply hp.2 0 (by decide)
  refine ⟨1,by decide,?_⟩
  intro t _
  rw [orbitAtOne,orbitAtOne]

end Audit.A2220
