import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s31

def claimColSpace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ {v | ∃ j : Fin n, v = fun i => M i j}

def claimRowSpace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ i : Fin m, v = fun j => M i j}

def claimTangentSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∃ u, u ∈ claimColSpace M ∧ ∃ x : Fin n → ℝ, A = fun i j => u i * x j) ∨
       (∃ y : Fin n → ℝ, ∃ v, v ∈ claimRowSpace M ∧ A = fun i j => y i * v j)}

def claimTangentSpace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ (claimTangentSet M)

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → r ≤ n →
    (Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ,
      Module.finrank ℝ (claimColSpace M) = r →
      Module.finrank ℝ (claimTangentSpace M) = (2 * n - r) * r)

end Audit.A10219s31
