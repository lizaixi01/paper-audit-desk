import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2694s11

def IsKellerVertex (s : ℕ) (x : Fin 7 → ℕ) : Prop :=
  ∀ i : Fin 7, x i < 2 * s

def coordDiffCount (x y : Fin 7 → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7)).filter (fun i => x i ≠ y i)).card

def KellerAdj (s : ℕ) (x y : Fin 7 → ℕ) : Prop :=
  2 ≤ coordDiffCount x y ∧
    ∃ i : Fin 7, x i = y i + s ∨ y i = x i + s

def IsCliqueSize128 (s : ℕ) (K : Set (Fin 7 → ℕ)) : Prop :=
  (∀ x ∈ K, IsKellerVertex s x) ∧
  (∀ x ∈ K, ∀ y ∈ K, x ≠ y → KellerAdj s x y) ∧
  Set.ncard K = 128

def v0 : Fin 7 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0]

def v1 (s : ℕ) : Fin 7 → ℕ :=
  ![s, 1, 0, 0, 0, 0, 0]

def vstar (s a b : ℕ) : Fin 7 → ℕ :=
  ![s, s + 1, a, b, 1, 1, 1]

def claim_1 : Prop :=
  ∀ s : ℕ, (s = 3 ∨ s = 4 ∨ s = 6) →
    ((∃ K : Set (Fin 7 → ℕ), IsCliqueSize128 s K) →
      (∃ K : Set (Fin 7 → ℕ),
        IsCliqueSize128 s K ∧
        v0 ∈ K ∧
        v1 s ∈ K ∧
        ∃ a b : ℕ, a < 2 ∧ b < 2 ∧ vstar s a b ∈ K))

end Audit.A2694s11
