import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s15

def inBox {r : ℕ} (M : Fin r → ℤ) (m : Fin r → ℤ) : Prop :=
  ∀ j, 2 * (m j : ℝ) > -(M j : ℝ) ∧ 2 * (m j : ℝ) < (M j : ℝ)

def boxSet {G : Type} [AddCommGroup G] {r : ℕ} (M : Fin r → ℤ) (v : Fin r → G) : Set G :=
  {x | ∃ m : Fin r → ℤ, inBox M m ∧ x = ∑ j, m j • v j}

def properBox {G : Type} [AddCommGroup G] {r : ℕ} (M : Fin r → ℤ) (v : Fin r → G) : Prop :=
  ∀ m m' : Fin r → ℤ, inBox M m → inBox M m' →
    (∑ j, m j • v j = ∑ j, m' j • v j) → m = m'

def claim_1 : Prop :=
  ∃ C0 : ℝ, ∀ (G : Type) (_ : AddCommGroup G), ∀ d : ℕ,
    ∀ (M : Fin d → ℤ) (v : Fin d → G),
    (∀ g : G, g ≠ 0 → ∀ n : ℕ, n ≠ 0 → n • g = 0 →
        (d : ℝ) ^ (C0 * (d : ℝ) ^ 3) * ((boxSet M v).ncard : ℝ) ≤ (n : ℝ)) →
    ∃ (r : ℕ) (_ : r ≤ d) (M' : Fin r → ℤ) (v' : Fin r → G),
      properBox M' v' ∧
      boxSet M v ⊆ boxSet M' v' ∧
      ((boxSet M' v').ncard : ℝ) ≤ (d : ℝ) ^ (C0 * (d : ℝ) ^ 3) * ((boxSet M v).ncard : ℝ)

end Audit.A3562s15
