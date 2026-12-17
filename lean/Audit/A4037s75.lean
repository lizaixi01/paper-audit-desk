import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s75

abbrev Q75GF4 := ZMod 2 × ZMod 2

-- The pair (a,b) represents a + bω, where ω² = ω + 1.
def q75Mul (x y : Q75GF4) : Q75GF4 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

-- Normalize each projective point so its first nonzero entry is 1.
abbrev Q75Columns (m : ℕ) :=
  {v : Fin m → Q75GF4 // ∃ i : Fin m, v i = (1, 0) ∧
    ∀ j : Fin m, j < i → v j = 0}

def q75CheckMatrix (m : ℕ) (i : Fin m) (j : Q75Columns m) : Q75GF4 :=
  j.val i

noncomputable def q75Syndrome (m : ℕ) (x : Q75Columns m → Q75GF4)
    (i : Fin m) : Q75GF4 := by
  classical
  letI : Fintype (Q75Columns m) := Fintype.ofFinite _
  exact Finset.univ.sum (fun j => q75Mul (q75CheckMatrix m i j) (x j))

abbrev Q75Code (m : ℕ) :=
  {x : Q75Columns m → Q75GF4 // ∀ i : Fin m, q75Syndrome m x i = 0}

noncomputable def q75Distance (m : ℕ) (x y : Q75Code m) : ℕ :=
  Nat.card {j : Q75Columns m // x.val j ≠ y.val j}

def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := (4 ^ m - 1) / 3
    Nat.card (Q75Columns m) = n ∧
    Nat.card (Q75Code m) = 4 ^ (n - m) ∧
    (∀ x y : Q75Code m, x ≠ y → 3 ≤ q75Distance m x y) ∧
    (∃ x y : Q75Code m, x ≠ y ∧ q75Distance m x y = 3)

end Audit.A4037s75
