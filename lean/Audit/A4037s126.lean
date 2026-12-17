import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s126

-- Each nonzero vector lies on exactly one of the listed projective lines.
def q126Columns {K : Type} [Field K] {m n : ℕ} (A : Fin n → Fin m → K) : Prop :=
  (∀ i, ∃ j, A i j ≠ 0) ∧
  ∀ v : Fin m → K, (∃ j, v j ≠ 0) →
    ∃! i : Fin n, ∃ a : K, a ≠ 0 ∧ ∀ j, v j = a * A i j

def q126Hamming {K : Type} [Field K] {m n : ℕ}
    (A : Fin n → Fin m → K) (x : Fin n → K) : Prop :=
  ∀ j : Fin m, (∑ i : Fin n, x i * A i j) = 0

-- Trace inner product and dual from equations (8) and (9).
def q126Dual {K : Type} [Field K] {n : ℕ}
    (D : (Fin n → K) → Prop) (u : Fin n → K) : Prop :=
  ∀ v, D v → (∑ i : Fin n, (u i * (v i)^2 + (u i)^2 * v i)) = 0

def q126Closed {K : Type} [Field K] {n : ℕ}
    (κ : K) (D : (Fin n → K) → Prop) : Prop :=
  ∀ x, D x → D (fun i =>
    let prev : Fin n := ⟨(i.val + n - 1) % n,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    if i.val = 0 then κ * x prev else x prev)

-- The ordered check columns allow a choice of representatives and coordinate order.
-- Section 5 includes κ = 1 among the constacyclic multipliers.
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 4 →
    ∀ m : ℕ, 1 ≤ m →
      let n := (4 ^ m - 1) / 3
      ∃ A : Fin n → Fin m → K, q126Columns A ∧
        let H := q126Hamming A
        let C := q126Dual H
        ∃ κ : K, κ ≠ 0 ∧ (m % 2 = 0 → κ = 1) ∧
          q126Closed κ H ∧ q126Closed κ C

end Audit.A4037s126
