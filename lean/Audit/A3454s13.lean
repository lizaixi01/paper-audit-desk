import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s13

def isEuclideanLCD {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, (∑ i : Fin n, x i * y i) = 0) → x = 0

def isMDS {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  let d := n - Module.finrank F C + 1
  (∀ c ∈ C, c ≠ 0 → ∃ S : Finset (Fin n), d ≤ S.card ∧ ∀ i ∈ S, c i ≠ 0) ∧
  (C ≠ ⊥ → ∃ c ∈ C, c ≠ 0 ∧ ∃ S : Finset (Fin n), S.card = d ∧ ∀ i, c i ≠ 0 ↔ i ∈ S)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ),
    0 < k →
    k ∣ Fintype.card F - 1 →
    k < Fintype.card F - 1 →
    ∃ C : Submodule F (Fin (2 * k + 2) → F),
      Module.finrank F C = k ∧
      isEuclideanLCD C ∧
      isMDS C

end Audit.A3454s13
