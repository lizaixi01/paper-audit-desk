import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s92

def gamma0_288Set : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  {M | 288 ∣ M.1 1 0}

def gamma0_288ConjSet : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  {M | ∃ K ∈ gamma0_288Set, M.1 0 0 = K.1 0 0 ∧ M.1 0 1 = 12 * K.1 0 1 ∧
    (∃ C : ℤ, K.1 1 0 = 12 * C ∧ M.1 1 0 = 2 * C) ∧ M.1 1 1 = K.1 1 1}

def gamma24_12Set : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  {M | ∃ a B C d : ℤ, M.1 0 0 = a ∧ M.1 0 1 = B ∧ M.1 1 0 = 2 * C ∧
    M.1 1 1 = d ∧ a * C ≡ B * d [ZMOD 12]}

def claim_1 : Prop :=
  gamma0_288ConjSet ⊆ gamma24_12Set ∧
  (∀ M ∈ gamma0_288ConjSet, 24 ∣ M.1 1 0 ∧ 12 ∣ M.1 0 1) ∧
  (∃ r : Fin 12 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
    (∀ i, r i ∈ gamma24_12Set) ∧
    (∀ M ∈ gamma24_12Set, ∃! i, ∃ K ∈ gamma0_288ConjSet, M = r i * K) ∧
    (∀ i j, (∃ K ∈ gamma0_288ConjSet, r i = r j * K) → i = j))

end Audit.A2892s92
