import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s4

def PrimePowerNat (q : ℕ) : Prop :=
  ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ q = p ^ k

def hFloor (m : ℕ) : ℕ := (m - 1) / 2

def inDefiningSet (q n b D : ℕ) (i : Fin n) : Prop :=
  ∃ r : ℕ, r ∈ Finset.Icc b (b + D - 2) ∧
    ∃ k : ℕ, (i : ℕ) % n = (r * q ^ k) % n

noncomputable def bchCode (F : Type*) [Field F] (n q b D : ℕ)
    (ξ : AlgebraicClosure F) : Submodule F (Fin n → F) :=
  Submodule.span F
    {v : Fin n → F |
      ∀ i : Fin n, inDefiningSet q n b D i →
        (Finset.univ.sum (fun j : Fin n =>
          algebraMap F (AlgebraicClosure F) (v j) *
            ξ ^ ((i : ℕ) * (j : ℕ)))) = 0}

noncomputable def hammingWeight {F : Type*} [Zero F] {n : ℕ}
    (v : Fin n → F) : ℕ := by
  classical
  exact Finset.card (Finset.univ.filter (fun i : Fin n => v i ≠ 0))

noncomputable def minDistAtLeast (F : Type*) [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  ∀ v : Fin n → F, v ∈ C → v ≠ 0 → d ≤ hammingWeight v

def IsPrimNthRoot {E : Type*} [Field E] (ξ : E) (n : ℕ) : Prop :=
  ξ ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → ξ ^ k ≠ 1

noncomputable def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q m δ : ℕ),
    Fintype.card F = q →
    PrimePowerNat q →
    3 ≤ m →
    2 ≤ δ →
    δ ≤ q ^ (hFloor m + 1) →
    Even m →
    4 ≤ m →
    let n := q ^ m + 1
    Nat.Coprime q n →
    ∀ ξ : AlgebraicClosure F, IsPrimNthRoot ξ n →
      let C1 := bchCode F n q 1 δ ξ
      let C2 := bchCode F n q 0 (δ + 1) ξ
      Module.finrank F C1 =
          q ^ m + 1 - 2 * m * (δ - 1 - (δ - 1) / q) ∧
      minDistAtLeast F C1 δ ∧
      Module.finrank F C2 =
          q ^ m - 2 * m * (δ - δ / q) ∧
      minDistAtLeast F C2 (2 * δ)

end Audit.A3722s4
