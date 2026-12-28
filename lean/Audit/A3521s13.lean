import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s13

open scoped BigOperators

def pairBothOne {n : ℕ} (s : Fin (2 * n) → Bool) (i : Fin n) : Bool :=
  s ⟨2 * i.val, by omega⟩ && s ⟨2 * i.val + 1, by omega⟩

def bitWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

def tildeFiberCard {n : ℕ} (S : Finset (Fin (2 * n) → Bool))
    (x : Fin n → Bool) : ℕ :=
  (S.filter (fun s => ∀ i : Fin n, pairBothOne s i = x i)).card

def IsSunflowerFreeBinary {m : ℕ} (S : Finset (Fin m → Bool)) : Prop :=
  ∀ x y z : Fin m → Bool,
    x ∈ S → y ∈ S → z ∈ S →
      x ≠ y → x ≠ z → y ≠ z →
        ∃ i : Fin m,
          (x i = true ∧ y i = true ∧ z i = false) ∨
          (x i = true ∧ z i = true ∧ y i = false) ∨
          (y i = true ∧ z i = true ∧ x i = false)

def IsCapset {n : ℕ} (A : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x y z : Fin n → ZMod 3,
    x ∈ A → y ∈ A → z ∈ A →
      x ≠ z → x + z ≠ y + y

open scoped Classical

noncomputable def capsetMaxCard (n : ℕ) : ℕ :=
  Finset.univ.sup (fun A : Finset (Fin n → ZMod 3) =>
    if IsCapset A then A.card else 0)

noncomputable def capsetCapacity : ℝ :=
  Filter.limsup
    (fun n : ℕ => (capsetMaxCard n : ℝ) ^ ((n : ℝ)⁻¹))
    Filter.atTop

def claim_1 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin (2 * n) → Bool)),
    IsSunflowerFreeBinary S →
      (∀ x : Fin n → Bool,
        (tildeFiberCard S x : ℝ) ≤ capsetCapacity ^ (n - bitWeight x)) →
        ((S.card : ℝ) ≤
            (∑ x : Fin n → Bool,
              capsetCapacity ^ (n - bitWeight x)) ∧
          (∑ x : Fin n → Bool,
              capsetCapacity ^ (n - bitWeight x)) =
            (∑ j ∈ Finset.range (n + 1),
              (Nat.choose n j : ℝ) *
                capsetCapacity ^ (n - j)) ∧
          (∑ j ∈ Finset.range (n + 1),
              (Nat.choose n j : ℝ) *
                capsetCapacity ^ (n - j)) =
            (1 + capsetCapacity) ^ n)

end Audit.A3521s13
