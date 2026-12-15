import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s10

def mulG (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def omG : ZMod 2 × ZMod 2 := (0, 1)

def conjG (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (x.1 + x.2, x.2)

def trG (x : ZMod 2 × ZMod 2) : ZMod 2 := x.2

def astG (n : ℕ) (u v : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ j : Fin n, trG (mulG (u j) (conjG (v j)) + mulG (conjG (u j)) (v j))

def wtG (n : ℕ) (u : Fin n → ZMod 2 × ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ 0)).card

def bitG (i j : ℕ) : ZMod 2 := (((i + 1) / 2 ^ j) : ℕ)

def simplexG (m : ℕ) : Set (Fin (2 ^ m - 1) → ZMod 2) :=
  {u | ∃ a : Fin m → ZMod 2, ∀ i : Fin (2 ^ m - 1),
    u i = ∑ j : Fin m, a j * bitG i.val j.val}

def appendZeroG (m : ℕ) (u : Fin (2 ^ m - 1) → ZMod 2) : Fin (2 ^ m) → ZMod 2 :=
  fun i => if h : i.val < 2 ^ m - 1 then u ⟨i.val, h⟩ else 0

def genVecG (m : ℕ)
    (f : (Fin (2 ^ m - 1) → ZMod 2) → (Fin (2 ^ m - 1) → ZMod 2))
    (u : Fin (2 ^ m - 1) → ZMod 2) : Fin (2 ^ m) → ZMod 2 × ZMod 2 :=
  fun i => ((appendZeroG m u i, (0 : ZMod 2)) : ZMod 2 × ZMod 2)
    + mulG omG ((appendZeroG m (f u) i, (0 : ZMod 2)) : ZMod 2 × ZMod 2)

def onesG (m : ℕ) : Fin (2 ^ m) → ZMod 2 × ZMod 2 := fun _ => (1, 0)

def omegasG (m : ℕ) : Fin (2 ^ m) → ZMod 2 × ZMod 2 := fun _ => omG

def GG (m : ℕ)
    (f : (Fin (2 ^ m - 1) → ZMod 2) → (Fin (2 ^ m - 1) → ZMod 2)) :
    AddSubgroup (Fin (2 ^ m) → ZMod 2 × ZMod 2) :=
  AddSubgroup.closure
    {w | (∃ u ∈ simplexG m, w = genVecG m f u)
      ∨ w = onesG m ∨ w = omegasG m}

def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ f : (Fin (2 ^ m - 1) → ZMod 2) → (Fin (2 ^ m - 1) → ZMod 2),
      (∀ u v, f (u + v) = f u + f v) →
      (∀ u ∈ simplexG m, f u ∈ simplexG m) →
      (∀ u ∈ simplexG m, ∀ v ∈ simplexG m, f u = f v → u = v) →
      (∀ u ∈ simplexG m, u ≠ 0 → f u ≠ u) →
      Nat.card {x // x ∈ GG m f} = 2 ^ (m + 2) ∧
      (∀ u ∈ GG m f, ∀ v ∈ GG m f, astG (2 ^ m) u v = 0) ∧
      (∀ v : Fin (2 ^ m) → ZMod 2 × ZMod 2,
        (∀ u ∈ GG m f, astG (2 ^ m) v u = 0) →
        v ∉ GG m f → 3 ≤ wtG (2 ^ m) v)

end Audit.A3807s10
