import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3616s12

def GroupRing (R G : Type*) := G → R

instance (R G : Type*) [Zero R] : Zero (GroupRing R G) where
  zero := fun _ => 0

instance (R G : Type*) [One R] [Zero R] [One G] [DecidableEq G] : One (GroupRing R G) where
  one := fun x => if x = 1 then 1 else 0

instance (R G : Type*) [Add R] : Add (GroupRing R G) where
  add f g := fun x => f x + g x

instance (R G : Type*) [Mul R] : SMul R (GroupRing R G) where
  smul r f := fun x => r * f x

instance (R G : Type*) [Semiring R] [Group G] [Fintype G] [DecidableEq G] :
    Mul (GroupRing R G) where
  mul u w g := ∑ x : G, ∑ y : G, if x * y = g then u x * w y else 0

def groupRingPow {R G : Type*} [Semiring R] [Group G] [Fintype G] [DecidableEq G]
    (x : GroupRing R G) : ℕ → GroupRing R G
  | 0 => 1
  | n + 1 => x * groupRingPow x n

instance (R G : Type*) [Semiring R] [Group G] [Fintype G] [DecidableEq G] :
    Pow (GroupRing R G) ℕ where
  pow := groupRingPow

def groupRingOf (R : Type*) {G : Type*} [One R] [Zero R] [DecidableEq G] (g : G) :
    GroupRing R G :=
  fun x => if x = g then 1 else 0

def sigmaMatrix {n : ℕ} {R G : Type*} [Group G] (ord : Fin n → G) (v : GroupRing R G) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => v ((ord i)⁻¹ * ord j))

def dihedralOrder (k : ℕ) (i : Fin (2 * k)) : DihedralGroup k :=
  let a : DihedralGroup k := DihedralGroup.sr 0
  let b : DihedralGroup k := DihedralGroup.r 1
  if i.val < k then b ^ i.val else a * b ^ (i.val - k)

def rowSpace {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    Submodule R (Fin n → R) :=
  Submodule.span R (Set.range (fun i j => M i j))

def innerProd {n : ℕ} {R : Type*} [CommRing R] (v w : Fin n → R) : R :=
  ∑ i : Fin n, v i * w i

def codeDual {n : ℕ} {R : Type*} [CommRing R] (C : Set (Fin n → R)) : Set (Fin n → R) :=
  { v | ∀ w ∈ C, innerProd v w = 0 }

def IsSelfDual {n : ℕ} {R : Type*} [CommRing R] (C : Set (Fin n → R)) : Prop :=
  C = codeDual C

def claim_1 : Prop :=
  ∀ (k : ℕ) (hk : 2 < k),
    let _ : NeZero k := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le 2) hk)⟩
    let a : DihedralGroup k := DihedralGroup.sr 0
    let b : DihedralGroup k := DihedralGroup.r 1
    let v : GroupRing (ZMod 2) (DihedralGroup k) := 1 + groupRingOf (ZMod 2) (a * b)
    let C : Set (Fin (2 * k) → ZMod 2) :=
      (rowSpace (sigmaMatrix (dihedralOrder k) v) : Set (Fin (2 * k) → ZMod 2))
    let w : GroupRing (ZMod 2) (DihedralGroup k) :=
      (1 : ZMod 2) • groupRingOf (ZMod 2) (1 : DihedralGroup k) + groupRingOf (ZMod 2) (a * b)
    w ^ 2 ≠ 0 ∧ IsSelfDual C

end Audit.A3616s12
