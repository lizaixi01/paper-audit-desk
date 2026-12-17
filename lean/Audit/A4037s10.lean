import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s10

open scoped Classical

inductive GF4 : Type
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq

def gf4Add : GF4 → GF4 → GF4
  | .zero, x => x
  | x, .zero => x
  | .one, .one => .zero
  | .omega, .omega => .zero
  | .omega2, .omega2 => .zero
  | .one, .omega => .omega2
  | .omega, .one => .omega2
  | .one, .omega2 => .omega
  | .omega2, .one => .omega
  | .omega, .omega2 => .one
  | .omega2, .omega => .one

def gf4Mul : GF4 → GF4 → GF4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .omega, .omega => .omega2
  | .omega, .omega2 => .one
  | .omega2, .omega => .one
  | .omega2, .omega2 => .omega

def gf4Conj : GF4 → GF4
  | .zero => .zero
  | .one => .one
  | .omega => .omega2
  | .omega2 => .omega

def gf4Tr : GF4 → ZMod 2
  | .zero => 0
  | .one => 0
  | .omega => 1
  | .omega2 => 1

def vecAdd {ι : Type} (u v : ι → GF4) : ι → GF4 :=
  fun i => gf4Add (u i) (v i)

def vecSmul {ι : Type} (a : GF4) (u : ι → GF4) : ι → GF4 :=
  fun i => gf4Mul a (u i)

def vecZero {ι : Type} : ι → GF4 := fun _ => .zero

def traceInner {ι : Type} [Fintype ι] (u v : ι → GF4) : ZMod 2 :=
  ∑ i : ι, gf4Tr (gf4Mul (u i) (gf4Conj (v i)))

def hammingWeight {ι : Type} [Fintype ι] (u : ι → GF4) : ℕ :=
  (Finset.univ.filter (fun i : ι => u i ≠ .zero)).card

def isAdditive {ι : Type} (C : Set (ι → GF4)) : Prop :=
  vecZero ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, vecAdd u v ∈ C

def isGF4Linear {ι : Type} (C : Set (ι → GF4)) : Prop :=
  isAdditive C ∧ ∀ a : GF4, ∀ u ∈ C, vecSmul a u ∈ C

def dualCode {ι : Type} [Fintype ι] (C : Set (ι → GF4)) : Set (ι → GF4) :=
  {u | ∀ v ∈ C, traceInner u v = 0}

def isSelfOrthogonal {ι : Type} [Fintype ι] (C : Set (ι → GF4)) : Prop :=
  ∀ u ∈ C, u ∈ dualCode C
def gf4OfBits (a b : ZMod 2) : GF4 :=
  gf4Add (if a = 0 then .zero else .one) (if b = 0 then .zero else .omega)

def simplexDot {m : ℕ} (a x : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, a i * x i

def gottesmanCode (m : ℕ) (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    Set ((Fin m → ZMod 2) → GF4) :=
  {w | ∃ (a : Fin m → ZMod 2) (c1 c2 : ZMod 2),
    ∀ x : Fin m → ZMod 2,
      w x = gf4OfBits (simplexDot a x + c1) (simplexDot a (f x) + c2)}

def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)),
      (∀ v : Fin m → ZMod 2, v ≠ 0 → f v ≠ v) →
      let G := gottesmanCode m f
      isAdditive G ∧
      isSelfOrthogonal G ∧
      Nat.card G = 2 ^ (m + 2) ∧
      (∀ w ∈ dualCode G, w ≠ vecZero → (w ∉ G ∨ 2 ^ m = m + 2) → 3 ≤ hammingWeight w)

end Audit.A4037s10
