import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s126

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
def constacyclicShift {n : ℕ} (κ : GF4) (u : Fin n → GF4) : Fin n → GF4 :=
  fun i =>
    if h : i.val = 0 then
      gf4Mul κ (u ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (by decide)⟩)
    else
      u ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩

def isConstacyclic {n : ℕ} (κ : GF4) (C : Set (Fin n → GF4)) : Prop :=
  ∀ u ∈ C, constacyclicShift κ u ∈ C

def claim_1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n := (4 ^ m - 1) / 3
    ∃ H : Set (Fin n → GF4),
      isGF4Linear H ∧
      Nat.card H = 4 ^ (n - m) ∧
      (∀ u ∈ H, u ≠ vecZero → 3 ≤ hammingWeight u) ∧
      let C := dualCode H
      isGF4Linear C ∧
      isSelfOrthogonal C ∧
      Nat.card C = 4 ^ m ∧
      (∀ w ∈ dualCode C, w ∉ C → 3 ≤ hammingWeight w) ∧
      (Even m → isConstacyclic .one C ∧ isConstacyclic .one H) ∧
      (¬ Even m → (∃ κ : GF4, κ ≠ .zero ∧ isConstacyclic κ C) ∧
        (∃ κ : GF4, κ ≠ .zero ∧ isConstacyclic κ H))

end Audit.A4037s126
