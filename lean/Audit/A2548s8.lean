import Mathlib

set_option autoImplicit false

namespace Audit.A2548s8

def qEuler (m u : Nat) : Nat :=
  if Nat.Coprime m u then ((u ^ Nat.totient m - 1) / m) % m else 0
def eSeq (p u : Nat) : ZMod 2 :=
  if (qEuler (2 * p) u : ℚ) / (2 * (p : ℚ)) < 1 / 2 then 0 else 1
def Cvec (p j : Nat) : Nat → ZMod 2 :=
  fun t => eSeq p (j + t * p)
def Dvec (p j : Nat) : Nat → ZMod 2 :=
  fun t => eSeq p (j + t * p + p ^ 2)
def Bvec (p j : Nat) : Nat → ZMod 2 :=
  fun t => if t < p then eSeq p (j + t * p) else eSeq p (j + (t - p) * p + p ^ 2)
def Evec (p j : Nat) : Nat → ZMod 2 :=
  fun t => Cvec p j t + Dvec p j t
def wtOf (f : Nat → ZMod 2) (N : Nat) : Nat :=
  (Finset.filter (fun t => f t ≠ 0) (Finset.range N)).card
def wtB (p j : Nat) : Nat :=
  wtOf (Bvec p j) (2 * p)
def wtC (p j : Nat) : Nat :=
  wtOf (Cvec p j) p
def wtD (p j : Nat) : Nat :=
  wtOf (Dvec p j) p
def wtE (p j : Nat) : Nat :=
  wtOf (Evec p j) p
def claim_1 : Prop :=
  ∀ p : Nat, Nat.Prime p → 3 < p → Odd p → ∀ j : Nat, j < p →
    (wtB p j = wtC p j + wtD p j ∧ wtB p j = wtE p j) ∧
    ((j = 0 → wtB p j = 0) ∧ (1 ≤ j → wtB p j = (p - 1) / 2))

end Audit.A2548s8
