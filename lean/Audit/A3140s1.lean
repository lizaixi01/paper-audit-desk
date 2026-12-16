import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s1

def coordAt {m p : Nat} (x : Fin m → ZMod p) (i : Nat) : ZMod p :=
  if h : i < m then x ⟨i, h⟩ else 0

def bPair {m p : Nat} (j : Nat) (x : Fin m → ZMod p) : ZMod p :=
  ∑ k ∈ Finset.range j, coordAt x (2 * k) * coordAt x (2 * k + 1)

def nuFun {p : Nat} (z : ZMod p) : Int :=
  if z = 0 then (p : Int) - 1 else -1

def etaFun {p : Nat} [Fact p.Prime] (z : ZMod p) : Int :=
  if z = 0 then 0 else if ∃ y : ZMod p, y ^ 2 = z then 1 else -1

def isNonsquare {p : Nat} [Fact p.Prime] (z : ZMod p) : Prop :=
  z ≠ 0 ∧ ¬ ∃ y : ZMod p, y ^ 2 = z

def isQuadraticForm {m p : Nat} (Q : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ a : Fin m → Fin m → ZMod p,
    ∀ x : Fin m → ZMod p,
      Q x = ∑ i, ∑ j, if i ≤ j then a i j * x i * x j else 0

def equivCoord {m p : Nat}
    (Q : (Fin m → ZMod p) → ZMod p)
    (C : (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ T : (Fin m → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p),
    Function.Bijective T ∧ ∀ x : Fin m → ZMod p, Q (T x) = C x

def claim_1 : Prop :=
  ∀ (p m : Nat) [Fact p.Prime], Odd p → 0 < m →
    ∀ (Q : (Fin m → ZMod p) → ZMod p), isQuadraticForm Q →
      ∀ (r : Nat), r ≤ m →
        Fintype.card {y : Fin m → ZMod p // ∀ x : Fin m → ZMod p, Q (x + y) - Q x - Q y = 0} = p ^ (m - r) →
          ∀ varsigma : ZMod p, isNonsquare varsigma →
            (Even r ∧
              equivCoord Q (fun x => bPair (r / 2) x) ∧
              ∀ zeta : ZMod p,
                ((Fintype.card {x : Fin m → ZMod p // Q x = zeta} : Nat) : Int) =
                  (p : Int) ^ (m - 1) + nuFun zeta * (p : Int) ^ (m - r / 2 - 1)) ∨
            (∃ mu : ZMod p, (mu = 1 ∨ mu = varsigma) ∧ Odd r ∧
              equivCoord Q (fun x => bPair ((r - 1) / 2) x + mu * coordAt x (m - 1) ^ 2) ∧
              ∀ zeta : ZMod p,
                ((Fintype.card {x : Fin m → ZMod p // Q x = zeta} : Nat) : Int) =
                  (p : Int) ^ (m - 1) + etaFun (mu * zeta) * (p : Int) ^ (m - (r + 1) / 2)) ∨
            (Even r ∧
              equivCoord Q (fun x => bPair ((r - 2) / 2) x + coordAt x (r - 2) ^ 2 - varsigma * coordAt x (r - 1) ^ 2) ∧
              ∀ zeta : ZMod p,
                ((Fintype.card {x : Fin m → ZMod p // Q x = zeta} : Nat) : Int) =
                  (p : Int) ^ (m - 1) - nuFun zeta * (p : Int) ^ (m - r / 2 - 1))

end Audit.A3140s1
