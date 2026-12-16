import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s18

noncomputable def trPm (p m : Nat) [Fact p.Prime] (x : GaloisField p m) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p m) x

def IsQuadraticFormPm (p m : Nat) [Fact p.Prime]
    (Q : GaloisField p m → ZMod p) : Prop :=
  Q 0 = 0 ∧
  (∀ (a : ZMod p) (x : GaloisField p m), Q (a • x) = a ^ 2 * Q x) ∧
  (∀ x y z : GaloisField p m,
    Q (x + y + z) - Q (x + y) - Q z =
      (Q (x + z) - Q x - Q z) + (Q (y + z) - Q y - Q z))

def IsFullRankPm (p m : Nat) [Fact p.Prime]
    (Q : GaloisField p m → ZMod p) : Prop :=
  ∀ y : GaloisField p m, (∀ x : GaloisField p m, Q (x + y) - Q x - Q y = 0) → y = 0

def IsQuadraticBentPm (p m : Nat) [Fact p.Prime]
    (Q : GaloisField p m → ZMod p) : Prop :=
  IsQuadraticFormPm p m Q ∧ IsFullRankPm p m Q

def DQPm (p m : Nat) [Fact p.Prime]
    (Q : GaloisField p m → ZMod p) : Set (GaloisField p m) :=
  {x | x ≠ 0 ∧ Q x = 0}

def IsBarDQPm (p m : Nat) [Fact p.Prime]
    (Q : GaloisField p m → ZMod p) (Dbar : Set (GaloisField p m)) : Prop :=
  (∀ x : GaloisField p m, x ∈ DQPm p m Q ↔
    ∃ (a : ZMod p) (z : GaloisField p m), a ≠ 0 ∧ z ∈ Dbar ∧ x = a • z) ∧
  (∀ z₁ z₂ : GaloisField p m, z₁ ∈ Dbar → z₂ ∈ Dbar → z₁ ≠ z₂ →
    ¬ ∃ a : ZMod p, a ≠ 0 ∧ z₁ = a • z₂)

noncomputable def codewordPm (p m : Nat) [Fact p.Prime]
    (Dbar : Set (GaloisField p m)) (b : GaloisField p m) :
    Dbar → ZMod p :=
  fun d => trPm p m (b * d.1)

noncomputable def codeSubspacePm (p m : Nat) [Fact p.Prime]
    (Dbar : Set (GaloisField p m)) :
    Submodule (ZMod p) (Dbar → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (codewordPm p m Dbar))

noncomputable def weightPm (p m : Nat) [Fact p.Prime]
    (Dbar : Set (GaloisField p m)) (b : GaloisField p m) : Nat :=
  Nat.card {d : GaloisField p m // d ∈ Dbar ∧ trPm p m (b * d) ≠ 0}

noncomputable def countWeightPm (p m : Nat) [Fact p.Prime]
    (Dbar : Set (GaloisField p m)) (w : Nat) : Nat :=
  Nat.card {b : GaloisField p m // weightPm p m Dbar b = w}

def claim_1 : Prop :=
  ∀ (p m : Nat) [Fact p.Prime], p.Prime → p ≠ 2 → 0 < m → Odd m →
    ∀ (Q : GaloisField p m → ZMod p), IsQuadraticBentPm p m Q →
      ∀ Dbar : Set (GaloisField p m), IsBarDQPm p m Q Dbar →
        Nat.card Dbar = (p ^ (m - 1) - 1) / (p - 1) ∧
        Module.finrank (ZMod p) (codeSubspacePm p m Dbar) = m ∧
        (∀ b : GaloisField p m,
          weightPm p m Dbar b = 0 ∨
          weightPm p m Dbar b = p ^ (m - 2) - p ^ ((m - 3) / 2) ∨
          weightPm p m Dbar b = p ^ (m - 2) ∨
          weightPm p m Dbar b = p ^ (m - 2) + p ^ ((m - 3) / 2)) ∧
        countWeightPm p m Dbar 0 = 1 ∧
        countWeightPm p m Dbar (p ^ (m - 2) - p ^ ((m - 3) / 2)) =
          ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
        countWeightPm p m Dbar (p ^ (m - 2)) = p ^ (m - 1) - 1 ∧
        countWeightPm p m Dbar (p ^ (m - 2) + p ^ ((m - 3) / 2)) =
          ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2))

end Audit.A3140s18
