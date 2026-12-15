import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s6

def DQSub (p : ℕ) (K : Type) [Field K] (Q : K → ZMod p) : Type :=
  {x : K // x ≠ 0 ∧ Q x = 0}

def IsQuadBent (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  ∃ B : K → K → ZMod p,
    (∀ x y z : K, B (x + y) z = B x z + B y z) ∧
    (∀ x y z : K, B x (y + z) = B x y + B x z) ∧
    (∀ (c : ZMod p) (x y : K), B (c • x) y = c * B x y) ∧
    (∀ (c : ZMod p) (x y : K), B x (c • y) = c * B x y) ∧
    (∀ x y : K, B x y = B y x) ∧
    (∀ x : K, Q x = B x x) ∧
    (∀ x : K, (∀ y : K, B x y = 0) → x = 0)

def IsTypeI (p m : ℕ) (K : Type) [Field K] (Q : K → ZMod p) : Prop :=
  (Nat.card {x : K // Q x = 0} : ℤ) =
    (p : ℤ) ^ (m - 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (m / 2 - 1)

def IsTypeIII (p m : ℕ) (K : Type) [Field K] (Q : K → ZMod p) : Prop :=
  (Nat.card {x : K // Q x = 0} : ℤ) =
    (p : ℤ) ^ (m - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ (m / 2 - 1)

noncomputable def codeLin (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (Q : K → ZMod p) : K →ₗ[ZMod p] (DQSub p K Q → ZMod p) where
  toFun b := fun d => Algebra.trace (ZMod p) K (b * d.1)
  map_add' := by
    intro x y
    funext d
    simp [add_mul]
  map_smul' := by
    intro c x
    funext d
    simp [smul_mul_assoc]

noncomputable def codeWeight (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (Q : K → ZMod p) (b : K) : ℕ :=
  Nat.card {d : DQSub p K Q //
    Algebra.trace (ZMod p) K (b * d.1) ≠ 0}

noncomputable def codeCount (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K]
    (Q : K → ZMod p) (w : ℤ) : ℤ :=
  (Nat.card {b : K // (codeWeight p K Q b : ℤ) = w} : ℤ)

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
  ∀ (m : ℕ), 0 < m → Even m →
  ∀ (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K]
    [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K],
    Fintype.card K = p ^ m →
  ∀ (Q : K → ZMod p), IsQuadBent p K Q →
  ∀ (ε : ℤ),
    ((ε = 1 ∧ IsTypeI p m K Q) ∨ (ε = -1 ∧ IsTypeIII p m K Q)) →
    (Nat.card (DQSub p K Q) : ℤ) =
      (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
    Module.finrank (ZMod p) (LinearMap.range (codeLin p K Q)) = m ∧
    (∀ w : ℤ, codeCount p K Q w =
      if w = 0 then 1
      else if w = ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2) then
        (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1
      else if w = ((p : ℤ) - 1) *
          ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2)) then
        ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2))
      else 0) ∧
    {w : ℤ | ∃ b : K, (codeWeight p K Q b : ℤ) = w ∧ w ≠ 0} =
      {((p : ℤ) - 1) * (p : ℤ) ^ (m - 2),
       ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2))} ∧
    ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2) ≠
      ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2))

end Audit.A3140s6
