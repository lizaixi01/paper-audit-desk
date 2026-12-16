import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s74

structure BinQuadForm where
  α : ℤ
  β : ℤ
  γ : ℤ

def BinQuadForm.disc (Q : BinQuadForm) : ℤ := Q.β ^ 2 - 4 * Q.α * Q.γ

def BinQuadForm.posDef (Q : BinQuadForm) : Prop := 0 < Q.α ∧ 0 < Q.γ

def BinQuadForm.eval (Q : BinQuadForm) (x y : ℤ) : ℤ :=
  Q.α * x ^ 2 + Q.β * x * y + Q.γ * y ^ 2

structure SL2ZMat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_one : a * d - b * c = 1

def hooleyQ (C D : ℤ) : Set (BinQuadForm × ℤ × ℤ) :=
  { t | t.1.posDef ∧ t.1.disc = D ∧ Int.gcd t.2.1 t.2.2 = 1 ∧
      t.1.eval t.2.1 t.2.2 = C }

def sl2act (g : SL2ZMat) (t : BinQuadForm × ℤ × ℤ) : BinQuadForm × ℤ × ℤ :=
  ({ α := t.1.α * g.a ^ 2 + t.1.β * g.a * g.c + t.1.γ * g.c ^ 2,
     β := 2 * t.1.α * g.a * g.b + t.1.β * (g.a * g.d + g.b * g.c) + 2 * t.1.γ * g.c * g.d,
     γ := t.1.α * g.b ^ 2 + t.1.β * g.b * g.d + t.1.γ * g.d ^ 2 },
   g.d * t.2.1 - g.b * t.2.2, -g.c * t.2.1 + g.a * t.2.2)

def hooleyOrbit (t : BinQuadForm × ℤ × ℤ) : Set (BinQuadForm × ℤ × ℤ) :=
  { u | ∃ g : SL2ZMat, sl2act g t = u }

def hooleyOrbits (C D : ℤ) : Set (Set (BinQuadForm × ℤ × ℤ)) :=
  { S | ∃ t ∈ hooleyQ C D, S = hooleyOrbit t }

def hooleyRoots (C : ℤ) : Set ℤ :=
  { m | 0 ≤ m ∧ m < 2 * C ∧ Int.ModEq (4 * C) (m ^ 2) 1 }

def claim_1 : Prop :=
  ∀ C D : ℤ, 0 < C → D < 0 →
    ∃ f : ℤ → Set (BinQuadForm × ℤ × ℤ),
      Set.BijOn f (hooleyRoots C) (hooleyOrbits C D)

end Audit.A2892s74
