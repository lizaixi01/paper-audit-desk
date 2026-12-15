import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s74

structure FormData where
  α : ℤ
  β : ℤ
  γ : ℤ
  r : ℤ
  s : ℤ

def admissible (C D : ℤ) (x : FormData) : Prop :=
  0 < x.α ∧ 0 < x.γ ∧
  x.β ^ 2 - 4 * x.α * x.γ = D ∧
  Nat.gcd x.r.natAbs x.s.natAbs = 1 ∧
  x.α * x.r ^ 2 + x.β * x.r * x.s + x.γ * x.s ^ 2 = C

def sl2Determinant (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

def transformed
    (M : Matrix (Fin 2) (Fin 2) ℤ) (x : FormData) : FormData :=
  { α := x.α * (M 0 0) ^ 2 + x.β * M 0 0 * M 1 0 + x.γ * (M 1 0) ^ 2
    β := 2 * x.α * M 0 0 * M 0 1 + x.β * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
      2 * x.γ * M 1 0 * M 1 1
    γ := x.α * (M 0 1) ^ 2 + x.β * M 0 1 * M 1 1 + x.γ * (M 1 1) ^ 2
    r := M 1 1 * x.r - M 0 1 * x.s
    s := -(M 1 0) * x.r + M 0 0 * x.s }

def orbitClass (C D : ℤ) (x : FormData) : Set FormData :=
  {y : FormData | admissible C D y ∧
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      sl2Determinant M = 1 ∧ transformed M x = y}

def orbitSets (C D : ℤ) : Set (Set FormData) :=
  {s : Set FormData | ∃ x : FormData, admissible C D x ∧ s = orbitClass C D x}

def roots (C : ℤ) : Set ℤ :=
  {m : ℤ | 0 ≤ m ∧ m < 2 * C ∧ ∃ k : ℤ, m ^ 2 = 1 + 4 * C * k}

def claim_1 : Prop :=
  ∀ C D : ℤ, 0 < C → D < 0 →
    ∃ F : roots C → Set FormData,
      (∀ r : roots C, F r ∈ orbitSets C D) ∧
      Function.Injective F ∧
      (∀ s : Set FormData, s ∈ orbitSets C D ↔ ∃ r : roots C, F r = s)

end Audit.A2892s74
