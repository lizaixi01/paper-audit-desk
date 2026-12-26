import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s2

def sqNorm6 (x : Fin 6 → ℝ) : ℝ :=
  (x (0 : Fin 6)) ^ (2 : ℕ) + (x (1 : Fin 6)) ^ (2 : ℕ) +
    (x (2 : Fin 6)) ^ (2 : ℕ) + (x (3 : Fin 6)) ^ (2 : ℕ) +
    (x (4 : Fin 6)) ^ (2 : ℕ) + (x (5 : Fin 6)) ^ (2 : ℕ)

def sqDist6 (x y : Fin 6 → ℝ) : ℝ :=
  sqNorm6 (x - y)

def e1six : Fin 6 → ℝ :=
  fun i => if i = (0 : Fin 6) then (1 : ℝ) else (0 : ℝ)

def complexVec6 (z : ℂ) : Fin 6 → ℝ :=
  fun i =>
    if i = (0 : Fin 6) then z.re
    else if i = (1 : Fin 6) then z.im
    else (0 : ℝ)

noncomputable def f2_two (z : ℂ) : ℝ :=
  (1 / (Real.pi ^ (3 : ℕ))) *
    MeasureTheory.integral MeasureTheory.volume
      (fun x : Fin 6 → ℝ =>
        1 / ((sqNorm6 x) ^ (2 : ℕ) *
          (sqDist6 x e1six) ^ (2 : ℕ) *
          (sqDist6 x (complexVec6 z)) ^ (2 : ℕ)))

def claim_1 : Prop :=
  ∀ z : ℂ, z ≠ (0 : ℂ) → z ≠ (1 : ℂ) →
    (f2_two z : ℂ) =
      1 / (z * star z * (z - (1 : ℂ)) * (star z - (1 : ℂ)))

end Audit.A3410s2
