import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3048s1

def detPoly (x : Fin 5 → ℝ) : ℝ :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let u := x 4
  2 * a^2 * c - 2 * a^2 * u + 4 * a * b * d - 2 * b^2 * c - 2 * b^2 * u - c^2 * u - d^2 * u + u^3

def hypersurfaceH : Set (Fin 5 → ℝ) := {x | detPoly x = 0}

def basePoint : Fin 5 → ℝ := fun i => if i = 4 then 1 else 0

def tCoeff (x : Fin 5 → ℝ) (k : ℤ) : ℂ :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let u := x 4
  if k = 0 then (u : ℂ)
  else if k = 1 then (a : ℂ) + (b : ℂ) * Complex.I
  else if k = (-1 : ℤ) then (a : ℂ) - (b : ℂ) * Complex.I
  else if k = 2 then (c : ℂ) + (d : ℂ) * Complex.I
  else if k = (-2 : ℤ) then (c : ℂ) - (d : ℂ) * Complex.I
  else (0 : ℂ)

def toeplitzMat (x : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => tCoeff x ((i.val : ℤ) - (j.val : ℤ))

def positiveConeO : Set (Fin 5 → ℝ) :=
  {x | ∀ v : Fin 3 → ℂ, (0 : ℝ) ≤ ∑ i : Fin 3, ∑ j : Fin 3,
    (star (v i) * toeplitzMat x i j * v j).re}

def openComponentOfBase : Set (Fin 5 → ℝ) :=
  ⋃₀ {C : Set (Fin 5 → ℝ) | C ⊆ Set.univ \ hypersurfaceH ∧ IsConnected C ∧ basePoint ∈ C}

def claim_1 : Prop :=
  closure openComponentOfBase = positiveConeO

end Audit.A3048s1
