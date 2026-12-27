import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s25

def sixCoeff (i : Fin 6) : ℕ :=
  14 + 3 * (i : ℕ)

def denumerant (n : ℕ) : ℕ :=
  Fintype.card {x : Fin 6 → Fin (n + 1) //
    (Finset.univ : Finset (Fin 6)).sum
      (fun i => sixCoeff i * (x i : ℕ)) = n}

noncomputable def weightedSum (mu p : ℕ) (z : ℂ) : ℂ :=
  tsum (fun n : ℕ =>
    if denumerant n ≤ p then z ^ n * (n : ℂ) ^ mu else (0 : ℂ))

def claim_1 : Prop :=
  weightedSum 5 0 ((4 : ℂ) + (3 : ℂ) * Complex.I) =
    (58604955584641578954030966530484875253297329000101560480 : ℂ) -
      (69984733631939902694215153740002368436325991046609895240 : ℂ) * Complex.I

end Audit.A2787s25
