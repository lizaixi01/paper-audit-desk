import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s29

def quadraticFieldElements : Set ℝ :=
  {x | ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 2}

def claim_1 : Prop :=
  LinearIndependent ℚ (fun b : Fin 2 => if b = 0 then (1 : ℝ) else Real.sqrt 2) ∧
    Submodule.span ℚ (Set.range (fun b : Fin 2 =>
      if b = 0 then (1 : ℝ) else Real.sqrt 2)) = quadraticFieldElements

end Audit.A3914s29
