import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s63

open PowerSeries

noncomputable def innerSum (r : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => if r ∣ n then (1 : ℂ) / (n.factorial : ℂ) else 0)

noncomputable def W (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * ((innerSum 3)⁻¹).coeff n

noncomputable def Wgen (r α n : ℕ) : ℂ :=
  (n.factorial : ℂ) * (((innerSum r) ^ α)⁻¹).coeff n

def claim_1 : Prop := ∀ n : ℕ, W n = Wgen 1 1 n

end Audit.A3921s63
