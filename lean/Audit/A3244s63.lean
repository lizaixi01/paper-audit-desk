import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s63

noncomputable def lehmerEulerBase (r : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => if r ∣ n then 1 / (n.factorial : ℂ) else 0)

noncomputable def lehmerEulerW (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (lehmerEulerBase 3)⁻¹

noncomputable def lehmerEulerWOrder (r α n : ℕ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n ((lehmerEulerBase r)⁻¹ ^ α)

def claim_1 : Prop := ∀ n : ℕ, lehmerEulerW n = lehmerEulerWOrder 1 1 n

end Audit.A3244s63
