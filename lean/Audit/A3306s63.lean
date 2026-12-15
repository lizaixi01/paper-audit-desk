import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s63

noncomputable def lehmerEulerSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if 3 ∣ n then 1 / (n.factorial : ℚ) else 0)

noncomputable def lehmerEuler (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * (PowerSeries.coeff n (Ring.inverse lehmerEulerSeries))

noncomputable def genLehmerEulerSeries (r α : ℕ) : PowerSeries ℚ :=
  Ring.inverse (PowerSeries.mk (fun n => if r ∣ n then 1 / (n.factorial : ℚ) else 0)) ^ α

noncomputable def genLehmerEuler (r n α : ℕ) : ℚ :=
  (n.factorial : ℚ) * (PowerSeries.coeff n (genLehmerEulerSeries r α))

def claim_1 : Prop := ∀ n : ℕ, lehmerEuler n = genLehmerEuler 1 n 1

end Audit.A3306s63
