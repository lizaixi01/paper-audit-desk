import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s63

def PositiveNat : Type := {x : ℕ // 0 < x}

noncomputable def lehmerSeries (r : PositiveNat) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    if r.val ∣ n then ((Nat.factorial n : ℂ))⁻¹ else 0

noncomputable def lehmerEulerNumber (n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * (lehmerSeries ⟨3, by decide⟩).coeff n

noncomputable def generalizedLehmerEulerNumber
    (r : PositiveNat) (α : PositiveNat) (n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * (((lehmerSeries r)⁻¹) ^ α.val).coeff n

def claim_1 : Prop :=
  ∀ n : ℕ,
    lehmerEulerNumber n =
      generalizedLehmerEulerNumber ⟨1, by decide⟩ ⟨1, by decide⟩ n

end Audit.A3306s63
