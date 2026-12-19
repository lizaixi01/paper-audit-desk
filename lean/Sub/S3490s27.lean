import Mathlib
import Audit.A3490
import Audit.A3490s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s27

set_option maxHeartbeats 100000 in
theorem energy_card (m N : ℕ) (S : Finset (Fin N → ZMod 3)) :
    Audit.A3490.additiveEnergy m S = Nat.card {p : (Fin m → S) × (Fin m → S) //
      ∑ i : Fin m, (p.1 i).val = ∑ i : Fin m, (p.2 i).val} := by
  classical
  unfold Audit.A3490.additiveEnergy
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3490.claim_27 ↔ Audit.A3490s27.claim_1 := by
  unfold Audit.A3490.claim_27 Audit.A3490s27.claim_1
  constructor
  · intro h m hm
    obtain ⟨C, hC, hc⟩ := h m hm
    refine ⟨C, hC, ?_⟩
    intro N d k hN S hd hk hr
    rw [← energy_card]
    exact hc N hN S d k hd (by omega)
  · intro h m hm
    obtain ⟨C, hC, hc⟩ := h m hm
    refine ⟨C, hC, ?_⟩
    intro N hN S d k hd hr
    rw [energy_card]
    exact hc N d k hN S hd (by omega) (by omega)

end Sub.S3490s27
