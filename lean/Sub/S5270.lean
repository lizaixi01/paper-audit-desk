import Mathlib
import Audit.A4832
import Audit.A4832s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5270

private lemma mass_eq_invOrderSum (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = Audit.A4832s20.invOrderSum G := by
  unfold Audit.A4832.mass Audit.A4832s20.invOrderSum
  rw [finsum_eq_sum_of_fintype]
  congr 1
  ext x
  rw [one_div]

theorem solution : Audit.A4832.claim_20 ↔ Audit.A4832s20.claim_1 := by
  constructor
  · intro h p hp hp3
    haveI : NeZero p := ⟨by omega⟩
    haveI : NeZero (p ^ 2) := ⟨by
      have hp0 : 0 < p := by omega
      positivity⟩
    have hspec := h p hp hp3
    rw [mass_eq_invOrderSum (Multiplicative (ZMod p) × Multiplicative (ZMod p)),
      mass_eq_invOrderSum (Multiplicative (ZMod (p ^ 2)))] at hspec
    exact hspec
  · intro h p hp hp3
    haveI : NeZero p := ⟨by omega⟩
    haveI : NeZero (p ^ 2) := ⟨by
      have hp0 : 0 < p := by omega
      positivity⟩
    have hspec := h p hp hp3
    rw [← mass_eq_invOrderSum (Multiplicative (ZMod p) × Multiplicative (ZMod p)),
      ← mass_eq_invOrderSum (Multiplicative (ZMod (p ^ 2)))] at hspec
    exact hspec

end Sub.S5270
