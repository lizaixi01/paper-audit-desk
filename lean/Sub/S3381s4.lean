import Audit.A3381
import Audit.A3381s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3381s4

open scoped Classical

theorem colour_readback {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) :
    Audit.A3381s4.properColourings G q = Audit.A3381.coloringCount G q := by
  unfold Audit.A3381s4.properColourings Audit.A3381.coloringCount
  rw [Nat.card_eq_fintype_card]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3381.claim_4 ↔ Audit.A3381s4.claim_1 := by
  unfold Audit.A3381.claim_4 Audit.A3381s4.claim_1 Audit.A3381.StrictChrom Audit.A3381.NoInternalZeros
  constructor
  · intro h n G a hpoly
    exact h n G a (fun q => by
      rw [← colour_readback G q]
      exact (hpoly q).symm)
  · intro h n G a hpoly
    exact h n G a (fun q => by
      rw [colour_readback G q]
      exact (hpoly q).symm)

end Sub.S3381s4
