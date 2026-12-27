import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s2

noncomputable def q_series : PowerSeries ℚ := PowerSeries.X

noncomputable def H_series (n : ℕ) : PowerSeries ℚ :=
  Finset.prod (Finset.Icc 1 n)
    (fun i => (1 + q_series ^ i) * Ring.inverse (1 - q_series ^ i))

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    Finset.sum (Finset.Icc (0 : ℕ) n)
      (fun k =>
        2 * (-(q_series ^ (n + 1))) ^ k *
          Ring.inverse (1 + q_series ^ k) *
          H_series k * Ring.inverse (H_series n))
    = Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ))
        (fun k => (-q_series) ^ (Int.natAbs k ^ 2))

end Audit.A3345s2
