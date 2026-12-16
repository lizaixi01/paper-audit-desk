import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Max
import Audit.A4832
import Audit.A4832s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4855

theorem extremes (n : ℕ) (hn : 1 < n) :
    ∃ q p : ℕ, Audit.A4832.extremeFactors n q p := by
  have nz : n ≠ 0 := by omega
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have ne : n.primeFactors.Nonempty := ⟨r, hr.mem_primeFactors hd nz⟩
  have lo := Nat.mem_primeFactors.mp (Finset.min'_mem n.primeFactors ne)
  have hi := Nat.mem_primeFactors.mp (Finset.max'_mem n.primeFactors ne)
  exact ⟨n.primeFactors.min' ne, n.primeFactors.max' ne, hn,
    ⟨hi.1, hi.2.1, fun _ hx dx => Finset.le_max' _ _ (hx.mem_primeFactors dx nz)⟩,
    lo.1, lo.2.1, fun _ hx dx => Finset.min'_le _ _ (hx.mem_primeFactors dx nz)⟩

theorem sameMass (n : ℕ) [NeZero n] :
    Audit.A4832.mass (Audit.A4832.Cn n) = Audit.A4832s11.massCyclic n := by
  simp only [Audit.A4832.mass, Audit.A4832.Cn, Audit.A4832s11.massCyclic,
    finsum_eq_sum_of_fintype, one_div]

theorem solution : Audit.A4832.claim_11 ↔ Audit.A4832s11.claim_1 := by
  constructor
  · intro h n nz hn t l ht hl
    obtain ⟨q,p,hf⟩ := extremes n hn
    rw [← sameMass]
    exact h n q p t l hf ht hl
  · intro h n q p t l hf ht hl
    have hn : 1 < n := hf.1
    letI : NeZero n := ⟨by omega⟩
    rw [sameMass]
    exact h n hn t l ht hl

end Sub.S4855
