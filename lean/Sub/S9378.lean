import Mathlib
import Audit.A3830

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9378

open Audit.A3830

theorem prove_claim_1 : claim_1 := by
  intro s p e K N R h
  obtain ⟨hs, hinj, hprime, he, hK, hlcm, hN⟩ := h
  have hKpos : 0 < K := by
    rw [hK]
    exact Finset.prod_pos (fun i _ => pow_pos (hprime i).1.pos _)
  haveI : NeZero K := ⟨hKpos.ne'⟩
  have hpair : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).Pairwise
      (Function.onFun Nat.Coprime (fun i => p i ^ e i)) := by
    intro i _ j _ hij
    have hne : p i ≠ p j := fun hh => hij (hinj hh)
    have hcop : Nat.Coprime (p i) (p j) :=
      (Nat.coprime_primes (hprime i).1 (hprime j).1).mpr hne
    exact hcop.pow (e i) (e j)
  have hcar : ArithmeticFunction.carmichael K =
      Finset.univ.lcm (fun i => Nat.totient (p i ^ e i)) := by
    rw [hK, ArithmeticFunction.carmichael_finsetProd hpair]
    apply Finset.lcm_congr rfl
    intro i _
    exact ArithmeticFunction.carmichael_pow_of_prime_ne_two (e i) (hprime i).1 (hprime i).2
  have hexp : Monoid.exponent (ZMod K)ˣ = N * R := by
    rw [← ArithmeticFunction.carmichael_eq_exponent' K, hcar, hlcm]
  have hRpos : 0 < R := by
    have hpos : 0 < Finset.univ.lcm (fun i => Nat.totient (p i ^ e i)) := by
      apply Nat.pos_of_ne_zero
      rw [Finset.lcm_ne_zero_iff]
      intro i _
      exact (Nat.totient_pos.mpr (pow_pos (hprime i).1.pos _)).ne'
    rw [hlcm] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
    (G := (ZMod K)ˣ) Monoid.ExponentExists.of_finite
  refine ⟨g ^ (Monoid.exponent (ZMod K)ˣ / N), ?_⟩
  rw [← hg]
  apply orderOf_pow_orderOf_div
  · rw [hg, hexp]
    exact Nat.mul_ne_zero (by omega) hRpos.ne'
  · rw [hg, hexp]
    exact Dvd.intro R rfl

end Sub.S9378
