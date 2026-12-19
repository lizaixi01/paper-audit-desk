import Mathlib
import Audit.A4832
import Audit.A4832s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s28

set_option maxHeartbeats 100000 in
theorem massCast28 (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = (Audit.A4832s28.orderSum G : ℝ) := by
  unfold Audit.A4832.mass Audit.A4832s28.orderSum
  rw [finsum_eq_sum_of_fintype]
  push_cast
  simp only [one_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_28 ↔ Audit.A4832s28.claim_1 := by
  unfold Audit.A4832.claim_28 Audit.A4832s28.claim_1 Audit.A4832.greatestFactor Audit.A4832s28.greatestPrime
  constructor
  · intro h G _ _ n hn p hc ho hnc hp hratio _
    have hr : Audit.A4832.mass (Audit.A4832.Cn n) / Audit.A4832.mass G ≤ 1 / ((p : ℝ) - 1) := by
      unfold Audit.A4832s28.cyclicSum at hratio
      rw [massCast28 G, massCast28 (Multiplicative (ZMod n))]
      exact_mod_cast hratio
    have ht := h G n p 0 n (Nat.card_eq_fintype_card.trans hc) hnc ho hp
      (by rw [pow_zero,one_mul]) ho.coprime_two_left hr
    have hR : (2:ℝ)/3 ≤ 1 / ((p:ℝ)-1) := by
      simpa only [Nat.cast_zero,add_zero] using ht
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact hR
  · intro h G _ _ n p t l hc hnc ho hp hn hl hr
    have t0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ v =>
        have hd : 2 ∣ n := by
          refine ⟨2^v*l,?_⟩
          rw [hn,pow_succ]
          ring
        exact ((Nat.prime_two.coprime_iff_not_dvd.mp ho.coprime_two_left) hd).elim
    subst t
    letI := Fintype.ofFinite G
    have hc' : Fintype.card G = n := Nat.card_eq_fintype_card.symm.trans hc
    letI : NeZero n := ⟨by rw [← hc']; exact Fintype.card_ne_zero⟩
    have hratio : Audit.A4832s28.cyclicSum n / Audit.A4832s28.orderSum G ≤ 1 / ((p : ℚ) - 1) := by
      unfold Audit.A4832s28.cyclicSum
      rw [massCast28 G,massCast28 (Multiplicative (ZMod n))] at hr
      exact_mod_cast hr
    have hp3 : 3 ≤ p := by
      have hp2 := hp.1.two_le
      by_contra hh
      have peq : p = 2 := by omega
      exact (Nat.prime_two.coprime_iff_not_dvd.mp ho.coprime_two_left) (peq ▸ hp.2.1)
    have hpQ : (3:ℚ) ≤ p := by exact_mod_cast hp3
    have hdQ : 0 < (p:ℚ)-1 := by linarith
    have hb : 1 / ((p:ℚ)-1) ≤ (2:ℚ)/3 := by
      apply (div_le_iff₀ hdQ).mpr
      linarith
    have ht := h G n p hc' ho hnc hp hratio (hratio.trans hb)
    have hR := (Rat.cast_le (K:=ℝ)).mpr ht
    push_cast at hR
    simpa only [Nat.cast_zero,add_zero] using hR

end Sub.S4832s28
