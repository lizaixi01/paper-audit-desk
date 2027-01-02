import Mathlib
import Audit.A3722
import Audit.A3722s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3722s7

private lemma exists_lt_pow_mod_eq (n x k : ℕ) (hn : n % 2 = 1) :
    ∃ r < n, (x * 2 ^ r) % n = (x * 2 ^ k) % n := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcop : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_le : orderOf u ≤ n := by
    calc orderOf u ≤ Fintype.card (ZMod n)ˣ := orderOf_le_card_univ
      _ ≤ Fintype.card (ZMod n) := Fintype.card_le_of_injective Units.val Units.val_injective
      _ = n := ZMod.card n
  refine ⟨k % orderOf u, lt_of_lt_of_le (Nat.mod_lt k hord_pos) hord_le, ?_⟩
  have hpow : (u : ZMod n) ^ (k % orderOf u) = (u : ZMod n) ^ k := by
    have := pow_mod_orderOf u k
    exact congrArg Units.val this
  have hval : ((x * 2 ^ (k % orderOf u) : ℕ) : ZMod n) = ((x * 2 ^ k : ℕ) : ZMod n) := by
    push_cast
    simpa [u, ZMod.coe_unitOfCoprime] using congrArg ((x : ZMod n) * ·) hpow
  exact (ZMod.natCast_eq_natCast_iff' _ _ n).1 hval

private lemma isCosetLeader_iff (n x : ℕ) (hn : n % 2 = 1) :
    Audit.A3722.isCosetLeader 2 n x ↔ Audit.A3722s7.IsCosetLeader n x := by
  have hn_pos : 0 < n := by omega
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    rintro y ⟨_, k, rfl⟩
    obtain ⟨r, hr, heq⟩ := exists_lt_pow_mod_eq n x k hn
    have hmem : (2 ^ k * x) % n ∈ Audit.A3722.cycCoset 2 n x := by
      simp only [Audit.A3722.cycCoset, Finset.mem_image, Finset.mem_range]
      exact ⟨r, hr, by rw [heq, mul_comm]⟩
    exact hmin _ hmem
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    intro y hy
    simp only [Audit.A3722.cycCoset, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨k, _, rfl⟩ := hy
    exact hmin _ ⟨Nat.mod_lt _ hn_pos, k, by rw [mul_comm]⟩

theorem solution : Audit.A3722.claim_7 ↔ Audit.A3722s7.claim_1 := by
  constructor
  · intro h t ht
    have hodd : (2 ^ (2 * t + 1) + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_succ, Nat.mul_mod_left, zero_add]
    have ht' := h t ht
    simpa [Audit.A3722.s3_d1, Audit.A3722.s3_d2, Audit.A3722.s3_d3, Audit.A3722.s3_d4,
      Audit.A3722.s3_d5, isCosetLeader_iff _ _ hodd] using ht'
  · intro h t ht
    have hodd : (2 ^ (2 * t + 1) + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_succ, Nat.mul_mod_left, zero_add]
    have ht' := h t ht
    simpa [Audit.A3722.s3_d1, Audit.A3722.s3_d2, Audit.A3722.s3_d3, Audit.A3722.s3_d4,
      Audit.A3722.s3_d5, isCosetLeader_iff _ _ hodd] using ht'

end Sub.S3722s7
