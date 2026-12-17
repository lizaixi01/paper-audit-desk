import Audit.A2495
import Audit.A2495s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2495s3

open Function

private def step (q : ℕ) (x : ZMod q) : ZMod q := 3 * x

private theorem step_iterate (q : ℕ) (x : ZMod q) (i : ℕ) :
    (step q)^[i] x = (3 : ZMod q) ^ i * x := by
  induction i with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ i ih => rw [Function.iterate_succ_apply', ih, step, pow_succ', mul_assoc]

private theorem cycle_mod (q e i : ℕ) :
    IsPeriodicPt (step q) i (e : ZMod q) ↔ 3 ^ i * e ≡ e [MOD q] := by
  change (step q)^[i] (e : ZMod q) = (e : ZMod q) ↔ _
  rw [step_iterate]
  change ((3 : ℕ) : ZMod q) ^ i * (e : ZMod q) = (e : ZMod q) ↔ _
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]

private theorem pow_gt_one {m : ℕ} (hm : 0 < m) : 1 < (3 : ℕ) ^ m :=
  one_lt_pow₀ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hm.ne'

private theorem periodic_by_dimension (m e : ℕ) (hm : 0 < m) :
    IsPeriodicPt (step (3 ^ m - 1)) m (e : ZMod (3 ^ m - 1)) := by
  let q := 3 ^ m - 1
  have heq : (3 : ℕ) ^ m = q + 1 := (Nat.sub_add_cancel (pow_gt_one hm).le).symm
  have hc := congrArg (fun n : ℕ => (n : ZMod q)) heq
  rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add] at hc
  change (step q)^[m] (e : ZMod q) = (e : ZMod q)
  rw [step_iterate]
  change ((3 : ℕ) : ZMod q) ^ m * (e : ZMod q) = (e : ZMod q)
  rw [← Nat.cast_pow, hc, one_mul]

private theorem size_iff_period (m e l : ℕ) (hm : 0 < m) :
    Audit.A2495.isCycCosetSize 3 m e l ↔
      l = minimalPeriod (step (3 ^ m - 1)) (e : ZMod (3 ^ m - 1)) := by
  let q := 3 ^ m - 1
  let x : ZMod q := e
  let d := minimalPeriod (step q) x
  have hd : 0 < d := (periodic_by_dimension m e hm).minimalPeriod_pos hm
  have hdper := isPeriodicPt_minimalPeriod (step q) x
  unfold Audit.A2495.isCycCosetSize
  change (0 < l ∧ 3 ^ l * e ≡ e [MOD q] ∧
    ∀ k : ℕ, 0 < k → k < l → ¬ (3 ^ k * e ≡ e [MOD q])) ↔ l = d
  constructor
  · rintro ⟨hl, h, hmin⟩
    have hle : d ≤ l := ((cycle_mod q e l).mpr h).minimalPeriod_le hl
    exact ((not_lt.mp fun hlt => hmin d hd hlt ((cycle_mod q e d).mp hdper))).antisymm hle
  · rintro rfl
    exact ⟨hd, (cycle_mod q e d).mp hdper,
      fun k hk hkd hp => hkd.not_ge (((cycle_mod q e k).mpr hp).minimalPeriod_le hk)⟩

private theorem coset_card (m e : ℕ) (hm : 0 < m) :
    (Audit.A2495s3.cyclotomicCoset m e).card =
      minimalPeriod (step (3 ^ m - 1)) (e : ZMod (3 ^ m - 1)) := by
  let q := 3 ^ m - 1
  let x : ZMod q := e
  let d := minimalPeriod (step q) x
  letI : NeZero q := ⟨(Nat.sub_pos_of_lt (pow_gt_one hm)).ne'⟩
  let value := fun s => ZMod.val ((step q)^[s] x)
  have hd : 0 < d := (periodic_by_dimension m e hm).minimalPeriod_pos hm
  have hdq : d ≤ q := minimalPeriod_le_card.trans_eq (ZMod.card q)
  have hv (i : ℕ) : value i = (e * 3 ^ i) % q := by
    unfold value
    rw [step_iterate, mul_comm]
    change ((e : ZMod q) * ((3 : ℕ) : ZMod q) ^ i).val = _
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
  have hset : (Finset.range q).image value = (Finset.range d).image value := by
    ext y
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i % d, Finset.mem_range.mpr (Nat.mod_lt _ hd),
        congrArg ZMod.val ((isPeriodicPt_minimalPeriod (step q) x).iterate_mod_apply i)⟩
    · rintro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hdq), rfl⟩
  have hi : Set.InjOn value (Finset.range d : Set ℕ) := by
    intro i hi j hj h
    exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (ZMod.val_injective q h)
  unfold Audit.A2495s3.cyclotomicCoset
  change ((Finset.range q).image (fun i => (e * 3 ^ i) % q)).card = d
  rw [← Finset.image_congr (s := Finset.range q) (fun i _ => hv i), hset,
    Finset.card_image_of_injOn hi, Finset.card_range]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2495.claim_3 ↔ Audit.A2495s3.claim_1 := by
  unfold Audit.A2495.claim_3 Audit.A2495s3.claim_1
  constructor
  · intro first m e hm he hg
    have hl := (size_iff_period m e _ hm).mpr rfl
    exact (coset_card m e hm).trans (first m e _ hm he hg hl)
  · intro second m e l hm he hg h
    exact ((size_iff_period m e l hm).mp h).trans ((coset_card m e hm).symm.trans (second m e hm he hg))

end Sub.S2495s3
