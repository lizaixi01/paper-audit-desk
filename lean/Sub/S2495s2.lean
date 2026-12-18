import Audit.A2495
import Audit.A2495s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2495s2

open Function

private def step (p q : ℕ) (x : ZMod q) : ZMod q := (p : ZMod q) * x

private theorem step_iterate (p q : ℕ) (x : ZMod q) (i : ℕ) :
    (step p q)^[i] x = (p : ZMod q) ^ i * x := by
  induction i with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ i ih => rw [Function.iterate_succ_apply', ih, step, pow_succ', mul_assoc]

private theorem cycle_mod (p q e i : ℕ) :
    IsPeriodicPt (step p q) i (e : ZMod q) ↔ p ^ i * e ≡ e [MOD q] := by
  change (step p q)^[i] (e : ZMod q) = (e : ZMod q) ↔ _
  rw [step_iterate]
  change (p : ZMod q) ^ i * (e : ZMod q) = (e : ZMod q) ↔ _
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]

private theorem pow_gt_one (p m : ℕ) (hp : Nat.Prime p) (hm : 0 < m) :
    1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'

private theorem periodic_by_dimension (p m e : ℕ) (hp : Nat.Prime p) (hm : 0 < m) :
    IsPeriodicPt (step p (p ^ m - 1)) m (e : ZMod (p ^ m - 1)) := by
  let q := p ^ m - 1
  have heq : p ^ m = q + 1 := (Nat.sub_add_cancel (pow_gt_one p m hp hm).le).symm
  have hc := congrArg (fun n : ℕ => (n : ZMod q)) heq
  rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add] at hc
  change (step p q)^[m] (e : ZMod q) = (e : ZMod q)
  rw [step_iterate]
  change (p : ZMod q) ^ m * (e : ZMod q) = (e : ZMod q)
  rw [← Nat.cast_pow, hc, one_mul]

private theorem size_iff_period (p m e l : ℕ) (hp : Nat.Prime p) (hm : 0 < m) :
    Audit.A2495.isCycCosetSize p m e l ↔
      l = minimalPeriod (step p (p ^ m - 1)) (e : ZMod (p ^ m - 1)) := by
  let q := p ^ m - 1
  let x : ZMod q := e
  let d := minimalPeriod (step p q) x
  have hd : 0 < d := (periodic_by_dimension p m e hp hm).minimalPeriod_pos hm
  have hdper := isPeriodicPt_minimalPeriod (step p q) x
  unfold Audit.A2495.isCycCosetSize
  change (0 < l ∧ p ^ l * e ≡ e [MOD q] ∧
    ∀ k : ℕ, 0 < k → k < l → ¬ (p ^ k * e ≡ e [MOD q])) ↔ l = d
  constructor
  · rintro ⟨hl, h, hmin⟩
    have hle : d ≤ l := ((cycle_mod p q e l).mpr h).minimalPeriod_le hl
    exact ((not_lt.mp fun hlt => hmin d hd hlt ((cycle_mod p q e d).mp hdper))).antisymm hle
  · rintro rfl
    exact ⟨hd, (cycle_mod p q e d).mp hdper,
      fun k hk hkd hp => hkd.not_ge (((cycle_mod p q e k).mpr hp).minimalPeriod_le hk)⟩

private theorem coset_card (p m e : ℕ) (hp : Nat.Prime p) (hm : 0 < m) :
    (Audit.A2495s2.cyclotomicCoset p m e).card =
      minimalPeriod (step p (p ^ m - 1)) (e : ZMod (p ^ m - 1)) := by
  let q := p ^ m - 1
  let x : ZMod q := e
  let d := minimalPeriod (step p q) x
  letI : NeZero q := ⟨(Nat.sub_pos_of_lt (pow_gt_one p m hp hm)).ne'⟩
  let value := fun s => ZMod.val ((step p q)^[s] x)
  have hd : 0 < d := (periodic_by_dimension p m e hp hm).minimalPeriod_pos hm
  have hdq : d ≤ p^m := (minimalPeriod_le_card.trans_eq (ZMod.card q)).trans (Nat.sub_le _ _)
  have hv (i : ℕ) : value i = (e * p ^ i) % q := by
    unfold value
    rw [step_iterate, mul_comm]
    change ((e : ZMod q) * (p : ZMod q) ^ i).val = _
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
  have hset : (Finset.range (p^m)).image value = (Finset.range d).image value := by
    ext y
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i % d, Finset.mem_range.mpr (Nat.mod_lt _ hd),
        congrArg ZMod.val ((isPeriodicPt_minimalPeriod (step p q) x).iterate_mod_apply i)⟩
    · rintro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hdq), rfl⟩
  have hi : Set.InjOn value (Finset.range d : Set ℕ) := by
    intro i hi j hj h
    exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (ZMod.val_injective q h)
  unfold Audit.A2495s2.cyclotomicCoset
  change ((Finset.range (p^m)).image (fun i => (e * p ^ i) % q)).card = d
  rw [← Finset.image_congr (s := Finset.range (p^m)) (fun i _ => hv i), hset,
    Finset.card_image_of_injOn hi, Finset.card_range]


private theorem bound_cast (p m : ℕ) (hp : Nat.Prime p) (hm : 0 < m) :
    ((p^m-2 : ℕ) : ℤ) = ((p : ℤ)^m - 1) - 1 := by
  have htwo : 2 ≤ p^m := Nat.succ_le_of_lt (pow_gt_one p m hp hm)
  rw [Nat.cast_sub htwo, Nat.cast_pow, sub_sub]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2495.claim_2 ↔ Audit.A2495s2.claim_1 := by
  unfold Audit.A2495.claim_2 Audit.A2495s2.claim_1 Audit.A2495s2.ellSize
  constructor
  · intro h p m i hp hm hi hb
    have hle : i.toNat ≤ p^m-2 := by
      apply Int.ofNat_le.mp
      rw [Int.toNat_of_nonneg hi,bound_cast p m hp hm]
      exact hb
    rw [coset_card p m i.toNat hp hm]
    exact h p m i.toNat _ hp hm hle ((size_iff_period p m i.toNat _ hp hm).mpr rfl)
  · intro h p m i l hp hm hi hl
    have hb : (i : ℤ) ≤ ((p : ℤ)^m-1)-1 := by
      rw [← bound_cast p m hp hm]
      exact Int.ofNat_le.mpr hi
    have hd := h p m (i:ℤ) hp hm (Int.ofNat_nonneg i) hb
    rw [Int.toNat_natCast,coset_card p m i hp hm] at hd
    rw [(size_iff_period p m i l hp hm).mp hl]
    exact hd

end Sub.S2495s2
