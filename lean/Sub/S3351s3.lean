import Mathlib
import Audit.A3351
import Audit.A3351s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3351s3

open Finset

def digit {q : ℕ} [NeZero q] (a : ZMod q) : Fin q := ⟨a.val,ZMod.val_lt a⟩

set_option maxHeartbeats 100000 in
theorem phase_bridge {q : ℕ} [NeZero q] (a b : ZMod q) :
    Audit.A3351s3.rootPhase q (digit a) (digit b) = (Audit.A3351.xi q) ^ (a-b).val := by
  have hm : (((a-b).val:ℕ):ℤ) = ((a.val:ℤ)-b.val) % q := by
    rw [← ZMod.val_intCast]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  let t : ℤ := ((a.val:ℤ)-b.val)/(q:ℤ)
  have ht : (a.val:ℤ)-b.val = ((a-b).val:ℤ) + (q:ℤ)*t := by
    rw [hm]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold Audit.A3351s3.rootPhase Audit.A3351.xi
  rw [← Complex.exp_nat_mul]
  change Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((a.val:ℤ)-b.val:ℤ):ℂ)/(q:ℂ)) = _
  rw [ht]
  push_cast
  have he : 2*(Real.pi:ℂ)*Complex.I*((((a-b).val:ℂ))+(q:ℂ)*(t:ℂ))/(q:ℂ) =
      (a-b).val * (2*(Real.pi:ℂ)*Complex.I/(q:ℂ)) + (t:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    field_simp <;> ring
  rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

set_option maxHeartbeats 100000 in
theorem row_corr {q : ℕ} [NeZero q] (L : ℕ) (a b : ℕ → ZMod q) (shift : ℤ) :
    (∑ i : Fin L, ∑ j : Fin L, if (j.val:ℤ)=(i.val:ℤ)+shift then
      Audit.A3351s3.rootPhase q (digit (a i.val)) (digit (b j.val)) else 0) =
      Audit.A3351.corr a b L shift := by
  classical
  rw [← Fintype.sum_prod_type (f := fun p : Fin L × Fin L =>
    if (p.2.val:ℤ)=(p.1.val:ℤ)+shift then
      Audit.A3351s3.rootPhase q (digit (a p.1.val)) (digit (b p.2.val)) else 0),← Finset.sum_filter]
  unfold Audit.A3351.corr
  by_cases h : 0 ≤ shift
  · rw [if_pos h]
    unfold Audit.A3351.corrPos
    have ht := Int.toNat_of_nonneg h
    refine Finset.sum_bij' (fun p _ => p.1.val)
      (fun i hi => (⟨i,by have := Finset.mem_range.mp hi; omega⟩,
        ⟨i+shift.toNat,by have := Finset.mem_range.mp hi; omega⟩)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by have := p.2.isLt; omega)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [Nat.cast_add]; omega⟩
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      exact Prod.ext rfl (Fin.ext (by change p.1.val+shift.toNat=p.2.val; omega))
    · intro i hi; rfl
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hj : p.2.val=p.1.val+shift.toNat := by omega
      rw [← hj]
      exact phase_bridge _ _
  · rw [if_neg h]
    have ht := Int.toNat_of_nonneg (show 0 ≤ -shift by omega)
    refine Finset.sum_bij' (fun p _ => p.2.val)
      (fun i hi => (⟨i+(-shift).toNat,by have := Finset.mem_range.mp hi; omega⟩,
        ⟨i,by have := Finset.mem_range.mp hi; omega⟩)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by have := p.1.isLt; omega)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [Nat.cast_add]; omega⟩
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      exact Prod.ext (Fin.ext (by change p.2.val+(-shift).toNat=p.1.val; omega)) rfl
    · intro i hi; rfl
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hj : p.1.val=p.2.val+(-shift).toNat := by omega
      rw [← hj]
      exact phase_bridge _ _

set_option maxHeartbeats 100000 in
theorem corr_bridge {q N L : ℕ} [NeZero q] (a b : Fin N → ℕ → ZMod q) (shift : ℤ) :
    Audit.A3351s3.correlation q N L (fun r i => digit (a r i.val)) (fun r i => digit (b r i.val)) shift =
      Audit.A3351.corrSet a b L shift := by
  unfold Audit.A3351s3.correlation Audit.A3351.corrSet
  exact Finset.sum_congr rfl (fun r _ => row_corr L (a r) (b r) shift)

set_option maxHeartbeats 100000 in
theorem family_bridge {q M N L Z : ℕ} [NeZero q] (hZ : 0 < Z)
    (A : Fin M → Fin N → ℕ → ZMod q) :
    Audit.A3351.IsZCCS A L Z ↔
      Audit.A3351s3.ZFamily q M N L Z (fun i r t => digit (A i r t.val)) := by
  classical
  unfold Audit.A3351.IsZCCS Audit.A3351s3.ZFamily
  constructor
  · rintro ⟨h1,h2,h3⟩ i j t ht
    rw [corr_bridge]
    by_cases hij : i=j
    · subst j
      by_cases hz : t=0
      · subst t
        rw [if_pos ⟨rfl,rfl⟩,h1]
        push_cast
        rfl
      · rw [if_neg (fun he => hz he.2)]
        exact h2 i t hz ht
    · rw [if_neg (fun he => hij he.1)]
      exact h3 i j hij t ht
  · intro h
    refine ⟨fun i => ?_,fun i t ht hz => ?_,fun i j hij t ht => ?_⟩
    · have he := h i i 0 (by simpa only [Int.natAbs_zero] using hZ)
      rw [corr_bridge,if_pos ⟨rfl,rfl⟩] at he
      push_cast
      exact he
    · have he := h i i t hz
      rw [corr_bridge,if_neg (fun hh => ht hh.2)] at he
      exact he
    · have he := h i j t ht
      rw [corr_bridge,if_neg (fun hh => hij hh.1)] at he
      exact he

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3351.claim_3 ↔ Audit.A3351s3.claim_1 := by
  classical
  unfold Audit.A3351.claim_3 Audit.A3351s3.claim_1
  constructor
  · intro h q M N L Z hq hM hN hL hZ A hA
    letI : NeZero q := ⟨hq.ne'⟩
    let B : Fin M → Fin N → ℕ → ZMod q := fun i r t => if ht : t<L then (A i r ⟨t,ht⟩).val else 0
    have hB : (fun (i : Fin M) (r : Fin N) (t : Fin L) => digit (B i r t.val)) = A := by
      funext i r t
      apply Fin.ext
      simp only [digit,B,dif_pos t.isLt]
      exact ZMod.val_natCast_of_lt (A i r t).isLt
    exact h q M N L Z hq hN hL hZ B ((family_bridge hZ B).mpr (hB.symm ▸ hA))
  · intro h q M N L Z hq hN hL hZ A hA
    letI : NeZero q := ⟨hq.ne'⟩
    by_cases he : M=0
    · subst M
      exact Nat.zero_le _
    · exact h q M N L Z hq (Nat.pos_of_ne_zero he) hN hL hZ _
        ((family_bridge hZ A).mp hA)

end Sub.S3351s3
