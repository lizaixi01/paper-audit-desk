import Mathlib
import Audit.A3830

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9445

open Audit.A3830 Finset

theorem auxKgt {s : ℕ} {p e : Fin s → ℕ} {K N R : ℕ}
    (hstd : StdHyp s p e K N R) : 1 < K := by
  obtain ⟨hs, hinj, hprime, he, hK, hlcm, hN⟩ := hstd
  have hi : Fin s := ⟨0, hs⟩
  have hfac : 3 ≤ p hi ^ e hi := by
    have hp := (hprime hi).1
    have hp2 := (hprime hi).2
    have hp3 : 3 ≤ p hi := by
      have h2 := hp.two_le
      omega
    calc 3 ≤ p hi := hp3
      _ = p hi ^ 1 := by ring
      _ ≤ p hi ^ e hi := Nat.pow_le_pow_right (by omega) (he hi)
  have hprod : p hi ^ e hi ≤ ∏ i, p i ^ e i := by
    apply Finset.single_le_prod (f := fun i => p i ^ e i)
    · intro i _
      exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (by
        have hp := (hprime i).1
        have h2 := hp.two_le
        omega))
    · exact Finset.mem_univ hi
  rw [hK]
  exact lt_of_lt_of_le (by omega) hprod

theorem auxCoprime {K : ℕ} {b : ℤ} (hb0 : b ≠ 0)
    (hb : b.natAbs < K.minFac) : Nat.Coprime b.natAbs K := by
  by_contra hcop
  have hgcdpos : 0 < Nat.gcd b.natAbs K :=
    Nat.gcd_pos_of_pos_left K (Int.natAbs_pos.mpr hb0)
  have hgcd2 : 2 ≤ Nat.gcd b.natAbs K := by
    unfold Nat.Coprime at hcop
    omega
  set q := (Nat.gcd b.natAbs K).minFac with hqdef
  have hqprime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvdgcd : q ∣ Nat.gcd b.natAbs K := Nat.minFac_dvd _
  have hqdvdK : q ∣ K := dvd_trans hqdvdgcd (Nat.gcd_dvd_right _ _)
  have hqdvdb : q ∣ b.natAbs := dvd_trans hqdvdgcd (Nat.gcd_dvd_left _ _)
  have hminle : K.minFac ≤ q :=
    Nat.minFac_le_of_dvd hqprime.two_le hqdvdK
  have hqleb : q ≤ b.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hb0) hqdvdb
  omega

theorem prove_claim_3 : claim_3 := by
  intro s p e K N R hstd α hαord
  have hKgt : 1 < K := auxKgt hstd
  have hN : 2 ≤ N := hstd.2.2.2.2.2.2
  haveI : NeZero K := ⟨by omega⟩
  haveI : NeZero N := ⟨by omega⟩
  intro a b ha1 ha2 ha0 hb1 hb2 x y hx hy
  set A : ℕ := (a : ZMod N).val with hAdef
  have hAlt : A < N := ZMod.val_lt _
  have hAne : A ≠ 0 := by
    intro hA0
    have haZ : (a : ZMod N) = 0 := by
      apply ZMod.val_injective N
      show (a : ZMod N).val = (0 : ZMod N).val
      rw [← hAdef, hA0]
      simp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at haZ
    obtain ⟨t, ht⟩ := haZ
    have ht0 : t = 0 := by
      by_contra htne
      have h1 : (N : ℤ) ≤ |(N : ℤ) * t| := by
        have hNpos : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
        rw [abs_mul, abs_of_pos hNpos]
        have ht1 : 1 ≤ |t| := Int.one_le_abs htne
        nlinarith
      rw [← ht] at h1
      have h2 : |a| < (N : ℤ) := abs_lt.mpr ⟨ha1, ha2⟩
      linarith
    rw [ht0, mul_zero] at ht
    exact ha0 ht
  have hpowval : ∀ z : ZMod N,
      (α : ZMod K) ^ (z + (a : ZMod N)).val =
        (α : ZMod K) ^ z.val * (α : ZMod K) ^ A := by
    intro z
    have hmodeq : (z + (a : ZMod N)).val ≡ z.val + A [MOD N] := by
      have h := ZMod.val_add z (a : ZMod N)
      show (z + (a : ZMod N)).val ≡ z.val + (a : ZMod N).val [MOD N]
      rw [h]
      exact Nat.mod_modEq _ _
    have hunit : α ^ (z + (a : ZMod N)).val = α ^ (z.val + A) := by
      rw [pow_eq_pow_iff_modEq, hαord]
      exact hmodeq
    have hcast := congrArg (fun u : (ZMod K)ˣ => (u : ZMod K)) hunit
    simp only [Units.val_pow_eq_pow_val] at hcast
    rw [hcast, pow_add]
  set c : ZMod K := (α : ZMod K) ^ A - 1 with hcdef
  have hdiff : ∀ z : ZMod N,
      (α : ZMod K) ^ (z + (a : ZMod N)).val - (α : ZMod K) ^ z.val =
        (α : ZMod K) ^ z.val * c := by
    intro z
    rw [hpowval z, hcdef]
    ring
  rw [hdiff x] at hx
  rw [hdiff y] at hy
  have hb0 : b ≠ 0 := by
    intro hbz
    rw [hbz] at hx
    simp only [Int.cast_zero] at hx
    have hc0 : c = 0 := by
      have hunit : IsUnit ((α : ZMod K) ^ x.val) := by
        have h := Units.isUnit (α ^ x.val)
        rwa [Units.val_pow_eq_pow_val] at h
      exact (IsUnit.mul_right_eq_zero hunit).mp hx
    have hαA : (α : ZMod K) ^ A = 1 := by
      rw [hcdef] at hc0
      exact eq_of_sub_eq_zero hc0
    have hunitA : α ^ A = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hαA]
      rfl
    have hNdvd : N ∣ A := by
      have h := (orderOf_dvd_iff_pow_eq_one).mpr hunitA
      rwa [hαord] at h
    have hAle : N ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hAne) hNdvd
    omega
  have hbnatabs : b.natAbs < K.minFac := by
    have h1 : |b| < (K.minFac : ℤ) := by
      rw [abs_lt]
      constructor <;> linarith
    omega
  have hcop : Nat.Coprime b.natAbs K := auxCoprime hb0 hbnatabs
  have hbunit : IsUnit (b : ZMod K) := by
    have hnat : IsUnit ((b.natAbs : ℕ) : ZMod K) :=
      (ZMod.isUnit_iff_coprime b.natAbs K).mpr hcop
    by_cases hbnn : 0 ≤ b
    · have hbeq : (b : ZMod K) = ((b.natAbs : ℕ) : ZMod K) := by
        have hbint : b = (b.natAbs : ℤ) := by omega
        nth_rewrite 1 [hbint]
        simp only [Int.cast_natCast]
      rw [hbeq]
      exact hnat
    · have hbeq : (b : ZMod K) = -((b.natAbs : ℕ) : ZMod K) := by
        have h : b = -(b.natAbs : ℤ) := by omega
        nth_rewrite 1 [h]
        simp only [Int.cast_neg, Int.cast_natCast]
      rw [hbeq]
      exact hnat.neg
  have hcunit : IsUnit c := by
    have hunitx : IsUnit ((α : ZMod K) ^ x.val) := by
      have h := Units.isUnit (α ^ x.val)
      rwa [Units.val_pow_eq_pow_val] at h
    obtain ⟨v, hv⟩ := hunitx
    obtain ⟨w, hw⟩ := hbunit
    refine ⟨v⁻¹ * w, ?_⟩
    have hcast : (((v⁻¹ * w : (ZMod K)ˣ)) : ZMod K) =
        ((v⁻¹ : (ZMod K)ˣ) : ZMod K) * (b : ZMod K) := by
      rw [Units.val_mul, hw]
    have heq : ((v : (ZMod K)ˣ) : ZMod K) * (((v⁻¹ * w : (ZMod K)ˣ)) : ZMod K) =
        ((v : (ZMod K)ˣ) : ZMod K) * c := by
      rw [hcast, ← mul_assoc, ← Units.val_mul, mul_inv_cancel]
      simp only [Units.val_one, one_mul]
      rw [← hx, hv]
    have h2 := congrArg (fun z : ZMod K => ((v⁻¹ : (ZMod K)ˣ) : ZMod K) * z) heq
    simp only [← mul_assoc] at h2
    have hvv : ((v⁻¹ : (ZMod K)ˣ) : ZMod K) * ((v : (ZMod K)ˣ) : ZMod K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]
      rfl
    rw [hvv, one_mul, one_mul] at h2
    exact h2
  obtain ⟨u, hu⟩ := hcunit
  have hxy : (α : ZMod K) ^ x.val = (α : ZMod K) ^ y.val := by
    have heq : (α : ZMod K) ^ x.val * c = (α : ZMod K) ^ y.val * c := by
      rw [hx, hy]
    rw [← hu] at heq
    have h2 := congrArg (fun z : ZMod K => z * ((u⁻¹ : (ZMod K)ˣ) : ZMod K)) heq
    simp only [mul_assoc] at h2
    have huu : ((u : (ZMod K)ˣ) : ZMod K) * ((u⁻¹ : (ZMod K)ˣ) : ZMod K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]
      rfl
    rw [huu, mul_one, mul_one] at h2
    exact h2
  have hunitxy : α ^ x.val = α ^ y.val := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hxy
  have hmodeq : x.val ≡ y.val [MOD N] := by
    have h := (pow_eq_pow_iff_modEq).mp hunitxy
    rwa [hαord] at h
  have hvaleq : x.val = y.val := by
    have hxlt : x.val < N := ZMod.val_lt x
    have hylt : y.val < N := ZMod.val_lt y
    exact Nat.ModEq.eq_of_lt_of_lt hmodeq hxlt hylt
  exact ZMod.val_injective N hvaleq

end Sub.S9445
