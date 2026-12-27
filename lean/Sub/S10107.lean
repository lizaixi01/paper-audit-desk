import Audit.A10055
import Audit.A10055s3
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10107

open Polynomial Audit.A10055 Audit.A10055s3
open scoped Classical

lemma boundLen (m : ℕ) : 2*m+1 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

lemma evenLen (m : ℕ) : 2 ∣ 3^m - 1 := by
  obtain ⟨k,hk⟩ := (show Odd (3^m) from (show Odd (3:ℕ) from ⟨1, rfl⟩).pow)
  exact ⟨k, by omega⟩

lemma rootEquiv {F : Type} [Field F] [Fintype F] {m : ℕ}
    (hf : Fintype.card F = 3^m) (u : Fˣ) :
    (∀ v : Fˣ, v ∈ Subgroup.zpowers u) ↔ IsPrimitiveRoot (u : F) (length3 m) := by
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_units]
  have hu : Nat.card Fˣ = length3 m := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hf]; rfl
  rw [← hu]
  constructor
  · exact orderOf_eq_card_of_forall_mem_zpowers
  · intro h v
    have ht : Subgroup.zpowers u = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rwa [Nat.card_zpowers]
    exact ht.ge (Subgroup.mem_top _)

lemma separateRoots {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m e : ℕ} (hm : 0 < m) (he : 2 ∣ e) {a : F} (ha : IsPrimitiveRoot a (length3 m)) :
    IsCoprime (minpoly (ZMod 3) a) (minpoly (ZMod 3) (a^e)) := by
  have hint : IsIntegral (ZMod 3) a := Algebra.IsIntegral.isIntegral _
  apply (minpoly.irreducible hint).coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨k,hk⟩ := evenLen m
  obtain ⟨j,hj⟩ := he
  have hk' : length3 m = 2*k := hk
  have hkpos := boundLen m
  have hp : (a^e)^k = 1 := by
    rw [← pow_mul, show e*k = length3 m*j by rw [hk',hj]; ring, pow_mul, ha.pow_eq_one, one_pow]
  have dv : minpoly (ZMod 3) (a ^ e) ∣ (X ^ k - 1 : (ZMod 3)[X]) := by
    rw [minpoly.dvd_iff]
    simp [hp]
  have dq := minpoly.dvd_iff.mp (hd.trans dv)
  have hq : a ^ k = 1 := by simpa [sub_eq_zero] using dq
  have hn := ha.dvd_of_pow_eq_one k hq
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) (by omega : k < length3 m)) hn

lemma castVal {F : Type} [Field F] [Algebra (ZMod 3) F] (c : ZMod 3) :
    algebraMap (ZMod 3) F c = (c.val : F) := by
  rw [← map_natCast (algebraMap (ZMod 3) F), ZMod.natCast_zmod_val]

lemma wordEquiv {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m e : ℕ} (hm : 0 < m) (he : 2 ∣ e) {u : Fˣ}
    (ha : IsPrimitiveRoot (u : F) (length3 m)) (c : Fin (length3 m) → ZMod 3) :
    Audit.A10055s3.code F (u : F) m e c ↔ inTernaryCode u (e : ℤ) c := by
  have cp := separateRoots hm he ha
  unfold Audit.A10055s3.code inTernaryCode
  rw [show (∀ t : (ZMod 3)[X], minpoly (ZMod 3) (u:F) * minpoly (ZMod 3) ((u:F)^e) ∣ t ↔
      minpoly (ZMod 3) (u:F) ∣ t ∧ minpoly (ZMod 3) ((u:F)^e) ∣ t) from
      fun _ => ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun h => cp.mul_dvd h.1 h.2⟩]
  rw [minpoly.dvd_iff, minpoly.dvd_iff]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, castVal,
    zpow_natCast, Units.val_pow_eq_pow_val]

def evalWord {F : Type} [Field F] [Algebra (ZMod 3) F]
    (n : ℕ) (x : F) : (Fin n → ZMod 3) →ₗ[ZMod 3] F where
  toFun c := ∑ i : Fin n, (algebraMap (ZMod 3) F (c i)) * x ^ i.val
  map_add' := by
    intro c d
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, RingHom.id_apply,
      Algebra.smul_def, Finset.mul_sum]

lemma dimWord {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m e : ℕ} (hm : 0 < m) (he : 2 ∣ e) {u : Fˣ}
    (ha : IsPrimitiveRoot (u : F) (length3 m)) :
    hasCodeParams u (e:ℤ) m ↔ hasParams F (u:F) m e := by
  let S := LinearMap.ker (evalWord (length3 m) (u : F)) ⊓
    LinearMap.ker (evalWord (length3 m) ((u ^ (e:ℤ) : Fˣ) : F))
  have hs : ∀ c, c ∈ S ↔ inTernaryCode u (e:ℤ) c := by
    intro c
    simp only [S, Submodule.mem_inf, LinearMap.mem_ker, evalWord, LinearMap.coe_mk,
      AddHom.coe_mk, castVal, inTernaryCode]
  have hd (V : Submodule (ZMod 3) (Fin (length3 m) → ZMod 3))
      (hv : ∀ c, c ∈ V ↔ inTernaryCode u (e:ℤ) c) :
      Nat.card {c // Audit.A10055s3.code F (u:F) m e c} = 3 ^ Module.finrank (ZMod 3) V := by
    letI := Fintype.ofFinite V
    let equiv : {c // Audit.A10055s3.code F (u:F) m e c} ≃ V :=
      Equiv.subtypeEquivRight (fun c => (wordEquiv hm he ha c).trans (hv c).symm)
    rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K:=ZMod 3),
      ZMod.card]
  constructor
  · rintro ⟨⟨V,hv,hfin⟩,hmin,⟨c,hc,_,hw⟩⟩
    refine ⟨?_, ?_, fun d h => hmin d ((wordEquiv hm he ha d).mp h),
      c, (wordEquiv hm he ha c).mpr hc, hw⟩
    · unfold length3
      have := boundLen m
      omega
    · exact (hd V hv).trans (congrArg (fun i : ℕ => 3^i) hfin)
  · rintro ⟨_,hcard,hmin,⟨c,hc,hw⟩⟩
    refine ⟨⟨S,hs,?_⟩, fun d h => hmin d ((wordEquiv hm he ha d).mpr h),
      c, (wordEquiv hm he ha c).mp hc, ?_, hw⟩
    · exact Nat.pow_right_injective (by decide : 2 ≤ 3) ((hd S hs).symm.trans hcard)
    · intro h
      subst c
      change (Finset.univ.filter (fun _ : Fin (length3 m) => (0:ZMod 3) ≠ 0)).card = 4 at hw
      simp at hw

lemma oddThree (k : ℕ) : ∃ j : ℕ, 3^(2*k+1) = 4*j+3 := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨9*j+6,?_⟩
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add, hj]
    ring

lemma evenIndex {m e : ℕ} (ho : Odd m) (he : e + 3 = (3^m - 1)/2) :
    2 ∣ e ∧ 3 ≤ m := by
  obtain ⟨k,hk⟩ := ho
  obtain ⟨j,hj⟩ := oddThree k
  rw [← hk] at hj
  have hm : m ≠ 1 := by
    rintro rfl
    norm_num at he
  omega

theorem solution : Audit.A10055.claim_3 ↔ Audit.A10055s3.claim_1 := by
  constructor
  · intro h m e hm ho he hidx F _ _ _ a hf ha hr
    let u := Units.mk0 a ha
    have hgen := (rootEquiv hf u).mpr hr
    obtain ⟨heven,hm3⟩ := evenIndex ho hidx
    have hpar := h m ho hm3 F hf u hgen
    change hasCodeParams u (↑((3^m-1)/2:ℕ) - 3) m at hpar
    rw [show (↑((3^m-1)/2:ℕ) - 3 : ℤ) = (e:ℤ) by omega] at hpar
    exact (dimWord (m:=m) (u:=u) hm heven hr).mp hpar
  · intro h m ho hm _ F _ _ hf u hgen
    letI : CharP F 3 := charP_of_card_eq_prime_pow hf
    letI : Algebra (ZMod 3) F := ZMod.algebra F 3
    have hr := (rootEquiv hf u).mp hgen
    let e : ℕ := (3^m - 1)/2 - 3
    have hlo : 3^3 ≤ (3:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
    have ht : 0 < e := by unfold e; omega
    have hidx : e + 3 = (3^m-1)/2 := by unfold e; omega
    change hasCodeParams u (↑((3^m-1)/2:ℕ) - 3) m
    rw [show (↑((3^m-1)/2:ℕ) - 3 : ℤ) = (e:ℤ) by omega]
    exact (dimWord (m:=m) (by omega) (evenIndex ho hidx).1 hr).mpr
      (h m e (by omega) ho ht hidx F (u:F) hf u.ne_zero hr)

end Sub.S10107
