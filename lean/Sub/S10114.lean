import Audit.A10055
import Audit.A10055s2
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10114

open Polynomial Audit.A10055 Audit.A10055s2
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
    Audit.A10055s2.code F (u : F) m e c ↔ inTernaryCode u (e : ℤ) c := by
  have cp := separateRoots hm he ha
  unfold Audit.A10055s2.code inTernaryCode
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
      Nat.card {c // Audit.A10055s2.code F (u:F) m e c} = 3 ^ Module.finrank (ZMod 3) V := by
    letI := Fintype.ofFinite V
    let equiv : {c // Audit.A10055s2.code F (u:F) m e c} ≃ V :=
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

abbrev PairPos (n : ℕ) := ↥(Finset.univ.powersetCard 2 : Finset (Finset (Fin n)))
abbrev PairErr (n : ℕ) := Σ s : PairPos n, (↥(s.val) → (ZMod 3)ˣ)

lemma twoPos {n : ℕ} (s : PairPos n) : s.val.card = 2 :=
  (Finset.mem_powersetCard.mp s.property).2

lemma pairCount (n : ℕ) : Fintype.card (PairErr n) = 4 * n.choose 2 := by
  unfold PairErr
  rw [Fintype.card_sigma]
  have he (s : PairPos n) : Fintype.card (↥s.val → (ZMod 3)ˣ) = 4 := by
    rw [Fintype.card_fun, Fintype.card_units, ZMod.card, Fintype.card_coe, twoPos]
    decide
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  unfold PairPos
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_comm]

def pairVect {n : ℕ} (p : PairErr n) (i : Fin n) : ZMod 3 :=
  if h : i ∈ p.1.val then (p.2 ⟨i,h⟩ : ZMod 3) else 0

lemma pairNz {n : ℕ} (p : PairErr n) (i : Fin n) : pairVect p i ≠ 0 ↔ i ∈ p.1.val := by
  unfold pairVect
  by_cases hi : i ∈ p.1.val
  · rw [dite_eq_left hi]
    exact iff_of_true (Units.ne_zero _) hi
  · rw [dite_eq_right hi]
    exact iff_of_false (not_not.mpr rfl) hi

lemma pairInject {n : ℕ} : Function.Injective (@pairVect n) := by
  rintro ⟨s,f⟩ ⟨t,g⟩ h
  have hst : s = t := by
    apply Subtype.ext
    apply Finset.ext
    intro i
    exact (pairNz ⟨s,f⟩ i).symm.trans (by rw [h]; exact pairNz ⟨t,g⟩ i)
  subst t
  have hfg : f = g := by
    funext j
    apply Units.ext
    have he := congrFun h j.val
    simpa only [pairVect, dite_eq_left j.property] using he
  rw [hfg]

lemma pairDistance {n : ℕ} (p q : PairErr n) : hammingWeight (pairVect q - pairVect p) ≤ 4 := by
  have sub : (Finset.univ.filter fun j => (pairVect q - pairVect p) j ≠ 0) ⊆
      p.1.val ∪ q.1.val := by
    intro i hi
    by_contra h
    have hn := (Finset.mem_filter.mp hi).2
    have hq : pairVect q i = 0 := by
      by_contra hq
      exact h (Finset.mem_union.mpr (Or.inr ((pairNz q i).mp hq)))
    have hp : pairVect p i = 0 := by
      by_contra hp
      exact h (Finset.mem_union.mpr (Or.inl ((pairNz p i).mp hp)))
    exact hn (by change pairVect q i - pairVect p i = 0; rw [hq,hp,sub_self])
  unfold hammingWeight
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by rw [twoPos,twoPos]))

lemma packingBound {m : ℕ} (hm : 5 ≤ m) :
    3^(length3 m) < 3^(length3 m - 2*m) * (4 * (length3 m).choose 2) := by
  have hlow : 3^5 ≤ (3:ℕ)^m := Nat.pow_le_pow_right (by decide) hm
  have heq : 3^m = length3 m + 1 := by unfold length3; omega
  have hm' := boundLen m
  have hu : 3^(2*m) < 4 * (length3 m).choose 2 := by
    rw [mul_comm 2 m, pow_mul, heq, Nat.choose_two_right]
    generalize length3 m = n at *
    have hn : 6 ≤ n := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 6+k-1 = 5+k by omega]
    have hq := Nat.mod_add_div ((6+k)*(5+k)) 2
    have hlt := Nat.mod_lt ((6+k)*(5+k)) (by decide : (2:ℕ)>0)
    nlinarith
  calc
    3^(length3 m) = 3^(length3 m - 2*m) * 3^(2*m) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2*m ≤ length3 m)]
    _ < _ := Nat.mul_lt_mul_of_pos_left hu (by positivity)

lemma sphereA {m : ℕ} (hm : 5 ≤ m) : sphereExcludesFive m := by
  apply (packingBound hm).trans_le
  exact Nat.mul_le_mul_left _ (by omega)

lemma sphereB {m : ℕ} (hm : 5 ≤ m) : isSpherePackingOptimal m := by
  intro C hC
  letI := Fintype.ofFinite C
  let f : C × PairErr (3^m-1) → (Fin (3^m-1) → ZMod 3) :=
    fun p => p.1.val + pairVect p.2
  have hnot : ¬Function.Injective f := by
    intro hin
    have hc := Fintype.card_le_of_injective f hin
    rw [Fintype.card_prod, pairCount, Module.card_eq_pow_finrank (K:=ZMod 3),
      Fintype.card_fun, ZMod.card, Fintype.card_fin, hC] at hc
    exact (packingBound hm).not_ge hc
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨⟨a,p⟩,⟨b,q⟩,h,hd⟩ := hnot
  change a.val + pairVect p = b.val + pairVect q at h
  have heq : a.val - b.val = pairVect q - pairVect p := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (pairVect q)]
    exact h
  refine ⟨a.val - b.val, C.sub_mem a.property b.property, ?_, ?_⟩
  · intro eq0
    have hab : a = b := Subtype.ext (sub_eq_zero.mp eq0)
    subst b
    have hpq := pairInject (add_left_cancel h)
    exact hd (by rw [hpq])
  · rw [heq]
    exact pairDistance p q

lemma idxEven {m : ℕ} (hp : Nat.Prime m) (hm : 5 ≤ m) (h : ℕ) :
    2 ∣ (3^(m-1)-1)/2 + 3^h + 1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have h4 (j : ℕ) : ∃ b : ℕ, 3^(2*j) = 4*b+1 := by
    induction j with
    | zero => exact ⟨0,rfl⟩
    | succ j ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨9*b+2,?_⟩
      rw [show 2*(j+1) = 2*j+2 by omega, pow_add, hb]
      ring
  obtain ⟨b,hb⟩ := h4 k
  rw [show m-1 = 2*k by omega, hb]
  have := evenLen h
  have := boundLen h
  omega

lemma idxCast (m h : ℕ) :
    ((↑((3^(m-1)-1)/2 + 3^h + 1:ℕ)) : ℤ) = ((3:ℤ)^(m-1)-1)/2 + 3^h+1 := by
  have hp : 1 ≤ 3^(m-1) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hh : (3:ℤ)^(m-1) = ↑((3:ℕ)^(m-1)) := by rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [hh]
  omega

theorem solution : Audit.A10055.claim_2 ↔ Audit.A10055s2.claim_1 := by
  constructor
  · intro H m h hp hm hh hc _ F _ _ _ a hf ha hr
    let u := Units.mk0 a ha
    have hgen := (rootEquiv hf u).mpr hr
    have hpar := H m h hp hm hh (by omega) F hf u hgen
    refine ⟨(dimWord (m:=m) (u:=u) (by omega) (idxEven hp hm h) hr).mp ?_, sphereA hm⟩
    rw [idxCast]
    exact hpar.1
  · intro H m h hp hm hh hc _ F _ _ hf u hgen
    letI : CharP F 3 := charP_of_card_eq_prime_pow hf
    letI : Algebra (ZMod 3) F := ZMod.algebra F 3
    have hr := (rootEquiv hf u).mp hgen
    have hpar := H m h hp hm hh (by omega) F (u:F) hf u.ne_zero hr
    have ht := (dimWord (m:=m) (by omega) (idxEven hp hm h) hr).mpr hpar.1
    rw [idxCast] at ht
    exact ⟨ht, sphereB hm⟩

end Sub.S10114
