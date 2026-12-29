import Mathlib
import Audit.A2892

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10983

open Audit.A2892

theorem twUnit (h x : ℤ) (hh : h ∣ (24:ℤ)) (hx : IsCoprime x h) : h ∣ x^2-1 := by
  have hz : ∀ y : ZMod 24, y^3*(y^2-1) = 0 := by decide
  apply (hx.pow_left (m := 3)).symm.dvd_of_dvd_mul_left
  apply hh.trans
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp
  rw [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_pow, Int.cast_one]
  exact hz _

theorem twCalc (h r a b c d : ℤ) (hh : h ∣ (24:ℤ))
    (hdet : a*d-r*b*c=1) (ht : h ∣ a*c-b*d) :
    h ∣ a^2 + r*c^2 - (d^2 + r*b^2) ∧ h ∣ d*c-a*b := by
  obtain ⟨z,hz⟩ := ht
  let x := a^2-r*b^2
  have hcop : IsCoprime x h := by
    refine ⟨d^2-r*c^2,r*h*z^2,?_⟩
    unfold x
    linear_combination (a*d-r*b*c+1)*hdet - r*(a*c-b*d+h*z)*hz
  obtain ⟨w,hw⟩ := twUnit h x hh hcop
  have ha : x*d-a = h*(r*b*z) := by
    unfold x
    linear_combination a*hdet + r*b*hz
  have hb : x*c-b = h*(a*z) := by
    unfold x
    linear_combination b*hdet + a*hz
  constructor
  · refine ⟨w*(d^2-r*c^2) - r*b*z*(x*d+a) + r*a*z*(x*c+b),?_⟩
    linear_combination (d^2-r*c^2)*hw - (x*d+a)*ha + r*(x*c+b)*hb
  · refine ⟨-w*d*c + r*b*z*x*c + a*(a*z),?_⟩
    linear_combination -(d*c)*hw + (x*c)*ha + a*hb

theorem twProps (n h : ℤ) (hn : mxQhyp n h) (A : MxM) (ha : mxTwist n h A) :
    h ∣ A.a^2 + (n/h)*(A.c/(n/h))^2 - (A.d^2 + (n/h)*A.b^2) ∧
    h ∣ A.d * (A.c/(n/h)) - A.a*A.b := by
  apply twCalc _ _ _ _ _ _ hn.2.2.2.1 _ ha.2
  rw [mul_right_comm (n/h),Int.mul_ediv_cancel' ha.1.2,mul_comm A.c]
  exact ha.1.1

theorem twGroup (n h : ℤ) (hn : mxQhyp n h) : mxGroup (mxTwist n h) := by
  let r := n / h
  have hr : r ≠ 0 := by
    intro e
    have he : h * r = n := Int.mul_ediv_cancel' hn.2.2.1
    rw [e, mul_zero] at he
    exact hn.1.ne he
  refine ⟨?_, ?_, ?_⟩
  · simp [mxTwist, mxGamma, mxSL, mxId]
  · intro A ha
    refine ⟨⟨?_, dvd_neg.mpr ha.1.2⟩, ?_⟩
    · change A.d * A.a - -A.b * -A.c = 1
      rw [neg_mul_neg, mul_comm A.d]
      exact ha.1.1
    · change h ∣ A.d * (-A.c / r) - -A.b * A.a
      rw [Int.neg_ediv_of_dvd ha.1.2,
        show A.d * -(A.c / r) - -A.b * A.a = -(A.d * (A.c / r) - A.a*A.b) by ring]
      exact dvd_neg.mpr (twProps n h hn A ha).2
  · intro A B ha hb
    let c := A.c / r
    let z := B.c / r
    have hc : A.c = r*c := (Int.mul_ediv_cancel' ha.1.2).symm
    have hz : B.c = r*z := (Int.mul_ediv_cancel' hb.1.2).symm
    have he : (mxComp A B).c = r * (c*B.a + A.d*z) := by
      change A.c*B.a + A.d*B.c = _
      rw [hc, hz]
      ring
    refine ⟨⟨?_, ⟨_, he⟩⟩, ?_⟩
    · change (A.a*B.a+A.b*B.c)*(A.c*B.b+A.d*B.d) -
        (A.a*B.b+A.b*B.d)*(A.c*B.a+A.d*B.c) = 1
      calc
        _ = (A.a*A.d-A.b*A.c)*(B.a*B.d-B.b*B.c) := by ring
        _ = 1 := by
          have ad : A.a*A.d-A.b*A.c = 1 := ha.1.1
          have bd : B.a*B.d-B.b*B.c = 1 := hb.1.1
          rw [ad, bd, one_mul]
    · change h ∣ (A.a*B.a+A.b*B.c)*((mxComp A B).c/r) -
        (A.a*B.b+A.b*B.d)*(A.c*B.b+A.d*B.d)
      rw [Int.ediv_eq_of_eq_mul_right hr he, hc, hz]
      have h₁ : h ∣ A.a*c - A.b*A.d := ha.2
      have h₂ : h ∣ B.a^2 + r*z^2 - (B.d^2 + r*B.b^2) := (twProps n h hn B hb).1
      have h₃ : h ∣ B.a*z - B.b*B.d := hb.2
      have hd := dvd_add (dvd_add
        (dvd_mul_of_dvd_left h₁ (B.a^2 - r*B.b^2))
        (dvd_mul_of_dvd_right h₂ (A.b*A.d)))
        (dvd_mul_of_dvd_right h₃ (A.a*A.d+r*A.b*c))
      convert hd using 1
      ring

theorem twAct (n h C D : ℤ) (hn : mxQhyp n h) (hc : 0 < C) (hd : D < 0) :
    mxAction (mxTwist n h) (mxMarked n h C D) := by
  let N := n/h
  have hN : 0 < N := Int.ediv_pos_of_pos_of_dvd hn.1 hn.2.1.le hn.2.2.1
  have ord (t : MxT) (ht : t ∈ mxMarked n h C D) :
      ∃ E : ℤ, 0 < E ∧ t ∈ mxOrd N E D := by
    obtain ⟨hf,hl,hD,hnf,hny,hxy,_,hval⟩ := ht
    have hv : 0 < mxVal t :=
      pos_of_mul_pos_right (show 0 < h*mxVal t by rwa [hval]) hn.2.1.le
    have hdiv : N ∣ mxVal t :=
      dvd_add (dvd_add (dvd_mul_of_dvd_left hnf _) (dvd_mul_of_dvd_right hny _))
        (dvd_mul_of_dvd_right (dvd_pow hny (by decide)) _)
    exact ⟨mxVal t/N, Int.ediv_pos_of_pos_of_dvd hv hN.le hdiv,
      hf,hl,hD,hnf,hny,hxy,(Int.mul_ediv_cancel' hdiv).symm⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨E,hE,ho⟩ := ord t ht
    exact (prove_claim_76 N E D hN hE hd).1 t ho
  · intro t ht A ha
    obtain ⟨E,hE,ho⟩ := ord t ht
    obtain ⟨hf,hl,hD,hnf,hny,hxy,_⟩ :=
      (prove_claim_76 N E D hN hE hd).2.1 t ho A ha.1
    obtain ⟨_,_,_,hF,_,_,hm,hv⟩ := ht
    refine ⟨hf,hl,hD,hnf,hny,hxy,?_,by rw [(mxActs t A ha.1.1).2,hv]⟩
    let r := t.f / N
    let s := A.c / N
    have hr : N*r = t.f := Int.mul_ediv_cancel' hF
    have hs : N*s = A.c := Int.mul_ediv_cancel' ha.1.2
    have hq : (mxAct t A).f/N = r*A.a^2 + t.g*A.a*s + t.l*N*s^2 := by
      apply Int.ediv_eq_of_eq_mul_right hN.ne'
      change t.f*A.a^2+t.g*A.a*A.c+t.l*A.c^2 = _
      rw [← hr,← hs]
      ring
    have he : (mxAct t A).l - (mxAct t A).f/N =
        (t.l-r)*(A.d^2-N*s^2) - r*(A.a^2+N*s^2-(A.d^2+N*A.b^2)) -
          t.g*(A.a*s-A.b*A.d) := by
      rw [hq]
      change t.f*A.b^2+t.g*A.b*A.d+t.l*A.d^2 - _ = _
      rw [← hr]
      ring
    change h ∣ (mxAct t A).l - (mxAct t A).f/N
    rw [he]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hm _)
      (dvd_mul_of_dvd_right (twProps n h hn A ha).1 _)) (dvd_mul_of_dvd_right ha.2 _)
  · intro t ht A B ha hb
    obtain ⟨E,hE,ho⟩ := ord t ht
    exact (prove_claim_76 N E D hN hE hd).2.2 t ho A B ha.1 hb.1

-- [REPAIR] L1110-L1118: use coordinates y'=y/h and Q'(x,y')=Q(x,h*y')/h.
-- This turns the matrix entries b/h,n*c into b,(n/h)*c. The value condition
-- is h*Q'(r,n'*s)=C as printed, independently of the separate L1111-L1112
-- assertion for h=1. The congruence for b at L1125 is read as b=ell*c
-- modulo h, as in L1129, and is proved directly from the determinant.
theorem prove_claim_78 : claim_78 := by
  intro n h C D hn hc hd
  exact ⟨twGroup n h hn,twAct n h C D hn hc hd⟩

theorem dvProd (e : ℝ) (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (_hs : ∀ p ∈ S, Nat.Prime p)
    (f : ℕ → ℝ) (hf : ∀ p ∈ S, 1 ≤ f p) (hb : ∀ p : ℕ, Nat.Prime p → ∀ a : ℕ,
      (a:ℝ)+1 ≤ (if p ∈ S then f p else 1) * (p:ℝ)^(e*a)) :
    (n.divisors.card:ℝ) ≤ (∏ p ∈ S, f p) * (n:ℝ)^e := by
  have expand (s : Finset ℕ) : ∏ p ∈ s, (p:ℝ)^(e*n.factorization p) =
      (↑(∏ p ∈ s, p ^ n.factorization p):ℝ)^e := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s h ih =>
      rw [Finset.prod_insert h, Finset.prod_insert h, Nat.cast_mul, Nat.cast_pow,
        Real.mul_rpow (by positivity) (by positivity), ih, mul_comm e,
        Real.rpow_natCast_mul (by positivity)]
  have major (s : Finset ℕ) (hs : s ⊆ S) : 1 ≤ ∏ p ∈ s, f p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s h ih =>
      rw [Finset.prod_insert h]
      exact one_le_mul_of_one_le_of_one_le (hf p (hs (by simp)))
        (ih ((Finset.subset_insert _ _).trans hs))
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  have bd (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      ∏ p ∈ s, ((n.factorization p:ℝ)+1) ≤
      ∏ p ∈ s, ((if p ∈ S then f p else 1)*(p:ℝ)^(e*n.factorization p)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s h ih =>
      rw [Finset.prod_insert h, Finset.prod_insert h]
      have u := hb p (Nat.prime_of_mem_primeFactors (hs (by simp))) (n.factorization p)
      exact mul_le_mul u (ih ((Finset.subset_insert _ _).trans hs))
        (Finset.prod_nonneg fun _ _ => by positivity) (le_trans (by positivity) u)
  refine (bd _ (Finset.Subset.refl _)).trans ?_
  rw [Finset.prod_mul_distrib,expand,← Nat.prod_primeFactors_pow_factorization hn.ne',
    Finset.prod_ite_mem]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hs : n.primeFactors ∩ S ⊆ S := Finset.inter_subset_right
  exact (le_mul_of_one_le_left (zero_le_one.trans (major _ hs))
    (major _ Finset.sdiff_subset)).trans_eq (Finset.prod_sdiff hs)

theorem dvTest (e : ℝ) (p : ℕ) (he : 0 < e) (hp : Nat.Prime p) :
    ((p:ℝ) < 2^(1/e) ↔ ∃ a : ℕ, 1 < ((a:ℝ)+1)/(p:ℝ)^(e*a)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.rpow_lt_rpow_iff hp'.le (by positivity) he,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), div_mul_cancel₀ _ he.ne', Real.rpow_one]
  constructor
  · intro h
    refine ⟨1, (one_lt_div (by positivity)).mpr ?_⟩
    norm_num
    exact h
  · rintro ⟨a, ha⟩
    have h := (one_lt_div (by positivity : 0 < (p:ℝ)^(e*a))).mp ha
    rw [Real.rpow_mul_natCast hp'.le] at h
    by_contra! he'
    have hs : (a:ℝ)+1 ≤ 2^a := by
      exact_mod_cast (show a+1 ≤ 2^a from Nat.lt_two_pow_self)
    exact h.not_ge (hs.trans (pow_le_pow_left₀ (by norm_num) he' a))

theorem dvFactor (e : ℝ) (he : 0 < e) (p : ℕ) (hp : Nat.Prime p) (a : ℕ) :
    (a:ℝ)+1 ≤ 1/(e*Real.log p*Real.exp (1-e*Real.log p)) * (p:ℝ)^(e*a) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hl := Real.log_pos hp'
  let t := e * Real.log p
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc
    _ = (((a:ℝ)+1)*t-1+1) * Real.exp (1-t) := by rw [sub_add_cancel, ← mul_assoc]
    _ ≤ Real.exp (((a:ℝ)+1)*t-1) * Real.exp (1-t) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, Real.rpow_def_of_pos (by linarith : (0:ℝ) < p)]
      congr 1
      unfold t
      ring

theorem dvGeneral (e : ℝ) (he : 0 < e) (n : ℕ) (hn : 0 < n) :
    (n.divisors.card:ℝ) ≤ mxDivConst e * (n:ℝ)^e := by
  let S := (Finset.range ⌈(2:ℝ)^(1/e)⌉₊).filter Nat.Prime
  let f (p : ℕ) := 1/(e*Real.log p*Real.exp (1-e*Real.log p))
  have hs (p) (h : p ∈ S) := (Finset.mem_filter.mp h).2
  refine dvProd e n hn S hs f ?_ ?_
  · intro p hp
    simpa [f] using dvFactor e he p (hs p hp) 0
  · intro p hp a
    by_cases h : p ∈ S
    · rw [ite_eq_left h]
      exact dvFactor e he p hp a
    · rw [ite_eq_right h, one_mul]
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      by_contra! hlt
      have hh := (dvTest e p he hp).mpr ⟨a, (one_lt_div (by positivity)).mpr hlt⟩
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hh), hp⟩)

theorem dvFourth (p : ℕ) (hp : 2 ≤ p) (c : ℝ) (hc : 1 ≤ c)
    (hs : ∀ i : ℕ, i ≤ 5 → ((i:ℝ)+1)^4 ≤ c^4 * (p:ℝ)^i) (a : ℕ) :
    (a:ℝ)+1 ≤ c*(p:ℝ)^((1/4:ℝ)*a) := by
  have hcp : 0 < c := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ)),
    show (1/4:ℝ)*a*↑(4:ℕ) = a by push_cast; ring, Real.rpow_natCast]
  induction a with
  | zero => exact hs 0 (by decide)
  | succ a ih =>
    by_cases ha : a+1 ≤ 5
    · exact hs _ ha
    have ha' : (5:ℝ) ≤ a := by exact_mod_cast (show 5 ≤ a by omega)
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_succ, pow_succ (p:ℝ), ← mul_assoc]
    calc
      _ ≤ (((a:ℝ)+1)*(7/6))^4 := by gcongr; linarith
      _ = ((a:ℝ)+1)^4 * (7/6:ℝ)^4 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul ih (by linarith) (by positivity) (by positivity)

set_option maxHeartbeats 1200000 in
theorem dvSharp (n : ℕ) (hn : 0 < n) : (n.divisors.card:ℝ) ≤ 8.55*(n:ℝ)^(1/4:ℝ) := by
  let S : Finset ℕ := {2,3,5,7,11,13}
  let f : ℕ → ℝ := fun p =>
    if p = 2 then 2.523 else if p = 3 then 1.755 else if p = 5 then 1.342 else
    if p = 7 then 1.230 else if p = 11 then 1.099 else 1.054
  have hs : ∀ p ∈ S, Nat.Prime p := by decide
  have hf : ∀ p ∈ S, 1 ≤ f p := by
    intro p _
    unfold f
    split_ifs <;> norm_num
  have hprod : (∏ p ∈ S, f p) ≤ 8.55 := by norm_num [S, Finset.prod_insert, f]
  refine (dvProd (1/4) n hn S hs f hf ?_).trans
    (mul_le_mul_of_nonneg_right hprod (by positivity))
  intro p hp a
  apply dvFourth p hp.two_le
  · split
    · exact hf _ ‹p ∈ S›
    · exact le_rfl
  intro i hi
  split_ifs with h
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> interval_cases i <;> norm_num [f]
  · have h16 : 16 ≤ p := by
      by_contra! hx
      interval_cases p <;> norm_num at hp <;> exact h (by decide)
    have h16' : (16:ℝ) ≤ p := by exact_mod_cast h16
    rw [one_pow,one_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h16' i)
    interval_cases i <;> norm_num

theorem dvLogs :
    0.693147 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693148 ∧
    1.098612 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098613 ∧
    1.609437 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609438 ∧
    1.945910 ≤ Real.log 7 ∧ Real.log 7 ≤ 1.945911 ∧
    2.397895 ≤ Real.log 11 ∧ Real.log 11 ≤ 2.397896 ∧
    2.564949 ≤ Real.log 13 ∧ Real.log 13 ≤ 2.564950 := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 3
    norm_num at h
    exact h
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [← Real.log_four_eq, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h7 := Real.sum_range_sub_log_div_le (x := -1/15) (by norm_num) 3
  rw [show (1 + (-1/15 : ℝ)) / (1 - (-1/15)) = 7/8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), h8, abs_le] at h7
  norm_num [Finset.sum_range_succ] at h7
  have h11 := Real.sum_range_sub_log_div_le (x := -1/23) (by norm_num) 3
  rw [show (1 + (-1/23 : ℝ)) / (1 - (-1/23)) = 11/12 by norm_num,
    Real.log_div (by norm_num) (by norm_num), h12, abs_le] at h11
  norm_num [Finset.sum_range_succ] at h11
  have h13 := Real.sum_range_sub_log_div_le (x := 1/25) (by norm_num) 3
  rw [show (1 + (1/25 : ℝ)) / (1 - 1/25) = 13/12 by norm_num,
    Real.log_div (by norm_num) (by norm_num), h12, abs_le] at h13
  norm_num [Finset.sum_range_succ] at h13
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h3' := Real.log_three_lt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h2]
  · linarith only [h2']
  · linarith only [h3]
  · linarith only [h3']
  · linarith only [Real.log_five_gt_d9]
  · linarith only [Real.log_five_lt_d9]
  · linarith only [h7.1, h2]
  · linarith only [h7.2, h2']
  · linarith only [h11.1, h2, h3]
  · linarith only [h11.2, h2', h3']
  · linarith only [h13.1, h2, h3]
  · linarith only [h13.2, h2', h3']

noncomputable def dvPart (x : ℝ) := 1 / (1/4 * Real.log x * Real.exp (1-1/4*Real.log x))

theorem dvBracket (p l u a b : ℝ) (hp : 1 < p) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (h₁ : l ≤ Real.log p) (h₂ : Real.log p ≤ u)
    (h₃ : (a * (u/4*2.71828183))^4 ≤ p) (h₄ : p ≤ (b * (l/4*2.71828182))^4) :
    a ≤ dvPart p ∧ dvPart p ≤ b := by
  let x := Real.exp (Real.log p/4)
  have hx : 0 < x := Real.exp_pos _
  have hx4 : x^4 = p := by
    unfold x
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(Real.log p/4)=Real.log p by ring,
      Real.exp_log (by linarith)]
  have ht : 0 < Real.log p := lt_of_lt_of_le hl h₁
  have hd : dvPart p = x / (Real.log p/4 * Real.exp 1) := by
    unfold dvPart
    rw [Real.exp_sub, show 1/4*Real.log p=Real.log p/4 by ring]
    change 1 / (Real.log p / 4 * (Real.exp 1/x)) = _
    field_simp
  have hu : 0 < u := ht.trans_le h₂
  rw [hd, le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply le_trans _ (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hx.le (h₃.trans_eq hx4.symm))
    have he : Real.exp 1 ≤ 2.71828183 := by linarith only [Real.exp_one_lt_d9]
    gcongr
  · refine le_trans (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
      (by positivity) (hx4.le.trans h₄)) ?_
    have he : 2.71828182 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    gcongr

theorem dvNumeric : 9.11 ≤ mxDivConst (1/4) ∧ mxDivConst (1/4) < 9.12 := by
  have h2 : (2:ℝ)^(1/(1/4:ℝ)) = 16 := by
    rw [show (1/(1/4:ℝ)) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  have e : mxDivConst (1/4) = dvPart 2 * dvPart 3 * dvPart 5 * dvPart 7 * dvPart 11 * dvPart 13 := by
    unfold mxDivConst
    rw [h2,show ⌈(16:ℝ)⌉₊ = 16 by norm_num,
      show (Finset.range 16).filter Nat.Prime = {2,3,5,7,11,13} by decide]
    change (∏ p ∈ ({2,3,5,7,11,13}:Finset ℕ), dvPart p) = _
    norm_num [Finset.prod_insert, mul_assoc]
  obtain ⟨l2,u2,l3,u3,l5,u5,l7,u7,l11,u11,l13,u13⟩ := dvLogs
  obtain ⟨a2,b2⟩ := dvBracket 2 0.693147 0.693148 2.524625 2.52463 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) l2 u2 (by norm_num) (by norm_num)
  have p2 : 0 ≤ dvPart 2 := le_trans (by norm_num) a2
  obtain ⟨a3,b3⟩ := dvBracket 3 1.098612 1.098613 1.762792 1.762794 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) l3 u3 (by norm_num) (by norm_num)
  have p3 : 0 ≤ dvPart 3 := le_trans (by norm_num) a3
  obtain ⟨a5,b5⟩ := dvBracket 5 1.609437 1.609438 1.367205 1.367207 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) l5 u5 (by norm_num) (by norm_num)
  have p5 : 0 ≤ dvPart 5 := le_trans (by norm_num) a5
  obtain ⟨a7,b7⟩ := dvBracket 7 1.945910 1.945911 1.230033 1.230035 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) l7 u7 (by norm_num) (by norm_num)
  have p7 : 0 ≤ dvPart 7 := le_trans (by norm_num) a7
  obtain ⟨a11,b11⟩ := dvBracket 11 2.397895 2.397896 1.117592 1.117593 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) l11 u11 (by norm_num) (by norm_num)
  have p11 : 0 ≤ dvPart 11 := le_trans (by norm_num) a11
  obtain ⟨a13,b13⟩ := dvBracket 13 2.564949 2.564950 1.089362 1.089363 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) l13 u13 (by norm_num) (by norm_num)
  have p13 : 0 ≤ dvPart 13 := le_trans (by norm_num) a13
  rw [e]
  constructor
  · refine le_trans (b := 2.524625 * 1.762792 * 1.367205 * 1.230033 * 1.117592 * 1.089362) (by norm_num) ?_
    gcongr
  · refine lt_of_le_of_lt (b := 2.52463 * 1.762794 * 1.367207 * 1.230035 * 1.117593 * 1.089363) ?_ (by norm_num)
    gcongr

theorem prove_claim_86 : claim_86 := ⟨dvGeneral, dvTest, dvNumeric, dvSharp⟩

end Sub.S10983
