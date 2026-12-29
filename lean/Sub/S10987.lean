import Mathlib
import Audit.A2892

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10987

open Audit.A2892

def csTerm (u v : ℕ) : ℕ := v / Nat.gcd u v * (Nat.gcd u v).totient

theorem csCycles (g m : ℕ) :
    ((Finset.Ico 1 (1+g*m)).filter (fun x => g.Coprime x)).card = m * g.totient := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Finset.Ico_union_Ico_eq_Ico
      (Nat.le_add_right 1 (g*m)) (Nat.le_add_right (1+g*m) g), Finset.filter_union,
      Finset.card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]
    apply Finset.disjoint_filter_filter
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    exact (Finset.mem_Ico.mp h₁).2.not_ge (Finset.mem_Ico.mp h₂).1

theorem csCount (n : ℕ) (hn : 0 < n) :
    Nat.card ↥(mxPairs (n:ℤ)) = ∑ p ∈ n.divisorsAntidiagonal, csTerm p.1 p.2 := by
  let row (p : ℕ × ℕ) :=
    (Finset.Ico 1 (1+p.2)).filter (fun d => (Nat.gcd p.1 p.2).Coprime d)
  let pairs (p : ℕ × ℕ) := (row p).image (fun d : ℕ => ((p.1:ℤ), (d:ℤ)))
  have hcast (u d : ℕ) : ((u:ℤ), (d:ℤ)) ∈ mxPairs (n:ℤ) ↔
      0 < u ∧ u ∣ n ∧ d ∈ row (u, n/u) := by
    simp only [mxPairs, Set.mem_ofPred_eq, Int.natCast_dvd_natCast, ← Int.natCast_ediv,
      Int.gcd_natCast_natCast, row, Finset.mem_filter, Finset.mem_Ico, Nat.Coprime]
    rw [Nat.gcd_assoc, Nat.gcd_comm d (Nat.gcd u (n/u))]
    omega
  have factor (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      0 < p.1 ∧ p.1 ∣ n ∧ n/p.1 = p.2 := by
    have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hpos : 0 < p.1 := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at he; omega)
    exact ⟨hpos, ⟨p.2, he.symm⟩, Nat.div_eq_of_eq_mul_right hpos he.symm⟩
  have hset : mxPairs (n:ℤ) = (n.divisorsAntidiagonal.biUnion pairs : Finset (ℤ × ℤ)) := by
    ext ⟨u,d⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · intro h
      have hu : 0 ≤ u := h.1.le
      have hd : 0 ≤ d := le_trans (by norm_num : (0:ℤ) ≤ 1) h.2.2.1
      let r := u.toNat
      let s := d.toNat
      have hr : (r:ℤ) = u := Int.toNat_of_nonneg hu
      have hs : (s:ℤ) = d := Int.toNat_of_nonneg hd
      rw [← hr, ← hs, hcast] at h
      refine ⟨(r,n/r), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' h.2.1, hn.ne'⟩,
        Finset.mem_image.mpr ⟨s, h.2.2, ?_⟩⟩
      exact Prod.ext hr hs
    · rintro ⟨p, hp, hx⟩
      obtain ⟨d', hd', he⟩ := Finset.mem_image.mp hx
      obtain ⟨hpos, hdv, hv⟩ := factor p hp
      rw [← he, hcast, hv]
      exact ⟨hpos, hdv, hd'⟩
  have hdis : (n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint pairs := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hz
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hz'
    have he : p.1 = q.1 := Int.natCast_inj.mp (congrArg Prod.fst (hr.trans hs.symm))
    apply hpq
    exact Prod.ext he (by rw [← (factor p hp).2.2, ← (factor q hq).2.2, he])
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, Finset.card_biUnion hdis]
  apply Finset.sum_congr rfl
  intro p _
  unfold pairs
  rw [Finset.card_image_of_injective _ (by
    intro i j he
    exact Int.natCast_inj.mp (congrArg Prod.snd he))]
  have h := csCycles (Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)] at h
  exact h

theorem csTermPowers (p i j : ℕ) (hp : p.Prime) (hi : 0 < i) :
    csTerm (p^i) (p^j) = (p^j).totient := by
  unfold csTerm
  rcases le_total j i with h | h
  · rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p h), Nat.div_self (pow_pos hp.pos _), one_mul]
  · rw [Nat.gcd_eq_left (Nat.pow_dvd_pow p h), Nat.pow_div h hp.pos,
      Nat.totient_prime_pow hp hi, Nat.totient_prime_pow hp (hi.trans_le h),
      ← mul_assoc, ← pow_add, show j-i + (i-1) = j-1 by omega]

theorem csSumPower (p k : ℕ) (hp : p.Prime) :
    (∑ t ∈ (p^(k+1)).divisorsAntidiagonal, csTerm t.1 t.2) = p^k + p^(k+1) := by
  have ht := Nat.sum_totient (p^k)
  rw [Nat.sum_divisors_prime_pow hp] at ht
  rw [Nat.sum_divisorsAntidiagonal' csTerm, Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ, Nat.div_self (pow_pos hp.pos _)]
  congr 1
  · refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [Nat.pow_div h.le hp.pos]
    exact csTermPowers p _ _ hp (by omega)
  · simp [csTerm]

theorem csSumMul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∑ t ∈ (a*b).divisorsAntidiagonal, csTerm t.1 t.2) =
      (∑ t ∈ a.divisorsAntidiagonal, csTerm t.1 t.2) *
      (∑ t ∈ b.divisorsAntidiagonal, csTerm t.1 t.2) := by
  let f : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
  let g : ArithmeticFunction ℕ := ⟨fun m => m.totient * m, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨Nat.totient_one, ?_⟩
    intro m n hmn
    exact Nat.totient_mul hmn
  have hg : g.IsMultiplicative := by
    refine ⟨show (1:ℕ).totient * 1 = 1 by simp, ?_⟩
    intro m n hmn
    change (m*n).totient * (m*n) = (m.totient*m)*(n.totient*n)
    rw [Nat.totient_mul hmn]
    ring
  have conv (n : ℕ) : (∑ t ∈ n.divisorsAntidiagonal, csTerm t.1 t.2) * n.totient =
      (f*g) n := by
    rw [Finset.sum_mul, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl ?_
    rintro ⟨u,v⟩ ht
    have he : u*v = n := (Nat.mem_divisorsAntidiagonal.mp ht).1
    change (v / u.gcd v * (u.gcd v).totient) * n.totient =
      u.totient * (v.totient * v)
    rw [← he, mul_assoc, Nat.totient_gcd_mul_totient_mul]
    calc
      _ = u.totient * v.totient * (v / u.gcd v * u.gcd v) := by ring
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), mul_assoc]
  apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (Nat.mul_pos ha hb))
  rw [conv, (hf.mul hg).map_mul_of_coprime hab, ← conv a, ← conv b, Nat.totient_mul hab]
  ring

theorem csSum (n : ℕ) (hn : 0 < n) :
    (↑(∑ p ∈ n.divisorsAntidiagonal, csTerm p.1 p.2) : ℝ) = (n:ℝ) * mxEuler n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [csTerm, mxEuler]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [csSumPower p k hp, mxEuler, Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
      push_cast
      rw [pow_succ]
      field_simp
      ring
  | coprime a b ha hb hab ia ib =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [csSumMul _ _ ha' hb' hab, Nat.cast_mul, ia ha', ib hb', Nat.cast_mul]
    unfold mxEuler
    rw [Nat.primeFactors_mul ha'.ne' hb'.ne', Finset.prod_union hab.disjoint_primeFactors]
    ring

theorem csLift (c d m : ℤ) (hc : 0 < c) (hg : Int.gcd (Int.gcd d c) m = 1) :
    ∃ e : ℤ, IsCoprime e c ∧ m ∣ e - d := by
  let S := c.natAbs.primeFactors.filter (fun p : ℕ => ¬ (p:ℤ) ∣ d)
  let P := ∏ p ∈ S, (p:ℤ)
  refine ⟨d + m*P, ?_, by simp⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hj := Int.natCast_dvd_natCast.mpr hpd
  have hpe : (p:ℤ) ∣ d + m*P := hj.trans (Int.gcd_dvd_left _ _)
  have hpc : (p:ℤ) ∣ c := hj.trans (Int.gcd_dvd_right _ _)
  by_cases hd : (p:ℤ) ∣ d
  · have hm : (p:ℤ) ∣ m*P := by simpa using dvd_sub hpe hd
    rcases hp'.dvd_mul.mp hm with hpm|hpP
    · apply hp.not_dvd_one
      rw [← hg]
      exact Int.dvd_gcd (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hd hpc)) hpm
    · obtain ⟨q,hq,hpq⟩ := (hp'.dvd_finsetProd_iff (fun q : ℕ => (q:ℤ))).mp hpP
      obtain ⟨hq,hqd⟩ := Finset.mem_filter.mp hq
      have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hq).1).mp
        (Int.natCast_dvd_natCast.mp hpq)
      exact hqd (heq ▸ hd)
  · have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp hpc,Int.natAbs_ne_zero.mpr hc.ne'⟩,hd⟩
    have hpp : (p:ℤ) ∣ P := Finset.dvd_prod_of_mem (fun q : ℕ => (q:ℤ)) hps
    exact hd (by simpa using dvd_sub hpe (dvd_mul_of_dvd_right hpp m))

theorem csRep (N : ℤ) (_hN : 0 < N) (p : ↥(mxPairs N)) :
    ∃ A : MxM, mxCD N p.val A ∧ 2*|A.a| ≤ A.c := by
  obtain ⟨⟨c,d⟩,hc,_,_,_,hg⟩ := p
  change 0 < c at hc
  obtain ⟨e,he,hm⟩ := csLift c d (N/c) hc hg
  obtain ⟨u,v,hv⟩ := he
  have hc' : 0 < c.toNat := by omega
  have hdiv := Int.bmod_add_bdiv u c.toNat
  rw [Int.toNat_of_nonneg hc.le] at hdiv
  refine ⟨⟨u.bmod c.toNat,-v-e*u.bdiv c.toNat,c,e⟩,⟨?_,rfl,⟨u,v,hv⟩,hm⟩,?_⟩
  · change u.bmod c.toNat*e - (-v-e*u.bdiv c.toNat)*c = 1
    linear_combination hv + e*hdiv
  · change 2*|u.bmod c.toNat| ≤ c
    have h₁ := Int.le_bmod (x := u) hc'
    have h₂ := Int.bmod_le (x := u) hc'
    rcases le_total 0 (u.bmod c.toNat) with h|h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega

theorem csSelf {N : ℤ} (A : MxM) : A ∈ mxCoset (mxGamma N) A := by
  refine ⟨mxId,⟨by norm_num [mxSL,mxId],dvd_zero _⟩,?_⟩
  simp [mxComp,mxId]

theorem csIncl {N : ℤ} {A B : MxM} (ha : mxSL A) (hb : mxSL B)
    (hc : N ∣ A.c*B.d - A.d*B.c) : mxCoset (mxGamma N) A ⊆ mxCoset (mxGamma N) B := by
  rintro X ⟨Y,⟨hy,hn⟩,rfl⟩
  let Z := mxComp A (mxInv B)
  have hz : mxSL Z := by
    unfold mxSL at *
    unfold Z mxComp mxInv
    dsimp
    linear_combination (A.a*A.d-A.b*A.c)*hb + ha
  have hd : N ∣ Z.c := by simpa [Z,mxComp,mxInv,sub_eq_add_neg] using hc
  refine ⟨mxComp Y Z, ⟨?_,dvd_add (dvd_mul_of_dvd_left hn _) (dvd_mul_of_dvd_right hd _)⟩,?_⟩
  · unfold mxSL at hy hz ⊢
    unfold mxComp
    dsimp
    linear_combination (Y.a*Y.d-Y.b*Y.c)*hz + hy
  · have hid : mxComp Z B = A := by
      unfold mxSL at hb
      unfold Z mxComp mxInv
      dsimp
      congr 1
      · linear_combination A.a*hb
      · linear_combination A.b*hb
      · linear_combination A.c*hb
      · linear_combination A.d*hb
    rw [show mxComp (mxComp Y Z) B = mxComp Y (mxComp Z B) by
      unfold mxComp; dsimp; congr 1 <;> ring,hid]

theorem csEq {N : ℤ} {A B : MxM} (ha : mxSL A) (hb : mxSL B) :
    mxCoset (mxGamma N) A = mxCoset (mxGamma N) B ↔ N ∣ A.c*B.d - A.d*B.c := by
  constructor
  · intro h
    have hm := csSelf (N := N) A
    rw [h] at hm
    obtain ⟨Y,⟨_,hd⟩,rfl⟩ := hm
    convert hd using 1
    unfold mxComp
    dsimp
    unfold mxSL at hb
    linear_combination Y.c*hb
  · intro h
    refine Set.Subset.antisymm (csIncl ha hb h) (csIncl hb ha ?_)
    rw [mul_comm B.c, mul_comm B.d,← neg_sub]
    exact dvd_neg.mpr h

theorem csUnique {N : ℤ} (_hN : 0 < N) {p q : ↥(mxPairs N)} {A B : MxM}
    (ha : mxCD N p.val A) (hb : mxCD N q.val B) :
    mxCoset (mxGamma N) A = mxCoset (mxGamma N) B ↔ p = q := by
  obtain ⟨hap,hac,had,hap'⟩ := ha
  obtain ⟨hbp,hbc,hbd,hbp'⟩ := hb
  rw [csEq hap hbp,hac,hbc]
  obtain ⟨hp,hpn,hpl,hpu,_⟩ := p.property
  obtain ⟨hq,hqn,hql,hqu,_⟩ := q.property
  constructor
  · intro h
    have hc : p.val.1 = q.val.1 := by
      apply le_antisymm
      · apply Int.le_of_dvd hq
        apply had.symm.dvd_of_dvd_mul_left
        exact (dvd_sub_right (dvd_mul_right p.val.1 B.d)).mp (hpn.trans h)
      · apply Int.le_of_dvd hp
        apply hbd.symm.dvd_of_dvd_mul_right
        exact (dvd_sub_left (dvd_mul_left q.val.1 A.d)).mp (hqn.trans h)
    apply Subtype.ext
    refine Prod.ext hc ?_
    rw [← hc] at h hbp' hqu
    have hd : N/p.val.1 ∣ B.d - A.d := by
      apply (Int.mul_dvd_mul_iff_left hp.ne').mp
      rwa [Int.mul_ediv_cancel' hpn,mul_sub,mul_comm p.val.1 A.d]
    have hdiff : N/p.val.1 ∣ p.val.2 - q.val.2 := by
      convert dvd_sub (dvd_sub hbp' hap') hd using 1
      ring
    rcases lt_trichotomy p.val.2 q.val.2 with hh | hh | hh
    · have he := Int.le_of_dvd (sub_pos.mpr hh) (show N/p.val.1 ∣ q.val.2 - p.val.2 by
        rw [← neg_sub];exact dvd_neg.mpr hdiff)
      omega
    · exact hh
    · have he := Int.le_of_dvd (sub_pos.mpr hh) hdiff
      omega
  · rintro rfl
    rw [mul_comm A.d,← mul_sub]
    have hdiff : N/p.val.1 ∣ B.d - A.d := by
      convert dvd_sub hbp' hap' using 1
      ring
    simpa only [Int.mul_ediv_cancel' hpn] using mul_dvd_mul_left p.val.1 hdiff

theorem csSurj {N : ℤ} (hN : 0 < N) (B : MxM) (hb : mxSL B) :
    ∃ p : ↥(mxPairs N), ∀ A, mxCD N p.val A →
      mxCoset (mxGamma N) A = mxCoset (mxGamma N) B := by
  let c : ℤ := Int.gcd B.c N
  have hc : 0 < c := by unfold c; exact_mod_cast Int.gcd_pos_of_ne_zero_right B.c hN.ne'
  have hcn : c ∣ N := Int.gcd_dvd_right _ _
  let m := N/c
  have hm : 0 < m := Int.ediv_pos_of_pos_of_dvd hN hc.le hcn
  have hcm : c*m=N := Int.mul_ediv_cancel' hcn
  obtain ⟨r,hr⟩ : c ∣ B.c := Int.gcd_dvd_left _ _
  obtain ⟨x,y,hxy⟩ : IsCoprime r m := by
    refine ⟨Int.gcdA B.c N, Int.gcdB B.c N, ?_⟩
    apply mul_left_cancel₀ hc.ne'
    have H : c = B.c * Int.gcdA B.c N + N * Int.gcdB B.c N := Int.gcd_eq_gcd_ab _ _
    linear_combination -H - (Int.gcdA B.c N)*hr + (Int.gcdB B.c N)*hcm
  let d := (B.d*x-1)%m+1
  have hd : 1 ≤ d := by unfold d; have := Int.emod_nonneg (B.d*x-1) hm.ne'; omega
  have hdm : d ≤ m := by unfold d; have := Int.emod_lt_of_pos (B.d*x-1) hm; omega
  have hz : m ∣ B.d-r*d := by
    refine ⟨B.d*y + r*((B.d*x-1)/m),?_⟩
    unfold d
    linear_combination -B.d*hxy - r*(Int.emod_add_mul_ediv (B.d*x-1) m)
  have hg : Int.gcd (Int.gcd d c) m = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    obtain ⟨t,ht⟩ := hz
    obtain ⟨s,hs⟩ := Int.gcd_dvd_left d c
    obtain ⟨v,hv⟩ := Int.gcd_dvd_right d c
    refine ⟨B.a*r*s-B.b*r*v,B.a*t,?_⟩
    unfold mxSL at hb
    rw [hr] at hb
    linear_combination hb - B.a*ht - B.a*r*hs + B.b*r*hv
  refine ⟨⟨(c,d),hc,hcn,hd,hdm,hg⟩,?_⟩
  rintro A ⟨ha,hac,_,had⟩
  change A.c = c at hac
  change m ∣ A.d - d at had
  rw [csEq ha hb, hac, hr]
  obtain ⟨x₁,h₁⟩ := hz
  obtain ⟨x₂,h₂⟩ := had
  refine ⟨x₁-r*x₂,?_⟩
  rw [← hcm]
  linear_combination c*h₁ - c*r*h₂

-- [REPAIR] L1228 omits the range in the index product. As the count below proves, p runs over distinct primes dividing nh (level N in mxEuler), not all primes.
-- [REPAIR] L1113-L1116 and L1227: dividing the second coordinate by h sends Γ₀(nh) to the determinant-one matrices with bottom-left divisible by n and top-right by h.
theorem prove_claim_84 : claim_84 := by
  constructor
  · rintro n h hn A ⟨⟨ha,hc⟩,hb⟩
    obtain ⟨z,hz⟩ := hc
    have hr := Int.mul_ediv_cancel' hn.2.2.1
    have hnz : n/h ≠ 0 := by intro hh; rw [hh,mul_zero] at hr; exact hn.1.ne hr
    have he : A.c = (n/h)*(h*z) := by rw [hz,← mul_assoc,mul_comm (n/h),hr]
    refine ⟨⟨ha,h*z,he⟩, dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left hb _)⟩
    rw [he,Int.mul_ediv_cancel_left _ hnz]
    exact dvd_mul_right h z
  intro N hN
  choose A ha hbd using csRep N hN
  let f : ↥(mxPairs N) → ↥(mxQuot (mxGamma N) mxSL) :=
    fun p => ⟨mxCoset (mxGamma N) (A p), A p, (ha p).1,rfl⟩
  have inj : Function.Injective f := fun p q h =>
    (csUnique hN (ha p) (ha q)).mp (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    rintro ⟨S,B,hb,rfl⟩
    obtain ⟨p,hp⟩ := csSurj hN B hb
    exact ⟨p,Subtype.ext (hp (A p) (ha p))⟩
  let E := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨?_,E,?_⟩
  · rw [← Nat.card_congr E]
    have hp : 0 < N.toNat := by omega
    have h := csCount N.toNat hp
    rw [Int.toNat_of_nonneg hN.le] at h
    rw [h, csSum _ hp]
    rw [show (N.toNat:ℝ) = (N:ℝ) by exact_mod_cast Int.toNat_of_nonneg hN.le]
  intro p
  obtain ⟨hs,hc,_⟩ := ha p
  have hid (he : p.val.1 = N) : (E p).val = mxCoset (mxGamma N) mxId := by
    change mxCoset _ (A p) = _
    rw [csEq hs (by norm_num [mxSL,mxId]),hc,he]
    simp [mxId]
  refine ⟨fun B h => (csUnique hN h (ha p)).mpr rfl,⟨_,ha p⟩,hid,?_⟩
  by_cases he : p.val.1 = N
  · refine ⟨mxId,by norm_num [mxSL,mxId],(hid he).symm,?_⟩
    simp [he,mxId]; omega
  · obtain ⟨hc',hdiv,_⟩ := p.property
    obtain ⟨k,hk⟩ := hdiv
    have h2 : 2 ≤ k := by
      have hpos : 0 < k := pos_of_mul_pos_right (hk ▸ hN) hc'.le
      by_contra! h
      rw [show k = 1 by omega,mul_one] at hk
      exact he hk.symm
    have hle : 2*(A p).c ≤ N := by
      rw [hc,mul_comm]
      exact (mul_le_mul_of_nonneg_left h2 hc'.le).trans_eq hk.symm
    refine ⟨A p,hs,rfl,by simp [he,hc],hle,fun _ => hbd p,fun _ => ?_⟩
    have := hbd p
    omega

end Sub.S10987
