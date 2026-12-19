import Mathlib
import Audit.A2785

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8130

open Audit.A2785

open Finset

def rowCount (c q : ℕ) : ℕ :=
  ((Icc 1 q).filter fun d => (Nat.gcd c q).Coprime d).card

def indexCount (n : ℕ) : ℕ := ∑ q ∈ n.divisors, rowCount (n/q) q

theorem shiftedTotient (g : ℕ) :
    (∑ i ∈ range g, if g.Coprime (1+i) then 1 else 0) = g.totient := by
  rw [Nat.totient_eq_card_coprime,card_filter]
  have h := sum_range_succ' (fun i => if g.Coprime i then (1:ℕ) else 0) g
  rw [sum_range_succ] at h
  have e : g.Coprime g ↔ g.Coprime 0 := by simp
  simp only [e] at h
  simpa only [add_comm 1] using (Nat.add_right_cancel h).symm

theorem manyTotients (g t : ℕ) :
    ((Icc 1 (t*g)).filter fun i => g.Coprime i).card = t*g.totient := by
  rw [card_filter,show Icc 1 (t*g) = Ico 1 (t*g+1) by
    ext i; simp only [mem_Icc,mem_Ico]; omega,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,Nat.add_comm (t*g),sum_range_add,shiftedTotient,Nat.succ_mul]
    have hh (i : ℕ) : g.Coprime (1+(g+i)) ↔ g.Coprime (1+i) := by
      rw [add_left_comm,Nat.coprime_self_add_right]
    simp only [hh,ih,add_comm g.totient]

theorem rowFormula (c q : ℕ) :
    rowCount c q = q/(Nat.gcd c q) * (Nat.gcd c q).totient := by
  have h := manyTotients (Nat.gcd c q) (q/Nat.gcd c q)
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] at h
  exact h

theorem rowMul {a b u v : ℕ} (h : (a*u).Coprime (b*v)) :
    rowCount (a*b) (u*v) = rowCount a u * rowCount b v := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at h
  obtain ⟨⟨hab,hav⟩,⟨hub,huv⟩⟩ := h
  have he : Nat.gcd (a*b) (u*v) = Nat.gcd a u * Nat.gcd b v := by
    rw [huv.gcd_mul,Nat.gcd_comm _ u,Nat.gcd_comm _ v,
      hub.symm.gcd_mul_right_cancel_right,hav.gcd_mul_left_cancel_right,
      Nat.gcd_comm u,Nat.gcd_comm v]
  have hg := (hab.of_dvd_left (Nat.gcd_dvd_left a u)).of_dvd_right (Nat.gcd_dvd_left b v)
  rw [rowFormula,rowFormula,rowFormula,he,Nat.totient_mul hg,
    Nat.mul_div_mul_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)]
  ring

theorem indexMul {a b : ℕ} (h : a.Coprime b) :
    indexCount (a*b) = indexCount a * indexCount b := by
  unfold indexCount
  rw [h.divisors_mul,sum_map]
  let F (x : ℕ × ℕ) := rowCount (a*b/(x.1*x.2)) (x.1*x.2)
  change (∑ i ∈ (a.divisors ×ˢ b.divisors).attach, F i.val) = _
  rw [sum_attach,Finset.sum_product,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  have hu' := Nat.dvd_of_mem_divisors hu
  have hv' := Nat.dvd_of_mem_divisors hv
  change rowCount (a*b/(u*v)) _ = _
  rw [Nat.mul_div_mul_comm hu' hv']
  exact rowMul (by rw [Nat.div_mul_cancel hu',Nat.div_mul_cancel hv']; exact h)

theorem rowOne (q : ℕ) : rowCount 1 q = q := by simp [rowCount]

theorem primeRows (p r j : ℕ) (hr : 0 < r) :
    rowCount (p^r) (p^j) = (p^j).totient := by
  by_cases hz : j = 0
  · subst j; simp [rowCount]
  have h : ∀ d, (Nat.gcd (p^r) (p^j)).Coprime d ↔ (p^j).Coprime d := by
    intro d
    rcases le_total r j with h|h
    · rw [Nat.gcd_eq_left (Nat.pow_dvd_pow _ h),
        Nat.coprime_pow_left_iff hr,Nat.coprime_pow_left_iff (by omega : 0 < j)]
    · rw [Nat.gcd_eq_right (Nat.pow_dvd_pow _ h)]
  unfold rowCount
  simp only [h]
  simpa using manyTotients (p^j) 1

theorem indexPrime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    indexCount (p^(a+1)) = p^a + p^(a+1) := by
  rw [indexCount,Nat.sum_divisors_prime_pow hp,sum_range_succ,
    Nat.div_self (pow_pos hp.pos _),rowOne]
  have he := Nat.sum_totient (p^a)
  rw [Nat.sum_divisors_prime_pow hp] at he
  refine congrArg₂ (·+·) (Eq.trans ?_ he) rfl
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  rw [Nat.pow_div (by omega : j ≤ a+1) hp.pos,primeRows _ _ _ (by omega)]

theorem realIndex (n : ℕ) (hn : 0 < n) :
    (indexCount n:ℝ) = n*mxEuler n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [indexCount,rowOne,mxEuler]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ a =>
      rw [indexPrime hp,mxEuler,Nat.primeFactors_pow _ (by omega : a+1 ≠ 0),hp.primeFactors,
        prod_singleton]
      have h₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      rw [pow_succ]
      field_simp
      ring
  | coprime a b ha hb h ih₁ ih₂ =>
    rw [indexMul h,Nat.cast_mul,ih₁ (by omega),ih₂ (by omega)]
    unfold mxEuler
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      prod_union h.disjoint_primeFactors,Nat.cast_mul]
    ring

def cosetRows (n q : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc 1 q).filter (fun d => (Nat.gcd (n/q) q).Coprime d)).image
    (fun d : ℕ => (((n/q:ℕ):ℤ),(d:ℤ)))

theorem pairCoverage (n : ℕ) (hn : 0 < n) :
    mxPairs (n:ℤ) = (↑(n.divisors.biUnion (cosetRows n)) : Set (ℤ × ℤ)) := by
  ext ⟨x,y⟩
  rw [mem_coe,mem_biUnion]
  constructor
  · rintro ⟨hx,hx',hy,hy',hg⟩
    let c := x.toNat
    let d := y.toNat
    have hxc : x = (c:ℤ) := by dsimp [c];omega
    have hyd : y = (d:ℤ) := by dsimp [d];omega
    change 0 < x at hx
    change 1 ≤ y at hy
    change x ∣ (n:ℤ) at hx'
    change y ≤ (n:ℤ)/x at hy'
    change Int.gcd (Int.gcd y x) ((n:ℤ)/x) = 1 at hg
    rw [hxc,Int.natCast_dvd_natCast] at hx'
    rw [hxc,hyd,← Int.natCast_ediv] at hy'
    rw [hyd,hxc,← Int.natCast_ediv,Int.gcd_natCast_natCast,Int.gcd_natCast_natCast,Nat.gcd_assoc] at hg
    refine ⟨n/c,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hx',hn.ne'⟩,?_⟩
    apply mem_image.mpr
    refine ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by exact_mod_cast hy'⟩,?_⟩,?_⟩
    · rw [Nat.div_div_self hx' hn.ne']
      exact (show Nat.Coprime d (Nat.gcd c (n/c)) from hg).symm
    · rw [Nat.div_div_self hx' hn.ne',hxc,hyd]
  · rintro ⟨q,hq,he⟩
    obtain ⟨d,hd,hxy⟩ := mem_image.mp he
    obtain ⟨he,hc⟩ := mem_filter.mp hd
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    have hq₀ := Nat.pos_of_mem_divisors hq
    have hv := Nat.dvd_of_mem_divisors hq
    have hb : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn hv) hq₀
    simp only [mxPairs,Set.mem_ofPred_eq,← Int.natCast_ediv,Nat.div_div_self hv hn.ne',
      Int.gcd_natCast_natCast,Nat.gcd_assoc,Int.natCast_dvd_natCast]
    exact ⟨by omega,Nat.div_dvd_of_dvd hv,by omega,by omega,hc.symm⟩

theorem pairCard (n : ℕ) (hn : 0 < n) :
    Nat.card ↥(mxPairs n) = indexCount n := by
  rw [pairCoverage n hn,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have hd : (↑n.divisors : Set ℕ).PairwiseDisjoint (cosetRows n) := by
    intro q hq r hr hne
    apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    have h : n/r = n/q := by exact_mod_cast (Prod.mk.inj he).1
    apply hne
    have he' := congrArg (fun d => n/d) h
    rwa [Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hn.ne',
      Nat.div_div_self (Nat.dvd_of_mem_divisors hq) hn.ne',eq_comm] at he'
  rw [card_biUnion hd,indexCount]
  apply sum_congr rfl
  intro q _
  apply card_image_of_injective
  intro a b h
  exact_mod_cast (Prod.mk.inj h).2

-- Adjust the lower-right entry within its congruence class. Multiplying
-- by the primes dividing c but not d avoids introducing any common prime.
theorem adjustD {c d q : ℤ} (hc : 0 < c) (hg : Int.gcd (Int.gcd d c) q = 1) :
    ∃ u : ℤ, IsCoprime u c ∧ q ∣ u-d := by
  let S := c.natAbs.primeFactors.filter (fun p : ℕ => ¬(p:ℤ) ∣ d)
  let w := ∏ p ∈ S, (p:ℤ)
  refine ⟨d + q*w,?_,by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs_gcd_natAbs]
  apply Nat.coprime_of_dvd
  intro p hp hd hp'
  have h₀ : (p:ℤ) ∣ d+q*w := Int.natCast_dvd.mpr hd
  have h₁ : (p:ℤ) ∣ c := Int.natCast_dvd.mpr hp'
  have hm := hp.mem_primeFactors hp' (Int.natAbs_ne_zero.mpr hc.ne')
  by_cases h : (p:ℤ) ∣ d
  · have hh : (p:ℤ) ∣ q*w := by
      simpa only [add_sub_cancel_left] using dvd_sub h₀ h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh with hq|hw
    · have hx : p ∣ Int.gcd d c := Nat.dvd_gcd (Int.natCast_dvd.mp h) hp'
      rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast] at hg
      exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd hx (Int.natCast_dvd.mp hq))
    · obtain ⟨r,hr,he⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp hw
      obtain ⟨hr,hn⟩ := mem_filter.mp hr
      have eq := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hr)).mp (Int.natCast_dvd_natCast.mp he)
      rcases eq with eq|eq
      · exact hp.ne_one eq
      · exact hn (eq ▸ h)
  · have hw : (p:ℤ) ∣ w := dvd_prod_of_mem _ (mem_filter.mpr ⟨hm,h⟩)
    exact h (by simpa only [add_sub_cancel_right] using dvd_sub h₀ (dvd_mul_of_dvd_right hw q))

theorem boundedTop {c u : ℤ} (hc : 0 < c) (hu : IsCoprime u c) :
    ∃ a b : ℤ, a*u-b*c=1 ∧ 2*|a| ≤ c := by
  obtain ⟨v,w,h⟩ := hu
  obtain ⟨t,ht⟩ : ∃ t : ℤ, 2 * |v-t*c| ≤ c := by
    have hl := Int.emod_nonneg v hc.ne'
    have hh := Int.emod_lt_of_pos v hc
    have hv := Int.emod_add_mul_ediv v c
    by_cases hx : 2*(v%c) ≤ c
    · exact ⟨v/c,by rw [mul_comm (v/c) c,abs_of_nonneg (by omega)]; omega⟩
    · exact ⟨v/c+1,by rw [add_mul,one_mul,mul_comm (v/c),abs_of_neg (by omega)];omega⟩
  refine ⟨v-t*c,-w-t*u,?_,ht⟩
  linear_combination h

theorem boundedCD {N : ℤ} {p : ℤ × ℤ} (hp : p ∈ mxPairs N) :
    ∃ A, mxCD N p A ∧ 2*|A.a| ≤ A.c := by
  obtain ⟨u,hu,hd⟩ := adjustD hp.1 hp.2.2.2.2
  obtain ⟨a,b,he,hb⟩ := boundedTop hp.1 hu
  exact ⟨⟨a,b,p.1,u⟩,⟨he,rfl,hu,hd⟩,hb⟩

def rowCross (A B : MxM) : ℤ := A.c*B.d - A.d*B.c

theorem crossMembership {N : ℤ} {A B : MxM} (hb : mxSL B) :
    A ∈ mxCoset (mxGamma N) B ↔ mxSL A ∧ N ∣ rowCross A B := by
  constructor
  · rintro ⟨M,⟨hm,hd⟩,rfl⟩
    constructor
    · unfold mxSL at hm hb ⊢
      simp only [mxComp]
      linear_combination (B.a*B.d-B.b*B.c)*hm + hb
    · have he : rowCross (mxComp M B) B = M.c := by
        simp only [rowCross,mxComp]
        unfold mxSL at hb
        linear_combination M.c*hb
      rwa [he]
  · rintro ⟨ha,h⟩
    refine ⟨mxComp A (mxInv B),⟨?_,?_⟩,?_⟩
    · unfold mxSL at ha hb ⊢
      simp only [mxComp,mxInv]
      linear_combination (B.a*B.d-B.b*B.c)*ha + hb
    · simpa only [mxComp,mxInv,rowCross,mul_neg,← sub_eq_add_neg] using h
    · rcases A with ⟨a,b,c,d⟩
      simp only [mxComp,mxInv,MxM.mk.injEq]
      unfold mxSL at hb
      refine ⟨?_,?_,?_,?_⟩
      · linear_combination a * hb
      · linear_combination b * hb
      · linear_combination c * hb
      · linear_combination d * hb

theorem crossSubset {N : ℤ} {A B : MxM} (ha : mxSL A) (hb : mxSL B)
    (h : N ∣ rowCross A B) : mxCoset (mxGamma N) A ⊆ mxCoset (mxGamma N) B := by
  intro X hx
  obtain ⟨hX,hd⟩ := (crossMembership ha).mp hx
  refine (crossMembership hb).mpr ⟨hX,?_⟩
  have he : rowCross X B =
      rowCross X A * (A.a*B.d-A.b*B.c) + (X.d*A.a-X.c*A.b) * rowCross A B := by
    unfold rowCross
    unfold mxSL at ha
    linear_combination -(X.c*B.d-X.d*B.c)*ha
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right h _)

theorem cosetCriterion {N : ℤ} {A B : MxM} (ha : mxSL A) (hb : mxSL B) :
    mxCoset (mxGamma N) A = mxCoset (mxGamma N) B ↔ N ∣ rowCross A B := by
  constructor
  · intro he
    have hm : A ∈ mxCoset (mxGamma N) A :=
      (crossMembership ha).mpr ⟨ha,by rw [rowCross,mul_comm,sub_self]; exact dvd_zero _⟩
    rw [he] at hm
    exact ((crossMembership hb).mp hm).2
  · intro he
    refine Set.Subset.antisymm (crossSubset ha hb he) (crossSubset hb ha ?_)
    rw [show rowCross B A = -rowCross A B by unfold rowCross; ring]
    exact dvd_neg.mpr he

theorem firstDvd {N : ℤ} {p : ℤ × ℤ} {A B : MxM}
    (hp : p ∈ mxPairs N) (ha : mxCD N p A) (h : N ∣ rowCross A B) : p.1 ∣ B.c := by
  apply ha.2.2.1.symm.dvd_of_dvd_mul_left
  rw [rowCross,ha.2.1] at h
  simpa using dvd_sub (dvd_mul_right p.1 B.d) (hp.2.1.trans h)

theorem sameRow {N : ℤ} {p q : ℤ × ℤ} {A B : MxM}
    (hp : p ∈ mxPairs N) (hq : q ∈ mxPairs N) (ha : mxCD N p A) (hb : mxCD N q B)
    (he : mxCoset (mxGamma N) A = mxCoset (mxGamma N) B) : p = q := by
  have hcr := (cosetCriterion ha.1 hb.1).mp he
  have h₁ := firstDvd hp ha hcr
  have h₂ := firstDvd hq hb ((cosetCriterion hb.1 ha.1).mp he.symm)
  rw [hb.2.1] at h₁
  rw [ha.2.1] at h₂
  have hc : p.1 = q.1 := le_antisymm (Int.le_of_dvd hq.1 h₁) (Int.le_of_dvd hp.1 h₂)
  apply Prod.ext hc
  have h₀ : p.1 * (N/p.1) = N := Int.mul_ediv_cancel' hp.2.1
  have h₃ : N/p.1 ∣ B.d-A.d := by
    rw [← Int.mul_dvd_mul_iff_left hp.1.ne',h₀,mul_sub,mul_comm _ A.d]
    simpa only [rowCross,hb.2.1,← hc,ha.2.1] using hcr
  have h₄ := hb.2.2.2
  rw [← hc] at h₄
  have hd : N/p.1 ∣ q.2-p.2 := by
    have ht := dvd_add (dvd_sub h₃ h₄) ha.2.2.2
    convert ht using 1
    ring
  have hp₁ := hp.2.2.1
  have hp₂ := hp.2.2.2.1
  have hq₁ := hq.2.2.1
  have hq₂ := hq.2.2.2.1
  rw [← hc] at hq₂
  rcases lt_trichotomy p.2 q.2 with h|h|h
  · have := Int.le_of_dvd (by omega : 0 < q.2-p.2) hd
    omega
  · exact h
  · have := Int.le_of_dvd (by omega : 0 < -(q.2-p.2)) (dvd_neg.mpr hd)
    omega

theorem cosetOfSamePair {N : ℤ} {p : ℤ × ℤ} {A B : MxM}
    (hp : p ∈ mxPairs N) (ha : mxCD N p A) (hb : mxCD N p B) :
    mxCoset (mxGamma N) A = mxCoset (mxGamma N) B := by
  apply (cosetCriterion ha.1 hb.1).mpr
  obtain ⟨k,hk⟩ := dvd_sub hb.2.2.2 ha.2.2.2
  refine ⟨k,?_⟩
  rw [rowCross,ha.2.1,hb.2.1]
  have ht := Int.mul_ediv_cancel' hp.2.1
  linear_combination p.1*hk+k*ht

-- Normalize the bottom row using its gcd with N. The resulting pair
-- has the required three-way coprimality because the row is primitive.
theorem cosetCovered {N : ℤ} (hn : 0 < N) (A : MxM) (ha : mxSL A) :
    ∃ p : ↥(mxPairs N), ∀ B, mxCD N p.val B →
      mxCoset (mxGamma N) B = mxCoset (mxGamma N) A := by
  let g : ℤ := Int.gcd A.c N
  let q := N/g
  let t := A.c/g
  let u := Int.gcdA A.c N
  let v := Int.gcdB A.c N
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_right A.c hn.ne'
  have hd : g ∣ N := Int.gcd_dvd_right _ _
  have hc : g ∣ A.c := Int.gcd_dvd_left _ _
  have hq : 0 < q := Int.ediv_pos_of_pos_of_dvd hn hg.le hd
  have ht : g*t = A.c := Int.mul_ediv_cancel' hc
  have hN : g*q = N := Int.mul_ediv_cancel' hd
  have hu : t*u+q*v = 1 := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_add,← mul_assoc,← mul_assoc,ht,hN,mul_one]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  let d := (u*A.d-1)%q+1
  have hd₀ : 1 ≤ d := by unfold d; linarith [Int.emod_nonneg (u*A.d-1) hq.ne']
  have hd₁ : d ≤ q := by unfold d; have := Int.emod_lt_of_pos (u*A.d-1) hq; omega
  have he : q ∣ t*d-A.d := by
    have h := Int.emod_add_mul_ediv (u*A.d-1) q
    refine ⟨-(t*((u*A.d-1)/q)+v*A.d),?_⟩
    unfold d
    linear_combination t*h+A.d*hu
  have hcop : Int.gcd (Int.gcd d g) q = 1 := by
    let w := Int.gcd (Int.gcd d g) q
    have h₁ : (w:ℤ) ∣ (Int.gcd d g:ℤ) := Int.gcd_dvd_left _ _
    have h₂ : (w:ℤ) ∣ q := Int.gcd_dvd_right _ _
    have h₃ : (w:ℤ) ∣ A.c := (h₁.trans (Int.gcd_dvd_right _ _)).trans hc
    have h₄ : (w:ℤ) ∣ A.d := by
      have hh := dvd_sub (dvd_mul_of_dvd_right (h₁.trans (Int.gcd_dvd_left d g)) t) (h₂.trans he)
      simpa using hh
    have h₅ : (w:ℤ) ∣ 1 := by
      rw [← ha]
      exact dvd_sub (dvd_mul_of_dvd_right h₄ _) (dvd_mul_of_dvd_right h₃ _)
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast h₅ : w ∣ 1)
  refine ⟨⟨(g,d),hg,hd,hd₀,hd₁,hcop⟩,?_⟩
  intro B hb
  symm
  apply (cosetCriterion ha hb.1).mpr
  have hb' : q ∣ B.d-d := hb.2.2.2
  have hv : q ∣ t*B.d-A.d := by
    convert dvd_add (dvd_mul_of_dvd_right hb' t) he using 1
    ring
  rw [rowCross,show B.c=g from hb.2.1,← ht,← hN,
    show g*t*B.d-A.d*g = g*(t*B.d-A.d) by ring]
  exact mul_dvd_mul_left _ hv

theorem gammaId : mxSL mxId := by norm_num [mxSL,mxId]

theorem smallRepresentative {N : ℤ} (hn : 0 < N) (p : ↥(mxPairs N))
    {A : MxM} (ha : mxCD N p.val A) (hab : 2*|A.a| ≤ A.c) :
    (p.val.1 = N → mxCoset (mxGamma N) A = mxCoset (mxGamma N) mxId) ∧
    (∃ B, mxSL B ∧ mxCoset (mxGamma N) B = mxCoset (mxGamma N) A ∧
      B.c = (if p.val.1 = N then 0 else p.val.1) ∧ 2*B.c ≤ N ∧
      (B.c ≠ 0 → 2*|B.a| ≤ B.c) ∧ (4 ≤ N ∨ B.c ≠ 0 → 4*|B.a| ≤ N)) := by
  have he (h : p.val.1=N) : mxCoset (mxGamma N) A = mxCoset (mxGamma N) mxId := by
    rw [cosetCriterion ha.1 gammaId,rowCross,ha.2.1,h]
    simp [mxId]
  refine ⟨he,?_⟩
  by_cases h : p.val.1=N
  · refine ⟨mxId,gammaId,(he h).symm,?_,?_,?_,?_⟩ <;> simp [mxId,h,hn.le]
  · have hc := p.property.1
    have hd := p.property.2.1
    have hl : p.val.1 < N := lt_of_le_of_ne (Int.le_of_dvd hn hd) h
    have hu := Int.le_of_dvd (sub_pos.mpr hl) (dvd_sub hd (dvd_refl _))
    have hi := ha.2.1
    refine ⟨A,ha.1,rfl,by rw [ite_eq_right h,hi],by omega,fun _ => hab,fun _ => ?_⟩
    omega

theorem lowerTwist {n h : ℤ} (hn : mxQhyp n h) {A : MxM} (ha : mxConjLower n h A) :
    mxTwist n h A := by
  have hp := Int.ediv_pos_of_pos_of_dvd hn.1 hn.2.1.le hn.2.2.1
  obtain ⟨k,hk⟩ := ha.1.2
  have he : A.c = n/h * (h*k) := by rw [← mul_assoc,Int.ediv_mul_cancel hn.2.2.1,hk]
  refine ⟨⟨ha.1.1,h*k,he⟩,dvd_sub ?_ (dvd_mul_of_dvd_left ha.2 _)⟩
  rw [he,Int.mul_ediv_cancel_left _ hp.ne']
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem prove_claim_84 : Audit.A2785.claim_84 := by
  refine ⟨fun _ _ h _ ha => lowerTwist h ha,?_⟩
  intro N hn
  choose A hA hb using fun p : ↥(mxPairs N) => boundedCD p.property
  let f : ↥(mxPairs N) → ↥(mxQuot (mxGamma N) mxSL) :=
    fun p => ⟨mxCoset (mxGamma N) (A p),A p,(hA p).1,rfl⟩
  have hi : Function.Injective f := by
    intro p q he
    exact Subtype.ext (sameRow p.property q.property (hA p) (hA q) (congrArg Subtype.val he))
  have hs : Function.Surjective f := by
    rintro ⟨_,M,hM,rfl⟩
    obtain ⟨p,hp⟩ := cosetCovered hn M hM
    exact ⟨p,Subtype.ext (hp _ (hA p))⟩
  let E := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨?_,E,?_⟩
  · rw [← Nat.card_congr E]
    have h₀ : 0 < N.toNat := by omega
    have he : Nat.card ↥(mxPairs N) = indexCount N.toNat := by
      simpa [Int.toNat_of_nonneg hn.le] using pairCard N.toNat h₀
    rw [he,realIndex _ h₀]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le]
  · intro p
    exact ⟨fun _ ha => cosetOfSamePair p.property ha (hA p),⟨_,hA p⟩,
      smallRepresentative hn p (hA p) (hb p)⟩

open Finset Real

noncomputable def primeWeight (e : ℝ) (p a : ℕ) := ((a:ℝ)+1)/(p:ℝ)^(e*a)
noncomputable def divisorCap (e : ℝ) (p : ℕ) :=
  1/(e*Real.log p*Real.exp (1-e*Real.log p))

theorem localMaximum {e : ℝ} (he : 0 < e) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primeWeight e p a ≤ divisorCap e p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
  let x := e*Real.log p
  have hx : 0 < x := mul_pos he hl
  have hbound : (a+1)*x ≤ Real.exp ((a+1)*x-1) := by
    linarith [Real.add_one_le_exp (((a:ℝ)+1)*x-1)]
  rw [primeWeight,divisorCap,Real.rpow_def_of_pos hp',
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  change ((a:ℝ)+1)*(x*Real.exp (1-x)) ≤ _
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold x
  congr 1
  ring

theorem largePrimeWeight {e : ℝ} (he : 0 < e) {p : ℕ} (hp : p.Prime)
    (h : (2:ℝ)^(1/e) ≤ p) (a : ℕ) : primeWeight e p a ≤ 1 := by
  have h' : 2 ≤ (p:ℝ)^e := by
    have hh := Real.rpow_le_rpow (by positivity) h he.le
    rwa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),one_div,inv_mul_cancel₀ he.ne',Real.rpow_one] at hh
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [primeWeight,Real.rpow_mul_natCast hp'.le,div_le_iff₀ (by positivity),one_mul]
  exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=a) : a+1 ≤ 2^a))
    (pow_le_pow_left₀ (by norm_num) h' a)

theorem thresholdIff {e : ℝ} (he : 0 < e) {p : ℕ} (hp : p.Prime) :
    (p:ℝ) < 2^(1/e) ↔ ∃ a, 1 < primeWeight e p a := by
  constructor
  · intro h
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hh := Real.rpow_lt_rpow hp'.le h he
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),one_div,inv_mul_cancel₀ he.ne',Real.rpow_one] at hh
    exact ⟨1,by rw [primeWeight,Nat.cast_one,mul_one,lt_div_iff₀ (by positivity),one_mul];linarith⟩
  · rintro ⟨a,h⟩
    exact lt_of_not_ge (fun hn => h.not_ge (largePrimeWeight he hp hn a))

theorem weightProduct {n : ℕ} (hn : 0 < n) (e : ℝ) :
    ∏ p ∈ n.primeFactors, primeWeight e p (n.factorization p) =
      (n.divisors.card:ℝ) / (n:ℝ)^e := by
  have hprod (s : Finset ℕ) :
      (∏ p ∈ s, ((p:ℝ)^(e*n.factorization p))) =
      ((∏ p ∈ s, p^n.factorization p:ℕ):ℝ)^e := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [prod_insert hp,prod_insert hp,Nat.cast_mul,Nat.cast_pow,
        Real.mul_rpow (by positivity) (by positivity),ih,mul_comm e,
        Real.rpow_natCast_mul (by positivity)]
  unfold primeWeight
  rw [prod_div_distrib,hprod,← Nat.prod_primeFactors_pow_factorization hn.ne',
    Nat.card_divisors hn.ne',Nat.cast_prod]
  simp

theorem divisorEstimate {e : ℝ} (s : Finset ℕ) (b : ℕ → ℝ) (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p : ℕ, p.Prime → ∀ a : ℕ, primeWeight e p a ≤ if p ∈ s then b p else 1)
    (n : ℕ) (hn : 0 < n) :
    (n.divisors.card:ℝ) ≤ (∏ p ∈ s, b p) * (n:ℝ)^e := by
  rw [← div_le_iff₀ (by positivity),← weightProduct hn]
  let S := n.primeFactors ∪ s
  have hp (p) (h₁ : p ∈ S) : Nat.Prime p :=
    (mem_union.mp h₁).elim Nat.prime_of_mem_primeFactors (hs p)
  have he : (∏ p ∈ n.primeFactors, primeWeight e p (n.factorization p)) =
      ∏ p ∈ S, primeWeight e p (n.factorization p) := by
    apply prod_subset subset_union_left
    intro p h₁ h₂
    have hd : ¬ p ∣ n := fun h => h₂ (Nat.mem_primeFactors.mpr ⟨hp p h₁,h,hn.ne'⟩)
    simp [primeWeight,Nat.factorization_eq_zero_of_not_dvd hd]
  rw [he]
  have hi : S ∩ s = s := inter_eq_right.mpr subset_union_right
  have hright := prod_ite_mem S s b
  rw [hi] at hright
  rw [← hright]
  exact prod_le_prod₀ (fun p _ => by unfold primeWeight; positivity)
    (fun p h₁ => h p (hp _ h₁) _)

theorem basicEstimate {e : ℝ} (he : 0 < e) (n : ℕ) (hn : 0 < n) :
    (n.divisors.card:ℝ) ≤ mxDivConst e * (n:ℝ)^e := by
  apply divisorEstimate ((range ⌈(2:ℝ)^(1/e)⌉₊).filter Nat.Prime) (divisorCap e)
    (fun _ h => (mem_filter.mp h).2) _ n hn
  intro p hp a
  simp only [mem_filter,mem_range,Nat.lt_ceil,hp,and_true]
  split
  · exact localMaximum he hp a
  next h => exact largePrimeWeight he hp (le_of_not_gt h) a

def smallPrimes : Finset ℕ := {2,3,5,7,11,13}
def optimal (p : ℕ) : ℕ := if p=2 then 5 else if p=3 then 3 else if p=5 then 2 else 1

theorem smallThreshold : (2:ℝ)^((1:ℝ)/(1/4)) = 16 := by
  rw [show (1:ℝ)/(1/4) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

theorem smallSet : (range ⌈(2:ℝ)^((1:ℝ)/(1/4))⌉₊).filter Nat.Prime = smallPrimes := by
  rw [smallThreshold,show ⌈(16:ℝ)⌉₊=16 by norm_num]
  decide

theorem fourthWeight {p : ℕ} (a : ℕ) :
    (primeWeight (1/4) p a)^4 = ((a:ℝ)+1)^4/(p:ℝ)^a := by
  rw [primeWeight,div_pow,← Real.rpow_mul_natCast (by positivity),
    show (1/4:ℝ)*a*↑(4:ℕ) = a by push_cast; ring,Real.rpow_natCast]

theorem maxSmall {p : ℕ} (hp : p ∈ smallPrimes) (a : ℕ) :
    (a+1)^4 * p^(optimal p) ≤ (optimal p+1)^4 * p^a := by
  have hp' : 2 ≤ p := by simp [smallPrimes] at hp; omega
  induction a with
  | zero =>
    simp [smallPrimes] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ a ih =>
    by_cases ha : a < 5
    · simp [smallPrimes] at hp
      interval_cases a <;> rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have he : (a+1+1)^4 ≤ (a+1)^4 * p := by
      have h₀ := Nat.pow_le_pow_left (show 6*(a+1+1) ≤ 7*(a+1) by omega) 4
      rw [mul_pow,mul_pow] at h₀
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6^4)
      apply h₀.trans
      rw [mul_comm ((a+1)^4),← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ p a,← mul_assoc]
    exact (Nat.mul_le_mul_right _ he).trans (by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ ih)

theorem sharpEstimate (n : ℕ) (hn : 0 < n) :
    (n.divisors.card:ℝ) ≤ 8.55 * (n:ℝ)^(1/4:ℝ) := by
  let b (p) := primeWeight (1/4) p (optimal p)
  have hs : ∀ p ∈ smallPrimes, Nat.Prime p := by decide
  have h (p : ℕ) (hp : p.Prime) (a : ℕ) :
      primeWeight (1/4) p a ≤ if p ∈ smallPrimes then b p else 1 := by
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    split
    next hm =>
      unfold b
      rw [← pow_le_pow_iff_left₀ (by unfold primeWeight; positivity)
        (by unfold primeWeight; positivity) (by decide : 4 ≠ 0),fourthWeight,fourthWeight,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast maxSmall hm a
    next hm =>
      apply largePrimeWeight (by norm_num) hp
      by_contra! ht
      exact hm (by rw [← smallSet]; exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ht),hp⟩)
  apply (divisorEstimate smallPrimes b hs h n hn).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₀ : 0 ≤ ∏ p ∈ smallPrimes, b p :=
    prod_nonneg (fun p _ => by unfold b primeWeight; positivity)
  rw [← pow_le_pow_iff_left₀ h₀ (by norm_num) (by decide : 4 ≠ 0),← prod_pow]
  unfold b
  simp_rw [fourthWeight]
  norm_num [smallPrimes,optimal]

theorem logBound5 : 1.609437 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609439 := by
  have hh := Real.abs_log_sub_add_sum_range_le (x:=-1/4) (by norm_num) 12
  rw [show 1-(-1/4:ℝ) = 5/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hh
  norm_num [Finset.sum_range_succ] at hh
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  constructor <;> linarith only [ha,hb,Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem logBound7 : 1.945909 ≤ Real.log 7 ∧ Real.log 7 ≤ 1.945911 := by
  have hh := Real.abs_log_sub_add_sum_range_le (x:=1/8) (by norm_num) 12
  rw [show 1-(1/8:ℝ) = 7/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hh
  norm_num [Finset.sum_range_succ] at hh
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  constructor <;> linarith only [ha,hb,Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem logBound11 : 2.397894 ≤ Real.log 11 ∧ Real.log 11 ≤ 2.397896 := by
  have hh := Real.abs_log_sub_add_sum_range_le (x:=5/16) (by norm_num) 12
  rw [show 1-(5/16:ℝ) = 11/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hh
  norm_num [Finset.sum_range_succ] at hh
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  constructor <;> linarith only [ha,hb,Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem logBound13 : 2.564948 ≤ Real.log 13 ∧ Real.log 13 ≤ 2.564951 := by
  have hh := Real.abs_log_sub_add_sum_range_le (x:=3/16) (by norm_num) 12
  rw [show 1-(3/16:ℝ) = 13/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hh
  norm_num [Finset.sum_range_succ] at hh
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  constructor <;> linarith only [ha,hb,Real.log_two_gt_d9,Real.log_two_lt_d9]

noncomputable def lnLo (p : ℕ) : ℝ :=
  match p with
  | 2 => 0.693147
  | 3 => 1.098612
  | 5 => 1.609437
  | 7 => 1.945909
  | 11 => 2.397894
  | _ => 2.564948

noncomputable def lnHi (p : ℕ) := lnLo p + (0.000003:ℝ)

theorem logWindow {p : ℕ} (hp : p ∈ smallPrimes) :
    0 < lnLo p ∧ lnLo p ≤ Real.log p ∧ Real.log p ≤ lnHi p := by
  simp [smallPrimes] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [lnHi,lnLo] <;>
    constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9,
      Real.log_three_gt_d9,Real.log_three_lt_d9,logBound5.1,logBound5.2,
      logBound7.1,logBound7.2,logBound11.1,logBound11.2,logBound13.1,logBound13.2]

theorem fourthCap {p : ℕ} (hp : 0 < p) :
    divisorCap (1/4) p ^ 4 = (256*p:ℝ)/(Real.log p*Real.exp 1)^4 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [divisorCap,div_pow,one_pow,mul_pow,← Real.exp_nat_mul,
    show (↑(4:ℕ):ℝ)*(1-1/4*Real.log p) = ↑(4:ℕ)*1-Real.log p by norm_num;ring,
    Real.exp_sub,Real.exp_log hp',Real.exp_nat_mul]
  rw [← mul_div_assoc,div_div_eq_mul_div]
  ring

theorem capWindow {p : ℕ} (hp : p ∈ smallPrimes) :
    (256*p:ℝ)/(lnHi p * 2.718282)^4 ≤ divisorCap (1/4) p ^ 4 ∧
    divisorCap (1/4) p ^ 4 ≤ (256*p:ℝ)/(lnLo p * 2.718281)^4 := by
  have h : Nat.Prime p := (mem_filter.mp (show p ∈ (range ⌈(2:ℝ)^((1:ℝ)/(1/4))⌉₊).filter
    Nat.Prime by rwa [smallSet])).2
  rw [fourthCap h.pos]
  obtain ⟨h₀,h₁,h₂⟩ := logWindow hp
  have h₃ := h₀.trans_le h₁
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul h₂
      (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (h₃.le.trans h₂)) 4
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul h₁
      (by linarith [Real.exp_one_gt_d9]) (by norm_num) h₃.le) 4

theorem constantBand : 9.11 ≤ mxDivConst (1/4) ∧ mxDivConst (1/4) < 9.12 := by
  have he : mxDivConst (1/4) = ∏ p ∈ smallPrimes, divisorCap (1/4) p := by
    rw [mxDivConst,smallSet]
    rfl
  have hp : 0 ≤ mxDivConst (1/4) := by
    rw [he]
    apply prod_nonneg
    intro p hp
    obtain ⟨h₀,h₁,_⟩ := logWindow hp
    have := h₀.trans_le h₁
    unfold divisorCap
    positivity
  rw [← pow_le_pow_iff_left₀ (by norm_num) hp (by decide : 4 ≠ 0),
    ← pow_lt_pow_iff_left₀ hp (by norm_num) (by decide : 4 ≠ 0),he,← prod_pow]
  constructor
  · apply le_trans _ (prod_le_prod₀ (fun p _ => by positivity)
      (fun p hp => (capWindow hp).1))
    norm_num [smallPrimes,lnHi,lnLo]
  · apply lt_of_le_of_lt (prod_le_prod₀ (fun p _ => by positivity)
      (fun p hp => (capWindow hp).2))
    norm_num [smallPrimes,lnLo]

theorem prove_claim_86 : Audit.A2785.claim_86 := by
  exact ⟨fun _ he => basicEstimate he,fun _ _ he hp => thresholdIff he hp,constantBand,sharpEstimate⟩

end Sub.S8130
