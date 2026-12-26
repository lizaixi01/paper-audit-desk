import Mathlib
import Audit.A6964

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9786

open Audit.A6964

/- The finite list in the statement is used literally. -/
lemma listed_iff {l s : ℕ} : l ∈ primesBelow s ↔ l < s ∧ Nat.Prime l := by
  simp only [primesBelow, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Nat.prime_def_lt]
  constructor
  · rintro ⟨hlt, hl, hall⟩
    refine ⟨hlt, hl, fun d hd hdv => ?_⟩
    have hd0 := Nat.pos_of_dvd_of_pos hdv (show 0 < l by omega)
    by_contra hn
    have hd2 : 2 ≤ d := by omega
    have := hall d hd
    simp [hd2, Nat.mod_eq_zero_of_dvd hdv] at this
  · rintro ⟨hlt, hl, hall⟩
    refine ⟨hlt, hl, fun d hd => ?_⟩
    split
    · have hn : l % d ≠ 0 := fun h => by
        have := hall d hd (Nat.dvd_of_mod_eq_zero h)
        omega
      simp [hn]
    · rfl

lemma listed_nodup (s : ℕ) : (primesBelow s).Nodup :=
  List.nodup_range.filter _

lemma listed_pos (s : ℕ) : 0 < (primesBelow s).prod :=
  List.prod_pos fun _ h => (listed_iff.mp h).2.pos

def shiftTarget (p r l : ℕ) : ℤ :=
  let A := ((p : ℤ) + r) / 2
  if l = p ∨ l = r then -A else A

def canonRem (p r l : ℕ) := (shiftTarget p r l % (l : ℤ)).toNat

lemma rem_iff {p r l d : ℕ} (hl : Nat.Prime l) :
    d ≡ canonRem p r l [MOD l] ↔ (l : ℤ) ∣ (d : ℤ) - shiftTarget p r l := by
  have hz : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have he : (canonRem p r l : ℤ) ≡ shiftTarget p r l [ZMOD (l : ℤ)] := by
    unfold canonRem
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz)]
    exact Int.mod_modEq _ _
  rw [← Int.natCast_modEq_iff, ← Int.modEq_iff_dvd]
  exact ⟨fun h => (h.trans he).symm, fun h => h.symm.trans he.symm⟩

lemma crt_iff {p r d : ℕ} :
    crtResidue p r d ↔ ∀ l ∈ primesBelow (p+r), d ≡ canonRem p r l [MOD l] := by
  constructor
  · intro h l hl
    obtain ⟨hlt, hpr⟩ := listed_iff.mp hl
    exact (rem_iff hpr).mpr (h l hlt (Nat.prime_def.mp hpr))
  · intro h l hlt hpr
    have hp := Nat.prime_def.mpr hpr
    exact (rem_iff hp).mp (h l (listed_iff.mpr ⟨hlt, hp⟩))

lemma prime_crt (p r : ℕ) :
    ∃ d₀ < (primesBelow (p+r)).prod, crtResidue p r d₀ ∧
      (∀ e < (primesBelow (p+r)).prod, crtResidue p r e → e = d₀) ∧
      ∀ d : ℕ, d % (primesBelow (p+r)).prod = d₀ % (primesBelow (p+r)).prod →
        crtResidue p r d := by
  let L := primesBelow (p+r)
  have co : L.Pairwise (Function.onFun Nat.Coprime id) :=
    (listed_nodup _).pairwise_of_forall_ne fun _ hi _ hj hn =>
      (Nat.coprime_primes (listed_iff.mp hi).2 (listed_iff.mp hj).2).mpr hn
  let z := Nat.chineseRemainderOfList (canonRem p r) id L co
  have hz : z.val < L.prod := by
    simpa using Nat.chineseRemainderOfList_lt_prod (canonRem p r) id L co
      (fun _ hi => (listed_iff.mp hi).2.ne_zero)
  refine ⟨z.val, hz, crt_iff.mpr z.property, ?_, ?_⟩
  · intro e he hc
    have ht : e ≡ z.val [MOD L.prod] := by
      simpa using Nat.chineseRemainderOfList_modEq_unique (canonRem p r) id L co
        (z := e) (crt_iff.mp hc)
    exact ht.eq_of_lt_of_lt he hz
  · intro d hd
    have hd' : d ≡ z.val [MOD L.prod] := hd
    exact crt_iff.mpr fun l hl => (hd'.of_dvd (List.dvd_prod hl)).trans (z.property l hl)

lemma crt_shift {p r A d l : ℕ} (hs : p+r = 2*A) (hc : crtResidue p r d)
    (hlt : l < p+r) (hl : Nat.Prime l) :
    (l : ℤ) ∣ (d : ℤ) - (if l = p ∨ l = r then -(A : ℤ) else (A : ℤ)) := by
  have e : ((p : ℤ) + r) / 2 = A := by omega
  have h := hc l hlt (Nat.prime_def.mp hl)
  dsimp only at h
  rw [e] at h
  exact h

lemma other_prime {p r x : ℕ} (hpr : p < r) (hbig : p+r < p^2)
    (hx : 1 < x) (hx' : x < p+r) (hp : x ≠ p) (hr : x ≠ r) :
    ∃ l : ℕ, Nat.Prime l ∧ l < p+r ∧ l ≠ p ∧ l ≠ r ∧ l ∣ x := by
  by_cases h : Nat.Prime x
  · exact ⟨x, h, hx', hp, hr, dvd_refl _⟩
  have he := Nat.minFac_sq_le_self (by omega : 0 < x) h
  have hv : x.minFac < p := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  exact ⟨x.minFac, Nat.minFac_prime (by omega), by omega, by omega, by omega, Nat.minFac_dvd _⟩

/- For x = A + h in the open interval (0,2A), find a prime witnessing
   both divisibilities at once. This works even for the least residue d. -/
lemma hit_prime {p r A d x : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) (hx : 0 < x) (hx' : x < 2*A) :
    ∃ l : ℕ, Nat.Prime l ∧ l ∣ x * (2*A-x) ∧
      (l : ℤ) ∣ (d : ℤ) + x - A := by
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have special : ∀ l : ℕ, Nat.Prime l → (l = p ∨ l = r) → l ∣ 2*A-x →
      (l : ℤ) ∣ (d : ℤ) + x - A := by
    intro l hl hcase hlx
    have hv := crt_shift hs hc (show l < p+r by omega) hl
    rw [ite_eq_left hcase] at hv
    have ht := Int.natCast_dvd_natCast.mpr hlx
    have he : (d : ℤ) + x - A = ((d : ℤ) - - (A : ℤ)) - (↑(2*A-x : ℕ) : ℤ) := by omega
    rw [he]
    exact dvd_sub hv ht
  by_cases h1 : x = 1 ∨ x = r
  · have hv : p ∣ 2*A-x := by
      rcases h1 with h1|h1
      · rw [show 2*A-x = p+(r-1) by omega]
        exact dvd_add (dvd_refl _) hdiv
      · rw [show 2*A-x = p by omega]
    exact ⟨p, hp, dvd_mul_of_dvd_right hv _, special p hp (.inl rfl) hv⟩
  by_cases h2 : x = p
  · have hv : r ∣ 2*A-x := by rw [show 2*A-x = r by omega]
    exact ⟨r, hr, dvd_mul_of_dvd_right hv _, special r hr (.inr rfl) hv⟩
  obtain ⟨l, hl, hlt, hlp, hlr, hlx⟩ :=
    other_prime hpr hbig (show 1 < x by omega) (by omega) h2 (by omega)
  have hv := crt_shift hs hc hlt hl
  rw [ite_eq_right (not_or.mpr ⟨hlp, hlr⟩)] at hv
  refine ⟨l, hl, dvd_mul_of_dvd_left hlx _, ?_⟩
  rw [show (d : ℤ) + x - A = (d : ℤ) - A + x by omega]
  exact dvd_add hv (Int.natCast_dvd_natCast.mpr hlx)

lemma adjacent_left {q u : ℕ} (h : Nat.Prime q) (hu : 0 < u)
    (h₀ : q ∣ u-1) (h₁ : q ∣ u) : False := by
  have hd := Nat.dvd_sub h₁ h₀
  rw [show u - (u-1) = 1 by omega] at hd
  exact h.not_dvd_one hd

/- The cited general estimate for the second minimum is unnecessary here.
   If u-1 fails, the obstructing prime has to be 2A+1. This forces v+1
   to be coprime to u, where u = d-A and v = d+A. -/
lemma near_coprime {p r A d u v : ℕ} (hp : 2 < p) (hr : p+1 < r)
    (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hc : crtResidue p r d)
    (hu : u+A = d) (hv : v = d+A) (hu0 : 0 < u) :
    Nat.Coprime (u-1) (u*v) ∨ Nat.Coprime (v+1) (u*v) := by
  by_cases h : Nat.Coprime (u-1) (u*v)
  · exact Or.inl h
  obtain ⟨q,hq,hq₀,hq₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hqv := (hq.dvd_mul.mp hq₁).resolve_left (adjacent_left hq hu0 hq₀)
  have hqs : q ∣ p+r+1 := by
    rw [show p+r+1 = v - (u-1) by omega]
    exact Nat.dvd_sub hqv hq₀
  have hn : q ≠ p ∧ q ≠ r := by
    constructor
    · intro e
      subst q
      have hs' : p ∣ p+(r-1) := dvd_add (dvd_refl _) hdiv
      have h2 := Nat.dvd_sub hqs hs'
      rw [show p+r+1-(p+(r-1)) = 2 by omega] at h2
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h2) hp
    · intro e
      subst q
      have hm := Nat.dvd_sub hqs (dvd_refl r)
      rw [show p+r+1-r = p+1 by omega] at hm
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hm) hr
  have eq : q = p+r+1 := by
    have hq2 := hq.two_le
    have hle := Nat.le_of_dvd (by omega) hqs
    by_contra ne
    have hneq : q ≠ p+r := by
      intro e
      rw [← e] at hqs
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hqs)
    have h1 := crt_shift hs hc (show q < p+r by omega) hq
    rw [ite_eq_right (not_or.mpr hn), show (d : ℤ) - A = u by omega] at h1
    exact adjacent_left hq hu0 hq₀ (Int.natCast_dvd_natCast.mp h1)
  right
  by_contra bad
  obtain ⟨t,ht,ht₁,ht₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have htu : t ∣ u := (ht.dvd_mul.mp ht₂).resolve_right fun htv =>
    ht.not_dvd_one ((Nat.dvd_add_iff_right htv).mpr ht₁)
  have htq : t ∣ q := by
    rw [show q = v+1-u by omega]
    exact Nat.dvd_sub ht₁ htu
  have : t = q := (Nat.dvd_prime hq).mp htq |>.resolve_left ht.ne_one
  subst t
  exact adjacent_left hq hu0 hq₀ htu

lemma next_pair {p r A d : ℕ} (hp : 2 < p) (hr : p+1 < r)
    (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hc : crtResidue p r d)
    (ha : 4 ≤ A) (hd : A^2 ≤ d) :
    coprimePair (d^2-A^2+1) (2*d+1) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show A ≤ d by nlinarith)
  let v := d + A
  have h0 : 2 ≤ u := by nlinarith
  have hv : v = d+A := rfl
  have hn : d^2-A^2 = u*v := by
    apply Nat.sub_eq_of_eq_add
    rw [hv,hu]
    ring
  rw [hn]
  rcases near_coprime hp hr hs hdiv hc (show u+A = d by omega) hv (by omega) with h|h
  · refine ⟨u-1,v+2,by omega,by omega,?_,by omega,?_⟩
    · have hlin : v+3 ≤ 2*u := by nlinarith
      rw [Nat.sub_mul, one_mul]
      have : u*v + 1 + (v+2) ≤ u*(v+2) := by nlinarith
      omega
    · simpa only [Nat.add_sub_cancel] using (Nat.coprime_iff_gcd_eq_one.mp h)
  · refine ⟨v+1,u,by omega,by omega,?_,by omega,?_⟩
    · nlinarith
    · simpa only [Nat.add_sub_cancel] using (Nat.coprime_iff_gcd_eq_one.mp h)

lemma first_minimum {A d : ℕ} (ha : 0 < A) (hd : A^2 ≤ d) :
    isMinimum (positivePair (d^2-A^2+1)) (2*d) := by
  have hd0 : 0 < d := by nlinarith
  have hd2 : A^2 ≤ d^2 := by nlinarith
  have he : d^2-A^2+A^2 = d^2 := Nat.sub_add_cancel hd2
  refine ⟨⟨d,d,hd0,hd0,by nlinarith,by omega⟩,?_⟩
  rintro j hj ⟨a,b,_,_,hab,rfl⟩
  have hi : d^2 + 1 ≤ a*b + d := by omega
  have hj' : a+b+1 ≤ 2*d := by omega
  zify at hi hj'
  nlinarith [sq_nonneg ((a : ℤ) - b)]

lemma in_window {a b A d : ℕ} (hs : 2*d = a+b) (hm : d^2-A^2+1 ≤ a*b) :
    d < a+A := by
  have h1 : d^2 < a*b + A^2 := by omega
  by_contra! hh
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hh
  have hb : b = a + 2*A + 2*u := by omega
  rw [hb, hu] at h1
  nlinarith

lemma no_pair {p r A d : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) (hd : A^2 ≤ d) :
    ¬ coprimePair (d^2-A^2+1) (2*d) := by
  rintro ⟨a,b,_,_,hm,hab,hg⟩
  have hleft := in_window hab hm
  have hright := in_window (a := b) (b := a) (d := d) (A := A) (by omega) (by rwa [mul_comm])
  let x := a+A-d
  have hx : 0 < x := by unfold x; omega
  have hx' : x < 2*A := by unfold x; omega
  have he : a+A = d+x := by unfold x; omega
  obtain ⟨l,hl,hl₁,hl₂⟩ := hit_prime hp hr hpr hs hdiv hbig hc hx hx'
  rw [show (d : ℤ) + x - A = a by omega] at hl₂
  have hla := Int.natCast_dvd_natCast.mp hl₂
  have ht : d^2-A^2 + x*(2*A-x) = a*b := by
    have hle : A^2 ≤ d^2 := by nlinarith
    zify [hle, hx'.le] at he hab ⊢
    linear_combination (a : ℤ) * hab + ((a : ℤ) - d + x - A) * he
  have hln : l ∣ d^2-A^2 :=
    (Nat.dvd_add_iff_left hl₁).mpr (ht.symm ▸ dvd_mul_of_dvd_left hla b)
  rw [Nat.add_sub_cancel] at hg
  have hlg := Nat.dvd_gcd hla hln
  rw [hg] at hlg
  exact hl.not_dvd_one hlg

lemma reached {p r A d : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hp2 : 2 < p) (hpr : p+1 < r) (hs : p+r = 2*A)
    (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) (ha : 4 ≤ A) (hd : A^2 ≤ d) :
    exceptional (d^2-A^2) := by
  have hfirst := first_minimum (show 0 < A by omega) hd
  have hnext := next_pair hp2 hpr hs hdiv hc ha hd
  have hnone := no_pair hp hr (by omega) hs hdiv hbig hc hd
  have hd4 : 4 ≤ d := by nlinarith
  have hlow : A^2 + 2 ≤ d^2 := by nlinarith
  refine ⟨by omega,2*d,2*d+1,hfirst,⟨hnext,?_⟩,rfl⟩
  intro t ht h
  by_cases e : t = 2*d
  · exact hnone (e ▸ h)
  obtain ⟨a,b,h₁,h₂,hm,hab,_⟩ := h
  exact hfirst.2 t (by omega) ⟨a,b,h₁,h₂,hm,hab⟩

lemma window_decomp {h : ℤ} {A : ℕ} (hh : h ∈ J 0 (A^2)) :
    ∃ x : ℕ, 0 < x ∧ x < 2*A ∧ h = (x : ℤ) - A ∧
      deficit 0 (A^2) h = x * (2*A-x) := by
  have hsq := of_decide_eq_true (List.mem_filter.mp hh).2
  push_cast at hsq
  rw [add_zero] at hsq
  have hu : h < A := by nlinarith
  have hl : -(A : ℤ) < h := by nlinarith
  let x := ((A : ℤ)+h).toNat
  have hx : (x : ℤ) = (A : ℤ)+h := Int.toNat_of_nonneg (by omega)
  have hx' : x < 2*A := by omega
  refine ⟨x, by omega, hx', by omega, ?_⟩
  unfold deficit
  push_cast
  rw [add_zero]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hsq.le), Int.natCast_mul,
    Int.natCast_sub hx'.le, hx]
  push_cast
  ring

lemma positive_deficits (A : ℕ) :
    0 < ((J 0 (A^2)).map (deficit 0 (A^2))).prod := by
  apply List.prod_pos
  intro n hn
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hn
  obtain ⟨x,hx,hx',_,he⟩ := window_decomp hh
  rw [he]
  exact Nat.mul_pos hx (by omega)

lemma divides_rad {l n : ℕ} (hl : Nat.Prime l) (hn : 0 < n) (hd : l ∣ n) :
    l ∣ rad n := by
  apply List.dvd_prod
  apply List.mem_filter.mpr
  exact ⟨listed_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd),hl⟩,
    by simp [Nat.mod_eq_zero_of_dvd hd]⟩

lemma rad_pos (n : ℕ) : 0 < rad n := by
  apply List.prod_pos
  intro l hl
  exact (listed_iff.mp (List.mem_filter.mp hl).1).2.pos

lemma period_divides (A : ℕ) :
    modOffset 0 (A^2) ∣ (primesBelow (2*A)).prod := by
  let z := ((J 0 (A^2)).map (deficit 0 (A^2))).prod
  let L := (primesBelow (z+1)).filter (fun p => z % p == 0)
  have sub : L ⊆ primesBelow (2*A) := by
    intro l hl
    obtain ⟨hlist,hmod⟩ := List.mem_filter.mp hl
    have hp := (listed_iff.mp hlist).2
    have hd : l ∣ z := Nat.dvd_of_mod_eq_zero (eq_of_beq hmod)
    obtain ⟨y,hy,hly⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hy
    obtain ⟨x,hx,hx',_,he⟩ := window_decomp hh
    rw [he] at hly
    refine listed_iff.mpr ⟨?_,hp⟩
    rcases hp.dvd_mul.mp hly with h1 | h2
    · exact lt_of_le_of_lt (Nat.le_of_dvd hx h1) hx'
    · have := Nat.le_of_dvd (by omega : 0 < 2*A-x) h2
      omega
  have hn : L.Nodup := (listed_nodup _).filter _
  exact Multiset.prod_dvd_prod_of_le (Multiset.coe_le.mpr (hn.subperm sub))

lemma positive_count {p r A d : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) :
    0 < residueCount 0 (A^2) := by
  let M := modOffset 0 (A^2)
  have hm : 0 < M := rad_pos _
  refine List.length_pos_iff_exists_mem.mpr
    ⟨d % M, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt d hm),?_⟩⟩
  apply List.all_eq_true.mpr
  intro h hh
  obtain ⟨x,hx,hx',hx₀,he⟩ := window_decomp hh
  obtain ⟨l,hl,hld,hlx⟩ := hit_prime hp hr hpr hs hdiv hbig hc hx hx'
  rw [← he] at hld
  have hlm : l ∣ M := divides_rad hl (positive_deficits A)
    (hld.trans (List.dvd_prod (List.mem_map.mpr ⟨h,hh,rfl⟩)))
  have hmod := Nat.modEq_iff_dvd.mp ((Nat.mod_modEq d M).of_dvd hlm)
  have hshift : (l : ℤ) ∣ (↑(d % M) : ℤ) + h := by
    rw [show (↑(d % M) : ℤ) + h = ((d : ℤ) + x - A) - ((d : ℤ) - ↑(d % M)) by omega]
    exact dvd_sub hlx hmod
  have hv : l ∣ ((↑(d % M) : ℤ) + h).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hshift)
  have hd : 0 < deficit 0 (A^2) h := by rw [he]; exact Nat.mul_pos hx (by omega)
  exact decide_eq_true (lt_of_lt_of_le hl.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) (Nat.dvd_gcd hv hld)))

theorem prove_claim_4 : Audit.A6964.claim_4 := by
  intro p r hpr hp' hr' hop hor hdiv hbig
  have hp := Nat.prime_def.mpr hp'
  have hr := Nat.prime_def.mpr hr'
  have hp₂ := hp.two_le
  let A := (p+r)/2
  have hs : p+r = 2*A := by unfold A; omega
  have hp₃ : 2 < p := by omega
  have hgap : p+1 < r := by omega
  have ha : 4 ≤ A := by omega
  obtain ⟨d₀,hd₀,hc,hunique,hlift⟩ := prime_crt p r
  refine ⟨d₀,hd₀,hc,hunique,?_,rad_pos _,?_⟩
  · intro d hd hmod
    exact reached hp hr hp₃ hgap hs hdiv hbig (hlift d hmod) ha hd
  · have hpos := positive_count hp hr hpr hs hdiv hbig hc
    have hle := Nat.le_of_dvd (listed_pos (2*A)) (period_divides A)
    rw [← hs] at hle
    exact hle.trans (Nat.le_mul_of_pos_left _ hpos)

end Sub.S9786
