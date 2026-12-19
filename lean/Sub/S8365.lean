import Mathlib
import Audit.A3588

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8365

open Audit.A3588 Polynomial Finset UniqueFactorizationMonoid
open scoped Classical Polynomial Cardinal NNReal

-- arXiv 1008.0884v1, Proposition 5.1.7 and Lemma 5.1.10.
-- The prime field case is the public theorem 38. The proof of the
-- rational function step is included as a local lemma for this file.
variable {K L : Type} [Field K] [Field L]

abbrev RF (K : Type) [Field K] := FractionRing K[X]

noncomputable def incP : K[X] →+* RF K := algebraMap K[X] (RF K)

lemma incI : Function.Injective (incP (K := K)) := IsFractionRing.injective _ _

lemma incNZ {p : K[X]} (hp : p ≠ 0) : incP p ≠ 0 := (map_ne_zero_iff _ incI).mpr hp

lemma repP (x : RF K) : ∃ p q : K[X], q ≠ 0 ∧ incP p / incP q = x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective K[X] x
  exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp hb,e⟩

lemma repMonic (x : RF K) : ∃ d : K[X], d.Monic ∧ ∃ p, x * incP d = incP p := by
  obtain ⟨p,q,hq,rfl⟩ := repP x
  let c := C q.leadingCoeff⁻¹
  refine ⟨q*c, monic_mul_leadingCoeff_inv hq, p*c, ?_⟩
  rw [map_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ (incNZ hq)]

lemma incMulCancel {d : K[X]} (hd : d.Monic) {x y : RF K} (n : ℕ)
    (he : x * incP d ^ n = y * incP d ^ n) : x = y :=
  mul_right_cancel₀ (pow_ne_zero n (incNZ hd.ne_zero)) he

def clears (A : Subring K) (D : K[X]) (x : RF K) (n : ℕ) : Prop :=
  ∃ p ∈ liftsRing A.subtype, x * incP D ^ n = incP p

lemma clearUp {A : Subring K} {D : K[X]} (hD : D ∈ liftsRing A.subtype)
    {x : RF K} {a b : ℕ} (h : clears A D x a) (hab : a ≤ b) : clears A D x b := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  refine ⟨p * D ^ k, mul_mem hp (pow_mem hD _), ?_⟩
  rw [map_mul, map_pow, ← e, pow_add, mul_assoc]

lemma cancelD {A : Subring K} {D p : K[X]} (hD : D.Monic)
    (hD' : D ∈ liftsRing A.subtype) (h : D*p ∈ liftsRing A.subtype) :
    p ∈ liftsRing A.subtype := by
  rw [← lifts_iff_liftsRing] at hD' h ⊢
  obtain ⟨d,hd,_,hm⟩ := lifts_and_natDegree_eq_and_monic hD' hD
  obtain ⟨q,hq⟩ := (mem_lifts _).mp h
  refine (mem_lifts _).mpr ⟨q /ₘ d, ?_⟩
  rw [map_divByMonic _ hm, hd, hq, mul_divByMonic_cancel_left _ hD]

lemma clearDown {A : Subring K} {D : K[X]} (hD : D.Monic)
    (hd : D ∈ liftsRing A.subtype) {x : RF K} {n : ℕ} {p : K[X]}
    (hp : p ∈ liftsRing A.subtype) (e : x * incP D ^ (n+1) = incP p) (dv : D ∣ p) :
    clears A D x n := by
  obtain ⟨q,rfl⟩ := dv
  refine ⟨q, cancelD hD hd hp, mul_right_cancel₀ (incNZ hD.ne_zero) ?_⟩
  rw [mul_assoc, ← pow_succ, e, map_mul, mul_comm]

lemma clearGenerators (B : Subring (RF K)) (hB : grFG B) :
    ∃ (A : Subring K) (D : K[X]), grFG A ∧ D.Monic ∧ D ∈ liftsRing A.subtype ∧
      ∀ x ∈ B, ∃ n : ℕ, clears A D x n := by
  obtain ⟨S,rfl⟩ := hB
  choose d hd u hu using (fun x : RF K => repMonic x)
  let D := ∏ x ∈ S, d x
  have gens : ∀ x : S, ∃ p : K[X], x.val * incP D = incP p := by
    intro x
    obtain ⟨c,hc⟩ := dvd_prod_of_mem d x.property
    refine ⟨u x.val * c, ?_⟩
    unfold D
    rw [hc, map_mul, ← mul_assoc, hu, map_mul]
  choose p ep using gens
  let T := insert D (S.attach.image p)
  let H := T.biUnion Polynomial.coeffs
  let A := Subring.closure (H : Set K)
  have hcoeff : ∀ q ∈ T, q ∈ liftsRing A.subtype := by
    intro q hq
    rw [← lifts_iff_liftsRing, lifts_iff_coeffs_subset_range]
    intro z hz
    exact ⟨⟨z, Subring.subset_closure (show z ∈ H from mem_biUnion.mpr ⟨q,hq,hz⟩)⟩,rfl⟩
  have hD := hcoeff D (mem_insert_self _ _)
  refine ⟨A,D,⟨H,rfl⟩,monic_prod_of_monic S d (fun x _ => hd x), hD, ?_⟩
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    let y : S := ⟨x,hx⟩
    exact ⟨1,p y,hcoeff _ (mem_insert_of_mem (mem_image_of_mem p (mem_attach S y))),
      by rw [pow_one]; exact ep y⟩
  | zero => exact ⟨0,0,zero_mem _,by simp⟩
  | one => exact ⟨0,1,one_mem _,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨i,hi⟩ := ix
    obtain ⟨j,hj⟩ := iy
    obtain ⟨a,ha,ea⟩ := clearUp hD hi (le_max_left i j)
    obtain ⟨b,hb,eb⟩ := clearUp hD hj (le_max_right i j)
    exact ⟨max i j,a+b,add_mem ha hb,by rw [add_mul,ea,eb,map_add]⟩
  | neg x _ ix =>
    obtain ⟨i,a,ha,ea⟩ := ix
    exact ⟨i,-a,neg_mem ha,by rw [neg_mul,ea,map_neg]⟩
  | mul x y _ _ ix iy =>
    obtain ⟨i,a,ha,ea⟩ := ix
    obtain ⟨j,b,hb,eb⟩ := iy
    exact ⟨i+j,a*b,mul_mem ha hb,by rw [pow_add,mul_mul_mul_comm,ea,eb,map_mul]⟩

-- The discrete gap for a Gauss norm can be any number in (0,1).
lemma liftPlace (v : K[X] → ℝ)
    (hn : ∀ a, 0 ≤ v a) (hz : ∀ a, v a = 0 ↔ a = 0)
    (hm : ∀ a b, v (a*b) = v a * v b)
    (ha : ∀ a b, v (a+b) ≤ max (v a) (v b))
    (gap : ∃ η, 0 < η ∧ η < 1 ∧ ∀ a b, b ≠ 0 → v a / v b < 1 → v a / v b ≤ η) :
    ∃ w : RF K → ℝ, grDiscrete w ∧ ∀ a, w (incP a) = v a := by
  obtain ⟨η,hη,hη',hg⟩ := gap
  have vn {a : K[X]} (h : a ≠ 0) : v a ≠ 0 := mt (hz a).mp h
  have one : v 1 = 1 := mul_left_cancel₀ (vn one_ne_zero) (by simpa using (hm 1 1).symm)
  choose f g hne eq using (fun x : RF K => repP x)
  let w (x : RF K) := v (f x) / v (g x)
  have ratio (a b : K[X]) (hb : b ≠ 0) : w (incP a / incP b) = v a / v b := by
    let x := incP a / incP b
    have e := (div_eq_div_iff (incNZ (hne x)) (incNZ hb)).mp (eq x)
    rw [← map_mul, ← map_mul] at e
    exact (div_eq_div_iff (vn (hne x)) (vn hb)).mpr (by rw [← hm, ← hm, incI e])
  refine ⟨w, ⟨fun _ => div_nonneg (hn _) (hn _), ?_, ?_, ?_, η,hη,hη',?_⟩, ?_⟩
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := repP x
    rw [ratio _ _ hb, div_eq_zero_iff, div_eq_zero_iff, hz, or_iff_left (vn hb),
      or_iff_left (incNZ hb), map_eq_zero_iff _ incI]
  · intro x y
    obtain ⟨a,b,hb,rfl⟩ := repP x
    obtain ⟨c,d,hd,rfl⟩ := repP y
    rw [ratio _ _ hb, ratio _ _ hd, div_mul_div_comm, ← map_mul, ← map_mul,
      ratio _ _ (mul_ne_zero hb hd), hm, hm, div_mul_div_comm]
  · intro x y
    obtain ⟨a,b,hb,rfl⟩ := repP x
    obtain ⟨c,d,hd,rfl⟩ := repP y
    rw [ratio _ _ hb, ratio _ _ hd, div_add_div _ _ (incNZ hb) (incNZ hd),
      ← map_mul, ← map_mul, ← map_mul, ← map_add, ratio _ _ (mul_ne_zero hb hd)]
    apply (div_le_div_of_nonneg_right (ha _ _) (hn _)).trans
    rw [← max_div_div_right (hn _), hm, hm, hm,
      mul_div_mul_right _ _ (vn hd), mul_div_mul_left _ _ (vn hb)]
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := repP x
    rw [ratio _ _ hb]
    exact hg _ _ hb
  · intro a
    simpa [one] using ratio a 1 one_ne_zero

lemma gaussPlace {v : K → ℝ} (hv : grDiscrete v) :
    ∃ w : RF K → ℝ, grDiscrete w ∧ ∀ (p : K[X]) (i : ℕ), v (p.coeff i) ≤ w (incP p) := by
  let g : AbsoluteValue K ℝ := {
    toFun := v
    map_mul' := hv.2.2.1
    nonneg' := hv.1
    eq_zero' := hv.2.1
    add_le' := fun a b => (hv.2.2.2.1 a b).trans (max_le
      (le_add_of_nonneg_right (hv.1 _)) (le_add_of_nonneg_left (hv.1 _))) }
  have hna : IsNonarchimedean g := hv.2.2.2.1
  have zn (p : K[X]) : gaussNorm g 1 p = 0 ↔ p = 0 :=
    gaussNorm_eq_zero_iff g _ (fun _ => (hv.2.1 _).mp) zero_lt_one
  obtain ⟨η,hη,hη',gap⟩ := hv.2.2.2.2
  have bound (p : K[X]) : ∃ a : K, gaussNorm g 1 p = v a := by
    obtain ⟨i,hi⟩ := exists_eq_gaussNorm g 1 p
    exact ⟨p.coeff i, by simpa using! hi⟩
  have lift := liftPlace (gaussNorm g 1) (fun p => gaussNorm_nonneg g p zero_le_one) zn
    (gaussNorm_mul hna zero_lt_one) (isNonarchimedean_gaussNorm g hna zero_le_one)
  have sep : ∀ a b : K[X], b ≠ 0 → gaussNorm g 1 a / gaussNorm g 1 b < 1 →
      gaussNorm g 1 a / gaussNorm g 1 b ≤ η := by
    intro a b hb
    obtain ⟨x,hx⟩ := bound a
    obtain ⟨y,hy⟩ := bound b
    have hny : y ≠ 0 := by
      intro e
      exact hb ((zn b).mp (hy.trans ((hv.2.1 y).mpr e)))
    rw [hx,hy,← grDiscDiv hv x y hny]
    exact gap _
  obtain ⟨w,hw,hval⟩ := lift ⟨η,hη,hη',sep⟩
  refine ⟨w,hw,fun p i => ?_⟩
  rw [hval]
  simpa using! le_gaussNorm g p (zero_le_one : (0:ℝ) ≤ 1) i

lemma integerPlace (m : K[X] → ℤ)
    (mul : ∀ p q, p ≠ 0 → q ≠ 0 → m (p*q) = m p + m q)
    (add : ∀ p q, p ≠ 0 → q ≠ 0 → p+q ≠ 0 → m (p+q) ≤ max (m p) (m q)) :
    ∃ w : RF K → ℝ, grDiscrete w ∧ ∀ p : K[X], p ≠ 0 → w (incP p) = Real.exp (m p) := by
  let v (p : K[X]) := if p = 0 then (0:ℝ) else Real.exp (m p)
  have hn (p : K[X]) : 0 ≤ v p := by unfold v; split <;> positivity
  have hz (p : K[X]) : v p = 0 ↔ p = 0 := by simp [v,Real.exp_ne_zero]
  have hm (p q : K[X]) : v (p*q) = v p * v q := by
    by_cases hp : p = 0
    · simp [hp,v]
    by_cases hq : q = 0
    · simp [hq,v]
    simp only [v,ite_eq_right hp,ite_eq_right hq,ite_eq_right (mul_ne_zero hp hq),
      mul p q hp hq, Int.cast_add,Real.exp_add]
  have ha (p q : K[X]) : v (p+q) ≤ max (v p) (v q) := by
    by_cases hp : p = 0
    · rw [hp,zero_add]; exact le_max_right .. 
    by_cases hq : q = 0
    · rw [hq,add_zero]; exact le_max_left .. 
    by_cases hs : p+q = 0
    · rw [(hz _).mpr hs]; exact (hn _).trans (le_max_left ..)
    simp only [v,ite_eq_right hp,ite_eq_right hq,ite_eq_right hs]
    rcases le_max_iff.mp (add p q hp hq hs) with e | e
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (by exact_mod_cast e))
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by exact_mod_cast e))
  have gap (p q : K[X]) (hq : q ≠ 0) : v p / v q < 1 → v p / v q ≤ Real.exp (-1) := by
    by_cases hp : p = 0
    · rw [(hz _).mpr hp, zero_div]
      exact fun _ => (Real.exp_pos _).le
    simp only [v,ite_eq_right hp,ite_eq_right hq, ← Real.exp_sub, Real.exp_lt_one_iff,
      Real.exp_le_exp]
    intro he
    have lt : m p < m q := by exact_mod_cast sub_neg.mp he
    exact_mod_cast (show m p - m q ≤ -1 by omega)
  obtain ⟨w,hw,ev⟩ := liftPlace v hn hz hm ha
    ⟨Real.exp (-1),Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num),gap⟩
  exact ⟨w,hw,fun p hp => by rw [ev,show v p = _ from ite_eq_right hp]⟩

lemma infinityPlace (K : Type) [Field K] :
    ∃ w : RF K → ℝ, grDiscrete w ∧ ∀ p : K[X], p ≠ 0 →
      w (incP p) = Real.exp p.natDegree := by
  have mul (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
      ((p*q).natDegree : ℤ) = p.natDegree + (q.natDegree : ℤ) := by
    exact_mod_cast natDegree_mul hp hq
  have add (p q : K[X]) :
      ((p+q).natDegree : ℤ) ≤ max (p.natDegree : ℤ) (q.natDegree : ℤ) := by
    exact_mod_cast natDegree_add_le p q
  obtain ⟨w,hw,ev⟩ := integerPlace (fun p : K[X] => p.natDegree) mul
    (fun p q _ _ _ => add p q)
  exact ⟨w,hw,fun p hp => by simpa using ev p hp⟩

lemma primePlace {q : K[X]} (hq : Prime q) :
    ∃ w : RF K → ℝ, grDiscrete w ∧ ∀ p : K[X], p ≠ 0 →
      w (incP p) = Real.exp (-(multiplicity q p : ℝ)) := by
  let m (p : K[X]) := -(multiplicity q p : ℤ)
  have mul (p r : K[X]) (hp : p ≠ 0) (hr : r ≠ 0) : m (p*r) = m p + m r := by
    simp only [m,multiplicity_mul hq (hq.finiteMultiplicity_iff_ne_zero.mpr (mul_ne_zero hp hr)),
      Nat.cast_add]
    omega
  have add (p r : K[X]) (e : p+r ≠ 0) : m (p+r) ≤ max (m p) (m r) := by
    have he : min (multiplicity q p) (multiplicity q r) ≤ multiplicity q (p+r) :=
      (hq.finiteMultiplicity_iff_ne_zero.mpr e).le_multiplicity_of_pow_dvd
        (dvd_add (pow_dvd_of_le_multiplicity (min_le_left _ _))
          (pow_dvd_of_le_multiplicity (min_le_right _ _)))
    unfold m
    omega
  obtain ⟨w,hw,ev⟩ := integerPlace m mul (fun p r _ _ => add p r)
  exact ⟨w,hw,fun p hp => by simpa [m] using ev p hp⟩

lemma placeEstimate {q D p : K[X]} {x : RF K} {n m : ℕ}
    {w : RF K → ℝ} (hw : grDiscrete w)
    (evalq : ∀ a : K[X], a ≠ 0 → w (incP a) = Real.exp (-(multiplicity q a : ℝ)))
    (hd : D ≠ 0) (hp : p ≠ 0) (eq : x * incP D ^ (m+1) = incP p)
    (hx : w x ≤ Real.exp n) (hn : n ≤ m) (hpos : 0 < multiplicity q D) :
    multiplicity q D ≤ multiplicity q p := by
  have power (i : ℕ) : w (incP D ^ i) = w (incP D) ^ i := by
    induction i with
    | zero => simp [grDiscOne hw]
    | succ i ih => rw [pow_succ,hw.2.2.1,ih,pow_succ]
  have h := mul_le_mul_of_nonneg_right hx (hw.1 (incP D ^ (m+1)))
  rw [← hw.2.2.1,eq,evalq p hp,power,evalq D hd,← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_exp] at h
  have he : ((m+1 : ℕ) : ℝ) * (multiplicity q D : ℝ) ≤
      (multiplicity q p : ℝ) + (n : ℝ) := by linarith
  have he' : (m+1)*multiplicity q D ≤ multiplicity q p + n := by exact_mod_cast he
  nlinarith [Nat.mul_le_mul_left m hpos]

lemma denominatorPlaces {D : K[X]} {A : Subring K} (hd : D.Monic)
    (ha : D ∈ liftsRing A.subtype) :
    ∃ N : Finset (RF K → ℝ), (∀ w ∈ N, grDiscrete w) ∧ ∀ (x : RF K) (n : ℕ),
      (∀ w ∈ N, w x ≤ Real.exp n) → (∃ m, clears A D x m) → clears A D x n := by
  let F := (normalizedFactors D).toFinset
  have hp (q : F) : Prime q.val :=
    prime_of_normalized_factor _ (Multiset.mem_toFinset.mp q.property)
  choose w hw he using fun q : F => primePlace (hp q)
  refine ⟨F.attach.image w,?_,?_⟩
  · intro v hv
    obtain ⟨q,_,rfl⟩ := mem_image.mp hv
    exact hw q
  intro x n hx hm
  obtain ⟨m,hm⟩ := hm
  induction m with
  | zero => exact clearUp ha hm (Nat.zero_le _)
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · exact clearUp ha hm h
    obtain ⟨p,hs,eq⟩ := hm
    apply ih
    apply clearDown hd ha hs eq
    by_cases pz : p = 0
    · rw [pz]; exact dvd_zero _
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hd.ne_zero pz,
      Multiset.le_iff_count]
    intro q
    by_cases hq : q ∈ normalizedFactors D
    · let z : F := ⟨q,Multiset.mem_toFinset.mpr hq⟩
      have pr : Prime q := hp z
      have e (a : K[X]) : multiplicity q a = (normalizedFactors a).count q := by
        rw [multiplicity_eq_count_normalizedFactors pr.irreducible,normalize_normalized_factor q hq]
      have pos : 0 < multiplicity q D := by
        rw [e]
        exact Multiset.count_pos.mpr hq
      rw [← e, ← e]
      exact placeEstimate (hw z) (he z) hd.ne_zero pz eq
        (hx _ (mem_image_of_mem w (mem_attach F z))) (by omega) pos
    · rw [Multiset.count_eq_zero_of_notMem hq]
      exact Nat.zero_le _

lemma infDegree {D p : K[X]} {x : RF K} {n : ℕ} {w : RF K → ℝ}
    (hw : grDiscrete w) (ev : ∀ a : K[X], a ≠ 0 → w (incP a) = Real.exp a.natDegree)
    (hd : D ≠ 0) (hx : w x ≤ Real.exp n) (eq : x * incP D = incP p) :
    p.natDegree ≤ n + D.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  have h := mul_le_mul_of_nonneg_right hx (hw.1 (incP D))
  rw [← hw.2.2.1,eq,ev p hp,ev D hd,← Real.exp_add,Real.exp_le_exp] at h
  exact_mod_cast h

lemma valuesControl {d : ℕ} (t : Fin (d+1) → ℂ) (ht : Function.Injective t)
    {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧
    ∀ P : ℂ[X], P.natDegree ≤ d → (∀ i, ‖P.eval (t i)‖ ≤ s) →
      ∀ j : Fin (d+1), ‖P.coeff j.val‖ ≤ C := by
  let T : (Fin (d+1) → ℂ) →L[ℂ] (Fin (d+1) → ℂ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun j =>
      (Polynomial.lcoeff ℂ j.val).comp (Lagrange.interpolate univ t))
  refine ⟨‖T‖ * s + 1, by positivity, ?_⟩
  intro P hdeg hb j
  let y := fun i => P.eval (t i)
  have hnorm : ‖y‖ ≤ s := (pi_norm_le_iff_of_nonneg hs.le).mpr hb
  have hd : P.degree < (univ : Finset (Fin (d+1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
  have eq : P = Lagrange.interpolate univ t y := Lagrange.eq_interpolate ht.injOn hd
  rw [eq]
  change ‖T y j‖ ≤ _
  exact (norm_le_pi_norm (T y) j).trans (((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))).trans (le_add_of_nonneg_right zero_le_one))

lemma archFamily [Countable K] {v : K → ℝ} (hv : grArch v) :
    ∃ W : ℕ → RF K → ℝ, (∀ i, grArch (W i)) ∧
    ∀ (d : ℕ) (s : ℝ), 0 < s → ∃ C : ℝ, 0 < C ∧
      ∀ p : K[X], p.natDegree ≤ d → (∀ i : Fin (d+1), W i.val (incP p) ≤ s) →
        ∀ j : Fin (d+1), v (p.coeff j.val) ≤ C := by
  obtain ⟨e,he⟩ := hv
  let : Algebra K ℂ := e.toAlgebra
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis K ℂ
  have hc : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have card : #ℂ = #S := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hS Cardinal.mk_le_aleph0 hc
  obtain ⟨f⟩ := (Cardinal.le_def ℕ S).mp (by rw [← card]; exact Cardinal.mk_le_aleph0.trans hc.le)
  let t (i : ℕ) := (f i).val
  have ind : AlgebraicIndependent K t := hS.1.comp f f.injective
  let g (i : ℕ) : K[X] →+* ℂ := (Polynomial.aeval (R := K) (t i)).toRingHom
  have hg (i : ℕ) : Function.Injective (g i) :=
    transcendental_iff_injective.mp (ind.transcendental i)
  let E (i : ℕ) : RF K →+* ℂ := IsFractionRing.lift (hg i)
  refine ⟨fun i x => ‖E i x‖, fun i => ⟨E i, fun _ => rfl⟩, ?_⟩
  intro d s hs
  have h : Function.Injective (fun i : Fin (d+1) => t i.val) :=
    fun _ _ eq => Fin.ext (ind.injective eq)
  obtain ⟨C,hC,hb⟩ := valuesControl _ h hs
  refine ⟨C,hC,?_⟩
  intro p hd hp j
  have deg : (p.map e).natDegree ≤ d := natDegree_map_le.trans hd
  have hs' (i : Fin (d+1)) : ‖(p.map e).eval (t i.val)‖ ≤ s := by
    have eq : E i.val (incP p) = g i.val p := IsFractionRing.lift_algebraMap (hg i.val) p
    rw [eval_map]
    have hi : ‖E i.val (incP p)‖ ≤ s := hp i
    rw [eq] at hi
    exact hi
  rw [he]
  simpa only [coeff_map] using hb _ deg hs' j

lemma positiveCap {ι : Type} [Finite ι] (f : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, f i ≤ C := by
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  exact ⟨max c 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun i => (hc (Set.mem_range_self i)).trans (le_max_left _ _)⟩

lemma finiteCoeffs {S : Set K} (hS : S.Finite) (d : ℕ) :
    {p : K[X] | p.natDegree ≤ d ∧ ∀ j : Fin (d+1), p.coeff j.val ∈ S}.Finite := by
  let U := {p : K[X] | p.natDegree ≤ d ∧ ∀ j : Fin (d+1), p.coeff j.val ∈ S}
  have : Finite S := hS.to_subtype
  let f (p : U) (j : Fin (d+1)) : S := ⟨p.val.coeff j.val,p.property.2 j⟩
  have inj : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply Polynomial.ext
    intro i
    by_cases hi : i ≤ d
    · exact congrArg Subtype.val (congrFun eq ⟨i,Nat.lt_succ_of_le hi⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt (lt_of_not_ge hi)),
        coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt (lt_of_not_ge hi))]
  exact Set.finite_coe_iff.mp (Finite.of_injective f inj)

lemma polyPlaces [Countable K] {A : Subring K} (hA : grSDEat A) :
    ∃ N : Finset (RF K → ℝ), (∀ w ∈ N, grDiscrete w) ∧
    ∃ M : Set (RF K → ℝ), M.Countable ∧ (∀ w ∈ M, grArch w) ∧
      ∀ (d : ℕ) (k : ℝ), ∃ F : Finset (RF K → ℝ), (↑F : Set (RF K → ℝ)) ⊆ M ∧
      ∀ s : ℝ, 0 < s →
        {p : K[X] | p ∈ liftsRing A.subtype ∧ p.natDegree ≤ d ∧
         (∀ w ∈ N, w (incP p) ≤ Real.exp k) ∧ (∀ w ∈ F, w (incP p) ≤ s)}.Finite := by
  obtain ⟨n,hn,m,hm,harch,hfin⟩ := hA
  choose g hg gval using fun v : n => gaussPlace (hn _ v.property)
  choose a ha aval using fun v : m => archFamily (harch _ v.property)
  have : Countable m := hm.to_subtype
  let W (z : m × ℕ) := a z.1 z.2
  refine ⟨n.attach.image g, ?_, Set.range W, Set.countable_range _, ?_, ?_⟩
  · intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact hg v
  · rintro _ ⟨z,rfl⟩
    exact ha _ _
  intro d k
  obtain ⟨F,hF,hcoef⟩ := hfin k
  let sub (z : F) : m := ⟨z.val,hF z.property⟩
  let sample (z : F × Fin (d+1)) := a (sub z.1) z.2.val
  refine ⟨univ.image sample,?_,?_⟩
  · intro w hw
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    exact ⟨(sub z.1,z.2.val),rfl⟩
  intro s hs
  choose C _ hC using fun z : F => aval (sub z) d s hs
  obtain ⟨c,hc,bnd⟩ := positiveCap C
  apply (finiteCoeffs (hcoef c hc) d).subset
  rintro p ⟨hp,hd,gn,ev⟩
  rw [← lifts_iff_liftsRing,lifts_iff_coeff_lifts] at hp
  refine ⟨hd,?_⟩
  intro j
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,eq⟩ := hp j.val
    rw [← eq]
    exact z.property
  · intro v hv
    let z : n := ⟨v,hv⟩
    exact (gval z p j.val).trans (gn _ (mem_image_of_mem g (mem_attach n z)))
  · intro v hv
    let z : F := ⟨v,hv⟩
    have h := hC z p hd (fun i => ev _ (mem_image_of_mem sample (mem_univ (z,i)))) j
    exact h.trans (bnd z)

lemma rationalStep : ∀ (F : Type) [Field F] [Countable F],
    grSDE F → grSDE (FractionRing F[X]) := by
  intro K _ _ hsde B hB
  obtain ⟨A,D,hA,hd,hd',rep⟩ := clearGenerators B hB
  obtain ⟨T,hT,hclear⟩ := denominatorPlaces hd hd'
  obtain ⟨u,hu,place⟩ := infinityPlace K
  obtain ⟨N,hN,M,hM,arch,finite⟩ := polyPlaces (hsde A hA)
  refine ⟨insert u (T ∪ N), ?_, M,hM,arch,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hu
    · exact (mem_union.mp hv).elim (hT _) (hN _)
  intro k
  obtain ⟨m,hm⟩ := exists_nat_ge k
  let Q := D ^ m
  have hq : Q ≠ 0 := pow_ne_zero m hd.ne_zero
  let d := m + Q.natDegree
  obtain ⟨c,_,hc⟩ := positiveCap (fun w : N => Real.exp k * w.val (incP Q))
  obtain ⟨F,hF,hfin⟩ := finite d c
  refine ⟨F,hF,?_⟩
  intro s hs
  obtain ⟨b,hb,hbnd⟩ := positiveCap (fun w : F => s * w.val (incP Q))
  apply ((hfin b hb).image (fun p => incP p / incP Q)).subset
  rintro x ⟨hx,bound,ev⟩
  have hplaces (w) (hw : w ∈ insert u (T ∪ N)) : w x ≤ Real.exp m :=
    (bound w hw).trans (Real.exp_le_exp.mpr hm)
  obtain ⟨p,hp,eq⟩ := hclear x m
    (fun w hw => hplaces w (mem_insert_of_mem (mem_union_left _ hw))) (rep x hx)
  have eq' : x * incP Q = incP p := by rw [show Q = D^m by rfl, map_pow, eq]
  have hdeg : p.natDegree ≤ d :=
    infDegree hu place hq (hplaces u (mem_insert_self _ _)) eq'
  refine ⟨p,⟨hp,hdeg,?_,?_⟩, (div_eq_iff (incNZ hq)).mpr eq'.symm⟩
  · intro w hw
    have h := hN _ hw
    rw [← eq',h.2.2.1]
    exact (mul_le_mul_of_nonneg_right
      (bound w (mem_insert_of_mem (mem_union_right _ hw))) (h.1 _)).trans
      ((hc ⟨w,hw⟩).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
  · intro w hw
    obtain ⟨e,he⟩ := arch w (hF hw)
    have mult : w (x * incP Q) = w x * w (incP Q) := by
      rw [he,he,he,map_mul,norm_mul]
    rw [← eq',mult]
    have nonneg : 0 ≤ w (incP Q) := by rw [he]; exact norm_nonneg _
    exact (mul_le_mul_of_nonneg_right (ev w hw) nonneg).trans (hbnd ⟨w,hw⟩)

lemma inducedDiscrete (e : K →+* L) {w : L → ℝ} (hw : grDiscrete w) :
    grDiscrete (w ∘ e) := by
  obtain ⟨η,hη,hη',gap⟩ := hw.2.2.2.2
  refine ⟨fun _ => hw.1 _,?_,?_,?_,η,hη,hη',fun _ => gap _⟩
  · intro x
    rw [Function.comp_apply,hw.2.1,map_eq_zero]
  · intro x y
    simp only [Function.comp_apply,map_mul,hw.2.2.1]
  · intro x y
    simp only [Function.comp_apply,map_add]
    exact hw.2.2.2.1 _ _

lemma pullSDE (e : K →+* L) (h : grSDE L) : grSDE K := by
  intro A hA
  obtain ⟨S,rfl⟩ := hA
  let B := Subring.closure (S.image e : Set L)
  obtain ⟨N,hN,M,hM,arch,finite⟩ := h B ⟨S.image e,rfl⟩
  have hB : Subring.closure (S : Set K) ≤ B.comap e := by
    apply Subring.closure_le.mpr
    intro x hx
    exact Subring.subset_closure (show e x ∈ S.image e from mem_image_of_mem e hx)
  let r (v : L → ℝ) := v ∘ e
  refine ⟨N.image r,?_,r '' M,hM.image _,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact inducedDiscrete e (hN v hv)
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨f,hf⟩ := arch v hv
    exact ⟨f.comp e,fun _ => hf _⟩
  intro k
  obtain ⟨F,hF,hfin⟩ := finite k
  refine ⟨F.image r,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨v,hF hv,rfl⟩
  intro s hs
  apply ((hfin s hs).preimage e.injective.injOn).subset
  rintro x ⟨hx,h₁,h₂⟩
  exact ⟨hB hx,fun v hv => h₁ _ (mem_image_of_mem r hv),
    fun v hv => h₂ _ (mem_image_of_mem r hv)⟩

lemma simpleInclusion (s : Finset K) (x : K) :
    Subfield.closure ((insert x s : Finset K) : Set K) ≤
      (IntermediateField.adjoin (Subfield.closure (s : Set K)) ({x} : Set K)).toSubfield := by
  let F := Subfield.closure (s : Set K)
  let E := IntermediateField.adjoin F ({x} : Set K)
  apply Subfield.closure_le.mpr
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  · exact E.algebraMap_mem ⟨y, Subfield.subset_closure hy⟩

lemma dominating (L : Type) [Field L] [Algebra K L] {v : K → ℝ} (hv : grDiscrete v) :
    ∃ A : ValuationSubring L, ∀ x y : K,
      v x ≤ v y ↔ A.valuation (algebraMap K L x) ≤ A.valuation (algebraMap K L y) := by
  let u : Valuation K ℝ≥0 := {
    toFun := fun x => ⟨v x,hv.1 x⟩
    map_zero' := NNReal.eq ((hv.2.1 0).mpr rfl)
    map_one' := NNReal.eq (grDiscOne hv)
    map_mul' := fun x y => NNReal.eq (hv.2.2.1 x y)
    map_add_le_max' := fun x y => NNReal.coe_le_coe.mp
      (hv.2.2.2.1 x y) }
  let R := u.valuationSubring
  let f : R →+* L := (algebraMap K L).comp R.toSubring.subtype
  obtain ⟨A,hA,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  have he : u.IsEquiv (A.valuation.comap (algebraMap K L)) := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    rw [Valuation.comap_apply, A.valuation_le_one_iff]
    constructor
    · intro hx
      exact hA ⟨x,hx⟩
    · intro hx
      by_contra h
      have hx' : x ≠ 0 := by intro e; apply h; simp [e]
      have hmem : x⁻¹ ∈ R :=
        (u.val_le_one_or_val_inv_le_one x).resolve_left h
      let a : R := ⟨x⁻¹,hmem⟩
      have hu : IsUnit a := by
        apply isUnit_of_map_unit (f.codRestrict A.toSubring hA)
        refine IsUnit.of_mul_eq_one ⟨algebraMap K L x,hx⟩ ?_
        apply Subtype.ext
        change algebraMap K L x⁻¹ * algebraMap K L x = 1
        rw [← map_mul, inv_mul_cancel₀ hx', map_one]
      obtain ⟨b,hb⟩ := hu.exists_left_inv
      have eb : b.val * x⁻¹ = 1 := congrArg Subtype.val hb
      have eb' : b.val = x := by
        rw [← div_eq_mul_inv,div_eq_one_iff_eq hx'] at eb
        exact eb
      apply h
      rw [← eb']
      exact b.property
  exact ⟨A,fun x y => he x y⟩

lemma scaledDiscrete (L : Type) [Field L] [Algebra K L] [Module.Finite K L]
    {v : K → ℝ} (hv : grDiscrete v) :
    ∃ w : L → ℝ, grDiscrete w ∧
      ∀ x : K, w (algebraMap K L x) = v x ^ (Module.finrank K L).factorial := by
  obtain ⟨A,cmp⟩ := dominating L hv
  let ν := A.valuation
  let i := algebraMap K L
  let m := (Module.finrank K L).factorial
  have hm : m ≠ 0 := Nat.factorial_ne_zero _
  have same (x y : K) : v x = v y ↔ ν (i x) = ν (i y) := by
    rw [le_antisymm_iff,cmp,cmp,le_antisymm_iff]
  have power (x : L) : ∃ a : K, ν (i a) = ν x ^ m := by
    obtain ⟨n,a,hn,bnd,e⟩ := ν.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
    obtain ⟨r,hr⟩ := Nat.dvd_factorial hn (bnd.trans (minpoly.natDegree_le x))
    refine ⟨a^r,?_⟩
    rw [show m = n*r from hr, pow_mul, e, map_pow, map_pow]
  choose f hf using power
  let w (x : L) := v (f x)
  have onK (x : K) : w (i x) = v x ^ m := by
    have e (j : ℕ) : v (x^j) = v x ^ j := by
      induction j with
      | zero => simp [grDiscOne hv]
      | succ j ih => rw [pow_succ,hv.2.2.1,ih,pow_succ]
    rw [← e]
    exact (same _ _).mpr (by rw [hf,map_pow,map_pow])
  have order (x y : L) : w x ≤ w y ↔ ν x ≤ ν y := by
    unfold w
    rw [cmp]
    change ν (i (f x)) ≤ ν (i (f y)) ↔ _
    rw [hf,hf,pow_le_pow_iff_left₀ zero_le zero_le hm]
  obtain ⟨η,hη,hη',gap⟩ := hv.2.2.2.2
  refine ⟨w,⟨fun x => hv.1 (f x),?_,?_,?_,η,hη,hη',fun x => gap (f x)⟩,onK⟩
  · have z : w 0 = 0 := by
      simpa only [map_zero, (hv.2.1 0).mpr rfl,zero_pow hm] using onK 0
    intro x
    rw [← z,le_antisymm_iff,order,order,← le_antisymm_iff,map_zero,ν.zero_iff]
  · intro x y
    change v (f (x*y)) = v (f x) * v (f y)
    rw [← hv.2.2.1,same, hf,map_mul i,map_mul ν,map_mul ν,hf,hf,mul_pow]
  · intro x y
    rw [le_max_iff,order,order,← le_max_iff]
    exact ν.map_add _ _

variable [Algebra K L] [Module.Finite K L]

noncomputable def cpoly (K : Type) [Field K] [Algebra K L] [Module.Finite K L] (x : L) :=
  (Algebra.lmul K L x).charpoly

lemma entryRing (K : Type) [Field K] [Algebra K L] [Module.Finite K L]
    {B : Subring L} (hB : grFG B) :
    ∃ A : Subring K, grFG A ∧ ∀ x ∈ B, ∀ i, (cpoly K x).coeff i ∈ A := by
  obtain ⟨S,rfl⟩ := hB
  let n := Module.finrank K L
  let b := Module.finBasis K L
  let T : L →ₐ[K] Matrix (Fin n) (Fin n) K := Algebra.leftMulMatrix b
  let G := S.biUnion (fun x => (univ : Finset (Fin n × Fin n)).image fun i => T x i.1 i.2)
  let A := Subring.closure (G : Set K)
  have h (x : L) (hx : x ∈ Subring.closure (S : Set L)) : ∀ i j, T x i j ∈ A := by
    induction hx using Subring.closure_induction with
    | mem x hx =>
      intro i j
      exact Subring.subset_closure (show T x i j ∈ G from
        mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩⟩)
    | zero => simp
    | one =>
      intro i j
      rw [map_one,Matrix.one_apply]
      split <;> simp
    | add x y _ _ ix iy =>
      intro i j
      rw [map_add, Matrix.add_apply]
      exact A.add_mem (ix _ _) (iy _ _)
    | neg x _ ix =>
      intro i j
      rw [map_neg, Matrix.neg_apply]
      exact A.neg_mem (ix _ _)
    | mul x y _ _ ix iy =>
      intro i j
      rw [map_mul,Matrix.mul_apply]
      exact A.sum_mem fun z _ => A.mul_mem (ix _ z) (iy z _)
  refine ⟨A,⟨G,rfl⟩,?_⟩
  intro x hx i
  let U : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ⟨T x i j,h x hx i j⟩
  have eq : U.charpoly.map A.subtype = cpoly K x := by
    rw [← Matrix.charpoly_map]
    change (LinearMap.toMatrix b b (Algebra.lmul K L x)).charpoly = _
    exact LinearMap.charpoly_toMatrix _ b
  rw [← eq, coeff_map]
  exact (U.charpoly.coeff i).property

-- After scalar extension, any characteristic root is an eigenvalue.
-- The minimal polynomial of the original element annihilates the
-- extended multiplication operator, including in inseparable extensions.
lemma rootMinimal {E : Type} [Field E] [Algebra K E]
    (x : L) (z : E) (hz : ((cpoly K x).map (algebraMap K E)).IsRoot z) :
    ((minpoly K x).map (algebraMap K E)).IsRoot z := by
  let φ := Algebra.lmul K L x
  let ψ := Module.End.baseChangeHom K E L
  have h : (ψ φ).HasEigenvalue z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    change (LinearMap.baseChange E φ).charpoly.IsRoot z
    rw [LinearMap.charpoly_baseChange]
    exact hz
  have dv : minpoly E (ψ φ) ∣ (minpoly K x).map (algebraMap K E) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algHom_apply ψ]
    unfold φ
    rw [aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
  exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (Module.End.isRoot_of_hasEigenvalue h)).trans dv)

lemma rootImages {E : Type} [Field E] [Algebra K E]
    (spl : ∀ y : L, ((minpoly K y).map (algebraMap K E)).Splits) (x : L) :
    ((cpoly K x).map (algebraMap K E)).Splits ∧
    ∀ z ∈ ((cpoly K x).map (algebraMap K E)).roots, ∃ σ : L →ₐ[K] E, σ x = z := by
  constructor
  · let Ω := AlgebraicClosure E
    let i := algebraMap E Ω
    apply Polynomial.Splits.of_splits_map i (IsAlgClosed.splits _)
    intro z hz
    have hmin : (minpoly K x).map (algebraMap K E) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
    apply (spl x).mem_range_of_isRoot hmin
    have h := Polynomial.isRoot_of_mem_roots hz
    have eq : i.comp (algebraMap K E) = algebraMap K Ω := (IsScalarTower.algebraMap_eq K E Ω).symm
    rw [Polynomial.map_map,eq] at h ⊢
    exact rootMinimal x z h
  · intro z hz
    have h := rootMinimal x z (Polynomial.isRoot_of_mem_roots hz)
    rw [Polynomial.IsRoot,eval_map_algebraMap] at h
    exact IntermediateField.exists_algHom_of_splits_of_aeval
      (fun y : L => ⟨Algebra.IsIntegral.isIntegral y,spl y⟩) h

lemma mulBound (v : AbsoluteValue L ℝ) {s : ℝ} (hs : 0 ≤ s) (t : Multiset L)
    (h : ∀ a ∈ t, v a ≤ s) (j : ℕ) :
    v (((t.map (fun a => X - C a)).prod : L[X]).coeff j) ≤ (1+s) ^ t.card := by
  induction t using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero,Multiset.card_zero,pow_zero, coeff_one]
    split <;> simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    let p := (t.map (fun b => X - C b)).prod
    have bound : v ((X * p).coeff j) ≤ (1+s) ^ t.card := by
      cases j with
      | zero => rw [coeff_X_mul_zero,map_zero]; positivity
      | succ j => rw [coeff_X_mul]; exact ht j
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,sub_mul,coeff_sub,coeff_C_mul]
    apply (v.sub_le_add _ _).trans
    rw [map_mul, pow_succ', add_mul, one_mul]
    exact add_le_add bound (mul_le_mul ha (ht j) (v.nonneg _) hs)

lemma coefficientBound {E : Type} [Field E] [Algebra K E]
    (spl : ∀ y : L, ((minpoly K y).map (algebraMap K E)).Splits)
    (v : AbsoluteValue E ℝ) {s : ℝ} (hs : 0 ≤ s) (x : L)
    (hv : ∀ σ : L →ₐ[K] E, v (σ x) ≤ s) (j : ℕ) :
    v (algebraMap K E ((cpoly K x).coeff j)) ≤ (1+s)^Module.finrank K L := by
  obtain ⟨split,images⟩ := rootImages spl x
  have monic : (cpoly K x).Monic := LinearMap.charpoly_monic _
  have e : ((cpoly K x).map (algebraMap K E)).roots.card = Module.finrank K L := by
    rw [← split.natDegree_eq_card_roots, natDegree_map, cpoly, LinearMap.charpoly_natDegree]
  have bound := mulBound v hs ((cpoly K x).map (algebraMap K E)).roots (by
    intro z hz
    obtain ⟨σ,rfl⟩ := images z hz
    exact hv σ) j
  rw [← split.eq_prod_roots_of_monic (monic.map _), e, coeff_map] at bound
  exact bound

lemma discreteFamily (L : Type) [Field L] [Algebra K L] [Module.Finite K L]
    {v : K → ℝ} (hv : grDiscrete v) :
    ∃ S : Finset (L → ℝ), (∀ w ∈ S, grDiscrete w) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ x : L, (∀ w ∈ S, w x ≤ s) →
        ∀ i, v ((cpoly K x).coeff i) ≤ (1+s)^Module.finrank K L := by
  let Ω := AlgebraicClosure K
  have : Nonempty (L →ₐ[K] Ω) := ⟨IsAlgClosed.lift⟩
  let E := ↥(IntermediateField.normalClosure K L Ω)
  have spl (x : L) : ((minpoly K x).map (algebraMap K E)).Splits :=
    IsNormalClosure.splits x
  obtain ⟨w,hw,ext⟩ := scaledDiscrete E hv
  let D : AbsoluteValue E ℝ := {
    toFun := w
    map_mul' := hw.2.2.1
    nonneg' := hw.1
    eq_zero' := hw.2.1
    add_le' := fun a b => (hw.2.2.2.1 a b).trans (max_le
      (le_add_of_nonneg_right (hw.1 _)) (le_add_of_nonneg_left (hw.1 _))) }
  let f (σ : L →ₐ[K] E) (x : L) := w (σ x)
  let : Fintype (L →ₐ[K] E) := Fintype.ofFinite _
  refine ⟨univ.image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨σ,_,rfl⟩ := mem_image.mp ha
    obtain ⟨η,hη,hη',gap⟩ := hw.2.2.2.2
    refine ⟨fun _ => hw.1 _, ?_, ?_, ?_, η,hη,hη', fun _ => gap _⟩
    · intro x
      rw [show f σ x = w (σ x) by rfl,hw.2.1,map_eq_zero]
    · intro x y
      unfold f
      rw [map_mul,hw.2.2.1]
    · intro x y
      unfold f
      rw [map_add]
      exact hw.2.2.2.1 _ _
  intro s hs x hx i
  have bound : w (algebraMap K E ((cpoly K x).coeff i)) ≤ (1+s)^Module.finrank K L :=
    coefficientBound spl D hs x (fun σ => hx (f σ) (mem_image_of_mem f (mem_univ _))) i
  rw [ext] at bound
  rcases le_total (v ((cpoly K x).coeff i)) 1 with h | h
  · exact h.trans (one_le_pow₀ (le_add_of_nonneg_right hs))
  · exact (le_self_pow₀ h (Nat.factorial_ne_zero _)).trans bound

lemma archConjugates (L : Type) [Field L] [Algebra K L] [Module.Finite K L]
    {v : K → ℝ} (hv : grArch v) :
    ∃ S : Finset (L → ℝ), (∀ w ∈ S, grArch w) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ x : L, (∀ w ∈ S, w x ≤ s) →
        ∀ i, v ((cpoly K x).coeff i) ≤ (1+s)^Module.finrank K L := by
  obtain ⟨e,he⟩ := hv
  let : Algebra K ℂ := e.toAlgebra
  let D : AbsoluteValue ℂ ℝ := {
    toFun := norm
    map_mul' := norm_mul
    nonneg' := norm_nonneg
    eq_zero' := fun _ => norm_eq_zero
    add_le' := norm_add_le }
  let f (σ : L →ₐ[K] ℂ) (x : L) := ‖σ x‖
  let : Fintype (L →ₐ[K] ℂ) := Fintype.ofFinite _
  refine ⟨univ.image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨σ,_,rfl⟩ := mem_image.mp ha
    exact ⟨σ.toRingHom, fun _ => rfl⟩
  intro s hs x hx i
  rw [he]
  exact coefficientBound (K := K) (fun _ => IsAlgClosed.splits _) D hs x
    (fun σ => hx (f σ) (mem_image_of_mem f (mem_univ _))) i

lemma finiteRootBox (L : Type) [Field L] [Algebra K L] [Module.Finite K L]
    {S : Set K} (hS : S.Finite) :
    {x : L | ∀ i : Fin (Module.finrank K L + 1), (cpoly K x).coeff i.val ∈ S}.Finite := by
  let T (p : K[X]) := ((p.map (algebraMap K L)).roots.toFinset : Set L)
  have ht (p : K[X]) : (T p).Finite := Finset.finite_toSet _
  apply ((finiteCoeffs hS (Module.finrank K L)).biUnion (fun p _ => ht p)).subset
  intro x hx
  apply Set.mem_biUnion (show cpoly K x ∈ {p : K[X] | p.natDegree ≤ Module.finrank K L ∧
      ∀ j : Fin (Module.finrank K L+1), p.coeff j.val ∈ S} from
        ⟨(LinearMap.charpoly_natDegree _).le,hx⟩)
  have hm : (cpoly K x).Monic := LinearMap.charpoly_monic _
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots (hm.map _).ne_zero, Polynomial.IsRoot,eval_map_algebraMap]
  exact Algebra.aeval_self_charpoly_lmul x

theorem prove_claim_40 : Audit.A3588.claim_40 := by
  intro F E _ _ _ _ h B hB
  obtain ⟨A,hA,hcoeff⟩ := entryRing F hB
  obtain ⟨N,hN,M,hM,arch,finite⟩ := h A hA
  choose S hS discrete using fun v : N => discreteFamily E (hN _ v.property)
  choose W hW bound using fun v : M => archConjugates E (arch _ v.property)
  have : Countable M := hM.to_subtype
  let Γ := ⋃ v : M, (W v : Set (E → ℝ))
  refine ⟨N.attach.biUnion S, ?_, Γ, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v,_,hvw⟩ := mem_biUnion.mp hw
    exact hS _ w hvw
  · exact Set.countable_iUnion (fun v => (W v).countable_toSet)
  · intro w hw
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hw
    exact hW _ w hv
  intro k
  let d := Module.finrank F E
  let c := (1+Real.exp k)^d
  obtain ⟨U,hU,hall⟩ := finite c
  let up (v : U) : M := ⟨v.val,hU v.property⟩
  let V := U.attach.biUnion (fun v => W (up v))
  refine ⟨V,?_,?_⟩
  · intro w hw
    obtain ⟨v,_,hvw⟩ := mem_biUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨up v,hvw⟩
  intro s hs
  apply (finiteRootBox E (hall ((1+s)^d) (by positivity))).subset
  rintro x ⟨hx,hdis,harch⟩ i
  refine ⟨hcoeff _ hx _,?_,?_⟩
  · intro v hv
    let z : N := ⟨v,hv⟩
    have he : c ≤ Real.exp c :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact (discrete z _ (Real.exp_pos k).le x
      (fun w hw => hdis w (mem_biUnion.mpr ⟨z,mem_attach _ _,hw⟩)) i.val).trans he
  · intro v hv
    let z : U := ⟨v,hv⟩
    exact bound (up z) s hs.le x
      (fun w hw => harch w (mem_biUnion.mpr ⟨z,mem_attach _ _,hw⟩)) i.val

lemma simpleExtension {F E : Type} [Field F] [Field E] [Algebra F E]
    [Countable F] (h : grSDE F) (x : E) :
    Countable (IntermediateField.adjoin F ({x} : Set E)) ∧
    grSDE (IntermediateField.adjoin F ({x} : Set E)) := by
  let J := IntermediateField.adjoin F ({x} : Set E)
  by_cases hx : IsAlgebraic F x
  · have : FiniteDimensional F J := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    exact ⟨(Module.finBasis F J).equivFun.injective.countable, prove_claim_40 F J h⟩
  · let e : RatFunc F ≃+* RF F := IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl F[X])
    let f : J ≃+* RF F := (RatFunc.algEquivOfTranscendental x hx).symm.toRingEquiv.trans e
    have : Countable (RF F) := by
      let g (p : F[X] × F[X]) : RF F := incP p.1 / incP p.2
      have surj : Function.Surjective g := by
        intro y
        obtain ⟨p,q,_,eq⟩ := repP y
        exact ⟨(p,q),eq⟩
      exact surj.countable
    exact ⟨f.injective.countable, pullSDE f.toRingHom (rationalStep F h)⟩

lemma primeBase (F : Type) [Field F] :
    Countable (⊥ : Subfield F) ∧ grSDE (⊥ : Subfield F) := by
  obtain ⟨p,hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with prime | rfl
  · have : Fact (Nat.Prime p) := ⟨prime⟩
    let : Algebra (ZMod p) F := ZMod.algebra F p
    let e := Subfield.botEquivZMod F p
    exact ⟨e.injective.countable,pullSDE e.toRingHom (Audit.A3588.prove_claim_38.1 (ZMod p))⟩
  · have : CharZero F := CharP.charP_to_charZero F
    let e := Subfield.botEquivRat F
    exact ⟨e.injective.countable,pullSDE e.toRingHom Audit.A3588.prove_claim_38.2⟩

theorem prove_claim_37 : Audit.A3588.claim_37 := by
  intro F _ hf
  obtain ⟨s,hs⟩ := hf
  have h (t : Finset F) :
      Countable (Subfield.closure (t : Set F)) ∧ grSDE (Subfield.closure (t : Set F)) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [coe_empty,Subfield.closure_empty]
      exact primeBase F
    | insert x t _ ih =>
      obtain ⟨ct,gt⟩ := ih
      obtain ⟨cu,gu⟩ := simpleExtension gt x
      let e := Subfield.inclusion (simpleInclusion t x)
      exact ⟨e.injective.countable,pullSDE e gu⟩
  have htop := (h s).2
  rw [hs] at htop
  exact pullSDE (Subfield.topEquiv.symm.toRingHom) htop

end Sub.S8365
