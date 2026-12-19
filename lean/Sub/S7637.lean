import Mathlib
import Audit.A4251

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7637

open Audit.A4251

open scoped Classical
open Finset
variable {m S k a b n : ℕ}

-- A lower bound for the number of reduced slopes. The divisors at least
-- three contribute at most one half by telescoping, and 2 contributes 1/4.
theorem reciprocal_tail (hm : 2 ≤ m) :
    (∑ i ∈ Finset.Ico 2 (m+1), 1/(i:ℝ)^2) ≤ 3/4 := by
  let f := fun i : ℕ => -1/((i:ℝ)-1)
  have bound (i) (hi : i ∈ Finset.Ico 3 (m+1)) : 1/(i:ℝ)^2 ≤ f (i+1)-f i := by
    have p : (3:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    unfold f
    push_cast
    rw [add_sub_cancel_right]
    have u : 0 < (i:ℝ) := by linarith
    have v : 0 < (i:ℝ)-1 := by linarith
    field_simp
    linarith
  have sum := Finset.sum_le_sum bound
  rw [Finset.sum_Ico_sub f (by omega)] at sum
  have le : f (m+1) ≤ 0 := by
    unfold f
    push_cast
    rw [add_sub_cancel_right]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have first : f 3 = -1/2 := by norm_num [f]
  rw [← Finset.sum_Ico_consecutive _ (show 2 ≤ 3 by decide) (by omega)]
  have v : (Finset.Ico 2 3 : Finset ℕ) = {2} := by decide
  rw [v,Finset.sum_singleton]
  norm_num
  simp only [one_div] at sum
  linarith

def slopes (m : ℕ) :=
  ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)).filter
    (fun z : ℕ × ℕ => z.1.Coprime z.2 ∧ m/8 < z.1)

theorem slope_count (hm : 2 ≤ m) : m^2 ≤ 8 * (slopes m).card := by
  let U := (Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)
  let small := Finset.Icc 1 (m/8) ×ˢ Finset.Icc 1 m
  let multiples (i : ℕ) := ((Finset.Icc 1 (m/i)) ×ˢ (Finset.Icc 1 (m/i))).image
    (fun z => (i*z.1,i*z.2))
  let I := Finset.Ico 2 (m+1)
  let B := I.biUnion multiples
  have cover : U ⊆ slopes m ∪ small ∪ B := by
    rintro ⟨a,b⟩ h
    obtain ⟨am,bm⟩ := mem_product.mp h
    obtain ⟨al,au⟩ := mem_Icc.mp am
    obtain ⟨bl,bu⟩ := mem_Icc.mp bm
    by_cases l : a ≤ m/8
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_product.mpr
        ⟨mem_Icc.mpr ⟨al,l⟩,bm⟩))))
    by_cases cp : a.Coprime b
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,cp,lt_of_not_ge l⟩))))
    let g := a.gcd b
    have da : g ∣ a := Nat.gcd_dvd_left _ _
    have db : g ∣ b := Nat.gcd_dvd_right _ _
    have le : g ≤ a := Nat.le_of_dvd al da
    have gp : 0 < g := Nat.pos_of_dvd_of_pos da al
    have g1 : g ≠ 1 := cp
    have gi : g ∈ I := mem_Ico.mpr ⟨by omega,by omega⟩
    have quot (x : ℕ) (x0 : 1 ≤ x) (xl : x ≤ m) (div : g ∣ x) : x/g ∈ Finset.Icc 1 (m/g) :=
      mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le gp).mpr (by simpa using Nat.le_of_dvd x0 div),
        Nat.div_le_div_right xl⟩
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨g,gi,mem_image.mpr
      ⟨(a/g,b/g),mem_product.mpr ⟨quot a al au da,quot b bl bu db⟩,
        Prod.ext (Nat.mul_div_cancel' da) (Nat.mul_div_cancel' db)⟩⟩))
  have estimate (i) (hi : i ∈ I) :
      ((multiples i).card:ℝ) ≤ (m:ℝ)^2 * (1/(i:ℝ)^2) := by
    have ip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by have := (mem_Ico.mp hi).1; omega)
    have c : (multiples i).card ≤ (m/i)^2 := by
      apply Finset.card_image_le.trans
      simp [card_product,Nat.card_Icc,pow_two]
    have u : ((m/i:ℕ):ℝ) ≤ (m:ℝ)/i :=
      (le_div_iff₀ ip).mpr (by exact_mod_cast Nat.div_mul_le_self m i)
    rw [mul_one_div,← div_pow]
    exact (show ((multiples i).card:ℝ) ≤ ((m/i:ℕ):ℝ)^2 by exact_mod_cast c).trans
      (pow_le_pow_left₀ (by positivity) u _)
  have size : (B.card:ℝ) ≤ (m:ℝ)^2*(3/4) := by
    have l : (B.card:ℝ) ≤ ∑ i ∈ I, ((multiples i).card:ℝ) := by
      exact_mod_cast (show B.card ≤ ∑ i ∈ I, (multiples i).card from Finset.card_biUnion_le)
    have u := l.trans (Finset.sum_le_sum estimate)
    rw [← Finset.mul_sum] at u
    exact u.trans (mul_le_mul_of_nonneg_left (reciprocal_tail hm) (by positivity))
  have z : 4*B.card ≤ 3*m^2 := by
    exact_mod_cast (show 4*(B.card:ℝ) ≤ 3*(m:ℝ)^2 by linarith)
  have us : U.card = m^2 := by simp [U,card_product,Nat.card_Icc,pow_two]
  have ss : small.card = (m/8)*m := by simp [small,card_product,Nat.card_Icc]
  have l := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have k : 8 * small.card ≤ m^2 := by
    rw [ss,← mul_assoc,pow_two]
    exact Nat.mul_le_mul_right m (Nat.mul_div_le _ _)
  omega

abbrev GridPair := (ℕ × ℕ) × (ℕ × ℕ)

noncomputable def segPt (z : GridPair) (t : ℝ) : Vec 3 :=
  (1-t) • ![(z.1.1:ℝ),(z.1.2:ℝ),0] + t • ![(z.2.1:ℝ),(z.2.2:ℝ),1]

noncomputable def latticeLine (z : GridPair) :=
  lineThrough ![(z.1.1:ℝ),(z.1.2:ℝ),0] ![(z.2.1:ℝ),(z.2.2:ℝ),1]

noncomputable def incidentGrid (S : ℕ) (x : Vec 3) :=
  ((gridQuadruples S).image latticeLine).filter (fun l => x ∈ l)

theorem seg_mem (z : GridPair) (x : Vec 3) :
    x ∈ latticeLine z ↔ x = segPt z (x 2) := by
  constructor
  · rintro ⟨t,ht⟩
    have e : x 2 = t := by rw [ht]; simp
    rw [e]; exact ht
  exact fun h => ⟨x 2,h⟩

theorem level_unique (z : GridPair) {x y : Vec 3} (hx : x ∈ latticeLine z)
    (hy : y ∈ latticeLine z) (e : x 2 = y 2) : x = y := by
  exact ((seg_mem z x).mp hx).trans ((congrArg _ e).trans ((seg_mem z y).mp hy).symm)

theorem fixed_level {z w : GridPair} {t : ℝ} (h : segPt z t ∈ latticeLine w) :
    segPt z t = segPt w t := by simpa [segPt] using (seg_mem w _).mp h

theorem line_inj : Function.Injective latticeLine := by
  intro z w eq
  have e (t : ℝ) : segPt z t = segPt w t := fixed_level (by rw [← eq]; exact ⟨t,rfl⟩)
  have a := congrFun (e 0) 0
  have b := congrFun (e 0) 1
  have c := congrFun (e 1) 0
  have d := congrFun (e 1) 1
  simp [segPt] at a b c d
  exact Prod.ext (Prod.ext a b) (Prod.ext c d)

theorem coordinate_eq {a b c d t u : ℝ} (ne : t ≠ u)
    (p : (1-t)*a+t*b = (1-t)*c+t*d) (q : (1-u)*a+u*b = (1-u)*c+u*d) :
    a = c ∧ b = d := by
  have r := sub_ne_zero.mpr ne
  exact ⟨mul_left_cancel₀ r (by linear_combination t*q - u*p),
    mul_left_cancel₀ r (by linear_combination (1-u)*p - (1-t)*q)⟩

theorem meet_twice {z w : GridPair} {x y : Vec 3}
    (hx : x ∈ latticeLine z) (hw : x ∈ latticeLine w)
    (hy : y ∈ latticeLine z) (hv : y ∈ latticeLine w) (ne : x ≠ y) : z = w := by
  have d : x 2 ≠ y 2 := fun e => ne (level_unique z hx hy e)
  have e := ((seg_mem z x).mp hx).symm.trans ((seg_mem w x).mp hw)
  have f := ((seg_mem z y).mp hy).symm.trans ((seg_mem w y).mp hv)
  have ex := congrFun e 0
  have ey := congrFun e 1
  have fx := congrFun f 0
  have fy := congrFun f 1
  simp [segPt] at ex ey fx fy
  obtain ⟨e1,e2⟩ := coordinate_eq d ex fx
  obtain ⟨f1,f2⟩ := coordinate_eq d ey fy
  exact Prod.ext (Prod.ext (by exact_mod_cast e1) (by exact_mod_cast f1))
    (Prod.ext (by exact_mod_cast e2) (by exact_mod_cast f2))

theorem rich_iff (S k : ℕ) (x : Vec 3) :
    x ∈ gridRichPointSet S k ↔ k ≤ (incidentGrid S x).card := by
  have e : {l : Set (Vec 3) | ∃ z ∈ gridQuadruples S, l = latticeLine z ∧ x ∈ l} =
      (incidentGrid S x : Set (Set (Vec 3))) := by
    ext l
    constructor
    · rintro ⟨z,hz,rfl,hl⟩
      exact mem_filter.mpr ⟨mem_image_of_mem _ hz,hl⟩
    intro h
    obtain ⟨hl,hx⟩ := mem_filter.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    exact ⟨z,hz,rfl,hx⟩
  exact iff_of_eq (congrArg (fun m : ℕ => k ≤ m) ((congrArg Set.ncard e).trans (Set.ncard_coe_finset _)))

theorem grid_finite (S : ℕ) (hk : 2 ≤ k) : (gridRichPointSet S k).Finite := by
  let meet := fun z w => {x | x ∈ latticeLine z ∧ x ∈ latticeLine w ∧ z ≠ w}
  have small (z w) : (meet z w).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra ne
    exact hx.2.2 (meet_twice hx.1 hx.2.1 hy.1 hy.2.1 ne)
  let Q := gridQuadruples S
  have f : (⋃ z ∈ (Q : Set _), ⋃ w ∈ (Q : Set _), meet z w).Finite :=
    Q.finite_toSet.biUnion fun z _ => Q.finite_toSet.biUnion fun w _ => small z w
  apply f.subset
  intro x hx
  have l := hk.trans ((rich_iff _ _ _).mp hx)
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp l
  obtain ⟨ai,ax⟩ := mem_filter.mp ha
  obtain ⟨bi,bx⟩ := mem_filter.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ai
  obtain ⟨w,hw,rfl⟩ := mem_image.mp bi
  exact Set.mem_biUnion hz (Set.mem_biUnion hw ⟨ax,bx,fun e => ne (congrArg latticeLine e)⟩)

abbrev Index2 := ℕ × ℕ

def goodAB (m : ℕ) (z : Index2) :=
  (1 ≤ z.1 ∧ z.1 ≤ m) ∧ (1 ≤ z.2 ∧ z.2 ≤ m) ∧ z.1.Coprime z.2 ∧ m/8 < z.1

theorem good_slopes {z : Index2} (hz : z ∈ slopes m) : goodAB m z := by
  obtain ⟨h,good⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp h
  exact ⟨mem_Icc.mp a,mem_Icc.mp b,good⟩

noncomputable def ht (z : Index2) : ℝ := z.1/((z.1:ℝ)+z.2)
noncomputable def coord (z i : Index2) : ℝ := i.1 + ht z * (i.2:ℝ)
noncomputable def place (z : Index2) (w : Index2 × Index2) : Vec 3 :=
  ![coord z w.1,coord z w.2,ht z]

theorem ht_pos {z} (h : goodAB m z) : 0 < (z.1:ℝ)+z.2 := by
  have := h.1.1
  positivity

theorem height_inj {z w} (hz : goodAB m z) (hw : goodAB m w) (e : ht z = ht w) : z = w := by
  have p := (div_eq_div_iff (ht_pos hz).ne' (ht_pos hw).ne').mp e
  have eq : z.1*w.2 = w.1*z.2 := by
    exact_mod_cast (show (z.1:ℝ)*w.2 = w.1*(z.2:ℝ) by linarith)
  have a : z.1 ∣ w.1 := hz.2.2.1.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _)
  have b : w.1 ∣ z.1 := hw.2.2.1.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _)
  have fst := Nat.dvd_antisymm a b
  rw [← fst] at eq
  exact Prod.ext fst (Nat.eq_of_mul_eq_mul_left hz.1.1 eq.symm)

def offsets (m T : ℕ) : Finset Index2 := Finset.Ico (T+1) (2*T+1) ×ˢ range (m/8+1)

theorem coord_inj {T : ℕ} {z u v} (hz : goodAB m z) (hu : u ∈ offsets m T)
    (hv : v ∈ offsets m T) (e : coord z u = coord z v) : u = v := by
  have p := ht_pos hz
  unfold coord ht at e
  have h : u.1*(z.1+z.2) + z.1*u.2 = v.1*(z.1+z.2) + z.1*v.2 := by
    exact_mod_cast (show (u.1:ℝ)*(z.1+z.2) + (z.1:ℝ)*u.2 = (v.1:ℝ)*(z.1+z.2) + (z.1:ℝ)*v.2 by
      field_simp at e; linarith)
  have md := congrArg (fun x => x % (z.1+z.2)) h
  rw [add_comm,add_comm (v.1*_ : ℕ),Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right] at md
  have eu := mem_range.mp (mem_product.mp hu).2
  have ev := mem_range.mp (mem_product.mp hv).2
  have ne := hz.2.2.2
  have cc : (z.1+z.2).Coprime z.1 := Nat.coprime_self_add_left.mpr hz.2.2.1.symm
  have g := Nat.ModEq.cancel_left_of_coprime cc (show z.1*u.2 ≡ z.1*v.2 [MOD z.1+z.2] from md)
  have sec := g.eq_of_lt_of_lt (by omega) (by omega)
  rw [sec] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h)) sec

def samples (m T : ℕ) : Finset (Index2 × Index2 × Index2) :=
  slopes m ×ˢ (offsets m T ×ˢ offsets m T)

theorem place_inj (m T : ℕ) :
    Set.InjOn (fun w => place w.1 w.2) (↑(samples m T) : Set (Index2 × Index2 × Index2)) := by
  rintro ⟨z,u,v⟩ hx ⟨w,s,t⟩ hy e
  obtain ⟨hz,huv⟩ := mem_product.mp hx
  obtain ⟨hw,hst⟩ := mem_product.mp hy
  have h := good_slopes hz
  have eq : z = w := height_inj h (good_slopes hw) (congrFun e 2)
  subst w
  have a := coord_inj h (mem_product.mp huv).1 (mem_product.mp hst).1 (congrFun e 0)
  have b := coord_inj h (mem_product.mp huv).2 (mem_product.mp hst).2 (congrFun e 1)
  exact Prod.ext rfl (Prod.ext a b)

def throughPair (z : Index2) (w : Index2 × Index2) (r : Index2) : GridPair :=
  ((w.1.1+z.1*r.1, w.2.1+z.1*r.2),
   (w.1.1+w.1.2-z.2*r.1,w.2.1+w.2.2-z.2*r.2))

theorem pair_inj {z} (hz : goodAB m z) (w : Index2 × Index2) :
    Function.Injective (throughPair z w) := by
  intro i j e
  have a := congrArg (fun p : GridPair => p.1.1) e
  have b := congrArg (fun p : GridPair => p.1.2) e
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hz.1.1 (Nat.add_left_cancel a))
    (Nat.eq_of_mul_eq_mul_left hz.1.1 (Nat.add_left_cancel b))

theorem endpoint_check {z i : Index2} {T B r : ℕ} (hz : goodAB m z)
    (hi : i ∈ offsets m T) (hr : r < B) (bound : m*B ≤ T) (big : 4*T ≤ S) :
    (i.1+z.1*r ∈ Icc 1 S) ∧ (i.1+i.2-z.2*r ∈ Icc 1 S) ∧
    coord z i = (1-ht z)*((i.1+z.1*r:ℕ):ℝ) + ht z*((i.1+i.2-z.2*r:ℕ):ℝ) := by
  have ra := (Nat.mul_le_mul hz.1.2 hr.le).trans bound
  have rb := (Nat.mul_le_mul hz.2.1.2 hr.le).trans bound
  have mt : m ≤ T := (Nat.le_mul_of_pos_right m (by omega : 0 < B)).trans bound
  obtain ⟨lo,up⟩ := mem_Ico.mp (mem_product.mp hi).1
  have l := mem_range.mp (mem_product.mp hi).2
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [Nat.cast_sub (by omega)]
  have p := ht_pos hz
  unfold coord ht
  push_cast
  field_simp
  ring

theorem many_through {B T : ℕ} (bound : m*B ≤ T) (big : 4*T ≤ S) (bk : k ≤ B^2)
    {w : Index2 × Index2 × Index2} (hw : w ∈ samples m T) :
    place w.1 w.2 ∈ gridRichPointSet S k := by
  obtain ⟨hz,hpair⟩ := mem_product.mp hw
  obtain ⟨hi,hj⟩ := mem_product.mp hpair
  have good := good_slopes hz
  apply (rich_iff _ _ _).mpr
  let U := range B ×ˢ range B
  have sz : U.card = B^2 := by simp [U,card_product,pow_two]
  refine bk.trans (sz.symm.le.trans (Finset.card_le_card_of_injOn
    (fun r => latticeLine (throughPair w.1 w.2 r)) ?_
    (line_inj.comp (pair_inj good w.2)).injOn))
  intro r h
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨s1,t1,e1⟩ := endpoint_check good hi (mem_range.mp a) bound big
  obtain ⟨s2,t2,e2⟩ := endpoint_check good hj (mem_range.mp b) bound big
  have mem : throughPair w.1 w.2 r ∈ gridQuadruples S :=
    mem_product.mpr ⟨mem_product.mpr ⟨s1,s2⟩,mem_product.mpr ⟨t1,t2⟩⟩
  refine mem_filter.mpr ⟨mem_image_of_mem _ mem,ht w.1,?_⟩
  funext i
  change place w.1 w.2 i = segPt (throughPair w.1 w.2 r) (ht w.1) i
  fin_cases i
  · exact e1
  · exact e2
  simp [place,segPt]

theorem samples_count {T B : ℕ} (_hm : 2 ≤ m) (bound : m*B ≤ T) (big : 4*T ≤ S)
    (bk : k ≤ B^2) (hk : 2 ≤ k) :
    (slopes m).card * (T*(m/8+1))^2 ≤ (gridRichPointSet S k).ncard := by
  have eq : (samples m T).card = (slopes m).card * (T*(m/8+1))^2 := by
    simp only [samples,offsets,Finset.card_product,Finset.card_range,Nat.card_Ico,pow_two]
    rw [show 2*T+1-(T+1) = T by omega]
  rw [← eq,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn _
    (fun x hx => many_through bound big bk hx) (place_inj m T) (grid_finite S hk)

theorem count_arithmetic {S k B m T R H : ℕ}
    (bs : B^2 ≤ 4*k) (sm : S ≤ 8*B*m) (st : S ≤ 8*T)
    (mh : m^2 ≤ 8*H) (hc : H*(T*(m/8+1))^2 ≤ R) :
    S^6 ≤ 2147483648*R*k^2 := by
  have l : m ≤ 8*(m/8+1) := by omega
  have a : S^2 ≤ 256*k*m^2 := calc
    S^2 ≤ (8*B*m)^2 := Nat.pow_le_pow_left sm _
    _ = 64*B^2*m^2 := by ring
    _ ≤ 64*(4*k)*m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bs)
    _ = _ := by ring
  have b : m^4 ≤ (8*H)*(8*(m/8+1))^2 := by
    rw [show m^4 = m^2 * m^2 by ring]
    exact Nat.mul_le_mul mh (Nat.pow_le_pow_left l _)
  calc
    S^6 = S^2*(S^2)^2 := by ring
    _ ≤ (8*T)^2*(256*k*m^2)^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left st _) (Nat.pow_le_pow_left a _)
    _ = 4194304*T^2*k^2*m^4 := by ring
    _ ≤ 4194304*T^2*k^2*((8*H)*(8*(m/8+1))^2) := Nat.mul_le_mul_left _ b
    _ = 2147483648*(H*(T*(m/8+1))^2)*k^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)

theorem prove_claim_27 : Audit.A4251.claim_27 := by
  refine ⟨1/2147483648,by norm_num,?_⟩
  intro S k hs hk lim
  let B := Nat.sqrt k + 1
  let m := S / (4*B)
  let T := S / 4
  have e : 400*k ≤ S^2 := by
    exact_mod_cast (show (400:ℝ)*k ≤ (S:ℝ)^2 by linarith)
  have bl : k ≤ B^2 := by unfold B; rw [pow_two]; exact (Nat.lt_succ_sqrt k).le
  have bh : B^2 ≤ 4*k := by
    have p := Nat.sqrt_pos.mpr (show 0 < k by omega)
    unfold B
    nlinarith [Nat.sqrt_le k]
  have ls : 8*B ≤ S := by
    by_contra! bad
    have t := Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide)
    nlinarith
  have bp : 0 < B := by unfold B; omega
  have bm : 2 ≤ m := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*B)).mpr (by omega)
  have mb : m*B ≤ T := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [mul_assoc,mul_comm B 4]
    exact Nat.div_mul_le_self _ _
  have st : S ≤ 8*T := by unfold T; omega
  have sm : S ≤ 8*B*m := by
    have l : S < 4*B*(m+1) := Nat.lt_mul_div_succ S (by positivity)
    nlinarith [Nat.mul_le_mul_left B bm]
  have sz := samples_count bm mb (show 4*T ≤ S from Nat.mul_div_le _ _) bl hk
  have bound := count_arithmetic bh sm st (slope_count bm) sz
  have z : (S:ℝ)^6 ≤ 2147483648*((gridRichPointSet S k).ncard:ℝ)*(k:ℝ)^2 := by
    exact_mod_cast bound
  rw [div_le_iff₀ (by positivity)]
  linarith

end Sub.S7637
