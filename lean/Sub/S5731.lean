import Audit.A4402
import Audit.A4402s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5731

open Audit.A4402s11 Set
open scoped Classical

noncomputable def q17 (x : ℝ) := 9*x^2 - 15*x + 7
noncomputable def top17 (x : ℝ) := 4 - 3*x - Real.sqrt (q17 x)
noncomputable def ht17 (x t : ℝ) := 24 - 18*x - 6*t

theorem qpos17 (x : ℝ) : 0 < q17 x := by
  unfold q17
  nlinarith [sq_nonneg (6*x-5)]

theorem topNonneg17 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ top17 x := by
  unfold top17
  apply sub_nonneg.mpr
  rw [Real.sqrt_le_iff]
  unfold q17
  constructor <;> nlinarith [hx.2]

theorem height17 {x t : ℝ} (ht : t ≤ top17 x) : 0 ≤ ht17 x t := by
  unfold top17 at ht
  unfold ht17
  linarith [Real.sqrt_nonneg (q17 x)]

theorem cone17 (r t : ℝ) :
    ConeInterior (restrictionClass 0 r - t • curveClass) ↔ t < top17 r := by
  have hq := qpos17 r
  have hr := Real.sq_sqrt hq.le
  have hn := Real.sqrt_nonneg (q17 r)
  let z := 4 - 3*r - t
  change 0 < (9-9*r-t*1) + (3-9*0-t*1) + (0-t*1) ∧
      0 < (9-9*r-t*1)*(3-9*0-t*1) + (9-9*r-t*1)*(0-t*1) + (3-9*0-t*1)*(0-t*1) ↔ _
  have he : (9-9*r-t*1)*(3-9*0-t*1) + (9-9*r-t*1)*(0-t*1) + (3-9*0-t*1)*(0-t*1) =
      3*(z^2-q17 r) := by unfold z q17; ring
  have hs : (9-9*r-t*1) + (3-9*0-t*1) + (0-t*1) = 3*z := by unfold z; ring
  rw [he,hs]
  have e : t < top17 r ↔ Real.sqrt (q17 r) < z := by unfold top17 z; constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · rintro ⟨ha,hb⟩
    by_contra! h
    nlinarith [sq_le_sq' (by linarith : -Real.sqrt (q17 r) ≤ z) h]
  · intro h
    have : 0 < z := hn.trans_lt h
    constructor
    · positivity
    · nlinarith [mul_pos (sub_pos.mpr h) (show 0 < z + Real.sqrt (q17 r) by linarith)]

theorem lessCone17 {s r t : ℝ} (hs : 0 ≤ s)
    (h : ConeInterior (restrictionClass s r - t • curveClass)) : t < top17 r := by
  apply (cone17 r t).mp
  let a := 9-9*r-t
  let b := 3-9*s-t
  let c := -t
  have hm : 0 < a+b+c ∧ 0 < a*b+a*c+b*c := by
    simpa only [ConeInterior,restrictionClass,curveClass,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,zero_sub,a,b,c] using h
  have hq : 0 < a+c := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.1.le hn,hm.2,
      sq_nonneg (a+c),sq_nonneg a,sq_nonneg c]
  have h' : 0 < a+(b+9*s)+c ∧ 0 < a*(b+9*s)+a*c+(b+9*s)*c :=
    ⟨by linarith [hm.1],by nlinarith [hm.2,mul_nonneg hs hq.le]⟩
  have eb : b+9*s = 3-9*0-t := by unfold b; ring
  rw [eb] at h'
  simpa only [ConeInterior,restrictionClass,curveClass,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,zero_sub,a,c] using h'

theorem topBound17 {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc (0:ℝ) 1) :
    fEdge s r ≤ top17 r := by
  apply csSup_le (insert_nonempty _ _)
  intro t ht
  rcases ht with rfl | ht
  · exact topNonneg17 hr
  · exact (lessCone17 hs ht.2).le

theorem fEq17 {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : fEdge 0 r = top17 r := by
  refine le_antisymm (topBound17 le_rfl hr) ?_
  have hb : BddAbove (insert 0 {t : ℝ | 0 < t ∧
      ConeInterior (restrictionClass 0 r - t • curveClass)}) := by
    refine ⟨top17 r,?_⟩
    intro t h
    rcases h with rfl | h
    · exact topNonneg17 hr
    · exact ((cone17 r t).mp h.2).le
  have hz : 0 ≤ fEdge 0 r := le_csSup hb (mem_insert _ _)
  by_contra! h
  obtain ⟨t,ha,ht⟩ := exists_between h
  exact ha.not_ge (le_csSup hb (Or.inr ⟨hz.trans_lt ha,(cone17 r t).mpr ht⟩))

theorem gEq17 (r t : ℝ) : gEdge 0 r t = ht17 r t := by
  unfold gEdge meetNum curveClass restrictionClass ht17
  dsimp
  ring

def body17 (v : Triple) : Prop :=
  v.1 ∈ Icc (0:ℝ) 1 ∧ v.2.1 ∈ Icc 0 (top17 v.1) ∧ v.2.2 ∈ Icc 0 (ht17 v.1 v.2.1)

theorem descr17 (v : Triple) : v ∈ restrictedBody 0 ↔ body17 v := by
  unfold restrictedBody body17
  simp only [mem_ofPred,gEq17]
  exact and_congr_right (fun h => by rw [fEq17 h])


-- Only a non-strict supporting-line bound is used here. Strictness away
-- from a contact point will be obtained from the first formulation.
theorem line17 (x : ℝ) : ∃ m b : ℝ, top17 x = m*x+b ∧ ∀ y, top17 y ≤ m*y+b := by
  let d := Real.sqrt (q17 x)
  have hd : 0 < d := Real.sqrt_pos.mpr (qpos17 x)
  have hd2 : d^2 = q17 x := Real.sq_sqrt (qpos17 x).le
  let u := (18*x-15)/(2*d)
  refine ⟨-3-u,4-d+u*x,?_,?_⟩
  · change 4-3*x-d = _
    ring
  intro y
  let b := Real.sqrt (q17 y)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hh : (2*d*b)^2 - (2*d^2+(18*x-15)*(y-x))^2 = 27*(x-y)^2 := by
    have hy : b^2 = q17 y := Real.sq_sqrt (qpos17 y).le
    rw [mul_pow,mul_pow,hy,hd2]
    unfold q17
    ring
  have hq : 2*d^2+(18*x-15)*(y-x) ≤ 2*d*b := by
    by_contra! hlt
    have hm := mul_pos (sub_pos.mpr hlt)
      (show 0 < (2*d^2+(18*x-15)*(y-x)) + 2*d*b by nlinarith [mul_nonneg hd.le hb])
    nlinarith only [hm,hh,sq_nonneg (x-y)]
  have hu : 2*d*u = 18*x-15 := by unfold u; field_simp
  change 4-3*y-b ≤ (-3-u)*y+(4-d+u*x)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*d by positivity)).mp
  linear_combination hq + (y-x)*hu

theorem touch17 (H : Audit.A4402.claim_11) {x y m b : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hl : ∀ z, top17 z ≤ m*z+b) (he : top17 x = m*x+b) (hne : y ≠ x) :
    top17 y < m*y+b := by
  have hpair (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
      (huv : u < v) (e1 : top17 u = m*u+b) (e2 : top17 v = m*v+b) : False := by
    apply H u v hu.1 huv hv.2
    refine ⟨m,b,?_⟩
    intro z hz
    apply le_antisymm (hl z)
    obtain ⟨c,e,hz',hg⟩ := line17 z
    change m*z+b ≤ top17 z
    rw [hz']
    rcases le_total m c with h | h
    · nlinarith only [e1,hg u,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.1)]
    · nlinarith only [e2,hg v,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.2)]
  apply lt_of_le_of_ne (hl y)
  intro he'
  rcases lt_or_gt_of_ne hne with h | h
  · exact hpair y x hy hx h he' he
  · exact hpair x y hx hy h he he'

theorem notPoly17 (H : Audit.A4402.claim_11) {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : Set V) (X T : V →ₗ[ℝ] ℝ)
    (h : ∀ z ∈ B, X z ∈ Icc (0:ℝ) 1 ∧ T z ≤ top17 (X z))
    (hit : ∀ r ∈ Icc (0:ℝ) 1, ∃ z ∈ B, X z = r ∧ T z = top17 r) :
    ¬ PolyhedralBody B := by
  rintro ⟨F,hF,e⟩
  obtain ⟨r,hr,hout⟩ := (Icc_infinite (zero_lt_one : (0:ℝ) < 1)).exists_notMem_finite (hF.image X)
  obtain ⟨m,b,he,hl⟩ := line17 r
  let L := T - m • X
  have cover : F ⊆ {z | L z < b} := by
    intro z hz
    have hin : z ∈ B := by rw [e]; exact subset_convexHull ℝ _ hz
    obtain ⟨hx,ht⟩ := h z hin
    have hne : X z ≠ r := fun hr' => hout ⟨z,hz,hr'⟩
    have hs := ht.trans_lt (touch17 H hr hx hl he hne)
    change T z - m*(X z) < b
    linarith
  obtain ⟨z,hz,hx,ht⟩ := hit r hr
  rw [e] at hz
  have hlt : L z < b := convexHull_min cover (convex_halfSpace_lt L.isLinear b) hz
  change T z - m*(X z) < b at hlt
  rw [hx,ht,he] at hlt
  linarith


theorem onTop17 (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (r,top17 r,0) ∈ restrictedBody 0 := by
  exact (descr17 _).mpr ⟨hr,⟨topNonneg17 hr,le_rfl⟩,le_rfl,height17 le_rfl⟩

theorem fullBound17 (z : ℝ × Triple) (hz : z ∈ fullBody) :
    z.2.1 ∈ Icc (0:ℝ) 1 ∧ z.2.2.1 ≤ top17 z.2.1 := by
  have hcl : IsClosed {v : ℝ × Triple | v.2.1 ∈ Icc (0:ℝ) 1 ∧ v.2.2.1 ≤ top17 v.2.1} := by
    change IsClosed ((fun v : ℝ × Triple => v.2.1) ⁻¹' (Icc (0:ℝ) 1) ∩
      {v : ℝ × Triple | v.2.2.1 ≤ top17 v.2.1})
    refine IsClosed.inter (isClosed_Icc.preimage (by fun_prop)) ?_
    exact isClosed_le (by fun_prop) (by unfold top17 q17; fun_prop)
  refine closure_minimal ?_ hcl hz
  intro v hv
  exact ⟨hv.2.1,hv.2.2.1.2.trans (topBound17 hv.1.1 hv.2.1)⟩

theorem firstToAll17 (H : Audit.A4402.claim_11) : Audit.A4402s11.claim_1 := by
  let X := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  let T := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let S := LinearMap.snd ℝ ℝ Triple
  refine ⟨Set.ext (fun v => descr17 v),?_,?_⟩
  · apply notPoly17 H _ X T
    · intro z hz
      have h := (descr17 z).mp hz
      exact ⟨h.1,h.2.1.2⟩
    · exact fun r hr => ⟨_,onTop17 r hr,rfl,rfl⟩
  · apply notPoly17 H _ (X.comp S) (T.comp S) fullBound17
    intro r hr
    exact ⟨(0,r,top17 r,0),subset_closure ⟨⟨le_rfl,by norm_num⟩,onTop17 r hr⟩,rfl,rfl⟩


-- Conversely, an affine arc makes the radicand a polynomial square.
-- The square root cannot switch sign, and the whole graph is affine.
open Polynomial in
theorem extend17 {u v a b : ℝ} (huv : u < v)
    (h : ∀ r ∈ Icc u v, top17 r = a*r+b) :
    ∀ r, top17 r = a*r+b := by
  let l (x : ℝ) := 4-3*x-(a*x+b)
  let p : Polynomial ℝ := (4 - 3*X - (C a*X + C b))^2
  let q : Polynomial ℝ := 9*X^2-15*X+7
  have localEq (x : ℝ) (hx : x ∈ Icc u v) : l x = Real.sqrt (q17 x) := by
    have hp := h x hx
    unfold top17 at hp
    unfold l
    linarith
  have he (x : ℝ) : p.eval x = (l x)^2 ∧ q.eval x = q17 x := by
    simp [p,q,l,q17]
  have hid : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Icc_infinite huv).mono
    intro x hx
    change p.eval x = q.eval x
    rw [(he x).1,(he x).2,localEq x hx,Real.sq_sqrt (qpos17 x).le]
  have hs (x : ℝ) : (l x)^2 = q17 x := by rw [← (he x).1,hid,(he x).2]
  have hn (x : ℝ) : l x ≠ 0 := by
    intro hz
    have hh := hs x
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (qpos17 x).ne hh
  have hu : 0 < l u := by
    rw [localEq u ⟨le_rfl,huv.le⟩]
    exact Real.sqrt_pos.mpr (qpos17 u)
  have hc : Continuous l := by unfold l; fun_prop
  intro r
  have hr : 0 ≤ l r := by
    by_contra! hh
    rcases le_total r u with hru | hru
    · obtain ⟨z,_,hz⟩ := intermediate_value_Icc hru hc.continuousOn
        (show (0:ℝ) ∈ Icc (l r) (l u) from ⟨hh.le,hu.le⟩)
      exact hn z hz
    · obtain ⟨z,_,hz⟩ := intermediate_value_Icc' hru hc.continuousOn
        (show (0:ℝ) ∈ Icc (l r) (l u) from ⟨hh.le,hu.le⟩)
      exact hn z hz
  unfold top17
  rw [← hs r,Real.sqrt_sq hr]
  unfold l
  ring


noncomputable def chart17 (r t y : ℝ) : Triple :=
  (r,t * top17 r,y * ht17 r (t * top17 r))

theorem scale17 {a b : ℝ} (ha : 0 ≤ a) (hb : b ∈ Icc (0:ℝ) 1) :
    b*a ∈ Icc 0 a :=
  ⟨mul_nonneg hb.1 ha,by simpa using mul_le_mul_of_nonneg_right hb.2 ha⟩

theorem coeff17 {a t : ℝ} (h : t ∈ Icc 0 a) : ∃ b ∈ Icc (0:ℝ) 1, b*a = t := by
  rcases eq_or_lt_of_le (h.1.trans h.2) with ha | ha
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [h.1,h.2]⟩
  exact ⟨t/a,⟨div_nonneg h.1 ha.le,(div_le_one ha).mpr h.2⟩,div_mul_cancel₀ t ha.ne'⟩

theorem chartIn17 (r t y : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : chart17 r t y ∈ restrictedBody 0 := by
  have hs := scale17 (topNonneg17 hr) ht
  exact (descr17 _).mpr ⟨hr,hs,scale17 (height17 hs.2) hy⟩

theorem convexIf17 {a b : ℝ} (haff : ∀ r, top17 r = a*r+b) :
    Convex ℝ (restrictedBody 0) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨⟨hx1,hx2⟩,⟨hx3,hx4⟩,hx5,hx6⟩ := (descr17 _).mp hx
  obtain ⟨⟨hy1,hy2⟩,⟨hy3,hy4⟩,hy5,hy6⟩ := (descr17 _).mp hy
  rw [haff] at hx4 hy4
  apply (descr17 _).mpr
  unfold body17
  simp only [mem_Icc,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,haff]
  refine ⟨⟨add_nonneg (mul_nonneg hu hx1) (mul_nonneg hv hy1),?_⟩,
    ⟨add_nonneg (mul_nonneg hu hx3) (mul_nonneg hv hy3),?_⟩,
    add_nonneg (mul_nonneg hu hx5) (mul_nonneg hv hy5),?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx2 hu,mul_le_mul_of_nonneg_left hy2 hv]
  · linear_combination u * hx4 + v * hy4 + b * huv
  · unfold ht17 at hx6 hy6 ⊢
    linear_combination u * hx6 + v * hy6 + 24 * huv

def endpoint17 (i : Bool) : ℝ := if i then 1 else 0
theorem unit17 (i : Bool) : endpoint17 i ∈ Icc (0:ℝ) 1 := by
  cases i <;> simp [endpoint17]

theorem polyIf17 {a b : ℝ} (haff : ∀ r, top17 r = a*r+b) :
    PolyhedralBody (restrictedBody 0) := by
  let V := Set.range (fun i : Bool × Bool × Bool =>
    chart17 (endpoint17 i.1) (endpoint17 i.2.1) (endpoint17 i.2.2))
  let K := convexHull ℝ V
  have mix (p q x : Triple) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (hp : p ∈ K) (hq : q ∈ K) (he : (1-t) • p + t • q = x) : x ∈ K :=
    he ▸ convex_convexHull ℝ V hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have vertices (i j k : Bool) : chart17 (endpoint17 i) (endpoint17 j) (endpoint17 k) ∈ K :=
    subset_convexHull ℝ V ⟨(i,j,k),rfl⟩
  have first (i j : Bool) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      chart17 (endpoint17 i) (endpoint17 j) y ∈ K := by
    apply mix _ _ _ y hy (vertices i j false) (vertices i j true)
    ext <;> simp [chart17,show endpoint17 true = 1 by rfl,show endpoint17 false = 0 by rfl] <;> ring
  have second (i : Bool) (t y : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      chart17 (endpoint17 i) t y ∈ K := by
    apply mix _ _ _ t ht (first i false y hy) (first i true y hy)
    ext <;> simp [chart17,show endpoint17 true = 1 by rfl,show endpoint17 false = 0 by rfl,ht17] <;> ring
  refine ⟨V,finite_range _,Subset.antisymm ?_ (convexHull_min ?_ (convexIf17 haff))⟩
  · rintro ⟨r,t,y⟩ hz
    obtain ⟨hr,ht,hy⟩ := (descr17 _).mp hz
    obtain ⟨w,hw,hw'⟩ := coeff17 ht
    obtain ⟨z,hz,hz'⟩ := coeff17 hy
    have hchart : chart17 r w z = (r,t,y) := by
      change w * top17 r = t at hw'
      change z * ht17 r t = y at hz'
      unfold chart17
      rw [hw',hz']
    rw [← hchart]
    apply mix _ _ _ r hr (second false w z hw hz) (second true w z hw hz)
    ext <;> simp [chart17,ht17,haff,endpoint17] <;> ring
  · rintro _ ⟨i,rfl⟩
    exact chartIn17 _ _ _ (unit17 _) (unit17 _) (unit17 _)

theorem solution : Audit.A4402.claim_11 ↔ Audit.A4402s11.claim_1 := by
  refine ⟨firstToAll17,?_⟩
  rintro h u v _ huv _ ⟨a,b,ha⟩
  exact h.2.1 (polyIf17 (extend17 (a:=a) (b:=b) huv ha))

end Sub.S5731
