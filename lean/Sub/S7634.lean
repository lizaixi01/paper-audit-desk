import Mathlib
import Audit.A4251

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7634

open Audit.A4251

open scoped Classical
open Finset

noncomputable def baseEK (p q : ℂ) : Vec 3 := ![(p.re+q.re)/2,(p.im+q.im)/2,0]
noncomputable def dirEK (p q : ℂ) : Vec 3 := ![(q.im-p.im)/2,(p.re-q.re)/2,1]
noncomputable def ptEK (p q : ℂ) (t : ℝ) : Vec 3 := baseEK p q + t • dirEK p q

theorem ek_at (p q : ℂ) (t : ℝ) : ptEK p q t ∈ Lpq p q := ⟨t,rfl⟩
theorem ek_z (p q : ℂ) (t : ℝ) : ptEK p q t 2 = t := by simp [ptEK,baseEK,dirEK]

theorem plane_dir {p q : ℂ} {π : GeoPlane} (h : Lpq p q ⊆ π.val) :
    baseEK p q ∈ π.val ∧ dirEK p q ∈ π.val.direction := by
  have a : baseEK p q ∈ π.val := by simpa [ptEK] using h (ek_at p q 0)
  have b := AffineSubspace.vsub_mem_direction (h (ek_at p q 1)) a
  exact ⟨a,by simpa [ptEK] using b⟩

theorem no_parallel_pair {p q r : ℂ} {π : GeoPlane} (h : Lpq p q ⊆ π.val)
    (k : Lpq p r ⊆ π.val) : q = r := by
  by_contra ne
  obtain ⟨u,v⟩ := plane_dir h
  obtain ⟨w,z⟩ := plane_dir k
  let b : Fin 3 → π.val.direction :=
    ![⟨baseEK p q - baseEK p r,AffineSubspace.vsub_mem_direction u w⟩,
      ⟨dirEK p q - dirEK p r,π.val.direction.sub_mem v z⟩,⟨dirEK p q,v⟩]
  have nn : (q.re-r.re)^2+(q.im-r.im)^2 ≠ 0 := by
    intro e
    have l : (q.re-r.re)^2 = 0 := by nlinarith [sq_nonneg (q.re-r.re),sq_nonneg (q.im-r.im)]
    have t : (q.im-r.im)^2 = 0 := by linarith
    exact ne (Complex.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp l)) (sub_eq_zero.mp (sq_eq_zero_iff.mp t)))
  have ind : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g eq i
    rw [Fin.sum_univ_three] at eq
    have E := congrArg (fun s : π.val.direction => (s:Vec 3)) eq
    have a := congrFun E 0
    have c := congrFun E 1
    have d := congrFun E 2
    simp [b,baseEK,dirEK] at a c d
    rw [d] at a c
    fin_cases i
    · change g 0 = 0
      apply (mul_eq_zero.mp (show ((q.re-r.re)^2+(q.im-r.im)^2)*g 0 = 0 by
        linear_combination 2*(q.re-r.re)*a + 2*(q.im-r.im)*c)).resolve_left nn
    · change g 1 = 0
      apply (mul_eq_zero.mp (show ((q.re-r.re)^2+(q.im-r.im)^2)*g 1 = 0 by
        linear_combination 2*(q.im-r.im)*a - 2*(q.re-r.re)*c)).resolve_left nn
    exact d
  have z := ind.fintype_card_le_finrank
  rw [Fintype.card_fin,π.property] at z
  omega

theorem ek_plane (P : Finset ℂ) (π : GeoPlane) : ekLinesInPlane P π ≤ P.card := by
  unfold ekLinesInPlane
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rintro ⟨p,q⟩ hx ⟨r,s⟩ hy e
  change p = r at e
  subst r
  have eq : q = s := no_parallel_pair (π:=π) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [eq]

open scoped ComplexConjugate

-- Use complex horizontal coordinates w = X + iY and its conjugate.
abbrev Coeff := Fin 10 → ℂ

noncomputable def hor (v : Vec 3) := (v 0 : ℂ) + (v 1 : ℂ)*Complex.I
noncomputable def evalQ (c : Coeff) (w u z : ℂ) :=
  c 0*w^2 + c 1*u^2 + c 2*w*u + c 3*w*z + c 4*u*z + c 5*z^2 +
  c 6*w + c 7*u + c 8*z + c 9
noncomputable def onQ (c : Coeff) (v : Vec 3) := evalQ c (hor v) (conj (hor v)) (v 2)

noncomputable def checkQ (v : Vec 3) : Coeff →ₗ[ℂ] ℂ where
  toFun c := onQ c v
  map_add' c d := by simp only [onQ,evalQ,Pi.add_apply]; ring
  map_smul' a c := by simp only [onQ,evalQ,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem interp3 {a b c x y z : ℂ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have s : a*(x+y)+b = 0 :=
    (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b) = 0 by linear_combination hx - hy)).resolve_left
      (sub_ne_zero.mpr xy)
  have t : a*(x+z)+b = 0 :=
    (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b) = 0 by linear_combination hx - hz)).resolve_left
      (sub_ne_zero.mpr xz)
  have ea : a = 0 :=
    (mul_eq_zero.mp (show (y-z)*a = 0 by linear_combination s - t)).resolve_left (sub_ne_zero.mpr yz)
  simp [ea] at s
  exact ⟨ea,s,by simpa [ea,s] using hx⟩

noncomputable def evalParam (c : Coeff) (p v : Vec 3) (t : ℂ) : ℂ :=
  evalQ c (hor p+t*hor v) (conj (hor p)+t*conj (hor v)) ((p 2:ℂ)+t*(v 2:ℂ))

theorem real_param (c : Coeff) (p v : Vec 3) (t : ℝ) :
    onQ c (p + t • v) = evalParam c p v (t:ℂ) := by
  have eq : hor (p+t • v) = hor p + (t:ℂ)*hor v := by simp [hor]; ring
  unfold onQ evalParam
  rw [eq]
  simp

theorem quadratic_param (c : Coeff) (p v : Vec 3) :
    ∃ a b e : ℂ, ∀ t, evalParam c p v t = a*t^2+b*t+e := by
  let w := hor p
  let u := conj (hor p)
  let z := (p 2:ℂ)
  let x := hor v
  let y := conj (hor v)
  let r := (v 2:ℂ)
  let a := c 0*x^2+c 1*y^2+c 2*x*y+c 3*x*r+c 4*y*r+c 5*r^2
  let b := 2*c 0*w*x + 2*c 1*u*y+c 2*(w*y+x*u)+c 3*(w*r+x*z)+c 4*(u*r+y*z)+
    2*c 5*z*r+c 6*x+c 7*y+c 8*r
  refine ⟨a,b,onQ c p,fun t => ?_⟩
  unfold evalParam onQ evalQ
  dsimp only [a,b,w,u,z,x,y,r]
  ring

theorem along_three (c : Coeff) (p v : Vec 3) {x y z : ℝ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : onQ c (p+x • v) = 0) (hy : onQ c (p+y • v) = 0) (hz : onQ c (p+z • v) = 0) :
    ∀ t : ℂ, evalParam c p v t = 0 := by
  obtain ⟨a,b,e,poly⟩ := quadratic_param c p v
  rw [real_param,poly] at hx hy hz
  obtain ⟨rfl,rfl,rfl⟩ := interp3 (Complex.ofReal_injective.ne xy)
    (Complex.ofReal_injective.ne xz) (Complex.ofReal_injective.ne yz) hx hy hz
  intro t
  simp [poly]

theorem line_model (l : GeoLine 3) : ∃ p v : Vec 3, v ≠ 0 ∧
    ∀ x, x ∈ l.val ↔ ∃ t : ℝ, x = p+t • v := by
  have nz : l.val.direction ≠ ⊥ := by
    intro z
    have e := l.property
    rw [z] at e
    simp at e
  have ne : l.val ≠ ⊥ := by
    intro e
    apply nz
    rw [e,AffineSubspace.direction_bot]
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot l.val).mpr ne
  obtain ⟨v,hv,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have eq : ℝ ∙ v = l.val.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      ((finrank_span_singleton vn).trans l.property.symm)
  refine ⟨p,v,vn,?_⟩
  intro x
  constructor
  · intro hx
    have d : x-p ∈ l.val.direction := AffineSubspace.vsub_mem_direction hx hp
    rw [← eq] at d
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp d
    exact ⟨t,by rw [ht]; abel⟩
  rintro ⟨t,rfl⟩
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.val.direction.smul_mem t hv) hp

theorem vanishes_line {c : Coeff} {l : GeoLine 3} {x y z : Vec 3}
    (xx : x ∈ l.val) (yy : y ∈ l.val) (zz : z ∈ l.val)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hx : onQ c x = 0)
    (hy : onQ c y = 0) (hz : onQ c z = 0) : ∀ u ∈ l.val, onQ c u = 0 := by
  obtain ⟨p,v,_,e⟩ := line_model l
  obtain ⟨r,rfl⟩ := (e x).mp xx
  obtain ⟨s,rfl⟩ := (e y).mp yy
  obtain ⟨t,rfl⟩ := (e z).mp zz
  intro u hu
  obtain ⟨b,rfl⟩ := (e u).mp hu
  rw [real_param]
  exact along_three c p v (x:=r) (y:=s) (z:=t)
    (fun a => xy (by rw [a])) (fun a => xz (by rw [a])) (fun a => yz (by rw [a])) hx hy hz _

def coveredQ (R : Set (Vec 3)) :=
  ∃ c : Coeff, c ≠ 0 ∧ (∃ p, onQ c p = 0) ∧ ∀ x ∈ R, onQ c x = 0

def plusLines (a b d : GeoLine 3) : Set (Vec 3) :=
  {x | x ∈ regulusSurface a b d ∨ x ∈ a.val ∨ x ∈ b.val ∨ x ∈ d.val}

theorem reg_cover {a b d : GeoLine 3} (ab : skewLines a b) (ad : skewLines a d)
    (bd : skewLines b d) : coveredQ (plusLines a b d) := by
  let ls : Fin 3 → GeoLine 3 := ![a,b,d]
  choose p v hv mem using fun i => line_model (ls i)
  let T : Coeff →ₗ[ℂ] (Fin 3 × Fin 3 → ℂ) :=
    LinearMap.pi fun t => checkQ (p t.1 + (t.2.val:ℝ) • v t.1)
  have ne : LinearMap.ker T ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Coeff])
  obtain ⟨c,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have samp (i j : Fin 3) : onQ c (p i + (j.val:ℝ) • v i) = 0 :=
    congrFun (LinearMap.mem_ker.mp hc) (i,j)
  have all (i) (x) (hx : x ∈ (ls i).val) : onQ c x = 0 := by
    obtain ⟨t,rfl⟩ := (mem i x).mp hx
    rw [real_param]
    exact along_three c (p i) (v i) (x:=0) (y:=1) (z:=2) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using samp i 0) (by simpa using samp i 1)
      (by simpa using samp i 2) t
  refine ⟨c,nc,⟨_,samp 0 0⟩,?_⟩
  intro x h
  rcases h with h|h|h|h
  case inr.inl => exact all 0 _ h
  case inr.inr.inl => exact all 1 _ h
  case inr.inr.inr => exact all 2 _ h
  obtain ⟨l,⟨u,hu,ua⟩,⟨w,hw,wb⟩,⟨z,hz,zd⟩,hx⟩ := h
  exact vanishes_line hu hw hz
    (fun e => ab.1 ⟨u,ua,e.symm ▸ wb⟩) (fun e => ad.1 ⟨u,ua,e.symm ▸ zd⟩)
    (fun e => bd.1 ⟨w,wb,e.symm ▸ zd⟩) (all 0 u ua) (all 1 w wb) (all 2 z zd) x hx

theorem regulus_poly {R : Set (Vec 3)} (hr : IsRegulus R) :
    ∃ c : Coeff, c ≠ 0 ∧ (∃ p, onQ c p = 0) ∧ ∀ x ∈ R, onQ c x = 0 := by
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := hr
  obtain ⟨c,n,z,all⟩ := reg_cover ab ad bd
  exact ⟨c,n,z,fun x hx => all x (Or.inl hx)⟩

theorem ek_complex {p q : ℂ} {c : Coeff} (van : ∀ x ∈ Lpq p q, onQ c x = 0) :
    evalQ c q (conj p) Complex.I = 0 ∧ evalQ c p (conj q) (-Complex.I) = 0 := by
  have all := along_three c (baseEK p q) (dirEK p q) (x:=0) (y:=1) (z:=2)
    (by norm_num) (by norm_num) (by norm_num)
    (van _ (ek_at _ _ 0)) (van _ (ek_at _ _ 1)) (van _ (ek_at _ _ 2))
  have a := all Complex.I
  have b := all (-Complex.I)
  have left : hor (baseEK p q) + Complex.I * hor (dirEK p q) = q := by
    apply Complex.ext <;> simp [hor,baseEK,dirEK] <;> ring
  have right : hor (baseEK p q) + -Complex.I * hor (dirEK p q) = p := by
    apply Complex.ext <;> simp [hor,baseEK,dirEK] <;> ring
  have lc : conj (hor (baseEK p q)) + Complex.I * conj (hor (dirEK p q)) = conj p := by
    simpa using congrArg (fun x : ℂ => conj x) right
  have rc : conj (hor (baseEK p q)) + -Complex.I * conj (hor (dirEK p q)) = conj q := by
    simpa using congrArg (fun x : ℂ => conj x) left
  have eq0 : baseEK p q 2 = 0 := rfl
  have eq1 : dirEK p q 2 = 1 := rfl
  unfold evalParam at a b
  rw [left,lc,eq0,eq1] at a
  rw [right,rc,eq0,eq1] at b
  constructor
  · simpa using a
  simpa using b

def manyEK (R : Set (Vec 3)) (p : ℂ) : Prop :=
  ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Lpq p x ⊆ R ∧ Lpq p y ⊆ R ∧ Lpq p z ⊆ R

theorem row_constraints {R : Set (Vec 3)} {p : ℂ} {c : Coeff}
    (all : ∀ x ∈ R, onQ c x = 0) (many : manyEK R p) :
    c 0 = 0 ∧ c 1 = 0 ∧
    c 2 * conj p + c 3 * Complex.I + c 6 = 0 ∧
    c 2 * p - c 4 * Complex.I + c 7 = 0 ∧
    c 1*(conj p)^2 + (c 4*Complex.I+c 7)*conj p + (-c 5+c 8*Complex.I+c 9) = 0 ∧
    c 0*p^2 + (-c 3*Complex.I+c 6)*p + (-c 5-c 8*Complex.I+c 9) = 0 := by
  obtain ⟨x,y,z,xy,xz,yz,hx,hy,hz⟩ := many
  have left (q : ℂ) (h : Lpq p q ⊆ R) :
      c 0*q^2 + (c 2*conj p+c 3*Complex.I+c 6)*q +
      (c 1*(conj p)^2 + (c 4*Complex.I+c 7)*conj p + (-c 5+c 8*Complex.I+c 9)) = 0 := by
    have e := (ek_complex (c:=c) (p:=p) (q:=q) (fun a ha => all a (h ha))).1
    unfold evalQ at e
    rw [Complex.I_sq] at e
    linear_combination e
  have right (q : ℂ) (h : Lpq p q ⊆ R) :
      c 1*(conj q)^2 + (c 2*p-c 4*Complex.I+c 7)*conj q +
      (c 0*p^2 + (-c 3*Complex.I+c 6)*p + (-c 5-c 8*Complex.I+c 9)) = 0 := by
    have e := (ek_complex (c:=c) (p:=p) (q:=q) (fun a ha => all a (h ha))).2
    unfold evalQ at e
    rw [neg_sq,Complex.I_sq] at e
    linear_combination e
  obtain ⟨a,b,d⟩ := interp3 xy xz yz (left _ hx) (left _ hy) (left _ hz)
  have cj : Function.Injective (fun z : ℂ => conj z) := Complex.conjCLE.injective
  obtain ⟨f,g,k⟩ := interp3 (cj.ne xy) (cj.ne xz) (cj.ne yz) (right _ hx) (right _ hy) (right _ hz)
  exact ⟨a,f,b,g,d,k⟩

-- No nonzero quadratic with a real point can contain three rich rows.
theorem few_many {R : Set (Vec 3)} (hr : IsRegulus R) (P : Finset ℂ) :
    (P.filter (manyEK R)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp bad
  obtain ⟨c,nc,⟨v,hv⟩,all⟩ := regulus_poly hr
  obtain ⟨a,b,lx,_,ux,vx⟩ := row_constraints all (mem_filter.mp hx).2
  obtain ⟨_,_,ly,_,uy,vy⟩ := row_constraints all (mem_filter.mp hy).2
  obtain ⟨_,_,_,_,uz,vz⟩ := row_constraints all (mem_filter.mp hz).2
  have cj : Function.Injective (fun z : ℂ => conj z) := Complex.conjCLE.injective
  obtain ⟨_,u,uu⟩ := interp3 (cj.ne xy) (cj.ne xz) (cj.ne yz) ux uy uz
  obtain ⟨_,w,ww⟩ := interp3 xy xz yz vx vy vz
  have d : c 2 = 0 := (mul_eq_zero.mp (show c 2 * (conj x - conj y) = 0 by
    linear_combination lx - ly)).resolve_right (sub_ne_zero.mpr (cj.ne xy))
  have th := (row_constraints all (mem_filter.mp hx).2).2.2.2.1
  rw [d,zero_mul,zero_add] at lx
  rw [d,zero_mul,zero_sub] at th
  have e3 : c 3 = 0 := (mul_eq_zero.mp (show c 3 * Complex.I = 0 by
    linear_combination lx / 2 - w / 2)).resolve_right Complex.I_ne_zero
  have e4 : c 4 = 0 := (mul_eq_zero.mp (show c 4 * Complex.I = 0 by
    linear_combination u / 2 - th / 2)).resolve_right Complex.I_ne_zero
  have e6 : c 6 = 0 := by simpa [e3] using lx
  have e7 : c 7 = 0 := by simpa [e4] using u
  have e8 : c 8 = 0 := (mul_eq_zero.mp (show c 8 * Complex.I = 0 by
    linear_combination uu / 2 - ww / 2)).resolve_right Complex.I_ne_zero
  have e9 : c 9 = c 5 := by linear_combination uu - Complex.I * e8
  have tpos : ((v 2:ℂ)^2+1) ≠ 0 := by
    exact_mod_cast (show (v 2)^2+1 ≠ 0 by positivity)
  have e5 : c 5 = 0 := by
    apply (mul_eq_zero.mp (show c 5*((v 2:ℂ)^2+1) = 0 by
      simp [onQ,evalQ,a,b,d,e3,e4,e6,e7,e8,e9] at hv
      rw [mul_add,mul_one]
      exact hv)).resolve_right tpos
  apply nc
  funext i
  fin_cases i <;> simp [a,b,d,e3,e4,e5,e6,e7,e8,e9]

-- For a fixed first point, the line label at height z is a complex
-- coordinate. The denominator never vanishes at a real height.
noncomputable def denEK (z : ℝ) := 1 - (z:ℂ)*Complex.I
noncomputable def numEK (p : ℂ) (x : Vec 3) :=
  2*hor x - (1+(x 2:ℂ)*Complex.I)*p
noncomputable def tagEK (p : ℂ) (x : Vec 3) := numEK p x / denEK (x 2)

theorem den_ne (z : ℝ) : denEK z ≠ 0 := by
  intro e
  have l := congrArg Complex.re e
  simp [denEK] at l

theorem hor_ek (p q : ℂ) (t : ℝ) :
    2*hor (ptEK p q t) = (1+(t:ℂ)*Complex.I)*p + denEK t*q := by
  apply Complex.ext <;> simp [ptEK,baseEK,dirEK,denEK,hor] <;> ring

theorem vec_ext {x y : Vec 3} (e : hor x = hor y) (z : x 2 = y 2) : x = y := by
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp [hor] at a b
  funext i
  fin_cases i
  · exact a
  · exact b
  exact z

theorem tag_ek (p q : ℂ) (t : ℝ) : tagEK p (ptEK p q t) = q := by
  unfold tagEK numEK
  rw [ek_z,hor_ek,div_eq_iff (den_ne _)]
  ring

theorem recover_pt (p : ℂ) (x : Vec 3) : ptEK p (tagEK p x) (x 2) = x := by
  refine vec_ext (mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) ?_) (ek_z _ _ _)
  rw [hor_ek,tagEK,mul_div_cancel₀ _ (den_ne _)]
  unfold numEK
  ring

theorem tag_iff (p q : ℂ) (x : Vec 3) : x ∈ Lpq p q ↔ tagEK p x = q := by
  constructor
  · rintro ⟨t,rfl⟩
    exact tag_ek p q t
  intro e
  rw [← e]
  exact ⟨x 2,(recover_pt _ _).symm⟩

theorem line_label_unique {p q r : ℂ} (e : Lpq p q = Lpq p r) : q = r := by
  have h := ek_at p q 0
  rw [e,tag_iff,tag_ek] at h
  exact h

theorem line_through (l : GeoLine 3) {x : Vec 3} (hx : x ∈ l.val) :
    ∃ v : Vec 3, v ≠ 0 ∧ ∀ y, y ∈ l.val ↔ ∃ t : ℝ, y = x + t • v := by
  obtain ⟨p,v,vn,f⟩ := line_model l
  obtain ⟨r,rfl⟩ := (f x).mp hx
  refine ⟨v,vn,fun y => ?_⟩
  rw [f]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t-r,by rw [sub_smul]; abel⟩
  rintro ⟨t,rfl⟩
  exact ⟨r+t,by rw [add_smul]; abel⟩

theorem through_two_ek (l : GeoLine 3) {x y : Vec 3} (hx : x ∈ l.val) (hy : y ∈ l.val)
    (ne : x ≠ y) (u) : u ∈ l.val ↔ ∃ t : ℝ, u = x + t • (y-x) := by
  have d : y-x ∈ l.val.direction := AffineSubspace.vsub_mem_direction hy hx
  have eq : ℝ ∙ (y-x) = l.val.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr d)
      ((finrank_span_singleton (sub_ne_zero.mpr ne.symm)).trans l.property.symm)
  constructor
  · intro hu
    have du : u-x ∈ l.val.direction := AffineSubspace.vsub_mem_direction hu hx
    rw [← eq] at du
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp du
    exact ⟨t,by rw [ht]; abel⟩
  rintro ⟨t,rfl⟩
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.val.direction.smul_mem t d) hx

noncomputable def slopeEK (p q : ℂ) (v : Vec 3) :=
  2*hor v - (v 2:ℂ)*Complex.I*(p-q)

theorem tag_step (p : ℂ) (x v : Vec 3) (t : ℝ) :
    tagEK p (x+t • v) - tagEK p x = (t:ℂ)*slopeEK p (tagEK p x) v /
        denEK (x 2 + t*v 2) := by
  have e : 2*hor x = (1+(x 2:ℂ)*Complex.I)*p + denEK (x 2)*tagEK p x := by
    have a := hor_ek p (tagEK p x) (x 2)
    rwa [recover_pt] at a
  have f : hor (x+t • v) = hor x + (t:ℂ)*hor v := by simp [hor]; ring
  rw [show tagEK p (x+t • v) = numEK p (x+t • v) / denEK ((x+t • v) 2) from rfl,numEK,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,f]
  have n := den_ne (x 2+t*v 2)
  rw [div_sub' n,div_left_inj₀ n]
  unfold slopeEK denEK at *
  push_cast
  linear_combination e

def inPencil (p : ℂ) (l : GeoLine 3) := ∃ q, (l.val : Set (Vec 3)) = Lpq p q

theorem constant_direction (p : ℂ) (l : GeoLine 3) (x v : Vec 3) (nz : v ≠ 0)
    (f : ∀ y, y ∈ l.val ↔ ∃ t : ℝ, y = x + t • v)
    (zero : slopeEK p (tagEK p x) v = 0) : inPencil p l := by
  have id (t : ℝ) : tagEK p (x+t • v) = tagEK p x := by
    exact sub_eq_zero.mp (by rw [tag_step,zero,mul_zero,zero_div])
  have vn : v 2 ≠ 0 := by
    intro z
    have h : hor v = 0 := by simpa [slopeEK,z] using zero
    exact nz (vec_ext (by simpa [hor] using h) z)
  refine ⟨tagEK p x,?_⟩
  ext y
  rw [tag_iff]
  constructor
  · intro hy
    obtain ⟨t,rfl⟩ := (f _).mp hy
    exact id t
  intro e
  let s := (y 2-x 2)/v 2
  have z : (x+s • v) 2 = y 2 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,s,div_mul_cancel₀ _ vn]
    ring
  apply (f _).mpr
  refine ⟨s,?_⟩
  have q := recover_pt p (x+s • v)
  rw [id,z,← e,recover_pt] at q
  exact q

def circleForm (a b c d w : ℂ) := a*w*conj w + b*w + c*conj w + d

theorem tag_circle {p : ℂ} {R : Set (Vec 3)} (hr : coveredQ R) (hm : manyEK R p) :
    ∃ a b c d : ℂ, ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
      ∀ x ∈ R, circleForm a b c d (tagEK p x) = 0 := by
  obtain ⟨f,nf,_,all⟩ := hr
  obtain ⟨a,b,h3,h4,h5,h6⟩ := row_constraints all hm
  have atI (q : ℂ) : evalParam f (baseEK p q) (dirEK p q) Complex.I = 0 := by
    have left : hor (baseEK p q) + Complex.I * hor (dirEK p q) = q := by
      apply Complex.ext <;> simp [hor,baseEK,dirEK] <;> ring
    have right : hor (baseEK p q) + -Complex.I * hor (dirEK p q) = p := by
      apply Complex.ext <;> simp [hor,baseEK,dirEK] <;> ring
    have lc : conj (hor (baseEK p q)) + Complex.I * conj (hor (dirEK p q)) = conj p := by
      simpa using congrArg (fun x : ℂ => conj x) right
    unfold evalParam
    rw [left,lc,show baseEK p q 2 = 0 from rfl,show dirEK p q 2 = 1 from rfl]
    simp only [evalQ,Complex.ofReal_one,Complex.ofReal_zero,mul_one,zero_add,Complex.I_sq]
    linear_combination q^2*a + q*h3 + h5
  have atN (q : ℂ) : evalParam f (baseEK p q) (dirEK p q) (-Complex.I) = 0 := by
    have left : hor (baseEK p q) + Complex.I * hor (dirEK p q) = q := by
      apply Complex.ext <;> simp [hor,baseEK,dirEK] <;> ring
    have right : hor (baseEK p q) + -Complex.I * hor (dirEK p q) = p := by
      apply Complex.ext <;> simp [hor,baseEK,dirEK] <;> ring
    have rc : conj (hor (baseEK p q)) + -Complex.I * conj (hor (dirEK p q)) = conj q := by
      simpa using congrArg (fun x : ℂ => conj x) left
    unfold evalParam
    rw [right,rc,show baseEK p q 2 = 0 from rfl,show dirEK p q 2 = 1 from rfl]
    simp only [evalQ,Complex.ofReal_one,Complex.ofReal_zero,mul_one,zero_add,neg_sq,Complex.I_sq]
    linear_combination (conj q)^2*b + (conj q)*h4 + h6
  have base_zero (x) (hx : x ∈ R) : onQ f (baseEK p (tagEK p x)) = 0 := by
    let q := tagEK p x
    obtain ⟨A,B,C,pol⟩ := quadratic_param f (baseEK p q) (dirEK p q)
    have e : evalParam f (baseEK p q) (dirEK p q) (x 2:ℂ) = 0 := by
      rw [← real_param]
      change onQ f (ptEK p (tagEK p x) (x 2)) = _
      rw [recover_pt]; exact all x hx
    have j := atI q
    have k := atN q
    rw [pol] at j k e
    have iz : Complex.I ≠ (x 2:ℂ) := by intro eq; simpa using congrArg Complex.im eq
    have nz : -Complex.I ≠ (x 2:ℂ) := by intro eq; simpa using congrArg Complex.im eq
    have nn : Complex.I ≠ -Complex.I := by intro eq; have := congrArg Complex.im eq; norm_num at this
    obtain ⟨_,_,hC⟩ := interp3 nn iz nz j k e
    have t := pol 0
    simpa [evalParam,onQ,hC] using t
  refine ⟨f 2,f 2*conj p+2*f 6,f 2*p+2*f 7,
    f 2*p*conj p+2*f 6*p+2*f 7*conj p+4*f 9,?_,?_⟩
  · rintro ⟨s,u,v,w⟩
    simp [s] at u v
    simp [s,u,v] at w
    simp [s,u] at h3
    simp [s,v] at h4
    simp [a,b,h3,h4,u,v,w] at h5 h6
    have y : f 8 = 0 := (mul_eq_zero.mp (show f 8 * Complex.I = 0 by
      linear_combination h5 / 2 - h6 / 2)).resolve_right Complex.I_ne_zero
    have z : f 5 = 0 := by simpa [y] using h5
    apply nf
    funext i
    fin_cases i <;> simp [a,b,s,u,v,w,h3,h4,y,z]
  intro x hx
  let q := tagEK p x
  have j : hor (baseEK p q) = (p+q)/2 := by
    apply Complex.ext <;> simp [hor,baseEK]
  have l : onQ f (baseEK p q) = 0 := base_zero x hx
  unfold onQ evalQ at l
  rw [j,show baseEK p q 2 = 0 from rfl,a,b] at l
  simp only [Complex.ofReal_zero,map_div₀,map_add,map_ofNat] at l
  change circleForm _ _ _ _ q = 0
  unfold circleForm
  linear_combination 4*l

-- Inverting the label difference from q turns a generalized circle through
-- q into an affine real line. Two points determine the corresponding kernel.
theorem real_kernel {b c u v : ℂ} (ne : ¬(b=0 ∧ c=0)) (nu : u ≠ 0)
    (hu : b*u + c*conj u = 0) (hv : b*v + c*conj v = 0) :
    ∃ s : ℝ, v = (s:ℂ)*u := by
  have bc : b ≠ 0 := by
    intro z
    rw [z,zero_mul,zero_add] at hu
    exact ne ⟨z,(mul_eq_zero.mp hu).resolve_right (by simpa using nu)⟩
  have e : conj (v/u) = v/u := by
    rw [map_div₀,div_eq_div_iff (by simpa using nu) nu]
    apply mul_left_cancel₀ bc
    linear_combination (conj v)*hu - (conj u)*hv
  obtain ⟨s,hs⟩ := Complex.conj_eq_iff_real.mp e
  exact ⟨s,(div_eq_iff nu).mp hs⟩

theorem reciprocal_condition {a b c d q w : ℂ} (hq : circleForm a b c d q = 0)
    (hw : circleForm a b c d w = 0) (ne : w-q ≠ 0) :
    (a*q+c)*(w-q)⁻¹ + (a*conj q+b)*conj ((w-q)⁻¹) + a = 0 := by
  have nc : conj w - conj q ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr ne
  rw [map_inv₀,map_sub]
  field_simp
  unfold circleForm at hq hw
  linear_combination hw - hq

theorem inverse_kernel {p : ℂ} {R : Set (Vec 3)} (hr : coveredQ R) (hm : manyEK R p)
    (x : Vec 3) (hx : x ∈ R) :
    ∃ a b c : ℂ, ¬(b=0 ∧ c=0) ∧
      ∀ y ∈ R, tagEK p y - tagEK p x ≠ 0 →
      b * (tagEK p y - tagEK p x)⁻¹ + c * conj ((tagEK p y - tagEK p x)⁻¹) + a = 0 := by
  obtain ⟨a,b,c,d,nz,all⟩ := tag_circle hr hm
  let q := tagEK p x
  refine ⟨a,a*q+c,a*conj q+b,?_,fun _ hy ne => reciprocal_condition (all _ hx) (all _ hy) ne⟩
  rintro ⟨u,v⟩
  have alt : ∃ y ∈ R, tagEK p y - tagEK p x ≠ 0 := by
    obtain ⟨s,t,_,st,_,_,hs,ht,_⟩ := hm
    by_cases e : s = tagEK p x
    · exact ⟨_,ht (ek_at _ _ 0),by rw [tag_ek,← e]; exact sub_ne_zero.mpr st.symm⟩
    exact ⟨_,hs (ek_at _ _ 0),by rw [tag_ek]; exact sub_ne_zero.mpr e⟩
  obtain ⟨y,hy,ne⟩ := alt
  have e := reciprocal_condition (all _ hx) (all _ hy) ne
  have z : a = 0 := by simpa [q] using (show a = 0 from by
    unfold q at u v
    simpa [u,v] using e)
  simp [z] at u v
  exact nz ⟨z,v,u,by simpa [circleForm,u,v,z] using all _ hx⟩

noncomputable def leadEK (p : ℂ) (x v : Vec 3) :=
  denEK (x 2) / slopeEK p (tagEK p x) v
noncomputable def constEK (p : ℂ) (x v : Vec 3) :=
  (-(v 2:ℂ)*Complex.I) / slopeEK p (tagEK p x) v

theorem inverse_coeff {p : ℂ} {x v : Vec 3} {a b c : ℂ}
    (nz : slopeEK p (tagEK p x) v ≠ 0)
    (rel : ∀ t : ℝ, tagEK p (x+t • v) - tagEK p x ≠ 0 →
      b * (tagEK p (x+t • v) - tagEK p x)⁻¹ +
      c * conj ((tagEK p (x+t • v) - tagEK p x)⁻¹) + a = 0) :
    b*leadEK p x v+c*conj (leadEK p x v) = 0 ∧
    b*constEK p x v+c*conj (constEK p x v)+a = 0 := by
  simp_rw [tag_step] at rel
  have r1 := rel 1 (div_ne_zero (mul_ne_zero (by norm_num) nz) (den_ne _))
  have r2 := rel (-1) (div_ne_zero (mul_ne_zero (by norm_num) nz) (den_ne _))
  have e (t : ℝ) (ht : t=1 ∨ t = -1) :
      ((t:ℂ)*slopeEK p (tagEK p x) v / denEK (x 2 + t*v 2))⁻¹ =
        (t:ℂ)*leadEK p x v + constEK p x v := by
    unfold leadEK constEK denEK
    rw [inv_div]
    rcases ht with rfl|rfl <;> push_cast <;> ring
  rw [e 1 (Or.inl rfl)] at r1
  rw [e (-1) (Or.inr rfl)] at r2
  simp only [map_add,map_mul,Complex.ofReal_one,Complex.ofReal_neg,
    map_neg,map_one] at r1 r2
  constructor
  · linear_combination r1 / 2 - r2 / 2
  linear_combination r1 / 2 + r2 / 2

theorem directions_match {p : ℂ} {x u v : Vec 3} {a b c : ℂ}
    (ne : ¬(b=0 ∧ c=0))
    (u0 : slopeEK p (tagEK p x) u ≠ 0) (v0 : slopeEK p (tagEK p x) v ≠ 0)
    (hu : b*leadEK p x u+c*conj (leadEK p x u) = 0 ∧
      b*constEK p x u+c*conj (constEK p x u)+a = 0)
    (hv : b*leadEK p x v+c*conj (leadEK p x v) = 0 ∧
      b*constEK p x v+c*conj (constEK p x v)+a = 0) :
    ∃ s : ℝ, u = s • v := by
  have lu : leadEK p x u ≠ 0 := div_ne_zero (den_ne _) u0
  obtain ⟨s,ls⟩ := real_kernel ne lu hu.1 hv.1
  have j : b*(constEK p x u - constEK p x v)+c*conj (constEK p x u - constEK p x v) = 0 := by
    rw [map_sub]; linear_combination hu.2 - hv.2
  obtain ⟨r,lr⟩ := real_kernel ne lu hu.1 j
  have se : slopeEK p (tagEK p x) u = (s:ℂ)*slopeEK p (tagEK p x) v := by
    unfold leadEK at ls
    have n := den_ne (x 2)
    field_simp at ls
    exact ls.trans (mul_comm _ _)
  have z : (-(u 2:ℂ) + (s:ℂ)*(v 2:ℂ))*Complex.I = (r:ℂ)*denEK (x 2) := by
    unfold constEK leadEK at lr
    have l := congrArg (fun w => w * slopeEK p (tagEK p x) u) lr
    rw [sub_mul,div_mul_cancel₀ _ u0,mul_assoc,div_mul_cancel₀ _ u0,se,
      mul_left_comm (_ / _) (s:ℂ),div_mul_cancel₀ _ v0] at l
    linear_combination l
  have r0 : r = 0 := by simpa [denEK] using (congrArg Complex.re z).symm
  have im : u 2 = s*v 2 := by
    have g := congrArg Complex.im z
    simp [denEK,r0] at g
    linarith
  refine ⟨s,vec_ext ?_ (by simpa using im)⟩
  have w : hor (s • v) = (s:ℂ)*hor v := by simp [hor]; ring
  rw [w]
  unfold slopeEK at se
  rw [im,Complex.ofReal_mul] at se
  linear_combination se / 2

theorem line_sub_or_pencil {p : ℂ} {R : Set (Vec 3)} (hr : coveredQ R) (hm : manyEK R p)
    {l m : GeoLine 3} (hl : lineInSet l R) (hk : lineInSet m R)
    (meet : lineIntersects l m) (notSub : ¬ l.val ≤ m.val) (notP : ¬ inPencil p m) :
    inPencil p l := by
  obtain ⟨x,hx,kx⟩ := meet
  obtain ⟨u,un,eu⟩ := line_through l hx
  obtain ⟨v,vn,ev⟩ := line_through m kx
  obtain ⟨a,b,c,ne,eq⟩ := inverse_kernel hr hm x (hl _ hx)
  by_contra bad
  have hu : slopeEK p (tagEK p x) u ≠ 0 := fun z => bad (constant_direction p l x u un eu z)
  have hv : slopeEK p (tagEK p x) v ≠ 0 := fun z => notP (constant_direction p m x v vn ev z)
  have ru := inverse_coeff (a:=a) (b:=b) (c:=c) hu (fun t =>
    eq (x+t • u) (hl _ ((eu _).mpr ⟨t,rfl⟩)))
  have rv := inverse_coeff (a:=a) (b:=b) (c:=c) hv (fun t =>
    eq (x+t • v) (hk _ ((ev _).mpr ⟨t,rfl⟩)))
  obtain ⟨s,rfl⟩ := directions_match ne hu hv ru rv
  apply notSub
  intro y hy
  obtain ⟨t,rfl⟩ := (eu _).mp hy
  exact (ev _).mpr ⟨t*s,by rw [mul_smul]⟩

theorem no_sub_of_meet {l m k : GeoLine 3} (inc : lineIntersects m k) (sk : skewLines l k) :
    ¬ l.val ≤ m.val := by
  intro sub
  obtain ⟨u,hu,ku⟩ := inc
  have eq : l.val = m.val := by
    have ds := AffineSubspace.direction_le sub
    have de := Submodule.eq_of_le_of_finrank_eq ds (l.property.trans m.property.symm)
    have nz : l.val ≠ ⊥ := by
      intro h
      have e := l.property
      rw [h,AffineSubspace.direction_bot] at e; simp at e
    obtain ⟨x,hx⟩ := (AffineSubspace.nonempty_iff_ne_bot _).mpr nz
    apply le_antisymm sub
    intro y hy
    have d : y-x ∈ m.val.direction := AffineSubspace.vsub_mem_direction hy (sub hx)
    rw [← de] at d
    have h : (y-x)+x ∈ l.val := AffineSubspace.vadd_mem_of_mem_direction d hx
    simpa using h
  exact sk.1 ⟨u,by rw [eq]; exact hu,ku⟩

theorem meet_comm {a b : GeoLine 3} (e : lineIntersects a b) : lineIntersects b a := by
  obtain ⟨x,h,k⟩ := e
  exact ⟨x,k,h⟩

theorem skew_comm {a b : GeoLine 3} (h : skewLines a b) : skewLines b a :=
  ⟨fun m => h.1 (meet_comm m),h.2.symm⟩

theorem tag_combo (p : ℂ) (x y : Vec 3) (s : ℝ) :
    denEK ((x+s • (y-x)) 2) * (tagEK p (x+s • (y-x))-tagEK p x) =
      (s:ℂ)*denEK (y 2)*(tagEK p y-tagEK p x) := by
  have eq := tag_step p x (y-x) 1
  rw [one_smul,add_sub_cancel,one_mul,Pi.sub_apply,add_sub_cancel,Complex.ofReal_one,one_mul] at eq
  rw [tag_step,eq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  rw [mul_div_cancel₀ _ (den_ne _),mul_assoc (s:ℂ),mul_div_cancel₀ _ (den_ne _)]

theorem meet_labels {p α β : ℂ} {a b d : GeoLine 3}
    (ab : skewLines a b) (ha : (a.val : Set (Vec 3)) = Lpq p α)
    (hb : (b.val : Set (Vec 3)) = Lpq p β)
    {x} (hx : x ∈ regulusSurface a b d) :
    ∃ s t : ℝ, denEK (x 2)*(tagEK p x-α) = (s:ℂ)*denEK t*(β-α) := by
  obtain ⟨l,⟨u,lu,au⟩,⟨v,lv,bv⟩,_,lx⟩ := hx
  have ne : u ≠ v := fun e => ab.1 ⟨u,au,e.symm ▸ bv⟩
  obtain ⟨s,rfl⟩ := (through_two_ek l lu lv ne x).mp lx
  have ea := (tag_iff p α u).mp (ha ▸ (show u ∈ (a.val : Set _) from au))
  have eb := (tag_iff p β v).mp (hb ▸ (show v ∈ (b.val : Set _) from bv))
  exact ⟨s,v 2,by simpa only [ea,eb] using tag_combo p u v s⟩

theorem real_label {p α β γ : ℂ} {a b d : GeoLine 3}
    (ab : skewLines a b) (ha : (a.val : Set (Vec 3)) = Lpq p α)
    (hb : (b.val : Set (Vec 3)) = Lpq p β) (ba : β ≠ α) (ga : γ ≠ α)
    (full : Lpq p γ ⊆ regulusSurface a b d) :
    ∃ r : ℝ, γ-α = (r:ℂ)*(β-α) := by
  let w := (γ-α)/(β-α)
  have w0 : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr ga) (sub_ne_zero.mpr ba)
  have e : w.im = 0 := by
    by_contra bad
    let z : ℝ := -w.re/w.im
    obtain ⟨s,t,eq⟩ := meet_labels ab ha hb (full (ek_at _ _ z))
    rw [ek_z,tag_ek] at eq
    have f : denEK z * w = (s:ℂ)*denEK t := by
      unfold w
      rw [← mul_div_assoc,eq,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ba)]
    have j := congrArg Complex.re f
    simp [denEK,z] at j
    have zero : s = 0 := by
      have mul : w.im * (-w.re / w.im) = -w.re := mul_div_cancel₀ _ bad
      nlinarith
    rw [zero,Complex.ofReal_zero,zero_mul] at f
    exact mul_ne_zero (den_ne z) w0 f
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr e)
  exact ⟨r,(div_eq_iff (sub_ne_zero.mpr ba)).mp hr⟩

theorem collinear_circle {a b c d α β γ : ℂ} (nz : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0))
    (ha : circleForm a b c d α = 0) (hb : circleForm a b c d β = 0)
    (hc : circleForm a b c d γ = 0) (ba : β ≠ α) (ga : γ ≠ α) (gb : γ ≠ β)
    {r : ℝ} (re : γ-α = (r:ℂ)*(β-α)) :
    ∀ w, circleForm a b c d w = 0 → ∃ s : ℝ, w-α = (s:ℂ)*(β-α) := by
  have r0 : (r:ℂ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at re
    exact ga (sub_eq_zero.mp re)
  have r1 : (r:ℂ)-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,one_mul] at re
    exact gb (sub_left_inj.mp re)
  have ba' := sub_ne_zero.mpr ba
  have eq : γ = α+(r:ℂ)*(β-α) := by linear_combination re
  have e : a = 0 := by
    unfold circleForm at ha hb hc
    rw [eq,map_add,map_mul,Complex.conj_ofReal,map_sub] at hc
    have z : a*((r:ℂ)*((r:ℂ)-1)*(β-α)*conj (β-α)) = 0 := by
      rw [map_sub]
      linear_combination hc - (r:ℂ)*hb + ((r:ℂ)-1)*ha
    exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero r0 r1) ba')
      ((map_ne_zero _).mpr ba'))
  have pair : ¬ (b=0 ∧ c=0) := by
    rintro ⟨rfl,rfl⟩
    exact nz ⟨e,rfl,rfl,by simpa [circleForm,e] using ha⟩
  intro w hw
  apply real_kernel pair ba'
  · rw [map_sub]
    simp only [circleForm,e,zero_mul,zero_add] at hb ha
    linear_combination hb - ha
  rw [map_sub]
  simp only [circleForm,e,zero_mul,zero_add] at hw ha
  linear_combination hw - ha

theorem plane_through {p α β q : ℂ} (t : ℝ) (l : GeoLine 3)
    (u : ptEK p α t ∈ l.val) (v : ptEK p β t ∈ l.val)
    {r : ℝ} (e : q-α = (r:ℂ)*(β-α)) : ptEK p q t ∈ l.val := by
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp at hr hi
  have eq : ptEK p q t = r • (ptEK p β t - ptEK p α t) + ptEK p α t := by
    funext i
    fin_cases i <;> simp [ptEK,baseEK,dirEK]
    · linear_combination hr / 2 + t * hi / 2
    · linear_combination hi / 2 - t * hr / 2
  rw [eq]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (l.val.direction.smul_mem r (AffineSubspace.vsub_mem_direction v u)) u

theorem horizontal_line {p α β : ℂ} (ba : β ≠ α) (t : ℝ) :
    ∃ l : GeoLine 3, ptEK p α t ∈ l.val ∧ ptEK p β t ∈ l.val := by
  let r := ptEK p β t - ptEK p α t
  have nr : r ≠ 0 := sub_ne_zero.mpr (fun e =>
    ba (by simpa only [tag_ek] using congrArg (tagEK p) e))
  refine ⟨⟨AffineSubspace.mk' (ptEK p α t) (ℝ ∙ r),
    by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton nr⟩,?_,?_⟩
  · exact AffineSubspace.mem_mk'.mpr (by simp)
  exact AffineSubspace.mem_mk'.mpr (Submodule.mem_span_singleton_self r)

theorem many_other {p : ℂ} {R : Set (Vec 3)} (h : manyEK R p) (α β : ℂ) :
    ∃ γ, γ ≠ α ∧ γ ≠ β ∧ Lpq p γ ⊆ R := by
  obtain ⟨x,y,z,xy,xz,yz,hx,hy,hz⟩ := h
  by_contra! no
  have k (t : ℂ) (ht : Lpq p t ⊆ R) : t = α ∨ t = β := by
    by_contra! e
    exact no t e.1 e.2 ht
  have tx := k _ hx
  have ty := k _ hy
  have tz := k _ hz
  rcases tx with rfl|rfl <;> rcases ty with e|e <;> rcases tz with f|f <;> grind

theorem pencil_case {a b d : GeoLine 3} {p : ℂ} (ab : skewLines a b)
    (ad : skewLines a d) (bd : skewLines b d) (hm : manyEK (regulusSurface a b d) p)
    (hp : manyEK (plusLines a b d) p)
    (pa : inPencil p a) (pb : inPencil p b) (pd : inPencil p d) :
    ∀ x ∈ regulusSurface a b d, Lpq p (tagEK p x) ⊆ regulusSurface a b d := by
  obtain ⟨α,ea⟩ := pa
  obtain ⟨β,eb⟩ := pb
  obtain ⟨δ,ed⟩ := pd
  have ha (t) : ptEK p α t ∈ a.val := by
    change ptEK p α t ∈ (a.val : Set _); rw [ea]; exact ek_at _ _ _
  have hb (t) : ptEK p β t ∈ b.val := by
    change ptEK p β t ∈ (b.val : Set _); rw [eb]; exact ek_at _ _ _
  have hd (t) : ptEK p δ t ∈ d.val := by
    change ptEK p δ t ∈ (d.val : Set _); rw [ed]; exact ek_at _ _ _
  have ba : β ≠ α := by rintro rfl; exact ab.1 ⟨_,ha 0,hb 0⟩
  obtain ⟨γ,ga,gb,full⟩ := many_other hm α β
  obtain ⟨r,er⟩ := real_label ab ea eb ba ga full
  obtain ⟨A,B,C,D,nz,k⟩ := tag_circle (reg_cover ab ad bd) hp
  have eq (q) (h : ptEK p q 0 ∈ plusLines a b d) : circleForm A B C D q = 0 := by
    simpa only [tag_ek] using k _ h
  have col := collinear_circle nz (eq α (Or.inr (Or.inl (ha 0))))
    (eq β (Or.inr (Or.inr (Or.inl (hb 0))))) (eq γ (Or.inl (full (ek_at _ _ _)))) ba ga gb er
  obtain ⟨s,es⟩ := col δ (eq δ (Or.inr (Or.inr (Or.inr (hd 0)))))
  intro x hx
  obtain ⟨z,ez⟩ := col _ (k x (Or.inl hx))
  rintro _ ⟨t,rfl⟩
  obtain ⟨l,u,v⟩ := horizontal_line (p:=p) ba t
  exact ⟨l,⟨_,u,ha t⟩,⟨_,v,hb t⟩,⟨_,plane_through t l u v es,hd t⟩,plane_through t l u v ez⟩

-- If a transversal has varying label, every one of its three directrices
-- must have constant label. The flat case then supplies the entire family.
theorem label_family {p : ℂ} {R : Set (Vec 3)} (hr : IsRegulus R) (hm : manyEK R p) :
    ∀ x ∈ R, Lpq p (tagEK p x) ⊆ R := by
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := hr
  have plus : regulusSurface a b d ⊆ plusLines a b d := fun _ h => Or.inl h
  have hp : manyEK (plusLines a b d) p := by
    obtain ⟨x,y,z,c,e,f,g,h,i⟩ := hm
    exact ⟨x,y,z,c,e,f,g.trans plus,h.trans plus,i.trans plus⟩
  intro x hx
  obtain ⟨l,la,lb,ld,mem⟩ := hx
  have sub : (l.val : Set (Vec 3)) ⊆ regulusSurface a b d :=
    fun y hy => ⟨l,la,lb,ld,hy⟩
  by_cases pe : inPencil p l
  · obtain ⟨q,eq⟩ := pe
    have t := (tag_iff p q x).mp (eq ▸ (show x ∈ (l.val : Set _) from mem))
    rwa [t,← eq]
  have m : lineInSet l (plusLines a b d) := fun _ hy => plus (sub hy)
  have cv := reg_cover ab ad bd
  have pa := line_sub_or_pencil cv hp (l:=a) (fun _ h => Or.inr (Or.inl h)) m
    (meet_comm la) (no_sub_of_meet lb ab) pe
  have pb := line_sub_or_pencil cv hp (l:=b) (fun _ h => Or.inr (Or.inr (Or.inl h))) m
    (meet_comm lb) (no_sub_of_meet la (skew_comm ab)) pe
  have pd := line_sub_or_pencil cv hp (l:=d) (fun _ h => Or.inr (Or.inr (Or.inr h))) m
    (meet_comm ld) (no_sub_of_meet la (skew_comm ad)) pe
  exact pencil_case ab ad bd hm hp pa pb pd x (sub mem)

theorem prove_claim_16 : Audit.A4251.claim_16 := by
  rintro p R hr ⟨f,inj,sub⟩
  have hm : manyEK R p := ⟨f 0,f 1,f 2,inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),
    sub _,sub _,sub _⟩
  let S := {l : Set (Vec 3) | l ⊆ R ∧ ∃ q, l = Lpq p q}
  refine ⟨S,⟨fun _ h => h.1,?_⟩,fun _ h => h.2⟩
  intro x hx
  refine ⟨Lpq p (tagEK p x),⟨⟨label_family hr hm x hx,_,rfl⟩,(tag_iff _ _ _).mpr rfl⟩,?_⟩
  rintro l ⟨⟨_,q,rfl⟩,mem⟩
  rw [(tag_iff _ _ _).mp mem]

theorem uniform_regulus_bound (P : Finset ℂ) {R : Set (Vec 3)} (hr : IsRegulus R) :
    ekLinesInRegulus P R ≤ 4 * P.card := by
  let D := (P.product P).filter fun z => Lpq z.1 z.2 ⊆ R
  let row := fun p => D.filter fun z => z.1 = p
  have map : Set.MapsTo Prod.fst (↑D : Set (ℂ × ℂ)) ↑P := by
    intro z hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have split : D.card = ∑ p ∈ P, (row p).card := card_eq_sum_card_fiberwise map
  have inj (p) : (row p).card ≤ (P.filter (fun q => Lpq p q ⊆ R)).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · rintro ⟨x,y⟩ h
      obtain ⟨l,e⟩ := mem_filter.mp h
      change x = p at e
      subst x
      obtain ⟨a,b⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨(mem_product.mp a).2,b⟩
    intro x hx y hy e
    exact Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) e
  have bd (p) (_ : p ∈ P) : (row p).card ≤ (if manyEK R p then P.card else 0) + 2 := by
    by_cases h : manyEK R p
    · rw [ite_eq_left h]
      exact (inj p).trans ((card_filter_le _ _).trans (by omega))
    rw [ite_eq_right h,zero_add]
    apply (inj p).trans
    by_contra! bad
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp bad
    exact h ⟨x,y,z,xy,xz,yz,(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hz).2⟩
  have e := Finset.sum_le_sum bd
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul] at e
  change D.card ≤ _
  have k := Nat.mul_le_mul_right P.card (few_many hr P)
  rw [split]
  exact e.trans ((Nat.add_le_add_right k _).trans (by omega))

theorem prove_claim_15 : Audit.A4251.claim_15 := by
  intro P
  exact ⟨ek_plane P,4,by norm_num,fun R hr => by exact_mod_cast uniform_regulus_bound P hr⟩

open scoped Classical

noncomputable def halfCot (a : ℂ) := Real.cos (a.arg/2) / Real.sin (a.arg/2)

theorem rotation_id (a : ℂ) (unit : ‖a‖ = 1) (ne : a ≠ 1) :
    (1-a) * (1+(halfCot a:ℂ)*Complex.I) = 2 := by
  let h := a.arg/2
  have e : a.arg = 2*h := by unfold h; ring
  have x : a.re = 1-2*(Real.sin h)^2 := by
    have l := Complex.norm_mul_cos_arg a
    rw [unit,one_mul,e,Real.cos_two_mul'] at l
    linarith [Real.sin_sq_add_cos_sq h]
  have y : a.im = 2 * Real.sin h * Real.cos h := by
    have l := Complex.norm_mul_sin_arg a
    rw [unit,one_mul,e,Real.sin_two_mul] at l
    exact l.symm
  have nz : Real.sin h ≠ 0 := by
    intro z
    apply ne
    apply Complex.ext <;> simp [x,y,z]
  change (1-a) * (1+((Real.cos h / Real.sin h : ℝ):ℂ)*Complex.I) = 2
  apply Complex.ext
  · simp [Complex.mul_re,x,y,-Complex.ofReal_div]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq h]
  simp [Complex.mul_im,x,y,-Complex.ofReal_div]
  field_simp
  ring

theorem rotation_surj (t : ℝ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a ≠ 1 ∧ halfCot a = t := by
  let z : ℂ := 1+(t:ℂ)*Complex.I
  have nz : z ≠ 0 := by
    intro e
    have v := congrArg Complex.re e
    simp [z] at v
  let a := (z-2)/z
  have unit : ‖a‖ = 1 := by
    have e : ‖z-2‖ = ‖z‖ := by
      rw [Complex.norm_def,Complex.norm_def,Complex.normSq_apply,Complex.normSq_apply]
      simp [z]
      ring_nf
    rw [show a = (z-2)/z from rfl,norm_div,e,div_self (norm_ne_zero_iff.mpr nz)]
  have id : (1-a) * z = 2 := by
    unfold a
    field_simp; ring
  have ne : a ≠ 1 := by intro e; rw [e] at id; norm_num at id
  refine ⟨a,unit,ne,?_⟩
  have same := mul_left_cancel₀ (sub_ne_zero.mpr ne.symm) ((rotation_id a unit ne).trans id.symm)
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (add_left_cancel same))

noncomputable def midpoint3 (p q : ℂ) : Vec 3 := ![(p.re+q.re)/2,(p.im+q.im)/2,0]
noncomputable def rotVec (p q : ℂ) : Vec 3 := ![(p.im-q.im)/2,(q.re-p.re)/2,1]

theorem rot_position (a b p q : ℂ) (ha : ‖a‖ = 1) (ne : a ≠ 1) (mv : a*p+b = q) :
    rhoParam a b = midpoint3 p q + halfCot a • rotVec p q := by
  have id := rotation_id a ha ne
  have d : 1-a ≠ 0 := sub_ne_zero.mpr ne.symm
  have eq : b/(1-a) = (p+q)/2 + (halfCot a:ℂ)*Complex.I*(q-p)/2 := by
    rw [div_eq_iff d,← mv]
    linear_combination -(a*p+b-p)/2 * id
  unfold rhoParam
  rw [eq]
  funext i
  fin_cases i <;> simp [midpoint3,rotVec,halfCot,-Complex.ofReal_div] <;> ring

theorem prove_claim_10 : Audit.A4251.claim_10 := by
  intro p q
  let A := midpoint3 p q
  let u := rotVec p q
  have nz : u ≠ 0 := by
    intro e
    have l := congrFun e 2
    simp [u,rotVec] at l
  refine ⟨⟨AffineSubspace.mk' A (ℝ ∙ u),by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton nz⟩,?_⟩
  ext x
  change x ∈ Srho p q ↔ x ∈ AffineSubspace.mk' A (ℝ ∙ u)
  rw [AffineSubspace.mem_mk',Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,b,ha,ne,mv,rfl⟩
    rw [rot_position _ _ _ _ ha ne mv]
    exact ⟨halfCot a,by simp [A,u]⟩
  rintro ⟨t,te⟩
  obtain ⟨a,unit,ne,e⟩ := rotation_surj t
  have mv : a*p+(q-a*p) = q := by ring
  refine ⟨a,q-a*p,unit,ne,mv,?_⟩
  rw [rot_position _ _ _ _ unit ne mv,e]
  change t • rotVec p q = x - midpoint3 p q at te
  rw [te]; abel

end Sub.S7634
