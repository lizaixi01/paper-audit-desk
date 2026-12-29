import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10954

open Audit.A9084 Finset Complex
open scoped Classical ComplexConjugate

-- [NOTE] We use complex multiplication for rotations and the actual
-- fixed point (q-a*p)/(1-a). Reversing the angle changes the sign of
-- the horizontal slope in (2.3), equivalently exchanging p and q over
-- the full Cartesian product. Three actual rotations suffice to test a polynomial of degree at most two.

noncomputable def centerAt (p q : ℂ) (z : ℝ) : ℂ :=
  (p + q + I * z * (q-p)) / 2

noncomputable def pose (p q : ℂ) (z : ℝ) : Vec 3 :=
  ![(centerAt p q z).re, (centerAt p q z).im, z]

lemma pose_mem {p q a : ℂ} {z : ℝ} (ha : ‖a‖ = 1) (hn : a ≠ 1)
    (hz : Real.cos (a.arg / 2) / Real.sin (a.arg / 2) = z)
    (hc : centerAt p q z * (1-a) = q-a*p) : pose p q z ∈ Srho p q := by
  refine ⟨a,q-a*p,ha,hn,by ring,?_⟩
  have he : (q-a*p)/(1-a) = centerAt p q z :=
    (div_eq_iff (sub_ne_zero.mpr hn.symm)).mpr hc.symm
  unfold rhoParam pose
  simp only [he,hz]

lemma pose_zero (p q : ℂ) : pose p q 0 ∈ Srho p q := by
  refine pose_mem (a:=-1) (by simp) (by norm_num) ?_ ?_
  · rw [arg_neg_one,Real.cos_pi_div_two,zero_div]
  · simp only [centerAt,ofReal_zero]
    ring

lemma pose_pos (p q : ℂ) : pose p q 1 ∈ Srho p q := by
  refine pose_mem (a:=I) norm_I (by intro h; simpa using congrArg Complex.im h) ?_ ?_
  · rw [arg_I,show Real.pi/2/2=Real.pi/4 by ring,Real.cos_pi_div_four,Real.sin_pi_div_four]
    exact div_self (by positivity)
  · simp only [centerAt,ofReal_one]
    linear_combination (p-q)/2 * I_sq

lemma pose_neg (p q : ℂ) : pose p q (-1) ∈ Srho p q := by
  refine pose_mem (a:=-I) (by simp) (by intro h; simpa using congrArg Complex.im h) ?_ ?_
  · rw [arg_neg_I,show -(Real.pi/2)/2=-(Real.pi/4) by ring, Real.cos_neg,Real.sin_neg,
        Real.cos_pi_div_four,Real.sin_pi_div_four,div_neg,div_self (by positivity)]
  · simp only [centerAt,ofReal_neg,ofReal_one]
    linear_combination (p-q)/2 * I_sq

noncomputable def xy (x : Vec 3) : ℂ := (x 0 : ℂ) + (x 1 : ℂ)*I

lemma xy_pose (p q : ℂ) (z : ℝ) : xy (pose p q z) = centerAt p q z :=
  re_add_im _

lemma three_roots {a b c x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have xy : a*(x+y)+b=0 := by
    apply (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b)=0 by linear_combination hx-hy)).resolve_left
    exact sub_ne_zero.mpr hxy
  have xz : a*(x+z)+b=0 := by
    apply (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b)=0 by linear_combination hx-hz)).resolve_left
    exact sub_ne_zero.mpr hxz
  have ha := (mul_eq_zero.mp (show (y-z)*a=0 by linear_combination xy-xz)).resolve_left
    (sub_ne_zero.mpr hyz)
  subst a
  simp at xy
  subst b
  exact ⟨rfl,rfl,by simpa using hx⟩

lemma span_of_line (L : GeoLine 3) :
    ∃ u v : Vec 3, v ≠ 0 ∧ ∀ x : Vec 3, x ∈ L.val ↔ ∃ t : ℝ, x = u + t • v := by
  have ne : L.val ≠ ⊥ := by
    intro h
    have z := L.property
    rw [h,AffineSubspace.direction_bot] at z
    simp at z
  obtain ⟨u,hu⟩ := (L.val.nonempty_iff_ne_bot).mpr ne
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ L.val.direction by rw [L.property];decide)
  have nz : v.val ≠ 0 := fun e => hv (Subtype.ext e)
  refine ⟨u,v.val,nz,fun x => ⟨fun hx => ?_,?_⟩⟩
  · let z : L.val.direction := ⟨x-u,AffineSubspace.vsub_mem_direction hx hu⟩
    have h : z ∈ Submodule.span ℝ ({v} : Set L.val.direction) := by
      rw [(finrank_eq_one_iff_of_ne_zero v hv).mp L.property]
      trivial
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    have e : t • v.val = x-u := congrArg Subtype.val ht
    exact ⟨t,by rw [e, add_sub_cancel]⟩
  · rintro ⟨t,rfl⟩
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (L.val.direction.smul_mem t v.property) hu

noncomputable def triForm (w : Fin 10 → ℂ) (x y z : ℂ) : ℂ :=
  w 0*x^2 + w 1*x*y + w 2*y^2 + (w 3*z+w 4)*x + (w 5*z+w 6)*y +
    (w 7*z^2 + w 8*z + w 9)

noncomputable def quadAt (w : Fin 10 → ℂ) (p : Vec 3) : ℂ :=
  triForm w (xy p) (conj (xy p)) (p 2)

lemma along_complex (w : Fin 10 → ℂ) (x y z l m n : ℂ) :
      ∃ a b c : ℂ, ∀ t : ℂ, triForm w (x+t*l) (y+t*m) (z+t*n) = a*t^2+b*t+c := by
    refine ⟨w 0*l^2 + w 1*l*m + w 2*m^2 + w 3*n*l + w 5*n*m + w 7*n^2,
      2*w 0*x*l + w 1*(x*m+y*l) + 2*w 2*y*m +
        (w 3*z+w 4)*l + w 3*n*x + (w 5*z+w 6)*m + w 5*n*y + 2*w 7*z*n+w 8*n,
      triForm w x y z, fun t => ?_⟩
    unfold triForm
    ring

lemma along_quad (w : Fin 10 → ℂ) (u v : Vec 3) :
    ∃ a b c : ℂ, ∀ t : ℝ, quadAt w (u+t • v) = a*t^2+b*t+c := by
  obtain ⟨a,b,c,h⟩ := along_complex w (xy u) (conj (xy u)) (u 2) (xy v) (conj (xy v)) (v 2)
  refine ⟨a,b,c,fun t => ?_⟩
  have e : xy (u+t • v) = xy u + (t:ℂ)*xy v := by
    simp only [xy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul]
    ring
  simp only [quadAt,e,map_add,map_mul,conj_ofReal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ofReal_add,ofReal_mul]
  exact h t

lemma on_line (w : Fin 10 → ℂ) (L : GeoLine 3) {x y z : Vec 3}
    (hx : x ∈ L.val) (hy : y ∈ L.val) (hz : z ∈ L.val)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : quadAt w x = 0) (ey : quadAt w y = 0) (ez : quadAt w z = 0) :
    ∀ p ∈ L.val, quadAt w p = 0 := by
  obtain ⟨u,v,_,h⟩ := span_of_line L
  obtain ⟨a,b,c,q⟩ := along_quad w u v
  obtain ⟨r,rfl⟩ := (h x).mp hx
  obtain ⟨s,rfl⟩ := (h y).mp hy
  obtain ⟨t,rfl⟩ := (h z).mp hz
  rw [q] at ex ey ez
  obtain ⟨rfl,rfl,rfl⟩ := three_roots
    (fun k => hxy (by rw [Complex.ofReal_injective k]))
    (fun k => hxz (by rw [Complex.ofReal_injective k]))
    (fun k => hyz (by rw [Complex.ofReal_injective k])) ex ey ez
  intro p hp
  obtain ⟨m,rfl⟩ := (h p).mp hp
  simp [q]

lemma line_tests (L : GeoLine 3) :
    ∃ pts : Fin 3 → Vec 3, ∀ w : Fin 10 → ℂ, (∀ j, quadAt w (pts j) = 0) →
      ∀ x ∈ L.val, quadAt w x = 0 := by
  obtain ⟨u,v,hv,e⟩ := span_of_line L
  let l := fun t : ℝ => u + t • v
  have lin : Function.Injective l := fun _ _ h => smul_left_injective ℝ hv (add_left_cancel h)
  have hl (t : ℝ) : l t ∈ L.val := (e _).mpr ⟨t,rfl⟩
  refine ⟨![l 0,l 1,l 2],fun w f => on_line w L (hl 0) (hl 1) (hl 2)
    (lin.ne (by norm_num)) (lin.ne (by norm_num)) (lin.ne (by norm_num)) (f 0) (f 1) (f 2)⟩

lemma quad_through (L : Fin 3 → GeoLine 3) :
    ∃ w : Fin 10 → ℂ, w ≠ 0 ∧ ∀ i, ∀ p ∈ (L i).val, quadAt w p = 0 := by
  choose pts h using fun i => line_tests (L i)
  let test : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 3 × Fin 3 → ℂ) := {
    toFun := fun w i => quadAt w (pts i.1 i.2)
    map_add' := by
      intro w u
      funext i
      simp only [Pi.add_apply,quadAt,triForm]
      ring
    map_smul' := by
      intro c w
      funext i
      simp only [Pi.smul_apply,quadAt,triForm,smul_eq_mul,RingHom.id_apply]
      ring }
  have hn : LinearMap.ker test ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_fintype_fun_eq_card,Fintype.card_prod]
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨w,nw,fun i => h i w (fun j => ?_)⟩
  exact congrFun (LinearMap.mem_ker.mp hw) (i,j)

lemma ruled_quad {S : Set (Vec 3)} (hs : IsRegulus S) :
    ∃ w : Fin 10 → ℂ, w ≠ 0 ∧ ∀ p ∈ S, quadAt w p = 0 := by
  obtain ⟨A,B,C,hAB,hAC,hBC,rfl⟩ := hs
  obtain ⟨w,nw,f⟩ := quad_through ![A,B,C]
  refine ⟨w,nw,?_⟩
  rintro p ⟨l,⟨x,hx,ax⟩,⟨y,hy,by'⟩,⟨z,hz,cz⟩,hp⟩
  have xy' : x ≠ y := by rintro rfl; exact hAB.1 ⟨x,ax,by'⟩
  have xz : x ≠ z := by rintro rfl; exact hAC.1 ⟨x,ax,cz⟩
  have yz : y ≠ z := by rintro rfl; exact hBC.1 ⟨y,by',cz⟩
  exact on_line w l hx hy hz xy' xz yz (f 0 x ax) (f 1 y by') (f 2 z cz) p hp

-- Quadratic interpolation on a Cartesian grid, with the option of
-- conjugating either coordinate. More than twice the side length
-- forces every coefficient of a total-degree-two polynomial to vanish.

noncomputable def pairsIn (P : Finset ℂ) (F : ℂ → ℂ → Prop) :=
  ∑ x ∈ P, (P.filter (F x)).card

lemma pair_sum (P : Finset ℂ) (F : ℂ → ℂ → Prop) :
    ((P.product P).filter (fun t => F t.1 t.2)).card = pairsIn P F := by
  simp only [pairsIn,card_filter]
  exact sum_product P P (fun i => if F i.1 i.2 then (1:ℕ) else 0)

lemma pair_swap (P : Finset ℂ) (F : ℂ → ℂ → Prop) :
    pairsIn P F = pairsIn P (fun x y => F y x) := by
  simp only [pairsIn,card_filter]
  rw [sum_comm]

variable {P : Finset ℂ} {F : ℂ → ℂ → Prop}

lemma crowded {k : ℕ} (h : k*P.card < pairsIn P F) :
    ∃ x, k < (P.filter (F x)).card := by
  by_contra! h'
  have u := sum_le_sum (s:=P) (fun x _ => h' x)
  rw [sum_const,smul_eq_mul,mul_comm] at u
  exact h.not_ge u

lemma second_row (h : 2*P.card < pairsIn P F) (x : ℂ) :
    ∃ y, y ≠ x ∧ 1 < (P.filter (F y)).card := by
  by_contra! z
  have le (y : ℂ) : (P.filter (F y)).card ≤ 1 + (if y = x then P.card else 0) := by
    by_cases he : y = x
    · rw [ite_eq_left he]
      exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right he,add_zero]
      exact z y he
  have u := sum_le_sum (s:=P) (fun y _ => le y)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq'] at u
  unfold pairsIn at h
  split at u <;> omega

lemma vanish_lead {a : ℂ} {b c : ℂ → ℂ} {g : ℂ → ℂ}
    (h : 2*P.card < pairsIn P F) (hg : Function.Injective g)
    (r : ∀ x y, F x y → a*(g y)^2 + b x * g y + c x = 0) : a = 0 := by
  obtain ⟨x,hx⟩ := crowded h
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := two_lt_card_iff.mp hx
  exact (three_roots (hg.ne huv) (hg.ne huw) (hg.ne hvw)
    (r x u (mem_filter.mp hu).2) (r x v (mem_filter.mp hv).2) (r x w (mem_filter.mp hw).2)).1

lemma affine_roots {a b x y : ℂ} (hne : x ≠ y)
    (hx : a*x+b=0) (hy : a*y+b=0) : a=0 ∧ b=0 := by
  have ha := (mul_eq_zero.mp (show a*(x-y)=0 by linear_combination hx-hy)).resolve_right
    (sub_ne_zero.mpr hne)
  subst a
  exact ⟨rfl,by simpa using hx⟩

lemma row_affine {x : ℂ} {a b : ℂ} {g : ℂ → ℂ} (hg : Function.Injective g)
    (hx : 1 < (P.filter (F x)).card)
    (r : ∀ y, F x y → a*g y + b=0) : a=0 ∧ b=0 := by
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp hx
  exact affine_roots (hg.ne huv) (r u (mem_filter.mp hu).2) (r v (mem_filter.mp hv).2)

lemma crowded_quad {w : Fin 10 → ℂ} {z : ℂ} {f g : ℂ → ℂ}
    (h : 2*P.card < pairsIn P F) (hf : Function.Injective f) (hg : Function.Injective g)
    (r : ∀ x y, F x y → triForm w (f x) (g y) z = 0) :
    w 0=0 ∧ w 1=0 ∧ w 2=0 ∧ w 3*z+w 4=0 ∧ w 5*z+w 6=0 ∧ w 7*z^2+w 8*z+w 9=0 := by
  let d := w 3*z+w 4
  let e := w 5*z+w 6
  let k := w 7*z^2+w 8*z+w 9
  have ra := r
  unfold triForm at ra
  have C : w 2 = 0 := by
    apply vanish_lead (b:=fun x => w 1*f x+e) (c:=fun x => w 0*(f x)^2+d*f x+k) h hg
    intro x y hxy
    unfold d e k
    linear_combination ra x y hxy
  have A : w 0 = 0 := by
    rw [pair_swap] at h
    apply vanish_lead (b:=fun y => w 1*g y+d) (c:=fun y => w 2*(g y)^2+e*g y+k) h hf
    intro y x hxy
    unfold d e k
    linear_combination ra x y hxy
  have eq (x : ℂ) (hx : 1 < (P.filter (F x)).card) :
      w 1*f x+e=0 ∧ d*f x+k=0 := by
    apply row_affine hg hx
    intro y hxy
    unfold d e k
    have fxy := ra x y hxy
    rw [A,C] at fxy
    linear_combination fxy
  obtain ⟨x,_,hx⟩ := second_row h 0
  obtain ⟨y,hyx,hy⟩ := second_row h x
  obtain ⟨B,E⟩ := affine_roots (hf.ne hyx) (eq y hy).1 (eq x hx).1
  obtain ⟨D,K⟩ := affine_roots (hf.ne hyx) (eq y hy).2 (eq x hx).2
  exact ⟨A,B,C,D,E,K⟩

-- Continue the quadratic identity in the parameter, not the geometry.
-- At the two formal values I and -I the two endpoints separate.

lemma two_tests (w : Fin 10 → ℂ) (p q : ℂ)
    (e : ∀ x ∈ Srho p q, quadAt w x = 0) :
    triForm w p (conj q) I = 0 ∧ triForm w q (conj p) (-I) = 0 := by
  let m := (p+q)/2
  let d := I*(q-p)/2
  obtain ⟨a,b,c,h⟩ := along_complex w m (conj m) 0 d (conj d) 1
  simp only [mul_one,zero_add] at h
  have eq (t : ℝ) (ht : pose p q t ∈ Srho p q) : a*t^2+b*t+c=0 := by
    have he := e _ ht
    have hm : centerAt p q t = m + (t:ℂ)*d := by unfold centerAt m d;ring
    change triForm w (xy (pose p q t)) (conj (xy (pose p q t))) t = 0 at he
    rw [xy_pose,hm,map_add,map_mul,conj_ofReal] at he
    exact (h t).symm.trans he
  have e0 := eq 0 (pose_zero p q)
  have e1 := eq 1 (pose_pos p q)
  have en := eq (-1) (pose_neg p q)
  simp only [ofReal_zero,ofReal_one,ofReal_neg] at e0 e1 en
  obtain ⟨rfl,rfl,rfl⟩ := three_roots (by norm_num) (by norm_num) (by norm_num) e0 e1 en
  have u : m + I*d = p := by unfold m d;linear_combination (q-p)/2 * I_sq
  have v : m + -I*d = q := by unfold m d;linear_combination (p-q)/2 * I_sq
  have u' := congrArg conj u
  have v' := congrArg conj v
  rw [map_add,map_mul,conj_I] at u'
  rw [map_add,map_mul,map_neg,conj_I,neg_neg] at v'
  exact ⟨by simpa only [u,v',zero_mul,add_zero] using h I,
    by simpa only [v,u',zero_mul,add_zero] using h (-I)⟩

lemma both_tests_impossible {w : Fin 10 → ℂ}
    (nw : w ≠ 0) {P : Finset ℂ} {F : ℂ → ℂ → Prop} (hh : 0 < pairsIn P F)
    (h : ∀ x y, F x y → ∀ u ∈ Srho x y, quadAt w u = 0)
    (h0 : w 0=0) (h1 : w 1=0) (h2 : w 2=0)
    (d : w 3*I+w 4=0) (e : w 5*I+w 6=0) (k : w 7*I^2+w 8*I+w 9=0)
    (d' : w 3*(-I)+w 4=0) (e' : w 5*(-I)+w 6=0) (k' : w 7*(-I)^2+w 8*(-I)+w 9=0) :
    False := by
  have ne : I ≠ -I := by intro r; have y := congrArg Complex.im r;norm_num at y
  obtain ⟨h3,h4⟩ := affine_roots ne d d'
  obtain ⟨h5,h6⟩ := affine_roots ne e e'
  rw [← pair_sum] at hh
  obtain ⟨⟨x,y⟩,hx⟩ := card_pos.mp hh
  have q := h x y (mem_filter.mp hx).2 _ (pose_zero x y)
  change triForm w _ _ ((0:ℝ):ℂ) = 0 at q
  simp only [triForm,h0,h1,h2,h3,h4,h5,h6,ofReal_zero,zero_mul,mul_zero,zero_add,
    zero_pow (by decide : 2 ≠ 0)] at q
  have r : w 7*0^2+w 8*0+w 9=0 := by simpa using q
  obtain ⟨h7,h8,h9⟩ := three_roots ne I_ne_zero (neg_ne_zero.mpr I_ne_zero) k k' r
  apply nw
  funext i
  fin_cases i <;> assumption

lemma surface_count (P : Finset ℂ) {S : Set (Vec 3)} (hs : IsRegulus S) :
    ekLinesInRegulus P S ≤ 2*P.card := by
  obtain ⟨w,nw,hw⟩ := ruled_quad hs
  let F := fun x y => Srho x y ⊆ S
  have e (x y) (f : F x y) (u) (hu : u ∈ Srho x y) : quadAt w u = 0 := hw u (f hu)
  change ((P.product P).filter (fun t => F t.1 t.2)).card ≤ _
  rw [pair_sum]
  by_contra! h
  obtain ⟨A,B,C,D,E,K⟩ := crowded_quad h Function.injective_id (starRingEnd ℂ).injective
    (fun x y t => (two_tests w x y (e x y t)).1)
  have h' := h
  rw [pair_swap] at h'
  obtain ⟨_,_,_,D',E',K'⟩ := crowded_quad h' Function.injective_id (starRingEnd ℂ).injective
    (fun x y t => (two_tests w y x (e y x t)).2)
  exact both_tests_impossible nw (Nat.zero_le _ |>.trans_lt h) e A B C D E K D' E' K'

-- A complex linear equation on the plane improves the bound to N.

noncomputable def linearPart (w : Fin 3 → ℂ) : Vec 3 →ₗ[ℝ] ℂ where
  toFun := fun x => w 0*xy x + w 1*conj (xy x) + w 2*(x 2)
  map_add' := by
    intro x y
    simp only [xy,Pi.add_apply,ofReal_add,map_add,map_mul,conj_I,conj_ofReal]
    ring
  map_smul' := by
    intro r x
    simp only [xy,Pi.smul_apply,smul_eq_mul,ofReal_mul,map_add,map_mul,conj_I,conj_ofReal,
      RingHom.id_apply,Complex.real_smul]
    ring

lemma normal_for_two (f : Fin 2 → Vec 3) :
    ∃ w : Fin 3 → ℂ, w ≠ 0 ∧ ∀ i, linearPart w (f i) = 0 := by
  let T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := {
    toFun := fun w i => linearPart w (f i)
    map_add' := by
      intro v w
      funext i
      simp only [linearPart,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
      ring
    map_smul' := by
      intro a w
      funext i
      simp only [linearPart,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply]
      ring }
  have hn : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_fintype_fun_eq_card]
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨w,nw,?_⟩
  have z : T w = 0 := LinearMap.mem_ker.mp hw
  exact fun i => congrFun z i

lemma plane_normal (U : GeoPlane) :
    ∃ (w : Fin 3 → ℂ) (k : ℂ), w ≠ 0 ∧ ∀ x ∈ U.val, linearPart w x = k := by
  let B := Module.finBasisOfFinrankEq ℝ U.val.direction U.property
  obtain ⟨w,nw,g⟩ := normal_for_two (fun i => (B i).val)
  have h : (linearPart w).comp U.val.direction.subtype = 0 := by
    apply B.ext
    intro i
    rw [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.zero_apply]
    exact g i
  have ne : U.val ≠ ⊥ := by
    intro e
    have z := U.property
    rw [e,AffineSubspace.direction_bot] at z
    simp at z
  obtain ⟨u,hu⟩ := (U.val.nonempty_iff_ne_bot).mpr ne
  refine ⟨w,linearPart w u,nw,fun x hx => ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  let y : U.val.direction := ⟨x-u,AffineSubspace.vsub_mem_direction hx hu⟩
  have he := DFunLike.congr_fun h y
  rw [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.zero_apply] at he
  exact he

lemma plane_count (P : Finset ℂ) (U : GeoPlane) : ekLinesInPlane P U ≤ P.card := by
  let F := fun p q => Srho p q ⊆ (U.val : Set (Vec 3))
  change ((P.product P).filter (fun t => F t.1 t.2)).card ≤ _
  rw [pair_sum]
  by_contra! h
  obtain ⟨w,k,nw,hw⟩ := plane_normal U
  let a : Fin 10 → ℂ := ![0,0,0,0,w 0,0,w 1,0,w 2,-k]
  have eq (p q : ℂ) (hpq : F p q) :
      (w 0*p + w 1*conj q + (w 2*I-k) = 0) ∧
      (w 0*q + w 1*conj p + (w 2*(-I)-k) = 0) := by
    have e (x) (hx : x ∈ Srho p q) : quadAt a x = 0 := by
      have hx' := hw x (hpq hx)
      change w 0 * xy x + w 1 * conj (xy x) + w 2 * (x 2) = k at hx'
      simp [quadAt,triForm,a]
      linear_combination hx'
    have t := two_tests a p q e
    simpa [triForm,a,sub_eq_add_neg] using t
  have h' : 1 * P.card < pairsIn P F := by simpa using h
  obtain ⟨p,hp⟩ := crowded h'
  have A : w 1 = 0 ∧ w 0*p + (w 2*I-k)=0 := by
    apply row_affine (starRingEnd ℂ).injective hp
    intro y hy
    linear_combination (eq p y hy).1
  have B : w 0 = 0 ∧ w 1*conj p + (w 2*(-I)-k)=0 := by
    apply row_affine Function.injective_id hp
    intro y hy
    exact (by rw [← add_assoc];exact (eq p y hy).2)
  obtain ⟨w1,r₁⟩ := A
  obtain ⟨w0,r₂⟩ := B
  rw [w0,zero_mul,zero_add,sub_eq_add_neg] at r₁
  rw [w1,zero_mul,zero_add,sub_eq_add_neg] at r₂
  have w2 := (affine_roots (by intro r; have y := congrArg Complex.im r;norm_num at y)
    r₁ r₂).1
  apply nw
  funext i
  fin_cases i <;> assumption

-- [NOTE] We count ordered pairs directly. The quadratic grid bound
-- yields the explicit constant 2, including the empty point set.
theorem prove_claim_4 : Audit.A9084.claim_4 := by
  refine ⟨2,by norm_num,fun P => ⟨plane_count P,fun S h => ?_⟩⟩
  exact_mod_cast surface_count P h

end Sub.S10954
