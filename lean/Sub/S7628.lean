import Mathlib
import Audit.A4251

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7628

open Audit.A4251

open scoped Classical
open Finset

theorem prod_mem {A B : Type} {s : Finset A} {t : Finset B} {z : A × B} :
    z ∈ s.product t ↔ z.1 ∈ s ∧ z.2 ∈ t := Finset.mem_product

theorem prove_claim_1 : Audit.A4251.claim_1 := by
  intro P
  let d : Plane × Plane → ℝ := fun x => dist x.1 x.2
  let F := fun r => P.offDiag.filter (fun u => d u = r)
  let R := dset P
  let Q := qset P
  have h1 : P.offDiag.card = ∑ r ∈ R, (F r).card :=
    Finset.card_eq_sum_card_fiberwise (f:=d) (fun _ hu => Finset.mem_image_of_mem _ hu)
  have mp : Set.MapsTo (fun x => d x.1) (↑Q : Set ((Plane × Plane) × (Plane × Plane))) ↑R := by
    intro p hp
    obtain ⟨h,_,ne⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_product.mp h).1
    exact Finset.mem_image_of_mem d (Finset.mem_offDiag.mpr ⟨a,b,dist_ne_zero.mp ne⟩)
  have slice (r) : Q.filter (fun x => d x.1 = r) = (F r) ×ˢ (F r) := by
    ext x
    rw [mem_filter,mem_product]
    unfold Q qset
    rw [mem_filter,prod_mem,prod_mem,prod_mem]
    simp only [F,d,mem_filter,mem_offDiag,dist_ne_zero]
    constructor
    · rintro ⟨⟨⟨⟨a,b⟩,⟨c,e⟩⟩,same,ne⟩,v⟩
      have ne' : dist x.2.1 x.2.2 ≠ 0 := by rw [← same]; exact dist_ne_zero.mpr ne
      exact ⟨⟨⟨a,b,ne⟩,v⟩,⟨⟨c,e,dist_ne_zero.mp ne'⟩,same.symm.trans v⟩⟩
    rintro ⟨⟨⟨a,b,ne⟩,v⟩,⟨⟨c,e,_⟩,w⟩⟩
    exact ⟨⟨⟨⟨a,b⟩,c,e⟩,v.trans w.symm,ne⟩,v⟩
  have h2 : Q.card = ∑ r ∈ R, (F r).card ^ 2 := by
    have e := Finset.card_eq_sum_card_fiberwise mp
    simp_rw [slice,Finset.card_product,← pow_two] at e
    exact e
  have cs := sq_sum_le_card_mul_sum_sq (s:=R) (f:=fun r => ((F r).card:ℝ))
  have b1 : ((P.card:ℝ)^2 - P.card) = ∑ r ∈ R, ((F r).card:ℝ) := by
    have b := congrArg (fun n : ℕ => (n:ℝ)) h1
    rw [Finset.offDiag_card,Nat.cast_sub (by nlinarith),Nat.cast_mul,Nat.cast_sum] at b
    simpa [pow_two] using b
  have b2 : (Q.card:ℝ) = ∑ r ∈ R, ((F r).card:ℝ)^2 := by exact_mod_cast h2
  rw [← b1,← b2] at cs
  change ((P.card:ℝ)^4 - 2*(P.card:ℝ)^3) / (Q.card:ℝ) ≤ R.card
  by_cases q : Q.card = 0
  · simp [q]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Q.card)).mpr
  nlinarith [sq_nonneg (P.card:ℝ)]

theorem preserves (g : Mot) (x y : ℂ) : dist (g.val x) (g.val y) = dist x y := by
  obtain ⟨a,b,ha,h⟩ := g.property
  rw [h,h,dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul,ha,one_mul]

theorem inj_mot (g : Mot) : Function.Injective g.val := by
  intro x y e
  apply dist_eq_zero.mp
  rw [← preserves g,e,dist_self]

noncomputable def overlapping (P : Finset ℂ) (g : Mot) := P ∩ motionImage P g

theorem in_overlap {P : Finset ℂ} {g : Mot} {y : ℂ} :
    y ∈ overlapping P g ↔ y ∈ P ∧ ∃ x ∈ P, g.val x = y := by
  simp [overlapping,motionImage]

theorem prove_claim_7 : Audit.A4251.claim_7 := by
  intro P g k count
  let W := overlapping P g
  have cw : W.card = k := count
  have pair : (elekesFiber P g).card = W.offDiag.card := by
    apply Finset.card_bij (fun z _ => z.2)
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ hz
      simp only [elekesFiber,cQset,mem_filter,prod_mem] at hz
      obtain ⟨⟨⟨⟨hx,hy⟩,hu,hv⟩,ed,ne⟩,ex,ey⟩ := hz
      exact mem_offDiag.mpr ⟨in_overlap.mpr ⟨hu,x,hx,ex⟩,in_overlap.mpr ⟨hv,y,hy,ey⟩,
        dist_ne_zero.mp (ed ▸ ne)⟩
    · rintro ⟨⟨x,y⟩,a⟩ hx ⟨⟨u,v⟩,b⟩ hy e
      change a = b at e
      subst b
      obtain ⟨p,q⟩ := (mem_filter.mp hx).2
      obtain ⟨r,s⟩ := (mem_filter.mp hy).2
      have xx : x = u := inj_mot g (p.trans r.symm)
      have yy : y = v := inj_mot g (q.trans s.symm)
      rw [xx,yy]
    rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp huv
    obtain ⟨hu,x,hx,ex⟩ := in_overlap.mp hu
    obtain ⟨hv,y,hy,ey⟩ := in_overlap.mp hv
    have e : dist x y = dist u v := by rw [← preserves g,ex,ey]
    refine ⟨((x,y),(u,v)),?_,rfl⟩
    simp only [elekesFiber,cQset,mem_filter,prod_mem]
    exact ⟨⟨⟨⟨hx,hy⟩,hu,hv⟩,e,e.symm ▸ dist_ne_zero.mpr ne⟩,ex,ey⟩
  rw [pair,offDiag_card,cw]
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.cast_sub (by nlinarith),Nat.cast_mul,Nat.cast_mul,Nat.cast_choose_two]
  norm_num
  <;> ring

noncomputable def hits (P : Finset ℂ) (g : Mot) :=
  (P.product P).filter fun pq => g.val pq.1 = pq.2

theorem incidence_eq (P : Finset ℂ) (g : Mot) : (hits P g).card = overlapCard P g := by
  change _ = (overlapping P g).card
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    exact in_overlap.mpr ⟨(prod_mem.mp hz).2,_,(prod_mem.mp hz).1,e⟩
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu e
    change y = v at e
    subst v
    have eq : x = u := inj_mot g ((mem_filter.mp hx).2.trans (mem_filter.mp hu).2.symm)
    rw [eq]
  intro y hy
  obtain ⟨hy,x,hx,eq⟩ := in_overlap.mp hy
  exact ⟨(x,y),mem_filter.mpr ⟨prod_mem.mpr ⟨hx,hy⟩,eq⟩,rfl⟩

theorem prove_claim_9 : Audit.A4251.claim_9 := by
  intro P g k
  rw [← incidence_eq]
  rfl

noncomputable def shiftC (b : ℂ) : Mot :=
  ⟨fun x => x+b,1,b,norm_one,fun _ => by simp⟩

theorem identify_translation {g : Mot} (hg : IsTranslation g) {x y : ℂ} (e : g.val x = y) :
    g = shiftC (y-x) := by
  obtain ⟨b,hb⟩ := hg
  apply Subtype.ext
  funext z
  change g.val z = z+(y-x)
  rw [← e,hb,hb]
  ring

theorem triples (P : Finset ℂ) : (translationFiber P).card ≤ P.card^3 := by
  let f := fun z : (ℂ × ℂ) × (ℂ × ℂ) => (z.1,z.2.1)
  have target : ((P.product P).product P).card = P.card^3 := by
    change ((P ×ˢ P) ×ˢ P).card = _
    rw [card_product,card_product]; ring
  rw [← target]
  apply card_le_card_of_injOn f
  · intro z hz
    have p := (mem_filter.mp (mem_filter.mp hz).1).1
    obtain ⟨a,b⟩ := prod_mem.mp p
    exact prod_mem.mpr ⟨a,(prod_mem.mp b).1⟩
  rintro ⟨⟨x,y⟩,u,v⟩ hx ⟨⟨x',y'⟩,u',v'⟩ hy e
  change ((x,y),u) = ((x',y'),u') at e
  cases e
  have h1 : u - x = v - y := (mem_filter.mp hx).2
  have h2 : u - x = v' - y := (mem_filter.mp hy).2
  have eq := sub_left_inj.mp (h1.symm.trans h2)
  rw [eq]

theorem translation_bound (P : Finset ℂ) {k : ℕ} (hk : 0 < k) :
    Set.ncard (translationPartialSymmetries P k) * k ≤ P.card^2 := by
  let B := (P.product P).image (fun z => shiftC (z.2-z.1))
  have finite : (translationPartialSymmetries P k).Finite := by
    apply B.finite_toSet.subset
    intro g hg
    have l := hg.2
    rw [← incidence_eq] at l
    obtain ⟨z,hz⟩ := card_pos.mp (hk.trans_le l)
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_image.mpr ⟨z,a,(identify_translation hg.1 b).symm⟩
  let T := finite.toFinset
  have dis : (↑T : Set Mot).PairwiseDisjoint (hits P) := by
    intro g hg h hh ne
    apply Finset.disjoint_left.mpr
    intro z zg zh
    have tg := ((finite.mem_toFinset).mp hg).1
    have th := ((finite.mem_toFinset).mp hh).1
    exact ne ((identify_translation tg (mem_filter.mp zg).2).trans
      (identify_translation th (mem_filter.mp zh).2).symm)
  have sub : T.biUnion (hits P) ⊆ P.product P := by
    intro z hz
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hg).1
  have c := Finset.card_le_card sub
  rw [card_biUnion dis] at c
  have t (g) (hg : g ∈ T) : k ≤ (hits P g).card := by
    rw [incidence_eq]
    exact ((finite.mem_toFinset).mp hg).2
  rw [Set.ncard_eq_toFinset_card _ finite]
  have l := (Finset.sum_le_sum t).trans c
  simpa [T,pow_two,Finset.card_product] using l

theorem prove_claim_13 : Audit.A4251.claim_13 := by
  refine ⟨1,one_pos,fun P => ⟨triples P,?_⟩⟩
  intro k hk le
  have s := translation_bound P (k:=k) (by omega)
  have kp : 0 < k := by omega
  rw [one_mul,le_div_iff₀ (by positivity)]
  have ineq := Nat.mul_le_mul s le
  rw [mul_assoc,← pow_two,← pow_succ] at ineq
  exact_mod_cast ineq

theorem prove_claim_26 : Audit.A4251.claim_26 := by
  intro S hs a b c d ha hb hc hd la lb lc ld
  let A : ℤ := a
  let B : ℤ := b
  let C : ℤ := c
  let D : ℤ := d
  let z := fun x y : ℤ => (x:ℂ)+(y:ℂ)*Complex.I
  have inside (u v : ℤ) (au : -(2*S:ℤ) ≤ u) (bu : u ≤ 2*S)
      (av : -(2*S:ℤ) ≤ v) (bv : v ≤ 2*S) : z u v ∈ gridPoints S :=
    mem_image.mpr ⟨(u,v),prod_mem.mpr ⟨mem_Icc.mpr ⟨au,bu⟩,mem_Icc.mpr ⟨av,bv⟩⟩,rfl⟩
  refine ⟨z (A+D-B) (B+A-C),inside _ _ (by unfold A B D; omega) (by unfold A B D; omega)
    (by unfold A B C; omega) (by unfold A B C; omega),
    z (A+B-D) (B+C-A),inside _ _ (by unfold A B D; omega) (by unfold A B D; omega)
    (by unfold A B C; omega) (by unfold A B C; omega),?_⟩
  have eq (t : ℝ) :
      (1-t) • (![(a:ℝ),(b:ℝ),0] : Vec 3) + t • ![(c:ℝ),(d:ℝ),1] =
      let p := z (A+D-B) (B+A-C)
      let q := z (A+B-D) (B+C-A)
      ![(p.re+q.re)/2,(p.im+q.im)/2,0] + t • ![(q.im-p.im)/2,(p.re-q.re)/2,1] := by
    funext i
    fin_cases i <;> simp [z,A,B,C,D] <;> ring
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,eq t⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,(eq t).symm⟩

-- Test the printed exponent (n+1)/n in Theorem 1.3 on a three-dimensional
-- grid. Independently identify the complete joint set, including finiteness.
-- This addresses the exponent in the background result only. The main
-- distinct distances theorem is a different statement.
noncomputable def axis (i : Fin 3) : Vec 3 := Pi.single i 1

theorem axis_ne (i : Fin 3) : axis i ≠ 0 := by
  intro h
  have e := congrFun h i
  simp [axis] at e

noncomputable def origin3 (i : Fin 3) (a b : ℝ) : Vec 3 :=
  fun j => if j = i+1 then a else b

noncomputable def axisLine (i : Fin 3) (a b : ℝ) : GeoLine 3 :=
  ⟨AffineSubspace.mk' (origin3 i a b) (ℝ ∙ axis i),
    by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton (axis_ne _)⟩

theorem axis_dir (i : Fin 3) (a b : ℝ) : (axisLine i a b).val.direction = ℝ ∙ axis i :=
  AffineSubspace.direction_mk' _ _

theorem axis_mem (i : Fin 3) (a b : ℝ) (x : Vec 3) :
    x ∈ (axisLine i a b).val ↔ ∀ j, j ≠ i → x j = origin3 i a b j := by
  change x ∈ AffineSubspace.mk' (origin3 i a b) (ℝ ∙ axis i) ↔ _
  rw [AffineSubspace.mem_mk',Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,h⟩ j hj
    have l := congrFun h j
    simp [axis,Pi.single_apply,hj] at l
    exact (sub_eq_zero.mp l.symm)
  intro h
  refine ⟨x i - origin3 i a b i,?_⟩
  funext j
  by_cases e : j = i
  · simp [e,axis]
  simp [axis,Pi.single_apply,e,h j e]

noncomputable def lattice3 (m : ℕ) : Finset (GeoLine 3) :=
  Finset.univ.image fun z : Fin 3 × Fin m × Fin m =>
    axisLine z.1 z.2.1.val z.2.2.val

noncomputable def latticePt {m : ℕ} (u : Fin 3 → Fin m) : Vec 3 :=
  fun i => ((u i).val:ℝ)

theorem on_lattice {m : ℕ} (u : Fin 3 → Fin m) : latticePt u ∈ jointSet (lattice3 m) := by
  let L := fun i : Fin 3 => axisLine i (latticePt u (i+1)) (latticePt u (i+2))
  refine ⟨L,?_,?_,axis,?_,?_⟩
  · intro i
    exact Finset.mem_image.mpr ⟨(i,u (i+1),u (i+2)),Finset.mem_univ _,rfl⟩
  · intro i
    apply (axis_mem _ _ _ _).mpr
    intro j hj
    have indices : ∀ i j : Fin 3, j ≠ i → j = i+1 ∨ j = i+2 := by decide
    unfold origin3
    split_ifs with e
    · rw [e]
    rw [(indices i j hj).resolve_left e]
  · intro i
    unfold L
    rw [axis_dir]; exact Submodule.mem_span_singleton_self _
  have eq : axis = ⇑(Pi.basisFun ℝ (Fin 3)) := by
    funext i
    simp [Pi.basisFun_apply,axis]
  rw [eq]
  exact (Pi.basisFun ℝ (Fin 3)).linearIndependent

theorem sees_coord {v : Fin 3 → Vec 3} (h : LinearIndependent ℝ v) (i : Fin 3) :
    ∃ j, v j i ≠ 0 := by
  by_contra! bad
  let f : Vec 3 →ₗ[ℝ] ℝ := LinearMap.proj i
  have sub : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact bad j
  have eq := h.span_eq_top_of_card_eq_finrank (by simp [Vec])
  rw [eq] at sub
  have z : axis i ∈ LinearMap.ker f := sub (Submodule.mem_top)
  change axis i i = 0 at z
  simp [axis] at z

theorem all_lattice (m : ℕ) : jointSet (lattice3 m) = Set.range (@latticePt m) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨L,mem,pt,v,dir,lin⟩ := hx
    have each (i : Fin 3) : ∃ a : Fin m, x i = (a.val:ℝ) := by
      obtain ⟨r,nr⟩ := exists_ne i
      obtain ⟨j,hj⟩ := sees_coord lin r
      obtain ⟨⟨k,a,b⟩,_,e⟩ := Finset.mem_image.mp (mem j)
      change axisLine k a.val b.val = L j at e
      have dv := dir j
      rw [← e,axis_dir] at dv
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp dv
      have kr : r = k := by
        by_contra ne
        exact hj (by rw [← hc]; simp [axis,Pi.single_apply,ne])
      have q := pt j
      rw [← e] at q
      have ni : i ≠ k := kr ▸ nr.symm
      have val := (axis_mem _ _ _ _).mp q i ni
      unfold origin3 at val
      split_ifs at val
      · exact ⟨a,val⟩
      exact ⟨b,val⟩
    choose w hw using each
    exact ⟨w,funext fun i => (hw i).symm⟩
  rintro _ ⟨u,rfl⟩
  exact on_lattice u

theorem joint_count (m : ℕ) : (jointSet (lattice3 m)).ncard = m^3 := by
  have inj : Function.Injective (@latticePt m) := by
    intro u v h
    funext i
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (congrFun h i))
  rw [all_lattice,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  simp [Fintype.card_fun]

theorem refute_claim_4 : ¬ Audit.A4251.claim_4 := by
  intro h
  obtain ⟨C,pos,bound⟩ := h 3 (by decide)
  obtain ⟨m,hm⟩ := exists_nat_gt (C^3*3^4)
  have mp : (0:ℝ) < m := lt_trans (by positivity) hm
  have le : (lattice3 m).card ≤ 3*m^2 := by
    apply Finset.card_image_le.trans
    simp [pow_two]
  have r : ((lattice3 m).card:ℝ) ≤ 3*(m:ℝ)^2 := by exact_mod_cast le
  have e := bound (lattice3 m)
  rw [joint_count,Nat.cast_pow] at e
  norm_num at e
  have c := pow_le_pow_left₀ (show 0 ≤ (m:ℝ)^3 by positivity) e 3
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at c
  norm_num at c
  have sq := pow_le_pow_left₀ (by positivity) r 4
  have l := c.trans (mul_le_mul_of_nonneg_left sq (by positivity))
  have t := mul_lt_mul_of_pos_right hm (show 0 < (m:ℝ)^8 by positivity)
  linarith

end Sub.S7628
