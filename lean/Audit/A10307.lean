import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10307

open Finset Polynomial Filter
open scoped Classical Pointwise
variable {m n k : ℕ}

-- Integer-valued on all of ℤ, not just integer-coefficient polynomials.
-- Values at 0,...,degree determine rational coefficients by interpolation.
structure IP where
  p : Polynomial ℚ
  u : ℤ → ℤ
  zero : p.eval 0=0
  spec : ∀ i : ℤ, p.eval (i:ℚ)=(u i:ℚ)

-- Theorem 2.3. The printed witness belongs to the integers.
-- [REPAIR] SAFE_GENERALIZATION: l and k may also be zero. This includes all positive dimensions and family sizes.
-- [REPAIR] SAFE_GENERALIZATION: the proof supplies a positive integer step (L107), strengthening the printed existence and precluding a zero shift.
def claim_1 : Prop := ∀ l k r : ℕ,
  ∀ (f : (Fin l → ℤ) → Fin r) (P : Fin k → IP) (v : Fin k → Fin l → ℤ),
  ∃ (n : ℤ) (u : Fin l → ℤ) (c : Fin r), 0 < n ∧
    ∀ i, f (u + (P i).u n • v i) = c

-- Definition 2.1. Rat uses a reduced numerator and a positive denominator.
def small (m : ℕ) (q : ℚ) := max q.num.natAbs q.den ≤ m

-- Theorem 2.4. The same n and u work simultaneously for every coefficient tuple.
-- [REPAIR] SAFE_GENERALIZATION: l and k may also be zero, covering all positive dimensions and family sizes.
-- [REPAIR] SAFE_GENERALIZATION: m ranges over all natural cutoffs including zero. Heights are integral, so flooring a real cutoff gives the same set.
-- [REPAIR] SAFE_GENERALIZATION: the integer step can be taken positive, hence nonzero for the division at L289 in accordance with L107.
def claim_2 : Prop := ∀ l k r m : ℕ,
  ∀ (f : (Fin l → ℚ) → Fin r) (P : Fin k → IP) (v : Fin k → Fin l → ℚ),
  ∃ (n : ℤ) (u : Fin l → ℚ) (c : Fin r), 0 < n ∧
    ∀ a : Fin k → ℚ, (∀ i, small m (a i)) →
      f (u + ∑ i, (a i * (P i).u n) • v i) = c

-- Polynomial recurrence. The rank counts distinct nonzero leading terms at each degree.
-- Subtracting a path of least degree from translated paths decreases this rank.
abbrev Vec (J : Type) := J → ℚ
structure Path (J : Type) where
  p : J → Polynomial ℚ
  zero : ∀ i, (p i).eval 0=0
abbrev Paths (J : Type) := Finset (Path J)
variable {J : Type} [Fintype J] {P : Paths J} {c h : Path J}
noncomputable def val (c : Path J) (x : ℕ) : Vec J := fun i => (c.p i).eval (x:ℚ)
noncomputable def deg (c : Path J) := univ.sup fun i => (c.p i).natDegree
noncomputable def lead (c : Path J) : Vec J := fun i => (c.p i).coeff (deg c)
noncomputable def tags (P : Paths J) (e : ℕ) :=
  (P.filter fun c => deg c=e).image lead
noncomputable def rank (P : Paths J) : Colex (ℕ →₀ ℕ) :=
  toColex (Finsupp.onFinset (P.image deg) (fun i => (tags P i).card) (by
    intro i h
    obtain ⟨_,t⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨c,w,_⟩ := mem_image.mp t
    exact mem_image.mpr ⟨c,(mem_filter.mp w).1,(mem_filter.mp w).2⟩))

noncomputable def step (c h : Path J) (t : ℕ) : Path J where
  p i := (c.p i).comp (X+C (t:ℚ))-C (val c t i)-h.p i
  zero i := by simp [val,h.zero]
noncomputable def shrink (P : Paths J) (h : Path J) (m : ℕ) :=
  ((P ×ˢ Iic m).image (fun w => step w.1 h w.2)).filter fun q => 0 < deg q
omit [Fintype J] in
theorem stepVal (t y : ℕ) : val (step c h t) y=val c (y+t)-val c t-val h y := by
  ext i
  simp only [val,step,eval_sub,eval_comp,eval_add,eval_X,eval_C,Nat.cast_add,Pi.sub_apply]

theorem leDeg (c : Path J) (i : J) : (c.p i).natDegree ≤ deg c :=
  le_sup (f:=fun j => (c.p j).natDegree) (mem_univ i)

theorem leadNZ (p : 0 < deg c) : lead c ≠ 0 := by
  have s : ∃ i, (c.p i).natDegree=deg c := by
    by_contra! no
    have h : deg c ≤ deg c-1 :=
      Finset.sup_le fun i _ => by have u := leDeg c i;have := no i;omega
    omega
  obtain ⟨i,e⟩ := s
  intro z
  have h : (c.p i).coeff (deg c)=0 := congrFun z i
  rw [←e,coeff_natDegree,leadingCoeff_eq_zero] at h
  rw [h,natDegree_zero] at e
  omega

theorem shiftBound (c h : Path J) (t) : deg (step c h t) ≤ max (deg c) (deg h) := by
  apply Finset.sup_le
  intro i _
  unfold step
  apply (natDegree_sub_le _ _).trans (max_le_max _ (leDeg h i))
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_comp,natDegree_X_add_C,natDegree_C,mul_one,max_eq_left (Nat.zero_le _)]
  exact leDeg c i

theorem initial {c : Path J} {e : ℕ} (v : deg c ≤ e) (t : ℕ) (i : J) :
    ((c.p i).comp (X+C (t:ℚ))).coeff e=(c.p i).coeff e := by
  have a : ((c.p i).comp (X+C (t:ℚ))).natDegree=(c.p i).natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  rcases ((leDeg c i).trans v).eq_or_lt with h|h
  · rw [←h,coeff_natDegree,←a,coeff_natDegree,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),
      leadingCoeff_X_add_C,one_pow,mul_one]
  rw [coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt (a.trans_lt h)]

theorem highCoeff (q : deg h < deg c) (t : ℕ) (i : J) :
    ((step c h t).p i).coeff (deg c)=lead c i := by
  simp only [step,coeff_sub]
  rw [initial le_rfl,coeff_eq_zero_of_natDegree_lt
    (by rw [natDegree_C];omega : (C (val c t i)).natDegree < deg c),
    coeff_eq_zero_of_natDegree_lt ((leDeg h i).trans_lt q),sub_zero,sub_zero]
  rfl

theorem stepHigh (q : deg h < deg c) (t : ℕ) :
    deg (step c h t)=deg c ∧ lead (step c h t)=lead c := by
  have d : deg (step c h t)=deg c := by
    apply le_antisymm ((shiftBound c h t).trans (max_le le_rfl q.le))
    by_contra! e
    apply leadNZ (Nat.zero_le _ |>.trans_lt q)
    funext i
    rw [←highCoeff q t i,coeff_eq_zero_of_natDegree_lt ((leDeg _ i).trans_lt e)]
    rfl
  exact ⟨d,funext fun i => by unfold lead;rw [d];exact highCoeff q t i⟩

theorem stepSame {t} (e : deg c=deg h) (p : 0 < deg h) (b : deg (step c h t)=deg h) :
    lead (step c h t)=lead c-lead h := by
  funext i
  rw [lead,b]
  simp only [step,coeff_sub]
  rw [initial e.le,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C];exact p :
    (C (val c t i)).natDegree < deg h),sub_zero]
  simp only [lead,e,Pi.sub_apply]

theorem tagsHigher {i} (d : deg h < i) (m : ℕ) :
    tags (shrink P h m) i=tags P i := by
  ext b
  constructor
  · intro m
    obtain ⟨u,e,rfl⟩ := mem_image.mp m
    obtain ⟨w,s⟩ := mem_filter.mp e
    obtain ⟨⟨c,j⟩,v,rfl⟩ := mem_image.mp (mem_filter.mp w).1
    change deg (step c h j)=i at s
    have p := shiftBound c h j
    have a := stepHigh (h:=h) (c:=c) (by omega) j
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨(mem_product.mp v).1,a.1.symm.trans s⟩,a.2.symm⟩
  intro l
  obtain ⟨c,v,rfl⟩ := mem_image.mp l
  obtain ⟨w,e⟩ := mem_filter.mp v
  have a := stepHigh (h:=h) (c:=c) (by omega) 0
  have q := a.1.trans e
  exact mem_image.mpr ⟨step c h 0,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_image.mpr ⟨(c,0),mem_product.mpr ⟨w,mem_Iic.mpr (Nat.zero_le m)⟩,rfl⟩,by omega⟩,q⟩,a.2⟩

theorem rankDrop (m : ℕ) (w : h ∈ P) (p : 0 < deg h)
    (low : ∀ c ∈ P, deg h ≤ deg c) : rank (shrink P h m) < rank P := by
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨deg h,fun i d => congrArg Finset.card (tagsHigher (P:=P) d m),?_⟩
  let D := tags P (deg h)
  have s : tags (shrink P h m) (deg h) ⊆
      (D.erase (lead h)).image (fun b => b-lead h) := by
    intro b m
    obtain ⟨u,e,rfl⟩ := mem_image.mp m
    obtain ⟨w,s⟩ := mem_filter.mp e
    obtain ⟨⟨c,j⟩,v,rfl⟩ := mem_image.mp (mem_filter.mp w).1
    change deg (step c h j)=deg h at s
    have x := (mem_product.mp v).1
    have z : deg c=deg h := by
      apply le_antisymm _ (low _ x)
      by_contra! y
      exact y.ne (s.symm.trans (stepHigh y j).1)
    have a := stepSame z p s
    refine mem_image.mpr ⟨lead c,mem_erase.mpr ⟨?_,
      mem_image.mpr ⟨c,mem_filter.mpr ⟨x,z⟩,rfl⟩⟩,a.symm⟩
    intro y
    rw [y,sub_self] at a
    exact leadNZ (s.symm ▸ p) a
  have e : lead h ∈ D := mem_image.mpr ⟨h,mem_filter.mpr ⟨w,rfl⟩,rfl⟩
  exact ((card_le_card s).trans card_image_le).trans_lt (card_lt_card (erase_ssubset e))

theorem freeze {A K : Type} [Finite K] (p : Ultrafilter A) (f : A → K) :
    ∃ c, ∀ᶠ i in (p:Filter A), f i=c := by
  have h : (⋃ c ∈ (Set.univ : Set K), {i | f i=c}) ∈ p := by
    exact mem_of_superset univ_mem fun i _ => Set.mem_iUnion₂.mpr ⟨f i,Set.mem_univ _,rfl⟩
  obtain ⟨c,_,t⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp h
  exact ⟨c,t⟩

theorem flat {p : Path J} (a : deg p=0) (x : ℕ) : val p x=0 := by
  funext i
  have e := p.zero i
  have t := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((leDeg p i).trans_eq a))
  unfold val
  rw [t,eval_C]
  rw [t,eval_C] at e
  exact e

def recurrent (P : Paths J) := ∀ k, ∀ f : Vec J → Fin k,
  ∃ (z : Vec J) (y : ℕ), 0 < y ∧ ∀ p ∈ P, f (z+val p y)=f z
def avoids (P : Paths J) (f : Vec J → Fin k) := ∀ z y, 0 < y →
  ¬∀ p ∈ P, f (z+val p y)=f z
def focus (P : Paths J) (f : Vec J → Fin k) (r : ℕ) :=
  ∃ (x : Vec J) (m : Fin r → ℕ) (c : Fin r → Fin k), Function.Injective c ∧
    ∀ i, 0 < m i ∧ ∀ p ∈ P, f (x+val p (m i))=c i

theorem shifted {f : Vec J → Fin k} (u : avoids P f)
    (b : ∀ t : ℕ, recurrent (shrink P h t)) :
    ∃ g : Vec J → Fin k, avoids P g ∧ ∀ (S : Finset (Vec J)) (M : ℕ),
      ∃ (x : Vec J) (y : ℕ), 0 < y ∧
        ∀ p ∈ P, ∀ t ≤ M, ∀ z ∈ S, f (x+z+val (step p h t) y)=g z := by
  let D := Finset (Vec J) × ℕ
  let E := fun i : D => Fintype.equivFin (↥i.1 → Fin k)
  choose x y p w using fun i : D => b i.2 _ (fun z => E i fun j => f (z+j.val))
  obtain ⟨μ,n⟩ := Ultrafilter.exists_le (atTop : Filter D)
  choose g r using fun z => freeze μ fun i => f (x i+z)
  refine ⟨g,?_,?_⟩
  · intro z t m d
    have c : ∀ᶠ i in (μ:Filter D), ∀ v ∈ P, f (x i+(z+val v t))=g (z+val v t) :=
      (eventually_all_finset _).mpr fun _ _ => r _
    obtain ⟨i,l,e⟩ := (c.and (r z)).exists
    exact u _ t m fun v q => by rw [add_assoc,l v q,d v q,e]
  intro S M
  have c : ∀ᶠ i in (μ:Filter D), ∀ v ∈ S, f (x i+v)=g v :=
    (eventually_all_finset _).mpr fun _ _ => r _
  obtain ⟨i,l,e⟩ := (c.and ((eventually_ge_atTop (S,M)).filter_mono n)).exists
  refine ⟨x i,y i,p _,?_⟩
  intro v s t d z j
  rcases (deg (step v h t)).eq_zero_or_pos with z0|z1
  · rw [flat z0,add_zero,l _ j]
  have q : step v h t ∈ shrink P h i.2 :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(v,t),mem_product.mpr ⟨s,mem_Iic.mpr (d.trans e.2)⟩,rfl⟩,z1⟩
  rw [←l _ j,add_right_comm]
  exact congrFun ((E i).injective (w _ _ q)) ⟨z,e.1 j⟩

theorem focusing (b : ∀ t : ℕ, recurrent (shrink P h t)) (r : ℕ)
    (f : Vec J → Fin k) (a : avoids P f) : focus P f r := by
  induction r generalizing f with
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨g,q,s⟩ := shifted a b
    obtain ⟨z,m,c,inj,t⟩ := ih g q
    have avoid (i) : g z ≠ c i := fun w => q z (m i) (t i).1
      fun p v => ((t i).2 p v).trans w.symm
    let S := insert z (((univ : Finset (Fin r)) ×ˢ P).image fun u => z+val u.2 (m u.1))
    obtain ⟨x,y,pos,u⟩ := s S (univ.sup m)
    refine ⟨x+z-val h y,Fin.cons y (fun i => y+m i),Fin.cons (g z) c,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · exact fun l => False.elim (avoid _ l)
      · exact fun l => False.elim (avoid _ l.symm)
      exact fun l => congrArg Fin.succ (inj l)
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨pos,fun p l => ?_⟩
      have e := u p l 0 (Nat.zero_le _) z (mem_insert_self _ _)
      change f (x+z-val h y+val p y)=g z
      rw [←e,stepVal,show val p 0=0 by funext j;simp [val,p.zero],add_zero]
      congr 1
      abel
    | succ i =>
      refine ⟨Nat.add_pos_left pos _,fun p l => ?_⟩
      have r : z+val p (m i) ∈ S := mem_insert_of_mem (mem_image.mpr
        ⟨(i,p),mem_product.mpr ⟨mem_univ _,l⟩,rfl⟩)
      have e := u p l (m i) (le_sup (mem_univ _)) _ r
      refine Eq.trans ?_ (e.trans ((t i).2 p l))
      change f (x+z-val h y+val p (y+m i))=_
      rw [stepVal]
      congr 1
      abel

theorem pet (P : Paths J) (hp : ∀ p ∈ P, 0 < deg p) : recurrent P := by
  let lt : Paths J → Paths J → Prop := fun u v => rank u < rank v
  have w : WellFounded lt := InvImage.wf (fun s : Paths J => rank s) wellFounded_lt
  induction P using w.induction with
  | h P ih =>
    intro k f
    rcases P.eq_empty_or_nonempty with s|s
    · exact ⟨0,1,one_pos,by simp [s]⟩
    obtain ⟨h,v,l⟩ := exists_min_image P deg s
    have b (t : ℕ) : recurrent (shrink P h t) :=
      ih (shrink P h t) (rankDrop (P:=P) (h:=h) t v (hp h v) l) (fun _ g => (mem_filter.mp g).2)
    by_contra no
    have a : avoids P f := fun z y p r => no ⟨z,y,p,r⟩
    obtain ⟨_,_,c,w,_⟩ := focusing b (k+1) f a
    have e := Fintype.card_le_of_injective c w
    simp at e

theorem recur {K : Type} [Finite K] (f : Vec J → K) (P : Paths J) :
    ∃ (x : Vec J) (y : ℕ), 0 < y ∧ ∀ p ∈ P, f (x+val p y)=f x := by
  let := Fintype.ofFinite K
  let E := Fintype.equivFin K
  obtain ⟨x,y,w,b⟩ := pet (P.filter fun p => 0 < deg p)
    (fun _ h => (mem_filter.mp h).2) _ (E ∘ f)
  refine ⟨x,y,w,fun p h => ?_⟩
  rcases (deg p).eq_zero_or_pos with a|a
  · rw [flat a,add_zero]
  exact E.injective (b _ (mem_filter.mpr ⟨h,a⟩))

noncomputable def bounds (m : ℕ) : Finset ℚ :=
  insert 0 (((Icc (-(m:ℤ)) m) ×ˢ (Icc 1 m)).image (fun z => (z.1:ℚ)/z.2))
theorem bounded {q : ℚ} (p : small m q) : q ∈ bounds m := by
  have h := q.den_pos
  unfold small at p
  exact mem_insert_of_mem (mem_image.mpr ⟨(q.num,q.den),mem_product.mpr
    ⟨mem_Icc.mpr (by dsimp;omega),mem_Icc.mpr (by dsimp;omega)⟩,Rat.num_div_den q⟩)

noncomputable def parallelP (v : Vec J) (P : IP) : Path J where
  p j := P.p*C (v j)
  zero j := by rw [eval_mul,P.zero,zero_mul]

omit [Fintype J] in
theorem castVal (v : Vec J) (P : IP) (n : ℕ) :
    val (parallelP v P) n=(P.u n:ℚ) • v := by
  ext j
  have h := P.spec n
  push_cast at h
  simp [val,parallelP,h]

theorem prove_claim_1 : claim_1 := by
  intro l k r f P v
  -- Lift the coloring by flooring each coordinate. Every shift is integral.
  let F (u : Vec (Fin l)) := f (fun j => ⌊u j⌋)
  let w i := parallelP (fun j => (v i j:ℚ)) (P i)
  obtain ⟨x,n,p,h⟩ := recur F (univ.image w)
  refine ⟨n,fun j => ⌊x j⌋,F x,by positivity,fun i => ?_⟩
  have u := h (w i) (mem_image_of_mem _ (mem_univ _))
  rw [←u]
  apply congrArg f
  funext j
  dsimp [w]
  rw [castVal]
  simp only [Pi.smul_apply,smul_eq_mul,←Int.cast_mul,Int.floor_add_intCast]

noncomputable def jointP {I : Type} [Fintype I] (P : I → IP) (v : I → Vec J) (a : I → ℚ) :
    Path J where
  p j := ∑ i, (P i).p*C (a i*v i j)
  zero j := by simp [eval_finsetSum,IP.zero]

theorem prove_claim_2 : claim_2 := by
  intro l k r m f P v
  -- Take one vector polynomial for each tuple in a finite cover of the allowed coefficients.
  let G := Fintype.piFinset (fun _ : Fin k => bounds m)
  obtain ⟨x,n,p,h⟩ := recur f (G.image (jointP P v))
  refine ⟨n,x,f x,by positivity,fun a q => ?_⟩
  have t : a ∈ G := Fintype.mem_piFinset.mpr fun i => bounded (q i)
  have u := h _ (mem_image_of_mem _ t)
  rw [←u]
  apply congrArg f
  apply congrArg (x+·)
  funext j
  rw [Finset.sum_apply]
  simp only [val,jointP,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  have e := (P i).spec n
  push_cast at e
  simp only [eval_mul,eval_C,e,Pi.smul_apply,smul_eq_mul]
  ring

end Audit.A10307
