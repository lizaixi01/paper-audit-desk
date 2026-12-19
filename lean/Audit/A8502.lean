import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8502

open Finset Polynomial Filter
open scoped Classical Pointwise
variable {m n k : ℕ}
abbrev Col (k : ℕ) := ℚ → Fin k
def claim_1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 0 < k → ∀ f : Col k,
  ∃ (x : Fin n → ℚ) (c : Fin k), (∀ i, x i ≠ 0) ∧
    ∀ S : Finset (Fin n), S.Nonempty → f (∑ i ∈ S, x i)=c ∧ f (∏ i ∈ S, x i)=c

def small (m : ℕ) (q : ℚ) := max q.num.natAbs q.den ≤ m
structure IP where
  p : Polynomial ℚ
  u : ℤ → ℤ
  zero : p.eval 0=0
  spec : ∀ i : ℤ, p.eval (i:ℚ)=(u i:ℚ)

def claim_2 : Prop := ∀ l k r : ℕ, 0 < l → 0 < k → 0 < r →
  ∀ (f : (Fin l → ℤ) → Fin r) (P : Fin k → IP) (v : Fin k → Fin l → ℤ),
  ∃ (n : ℤ) (u : Fin l → ℤ) (c : Fin r), n ≠ 0 ∧
    ∀ i, f (u+(P i).u n • v i)=c

def claim_3 : Prop := ∀ l k r m : ℕ, 0 < l → 0 < k → 0 < r →
  ∀ (f : (Fin l → ℚ) → Fin r) (P : Fin k → IP) (v : Fin k → Fin l → ℚ),
  ∃ (n : ℤ) (u : Fin l → ℚ) (c : Fin r), n ≠ 0 ∧
    ∀ a : Fin k → ℚ, (∀ i, small m (a i)) →
      f (u+∑ i, (a i*(P i).u n) • v i)=c

-- The leading coefficient is nonzero. All other coefficients are
-- expressed relative to it as in Definition 2.2.
def same3 (f : Col k) (m : ℕ) (a b c : ℚ) :=
  ∀ z : ℚ, z ≠ 0 → small m z →
    (∀ u v w, small m u → small m v → small m w →
      f (z*(a+u*b+v*c+w*(b*c)))=f (z*a)) ∧
    (∀ u, small m u → f (z*(a*c+u*b))=f (z*(a*c))) ∧
    (∀ u, small m u → f (z*(b+u*c))=f (z*b))
def claim_4 : Prop := ∀ k m : ℕ, 0 < k → ∀ f : Col k,
    ∃ a b c : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ same3 f m a b c

abbrev Block := Finset ℕ
abbrev Seq := ℕ → ℚ
def after (S T : Block) := S.Nonempty ∧ ∀ i ∈ T, ∀ j ∈ S, i < j
noncomputable def between (i : ℕ) (T : Block) := (range i).powerset.filter fun S => after S T
def monoProd (x : Seq) (S : Block) := ∏ i ∈ S, x i
def extracted (f : Col k) (m : ℕ) (x : Seq) (i : ℕ) :=
  ∀ T ⊆ range i, ∀ z : ℚ, z ≠ 0 → small m z →
    ∀ p : Block → ℚ, (∀ S ∈ between i T, small m (p S)) →
      f (z*(x i*monoProd x T+∑ S ∈ between i T, p S*monoProd x S))=f (z*(x i*monoProd x T))
def claim_5 : Prop := ∀ k m n : ℕ, 0 < k → 2 ≤ n → ∀ f : Col k,
  ∃ x : Seq, ∀ i < n, x i ≠ 0 ∧ extracted f m x i

def claim_6 : Prop := ∀ k : ℕ, 0 < k →
  (∀ f : ℕ → Fin k, ∃ d x : ℕ, 0 < d ∧ 0 < x ∧ f (d*x)=f (d*x+d^2)) ∧
  (∀ f : Col k, ∃ d x : ℚ, d ≠ 0 ∧ x ≠ 0 ∧ f (d*x)=f (d*x+d^2))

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

theorem prove_claim_2 : claim_2 := by
  intro l k r _ _ _ f P v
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

theorem prove_claim_3 : claim_3 := by
  intro l k r m _ _ _ f P v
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

theorem monoSquare (f : ℤ → Fin k) :
    ∃ (z : ℤ) (n : ℕ), 0 < n ∧ f (z+n^2)=f z := by
  let a : Path Unit := ⟨fun _ => X^2,by intro;simp⟩
  obtain ⟨z,n,p,h⟩ := recur (fun v : Vec Unit => f ⌊v ()⌋) {a}
  refine ⟨⌊z ()⌋,n,p,?_⟩
  have q := h a (mem_singleton_self _)
  have e : val a n ()=(((n:ℤ)^2:ℤ):ℚ) := by simp [a,val]
  simpa only [Pi.add_apply,e,Int.floor_add_intCast] using q

theorem scaledSquare (f : ℕ → Fin k) :
    ∃ d x : ℕ, 0 < d ∧ 0 < x ∧ f (d*x)=f (d*x+d^2) := by
  let F (z : ℤ) (m : ℕ) := f (m.factorial^2 * (z+m).toNat)
  obtain ⟨μ,u⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  choose g t using fun z => freeze μ (F z)
  obtain ⟨z,n,p,h⟩ := monoSquare g
  obtain ⟨m,e,b,l⟩ := ((t z).and ((t (z+n^2)).and
    ((eventually_ge_atTop (n+z.natAbs+1)).filter_mono u))).exists
  obtain ⟨c,d⟩ := Nat.dvd_factorial p (by omega : n ≤ m)
  have q := Nat.factorial_pos m
  have w : 0 < c := Nat.pos_of_ne_zero (by intro h;simp [h] at d;omega)
  have z0 : 0 < (z+m).toNat := by omega
  refine ⟨m.factorial*n,c*(z+m).toNat,by positivity,by positivity,?_⟩
  have a := e.trans (h.symm.trans b.symm)
  unfold F at a
  have r : (z+(n:ℤ)^2+m).toNat=(z+m).toNat+n^2 := by
    rw [add_right_comm,←Nat.cast_pow]
    omega
  rw [r,d] at a
  rw [d]
  convert a using 2 <;> ring

theorem prove_claim_6 : claim_6 := by
  intro k _
  refine ⟨scaledSquare,fun f => ?_⟩
  obtain ⟨d,x,p,q,h⟩ := scaledSquare fun z => f z
  exact ⟨d,x,by positivity,by positivity,by simpa using h⟩

noncomputable def slots (n : ℕ) :=
  ((range n).powerset ×ˢ (range n).powerset).filter fun u => after u.2 u.1
abbrev Slot (n : ℕ) := ↥(slots n)
def wt (S : Block) := ∑ j ∈ S, 2^j
def gap (s : Slot n) := wt s.val.2-wt s.val.1
theorem gapPos (s : Slot n) : wt s.val.1 < wt s.val.2 := by
  obtain ⟨_,a,b⟩ := mem_filter.mp s.property
  obtain ⟨j,h⟩ := a
  have u (n) : wt (range n)+1=2^n := by
    induction n with
    | zero => simp [wt]
    | succ n ih =>
      rw [wt,sum_range_succ,pow_succ]
      unfold wt at ih
      omega
  have e : s.val.1 ⊆ range j := fun i v => mem_range.mpr (b i v j h)
  apply lt_of_le_of_lt (sum_le_sum_of_subset e)
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun j => (2:ℕ)^j) (fun _ _ => Nat.zero_le _) h)
  exact (Nat.lt_succ_self _).trans_eq (u j)

def ratio (x : Seq) (u : Slot n) := monoProd x u.val.2 / monoProd x u.val.1
noncomputable def move (x : Seq) (q : Vec (Slot n)) := ∑ u, q u * ratio x u
def scale (x : Seq) (d : ℚ) : Seq := fun i => x i*d^(2^i)
theorem scaleMono (x : Seq) (d : ℚ) (S : Block) :
    monoProd (scale x d) S=monoProd x S*d^wt S := by
  simp [monoProd,scale,prod_mul_distrib,prod_pow_eq_pow_sum,wt]

theorem scaleRatio (x : Seq) {d : ℚ} (p : d ≠ 0) (u : Slot n) :
    ratio (scale x d) u=d^gap u*ratio x u := by
  unfold ratio
  rw [scaleMono,scaleMono,show wt u.val.2=gap u+wt u.val.1 by unfold gap;have := gapPos u;omega,
    pow_add]
  by_cases m : monoProd x u.val.1=0
  · simp [m]
  field_simp

theorem moveScale (x : Seq) {d : ℚ} (p : d ≠ 0) (q : Vec (Slot n)) :
    move (scale x d) q=move x (fun i => d^gap i*q i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [scaleRatio x p]
  ring

abbrev Test := Finset ℚ
noncomputable def box (n : ℕ) (B : Test) := Fintype.piFinset fun _ : Slot n => B
def locks (f : Col k) (n : ℕ) (B : Test) (x : Seq) (z : ℚ) (T : Block) :=
  ∀ a ∈ B, ∀ p ∈ box n B, f (a*monoProd x T*(z+move x p))=f (a*monoProd x T*z)
def ready (f : Col k) (n : ℕ) (B : Test) (x : Seq) :=
  ∀ i ∈ range n, x i ≠ 0 ∧ ∀ T ∈ (range i).powerset, locks f i B x (x i) T
def stage (f : Col k) (n : ℕ) (D : Finset Block) (B : Test) (x : Seq) (z : ℚ) :=
  ready f n B x ∧ (∀ p ∈ box n B, z+move x p ≠ 0) ∧ ∀ T ∈ D, locks f n B x z T
variable {f : Col k} {D : Finset Block} {B : Test}

theorem avail (a : ℚ) : ∀ᶠ E : Test in atTop, a ∈ E := by
  filter_upwards [eventually_ge_atTop ({a} : Test)] with E h
  exact h (mem_singleton_self _)
theorem availVec (p : Vec (Slot n)) : ∀ᶠ E : Test in atTop, p ∈ box n E := by
  simp only [box,Fintype.mem_piFinset]
  exact eventually_all.mpr fun _ => avail _

theorem moveMul (x : Seq) (p : Vec (Slot n)) (a : ℚ) :
    move x (fun t => a*p t)=a*move x p := by
  simp only [move,mul_sum,mul_assoc]

theorem preserve (X : Test → Seq) (h : ∀ E, ready f n E (X E)) (d : ℚ) (p : d ≠ 0)
    (B : Test) : ∀ᶠ E : Test in atTop, ready f n B (scale (X E) d) := by
  unfold ready
  apply (eventually_all_finset _).mpr
  intro i w
  refine Eventually.and (Eventually.of_forall fun E => mul_ne_zero ((h E i w).1) (pow_ne_zero _ p)) ?_
  apply (eventually_all_finset _).mpr
  intro T u
  unfold locks
  apply (eventually_all_finset _).mpr
  intro a _
  apply (eventually_all_finset _).mpr
  intro q _
  let y := d^(2^i)
  have z : y ≠ 0 := pow_ne_zero _ p
  let r := fun t => d^gap t*q t
  filter_upwards [avail (a*d^wt T*y),availVec (fun t => y⁻¹*r t)] with E c b
  have e := (h E i w).2 T u _ c _ b
  rw [moveMul] at e
  rw [scaleMono,moveScale _ p]
  change f (a*_* (X E i*y+move (X E) r))=f (a*_* (X E i*y))
  convert e using 2 <;> field_simp

def trans (T : Block) (d : ℚ) (u q : Vec (Slot n)) : Vec (Slot n) :=
  fun i => u i+d^(wt T+gap i)*q i
noncomputable def newZ (x : Seq) (z : ℚ) (u : Vec (Slot n)) (T : Block) (d : ℚ) :=
  (z+move x u)/d^wt T

theorem shiftMove (T : Block) {d : ℚ} (p : d ≠ 0) (u q : Vec (Slot n)) (x : Seq) (z : ℚ) :
    newZ x z u T d+move (scale x d) q=(z+move x (trans T d u q))/d^wt T := by
  have b : move x (trans T d u q)=move x u+d^wt T*move (scale x d) q := by
    rw [moveScale _ p]
    simp only [move,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold trans
    rw [pow_add];ring
  rw [b,newZ]
  field_simp
  exact add_assoc _ _ _

theorem keep (X : Test → Seq) (Z : Test → ℚ) (h : ∀ E, stage f n D E (X E) (Z E))
    (T : Block) (B : Test) {d : ℚ} (p : d ≠ 0) (u : Vec (Slot n)) :
    ∀ᶠ E : Test in atTop, stage f n D B (scale (X E) d) (newZ (X E) (Z E) u T d) := by
  apply (preserve X (fun E => (h E).1) d p B).and
  apply Eventually.and
  · apply (eventually_all_finset _).mpr
    intro q _
    filter_upwards [availVec (trans T d u q)] with E a
    rw [shiftMove T p]
    exact div_ne_zero ((h E).2.1 _ a) (pow_ne_zero _ p)
  refine (eventually_all_finset _).mpr fun S c => ?_
  unfold locks
  refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun q _ => ?_
  let b := a*d^wt S/d^wt T
  filter_upwards [avail b,availVec u,availVec (trans T d u q)] with E w l r
  have z := (h E).2.2 S c b w
  rw [shiftMove T p,scaleMono,newZ]
  refine Eq.trans ?_ ((z _ r).trans ((z _ l).symm.trans ?_))
  all_goals apply congrArg f;unfold b;ring

noncomputable def movePath (T : Block) (q : Vec (Slot n)) : Path (Slot n) where
  p i := X^(wt T+gap i)*C (q i)
  zero i := by
    have a : 0 < gap i := Nat.sub_pos_of_lt (gapPos i)
    simp [a.ne']

theorem acquire (T : Block) (n : ℕ) (D : Finset Block)
    (g : ∀ E, ∃ x z, stage f n D E x z) (B : Test) :
    ∃ x z, stage f n (insert T D) B x z := by
  choose x z h using g
  let F (u : Vec (Slot n)) (E : Test) (a : ↥B) :=
    f (a.val*monoProd (x E) T*(z E+move (x E) u))
  obtain ⟨μ,b⟩ := Ultrafilter.exists_le (atTop : Filter Test)
  choose col r using fun u => freeze μ (F u)
  obtain ⟨u,d,p,t⟩ := recur col ((box n B).image <| movePath T)
  have e : ∀ q ∈ box n B, col (trans T d u q)=col u := by
    intro q v
    have a : trans T d u q=u+val (movePath T q) d := by
      funext i
      simp only [trans,movePath,val,Pi.add_apply,eval_mul,eval_pow,eval_X,eval_C]
    rw [a]
    exact t _ (mem_image_of_mem _ v)
  have l : ∀ᶠ E in (μ:Filter Test), ∀ q ∈ box n B, F (trans T d u q) E=F u E := by
    refine (eventually_all_finset _).mpr fun q v => ?_
    filter_upwards [r (trans T d u q),r u] with E y w
    rw [y,w,e q v]
  have w : (d:ℚ) ≠ 0 := by positivity
  obtain ⟨E,c,m,zero,j⟩ := (l.and ((keep x z h T B w u).filter_mono b)).exists
  refine ⟨_,_,m,zero,?_⟩
  intro S a
  rcases mem_insert.mp a with rfl|v
  · intro a y q t
    have e := congrFun (c q t) ⟨a,y⟩
    dsimp only [F] at e
    rw [shiftMove S w,scaleMono,newZ]
    convert e using 2 <;> field_simp
  exact j S v

theorem staged (h : ∀ B, ∃ x, ready f n B x) (D : Finset Block) :
    ∀ E, ∃ x z, stage f n D E x z := by
  induction D using Finset.induction_on with
  | empty =>
    intro E
    obtain ⟨x,d⟩ := h E
    obtain ⟨z,r⟩ := Infinite.exists_notMem_finset ((box n E).image fun q => -move x q)
    refine ⟨x,z,d,fun q t v => r (mem_image.mpr ⟨q,t,?_⟩),by simp⟩
    linarith
  | @insert t D _ ih => exact acquire t n D ih

theorem transferLock {x y : Seq} (h : ∀ i ∈ range n, x i=y i)
    {T : Block} (e : T ⊆ range n) {z : ℚ} (g : locks f n B x z T) : locks f n B y z T := by
  have p (S : Block) (a : S ⊆ range n) : monoProd x S=monoProd y S :=
    prod_congr rfl fun i u => h i (a u)
  have t (q : Vec (Slot n)) : move x q=move y q := by
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨u,w⟩ := mem_product.mp (mem_filter.mp i.property).1
    rw [ratio,ratio,p _ (mem_powerset.mp u),p _ (mem_powerset.mp w)]
  intro a d q u
  rw [←p _ e,←t q]
  exact g _ d _ u

theorem grow (f : Col k) (n : ℕ) : ∀ B, ∃ x, ready f n B x := by
  induction n with
  | zero => exact fun _ => ⟨0,by simp [ready]⟩
  | succ n ih =>
    intro B
    obtain ⟨x,z,w,u,t⟩ := staged ih (range n).powerset (insert 0 B)
    let y := Function.update x n z
    have prev (i) (a : i ∈ range n) : x i=y i :=
      (Function.update_of_ne (mem_range.mp a).ne z x).symm
    refine ⟨y,fun i d => ?_⟩
    have g : i ≤ n := Nat.le_of_lt_succ (mem_range.mp d)
    constructor
    · rcases g.eq_or_lt with rfl|p
      · have z0 := u (fun _ => 0) (Fintype.mem_piFinset.mpr fun _ => mem_insert_self _ _)
        simpa [move,y] using z0
      rw [←prev _ (mem_range.mpr p)]
      exact (w i (mem_range.mpr p)).1
    intro T a
    have z' : locks f i (insert 0 B) x (y i) T := by
      rcases g.eq_or_lt with rfl|p
      · rw [show y i=z by simp [y]]
        exact t T a
      rw [←prev _ (mem_range.mpr p)]
      exact (w i (mem_range.mpr p)).2 T a
    apply transferLock (fun j h => prev j (mem_range.mpr ((mem_range.mp h).trans_le g))) (mem_powerset.mp a)
    intro b j p q
    exact z' b (mem_insert_of_mem j) p (Fintype.mem_piFinset.mpr fun i =>
      mem_insert_of_mem (Fintype.mem_piFinset.mp q i))

theorem extract {x : Seq} (h : ready f n (bounds m) x) {i} (v : i < n) :
    extracted f m x i := by
  intro T t a _ b p u
  let q (s : Slot i) := if s.val.1=T then p s.val.2 else 0
  have inB : q ∈ box i (bounds m) := by
    apply Fintype.mem_piFinset.mpr
    intro s
    obtain ⟨g,l⟩ := mem_filter.mp s.property
    unfold q
    split
    · rename_i w
      exact bounded (u _ (mem_filter.mpr ⟨(mem_product.mp g).2,w ▸ l⟩))
    exact mem_insert_self _ _
  have z : monoProd x T ≠ 0 := prod_ne_zero_iff.mpr fun j w =>
    (h j (mem_range.mpr ((mem_range.mp (t w)).trans v))).1
  have e : monoProd x T*move x q=∑ S ∈ between i T, p S*monoProd x S := by
    unfold move
    rw [mul_sum]
    let W := univ.filter (fun s : Slot i => s.val.1=T)
    rw [←sum_subset (subset_univ W) (by
      intro s _ g
      simp [q,show s.val.1 ≠ T from fun h => g (mem_filter.mpr ⟨mem_univ _,h⟩)])]
    apply sum_bij (fun s _ => s.val.2)
    · intro s w
      obtain ⟨g,l⟩ := mem_filter.mp s.property
      exact mem_filter.mpr ⟨(mem_product.mp g).2,(mem_filter.mp w).2 ▸ l⟩
    · intro s w r b e
      exact Subtype.ext (Prod.ext ((mem_filter.mp w).2.trans (mem_filter.mp b).2.symm) e)
    · intro S w
      obtain ⟨g,d⟩ := mem_filter.mp w
      exact ⟨⟨(T,S),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr t,g⟩,d⟩⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    · intro s w
      have k : s.val.1=T := (mem_filter.mp w).2
      simp only [q,ratio,k,ite_true]
      field_simp
  have l := (h i (mem_range.mpr v)).2 T (mem_powerset.mpr t) a (bounded b) q inB
  rw [mul_assoc,mul_add,e,mul_comm (monoProd x T),mul_assoc,mul_comm (monoProd x T)] at l
  exact l

theorem prove_claim_5 : claim_5 := by
  intro k m n _ _ f
  obtain ⟨x,h⟩ := grow f n (bounds m)
  exact ⟨x,fun i v => ⟨(h i (mem_range.mpr v)).1,extract h v⟩⟩

theorem size1 : between 1 ∅={{0}} := by
  rw [between,show (range 1).powerset=({∅,{0}} : Finset Block) by decide]
  ext S
  by_cases h : S=∅ <;> simp [after,nonempty_iff_ne_empty,h]

theorem size2 : between 2 ∅={{0},{1},{0,1}} ∧ between 2 {0}={{1}} := by
  have e : (range 2).powerset=({∅,{0},{1},{0,1}} : Finset Block) := by decide
  constructor <;> rw [between,e] <;> ext S <;> simp [after] <;> grind

theorem prove_claim_4 : claim_4 := by
  intro k m h f
  obtain ⟨x,b⟩ := prove_claim_5 k m 3 h (by decide) f
  refine ⟨x 2,x 1,x 0,(b _ (by decide)).1,(b _ (by decide)).1,(b _ (by decide)).1,?_⟩
  intro z ne q
  refine ⟨?_,?_,?_⟩
  · intro u v w r s t
    let p (S : Block) := if S={0} then v else if S={1} then u else w
    have a := (b 2 (by decide)).2 ∅ (empty_subset _) z ne q p (by
      intro S _
      unfold p
      split_ifs <;> assumption)
    have h₀ : ({0}:Block) ∉ ({{1},{0,1}}:Finset Block) := by decide
    have h₁ : ({1}:Block) ∉ ({{0,1}}:Finset Block) := by decide
    rw [size2.1,sum_insert h₀,sum_insert h₁,sum_singleton] at a
    simp [monoProd,p,show ({1}:Block) ≠ {0} by decide,
      show ({0,1}:Block) ≠ {0} by decide,show ({0,1}:Block) ≠ {1} by decide] at a
    convert a using 2
    ring
  · intro u r
    have a := (b 2 (by decide)).2 {0} (by decide) z ne q (fun _ => u) (fun _ _ => r)
    simpa [size2.2,monoProd] using a
  intro u r
  have a := (b 1 (by decide)).2 ∅ (empty_subset _) z ne q (fun _ => u) (fun _ _ => r)
  simpa [size1,monoProd] using a

theorem sums (g : ℕ → Fin k) (n : ℕ) :
    ∃ t : Fin n → ℕ, (∀ i, 0 < t i) ∧ ∃ c, ∀ A : Finset (Fin n), A.Nonempty →
      g (∑ i ∈ A, t i)=c := by
  let one : Stream' ℕ := fun _ => 1
  let S := fun c => {x | 0 < x ∧ g x=c}
  have p {a : Stream' ℕ} {x} (h : Hindman.FS a x) :
      (∀ i, a.get i=1) → 0 < x := by
    induction h with
    | head a => intro t;change 0 < a.get 0;rw [t];exact one_pos
    | of_tail a b _ ih => exact fun t => ih fun i => by rw [Stream'.get_tail,t]
    | cons a b _ ih =>
      intro t
      exact Nat.add_pos_right _ (ih (fun i => by rw [Stream'.get_tail,t]))
  obtain ⟨_,⟨c,rfl⟩,b,u⟩ := Hindman.FS_partition_regular one _ (Set.finite_range S)
    (fun x h => Set.mem_sUnion.mpr ⟨_,⟨g x,rfl⟩,p h (fun _ => rfl),rfl⟩)
  refine ⟨fun i => b.get i.val,fun i => (u _ (Hindman.FS.singleton _ _)).1,c,fun A h => ?_⟩
  have z := (u _ (Hindman.FS.finsetSum b _ (h.image Fin.val))).2
  rwa [sum_image Fin.val_injective.injOn] at z

theorem homogenize (g : Block → Fin k) :
    ∃ h : ℕ → Fin k, ∀ N : ℕ, ∃ A : Block, A.card=N ∧ ∀ S ⊆ A, g S=h S.card := by
  obtain ⟨μ,u⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let step (f : Block → Fin k) (S : Block) := (freeze μ fun i => f (insert i S)).choose
  let d (n : ℕ) := step^[n] g
  have v (n S) : ∀ᶠ i in (μ:Filter ℕ), d n (insert i S)=d (n+1) S := by
    unfold d
    rw [Function.iterate_succ_apply']
    exact (freeze μ fun i => (step^[n] g) (insert i S)).choose_spec
  refine ⟨fun n => d n ∅,fun N => ?_⟩
  have big (m : ℕ) : ∃ A : Block, A.card=m ∧
      ∀ S ⊆ A, ∀ j, j+S.card ≤ N → d j S=d (j+S.card) ∅ := by
    induction m with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ m ih =>
      obtain ⟨A,e,w⟩ := ih
      have t : ∀ᶠ i in (μ:Filter ℕ), ∀ S ∈ A.powerset, ∀ j ∈ Iic N,
          d j (insert i S)=d (j+1) S :=
        (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr fun _ _ => v _ _
      obtain ⟨i,b,c⟩ := (t.and ((eventually_gt_atTop (A.sup id)).filter_mono u)).exists
      have a : i ∉ A := fun h => c.not_ge (le_sup (f:=id) h)
      refine ⟨insert i A,by rw [card_insert_of_notMem a,e],?_⟩
      intro S h j r
      by_cases k : i ∈ S
      · have l : S.erase i ⊆ A := fun x g =>
          (mem_insert.mp (h (mem_erase.mp g).2)).resolve_left (mem_erase.mp g).1
        have p := card_pos.mpr (show S.Nonempty from ⟨_,k⟩)
        have y := b (S.erase i) (mem_powerset.mpr l) j (mem_Iic.mpr (by omega))
        rw [insert_erase k] at y
        rw [y,w _ l _ (by rw [card_erase_of_mem k];omega),card_erase_of_mem k]
        congr 1
        omega
      exact w S (fun x t => (mem_insert.mp (h t)).resolve_left (fun f => k (f ▸ t))) j r
  obtain ⟨A,e,w⟩ := big N
  refine ⟨A,e,fun S h => ?_⟩
  simpa [d] using w S h 0 (by simpa [e] using card_le_card h)

theorem splitLow (A : Block) (k : ℕ) (p : k ≤ A.card) :
    ∃ B C : Block, B ⊆ A ∧ C ⊆ A ∧ B.card=k ∧ C.card=A.card-k ∧
      ∀ i ∈ B, ∀ j ∈ C, i < j := by
  let l := A.sort (· ≤ ·)
  have w : l.length=A.card := by simp [l]
  have h : (l.take k++l.drop k).Pairwise (· < ·) := by
    rw [List.take_append_drop]
    exact A.sortedLT_sort.pairwise
  have g : (l.take k++l.drop k).Nodup := by rw [List.take_append_drop];simp [l]
  have e : (l.take k).toFinset ∪ (l.drop k).toFinset=A := by
    rw [←List.toFinset_append,List.take_append_drop];simp [l]
  refine ⟨_,_,e ▸ subset_union_left,e ▸ subset_union_right,?_,?_,?_⟩
  · rw [List.toFinset_card_of_nodup (List.nodup_append.mp g).1,List.length_take,w,min_eq_left p]
  · rw [List.toFinset_card_of_nodup (List.nodup_append.mp g).2.1,List.length_drop,w]
  exact fun i x j y => (List.pairwise_append.mp h).2.2 i (List.mem_toFinset.mp x)
    j (List.mem_toFinset.mp y)

theorem layout (t : Fin m → ℕ) (p : ∀ i, 0 < t i) (A : Block) (a : ∑ i, t i ≤ A.card) :
    ∃ (u : Fin m → ℕ) (D : Fin m → Block), (∀ i, u i ∈ A ∧ D i ⊆ A ∧
      D i ⊆ range (u i) ∧ (D i).card+1=t i) ∧
    ∀ i j, i < j → insert (u j) (D j) ∈ between (u i) (D i) := by
  induction m generalizing A with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at a
    have z := p 0
    have d : A.Nonempty := card_pos.mp (by omega)
    let b := A.max' d
    have e : b ∈ A := A.max'_mem d
    have c := card_erase_of_mem e
    obtain ⟨B,C,g,h,y,w,s⟩ := splitLow (A.erase b) (t 0-1) (by omega)
    have r : A.erase b ⊆ range b := fun i u =>
      mem_range.mpr (lt_of_le_of_ne (A.le_max' i (mem_erase.mp u).2) (mem_erase.mp u).1)
    obtain ⟨v,F,q,o⟩ := ih (fun i => t i.succ) (fun _ => p _) C (by omega)
    refine ⟨Fin.cons b v,Fin.cons B F,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨e,g.trans (erase_subset _ _),g.trans r,y ▸ Nat.sub_add_cancel z⟩
      | succ i =>
        obtain ⟨k,u,t,w⟩ := q i
        exact ⟨(mem_erase.mp (h k)).2,u.trans (h.trans (erase_subset _ _)),t,w⟩
    intro i j l
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (lt_irrefl _ l).elim
    · rename_i j
      have k := insert_subset (q j).1 (q j).2.1
      exact mem_filter.mpr ⟨mem_powerset.mpr (k.trans (h.trans r)),insert_nonempty _ _,
        fun x i y j => s x i y (k j)⟩
    · exact (Nat.not_lt_zero _ l).elim
    exact o _ _ (Fin.succ_lt_succ_iff.mp l)

theorem jointColours (h : 0 < k) (f : Col k) :
    ∃ g : Block → Fin k, ∀ A : Block, ∃ x : Seq,
      (∀ i ∈ A, x i ≠ 0 ∧ extracted f 1 x i) ∧ ∀ S ⊆ A, f (monoProd x S)=g S := by
  choose X v using fun n => prove_claim_5 k 1 (n+2) h (by omega) f
  obtain ⟨μ,u⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  choose g w using fun S => freeze μ (fun n => f (monoProd (X n) S))
  refine ⟨g,fun A => ?_⟩
  have t : ∀ᶠ n in (μ:Filter ℕ), ∀ S ∈ A.powerset, f (monoProd (X n) S)=g S :=
    (eventually_all_finset _).mpr fun _ _ => w _
  obtain ⟨n,b,c⟩ := (t.and ((eventually_ge_atTop (A.sup id)).filter_mono u)).exists
  exact ⟨X n,fun i m => v n i (by have r : i ≤ A.sup id := le_sup (f:=id) m;omega),
    fun S e => b S (mem_powerset.mpr e)⟩

theorem sumColour {x : Seq} {i : ℕ} (h : extracted f 1 x i)
    {T : Block} (t : T ⊆ range i) {D : Finset Block} (d : D ⊆ between i T) :
    f (monoProd x (insert i T)+∑ S ∈ D, monoProd x S)=f (monoProd x (insert i T)) := by
  let p : Block → ℚ := fun S => if S ∈ D then 1 else 0
  have b := h T t 1 one_ne_zero (by norm_num [small]) p
    (fun S _ => by unfold p;split <;> norm_num [small])
  have e : (∑ S ∈ between i T, p S*monoProd x S)=∑ S ∈ D, monoProd x S := by
    rw [←sum_subset d (f:=fun S => p S*monoProd x S) (by intro S _ u; simp [p,u])]
    exact sum_congr rfl fun S m => by simp [p,m]
  rw [e,one_mul,one_mul] at b
  have w : i ∉ T := fun q => lt_irrefl _ (mem_range.mp (t q))
  simpa only [monoProd,prod_insert w] using b

theorem arrangement (g : Block → Fin k) (n : ℕ) :
    ∃ (u : Fin n → ℕ) (D : Fin n → Block) (c : Fin k),
      (∀ i, D i ⊆ range (u i)) ∧
      (∀ i j, i < j → insert (u j) (D j) ∈ between (u i) (D i)) ∧
      ∀ S : Finset (Fin n), S.Nonempty →
        g (S.biUnion fun i => insert (u i) (D i))=c := by
  obtain ⟨h,w⟩ := homogenize g
  obtain ⟨t,p,c,v⟩ := sums h n
  obtain ⟨A,e,d⟩ := w (∑ i, t i)
  obtain ⟨u,D,q,l⟩ := layout t p A e.ge
  let B := fun i => insert (u i) (D i)
  refine ⟨u,D,c,fun i => (q i).2.2.1,l,?_⟩
  intro S a
  have r (i j) (b : i < j) : Disjoint (B i) (B j) := by
    obtain ⟨s,_,m⟩ := mem_filter.mp (l i j b)
    apply disjoint_left.mpr
    intro y o g
    rcases mem_insert.mp o with v|v
    · subst y;exact lt_irrefl _ (mem_range.mp (mem_powerset.mp s g))
    exact lt_irrefl _ (m _ v _ g)
  have pair : Set.PairwiseDisjoint (S : Set (Fin n)) B := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with t|t
    · exact r i j t
    exact (r j i t).symm
  have size (i) : (B i).card=t i := by
    have z : u i ∉ D i := fun o => lt_irrefl _ (mem_range.mp ((q i).2.2.1 o))
    exact (card_insert_of_notMem z).trans (q i).2.2.2
  change g (S.biUnion B)=c
  rw [d _ (biUnion_subset.mpr fun i _ => insert_subset (q i).1 (q i).2.1),card_biUnion pair]
  simpa only [size] using v S a

theorem prove_claim_1 : claim_1 := by
  intro n _ k h f
  obtain ⟨g,w⟩ := jointColours h f
  obtain ⟨u,D,c,p,b,e⟩ := arrangement g n
  let B := fun i => insert (u i) (D i)
  let A := univ.biUnion B
  obtain ⟨x,q,s⟩ := w A
  have sub (i) : B i ⊆ A := fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,m⟩
  have mem (i) : u i ∈ B i := mem_insert_self _ _
  have prodColor (S : Finset (Fin n)) (m : S.Nonempty) :
      f (monoProd x (S.biUnion B))=c :=
    (s _ (biUnion_subset.mpr fun i _ => sub i)).trans (e S m)
  have sep (i j) (l : i < j) : Disjoint (B i) (B j) := by
    obtain ⟨v,_,a⟩ := mem_filter.mp (b i j l)
    apply disjoint_left.mpr
    intro y t m
    rcases mem_insert.mp t with r|r
    · subst y;exact lt_irrefl _ (mem_range.mp (mem_powerset.mp v m))
    exact lt_irrefl _ (a _ r _ m)
  have pair {i j} (d : i ≠ j) : Disjoint (B i) (B j) := by
    rcases lt_or_gt_of_ne d with o|o
    · exact sep _ _ o
    exact (sep _ _ o).symm
  have inj : Function.Injective B := by
    intro i j l
    by_contra d
    exact disjoint_left.mp (pair d) (mem i) (l ▸ mem i)
  refine ⟨fun i => monoProd x (B i),c,
    fun i => prod_ne_zero_iff.mpr (fun j m => (q j (sub i m)).1),?_⟩
  intro S d
  constructor
  · let i := S.min' d
    have m : i ∈ S := S.min'_mem d
    have a : (S.erase i).image B ⊆ between (u i) (D i) := by
      intro J v
      obtain ⟨j,subj,rfl⟩ := mem_image.mp v
      exact b i j (lt_of_le_of_ne (S.min'_le _ (mem_erase.mp subj).2) (mem_erase.mp subj).1.symm)
    have l := sumColour (q _ (sub i (mem i))).2 (p i) a
    rw [sum_image inj.injOn] at l
    rw [←add_sum_erase S _ m]
    exact l.trans (by simpa [B] using prodColor {i} (singleton_nonempty i))
  have p : Set.PairwiseDisjoint (S : Set (Fin n)) B := fun _ _ _ _ d => pair d
  have t := prodColor S d
  rw [monoProd,prod_biUnion p] at t
  exact t

end Audit.A8502
