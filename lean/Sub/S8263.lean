import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8263

open Audit.A3749

open Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {l k s π a b : SpaceFlat q} {x y : SpacePoint q}
  {P : Finset (SpacePoint q)} {L B : Finset (SpaceFlat q)} {M ε : ℝ}

abbrev IsLine (l : SpaceFlat q) := Module.finrank (ZMod q) l.direction = 1

theorem throughTwo (hl : IsLine l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (h₁ : x ∈ π) (h₂ : y ∈ π) : l ≤ π := by
  have ht : Submodule.span (ZMod q) {x -ᵥ y} = l.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hx hy)
    rw [finrank_span_singleton (vsub_ne_zero.mpr hne),hl]
  have hs : l.direction ≤ π.direction := by
    rw [← ht]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction h₁ h₂)
  intro z hz
  have hh := AffineSubspace.vadd_mem_of_mem_direction
    (hs (AffineSubspace.vsub_mem_direction hz hy)) h₂
  rwa [vsub_vadd] at hh

theorem uniqueCrossing (hl : IsLine l) (hk : IsLine k) (hne : l ≠ k)
    (hx : x ∈ l) (hx' : x ∈ k) (hy : y ∈ l) (hy' : y ∈ k) : x=y := by
  by_contra he
  exact hne (le_antisymm (throughTwo hl hx hy he hx' hy') (throughTwo hk hx' hy' he hx hy))

theorem planeRank (hl : IsLine l) (hs : IsLine s) (hne : l ≠ s) (hm : meetsAffine l s) :
    Module.finrank (ZMod q) (l ⊔ s).direction = 2 := by
  obtain ⟨p,hp,hp'⟩ := hm
  rw [AffineSubspace.direction_sup_eq_sup_direction hp hp']
  have hh := Submodule.finrank_sup_add_finrank_inf_eq l.direction s.direction
  rw [hl,hs] at hh
  by_contra he
  have h₁ : Module.finrank (ZMod q) l.direction =
      Module.finrank (ZMod q) (l.direction ⊔ s.direction : Submodule (ZMod q) (SpacePoint q)) := by
    exact le_antisymm (Submodule.finrank_mono le_sup_left) (hl.symm ▸
      Nat.le_of_lt_succ (lt_of_le_of_ne ((Nat.le_add_right _ _).trans_eq hh) he))
  have h₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left h₁
  have h₃ := Submodule.eq_of_le_of_finrank_eq le_sup_right (hs.trans (hl.symm.trans h₁))
  exact hne ((AffineSubspace.eq_iff_direction_eq_of_mem hp hp').mpr (h₂.trans h₃.symm))

-- Every line contributing a crossing outside s has two points in
-- the plane spanned by l and s.
theorem crossingPlane (hk : IsLine k) (hm : meetsAffine k s)
    (hx : x ∈ l) (hx' : x ∈ k) (ho : x ∉ s) : k ≤ l ⊔ s := by
  obtain ⟨y,hy,hy'⟩ := hm
  have he : x ≠ y := fun e => ho (e.symm ▸ hy')
  exact throughTwo hk hx' hy he ((show l ≤ l ⊔ s from le_sup_left) hx)
    ((show s ≤ l ⊔ s from le_sup_right) hy')

theorem lineSize (hl : IsLine l) (hx : x ∈ l) : Nat.card l = q := by
  have : Nonempty l := ⟨⟨x,hx⟩⟩
  have e : l.direction ≃ l := Equiv.vaddConst (⟨x,hx⟩ : l)
  rw [← Nat.card_congr e,Module.natCard_eq_pow_finrank (K:=ZMod q),
    hl,Nat.card_eq_fintype_card,ZMod.card,pow_one]

variable {d : SpaceFlat q} {z : SpacePoint q}

theorem linePair (hl : IsLine l) :
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y := by
  by_contra! h
  have hs : ((l : Set (SpacePoint q))).Subsingleton := by
    intro a ha b hb
    exact h a ha b hb
  have he := AffineSubspace.direction_eq_bot_iff.mpr hs
  rw [IsLine,he,finrank_bot] at hl
  contradiction

theorem lineDir (hl : IsLine l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    Submodule.span (ZMod q) {x-y} = l.direction := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hx hy)
  rw [finrank_span_singleton (sub_ne_zero.mpr hne),hl]

theorem lineForm (hl : IsLine l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (hz : z ∈ l) :
    ∃ t : ZMod q, z = t • (y-x)+x := by
  have hh : z-x ∈ l.direction := AffineSubspace.vsub_mem_direction hz hx
  rw [← lineDir hl hy hx hne.symm,Submodule.mem_span_singleton] at hh
  obtain ⟨t,ht⟩ := hh
  exact ⟨t,by rw [ht,sub_add_cancel]⟩

theorem lineAt (hx : x ∈ l) (hy : y ∈ l) (t : ZMod q) :
    t • (y-x)+x ∈ l :=
  AffineSubspace.vadd_mem_of_mem_direction (l.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hy hx)) hx

variable {W : Type} [AddCommGroup W] [Module (ZMod q) W]

theorem affineAt (f : SpacePoint q →ᵃ[ZMod q] W) (x y : SpacePoint q) (t : ZMod q) :
    f (t • (y-x)+x) = t • (f y-f x)+f x := by
  rw [← vadd_eq_add,← vsub_eq_sub,AffineMap.map_vadd,map_smul,AffineMap.linear_apply_vsub]
  rfl

theorem affineExtLine (f g : SpacePoint q →ᵃ[ZMod q] W)
    (hl : IsLine l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (hf : f x=g x) (hg : f y=g y) (hz : z ∈ l) : f z=g z := by
  obtain ⟨t,rfl⟩ := lineForm hl hx hy hne hz
  rw [affineAt,affineAt,hf,hg]

theorem affineSpanLine (f : SpacePoint q →ᵃ[ZMod q] W) (D : Submodule (ZMod q) W)
    (hl : IsLine l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (hf : f x ∈ D) (hg : f y ∈ D) (hz : z ∈ l) : f z ∈ D := by
  obtain ⟨t,rfl⟩ := lineForm hl hx hy hne hz
  rw [affineAt]
  exact D.add_mem (D.smul_mem _ (D.sub_mem hg hf)) hf

theorem isolatedDirection (hl : IsLine l) (hk : IsLine k) (hne : l.direction ≠ k.direction)
    {v : SpacePoint q} (hl' : v ∈ l.direction) (hk' : v ∈ k.direction) : v = 0 := by
  by_contra hv
  have h₁ : Submodule.span (ZMod q) {v} = l.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hl')
      ((finrank_span_singleton hv).trans hl.symm)
  have h₂ : Submodule.span (ZMod q) {v} = k.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hk')
      ((finrank_span_singleton hv).trans hk.symm)
  exact hne (h₁.symm.trans h₂)

abbrev Axis (q : ℕ) := Fin 2 → ZMod q
abbrev AxisMap (q : ℕ) [Fact q.Prime] := SpacePoint q →ᵃ[ZMod q] Axis q

noncomputable def axisPoint (q : ℕ) [Fact q.Prime] (i : Fin 2) : Axis q :=
  (Finsupp.single i (1:ZMod q) : Fin 2 →₀ ZMod q)

-- No two values of an injective affine map on a line avoiding zero
-- are proportional. Otherwise a point of that line maps to zero.
theorem axisIndependent (f : SpacePoint q →ᵃ[ZMod q] W)
    (hx : x ∈ d) (hy : y ∈ d) (hn : f x ≠ f y) (hz : ∀ w ∈ d, f w ≠ 0) :
    LinearIndependent (ZMod q) ![f x,f y] := by
  rw [linearIndependent_fin2]
  refine ⟨hz y hy,?_⟩
  intro c hc
  change c • f y = f x at hc
  have hne : c ≠ 1 := by
    intro he
    rw [he,one_smul] at hc
    exact hn hc.symm
  let t := (1-c)⁻¹
  apply hz _ (lineAt hy hx t)
  rw [affineAt,← hc,show c • f y - f y = (c-1) • f y by rw [sub_smul,one_smul],← mul_smul]
  have ht : t*(c-1) = -1 := by unfold t;field_simp [sub_ne_zero.mpr hne.symm];ring
  rw [ht,neg_one_smul,neg_add_cancel]

noncomputable def quotientAxis (a : SpaceFlat q) (o : SpacePoint q) :
    SpacePoint q →ᵃ[ZMod q] (SpacePoint q ⧸ a.direction) where
  toFun p := a.direction.mkQ (p-o)
  linear := a.direction.mkQ
  map_vadd' p v := by rw [vadd_eq_add,vadd_eq_add,add_sub_assoc,map_add]

theorem quotientAt (a : SpaceFlat q) (o x y : SpacePoint q) :
    quotientAxis a o x = quotientAxis a o y ↔ x-y ∈ a.direction := by
  change a.direction.mkQ (x-o) = a.direction.mkQ (y-o) ↔ _
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,sub_sub_sub_cancel_right]

theorem axisCoordinates (ha : IsLine a) (hd : IsLine d)
    (hne : a.direction ≠ d.direction) (hc : ¬meetsAffine a d)
    (hx : x ∈ d) (hy : y ∈ d) (hxy : x ≠ y) :
    ∃ f : AxisMap q, (∀ p, f p=0 ↔ p ∈ a) ∧
      (∀ p r, f p=f r ↔ p-r ∈ a.direction) ∧
      f x=axisPoint q 0 ∧ f y=axisPoint q 1 := by
  obtain ⟨o,ho,_⟩ := linePair ha
  let f := quotientAxis a o
  have hf : ∀ p, f p=0 ↔ p ∈ a := by
    intro p
    change a.direction.mkQ (p-o) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem ho p
  have hh : f x ≠ f y := by
    intro he
    exact hxy (sub_eq_zero.mp (isolatedDirection ha hd hne ((quotientAt a o x y).mp he)
      (AffineSubspace.vsub_mem_direction hx hy)))
  have hi := axisIndependent f hx hy hh (fun w hw e => hc ⟨w,(hf _).mp e,hw⟩)
  have hcard : Fintype.card (Fin 2) = Module.finrank (ZMod q) (SpacePoint q ⧸ a.direction) := by
    have he := Submodule.finrank_quotient_add_finrank a.direction
    rw [ha,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    rw [Fintype.card_fin]
    exact Nat.add_right_cancel (show 2+1 = Module.finrank (ZMod q) (SpacePoint q ⧸ a.direction)+1 from he.symm)
  let b := basisOfLinearIndependentOfCardEqFinrank hi hcard
  let g : AxisMap q := b.equivFun.toLinearMap.toAffineMap.comp f
  have hg (p : SpacePoint q) : g p = b.equivFun (f p) := rfl
  have he (i : Fin 2) : b.equivFun (![f x,f y] i) = axisPoint q i := by
    have hb : ⇑b = ![f x,f y] := coe_basisOfLinearIndependentOfCardEqFinrank hi hcard
    rw [← hb,Module.Basis.equivFun_apply,Module.Basis.repr_self]
    rfl
  refine ⟨g,?_,?_,he 0,he 1⟩
  · intro p
    rw [hg,← map_zero b.equivFun,b.equivFun.injective.eq_iff,hf]
  intro p r
  rw [hg,hg,b.equivFun.injective.eq_iff]
  exact quotientAt a o p r

-- Use the quotients by the directions of a and b, identifying them
-- by the images of two distinct points of d.
structure Frame (a b d : SpaceFlat q) where
  f : AxisMap q
  g : AxisMap q
  fzero : ∀ p, f p=0 ↔ p ∈ a
  gzero : ∀ p, g p=0 ↔ p ∈ b
  coincide : ∀ p ∈ d, f p=g p
  injective : Function.Injective (f.prod g)
  avoids : ∀ p, (f.prod g) p ≠ 0

theorem buildFrame (ha : IsLine a) (hb : IsLine b) (hd : IsLine d)
    (hab : ¬meetsAffine a b) (had : ¬meetsAffine a d) (hbd : ¬meetsAffine b d)
    (hab' : a.direction ≠ b.direction) (had' : a.direction ≠ d.direction)
    (hbd' : b.direction ≠ d.direction) : Nonempty (Frame a b d) := by
  obtain ⟨p,hp,r,hr,hne⟩ := linePair hd
  obtain ⟨f,hf,he,hp₁,hr₁⟩ := axisCoordinates ha hd had' had hp hr hne
  obtain ⟨g,hg,he',hp₂,hr₂⟩ := axisCoordinates hb hd hbd' hbd hp hr hne
  refine ⟨⟨f,g,hf,hg,fun _ hz => affineExtLine f g hd hp hr hne
    (hp₁.trans hp₂.symm) (hr₁.trans hr₂.symm) hz,?_,?_⟩⟩
  · intro x y heq
    exact sub_eq_zero.mp (isolatedDirection ha hb hab' ((he _ _).mp (congrArg Prod.fst heq))
      ((he' _ _).mp (congrArg Prod.snd heq)))
  intro x h
  exact hab ⟨x,(hf _).mp (congrArg Prod.fst h),(hg _).mp (congrArg Prod.snd h)⟩

-- The inverse image of a two-dimensional linear subspace under an
-- injective affine map avoiding zero cannot contain two intersecting
-- distinct lines. Their plane would already map onto that subspace.
theorem uniqueSection [Module.Finite (ZMod q) W] (f : SpacePoint q →ᵃ[ZMod q] W)
    (hf : Function.Injective f) (hz : ∀ x, f x ≠ 0) {D : Submodule (ZMod q) W}
    (hD : Module.finrank (ZMod q) D ≤ 2) (hl : IsLine l) (hk : IsLine k)
    (hx : x ∈ l) (hx' : x ∈ k)
    (h₁ : ∀ p ∈ l, f p ∈ D) (h₂ : ∀ p ∈ k, f p ∈ D) : l=k := by
  by_contra hn
  let T := (l ⊔ k).direction
  have hi : (l ⊔ k) ≤ D.toAffineSubspace.comap f :=
    sup_le (fun p hp => h₁ p hp) (fun p hp => h₂ p hp)
  have hm : T.map f.linear ≤ D := by
    have ha := AffineSubspace.direction_le hi
    have he : D.toAffineSubspace.comap f ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨x,h₁ _ hx⟩
    rw [AffineSubspace.direction_comap he,Submodule.toAffineSubspace_direction] at ha
    exact Submodule.map_le_iff_le_comap.mpr ha
  have hr : Module.finrank (ZMod q) (T.map f.linear) = 2 :=
    (Submodule.equivMapOfInjective f.linear (f.linear_injective_iff.mpr hf) T).finrank_eq.symm.trans
      (planeRank hl hk hn ⟨x,hx,hx'⟩)
  have heq := Submodule.eq_of_le_of_finrank_eq hm
    (le_antisymm (Submodule.finrank_mono hm) (hD.trans_eq hr.symm))
  have hx'' : f x ∈ T.map f.linear := heq.symm ▸ h₁ _ hx
  obtain ⟨v,_,hv⟩ := Submodule.mem_map.mp hx''
  exact hz (-v +ᵥ x) (by rw [f.map_vadd,map_neg,hv,vadd_eq_add,neg_add_cancel])

abbrev AxisSq (q : ℕ) := Axis q × Axis q

noncomputable def columnSpace (r : Axis q) : Submodule (ZMod q) (AxisSq q) :=
  LinearMap.range (((LinearMap.fst (ZMod q) (ZMod q) (ZMod q)).smulRight r).prod
    ((LinearMap.snd (ZMod q) (ZMod q) (ZMod q)).smulRight r))

noncomputable def rowSpace (c : ZMod q) : Submodule (ZMod q) (AxisSq q) :=
  (c • (LinearMap.id : Axis q →ₗ[ZMod q] Axis q)).graph

theorem columnRank (r : Axis q) : Module.finrank (ZMod q) (columnSpace r) ≤ 2 := by
  apply (LinearMap.finrank_range_le _).trans
  simp [Module.finrank_prod]

theorem rowRank (c : ZMod q) : Module.finrank (ZMod q) (rowSpace c) ≤ 2 := by
  rw [rowSpace,LinearMap.graph_eq_range_prod]
  apply (LinearMap.finrank_range_le _).trans
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem inColumn {r u v : Axis q} : (u,v) ∈ columnSpace r ↔
    u ∈ Submodule.span (ZMod q) {r} ∧ v ∈ Submodule.span (ZMod q) {r} := by
  rw [columnSpace,LinearMap.mem_range,Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨c,e⟩,he⟩
    exact ⟨⟨c,congrArg Prod.fst he⟩,⟨e,congrArg Prod.snd he⟩⟩
  rintro ⟨⟨c,rfl⟩,⟨e,rfl⟩⟩
  exact ⟨(c,e),rfl⟩

theorem inRow {c : ZMod q} {u v : Axis q} :
    (u,v) ∈ rowSpace c ↔ v = c • u := by
  rw [rowSpace,LinearMap.mem_graph_iff]
  rfl

def crosses (a b d l : SpaceFlat q) := meetsAffine a l ∧ meetsAffine b l ∧ meetsAffine d l

theorem Frame.onColumn (T : Frame a b d) (hl : IsLine l) (hh : crosses a b d l)
    (hx : x ∈ l) (hn : x ∉ a) :
    ∀ w ∈ l, (T.f.prod T.g) w ∈ columnSpace (T.f x) := by
  obtain ⟨⟨p,hp,hlp⟩,⟨r,hr,hlr⟩,s,hs,hls⟩ := hh
  have hf := (T.fzero _).mpr hp
  have hg := (T.gzero _).mpr hr
  have hfg := T.coincide _ hs
  have eps : p ≠ s := by
    rintro rfl
    exact T.avoids _ (Prod.ext hf (hfg.symm.trans hf))
  have ers : r ≠ s := by
    rintro rfl
    exact T.avoids _ (Prod.ext (hfg.trans hg) hg)
  let D := Submodule.span (ZMod q) {T.f s}
  have hm : T.f s ∈ D := Submodule.subset_span (Set.mem_singleton _)
  have h₁ : ∀ w ∈ l, T.f w ∈ D := fun _ hw =>
    affineSpanLine T.f D hl hlp hls eps (hf.symm ▸ D.zero_mem) hm hw
  have h₂ : ∀ w ∈ l, T.g w ∈ D := fun _ hw =>
    affineSpanLine T.g D hl hlr hls ers (hg.symm ▸ D.zero_mem) (hfg ▸ hm) hw
  have hn' : T.f x ≠ 0 := fun he => hn ((T.fzero _).mp he)
  have hs' : T.f s ≠ 0 := fun he => T.avoids _ (Prod.ext he (hfg.symm.trans he))
  have he : Submodule.span (ZMod q) {T.f x} = D :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr (h₁ _ hx))
      ((finrank_span_singleton hn').trans (finrank_span_singleton hs').symm)
  intro w hw
  rw [AffineMap.prod_apply,inColumn,he]
  exact ⟨h₁ _ hw,h₂ _ hw⟩

theorem Frame.singleCrossing (T : Frame a b d) (hl : IsLine l) (hk : IsLine k)
    (h₁ : crosses a b d l) (h₂ : crosses a b d k) (hx : x ∈ l) (hx' : x ∈ k) (ho : x ∉ a) : l=k :=
  uniqueSection _ T.injective T.avoids (columnRank _) hl hk hx hx'
    (T.onColumn hl h₁ hx ho) (T.onColumn hk h₂ hx' ho)

noncomputable def marks (P : Finset (SpacePoint q)) (l : SpaceFlat q) :=
  P.filter (fun x => x ∈ l)

noncomputable def throughMarks (L : Finset (SpaceFlat q)) (p : SpacePoint q) :=
  L.filter (fun l => p ∈ l)

theorem rulingStep {u v : Axis q} {i j k t : ZMod q} (hu : u ≠ 0) (ht : t ≠ 0) (ht' : t ≠ 1)
    (h : t • (j • v - i • u) + i • u = k • (t • (v-u) +u)) :
    v ∈ Submodule.span (ZMod q) {u} ∨ i=j := by
  have e : (t*(j-k)) • v = ((t-1)*(i-k)) • u := by
    linear_combination (norm := module) h
  by_cases hj : j=k
  · subst k
    rw [sub_self,mul_zero,zero_smul] at e
    have hx := (smul_eq_zero.mp e.symm).resolve_right hu
    exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr ht')))
  left
  apply (Submodule.smul_mem_iff _ (mul_ne_zero ht (sub_ne_zero.mpr hj))).mp
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem Frame.splitLine (T : Frame a b d) (hl : IsLine l)
    (hp : ∀ p ∈ P, ∃ c : ZMod q, T.g p = c • T.f p)
    (hr : 2 < (marks P l).card) (hx : x ∈ l)
    (hx' : x ∈ P) (ho : x ∉ a) {i : ZMod q} (hi : T.g x = i • T.f x) :
    (∀ p ∈ l, (T.f.prod T.g) p ∈ columnSpace (T.f x)) ∨
    (∀ p ∈ l, (T.f.prod T.g) p ∈ rowSpace i) := by
  have hx'' : x ∈ marks P l := mem_filter.mpr ⟨hx',hx⟩
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp
    (show 1 < ((marks P l).erase x).card by have := card_erase_add_one hx'';omega)
  simp only [marks,mem_erase,mem_filter] at hy hz
  obtain ⟨j,hj⟩ := hp _ hy.2.1
  obtain ⟨k,hk⟩ := hp _ hz.2.1
  obtain ⟨t,ht⟩ := lineForm hl hx hy.2.2 hy.1.symm hz.2.2
  have ht₀ : t ≠ 0 := fun h => hz.1 (by simpa [h] using ht)
  have ht₁ : t ≠ 1 := fun h => hyz (by simpa [h] using ht.symm)
  rw [ht,affineAt,affineAt,hj,hi] at hk
  rcases rulingStep (fun he => ho ((T.fzero _).mp he)) ht₀ ht₁ hk with he|he
  · left
    have hw : T.f x ∈ Submodule.span (ZMod q) {T.f x} := Submodule.subset_span (Set.mem_singleton _)
    apply fun p hp => affineSpanLine _ _ hl hx hy.2.2 hy.1.symm ?_ ?_ hp
    · exact inColumn.mpr ⟨hw,hi.symm ▸ Submodule.smul_mem _ _ hw⟩
    exact inColumn.mpr ⟨he,hj.symm ▸ Submodule.smul_mem _ _ he⟩
  right
  subst j
  exact fun p hp => affineSpanLine _ _ hl hx hy.2.2 hy.1.symm (inRow.mpr hi) (inRow.mpr hj) hp

noncomputable def markCount (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q)) : ℝ :=
  ∑ l ∈ L, ((marks P l).card:ℝ)

theorem countByPoint (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q)) :
    markCount P L = ∑ x ∈ P, ((throughMarks L x).card:ℝ) := by
  unfold markCount marks throughMarks
  simp_rw [← sum_boole]
  exact sum_comm

theorem marksBound (hl : IsLine l) (P : Finset (SpacePoint q)) :
    (marks P l).card ≤ q := by
  obtain ⟨x,hx,_⟩ := linePair hl
  have hs : (↑(marks P l) : Set (SpacePoint q)) ⊆ (l : Set (SpacePoint q)) :=
    fun _ hp => (mem_filter.mp hp).2
  have hh := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset,← Nat.card_coe_set_eq] at hh
  exact hh.trans_eq (lineSize hl hx)

theorem unionBound (hL : ∀ l ∈ B, IsLine l) (hp : ∀ x ∈ P, ∃ l ∈ B, x ∈ l) :
    (P.card:ℝ) ≤ (B.card:ℝ)*q := by
  have hlo : (P.card:ℝ) ≤ markCount P B := by
    rw [countByPoint]
    have he : ∀ x ∈ P, (1:ℝ) ≤ (throughMarks B x).card := by
      intro x hx
      obtain ⟨l,hl,hx'⟩ := hp _ hx
      exact Nat.one_le_cast.mpr (card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hx'⟩⟩)
    simpa using sum_le_sum he
  apply hlo.trans
  have hh := sum_le_sum (s:=B) (fun l hl => (Nat.cast_le (α:=ℝ)).mpr (marksBound (hL l hl) P))
  rwa [sum_const,nsmul_eq_mul] at hh

theorem Frame.transversalBound (T : Frame a b d) (hb : IsLine b)
    (hL : ∀ l ∈ B, IsLine l) (hh : ∀ l ∈ B, crosses a b d l) : B.card ≤ q := by
  have hm (l : ↥B) : ∃ p : b, p.val ∈ l.val := by
    obtain ⟨p,hb,hp⟩ := (hh _ l.property).2.1
    exact ⟨⟨p,hb⟩,hp⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro l k he
    have hn : (f l).val ∉ a := by
      intro ha
      exact T.avoids _ (Prod.ext ((T.fzero _).mpr ha) ((T.gzero _).mpr (f l).property))
    exact Subtype.ext (T.singleCrossing (hL _ l.property) (hL _ k.property)
      (hh _ l.property) (hh _ k.property) (hf l) (by rw [he];exact hf k) hn)
  obtain ⟨x,hx,_⟩ := linePair hb
  have ht := Nat.card_le_card_of_injective f hi
  rw [lineSize hb hx,Nat.card_eq_fintype_card,Fintype.card_coe] at ht
  exact ht

theorem Frame.twoLong (T : Frame a b d) (hL : ∀ l ∈ L, IsLine l)
    (hp : ∀ p ∈ P, ∃ c : ZMod q, T.g p = c • T.f p)
    (hx : x ∈ P) (ho : x ∉ a) :
    (throughMarks (L.filter (fun l => 2 < (marks P l).card)) x).card ≤ 2 := by
  obtain ⟨i,hi⟩ := hp _ hx
  let D := throughMarks (L.filter (fun l => 2 < (marks P l).card)) x
  let col (l : SpaceFlat q) := ∀ p ∈ l, (T.f.prod T.g) p ∈ columnSpace (T.f x)
  have hrow (l : SpaceFlat q) (hl : l ∈ D) (hn : ¬ col l) :
      ∀ p ∈ l, (T.f.prod T.g) p ∈ rowSpace i := by
    obtain ⟨hl',hx'⟩ := mem_filter.mp hl
    obtain ⟨hm,hr⟩ := mem_filter.mp hl'
    exact (T.splitLine (hL _ hm) hp hr hx' hx ho hi).resolve_left hn
  have hdata (l : SpaceFlat q) (hl : l ∈ D) : IsLine l ∧ x ∈ l :=
    ⟨hL _ (mem_filter.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2⟩
  have hc : (D.filter col).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro l k hl hk
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact uniqueSection _ T.injective T.avoids (columnRank _) (hdata _ hl).1 (hdata _ hk).1
      (hdata _ hl).2 (hdata _ hk).2 hl' hk'
  have hr : (D.filter (fun l => ¬ col l)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro l k hl hk
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact uniqueSection _ T.injective T.avoids (rowRank _) (hdata _ hl).1 (hdata _ hk).1
      (hdata _ hl).2 (hdata _ hk).2 (hrow _ hl hl') (hrow _ hk hk')
  change D.card ≤ 2
  rw [← card_filter_add_card_filter_not col]
  exact Nat.add_le_add hc hr

theorem Frame.countBound (T : Frame a b d) (hL : ∀ l ∈ L, IsLine l)
    (hp : ∀ p ∈ P, ∃ c : ZMod q, T.g p = c • T.f p)
    (ho : ∀ p ∈ P, p ∉ a) :
    markCount P L ≤ 2*L.card + 2*(P.card:ℝ) := by
  let K := L.filter (fun l => 2 < (marks P l).card)
  let J := L.filter (fun l => ¬ 2 < (marks P l).card)
  have h₁ : markCount P K ≤ 2*(P.card:ℝ) := by
    rw [countByPoint]
    have ht := sum_le_sum (s:=P) (fun p h => (Nat.cast_le (α:=ℝ)).mpr
      (T.twoLong hL hp h (ho p h)))
    rw [sum_const,nsmul_eq_mul,mul_comm] at ht
    simpa [K] using ht
  have h₂ : markCount P J ≤ 2*(L.card:ℝ) := by
    have he : ∀ l ∈ J, ((marks P l).card:ℝ) ≤ 2 := by
      intro l hl
      exact_mod_cast le_of_not_gt (mem_filter.mp hl).2
    have ht := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_comm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by norm_num))
  have hh : markCount P K + markCount P J = markCount P L :=
    sum_filter_add_sum_filter_not _ _ _
  linarith

variable {U : Finset (SpacePoint q)} {t : ℝ}

theorem richIncidence (h : U ⊆ richPoints P L t) : t * U.card ≤ markCount U L := by
  rw [countByPoint]
  have hh : ∀ p ∈ U, t ≤ ((throughMarks L p).card:ℝ) :=
    fun _ hp => (mem_filter.mp (h hp)).2
  have ht := sum_le_sum hh
  rwa [sum_const,nsmul_eq_mul,mul_comm] at ht

theorem Frame.skewBound (T : Frame a b d) (ha : IsLine a) (hb : IsLine b) (hs : kakeyaSetup P L M ε)
    (hm : 1 ≤ M) (hB : B ⊆ L) (hh : ∀ l ∈ B, crosses a b d l)
    (hu : U ⊆ richPoints P L t) (hp : ∀ p ∈ U, ∃ l ∈ B, p ∈ l) (ht : t ≤ q) :
    (B.card:ℝ) ≤ M*q ∧ t*U.card ≤ (4*M+1)*(q:ℝ)^2 := by
  have hl : ∀ l ∈ B, IsLine l := fun _ h => hs.1 _ (hB h)
  have hc : (B.card:ℝ) ≤ q := Nat.cast_le.mpr (T.transversalBound hb hl hh)
  have hx : (U.card:ℝ) ≤ (q:ℝ)^2 :=
    (unionBound hl hp).trans (by rw [pow_two];gcongr)
  refine ⟨hc.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hm),?_⟩
  let V := U.filter (fun p => p ∉ a)
  have h₁ : ∀ p ∈ V, p ∉ a := fun _ h => (mem_filter.mp h).2
  have h₂ : ∀ p ∈ V, ∃ c : ZMod q, T.g p = c • T.f p := by
    intro p hv
    obtain ⟨l,hl',hpl⟩ := hp _ (mem_filter.mp hv).1
    have hs' := T.onColumn (hl _ hl') (hh _ hl') hpl (h₁ _ hv) p hpl
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (inColumn.mp hs').2
    exact ⟨c,hc.symm⟩
  have h₃ := (richIncidence ((filter_subset _ _).trans hu)).trans (T.countBound hs.1 h₂ h₁)
  have h₄ : (V.card:ℝ) ≤ (q:ℝ)^2 := (Nat.cast_le.mpr (card_filter_le _ _)).trans hx
  have he : (U.card:ℝ) = (marks U a).card + (V.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=U) (fun p => p ∈ a)).symm
  have h₅ : t*(marks U a).card ≤ (q:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul ht (Nat.cast_le.mpr (marksBound ha U)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [he,mul_add]
  linarith [hs.2.2.1,mul_le_mul_of_nonneg_right hm (sq_nonneg (q:ℝ))]

theorem parallelPlane (ha : IsLine a) (hb : IsLine b)
    (h : ¬meetsAffine a b) (he : a.direction = b.direction) :
    Module.finrank (ZMod q) (a ⊔ b).direction = 2 := by
  obtain ⟨u,hu,_⟩ := linePair ha
  obtain ⟨v,hv,_⟩ := linePair hb
  have hh : v -ᵥ u ∉ a.direction :=
    fun e => h ⟨v,(AffineSubspace.vsub_right_mem_direction_iff_mem hu v).mp e,hv⟩
  have hn : v -ᵥ u ≠ 0 := fun e => hh (e.symm ▸ a.direction.zero_mem)
  let D := Submodule.span (ZMod q) {v -ᵥ u}
  rw [AffineSubspace.direction_sup hu hv,← he,sup_idem]
  have hu' := Submodule.finrank_sup_add_finrank_inf_eq a.direction D
  have hd : Module.finrank (ZMod q) D = 1 := finrank_span_singleton hn
  rw [ha,hd] at hu'
  apply le_antisymm ((Nat.le_add_right _ _).trans_eq hu')
  by_contra! hle
  have hr := Submodule.finrank_mono (show a.direction ≤ a.direction ⊔ D from le_sup_left)
  have heq : a.direction = a.direction ⊔ D :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left (le_antisymm hr (ha.symm ▸ Nat.le_of_lt_succ hle))
  exact hh ((show D ≤ a.direction by rw [heq];exact le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _)))

theorem meetsJoin (hl : IsLine l) (h : ¬meetsAffine a b)
    (hx : meetsAffine a l) (hy : meetsAffine b l) : l ≤ a ⊔ b := by
  obtain ⟨p,hp,hp'⟩ := hx
  obtain ⟨r,hr,hr'⟩ := hy
  have hn : p ≠ r := fun e => h ⟨p,hp,e.symm ▸ hr⟩
  exact throughTwo hl hp' hr' hn ((show a ≤ a ⊔ b from le_sup_left) hp)
    ((show b ≤ a ⊔ b from le_sup_right) hr)

theorem planeBound (hs : kakeyaSetup P L M ε) (_hm : 1 ≤ M) (hB : B ⊆ L)
    (hh : ∀ l ∈ B, l ≤ π) (hπ : Module.finrank (ZMod q) π.direction = 2)
    (hu : U ⊆ richPoints P L t) (hp : ∀ p ∈ U, ∃ l ∈ B, p ∈ l) :
    (B.card:ℝ) ≤ M*q ∧ t*U.card ≤ (4*M+1)*(q:ℝ)^2 := by
  have hw := hs.2.2.2.1 π hπ
  have hsub : B ⊆ L.filter (fun l => l ≤ π) :=
    fun l hl => mem_filter.mpr ⟨hB hl,hh l hl⟩
  have hp' : ∀ p ∈ U, p ∈ π := by
    intro x hx
    obtain ⟨l,hl,hxl⟩ := hp _ hx
    exact hh l hl hxl
  refine ⟨(Nat.cast_le.mpr (card_le_card hsub)).trans hw,?_⟩
  have he (l : SpaceFlat q) (hl : l ∈ L) :
      ((marks U l).card:ℝ) ≤ 1 + (if l ≤ π then (1:ℝ) else 0) * q := by
    split
    next =>
      rw [one_mul]
      exact (Nat.cast_le.mpr (marksBound (hs.1 _ hl) U)).trans (le_add_of_nonneg_left zero_le_one)
    next hn =>
      rw [zero_mul,add_zero]
      apply Nat.cast_le_one.mpr
      apply card_le_one_iff.mpr
      intro x y hx hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      by_contra hne
      exact hn (throughTwo (hs.1 _ hl) hx' hy' hne (hp' _ hx) (hp' _ hy))
  apply (richIncidence hu).trans
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul,sum_boole]
  unfold auditLinesInPlane at hw
  linarith [hs.2.2.1,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right _hm (sq_nonneg (q:ℝ)),sq_nonneg (q:ℝ)]

-- Cauchy-Schwarz for incidence counts, with diagonal terms retained.
theorem coverageCS {α β : Type} [DecidableEq α] (P : Finset α) (B : Finset β)
    (U : β → Finset α) (hU : ∀ l ∈ B, U l ⊆ P) :
    (∑ l ∈ B, ((U l).card:ℝ))^2 ≤
      (P.card:ℝ) * ∑ l ∈ B, ∑ k ∈ B, ((U l ∩ U k).card:ℝ) := by
  let hit (x : α) (l : β) := if x ∈ U l then (1:ℝ) else 0
  have he (l : β) (hl : l ∈ B) : (U l).card = ∑ x ∈ P, hit x l := by
    unfold hit
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (hU _ hl)]
  have hd (l k : β) (hl : l ∈ B) :
      ((U l ∩ U k).card:ℝ) = ∑ x ∈ P, hit x l * hit x k := by
    have hh (x : α) : hit x l * hit x k = if x ∈ U l ∩ U k then (1:ℝ) else 0 := by
      simp only [hit,mem_inter]
      split_ifs <;> simp_all
    simp_rw [hh]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (inter_subset_left.trans (hU _ hl))]
  have hx : (∑ l ∈ B, ∑ k ∈ B, ((U l ∩ U k).card:ℝ)) =
      ∑ x ∈ P, (∑ l ∈ B, hit x l)^2 := by
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm (s:=P)]
    apply sum_congr rfl
    intro l hl
    rw [sum_comm (s:=P)]
    exact sum_congr rfl (fun k _ => hd l k hl)
  rw [sum_congr rfl he,sum_comm,hx]
  exact sq_sum_le_card_mul_sum_sq

-- Each of the selected lines has many rich points. Two distinct
-- selected lines share at most one point.
theorem markMoment (U : Finset (SpacePoint q)) (hL : ∀ l ∈ B, IsLine l) :
    (markCount U B)^2 ≤ U.card * (B.card * ((q:ℝ)+B.card)) := by
  have hh := coverageCS U B (marks U) (fun _ _ => filter_subset _ _)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro l hl
  have he (k : SpaceFlat q) (hk : k ∈ B) :
      ((marks U l ∩ marks U k).card:ℝ) ≤ (if l=k then (q:ℝ) else 0) + 1 := by
    by_cases hne : l=k
    · subst k
      rw [inter_self,ite_eq_left rfl]
      exact (Nat.cast_le.mpr (marksBound (hL _ hl) U)).trans (le_add_of_nonneg_right zero_le_one)
    rw [ite_eq_right hne,zero_add]
    apply Nat.cast_le_one.mpr
    apply card_le_one_iff.mpr
    intro x y hx hy
    simp only [marks,mem_inter,mem_filter] at hx hy
    exact uniqueCrossing (hL _ hl) (hL _ hk) hne hx.1.2 hx.2.2 hy.1.2 hy.2.2
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left hl,sum_const,nsmul_eq_mul,mul_one]

theorem markLower (hB : B ⊆ richLines P L ((q:ℝ)/M))
    (hu : ∀ l ∈ B, ∀ p ∈ P, p ∈ l → p ∈ U) :
    (B.card:ℝ) * (q/M) ≤ markCount U B := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro l hl
  have hh : marks P l ⊆ marks U l := by
    intro x hx
    obtain ⟨hp,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hu _ hl _ hp hx,hx⟩
  exact (mem_filter.mp (hB hl)).2.trans (Nat.cast_le.mpr (card_le_card hh))

theorem geometryBound (ha : IsLine a) (hb : IsLine b) (hd : IsLine d)
    (hab : ¬meetsAffine a b) (had : ¬meetsAffine a d) (hbd : ¬meetsAffine b d)
    (hs : kakeyaSetup P L M ε) (hm : 1 ≤ M) (hB : B ⊆ L) (hh : ∀ l ∈ B, crosses a b d l)
    (hu : U ⊆ richPoints P L t) (hp : ∀ p ∈ U, ∃ l ∈ B, p ∈ l) (ht : t ≤ q) :
    (B.card:ℝ) ≤ M*q ∧ t*U.card ≤ (4*M+1)*(q:ℝ)^2 := by
  by_cases hab' : a.direction=b.direction
  · exact planeBound hs hm hB (fun l hl => meetsJoin (hs.1 l (hB hl)) hab
      (hh _ hl).1 (hh _ hl).2.1) (parallelPlane ha hb hab hab') hu hp
  by_cases had' : a.direction=d.direction
  · exact planeBound hs hm hB (fun l hl => meetsJoin (hs.1 l (hB hl)) had
      (hh _ hl).1 (hh _ hl).2.2) (parallelPlane ha hd had had') hu hp
  by_cases hbd' : b.direction=d.direction
  · exact planeBound hs hm hB (fun l hl => meetsJoin (hs.1 l (hB hl)) hbd
      (hh _ hl).2.1 (hh _ hl).2.2) (parallelPlane hb hd hbd hbd') hu hp
  obtain ⟨T⟩ := buildFrame ha hb hd hab had hbd hab' had' hbd'
  exact T.skewBound ha hb hs hm hB hh hu hp ht

noncomputable def regConstant (M : ℝ) := M^3*(1+M)*(4*M+1)

theorem regLarge (h : 1 ≤ M) : 1 ≤ regConstant M :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ h) (by linarith)) (by linarith)

theorem densityStep {r b u i M : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hu : 0 ≤ u) (hm : 0 < M)
    (hsize : b ≤ M*r) (hl : b*(r/M) ≤ i)
    (hq : i^2 ≤ u*(b*(r+b))) :
    b*r ≤ M^2*(1+M)*u := by
  rcases hb.eq_or_lt with he|he
  · rw [← he,zero_mul];positivity
  apply le_of_mul_le_mul_right _ (show 0 < b*r/M^2 by positivity)
  calc
    _ = (b*(r/M))^2 := by ring
    _ ≤ i^2 := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ u*(b*(r+b)) := hq
    _ ≤ u*(b*(r+M*r)) := by gcongr
    _ = _ := by field_simp

theorem regEstimate {r b u i M ε : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hm : 1 ≤ M) (he : 0 < ε) (hsize : b ≤ M*r) (hl : b*(r/M) ≤ i)
    (hq : i^2 ≤ u*(b*(r+b)))
    (hf : r^((1:ℝ)/2-ε)/M*u ≤ (4*M+1)*r^2) :
    b ≤ regConstant M * r^((1:ℝ)/2+regConstant M*ε) := by
  have hp : 0 < r := by linarith
  have hv : 0 < M := by linarith
  have hc := regLarge hm
  apply le_trans (b:=regConstant M*r^((1:ℝ)/2+ε))
  · apply le_of_mul_le_mul_right _ (show 0 < r*r^((1:ℝ)/2-ε) by positivity)
    calc
      _ = b*r*r^((1:ℝ)/2-ε) := by ring
      _ ≤ M^2*(1+M)*u*r^((1:ℝ)/2-ε) :=
        mul_le_mul_of_nonneg_right (densityStep hp hb hu hv hsize hl hq) (by positivity)
      _ = M^3*(1+M)*(r^((1:ℝ)/2-ε)/M*u) := by field_simp
      _ ≤ M^3*(1+M)*((4*M+1)*r^2) := by gcongr
      _ = regConstant M*r*(r^((1:ℝ)/2+ε)*r^((1:ℝ)/2-ε)) := by
        rw [← Real.rpow_add hp,show (1:ℝ)/2+ε+(1/2-ε)=1 by ring,Real.rpow_one,regConstant]
        ring
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
    (by nlinarith only [hc,he])) (zero_le_one.trans hc)

theorem prove_claim_18 : Audit.A3749.claim_18 := by
  intro M hm
  refine ⟨regConstant M,1,lt_of_lt_of_le zero_lt_one (regLarge hm),one_pos,?_⟩
  intro q _ ε he _ P L hs P₁ L₁ a b d ha hb hd hab had hbd
  let t := (q:ℝ)^((1:ℝ)/2-ε)/M
  let B := L₁.filter (crosses a b d)
  let U := P₁.filter (fun x => ∃ l ∈ B, x ∈ l)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le
  have ht : t ≤ q := by
    unfold t
    apply le_trans (div_le_self (by positivity) hm)
    exact (Real.rpow_le_rpow_of_exponent_le hq (by linarith : (1:ℝ)/2-ε ≤ 1)).trans_eq (Real.rpow_one _)
  have hB : B ⊆ L₁ := filter_subset _ _
  have hl : B ⊆ L := hB.trans (filter_subset _ _)
  obtain ⟨hc,hf⟩ := geometryBound ha hb hd hab had hbd hs hm hl
    (fun _ h => (mem_filter.mp h).2) (show U ⊆ richPoints P L t from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) ht
  have hlow := markLower (U:=U) (P:=P₁) (L:=L) (M:=M) hB
    (fun l h p hp hx => mem_filter.mpr ⟨hp,l,h,hx⟩)
  have hsq := markMoment U (B:=B) (fun l h => hs.1 _ (hl h))
  have hset : {l ∈ (L₁ : Set (SpaceFlat q)) | meetsAffine a l ∧ meetsAffine b l ∧ meetsAffine d l}
      = (B : Set (SpaceFlat q)) := by
    ext l
    simp only [B,Set.mem_ofPred_eq,mem_coe,mem_filter,crosses]
  rw [hset,Set.ncard_coe_finset]
  exact regEstimate hq (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm he hc hlow hsq hf

end Sub.S8263
