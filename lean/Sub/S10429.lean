import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10429

open Audit.A8255 Finset
open scoped Classical


-- Each non-stem points along each strip to the next stem. We need only the
-- local equations below, and a strictly increasing height for both axes.
structure Guide where
  ht : Cell → ℕ
  own : Bool → Cell → Cell

structure Correct (F : Fish) (r : Guide) : Prop where
  inside : F.filled ⊆ F.cells
  owns : ∀ b, ∀ x ∈ F.cells, r.own b x ∈ F.cells
  fixed : ∀ b, ∀ x ∈ stems F, r.own b x = x
  step : ∀ {b x y}, (x,y) ∈ bonds F b →
    x ∈ F.cells ∧ y ∈ F.cells ∧ r.ht x < r.ht y ∧
    (x ∉ stems F → r.own b x = r.own b y)

def Back (F : Fish) (r : Guide) (b : Bool) (x : Cell) :=
  (∀ u v, (u,v) ∈ bonds F b → u ∈ stems F → r.own b v ≠ x) ∧
  (x ∉ src (bonds F (!b)) → x ∉ dst (bonds F b))

def posD (b : Bool) : Dir := if b then .N else .E
def negD (b : Bool) : Dir := if b then .S else .W

def Gap (F : Fish) (r : Guide) (x : Cell) : Dir → Prop
  | .N => x ∉ src (bonds F true)
  | .E => x ∉ src (bonds F false)
  | .S => Back F r true x
  | .W => Back F r false x

structure Grows (F G : Fish) (r s : Guide) (w y : Cell) (d : Dir) : Prop where
  ok : Correct G s
  fresh : y ∉ F.cells
  more : stems G = insert y (stems F)
  keep : ∀ x ∈ stems F, ∀ e, (x = w → e ≠ d) → Gap F r x e → Gap G s x e
  born : ∀ e, e ≠ opp d → Gap G s y e

variable {F G : Fish} {r s : Guide} {b a : Bool} {x y z w q : Cell} {g : Cell → Cell}

theorem cellOf (h : x ∈ stems F) : x ∈ F.cells := (mem_sdiff.mp h).1

theorem front (p : Correct F r) (hx : x ∈ stems F) (k : Back F r b x)
    (e : reach F b y x) : r.own b y = x := by
  suffices ∀ v, reach F b y v → r.own b v = x → r.own b y = x from
    this x e (p.fixed b x hx)
  intro v h
  induction h with
  | refl => exact id
  | @tail u v _ f ih =>
    intro eq
    exact ih (((p.step f).2.2.2 (fun hu => k.1 u v f hu eq)).trans eq)

theorem frontUnique (p : Correct F r) (hx : x ∈ stems F) (k : Back F r b x)
    (e : reach F b y x) (hy : y ∈ stems F) : y = x :=
  (p.fixed b y hy).symm.trans (front p hx k e)

theorem lastFree (h : x ∉ src (bonds F b)) (e : reach F b x y) : y=x := by
  induction e with
  | refl => rfl
  | tail _ f ih => subst_vars; exact (h (inSrc f)).elim

theorem firstFree (h : x ∉ dst (bonds F b)) (e : reach F b y x) : y=x := by
  cases e with
  | refl => rfl
  | tail _ f => exact (h (dstOf f)).elim

theorem rises (p : Correct F r) (e : reach F b x y) : r.ht x ≤ r.ht y := by
  induction e with
  | refl => exact le_rfl
  | tail _ f ih => exact ih.trans (p.step f).2.2.1.le

theorem gapPos : Gap F r x (posD b) ↔ x ∉ src (bonds F b) := by cases b <;> rfl
theorem gapNeg : Gap F r x (negD b) ↔ Back F r b x := by cases b <;> rfl
theorem eachDir (e : Dir) : (∃ b, e = posD b) ∨ (∃ b, e = negD b) := by
  cases e
  · exact .inl ⟨true,rfl⟩
  · exact .inl ⟨false,rfl⟩
  · exact .inr ⟨true,rfl⟩
  · exact .inr ⟨false,rfl⟩

theorem splitB (a b : Bool) : a = b ∨ a = (!b) := by cases a <;> cases b <;> decide

theorem noSrc {B : Bonds} : x ∉ src B ↔ ∀ y, (x,y) ∉ B := by
  constructor
  · exact fun h _ e => h (inSrc e)
  intro h e
  obtain ⟨⟨u,v⟩,m,t⟩ := mem_image.mp e
  change u=x at t
  subst u
  exact h v m

theorem noDst {B : Bonds} : x ∉ dst B ↔ ∀ y, (y,x) ∉ B := by
  constructor
  · exact fun h _ e => h (dstOf e)
  intro h e
  obtain ⟨⟨u,v⟩,m,t⟩ := mem_image.mp e
  change v=x at t
  subst v
  exact h u m

theorem singleEdge :
    (x,z) ∈ bonds (single F w y a) b ↔
      (x,z) ∈ bonds F b ∨ b=a ∧ x=w ∧ z=y := by
  cases a <;> cases b <;> simp [bonds,single,or_comm]

theorem singleCells : (single F w y a).cells = insert y F.cells := by cases a <;> rfl

theorem singleGrows (p : Correct F r) (hw : w ∈ stems F) (hy : y ∉ F.cells) (a : Bool) :
    ∃ s, Grows F (single F w y a) r s w y (posD a) := by
  let G := single F w y a
  let s : Guide := ⟨fun u => if u=y then r.ht w+1 else r.ht u,
    fun b u => if u=y then y else r.own b u⟩
  have ne : ∀ u ∈ F.cells, u≠y := fun _ hu eq => hy (eq ▸ hu)
  have keep : ∀ b, ∀ u ∈ F.cells, s.own b u = r.own b u := by
    intro b u hu
    simp [s,ne u hu]
  have sub : F.cells ⊆ G.cells := by
    unfold G
    rw [singleCells]
    exact subset_insert _ _
  have fill : G.filled = F.filled := by unfold G; cases a <;> rfl
  have more : stems G = insert y (stems F) := by
    have notF : y ∉ F.filled := fun h => hy (p.inside h)
    ext u
    rw [stems,fill,show G.cells = _ from singleCells]
    by_cases e : u=y
    · subst u; simp [notF]
    simp [e,stems]
  have old : ∀ u ∈ F.cells, u ∈ stems G ↔ u ∈ stems F := by
    intro u hu
    simp [more,ne u hu]
  have noOther : ∀ b, y ∉ src (bonds G b) := by
    intro b
    refine noSrc.mpr fun v h => ?_
    rcases singleEdge.mp h with e|⟨_,e,_⟩
    · exact hy (p.step e).1
    exact ne _ (cellOf hw) e.symm
  refine ⟨s,?_,hy,more,?_,?_⟩
  · refine ⟨by rw [fill]; exact p.inside.trans sub,?_,?_,?_⟩
    · intro b u hu
      rw [singleCells] at hu
      rcases mem_insert.mp hu with h|h
      · subst u; simp [s,singleCells]
      rw [keep b u h]
      exact sub (p.owns b u h)
    · intro b u hu
      rw [more] at hu
      rcases mem_insert.mp hu with h|h
      · subst u; simp [s]
      exact (keep b u (cellOf h)).trans (p.fixed b u h)
    intro b u v e
    rcases singleEdge.mp e with m|⟨rfl,rfl,rfl⟩
    · obtain ⟨hu,hv,hlt,st⟩ := p.step m
      refine ⟨sub hu,sub hv,by simpa [s,ne u hu,ne v hv] using hlt,?_⟩
      intro hn
      rw [keep b u hu,keep b v hv]
      exact st (fun h => hn ((old u hu).mpr h))
    refine ⟨sub (cellOf hw),by rw [singleCells]; simp,by simp [s,ne u (cellOf hw)],?_⟩
    exact fun hn => (hn ((old u (cellOf hw)).mpr hw)).elim
  · intro x hx e diff before
    rcases eachDir e with ⟨b,rfl⟩|⟨b,rfl⟩
    · rw [gapPos] at before ⊢
      refine noSrc.mpr fun v h => ?_
      rcases singleEdge.mp h with m|⟨rfl,t,_⟩
      · exact before (inSrc m)
      exact diff t rfl
    rw [gapNeg] at before ⊢
    constructor
    · intro u v h hu eq
      rcases singleEdge.mp h with m|⟨_,_,rfl⟩
      · rw [keep b v (p.step m).2.1] at eq
        exact before.1 u v m ((old u (p.step m).1).mp hu) eq
      exact ne x (cellOf hx) (by simpa [s] using eq.symm)
    intro free
    have f : x ∉ src (bonds F (!b)) :=
      noSrc.mpr fun v h => free (inSrc (singleEdge.mpr (.inl h)))
    refine noDst.mpr fun v h => ?_
    rcases singleEdge.mp h with m|⟨_,_,t⟩
    · exact before.2 f (dstOf m)
    exact ne x (cellOf hx) t
  intro e good
  rcases eachDir e with ⟨b,rfl⟩|⟨b,rfl⟩
  · exact gapPos.mpr (noOther b)
  have diff : b ≠ a := by
    intro t
    subst b
    cases a <;> exact good rfl
  refine gapNeg.mpr ⟨?_,?_⟩
  · intro u v h hu eq
    rcases singleEdge.mp h with m|⟨t,_⟩
    · rw [keep b v (p.step m).2.1] at eq
      -- Owners of old cells must be old cells.
      exact hy (eq ▸ p.owns b v (p.step m).2.1)
    exact diff t
  intro _
  refine noDst.mpr fun v h => ?_
  rcases singleEdge.mp h with m|⟨t,_⟩
  · exact hy (p.step m).2.1
  exact diff t


-- The segment is duplicated in direction a. Its new endpoint g q
-- precedes the parent w on the transverse strip.
structure Cut (F : Fish) (r : Guide) (w q : Cell) (a : Bool) (g : Cell → Cell) : Prop where
  ok : Correct F r
  tip : q ∈ roots F (!a)
  path : reach F (!a) q w
  parent : w ∈ stems F
  space : Back F r (!a) w
  inj : Set.InjOn g (↑(segmentTo F a q) : Set Cell)
  apart : Disjoint F.cells ((segmentTo F a q).image g)


theorem Cut.endMem (c : Cut F r w q a g) : q ∈ segmentTo F a q :=
  mem_filter.mpr ⟨(mem_sdiff.mp c.tip).1,Relation.ReflTransGen.refl⟩

theorem Cut.fresh (c : Cut F r w q a g) {u : Cell} (hu : u ∈ segmentTo F a q) : g u ∉ F.cells :=
  fun h => disjoint_left.mp c.apart h (mem_image_of_mem _ hu)

theorem Cut.neq (c : Cut F r w q a g) {u v : Cell} (hu : u ∈ segmentTo F a q) (hv : v ∈ F.cells) : g u ≠ v :=
  fun h => c.fresh hu (h.symm ▸ hv)

theorem Cut.more (c : Cut F r w q a g) : stems (duplicate F a q g) = insert (g q) (stems F) := by
  have mf : g q ∉ (segmentTo F a q |>.erase q).image g := by
    intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact (mem_erase.mp hu).1 (c.inj (mem_erase.mp hu).2 c.endMem he)
  have old : ∀ u ∈ F.cells, u ∉ (segmentTo F a q |>.erase q).image g := by
    intro u hu h
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    exact c.neq (mem_erase.mp hv).2 hu eq
  ext u
  simp only [stems,duplicate,mem_sdiff,mem_union,mem_insert]
  constructor
  · rintro ⟨h|h,hf⟩
    · exact .inr ⟨h,fun t => hf (.inl t)⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    by_cases e : v=q
    · exact .inl (congrArg g e)
    exact (hf (.inr (mem_image_of_mem _ (mem_erase.mpr ⟨e,hv⟩)))).elim
  rintro (e|⟨h,n⟩)
  · subst u
    exact ⟨.inr (mem_image_of_mem _ c.endMem),not_or.mpr
      ⟨fun hf => c.fresh c.endMem (c.ok.inside hf),mf⟩⟩
  exact ⟨.inl h,not_or.mpr ⟨n,old _ h⟩⟩

theorem Cut.oldStem (c : Cut F r w q a g) {u : Cell} (hu : u ∈ F.cells) :
    u ∈ stems (duplicate F a q g) ↔ u ∈ stems F := by
  rw [c.more,mem_insert,or_iff_right (c.neq c.endMem hu).symm]

theorem Cut.newStem (c : Cut F r w q a g) {u : Cell} (hu : u ∈ segmentTo F a q) :
    g u ∈ stems (duplicate F a q g) ↔ u=q := by
  rw [c.more,mem_insert,or_iff_left (fun h => c.fresh hu (cellOf h))]
  exact ⟨fun e => c.inj hu c.endMem e,congrArg g⟩

theorem Cut.segmentEnd (c : Cut F r w q a g) {u v : Cell} (_hu : u ∈ segmentTo F a q)
    (hv : v ∈ segmentTo F a q) (e : (u,v) ∈ bonds F a) : u ≠ q := by
  intro t
  subst u
  exact not_lt_of_ge (rises c.ok (mem_filter.mp hv).2) (c.ok.step e).2.2.1

theorem Cut.noIncoming (c : Cut F r w q a g) {u : Cell} (e : (u,q) ∈ bonds F (!a)) : False :=
  (mem_sdiff.mp c.tip).2 (dstOf e)

theorem along {u v : Cell} :
    (u,v) ∈ bonds (duplicate F a q g) a ↔ (u,v) ∈ bonds F a ∨
      ∃ i ∈ segmentTo F a q, ∃ j ∈ segmentTo F a q,
        (i,j) ∈ bonds F a ∧ g i=u ∧ g j=v := by
  have h : bonds (duplicate F a q g) a = copied (bonds F a) (segmentTo F a q) g := by
    cases a <;> rfl
  rw [h,copied,mem_union,mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨⟨i,j⟩,m,hij⟩
    obtain ⟨he,hi,hj⟩ := mem_filter.mp m
    exact ⟨i,hi,j,hj,he,(Prod.mk.inj hij).1,(Prod.mk.inj hij).2⟩
  rintro ⟨i,hi,j,hj,he,rfl,rfl⟩
  exact ⟨(i,j),mem_filter.mpr ⟨he,hi,hj⟩,rfl⟩

theorem across {u v : Cell} :
    (u,v) ∈ bonds (duplicate F a q g) (!a) ↔
      ((u,v) ∈ bonds F (!a) ∧ v ∉ segmentTo F a q) ∨
      (∃ j ∈ segmentTo F a q, (u,j) ∈ bonds F (!a) ∧ g j=v) ∨
      (v ∈ segmentTo F a q ∧ g v=u) := by
  have h : bonds (duplicate F a q g) (!a) =
      redirected (bonds F (!a)) (segmentTo F a q) g := by cases a <;> rfl
  rw [h,redirected,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨⟨i,j⟩,e,t⟩|⟨i,m,t⟩)
    · obtain ⟨rfl,jv⟩ := Prod.mk.inj t
      by_cases hj : j ∈ segmentTo F a q
      · exact .inr (.inl ⟨j,hj,e,by simpa [hj] using jv⟩)
      have : j=v := by simpa [hj] using jv
      rw [← this]
      exact .inl ⟨e,hj⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    exact .inr (.inr ⟨m,rfl⟩)
  rintro (⟨e,hv⟩|⟨j,hj,e,rfl⟩|⟨m,rfl⟩)
  · exact .inl ⟨(u,v),e,by simp [hv]⟩
  · exact .inl ⟨(u,j),e,by simp [hj]⟩
  exact .inr ⟨v,m,rfl⟩


-- Double old heights and place the copy of u one step before u.
-- This rank separates all old, copied and redirected edges.
structure Lifted (F : Fish) (r s : Guide) (q : Cell) (a : Bool) (g : Cell → Cell) : Prop where
  htOld : ∀ x ∈ F.cells, s.ht x = 2*r.ht x+1
  htNew : ∀ x ∈ segmentTo F a q, s.ht (g x) = 2*r.ht x
  old : ∀ b, ∀ x ∈ F.cells, s.own b x = r.own b x
  along : ∀ x ∈ segmentTo F a q, s.own a (g x) = g q
  across : ∀ x ∈ segmentTo F a q,
    s.own (!a) (g x) = if x=q then g q else r.own (!a) x


theorem Cut.liftGuide (c : Cut F r w q a g) : ∃ s, Lifted F r s q a g := by
  let inv := Function.invFunOn g (↑(segmentTo F a q) : Set Cell)
  have gi : ∀ u ∈ segmentTo F a q, inv (g u) = u := fun _ h => c.inj.leftInvOn_invFunOn h
  refine ⟨⟨fun u => if u ∈ F.cells then 2*r.ht u+1 else 2*r.ht (inv u),
    fun b u => if u ∈ F.cells then r.own b u else
      if b=a then g q else if inv u=q then g q else r.own b (inv u)⟩,?_,?_,?_,?_,?_⟩
  · intro u h; simp [h]
  · intro u h; simp [c.fresh h,gi u h]
  · intro b u h; simp [h]
  · intro u h; simp [c.fresh h]
  intro u h; simp [c.fresh h,gi u h]

theorem Cut.correct (c : Cut F r w q a g) (l : Lifted F r s q a g) : Correct (duplicate F a q g) s := by
  have old : ∀ u ∈ F.cells, u ∈ (duplicate F a q g).cells :=
    fun _ h => mem_union_left _ h
  have new : ∀ u ∈ segmentTo F a q, g u ∈ (duplicate F a q g).cells :=
    fun _ h => mem_union_right _ (mem_image_of_mem g h)
  have stay : ∀ b u v, (u,v) ∈ bonds F b →
      u ∈ (duplicate F a q g).cells ∧ v ∈ (duplicate F a q g).cells ∧ s.ht u < s.ht v ∧
      (u ∉ stems (duplicate F a q g) → s.own b u = s.own b v) := by
    intro b u v h
    obtain ⟨hu,hv,lt,eq⟩ := c.ok.step h
    rw [l.htOld u hu,l.htOld v hv,c.oldStem hu,l.old b u hu,l.old b v hv]
    exact ⟨old _ hu,old _ hv,by omega,eq⟩
  constructor
  · intro u h
    rcases mem_union.mp h with t|t
    · exact old _ (c.ok.inside t)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp t
    exact new _ (mem_erase.mp hv).2
  · intro b u h
    rcases mem_union.mp h with t|t
    · rw [l.old b u t]; exact old _ (c.ok.owns b u t)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp t
    rcases splitB b a with rfl|rfl
    · rw [l.along v hv]
      exact new _ c.endMem
    rw [l.across v hv]
    split
    · exact new _ c.endMem
    exact old _ (c.ok.owns _ v (mem_filter.mp hv).1)
  · intro b u h
    rw [c.more] at h
    rcases mem_insert.mp h with t|t
    · subst u
      rcases splitB b a with rfl|rfl
      · exact l.along _ c.endMem
      rw [l.across _ c.endMem,ite_eq_left rfl]
    rw [l.old _ _ (cellOf t)]
    exact c.ok.fixed _ _ t
  intro b u v h
  rcases splitB b a with eq|eq
  · subst b
    rcases along.mp h with m|⟨i,hi,j,hj,e,rfl,rfl⟩
    · exact stay _ _ _ m
    rw [l.htNew i hi,l.htNew j hj,l.along _ hi,l.along _ hj]
    have := (c.ok.step e).2.2.1
    exact ⟨new _ hi,new _ hj,by omega,fun _ => rfl⟩
  subst b
  rcases across.mp h with ⟨m,_⟩|⟨j,hj,e,rfl⟩|⟨hv,rfl⟩
  · exact stay _ _ _ m
  · obtain ⟨hu,_,lt,t⟩ := c.ok.step e
    have ne : j≠q := by intro eq; subst j; exact c.noIncoming e
    rw [l.htOld u hu,l.htNew j hj,c.oldStem hu,l.old _ _ hu,l.across _ hj,ite_eq_right ne]
    exact ⟨old _ hu,new _ hj,by omega,t⟩
  have t := (mem_filter.mp hv).1
  rw [l.htNew v hv,l.htOld _ t,c.newStem hv,l.across _ hv,l.old _ v t]
  exact ⟨new _ hv,old _ t,by omega,fun ne => ite_eq_right ne⟩

theorem Cut.oldSrc (c : Cut F r w q a g) (hx : x ∈ F.cells) (b : Bool) :
    x ∉ src (bonds (duplicate F a q g) b) ↔ x ∉ src (bonds F b) := by
  rw [noSrc,noSrc]
  rcases splitB b a with e|e <;> subst b
  · constructor
    · exact fun f u h => f u (along.mpr (.inl h))
    intro f u h
    rcases along.mp h with t|⟨i,hi,j,_,_,eq,_⟩
    · exact f u t
    exact c.neq hi hx eq
  constructor
  · intro f u h
    by_cases m : u ∈ segmentTo F a q
    · exact f (g u) (across.mpr (.inr (.inl ⟨u,m,h,rfl⟩)))
    exact f u (across.mpr (.inl ⟨h,m⟩))
  intro f u h
  rcases across.mp h with ⟨t,_⟩|⟨i,_,t,_⟩|⟨m,eq⟩
  · exact f u t
  · exact f i t
  exact c.neq m hx eq

theorem Cut.oldBack (c : Cut F r w q a g) (l : Lifted F r s q a g) (hx : x ∈ stems F) (b : Bool)
    (diff : x=w → negD b ≠ negD (!a)) (k : Back F r b x) :
    Back (duplicate F a q g) s b x := by
  rcases splitB b a with e|e <;> subst b
  · constructor
    · intro u v h hu eq
      rcases along.mp h with t|⟨i,hi,j,hj,m,rfl,rfl⟩
      · rw [l.old _ v (c.ok.step t).2.1] at eq
        exact k.1 u v t ((c.oldStem (c.ok.step t).1).mp hu) eq
      exact c.segmentEnd hi hj m ((c.newStem hi).mp hu)
    intro free
    have f := (c.oldSrc (cellOf hx) _).mp free
    refine noDst.mpr fun u h => ?_
    rcases along.mp h with t|⟨i,_,j,hj,_,_,eq⟩
    · exact k.2 f (dstOf t)
    exact c.neq hj (cellOf hx) eq
  have ne : x ≠ w := fun t => diff t rfl
  have no : ¬reach F (!a) q x :=
    fun h => ne ((front c.ok hx k h).symm.trans (front c.ok c.parent c.space c.path))
  constructor
  · intro u v h hu eq
    rcases across.mp h with ⟨t,_⟩|⟨j,hj,t,rfl⟩|⟨hv,rfl⟩
    · rw [l.old _ v (c.ok.step t).2.1] at eq
      exact k.1 u v t ((c.oldStem (c.ok.step t).1).mp hu) eq
    · have jn : j≠q := by intro z; subst j; exact c.noIncoming t
      rw [l.across j hj,ite_eq_right jn] at eq
      exact k.1 u j t ((c.oldStem (c.ok.step t).1).mp hu) eq
    have t := (c.newStem hv).mp hu
    rw [l.old _ v (mem_filter.mp hv).1,t] at eq
    exact ne (eq.symm.trans (front c.ok c.parent c.space c.path))
  intro free
  have f := (c.oldSrc (cellOf hx) _).mp free
  refine noDst.mpr fun u h => ?_
  rcases across.mp h with ⟨t,_⟩|⟨j,hj,_,eq⟩|⟨hv,_⟩
  · exact k.2 f (dstOf t)
  · exact c.neq hj (cellOf hx) eq
  rw [Bool.not_not] at f
  have t : q=x := lastFree f (mem_filter.mp hv).2
  exact no (t ▸ Relation.ReflTransGen.refl)




theorem Cut.newBack (c : Cut F r w q a g) (l : Lifted F r s q a g) (b : Bool) :
    Back (duplicate F a q g) s b (g q) := by
  have no : ∀ d, ∀ v ∈ F.cells, s.own d v ≠ g q := by
    intro d v h
    rw [l.old d v h]
    exact (c.neq c.endMem (c.ok.owns d v h)).symm
  rcases splitB b a with e|e <;> subst b
  · constructor
    · intro u v h hu
      rcases along.mp h with m|⟨i,hi,j,hj,t,rfl,rfl⟩
      · exact no _ _ (c.ok.step m).2.1
      exact (c.segmentEnd hi hj t ((c.newStem hi).mp hu)).elim
    intro f
    exact (f (inSrc (across.mpr (.inr (.inr ⟨c.endMem,rfl⟩))))).elim
  constructor
  · intro u v h _
    rcases across.mp h with ⟨t,_⟩|⟨j,hj,t,rfl⟩|⟨hv,_⟩
    · exact no _ _ (c.ok.step t).2.1
    · have jn : j ≠ q := by intro e; subst j; exact c.noIncoming t
      rw [l.across _ hj,ite_eq_right jn]
      exact (c.neq c.endMem (c.ok.owns _ j (c.ok.step t).2.1)).symm
    exact no _ _ (mem_filter.mp hv).1
  intro _
  refine noDst.mpr fun u h => ?_
  rcases across.mp h with ⟨t,_⟩|⟨j,hj,t,eq⟩|⟨hv,_⟩
  · exact c.fresh c.endMem (c.ok.step t).2.1
  · have jv := c.inj hj c.endMem eq
    subst j
    exact c.noIncoming t
  exact c.fresh c.endMem (mem_filter.mp hv).1

theorem Cut.grows (c : Cut F r w q a g) : ∃ s, Grows F (duplicate F a q g) r s w (g q) (negD (!a)) := by
  obtain ⟨s,l⟩ := c.liftGuide
  refine ⟨s,c.correct l,c.fresh c.endMem,c.more,?_,?_⟩
  · intro x hx e t h
    rcases eachDir e with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact gapPos.mpr ((c.oldSrc (cellOf hx) _).mpr (gapPos.mp h))
    exact gapNeg.mpr (c.oldBack l hx b t (gapNeg.mp h))
  intro e ne
  rcases eachDir e with ⟨b,rfl⟩|⟨b,rfl⟩
  · have eq : b=a := by
      rcases splitB b a with t|t
      · exact t
      subst b
      cases a <;> exact (ne rfl).elim
    subst b
    refine gapPos.mpr (noSrc.mpr fun u h => ?_)
    rcases along.mp h with t|⟨i,hi,j,hj,t,eq,_⟩
    · exact c.fresh c.endMem (c.ok.step t).1
    exact c.segmentEnd hi hj t (c.inj hi c.endMem eq)
  exact gapNeg.mpr (c.newBack l b)


theorem dupGrows (p : Correct F r) (hw : w ∈ stems F)
    (k : Back F r (!a) w) (du : duplicateAt F G w y a) :
    ∃ s, Grows F G r s w y (negD (!a)) := by
  obtain ⟨q,hq,e,g,inj,dj,rfl,rfl⟩ := du
  exact (show Cut F r w q a g from ⟨p,hq,e,hw,k,inj,dj⟩).grows

theorem advance {d : Dir} {t u : Scene} {v : Route}
    (p : Correct t.net r) (hw : t.cell v ∈ stems t.net) (k : Gap t.net r (t.cell v) d)
    (m : moveD t u v d) :
    ∃ y s, u.cell=Function.update t.cell (v++[d]) y ∧ Grows t.net u.net r s (t.cell v) y d := by
  obtain ⟨y,h,step⟩ := m
  suffices ∃ s, Grows t.net u.net r s (t.cell v) y d by
    obtain ⟨s,gs⟩ := this
    exact ⟨y,s,h,gs⟩
  cases d
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y true at step
    rw [step.2]
    exact singleGrows p hw step.1 true
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y false at step
    rw [step.2]
    exact singleGrows p hw step.1 false
  · exact dupGrows (a:=false) p hw k step
  exact dupGrows (a:=true) p hw k step


-- A route has exactly the potential children whose letters do not
-- point back to its parent. Record every such unused side.
def allowedDir (v : Route) (e : Dir) := ∀ d, v.getLast? = some d → e ≠ opp d

theorem allowedOfGood {v : Route} {e : Dir} (h : goodRoute (v++[e])) : allowedDir v e := by
  intro d t
  cases v with
  | nil => simp at t
  | cons i l =>
    have n := (admissSnoc i l e).mp h
    cases l with
    | nil => simp at t; subst d; exact n.2
    | cons j l =>
      have t' : (j::l).getLast? = some d := by simpa using t
      simpa [t'] using n.2

structure StateD (T : Trace) (t : Scene) (r : Guide) : Prop where
  ok : Correct t.net r
  bij : Set.BijOn t.cell (↑T : Set Route) ↑(stems t.net)
  gaps : ∀ v ∈ T, ∀ e, allowedDir v e → v++[e] ∉ T → Gap t.net r (t.cell v) e

variable {T : Trace} {t u : Scene} {v : Route} {e : Dir}

theorem startD : ∃ r, StateD {[]} firstScene r := by
  refine ⟨⟨fun _ => 0,fun _ x => x⟩,?_,?_,?_⟩
  · constructor
    · simp [firstScene,seed]
    · exact fun _ _ h => h
    · exact fun _ _ _ => rfl
    intro b x y h; cases b <;> simp [bonds,firstScene,seed] at h
  · simp [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn,firstScene,stems,seed]
  intro v hv d _ _
  cases d <;> simp [Gap,Back,bonds,src,dst,firstScene,seed]

theorem StateD.add (h : StateD T t r) (hv : v ∈ T) (ok : goodRoute (v++[e]))
    (new : v++[e] ∉ T) (m : moveD t u v e) : ∃ s, StateD (insert (v++[e]) T) u s := by
  obtain ⟨y,s,eq,grow⟩ := advance h.ok (h.bij.mapsTo hv)
    (h.gaps v hv e (allowedOfGood ok) new) m
  have fresh : u.cell (v++[e])=y := by rw [eq]; simp
  have old : ∀ j ∈ T, u.cell j = t.cell j := by
    intro j hj
    have ne : j ≠ v++[e] := fun t => new (t ▸ hj)
    rw [eq,Function.update_of_ne ne]
  have ne : ∀ j ∈ T, u.cell j ≠ y := by
    intro j hj
    rw [old j hj]
    exact fun t => grow.fresh (t ▸ cellOf (h.bij.mapsTo hj))
  refine ⟨s,grow.ok,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    change u.cell i ∈ stems u.net
    rw [grow.more]
    rcases mem_insert.mp hi with eq|hi
    · rw [eq,fresh]; exact mem_insert_self _ _
    rw [old i hi]
    exact mem_insert_of_mem (h.bij.mapsTo hi)
  · intro i hi j hj t
    rcases mem_insert.mp hi with eq|hi <;> rcases mem_insert.mp hj with eq'|hj
    · exact eq.trans eq'.symm
    · rw [eq,fresh] at t; exact (ne j hj t.symm).elim
    · rw [eq',fresh] at t; exact (ne i hi t).elim
    rw [old i hi,old j hj] at t
    exact h.bij.injOn hi hj t
  · intro x hx
    change x ∈ stems u.net at hx
    rw [grow.more] at hx
    rcases mem_insert.mp hx with xy|hx
    · exact ⟨_,mem_insert_self _ _,fresh.trans xy.symm⟩
    obtain ⟨i,hi,ei⟩ := h.bij.surjOn hx
    exact ⟨i,mem_insert_of_mem hi,(old i hi).trans ei⟩
  intro i hi d allow missing
  rcases mem_insert.mp hi with eq|hi
  · subst i
    rw [fresh]
    exact grow.born d (allow e (by simp))
  rw [old i hi]
  refine grow.keep _ (h.bij.mapsTo hi) d ?_
    (h.gaps _ hi d allow (fun a => missing (mem_insert_of_mem a)))
  intro t de
  have iv : i=v := h.bij.injOn hi hv t
  subst i
  subst d
  exact missing (mem_insert_self _ _)

theorem runAppend (t : Scene) (A B : List Route) (u : Scene) :
    runD t (A++B) u ↔ ∃ s, runD t A s ∧ runD s B u := by
  induction A generalizing t with
  | nil => simp [runD]
  | cons a A ih =>
    simp only [List.cons_append,runD,ih]
    constructor
    · rintro ⟨v,d,s,h,m,q,hq,k⟩
      exact ⟨q,⟨v,d,s,h,m,hq⟩,k⟩
    rintro ⟨q,⟨v,d,s,h,m,hq⟩,k⟩
    exact ⟨v,d,s,h,m,q,hq,k⟩

theorem orderMissing {Q : Quad} {A B : List Route}
    (o : orderD Q (A++(v++[e])::B)) : v++[e] ∉ ([]::A).toFinset := by
  have nd : (([]::A)++(v++[e])::B).Nodup := o.1
  intro a
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_toFinset.mp a) _ List.mem_cons_self rfl

theorem atStage {Q : Quad} {A : List Route} (h : initialD Q A t) :
    ∃ r, StateD ([]::A).toFinset t r := by
  induction A using List.reverseRecOn generalizing t with
  | nil =>
    have he : t=firstScene := h.2
    simpa [he] using startD
  | append_singleton A z ih =>
    obtain ⟨⟨B,order⟩,run⟩ := h
    have o : orderD Q (A++z::B) := by simpa using order
    obtain ⟨u,prior,last⟩ := (runAppend _ A [z] _).mp run
    obtain ⟨r,inv⟩ := ih (t:=u) ⟨⟨z::B,o⟩,prior⟩
    obtain ⟨p,d,l,rfl,m,endEq⟩ := last
    change t=l at endEq
    subst l
    have hp := o.2.2 A B p d rfl
    have hn := orderMissing o
    have hg : goodRoute (p++[d]) := by
      apply codeGood Q
      rw [← o.2.1]
      simp
    have same : ([]::(A++[p++[d]])).toFinset =
        insert (p++[d]) ([]::A).toFinset := by ext; simp; tauto
    rw [same]
    exact inv.add (List.mem_toFinset.mpr hp) hg hn m

theorem subTreeNode {W : Tree} {i : Slot} {v : Word} (m : i::v ∈ W) : v ∈ subT W i :=
  mem_image.mpr ⟨i::v,mem_filter.mpr ⟨m,rfl⟩,rfl⟩

theorem pathNode {W : Tree} {v : Word} (m : v ∈ W) : pathFrom .E v ∈ qcode (asQ W) := by
  cases v with
  | nil => simp [pathFrom,qcode]
  | cons i v =>
    rw [pathFrom,inChi]
    have h : arm (asQ W) (jump .E i) = subT W i := by cases i <;> rfl
    rw [h]
    exact mem_image_of_mem _ (subTreeNode m)

theorem pathLabel (v : Word) (d : Dir) (h : v≠[]) :
    (pathFrom d v).getLast? = some (label d v) := by
  induction v using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w i _ =>
    simp [pathConcat,pathFrom,label]


def flag19 (t : Bool) (p : Route) := (t=false ∧ p=[]) ∨ p.getLast?=some (posD t)
abbrev Book19 := Bool → ℕ → Set Route
def axis19 : Dir → Bool
  | .N | .S => true
  | _ => false
def first19 : Dir → Bool
  | .N | .E => true
  | _ => false

def carry19 (t b : Bool) (p : Route) (m : Book19) (n : ℕ) : Set Route :=
  {z | z ∈ m b n ∨ b=(!t) ∧ n=0 ∧ flag19 t p ∧ z=p}
def forward19 (t b : Bool) (p : Route) (m : Book19) : Book19 := fun a n =>
  if a=b then carry19 t b p m n else
    match n with
    | 0 => ∅
    | i+1 => carry19 t b p m i
def atStart19 (b : Bool) (m : Book19) :=
  m b 0=∅ ∧ ∀ i, m b (i+1)=m (!b) i
def base19 (d : Dir) := if first19 d then !axis19 d else axis19 d
def valid19 (t : Bool) (w : Word) (m : Book19) :=
  atStart19 (base19 (label .E w)) m ∧
  ∀ x (k : ℕ), label .E x=posD t → leftOf x w → above x w → αx w=αx x+(k:ℤ) →
    pathFrom .E x ∈ m (!axis19 (label .E w)) k ∧ (k=0 → label .E w=negD t)


theorem endWord19W {x y : Word} {i j : Slot} (h : y++[i]=x++[j]) :
    x=y ∧ i=j := by
  have e := congrArg List.dropLast h
  have d := congrArg List.getLast? h
  exact ⟨by simpa using e.symm,by simpa using d⟩

theorem leftParent19W {x y : Word} {i : Slot} (h : leftOf x (y++[i])) :
    (x=y ∧ i=.L) ∨ leftOf x y := by
  obtain ⟨w,e⟩ := h
  cases w using List.reverseRecOn with
  | nil => exact .inl (endWord19W e)
  | append_singleton w j =>
    have u : y++[i]=(x++(.L::w))++[j] := by simpa using e
    exact .inr ⟨w,(endWord19W u).1.symm⟩

theorem aboveParent19W {x y : Word} {i : Slot} (h : above x (y++[i])) : above x y := by
  intro z hz
  exact h _ ⟨hz.1,hz.2.trans (List.prefix_append _ _)⟩

theorem endLabel19W (w : Word) (i : Slot) :
    label .E (w++[i]) = jump (label .E w) i := by simp [label]

theorem endAlpha19W (w : Word) (i : Slot) : αx (w++[i]) = αx w + inc i := by simp [αx]

theorem flagLabel19W {t : Bool} {w : Word} (h : label .E w = posD t) :
    flag19 t (pathFrom .E w) := by
  by_cases emp : w=[]
  · subst w
    cases t
    · exact .inl ⟨rfl,rfl⟩
    contradiction
  exact .inr (by rw [pathLabel _ _ emp,h])

theorem negLabel19W {t b : Bool} {x y : Word} (lx : label .E x = posD t)
    (ly : label .E y = negD b) (eq : αx y=αx x) : negD b = negD t := by
  have e : parity (negD b) = parity (posD t) := by
    rw [←ly,←lx,parityPath,parityPath,eq]
  cases t <;> cases b <;> first | rfl | contradiction

theorem forwardValid19 {t b : Bool} {m : Book19} {w : Word} {i : Slot} (v : valid19 t w m)
    (d : jump (label .E w) i = posD b) :
    valid19 t (w++[i]) (forward19 t b (pathFrom .E w) m) := by
  have ax : axis19 (posD b) = b := by cases b <;> rfl
  have bs : base19 (posD b) = (!b) := by cases b <;> rfl
  unfold valid19
  rw [endLabel19W,d,bs,ax]
  refine ⟨by simp [atStart19,forward19],?_⟩
  intro x k lx left high diff
  have ah := aboveParent19W high
  rw [endAlpha19W] at diff
  rcases leftParent19W left with ⟨rfl,rfl⟩|old
  · have j : k=1 := by simp only [inc] at diff; omega
    subst k
    have flip : b=(!t) := by
      rw [lx] at d
      cases t <;> cases b <;> first | rfl | contradiction
    refine ⟨?_,by simp⟩
    have added : pathFrom .E x ∈ carry19 t b (pathFrom .E x) m 0 :=
      .inr ⟨flip,rfl,flagLabel19W lx,rfl⟩
    simpa [forward19] using added
  cases i with
  | L =>
    have nonneg : αx x ≤ αx w := ah w ⟨by obtain ⟨l,e⟩ := old; exact ⟨_,e.symm⟩,
      List.prefix_refl _⟩
    have flip : b=(!axis19 (label .E w)) := by
      cases h : label .E w <;> rw [h] at d <;> cases b <;> first | rfl | contradiction
    simp only [inc] at diff
    cases k with
    | zero => omega
    | succ j =>
      have k := (v.2 x j lx old ah (by omega)).1
      rw [←flip] at k
      have entry : pathFrom .E x ∈ carry19 t b (pathFrom .E w) m j := .inl k
      exact ⟨by simpa [forward19] using entry,by simp⟩
  | M =>
    have lab : label .E w=posD b := by simpa [jump] using d
    have a := v.1
    rw [lab,bs] at a
    simp only [inc] at diff
    have k0 := (v.2 x k lx old ah (by omega)).1
    rw [lab,ax] at k0
    cases k with
    | zero =>
      rw [a.1] at k0
      contradiction
    | succ j =>
      rw [a.2,Bool.not_not] at k0
      have entry : pathFrom .E x ∈ carry19 t b (pathFrom .E w) m j := .inl k0
      exact ⟨by simpa [forward19] using entry,by simp⟩
  | R => cases h : label .E w <;> rw [h] at d <;> cases b <;> contradiction

theorem backValid19 {t b : Bool} {m : Book19} {w : Word} {i : Slot} (v : valid19 t w m)
    (d : jump (label .E w) i = negD b) (n : Book19)
    (base : atStart19 b n) (p : ∀ j, n (!b) j = m b (j+1)) :
    valid19 t (w++[i]) n := by
  have ax : axis19 (negD b) = b := by cases b <;> rfl
  have bs : base19 (negD b) = b := by cases b <;> rfl
  have lab := (endLabel19W w i).trans d
  unfold valid19
  rw [lab,bs,ax]
  refine ⟨base,?_⟩
  intro x k lx left high diff
  refine ⟨?_,fun h => negLabel19W lx lab (by omega)⟩
  rw [p]
  have ah := aboveParent19W high
  rw [endAlpha19W] at diff
  rcases leftParent19W left with ⟨rfl,rfl⟩|old
  · rw [lx] at d
    cases t <;> cases b <;> contradiction
  cases i with
  | R =>
    have flip : b=(!axis19 (label .E w)) := by
      cases h : label .E w <;> rw [h] at d <;> cases b <;> first | rfl | contradiction
    simp only [inc] at diff
    rw [flip]
    exact (v.2 x (k+1) lx old ah (by omega)).1
  | M =>
    have ld : label .E w=negD b := by simpa [jump] using d
    have a := v.1
    rw [ld,bs] at a
    simp only [inc] at diff
    have k0 := (v.2 x k lx old ah (by omega)).1
    rw [ld,ax] at k0
    rw [a.2]
    exact k0
  | L => cases h : label .E w <;> rw [h] at d <;> cases b <;> contradiction



-- A walk all of whose steps start at non-stems. The endpoint may
-- itself be a stem. Insertion can subdivide these steps.
def trail19 (F : Fish) (b : Bool) := Relation.ReflTransGen fun x y =>
  x ∉ stems F ∧ (x,y) ∈ bonds F b

structure Ink19 where
  dest : Cell → Route
  book : Cell → Book19

-- An eastward or northward destination is reached from the current
-- cell. Its parent, when present, strictly precedes this cell.
def before19 (F : Fish) (T : Trace) (C : Route → Cell) (d : Bool) (x : Cell) (z : Route) :=
  z ∈ T ∧ reach F d x (C z) ∧
    ∀ p, z=p++[posD d] → p ∈ T ∧ reach F d (C p) x ∧ C p≠x

def finds19 (F : Fish) (d : Bool) (j : Ink19) (y : Cell) :=
  ∀ z ∈ j.book y (!d) 0, flag19 d z ∧
    ∃ x ∈ F.cells, x ∉ stems F ∧ j.dest x=z ∧ trail19 F (!d) x y

structure State19 (d : Bool) (F : Fish) (T : Trace) (C : Route → Cell) (j : Ink19) : Prop where
  mem : ∀ v ∈ T, C v ∈ stems F ∧ j.dest (C v)=v
  dest : ∀ x ∈ F.cells, flag19 d (j.dest x) → before19 F T C d x (j.dest x)
  start : ∀ b, ∀ x ∈ F.cells, x ∉ dst (bonds F b) → atStart19 b (j.book x)
  step : ∀ b, ∀ {x y}, (x,y) ∈ bonds F b →
    ∀ n, j.book y b n = carry19 d b (j.dest x) (j.book x) n
  words : ∀ w : Word, pathFrom .E w ∈ T → valid19 d w (j.book (C (pathFrom .E w)))
  finds : ∀ v ∈ T, v.getLast?=some (negD d) → finds19 F d j (C v)

variable {d : Bool} {j k : Ink19} {C : Route → Cell}

theorem start19 (d : Bool) : ∃ j, State19 d firstScene.net {[]} firstScene.cell j := by
  refine ⟨⟨fun _ => [],fun _ _ _ => ∅⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [firstScene,seed,stems]
  · intro x hx _
    have e : x=headCell := by simpa [firstScene,seed] using hx
    subst x
    exact ⟨mem_singleton_self _,Relation.ReflTransGen.refl,by simp⟩
  · simp [atStart19]
  · intro b;cases b <;> simp [firstScene,bonds,seed]
  · intro w hw
    have e : w=[] := by
      simpa only [invertPath,recover] using congrArg (recover .E) (mem_singleton.mp hw)
    subst w
    refine ⟨by simp [atStart19],?_⟩
    rintro x n _ ⟨y,eq⟩
    simp at eq
  simp

theorem State19.parallel (s : State19 d F T C j) (h : reach F b x y) (n : ℕ) :
    j.book y b (n+1)=j.book x b (n+1) := by
  induction h with
  | refl => rfl
  | @tail v z _ e ih =>
    rw [s.step _ e,← ih]
    ext; simp [carry19]

theorem State19.earlier (s : State19 d F T C j) (p : Correct F r)
    (hy : y ∈ F.cells) {z : Route} (h : z ∈ j.book y (!d) 0) :
    flag19 d z ∧ ∃ x ∈ F.cells, x≠y ∧ j.dest x=z ∧ reach F (!d) x y := by
  induction y using WellFounded.induction (measure r.ht).wf with
  | h y ih =>
    by_cases e : y ∈ dst (bonds F (!d))
    · obtain ⟨⟨x,v⟩,f,t⟩ := mem_image.mp e
      change v=y at t
      subst v
      obtain ⟨hx,_,lt,_⟩ := p.step f
      rw [s.step _ f] at h
      rcases h with u|⟨_,_,ok,rfl⟩
      · obtain ⟨ok,w,hw,_,a,b⟩ := ih x lt hx u
        have l := (rises p b).trans_lt lt
        exact ⟨ok,w,hw,ne_of_apply_ne _ l.ne,a,Relation.ReflTransGen.tail b f⟩
      exact ⟨ok,x,hx,ne_of_apply_ne _ lt.ne,rfl,Relation.ReflTransGen.single f⟩
    rw [(s.start (!d) _ hy e).1] at h
    contradiction

structure Stay19 (F G : Fish) (j k : Ink19) : Prop where
  stay : ∀ x ∈ F.cells, x ∈ G.cells
  stems : ∀ x ∈ F.cells, x ∈ Audit.A8255.stems G ↔ x ∈ Audit.A8255.stems F
  old : ∀ x ∈ F.cells, k.dest x=j.dest x
  book : ∀ x ∈ F.cells, k.book x=j.book x
  lift : ∀ b, ∀ {x y}, reach F b x y → reach G b x y
  path : ∀ b, ∀ {x y}, trail19 F b x y → trail19 G b x y


theorem Stay19.extBefore {v u : Route} (a : Stay19 F G j k) (ne : u ∉ T) (z : Cell)
    (p : before19 F T C d x v) :
    before19 G (insert u T) (Function.update C u z) d x v := by
  obtain ⟨hv,path,h⟩ := p
  refine ⟨mem_insert_of_mem hv,?_,?_⟩
  · rw [Function.update_of_ne (show v ≠ u from fun e => ne (e ▸ hv))]
    exact a.lift _ path
  intro w t
  obtain ⟨hw,r,d⟩ := h w t
  rw [Function.update_of_ne (show w ≠ u from fun e => ne (e ▸ hw))]
  exact ⟨mem_insert_of_mem hw,a.lift _ r,d⟩

theorem extend19 (s : State19 d F T C j) (a : Stay19 F G j k)
    (ne : v++[e] ∉ T) (tip : y ∈ stems G) (dest : k.dest y=v++[e])
    (new : ∀ x ∈ G.cells, x ∉ F.cells → flag19 d (k.dest x) →
      before19 G (insert (v++[e]) T) (Function.update C (v++[e]) y) d x (k.dest x))
    (start : ∀ b, ∀ x ∈ G.cells, x ∉ dst (bonds G b) → atStart19 b (k.book x))
    (step : ∀ b, ∀ {x y}, (x,y) ∈ bonds G b →
      ∀ n, k.book y b n = carry19 d b (k.dest x) (k.book x) n)
    (ad : ∀ w i, pathFrom .E w=v → jump (label .E w) i=e → valid19 d (w++[i]) (k.book y))
    (hit : (v++[e]).getLast?=some (negD d) → finds19 G d k y) :
    State19 d G (insert (v++[e]) T) (Function.update C (v++[e]) y) k := by
  have same (z) (h : z ∈ T) : Function.update C (v++[e]) y z = C z :=
    Function.update_of_ne (show z≠v++[e] from fun t => ne (t ▸ h)) _ _
  refine ⟨?_,?_,start,step,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with eq|h
    · rw [eq,Function.update_self]; exact ⟨tip,dest⟩
    obtain ⟨m,t⟩ := s.mem z h
    rw [same _ h,a.old _ (cellOf m)]
    exact ⟨(a.stems _ (cellOf m)).mpr m,t⟩
  · intro x hx
    by_cases m : x ∈ F.cells
    · rw [a.old _ m]
      exact fun f => a.extBefore ne y (s.dest x m f)
    exact new x hx m
  · intro w hw
    rcases mem_insert.mp hw with g|g
    · rw [g,Function.update_self]
      cases w using List.reverseRecOn with
      | nil => simp [pathFrom] at g
      | append_singleton w i _ =>
        rw [pathConcat,pathFrom,pathFrom] at g
        obtain ⟨u,b⟩ := List.append_inj' g (by simp)
        exact ad w i u (List.cons.inj b).1
    rw [same _ g,a.book _ (cellOf (s.mem _ g).1)]
    exact s.words _ g
  intro w hw
  rcases mem_insert.mp hw with g|g
  · rw [g,Function.update_self]
    exact hit
  intro dir
  rw [same _ g]
  intro z h
  rw [a.book _ (cellOf (s.mem _ g).1)] at h
  obtain ⟨fl,x,hx,nx,r,t⟩ := s.finds w g dir z h
  exact ⟨fl,x,a.stay _ hx,fun m => nx ((a.stems x hx).mp m),(a.old _ hx).trans r,a.path _ t⟩

theorem Cut.walk19 (_c : Cut F r w q a g) (b : Bool) (p : reach F b x y) :
    reach (duplicate F a q g) b x y := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ m ih =>
    rcases splitB b a with eq|eq <;> subst b
    · exact Relation.ReflTransGen.tail ih (along.mpr (.inl m))
    by_cases h : v ∈ segmentTo F a q
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail ih (across.mpr (.inr (.inl ⟨v,h,m,rfl⟩))))
        (across.mpr (.inr (.inr ⟨h,rfl⟩)))
    exact Relation.ReflTransGen.tail ih (across.mpr (.inl ⟨m,h⟩))

theorem Cut.path19 (c : Cut F r w q a g) (b : Bool) (p : trail19 F b x y) :
    trail19 (duplicate F a q g) b x y := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ m ih =>
    obtain ⟨h,m⟩ := m
    have n := mt (c.oldStem (c.ok.step m).1).mp h
    rcases splitB b a with eq|eq <;> subst b
    · exact Relation.ReflTransGen.tail ih ⟨n,along.mpr (.inl m)⟩
    by_cases hv : v ∈ segmentTo F a q
    · have ne : g v ∉ stems (duplicate F a q g) :=
        fun t => c.noIncoming ((c.newStem hv).mp t ▸ m)
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail ih ⟨n,across.mpr (.inr (.inl ⟨v,hv,m,rfl⟩))⟩)
        ⟨ne,across.mpr (.inr (.inr ⟨hv,rfl⟩))⟩
    exact Relation.ReflTransGen.tail ih ⟨n,across.mpr (.inl ⟨m,hv⟩)⟩

theorem Cut.clone19 (c : Cut F r w q a g) (p : reach F a x q) :
    trail19 (duplicate F a q g) a (g x) (g q) := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x y e p ih =>
    have hx : x ∈ segmentTo F a q :=
      mem_filter.mpr ⟨(c.ok.step e).1,Relation.ReflTransGen.head e p⟩
    have hy : y ∈ segmentTo F a q := mem_filter.mpr ⟨(c.ok.step e).2.1,p⟩
    exact Relation.ReflTransGen.head
      ⟨mt (c.newStem hx).mp (c.segmentEnd hx hy e),along.mpr (.inr ⟨x,hx,y,hy,e,rfl,rfl⟩)⟩ ih


theorem single19 (s : State19 d F T C j) (p : Correct F r) (hv : v ∈ T) (a : Bool)
    (hy : y ∉ F.cells) (nv : v++[posD a] ∉ T)
    (fw : ∀ {m : Book19} {w : Word} {i : Slot}, valid19 d w m → jump (label .E w) i=posD a →
      valid19 d (w++[i]) (forward19 d a (pathFrom .E w) m)) :
    ∃ k, State19 d (single F (C v) y a) (insert (v++[posD a]) T)
      (Function.update C (v++[posD a]) y) k := by
  let u := v++[posD a]
  let k : Ink19 := ⟨Function.update j.dest y u,
    Function.update j.book y (forward19 d a v (j.book (C v)))⟩
  have old (x) (hx : x ∈ F.cells) : k.dest x=j.dest x ∧ k.book x=j.book x := by
    have ne : x ≠ y := fun t => hy (t ▸ hx)
    simp [k,ne]
  have ky : k.dest y=u := by simp [k]
  have byy : k.book y=forward19 d a v (j.book (C v)) := by simp [k]
  have ne : y ∉ F.filled := fun h => hy (p.inside h)
  let G := single F (C v) y a
  have stay (x) (hx : x ∈ F.cells) : x ∈ G.cells := by
    rw [show G.cells=_ from singleCells];exact mem_insert_of_mem hx
  have tip : y ∈ G.cells := by rw [show G.cells=_ from singleCells];simp
  have fill : G.filled=F.filled := by cases a <;> rfl
  have keep (x) (hx : x ∈ F.cells) : x ∈ stems G ↔ x ∈ stems F := by
    rw [stems,stems,mem_sdiff,mem_sdiff,fill]
    exact ⟨fun h => ⟨hx,h.2⟩,fun h => ⟨stay _ hx,h.2⟩⟩
  have htip : y ∈ stems G := mem_sdiff.mpr ⟨tip,by rw [fill];exact ne⟩
  have hw := (s.mem _ hv).1
  have follow : Stay19 F G j k := by
    refine ⟨stay,keep,fun x h => (old x h).1,fun x h => (old x h).2,?_,?_⟩
    · intro b x z h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ f ih => exact Relation.ReflTransGen.tail ih (singleEdge.mpr (.inl f))
    intro b x z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ f ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨mt (keep _ (p.step f.2).1).mp f.1,singleEdge.mpr (.inl f.2)⟩
  refine ⟨k,extend19 s follow nv htip ky ?_ ?_ ?_ ?_ ?_⟩
  · intro x hx n
    change x ∈ (single F (C v) y a).cells at hx
    rw [singleCells] at hx
    have eq := (mem_insert.mp hx).resolve_right n
    subst x
    rw [ky]
    intro good
    have same : d=a := by cases d <;> cases a <;> simp [u,flag19,posD] at good ⊢
    subst d
    unfold u
    refine ⟨mem_insert_self _ _,?_,?_⟩
    · rw [Function.update_self];exact Relation.ReflTransGen.refl
    intro l e
    have eq := (List.append_inj' e (by simp)).1
    subst l
    rw [Function.update_of_ne (show v ≠ v++[posD a] by simp)]
    exact ⟨mem_insert_of_mem hv,Relation.ReflTransGen.single (singleEdge.mpr (.inr ⟨rfl,rfl,rfl⟩)),
      fun h => hy (h ▸ cellOf hw)⟩
  · intro b x hx miss
    change x ∈ (single F (C v) y a).cells at hx
    rw [singleCells] at hx
    rcases mem_insert.mp hx with rfl|h
    · have n : b≠a := by
        rintro rfl
        exact miss (dstOf (singleEdge.mpr (.inr ⟨rfl,rfl,rfl⟩)))
      rw [byy,(splitB b a).resolve_left n]
      simp [atStart19,forward19]
    rw [(old _ h).2]
    exact s.start _ _ h (noDst.mpr (fun z m => miss (dstOf (singleEdge.mpr (.inl m)))))
  · intro b x z e n
    rcases singleEdge.mp e with t | ⟨rfl,rfl,rfl⟩
    · obtain ⟨hx,hz,_⟩ := p.step t
      rw [(old _ hz).2,(old _ hx).2,(old _ hx).1]
      exact s.step b t n
    rw [byy,(old _ (cellOf hw)).2,(old _ (cellOf hw)).1,(s.mem _ hv).2]
    simp [forward19]
  · intro w i e m
    rw [byy,← e]
    exact fw (s.words _ (e.symm ▸ hv)) m
  cases d <;> cases a <;> simp [posD,negD]


-- A duplicated strip gives a new terminal stem. Earlier cells on
-- the copied segment are non-stems up to that terminal stem.
theorem duplicate19 (s : State19 d F T C j) (hv : v ∈ T)
    (cut : Cut F r (C v) q a g) (nv : v++[negD (!a)] ∉ T) :
    ∃ k, State19 d (duplicate F a q g) (insert (v++[negD (!a)]) T)
      (Function.update C (v++[negD (!a)]) (g q)) k := by
  let G := duplicate F a q g
  let u := v++[negD (!a)]
  change u ∉ T at nv
  let P := segmentTo F a q
  let inv := Function.invFunOn g (↑P : Set Cell)
  let k : Ink19 := ⟨fun x => if x ∈ F.cells then j.dest x else
      if a=(!d) ∧ inv x ≠ q then j.dest (inv x) else u,
    fun x => if x ∈ F.cells then j.book x else j.book (inv x)⟩
  have old (x) (hx : x ∈ F.cells) : k.dest x=j.dest x ∧ k.book x=j.book x := by simp [k,hx]
  have new (x) (hx : x ∈ P) :
      k.dest (g x)=(if a=(!d) ∧ x ≠ q then j.dest x else u) ∧
      k.book (g x)=j.book x := by
    have gi : inv (g x)=x := cut.inj.leftInvOn_invFunOn hx
    simp [k,cut.fresh hx,gi]
  have stay (x) (hx : x ∈ F.cells) : x ∈ G.cells := mem_union_left _ hx
  have born (x) (hx : x ∈ P) : g x ∈ G.cells := mem_union_right _ (mem_image_of_mem _ hx)
  have tip := (cut.newStem cut.endMem).mpr rfl
  have ky : k.dest (g q)=u := by rw [(new q cut.endMem).1];simp
  have no : ¬flag19 d u := by cases d <;> cases a <;> simp [u,flag19,negD,posD]
  have follow : Stay19 F G j k :=
    ⟨stay,fun _ h => cut.oldStem h,fun x h => (old x h).1,fun x h => (old x h).2,
      fun b _ _ m => cut.walk19 b m, fun b _ _ m => cut.path19 b m⟩
  refine ⟨k,extend19 s follow nv tip ky ?_ ?_ ?_ ?_ ?_⟩
  · intro x hx nx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ((mem_union.mp hx).resolve_left nx)
    rw [(new _ hz).1]
    split
    · rename_i eq
      intro good
      have da : d=(!a) := by rw [eq.1,Bool.not_not]
      obtain ⟨m,path,pre⟩ := s.dest z (mem_filter.mp hz).1 good
      refine ⟨mem_insert_of_mem m,?_,?_⟩
      · rw [Function.update_of_ne (show j.dest z ≠ u from fun t => nv (t ▸ m))]
        have e : (g z,z) ∈ bonds G d := by
          rw [da];exact across.mpr (.inr (.inr ⟨hz,rfl⟩))
        exact Relation.ReflTransGen.head e (cut.walk19 _ path)
      intro p t
      obtain ⟨hp,run,ne⟩ := pre p t
      rw [Function.update_of_ne (show p ≠ u from fun t => nv (t ▸ hp))]
      refine ⟨mem_insert_of_mem hp,?_,(cut.neq hz (cellOf (s.mem p hp).1)).symm⟩
      rw [da] at run ⊢
      rcases Relation.ReflTransGen.cases_tail run with e|⟨y,r,i⟩
      · exact (ne e.symm).elim
      exact Relation.ReflTransGen.tail (cut.walk19 _ r) (across.mpr (.inr (.inl ⟨z,hz,i,rfl⟩)))
    exact fun h => (no h).elim
  · intro b x hx miss
    rcases mem_union.mp hx with h|h
    · rw [(old _ h).2]
      apply s.start _ _ h
      refine noDst.mpr ?_
      intro i e
      rcases splitB b a with eq|eq <;> subst b
      · exact miss (dstOf (along.mpr (.inl e)))
      by_cases t : x ∈ P
      · exact miss (dstOf (across.mpr (.inr (.inr ⟨t,rfl⟩))))
      exact miss (dstOf (across.mpr (.inl ⟨e,t⟩)))
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [(new _ hz).2]
    apply s.start _ _ (mem_filter.mp hz).1
    refine noDst.mpr ?_
    intro i e
    rcases splitB b a with eq|eq <;> subst b
    · have hi : i ∈ P := mem_filter.mpr
        ⟨(cut.ok.step e).1,Relation.ReflTransGen.head e (mem_filter.mp hz).2⟩
      exact miss (dstOf (along.mpr (.inr ⟨i,hi,z,hz,e,rfl,rfl⟩)))
    exact miss (dstOf (across.mpr (.inr (.inl ⟨z,hz,e,rfl⟩))))
  · intro b x y e n
    have original (b : Bool) (i z : Cell) (m : (i,z) ∈ bonds F b) :
        k.book z b n = carry19 d b (k.dest i) (k.book i) n := by
      obtain ⟨hi,hz,_⟩ := cut.ok.step m
      rw [(old _ hz).2,(old _ hi).2,(old _ hi).1]
      exact s.step b m n
    rcases splitB b a with eq|eq <;> subst b
    · rcases along.mp e with h|⟨i,hi,z,hz,m,rfl,rfl⟩
      · exact original _ _ _ h
      rw [(new _ hi).2,(new _ hz).2,(new _ hi).1,s.step a m]
      have ne := cut.segmentEnd hi hz m
      by_cases p : a=(!d)
      · simp [p,ne]
      ext; simp [carry19,p]
    rcases across.mp e with ⟨m,_⟩|⟨i,hi,m,rfl⟩|⟨h,rfl⟩
    · exact original _ _ _ m
    · rw [(new _ hi).2,←(old _ (mem_filter.mp hi).1).2]
      exact original _ _ _ m
    rw [(new _ h).2,(old _ (mem_filter.mp h).1).2,(new _ h).1]
    cases a <;> cases d <;> ext <;> simp [carry19,no]
  · intro w i e h
    rw [(new q cut.endMem).2]
    have st := s.start (!a) _ (mem_sdiff.mp cut.tip).1 (mem_sdiff.mp cut.tip).2
    refine backValid19 (s.words _ (e.symm ▸ hv)) h _ st ?_
    intro n
    rw [e,s.parallel cut.path,st.2]
  intro h
  have da : d=(!a) := by cases d <;> cases a <;> simp [negD] at h ⊢
  intro z hz
  rw [(new q cut.endMem).2,da,Bool.not_not] at hz
  have ad : (!d)=a := by rw [da,Bool.not_not]
  rw [← ad] at hz
  obtain ⟨flag,x,hx,nx,t,path⟩ := s.earlier cut.ok (mem_sdiff.mp cut.tip).1 hz
  rw [ad] at path
  have px : x ∈ P := mem_filter.mpr ⟨hx,path⟩
  refine ⟨flag,g x,born _ px,mt (cut.newStem px).mp nx,?_,?_⟩
  · rw [(new _ px).1,ite_eq_left ⟨ad.symm,nx⟩,t]
  rw [ad]
  exact cut.clone19 path


theorem advance19 {W : Tree} {A B : List Route}
    (o : orderD (asQ W) (A++(v++[e])::B)) (run : runD firstScene A t)
    (s : State19 d t.net ([]::A).toFinset t.cell j) (move : moveD t u v e) :
    ∃ k, State19 d u.net (insert (v++[e]) ([]::A).toFinset) u.cell k := by
  obtain ⟨r,st⟩ := atStage (A:=A) (t:=t) (Q:=asQ W) ⟨⟨_,o⟩,run⟩
  have hv := List.mem_toFinset.mpr (o.2.2 A B v e rfl)
  have ne := orderMissing o
  have h : v++[e] ∈ qcode (asQ W) := by rw [← o.2.1];simp
  have allow := allowedOfGood (codeGood _ _ h)
  have gap := st.gaps v hv e allow ne
  obtain ⟨y,eq,step⟩ := move
  rw [eq]
  cases e
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y true at step
    rw [step.2]
    exact single19 s st.ok hv true step.1 ne (fun j h => forwardValid19 j h)
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y false at step
    rw [step.2]
    exact single19 s st.ok hv false step.1 ne (fun j h => forwardValid19 j h)
  · change duplicateAt t.net u.net (t.cell v) y false at step
    obtain ⟨q,hq,path,g,i,a,m,rfl⟩ := step
    rw [m]
    exact duplicate19 s hv (a:=false) ⟨st.ok,hq,path,(s.mem v hv).1,gap,i,a⟩ ne
  change duplicateAt t.net u.net (t.cell v) y true at step
  obtain ⟨q,hq,path,g,i,a,m,rfl⟩ := step
  rw [m]
  exact duplicate19 s hv (a:=true) ⟨st.ok,hq,path,(s.mem v hv).1,gap,i,a⟩ ne

theorem assembled19 (d : Bool) {W : Tree} {A : List Route} (p : initialD (asQ W) A t) :
    ∃ k, State19 d t.net ([]::A).toFinset t.cell k := by
  induction A using List.reverseRecOn generalizing t with
  | nil =>
    have eq : t=firstScene := p.2
    simpa [eq] using start19 d
  | append_singleton A z ih =>
    obtain ⟨⟨B,h⟩,run⟩ := p
    have o : orderD (asQ W) (A++z::B) := by simpa using h
    obtain ⟨s,prev,last⟩ := (runAppend _ A [z] _).mp run
    obtain ⟨j,rule⟩ := ih (t:=s) ⟨⟨_,o⟩,prev⟩
    obtain ⟨v,e,w,rfl,d,r⟩ := last
    change t=w at r
    subst w
    rw [show ([]::(A++[v++[e]])).toFinset = insert (v++[e]) ([]::A).toFinset by ext; simp;tauto]
    exact advance19 o prev rule d



theorem renameStep19 (g : Cell → Cell) (e : (x,y) ∈ bonds F b) :
    (g x,g y) ∈ bonds (rename g F) b := by
  have bn : bonds (rename g F) b = (bonds F b).image (Prod.map g g) := by cases b <;> rfl
  rw [bn]
  exact mem_image_of_mem (Prod.map g g) e

theorem renameWalk19 (g : Cell → Cell) (e : reach F b x y) :
    reach (rename g F) b (g x) (g y) := by
  induction e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ f ih => exact Relation.ReflTransGen.tail ih (renameStep19 g f)

theorem renameTrail19 (g : Cell → Cell) (p : Correct F r) (e : trail19 F b x y) :
    trail19 (rename g F) b (g x) (g y) := by
  induction e with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ h ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_,renameStep19 g h.2⟩
    intro stem
    exact h.1 (mem_sdiff.mpr ⟨(p.step h.2).1,fun f =>
      (mem_sdiff.mp stem).2 (mem_image_of_mem _ f)⟩)

theorem firstOnTrail19 (p : Built F) (e : trail19 F b x y)
    (m : y ∈ stems F) (ne : x≠y) : firstBeyond F b x y := by
  refine ⟨m,ne,?_,?_⟩
  · clear ne m
    induction e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact Relation.ReflTransGen.tail ih h.2
  intro z hz w v
  right
  clear ne m
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl =>
    by_contra h
    exact lt_asymm (climbs p v h) (climbs p w (Ne.symm h))
  | @head x u f _ ih =>
    rcases Relation.ReflTransGen.cases_head w with eq|⟨u',t,a⟩
    · exact (f.1 (by rw [eq]; exact hz)).elim
    have eq : u'=u := (straight p b).out t f.2
    exact ih (eq ▸ a)


-- Read the certificate for either direction and transport it back
-- through the cell assignment in the marked construction.
theorem return19 {W : Tree} {Q : Cell} {c : Word → Cell}
    (m : marked W F Q c) (d : Bool) {x a : Word} (hx : x ∈ W) (ha : a ∈ W)
    (e : label .E x=posD d) (p : returnsTo x a) :
    label .E a=negD d ∧ ∃ b, betweenCells F c d x b ∧ firstBeyond F (!d) b (c a) := by
  obtain ⟨⟨cl,_⟩,_,⟨built,_⟩,_,_,L,t,g,o,run,i,eq,z⟩ := m
  have init : initialD (asQ W) L t := ⟨⟨[],by simpa using o⟩,run⟩
  obtain ⟨j,s⟩ := assembled19 d init
  obtain ⟨r,st⟩ := atStage init
  rw [o.2.1] at s
  obtain ⟨left,al,above⟩ := p
  have good := (s.words a (pathNode ha)).2 x 0 e left above (by simpa using al)
  have lab := good.2 rfl
  have axis : axis19 (label .E a) = d := by rw [lab];cases d <;> rfl
  have seen := good.1
  rw [axis] at seen
  have ne : a ≠ [] := by obtain ⟨w,rfl⟩ := left;simp
  have f := s.finds _ (pathNode ha) (by rw [pathLabel _ _ ne,lab]) _ seen
  obtain ⟨fl,b,hb,n,db,tb⟩ := f
  have bound := s.dest b hb (db.symm ▸ fl)
  rw [db] at bound
  obtain ⟨_,forward,parent⟩ := bound
  have hx' := (s.mem _ (pathNode hx)).1
  have ha' := (s.mem _ (pathNode ha)).1
  subst F
  have cell (x) (h : x ∈ t.net.cells) : g x ∈ (rename g t.net).cells := mem_image_of_mem _ h
  have keep (x) (h : x ∈ stems t.net) : g x ∈ stems (rename g t.net) := by
    refine mem_sdiff.mpr ⟨cell _ (cellOf h),?_⟩
    intro n
    obtain ⟨z,hz,m⟩ := mem_image.mp n
    exact (mem_sdiff.mp h).2 (i (st.ok.inside hz) (cellOf h) m ▸ hz)
  refine ⟨lab,g b,⟨cell _ hb,?_,?_,?_⟩,?_⟩
  · rw [z x hx]
    exact renameWalk19 g forward
  · rw [z x hx]
    exact fun h => n ((i hb (cellOf hx') h).symm ▸ hx')
  · intro h
    have hd : x.dropLast ∈ W := by
      apply cl x.dropLast [x.getLast h]
      rw [List.dropLast_append_getLast h]
      exact hx
    have de : pathFrom .E x=pathFrom .E x.dropLast ++[posD d] := by
      rw [← e]
      cases x using List.reverseRecOn with
      | nil => contradiction
      | append_singleton w u => simp [pathConcat,pathFrom,label]
    obtain ⟨hD,pe,neq⟩ := parent _ de
    rw [z _ hd]
    exact ⟨renameWalk19 g pe,fun eq => neq (i (cellOf (s.mem _ hD).1) hb eq)⟩
  rw [z a ha]
  exact firstOnTrail19 built (renameTrail19 g st.ok tb) (keep _ ha')
    (fun h => n ((i hb (cellOf ha') h).symm ▸ ha'))

theorem prove_claim_19 : Audit.A8255.claim_19 := by
  intro T F Q c m x hx y hy ex ey
  exact ⟨fun _ ha r => return19 m false hx ha ex r,
    fun _ hb r => return19 m true hy hb ey r⟩

end Sub.S10429
