import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10417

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

-- Each cell carries a horizontal destination and an ascending strip
-- label. When the destination is an eastward node or the tree root,
-- that label records the destination. The destination is propagated
-- horizontally until one reaches a stem.
def east21 (p : Route) := p=[] ∨ p.getLast?=some Dir.E
structure Map21 where
  dest : Cell → Route
  col : Cell → Route

structure Rule21 (F : Fish) (T : Trace) (c : Route → Cell) (j : Map21) : Prop where
  filled : F.filled ⊆ F.cells
  mem : ∀ v ∈ T, c v ∈ stems F ∧ j.dest (c v)=v
  tag : ∀ x ∈ F.cells, east21 (j.dest x) → j.col x=j.dest x
  rise : ∀ {x y}, (x,y) ∈ F.up → x ∈ F.cells ∧ y ∈ F.cells ∧ j.col x=j.col y
  flow : ∀ {x y}, (x,y) ∈ F.down → x ∈ F.cells ∧ y ∈ F.cells ∧
    (x ∉ stems F → j.dest x=j.dest y) ∧
    (east21 (j.dest y) → j.dest x=j.dest y ∨
      ∃ p ∈ T, j.dest y=p++[.E] ∧ x=c p)

variable {j k : Map21} {C : Route → Cell}

theorem blank21 : ∃ j, Rule21 firstScene.net {[]} firstScene.cell j := by
  refine ⟨⟨fun _ => [],fun _ => []⟩,?_⟩
  constructor <;> simp [firstScene,seed,stems]

theorem Rule21.back (s : Rule21 F T C j) (cut : Cut F r w q true g) :
    j.dest q=j.dest w := by
  suffices ∀ x, reach F false x w → j.dest x=j.dest w from this q cut.path
  intro x path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y e h ih =>
    by_cases hx : x ∈ stems F
    · rw [frontUnique cut.ok cut.parent cut.space (Relation.ReflTransGen.head e h) hx]
    exact ((s.flow e).2.2.1 hx).trans ih

theorem Rule21.update (s : Rule21 F T C j) (nv : v ∉ T)
    (m : ∀ x ∈ stems F, x ∈ stems G)
    (keep : ∀ x ∈ F.cells, k.dest x=j.dest x)
    (tip : y ∈ stems G) (ky : k.dest y=v) :
    ∀ p ∈ insert v T, Function.update C v y p ∈ stems G ∧ k.dest (Function.update C v y p)=p := by
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · simpa using And.intro tip ky
  have ne : p ≠ v := fun e => nv (e ▸ h)
  obtain ⟨hx,ex⟩ := s.mem p h
  rw [Function.update_of_ne ne,keep _ (cellOf hx)]
  exact ⟨m _ hx,ex⟩

theorem carry21 {p u : Route} (nv : u ∉ T) (c : Route → Cell)
    (h : ∃ z ∈ T, p=z++[.E] ∧ x=c z) :
    ∃ z ∈ insert u T, p=z++[.E] ∧ x=Function.update c u y z := by
  obtain ⟨z,hz,a,b⟩ := h
  have ne : z ≠ u := fun t => nv (t ▸ hz)
  exact ⟨z,mem_insert_of_mem hz,a,by rw [Function.update_of_ne ne,b]⟩

theorem single21 (s : Rule21 F T C j) (hv : v ∈ T) (a : Bool)
    (hy : y ∉ F.cells) (nv : v++[posD a] ∉ T) :
    ∃ k, Rule21 (single F (C v) y a) (insert (v++[posD a]) T)
      (Function.update C (v++[posD a]) y) k := by
  let u := v++[posD a]
  let k : Map21 := ⟨Function.update j.dest y u,
    Function.update j.col y (if a then j.col (C v) else u)⟩
  have old (x) (hx : x ∈ F.cells) : k.dest x=j.dest x ∧ k.col x=j.col x := by
    have ne : x ≠ y := fun t => hy (t ▸ hx)
    simp [k,ne]
  have ky : k.dest y=u := by simp [k]
  have ne : y ∉ F.filled := fun h => hy (s.filled h)
  let G := single F (C v) y a
  have stay (x) (hx : x ∈ F.cells) : x ∈ G.cells := by
    rw [show G.cells=_ from singleCells];exact mem_insert_of_mem hx
  have tip : y ∈ G.cells := by rw [show G.cells=_ from singleCells];simp
  have fill : G.filled=F.filled := by cases a <;> rfl
  have keep (x) (hx : x ∈ stems F) : x ∈ stems G := by
    rw [stems,fill];exact mem_sdiff.mpr ⟨stay _ (cellOf hx),(mem_sdiff.mp hx).2⟩
  have htip : y ∈ stems G := mem_sdiff.mpr ⟨tip,by rw [fill];exact ne⟩
  have hw := (s.mem _ hv).1
  refine ⟨k,?_,s.update nv keep (fun x h => (old x h).1) htip ky,?_,?_,?_⟩
  · change G.filled ⊆ G.cells
    rw [fill]; exact fun _ h => stay _ (s.filled h)
  · intro x hx
    rw [singleCells] at hx
    rcases mem_insert.mp hx with h|h
    · subst x
      cases a <;> simp [k,east21,u,posD]
    rw [(old _ h).1,(old _ h).2]
    exact s.tag _ h
  · intro x z e
    rcases (singleEdge (b:=true)).mp e with t|⟨rfl,rfl,rfl⟩
    · obtain ⟨hx,hz,eq⟩ := s.rise t
      exact ⟨stay _ hx,stay _ hz,by rw [(old _ hx).2,(old _ hz).2,eq]⟩
    exact ⟨stay _ (cellOf hw),tip,by rw [(old _ (cellOf hw)).2];simp [k]⟩
  intro x z e
  rcases (singleEdge (b:=false)).mp e with t|⟨rfl,rfl,rfl⟩
  · obtain ⟨hx,hz,eq,p⟩ := s.flow t
    rw [(old _ hx).1,(old _ hz).1]
    exact ⟨stay _ hx,stay _ hz,fun n => eq (fun h => n (keep _ h)),
      fun m => (p m).imp_right (carry21 nv C)⟩
  exact ⟨stay _ (cellOf hw),tip,fun h => (h (keep _ hw)).elim,fun _ =>
    .inr ⟨v,mem_insert_of_mem hv,ky,by simp⟩⟩


-- Duplicate a column towards the west or a row towards the south.
-- A copy gets the same ascending label as its original. Only copies
-- below the new westward tip retain their horizontal destinations.
theorem duplicate21 (s : Rule21 F T C j) (hv : v ∈ T)
    (cut : Cut F r (C v) q a g)
    (nv : v++[negD (!a)] ∉ T) (safe : a=true → ¬east21 v) :
    ∃ k, Rule21 (duplicate F a q g) (insert (v++[negD (!a)]) T)
      (Function.update C (v++[negD (!a)]) (g q)) k := by
  let G := duplicate F a q g
  let u := v++[negD (!a)]
  let P := segmentTo F a q
  let inv := Function.invFunOn g (↑P : Set Cell)
  let k : Map21 := ⟨fun x => if x ∈ F.cells then j.dest x else
      if a=true ∧ inv x ≠ q then j.dest (inv x) else u,
    fun x => if x ∈ F.cells then j.col x else j.col (inv x)⟩
  have old (x) (hx : x ∈ F.cells) : k.dest x=j.dest x ∧ k.col x=j.col x := by simp [k,hx]
  have new (x) (hx : x ∈ P) :
      k.dest (g x)=(if a=true ∧ x ≠ q then j.dest x else u) ∧ k.col (g x)=j.col x := by
    have gi : inv (g x)=x := cut.inj.leftInvOn_invFunOn hx
    simp [k,cut.fresh hx,gi]
  have stay (x) (hx : x ∈ F.cells) : x ∈ G.cells := mem_union_left _ hx
  have born (x) (hx : x ∈ P) : g x ∈ G.cells := mem_union_right _ (mem_image_of_mem _ hx)
  have keep (x) (hx : x ∈ stems F) : x ∈ stems G := (cut.oldStem (cellOf hx)).mpr hx
  have tip := (cut.newStem cut.endMem).mpr rfl
  have ky : k.dest (g q)=u := by rw [(new q cut.endMem).1];simp
  have no : ¬east21 u := by cases a <;> simp [u,east21,negD]
  refine ⟨k,?_,s.update nv keep (fun x h => (old x h).1) tip ky,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with t|t
    · exact stay _ (s.filled t)
    obtain ⟨z,h,rfl⟩ := mem_image.mp t
    exact born _ (mem_erase.mp h).2
  · intro x hx
    rcases mem_union.mp hx with t|t
    · rw [(old _ t).1,(old _ t).2];exact s.tag _ t
    obtain ⟨z,h,rfl⟩ := mem_image.mp t
    rw [(new _ h).1,(new _ h).2]
    split
    · exact s.tag _ (mem_filter.mp h).1
    exact fun m => (no m).elim
  · intro x y e
    cases a
    · rcases (across (a:=false)).mp e with ⟨m,_⟩|⟨z,hz,m,rfl⟩|⟨h,rfl⟩
      · obtain ⟨hx,hy,eq⟩ := s.rise m
        exact ⟨stay _ hx,stay _ hy,by rw [(old _ hx).2,(old _ hy).2,eq]⟩
      · obtain ⟨hx,_,eq⟩ := s.rise m
        exact ⟨stay _ hx,born _ hz,by rw [(old _ hx).2,(new _ hz).2,eq]⟩
      have hy := (mem_filter.mp h).1
      exact ⟨born _ h,stay _ hy,by rw [(new _ h).2,(old _ hy).2]⟩
    rcases (along (a:=true)).mp e with m|⟨i,hi,l,hl,m,rfl,rfl⟩
    · obtain ⟨hx,hy,eq⟩ := s.rise m
      exact ⟨stay _ hx,stay _ hy,by rw [(old _ hx).2,(old _ hy).2,eq]⟩
    exact ⟨born _ hi,born _ hl,by rw [(new _ hi).2,(new _ hl).2,(s.rise m).2.2]⟩
  intro x y e
  have prior (x y : Cell) (m : (x,y) ∈ F.down) :
      x ∈ G.cells ∧ y ∈ G.cells ∧ (x ∉ stems G → k.dest x=k.dest y) ∧
      (east21 (k.dest y) → k.dest x=k.dest y ∨
        ∃ p ∈ insert u T, k.dest y=p++[.E] ∧ x=Function.update C u (g q) p) := by
    obtain ⟨hx,hy,eq,n⟩ := s.flow m
    rw [(old _ hx).1,(old _ hy).1]
    exact ⟨stay _ hx,stay _ hy,fun a => eq (fun h => a (keep _ h)),
      fun h => (n h).imp_right (carry21 nv C)⟩
  cases a
  · rcases (along (a:=false)).mp e with m|⟨i,hi,l,hl,m,rfl,rfl⟩
    · exact prior _ _ m
    refine ⟨born _ hi,born _ hl,?_,?_⟩ <;> rw [(new _ hi).1,(new _ hl).1] <;> simp
  rcases (across (a:=true)).mp e with ⟨m,_⟩|⟨z,hz,m,rfl⟩|⟨h,rfl⟩
  · exact prior _ _ m
  · have ne : z≠q := fun t => cut.noIncoming (t ▸ m)
    have eq : k.dest (g z)=k.dest z := by
      rw [(new _ hz).1,(old _ (mem_filter.mp hz).1).1];simp [ne]
    rw [eq]
    have h := prior _ _ m
    exact ⟨h.1,born _ hz,h.2.2⟩
  have hy := (mem_filter.mp h).1
  refine ⟨born _ h,stay _ hy,?_,?_⟩
  · intro n
    have ne : y≠q := fun t => n ((cut.newStem h).mpr t)
    rw [(new _ h).1,(old _ hy).1];simp [ne]
  rw [(new _ h).1,(old _ hy).1]
  by_cases eq : y=q
  · subst y
    rw [s.back cut,(s.mem _ hv).2]
    exact fun m => (safe rfl m).elim
  exact fun _ => .inl (by simp [eq])


theorem advance21 {W : Tree} {A B : List Route}
    (o : orderD (asQ W) (A++(v++[e])::B)) (run : runD firstScene A t)
    (s : Rule21 t.net ([]::A).toFinset t.cell j) (d : moveD t u v e) :
    ∃ k, Rule21 u.net (insert (v++[e]) ([]::A).toFinset) u.cell k := by
  obtain ⟨r,st⟩ := atStage (A:=A) (t:=t) (Q:=asQ W) ⟨⟨_,o⟩,run⟩
  have hv := List.mem_toFinset.mpr (o.2.2 A B v e rfl)
  have ne := orderMissing o
  have h : v++[e] ∈ qcode (asQ W) := by rw [← o.2.1];simp
  have allow := allowedOfGood (codeGood _ _ h)
  have gap := st.gaps v hv e allow ne
  obtain ⟨y,eq,step⟩ := d
  rw [eq]
  cases e
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y true at step
    rw [step.2]
    exact single21 s hv true step.1 ne
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y false at step
    rw [step.2]
    exact single21 s hv false step.1 ne
  · change duplicateAt t.net u.net (t.cell v) y false at step
    obtain ⟨q,hq,path,g,i,a,m,rfl⟩ := step
    rw [m]
    exact duplicate21 s hv (a:=false) ⟨st.ok,hq,path,(s.mem v hv).1,gap,i,a⟩ ne (by simp)
  change duplicateAt t.net u.net (t.cell v) y true at step
  obtain ⟨q,hq,path,g,i,a,m,rfl⟩ := step
  rw [m]
  refine duplicate21 s hv (a:=true) ⟨st.ok,hq,path,(s.mem v hv).1,gap,i,a⟩ ne ?_
  rintro _ (eq|last)
  · subst v
    simp [qcode,asQ,chi] at h
  exact allow _ last rfl

theorem assembled21 {W : Tree} {A : List Route} (p : initialD (asQ W) A t) :
    ∃ k, Rule21 t.net ([]::A).toFinset t.cell k := by
  induction A using List.reverseRecOn generalizing t with
  | nil =>
    have eq : t=firstScene := p.2
    simpa [eq] using blank21
  | append_singleton A z ih =>
    obtain ⟨⟨B,h⟩,run⟩ := p
    have o : orderD (asQ W) (A++z::B) := by simpa using h
    obtain ⟨s,prev,last⟩ := (runAppend _ A [z] _).mp run
    obtain ⟨j,rule⟩ := ih (t:=s) ⟨⟨_,o⟩,prev⟩
    obtain ⟨v,e,w,rfl,d,r⟩ := last
    change t=w at r
    subst w
    rw [show ([]::(A++[v++[e]])).toFinset = insert (v++[e]) ([]::A).toFinset by ext; simp;tauto]
    exact advance21 o prev rule d

theorem rename21 (s : Rule21 F T C j) (inj : Set.InjOn g (↑F.cells : Set Cell)) :
    ∃ k, Rule21 (rename g F) T (fun v => g (C v)) k := by
  let inv := Function.invFunOn g (↑F.cells : Set Cell)
  let k : Map21 := ⟨fun x => j.dest (inv x),fun x => j.col (inv x)⟩
  have pull (x) (h : x ∈ F.cells) : k.dest (g x)=j.dest x ∧ k.col (g x)=j.col x := by
    have e : inv (g x)=x := inj.leftInvOn_invFunOn h
    simp [k,e]
  have cell (x) (h : x ∈ F.cells) : g x ∈ (rename g F).cells := mem_image_of_mem _ h
  have keep (x) (h : x ∈ stems F) : g x ∈ stems (rename g F) := by
    refine mem_sdiff.mpr ⟨cell _ (cellOf h),?_⟩
    intro n
    obtain ⟨z,hz,e⟩ := mem_image.mp n
    exact (mem_sdiff.mp h).2 (inj (s.filled hz) (cellOf h) e ▸ hz)
  refine ⟨k,?_,?_,?_,?_,?_⟩
  · exact image_mono _ s.filled
  · intro v h
    obtain ⟨hv,ev⟩ := s.mem v h
    exact ⟨keep _ hv,(pull _ (cellOf hv)).1.trans ev⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [(pull _ hz).1,(pull _ hz).2]
    exact s.tag _ hz
  · intro x y e
    obtain ⟨⟨u,v⟩,uv,t⟩ := mem_image.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    obtain ⟨hu,hv,q⟩ := s.rise uv
    exact ⟨cell _ hu,cell _ hv,by rw [(pull _ hu).2,(pull _ hv).2,q]⟩
  intro x y e
  obtain ⟨⟨u,v⟩,uv,t⟩ := mem_image.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
  obtain ⟨hu,hv,q,n⟩ := s.flow uv
  rw [(pull _ hu).1,(pull _ hv).1]
  refine ⟨cell _ hu,cell _ hv,fun z => q (fun h => z (keep _ h)),?_⟩
  intro p
  rcases n p with eq|⟨w,hw,a,rfl⟩
  · exact .inl eq
  exact .inr ⟨w,hw,a,rfl⟩


variable {W : Tree} {Q : Cell} {c : Word → Cell}
theorem Rule21.same (s : Rule21 F T C j) (p : reach F true x y) : j.col x=j.col y := by
  induction p with
  | refl => rfl
  | tail _ t ih => exact ih.trans (s.rise t).2.2

theorem Rule21.untilParent (s : Rule21 F T C j) (p : reach F false x y)
    (east : east21 v) (absent : ∀ u, v=u++[.E] → ¬reach F false x (C u))
    (d : j.dest y=v) : j.dest x=v := by
  induction p with
  | refl => exact d
  | @tail y z m f ih =>
    rcases (s.flow f).2.2.2 (d.symm ▸ east) with eq|⟨u,_,e,t⟩
    · exact ih (eq.trans d)
    exact (absent _ (d.symm.trans e) (t ▸ m)).elim

theorem routeParent21 {v : Word} {p : Route} (e : pathFrom .E v=p++[.E]) :
    v≠[] ∧ pathFrom .E v.dropLast=p := by
  cases v using List.reverseRecOn with
  | nil => simp [pathFrom] at e
  | append_singleton v i =>
    rw [pathConcat,pathFrom,pathFrom] at e
    exact ⟨by simp,by simpa using (List.append_inj' e (by simp)).1⟩

theorem marked21 (m : marked W F Q c) :
    ∃ j : Map21, ∀ x ∈ W, label .E x=.E →
      ∀ R ∈ crossing F c x, j.col R = pathFrom .E x := by
  obtain ⟨⟨cl,_⟩,_,⟨built,_⟩,_,_,L,t,g,o,run,i,eq,z⟩ := m
  obtain ⟨u,p⟩ := assembled21 (W:=W) (A:=L) (t:=t) ⟨⟨[],by simpa using o⟩,run⟩
  obtain ⟨j,s⟩ := rename21 p i
  rw [eq,o.2.1] at s
  refine ⟨j,?_⟩
  intro x hx east R cross
  obtain ⟨_,y,⟨hy,r,_,parent⟩,t'⟩ := cross
  have e : east21 (pathFrom .E x) := by
    by_cases n : x=[]
    · exact .inl (by rw [n,pathFrom])
    exact .inr (by rw [pathLabel _ _ n,east])
  have d : j.dest (c x)=pathFrom .E x := by
    rw [z x hx]
    exact (s.mem _ (pathNode hx)).2
  have k : j.dest y=pathFrom .E x := by
    refine s.untilParent r e ?_ d
    intro u q edge
    obtain ⟨ne,k⟩ := routeParent21 q
    have h : x.dropLast ∈ W := by
      apply cl x.dropLast [x.getLast ne]
      rw [List.dropLast_append_getLast ne]
      exact hx
    rw [← k,← z _ h] at edge
    obtain ⟨path,diff⟩ := parent ne
    exact (climbs built path diff).not_ge (climbs built edge diff.symm).le
  exact (s.same t').trans ((s.tag y hy (k.symm ▸ e)).trans k)

theorem prove_claim_21 : Audit.A8255.claim_21 := by
  intro W F Q c m x hx ex a ha _ ne ea
  obtain ⟨j,k⟩ := marked21 m
  apply Set.eq_empty_of_forall_notMem
  intro R h
  have e := (k x hx ex R h.1).symm.trans (k a ha ea R h.2)
  exact ne (by simpa only [invertPath] using congrArg (recover .E) e)

end Sub.S10417
