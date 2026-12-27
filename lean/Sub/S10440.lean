import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10440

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


-- Structural description of the intermediate drawings. One source, a rank
-- and matchings in both directions allow a topological traversal.
-- The last two laws say exactly where a double gluing must be used.
def vacantD (F : Fish) (x : Cell) : Prop := ∀ b y, (y,x) ∉ bonds F b
structure FrameD (F : Fish) : Prop where
  sides : ∀ b, Proper F.cells (bonds F b)
  unique : ∃ o ∈ F.cells, vacantD F o ∧ ∀ x ∈ F.cells, vacantD F x → x = o
  pair : ∀ b, ∀ {u v z : Cell}, (u,z) ∈ bonds F (!b) → (v,z) ∈ bonds F b →
    ∃ c ∈ F.filled, (c,u) ∈ bonds F b ∧ (c,v) ∈ bonds F (!b)
  tile : ∀ b, ∀ c ∈ F.filled, ∃ u v z,
    (c,u) ∈ bonds F b ∧ (c,v) ∈ bonds F (!b) ∧
    (u,z) ∈ bonds F (!b) ∧ (v,z) ∈ bonds F b

variable {o : Cell}

inductive WalkD (F : Fish) (o : Cell) : Cell → List Bool → Prop where
  | start : WalkD F o o []
  | step {x y p b} : WalkD F o x p → (x,y) ∈ bonds F b → WalkD F o y (p++[b])

theorem WalkD.length {p} (h : WalkD F o x p) (cr : Correct F r) : p.length ≤ r.ht x := by
  induction h with
  | start => simp
  | step _ e ih =>
    have := (cr.step e).2.2.1
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem WalkD.unpack {p} : WalkD F o y p →
    (y=o ∧ p=[]) ∨ ∃ x t b, WalkD F o x t ∧ (x,y) ∈ bonds F b ∧ p=t++[b] := by
  rintro (h|⟨w,e⟩)
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨_,_,_,w,e,rfl⟩

theorem WalkD.terminal {p} (h : WalkD F o x p) (f : FrameD F) (k : WalkD F o y p) : x=y := by
  induction h generalizing y with
  | start =>
    rcases WalkD.unpack k with ⟨e,_⟩ | ⟨_,_,_,_,_,e⟩
    · exact e.symm
    simp at e
  | @step u v p b _ e ih =>
    rcases WalkD.unpack k with ⟨_,e⟩ | ⟨z,t,a,w,j,g⟩
    · simp at *
    obtain ⟨rfl,lab⟩ := List.append_inj' g (by simp)
    have eq : b=a := (List.cons.inj lab).1
    subst a
    rw [← ih w] at j
    exact (f.sides b).out e j

noncomputable def routeName (cr : Correct F r) (o x : Cell) : Cell :=
  ((List.finite_length_le Bool (r.ht x)).subset
    (show {p | WalkD F o x p} ⊆ _ from fun _ h => WalkD.length h cr)).toFinset

theorem nameMem (cr : Correct F r) {p} : p ∈ routeName cr o x ↔ WalkD F o x p := by
  simp [routeName]

theorem WalkD.nonemptyD (f : FrameD F) (cr : Correct F r) (h : x ∈ F.cells)
    (ho : ∀ y ∈ F.cells, vacantD F y → y=o) : (routeName cr o x).Nonempty := by
  induction x using WellFounded.induction (measure r.ht).wf with
  | h x ih =>
    by_cases n : vacantD F x
    · rw [ho x h n]
      exact ⟨_, (nameMem cr).mpr .start⟩
    unfold vacantD at n
    push Not at n
    obtain ⟨b,y,e⟩ := n
    obtain ⟨p,hp⟩ := ih y (cr.step e).2.2.1 ((f.sides _).ends e).1
    exact ⟨_,(nameMem cr).mpr (.step ((nameMem cr).mp hp) e)⟩

theorem nameInj (f : FrameD F) (cr : Correct F r)
    (ho : ∀ y ∈ F.cells, vacantD F y → y=o) :
    Set.InjOn (routeName cr o) (↑F.cells : Set Cell) := by
  intro x hx y _ h
  obtain ⟨p,hp⟩ := WalkD.nonemptyD f cr hx ho
  exact ((nameMem cr).mp hp).terminal f ((nameMem cr).mp (h ▸ hp))

theorem startName (cr : Correct F r) (n : vacantD F o) :
    routeName cr o o = headCell := by
  ext p
  rw [nameMem,headCell,mem_singleton]
  constructor
  · intro h
    rcases WalkD.unpack h with ⟨_,rfl⟩ | ⟨_,_,_,_,e,_⟩
    · rfl
    exact (n _ _ e).elim
  rintro rfl
  exact .start

theorem oneName (f : FrameD F) (cr : Correct F r) (n : vacantD F o)
    (e : (x,y) ∈ bonds F b) (m : y ∉ dst (bonds F (!b))) :
    routeName cr o y = pushName b (routeName cr o x) := by
  ext p
  rw [nameMem,pushName,mem_image]
  constructor
  · intro h
    rcases WalkD.unpack h with ⟨rfl,_⟩ | ⟨u,t,a,w,j,rfl⟩
    · exact (n _ _ e).elim
    rcases splitB a b with rfl | rfl
    · rw [(f.sides _).back j e] at w
      exact ⟨t,(nameMem cr).mpr w,rfl⟩
    exact (m (dstOf j)).elim
  rintro ⟨t,ht,rfl⟩
  exact .step ((nameMem cr).mp ht) e

theorem joinDName {u v : Cell} (f : FrameD F) (cr : Correct F r) (n : vacantD F o)
    (e : (u,y) ∈ F.down) (d : (v,y) ∈ F.up) :
    routeName cr o y = joinName (routeName cr o u) (routeName cr o v) := by
  ext p
  rw [nameMem,joinName,mem_union,pushName,pushName,mem_image,mem_image]
  constructor
  · intro h
    rcases WalkD.unpack h with ⟨rfl,_⟩ | ⟨z,t,a,w,j,rfl⟩
    · exact (n false _ e).elim
    cases a
    · rw [(f.sides false).back j e] at w
      exact .inl ⟨t,(nameMem cr).mpr w,rfl⟩
    rw [(f.sides true).back j d] at w
    exact .inr ⟨t,(nameMem cr).mpr w,rfl⟩
  rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact .step ((nameMem cr).mp ht) e
  exact .step ((nameMem cr).mp ht) d


-- Restrict to an initial set of cells, retaining a filled corner precisely
-- when the last cell of its square has been included.
variable {U V : Finset Cell} {B : Bonds} {m : Cell → Cell}

def cornerD (F : Fish) (c y : Cell) := ∃ u v,
  (c,u) ∈ F.up ∧ (c,v) ∈ F.down ∧ (u,y) ∈ F.down ∧ (v,y) ∈ F.up

def bondsD (B : Bonds) (V : Finset Cell) := B.filter (fun e => e.2 ∈ V)
noncomputable def cornersD (F : Fish) (V : Finset Cell) :=
  F.cells.filter fun c => ∃ y ∈ V, cornerD F c y
noncomputable def partD (F : Fish) (V : Finset Cell) (m : Cell → Cell) : Fish :=
  rename m ⟨V,bondsD F.up V,bondsD F.down V,cornersD F V⟩

theorem fullPart (f : FrameD F) (m : Cell → Cell) :
    partD F F.cells m = rename m F := by
  have bu : bondsD F.up F.cells = F.up :=
    filter_true_of_mem (fun e h => ((f.sides true).ends h).2)
  have bd : bondsD F.down F.cells = F.down :=
    filter_true_of_mem (fun e h => ((f.sides false).ends h).2)
  have fill : cornersD F F.cells = F.filled := by
    ext c
    rw [cornersD,mem_filter]
    constructor
    · rintro ⟨_,z,_,u,v,cu,_,uz,vz⟩
      obtain ⟨t,ht,tu,_⟩ := f.pair true uz vz
      rw [(f.sides true).back cu tu]
      exact ht
    intro hc
    obtain ⟨u,v,z,cu,cv,uz,vz⟩ := f.tile true _ hc
    exact ⟨((f.sides true).ends cu).1,z,((f.sides false).ends uz).2,u,v,cu,cv,uz,vz⟩
  rw [partD,bu,bd,fill]

theorem bondsDin (e : (x,y) ∈ B) (p : Proper F.cells B) :
    bondsD B (insert y V) = insert (x,y) (bondsD B V) := by
  ext ⟨u,v⟩
  simp only [bondsD,mem_insert,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨j,rfl|h⟩
    · exact .inl ⟨p.back j e,rfl⟩
    exact .inr ⟨j,h⟩
  rintro (⟨rfl,rfl⟩|⟨j,h⟩)
  · exact ⟨e,.inl rfl⟩
  exact ⟨j,.inr h⟩

theorem bondsDout (n : y ∉ dst B) : bondsD B (insert y V) = bondsD B V := by
  ext ⟨u,v⟩
  simp only [bondsD,mem_insert,mem_filter]
  constructor
  · rintro ⟨j,rfl|h⟩
    · exact (n (dstOf j)).elim
    exact ⟨j,h⟩
  exact fun h => ⟨h.1,.inr h.2⟩

theorem cornersDout (n : y ∉ dst F.up ∨ y ∉ dst F.down) :
    cornersD F (insert y V) = cornersD F V := by
  ext c
  simp only [cornersD,mem_filter]
  constructor
  · rintro ⟨h,z,m,sq⟩
    rcases mem_insert.mp m with rfl|m
    · obtain ⟨u,v,_,_,j,k⟩ := sq
      rcases n with n | n
      · exact (n (dstOf k)).elim
      exact (n (dstOf j)).elim
    exact ⟨h,z,m,sq⟩
  rintro ⟨h,z,m,sq⟩
  exact ⟨h,z,mem_insert_of_mem m,sq⟩

theorem diffCorner (f : FrameD F) (c : Cell) {x y : Cell}
    (m : cornerD F c x) (n : cornerD F c y) : x=y := by
  obtain ⟨u,v,cu,_,ux,_⟩ := m
  obtain ⟨a,b,ca,_,ay,_⟩ := n
  rw [(f.sides true).out cu ca] at ux
  exact (f.sides false).out ux ay

theorem cornersDin {c : Cell} (f : FrameD F) (d : cornerD F c y) :
    cornersD F (insert y V) = insert c (cornersD F V) := by
  obtain ⟨u,v,cu,cv,uy,vy⟩ := d
  ext z
  simp only [cornersD,mem_filter,mem_insert]
  constructor
  · rintro ⟨h,t,rfl|m,sq⟩
    · obtain ⟨i,j,zi,_,iy,_⟩ := sq
      rw [(f.sides false).back iy uy] at zi
      exact .inl ((f.sides true).back zi cu)
    exact .inr ⟨h,t,m,sq⟩
  rintro (rfl|⟨h,t,m,sq⟩)
  · exact ⟨((f.sides true).ends cu).1,y,.inl rfl,u,v,cu,cv,uy,vy⟩
  exact ⟨h,t,.inr m,sq⟩

theorem partDseed (h : vacantD F o) (t : m o = headCell) :
    partD F {o} m = seed := by
  have b (a : Bool) : bondsD (bonds F a) {o} = ∅ := by
    simpa [show bondsD (bonds F a) ∅ = ∅ by simp [bondsD]] using
      (bondsDout (V:=∅) (noDst.mpr (h a)))
  have c : cornersD F {o} = ∅ := by
    have k : cornersD F ∅ = ∅ := by simp [cornersD]
    simpa [k] using (cornersDout (F:=F) (V:=∅) (Or.inl (noDst.mpr (h true))))
  simp [partD,show bondsD F.up {o} = ∅ from b true,show bondsD F.down {o} = ∅ from b false,
    c,rename,t,seed]

theorem partDPush (f : FrameD F) (e : (x,y) ∈ bonds F b) (n : y ∉ dst (bonds F (!b)))
    (t : m y = pushName b (m x)) :
    partD F (insert y V) m =
      if b then upper (partD F V m) (m x) else lower (partD F V m) (m x) := by
  cases b
  · change (x,y) ∈ F.down at e
    change y ∉ dst F.up at n
    simp [partD,bondsDout n,bondsDin e (f.sides false),cornersDout (F:=F) (Or.inl n),
      rename,t,lower]
  change (x,y) ∈ F.up at e
  change y ∉ dst F.down at n
  simp [partD,bondsDout n,bondsDin e (f.sides true),cornersDout (F:=F) (Or.inr n),
    rename,t,upper]

theorem partDJoin {c u v : Cell} (f : FrameD F) (cu : (c,u) ∈ F.up) (cv : (c,v) ∈ F.down)
    (uy : (u,y) ∈ F.down) (vy : (v,y) ∈ F.up) (t : m y = joinName (m u) (m v)) :
    partD F (insert y V) m = glue (partD F V m) (m c) (m u) (m v) := by
  have h : cornerD F c y := ⟨u,v,cu,cv,uy,vy⟩
  simp [partD,bondsDin uy (f.sides false),bondsDin vy (f.sides true),cornersDin f h,
    rename,t,glue]


def DownD (F : Fish) (V : Finset Cell) :=
  ∀ b, ∀ {x y : Cell}, (x,y) ∈ bonds F b → y ∈ V → x ∈ V

theorem partDBonds : bonds (partD F V m) b =
    (bondsD (bonds F b) V).image (Prod.map m m) := by cases b <;> rfl

theorem memD (hy : y ∈ V) (e : (x,y) ∈ bonds F b) :
    (m x,m y) ∈ bonds (partD F V m) b := by
  rw [partDBonds]
  exact mem_image_of_mem (Prod.map m m) (mem_filter.mpr ⟨e,hy⟩)

theorem noForward (f : FrameD F) (i : Set.InjOn m (↑F.cells : Set Cell))
    (h : y ∉ V) (e : (x,y) ∈ bonds F b) : m x ∉ src (bonds (partD F V m) b) := by
  refine noSrc.mpr ?_
  intro z j
  rw [partDBonds] at j
  obtain ⟨⟨u,v⟩,hv,p⟩ := mem_image.mp j
  obtain ⟨uv,av⟩ := mem_filter.mp hv
  have ux : u=x := i ((f.sides b).ends uv).1 ((f.sides b).ends e).1 (Prod.mk.inj p).1
  subst u
  exact h ((f.sides b).out uv e ▸ (show v ∈ V from av))

theorem addPartD (f : FrameD F) (cr : Correct F r) (n : vacantD F o)
    (i : Set.InjOn (routeName cr o) (↑F.cells : Set Cell))
    (sV : V ⊆ F.cells) (h : y ∉ V) (hy : y ∈ F.cells)
    (old : Built (partD F V (routeName cr o))) (cl : DownD F V)
    (d : ∀ b, ∀ z, (z,y) ∈ bonds F b → z ∈ V) (pos : ¬ vacantD F y) :
    Built (partD F (insert y V) (routeName cr o)) := by
  let m := routeName cr o
  have fresh : m y ∉ (partD F V m).cells := by
    intro j
    obtain ⟨z,hz,p⟩ := mem_image.mp j
    exact h (i (sV hz) hy p ▸ hz)
  have cells (x) (hx : x ∈ V) : m x ∈ (partD F V m).cells := mem_image_of_mem _ hx
  by_cases j : y ∈ dst F.up
  · obtain ⟨⟨v,t⟩,vy,eq⟩ := mem_image.mp j
    change t=y at eq
    subst t
    have hv := d true v vy
    by_cases k : y ∈ dst F.down
    · obtain ⟨⟨u,t⟩,uy,eq⟩ := mem_image.mp k
      change t=y at eq
      subst t
      have hu := d false u uy
      obtain ⟨c,_,cu,cv⟩ := f.pair true uy vy
      have hc := cl true cu hu
      have nam := joinDName f cr n uy vy
      have sq : cornerD F c y := ⟨u,v,cu,cv,uy,vy⟩
      rw [partDJoin f cu cv uy vy nam]
      refine Built.NE old (cells _ hc) (cells _ hu) (cells _ hv) (memD (b:=true) hu cu)
        (memD (b:=false) hv cv) (noForward (b:=false) f i h uy)
        (noForward (b:=true) f i h vy) ?_ ?_
      · intro t
        obtain ⟨z,hz,zx⟩ := mem_image.mp t
        obtain ⟨hz,t,ht,st⟩ := mem_filter.mp hz
        have zc := i hz (sV hc) zx
        subst z
        exact h (diffCorner f c st sq ▸ ht)
      rw [← nam]
      exact fresh
    have nam := oneName (b:=true) f cr n vy k
    rw [partDPush (b:=true) f vy k nam]
    refine Built.N old (cells _ hv) (noForward (b:=true) f i h vy) ?_
    rw [← nam]
    exact fresh
  have k : y ∈ dst F.down := by
    by_contra k
    apply pos
    intro b
    cases b
    · exact noDst.mp k
    exact noDst.mp j
  obtain ⟨⟨u,t⟩,uy,eq⟩ := mem_image.mp k
  change t=y at eq
  subst t
  have hu := d false u uy
  have nam := oneName (b:=false) f cr n uy j
  rw [partDPush (b:=false) f uy j nam]
  refine Built.E old (cells _ hu) (noForward (b:=false) f i h uy) ?_
  rw [← nam]
  exact fresh

theorem realizeD (f : FrameD F) (cr : Correct F r) : isFish F := by
  obtain ⟨o,ho,free,uniq⟩ := f.unique
  let m := routeName cr o
  have i := nameInj f cr uniq
  have all (V : Finset Cell) (sV : V ⊆ F.cells) (vo : o ∈ V)
      (cl : DownD F V) : Built (partD F V m) := by
    induction V using Finset.strongInductionOn
    · rename_i V ih
      by_cases one : V = {o}
      · rw [one,partDseed free (startName cr free)]
        exact .one
      have many : (V.erase o).Nonempty := by
        by_contra h
        have e := not_nonempty_iff_eq_empty.mp h
        apply one
        simpa [e] using (insert_erase vo).symm
      obtain ⟨y,hy,maxy⟩ := exists_max_image (V.erase o) r.ht many
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      have pc : DownD F (V.erase y) := by
        intro b x z j hz
        have h₁ := (mem_erase.mp hz).2
        refine mem_erase.mpr ⟨?_,cl b j h₁⟩
        rintro rfl
        have no : z ≠ o := fun d => free b _ (d ▸ j)
        exact not_lt_of_ge (maxy z (mem_erase.mpr ⟨no,h₁⟩)) (cr.step j).2.2.1
      have pm := (erase_subset y V).trans sV
      have prev := ih (V.erase y) (erase_ssubset h) pm (mem_erase.mpr ⟨ne.symm,vo⟩) pc
      have allb : ∀ b, ∀ x, (x,y) ∈ bonds F b → x ∈ V.erase y := by
        intro b x j
        exact mem_erase.mpr ⟨ne_of_apply_ne r.ht (cr.step j).2.2.1.ne,cl b j h⟩
      have done := addPartD f cr free i pm (notMem_erase y V) (sV h) prev pc allb
        (fun q => ne (uniq _ (sV h) q))
      rw [insert_erase h] at done
      exact done
  have e := all F.cells (Subset.refl _) ho (fun b _ _ p _ => ((f.sides b).ends p).1)
  rw [fullPart f] at e
  exact ⟨_,e,m,i,rfl⟩


theorem seedFrame : FrameD seed := by
  constructor
  · intro b; constructor <;> cases b <;> simp [bonds,seed]
  · exact ⟨headCell,by simp [seed],by intro b; cases b <;> simp [bonds,seed],
      by simp [seed]⟩
  · intro b; cases b <;> simp [bonds,seed]
  simp [seed]

theorem appendFrame (f : FrameD F) (hw : w ∈ F.cells) (hy : y ∉ F.cells)
    (fr : w ∉ src (bonds F a)) : FrameD (single F w y a) := by
  constructor
  · intro b
    rw [singleCells]
    rcases splitB b a with rfl | rfl
    · have t : bonds (single F w y b) b = insert (w,y) (bonds F b) := by cases b <;> rfl
      rw [t]
      exact addBond (f.sides _) hw hy fr
    have t : bonds (single F w y a) (!a) = bonds F (!a) := by cases a <;> rfl
    rw [t]
    exact larger (f.sides _) _
  · obtain ⟨o,ho,no,uniq⟩ := f.unique
    refine ⟨o,?_,?_,?_⟩
    · rw [singleCells]; exact mem_insert_of_mem ho
    · intro b x e
      rcases singleEdge.mp e with j|⟨_,_,rfl⟩
      · exact no b x j
      exact hy ho
    intro z hz vz
    rw [singleCells] at hz
    rcases mem_insert.mp hz with rfl|h
    · exact (vz a w (singleEdge.mpr (.inr ⟨rfl,rfl,rfl⟩))).elim
    exact uniq z h (fun b x j => vz b x (singleEdge.mpr (.inl j)))
  · intro b u v z e d
    rcases singleEdge.mp e with e₁|⟨ba,rfl,rfl⟩ <;>
      rcases singleEdge.mp d with d₁|⟨ab,rfl,hz⟩
    · obtain ⟨c,hc,cu,cv⟩ := f.pair b e₁ d₁
      exact ⟨c,by cases a <;> exact hc,singleEdge.mpr (.inl cu),singleEdge.mpr (.inl cv)⟩
    · exact (hy (hz ▸ ((f.sides _).ends e₁).2)).elim
    · exact (hy ((f.sides _).ends d₁).2).elim
    exact (Bool.not_ne_self _ (ba.trans ab.symm)).elim
  intro b c hc
  have h : c ∈ F.filled := by cases a <;> exact hc
  obtain ⟨u,v,z,cu,cv,uz,vz⟩ := f.tile b c h
  exact ⟨u,v,z,singleEdge.mpr (.inl cu),singleEdge.mpr (.inl cv),
    singleEdge.mpr (.inl uz),singleEdge.mpr (.inl vz)⟩


-- Elementary facts about the initial segment copied in D3 or D4.
theorem Cut.backwards (c : Cut F r w q a g) {u v : Cell} (hv : v ∈ segmentTo F a q)
    (e : (u,v) ∈ bonds F a) : u ∈ segmentTo F a q :=
  mem_filter.mpr ⟨(c.ok.step e).1,Relation.ReflTransGen.head e (mem_filter.mp hv).2⟩

theorem Cut.forwards (_c : Cut F r w q a g) (f : FrameD F) {u : Cell}
    (hu : u ∈ segmentTo F a q) (ne : u ≠ q) :
    ∃ v ∈ segmentTo F a q, (u,v) ∈ bonds F a := by
  rcases Relation.ReflTransGen.cases_head (mem_filter.mp hu).2 with h|⟨v,e,t⟩
  · exact (ne h).elim
  exact ⟨v,mem_filter.mpr ⟨((f.sides a).ends e).2,t⟩,e⟩

theorem Cut.parallel (c : Cut F r w q a g) (f : FrameD F) {u v z : Cell}
    (e : (u,v) ∈ bonds F (!a)) (d : (v,z) ∈ bonds F a) :
    z ∈ segmentTo F a q ↔ v ∈ segmentTo F a q := by
  refine ⟨fun hz => c.backwards hz d,fun hv => ?_⟩
  obtain ⟨y,hy,h⟩ := c.forwards f hv (fun t => c.noIncoming (t ▸ e))
  exact (f.sides a).out h d ▸ hy

theorem Cut.regularAlong (c : Cut F r w q a g) (f : FrameD F) :
    Proper (duplicate F a q g).cells (bonds (duplicate F a q g) a) := by
  have p := f.sides a
  constructor
  · intro x y e
    rcases along.mp e with d|⟨u,hu,v,hv,_,rfl,rfl⟩
    · exact ⟨mem_union_left _ (p.ends d).1,mem_union_left _ (p.ends d).2⟩
    exact ⟨mem_union_right _ (mem_image_of_mem _ hu),mem_union_right _ (mem_image_of_mem _ hv)⟩
  · intro x y z e d
    rcases along.mp e with e|⟨u,hu,v,hv,ev,ex,ey⟩ <;>
      rcases along.mp d with d|⟨i,hi,j,hj,dj,dx,dz⟩
    · exact p.out e d
    · exact (c.neq hi (p.ends e).1 dx).elim
    · exact (c.neq hu (p.ends d).1 ex).elim
    have ui := c.inj hu hi (ex.trans dx.symm)
    subst i
    exact ey.symm.trans ((congrArg g (p.out ev dj)).trans dz)
  intro x y z e d
  rcases along.mp e with e|⟨u,hu,v,hv,ev,ex,ez⟩ <;>
    rcases along.mp d with d|⟨i,hi,j,hj,dj,dy,dz⟩
  · exact p.back e d
  · exact (c.neq hj (p.ends e).2 dz).elim
  · exact (c.neq hv (p.ends d).2 ez).elim
  have vj := c.inj hv hj (ez.trans dz.symm)
  subst j
  exact ex.symm.trans ((congrArg g (p.back ev dj)).trans dy)


theorem Cut.regularAcross (c : Cut F r w q a g) (f : FrameD F) :
    Proper (duplicate F a q g).cells (bonds (duplicate F a q g) (!a)) := by
  have p := f.sides (!a)
  constructor
  · intro x y e
    rcases across.mp e with ⟨d,_⟩|⟨u,hu,j,rfl⟩|⟨m,rfl⟩
    · exact ⟨mem_union_left _ (p.ends d).1,mem_union_left _ (p.ends d).2⟩
    · exact ⟨mem_union_left _ (p.ends j).1,mem_union_right _ (mem_image_of_mem _ hu)⟩
    exact ⟨mem_union_right _ (mem_image_of_mem _ m),mem_union_left _ (mem_filter.mp m).1⟩
  · intro x y z e d
    rcases across.mp e with ⟨i,hy⟩|⟨u,hu,iu,ey⟩|⟨hy,ey⟩ <;>
      rcases across.mp d with ⟨j,hz⟩|⟨v,hv,jv,ez⟩|⟨hz,ez⟩
    · exact p.out i j
    · exact (hy (p.out jv i ▸ hv)).elim
    · exact (c.neq hz (p.ends i).1 ez).elim
    · exact (hz (p.out iu j ▸ hu)).elim
    · exact ey.symm.trans ((congrArg g (p.out iu jv)).trans ez)
    · exact (c.neq hz (p.ends iu).1 ez).elim
    · exact (c.neq hy (p.ends j).1 ey).elim
    · exact (c.neq hy (p.ends jv).1 ey).elim
    exact c.inj hy hz (ey.trans ez.symm)
  intro x y z e d
  rcases across.mp e with ⟨i,hi⟩|⟨u,hu,iu,eu⟩|⟨hi,ex⟩ <;>
    rcases across.mp d with ⟨j,hj⟩|⟨v,hv,jv,ev⟩|⟨hj,ey⟩
  · exact p.back i j
  · exact (c.neq hv (p.ends i).2 ev).elim
  · exact (hi hj).elim
  · exact (c.neq hu (p.ends j).2 eu).elim
  · have uv := c.inj hu hv (eu.trans ev.symm)
    subst v
    exact p.back iu jv
  · exact (c.neq hu (mem_filter.mp hj).1 eu).elim
  · exact (hj hi).elim
  · exact (c.neq hv (mem_filter.mp hi).1 ev).elim
  exact ex.symm.trans ey

theorem Cut.liftRoot (c : Cut F r w q a g) (f : FrameD F) :
    ∃ o ∈ (duplicate F a q g).cells, vacantD (duplicate F a q g) o ∧
      ∀ x ∈ (duplicate F a q g).cells, vacantD (duplicate F a q g) x → x=o := by
  let P := segmentTo F a q
  let G := duplicate F a q g
  have old (x) (hx : x ∈ F.cells) : vacantD G x ↔ x ∉ P ∧ vacantD F x := by
    constructor
    · intro free
      have no : x ∉ P := fun h => free (!a) (g x) (across.mpr (.inr (.inr ⟨h,rfl⟩)))
      refine ⟨no,?_⟩
      intro b u d
      rcases splitB b a with eq|eq <;> subst b
      · exact free a u (along.mpr (.inl d))
      exact free (!a) u (across.mpr (.inl ⟨d,no⟩))
    rintro ⟨no,h⟩ b u d
    rcases splitB b a with eq|eq <;> subst b
    · rcases along.mp d with j|⟨_,_,_,m,_,_,t⟩
      · exact h a u j
      exact c.neq m hx t
    rcases across.mp d with ⟨j,_⟩|⟨_,m,_,t⟩|⟨m,_⟩
    · exact h (!a) u j
    · exact c.neq m hx t
    exact no m
  have new (x) (hx : x ∈ P) : vacantD G (g x) ↔ vacantD F x := by
    constructor
    · intro free b u d
      rcases splitB b a with eq|eq <;> subst b
      · exact free a (g u) (along.mpr (.inr ⟨u,c.backwards hx d,x,hx,d,rfl,rfl⟩))
      exact free (!a) u (across.mpr (.inr (.inl ⟨x,hx,d,rfl⟩)))
    intro h b u d
    rcases splitB b a with eq|eq <;> subst b
    · rcases along.mp d with j|⟨i,_,z,m,j,_,t⟩
      · exact c.fresh hx ((f.sides a).ends j).2
      exact h a i (c.inj m hx t ▸ j)
    rcases across.mp d with ⟨j,_⟩|⟨z,m,j,t⟩|⟨m,_⟩
    · exact c.fresh hx ((f.sides (!a)).ends j).2
    · exact h (!a) u (c.inj m hx t ▸ j)
    exact c.fresh hx (mem_filter.mp m).1
  obtain ⟨o,ho,vo,uniq⟩ := f.unique
  refine ⟨if o ∈ P then g o else o,?_,?_,?_⟩
  · split
    · exact mem_union_right _ (mem_image_of_mem _ ‹o ∈ P›)
    exact mem_union_left _ ho
  · split
    · exact (new _ ‹o ∈ P›).mpr vo
    exact (old _ ho).mpr ⟨‹o ∉ P›,vo⟩
  intro x hx vx
  rcases mem_union.mp hx with h|h
  · obtain ⟨n,v⟩ := (old _ h).mp vx
    have eq := uniq x h v
    rw [← eq,ite_eq_right n]
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  have eq := uniq z (mem_filter.mp hz).1 ((new _ hz).mp vx)
  rw [← eq,ite_eq_left hz]


-- Every pair of incoming bonds closes a square. A cut separates the
-- redirected squares from the new ones between the two parallel strips.
theorem Cut.pair (c : Cut F r w q a g) (f : FrameD F) {u v z : Cell}
    (e : (u,z) ∈ bonds (duplicate F a q g) (!a)) (d : (v,z) ∈ bonds (duplicate F a q g) a) :
    ∃ x ∈ (duplicate F a q g).filled,
      (x,u) ∈ bonds (duplicate F a q g) a ∧ (x,v) ∈ bonds (duplicate F a q g) (!a) := by
  rcases along.mp d with dv|⟨i,hi,j,hj,ij,rfl,rfl⟩
  · rcases across.mp e with ⟨eu,hz⟩|⟨_,hx,_,t⟩|⟨hz,rfl⟩
    · obtain ⟨x,hx,xu,xv⟩ := f.pair a eu dv
      exact ⟨x,mem_union_left _ hx,along.mpr (.inl xu),
        across.mpr (.inl ⟨xv,fun hv => hz ((c.parallel f xv dv).mpr hv)⟩)⟩
    · exact (c.neq hx ((f.sides a).ends dv).2 t).elim
    have hv := c.backwards hz dv
    exact ⟨g v,mem_union_right _
      (mem_image_of_mem _ (mem_erase.mpr ⟨c.segmentEnd hv hz dv,hv⟩)),
      along.mpr (.inr ⟨v,hv,z,hz,dv,rfl,rfl⟩),across.mpr (.inr (.inr ⟨hv,rfl⟩))⟩
  rcases across.mp e with ⟨eu,_⟩|⟨k,hk,uk,t⟩|⟨hx,_⟩
  · exact (c.fresh hj ((f.sides (!a)).ends eu).2).elim
  · have kj := c.inj hk hj t
    subst k
    obtain ⟨x,hx,xu,xi⟩ := f.pair a uk ij
    exact ⟨x,mem_union_left _ hx,along.mpr (.inl xu),
      across.mpr (.inr (.inl ⟨i,hi,xi,rfl⟩))⟩
  exact (c.fresh hj (mem_filter.mp hx).1).elim

theorem Cut.tile (c : Cut F r w q a g) (f : FrameD F) {x : Cell}
    (hx : x ∈ (duplicate F a q g).filled) :
    ∃ u v z, (x,u) ∈ bonds (duplicate F a q g) a ∧ (x,v) ∈ bonds (duplicate F a q g) (!a) ∧
      (u,z) ∈ bonds (duplicate F a q g) (!a) ∧ (v,z) ∈ bonds (duplicate F a q g) a := by
  rcases mem_union.mp hx with k|k
  · obtain ⟨u,v,z,xu,xv,uz,vz⟩ := f.tile a x k
    by_cases hz : z ∈ segmentTo F a q
    · have hv := c.backwards hz vz
      exact ⟨u,g v,g z,along.mpr (.inl xu),
        across.mpr (.inr (.inl ⟨v,hv,xv,rfl⟩)),across.mpr (.inr (.inl ⟨z,hz,uz,rfl⟩)),
        along.mpr (.inr ⟨v,hv,z,hz,vz,rfl,rfl⟩)⟩
    have hv := mt (c.parallel f xv vz).mpr hz
    exact ⟨u,v,z,along.mpr (.inl xu),across.mpr (.inl ⟨xv,hv⟩),
      across.mpr (.inl ⟨uz,hz⟩),along.mpr (.inl vz)⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp k
  obtain ⟨ne,h⟩ := mem_erase.mp hi
  obtain ⟨j,hj,e⟩ := c.forwards f h ne
  exact ⟨g j,i,j,along.mpr (.inr ⟨i,h,j,hj,e,rfl,rfl⟩),
    across.mpr (.inr (.inr ⟨h,rfl⟩)),across.mpr (.inr (.inr ⟨hj,rfl⟩)),along.mpr (.inl e)⟩

theorem Cut.frame (c : Cut F r w q a g) (f : FrameD F) : FrameD (duplicate F a q g) := by
  refine ⟨?_,c.liftRoot f,?_,?_⟩
  · intro b
    rcases splitB b a with eq|eq <;> subst b
    · exact c.regularAlong f
    exact c.regularAcross f
  · intro b u v z j k
    rcases splitB b a with eq|eq <;> subst b
    · exact c.pair f j k
    rw [Bool.not_not] at j ⊢
    obtain ⟨d,m,h,t⟩ := c.pair f k j
    exact ⟨d,m,t,h⟩
  intro b x h
  rcases splitB b a with eq|eq <;> subst b
  · exact c.tile f h
  rw [Bool.not_not]
  obtain ⟨i,j,k,t,u,v,d⟩ := c.tile f h
  exact ⟨j,i,k,u,t,d,v⟩


theorem preserveDup (p : Correct F r) (hw : w ∈ stems F)
    (k : Back F r (!a) w) (du : duplicateAt F G w y a) (f : FrameD F) : FrameD G := by
  obtain ⟨q,hq,e,g,inj,dj,rfl,rfl⟩ := du
  exact (show Cut F r w q a g from ⟨p,hq,e,hw,k,inj,dj⟩).frame f

theorem preserveFrame (p : Correct t.net r) (hw : t.cell v ∈ stems t.net)
    (k : Gap t.net r (t.cell v) e) (m : moveD t u v e) (f : FrameD t.net) : FrameD u.net := by
  obtain ⟨y,_,step⟩ := m
  cases e
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y true at step
    rw [step.2]
    exact appendFrame (a:=true) f (cellOf hw) step.1 k
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y false at step
    rw [step.2]
    exact appendFrame (a:=false) f (cellOf hw) step.1 k
  · exact preserveDup (a:=false) p hw k step f
  exact preserveDup (a:=true) p hw k step f

theorem shiftD {Q : Quad} {A B : List Route} (o : orderD Q (A++(v++[e])::B))
    (h : runD firstScene A t) (m : moveD t u v e) (f : FrameD t.net) : FrameD u.net := by
  obtain ⟨r,st⟩ := atStage (Q:=Q) (A:=A) (t:=t) ⟨⟨_,o⟩,h⟩
  have hv := List.mem_toFinset.mpr (o.2.2 A B v e rfl)
  have hg : goodRoute (v++[e]) := by
    apply codeGood Q
    rw [← o.2.1]
    simp
  exact preserveFrame st.ok (st.bij.mapsTo hv)
    (st.gaps _ hv e (allowedOfGood hg) (orderMissing o)) m f

theorem framesAt {Q : Quad} {A : List Route} (h : initialD Q A t) : FrameD t.net := by
  induction A using List.reverseRecOn generalizing t with
  | nil =>
    have he : t=firstScene := h.2
    rw [he]
    exact seedFrame
  | append_singleton A z ih =>
    obtain ⟨⟨B,order⟩,run⟩ := h
    have o : orderD Q (A++z::B) := by simpa using order
    obtain ⟨u,prior,last⟩ := (runAppend _ A [z] _).mp run
    obtain ⟨p,d,l,rfl,m,endEq⟩ := last
    change t=l at endEq
    subst l
    exact shiftD o prior m (ih (t:=u) ⟨⟨_,o⟩,prior⟩)

-- To perform a move, first trace the transverse strip back to its start.
-- Freshness is easy because temporary cell names form an infinite set.
theorem backToStart (p : Correct F r) (hw : w ∈ F.cells) (a : Bool) :
    ∃ q ∈ roots F a, reach F a q w := by
  induction w using WellFounded.induction (measure r.ht).wf with
  | h w ih =>
    by_cases i : w ∈ dst (bonds F a)
    · obtain ⟨⟨x,y⟩,e,t⟩ := mem_image.mp i
      change y=w at t
      subst y
      obtain ⟨q,hq,m⟩ := ih x (p.step e).2.2.1 (p.step e).1
      exact ⟨q,hq,Relation.ReflTransGen.tail m e⟩
    exact ⟨w,mem_sdiff.mpr ⟨hw,i⟩,Relation.ReflTransGen.refl⟩

theorem possibleDup (p : Correct F r) (hw : w ∈ F.cells) (a : Bool) :
    ∃ G y, duplicateAt F G w y a := by
  obtain ⟨q,hq,m⟩ := backToStart p hw (!a)
  let S := (↑F.cells : Set Cell)ᶜ
  have : Infinite S := Set.infinite_coe_iff.mpr F.cells.finite_toSet.infinite_compl
  let g : Cell → Cell := fun x => (Infinite.natEmbedding S (Encodable.encode x)).val
  have inj : Function.Injective g :=
    Subtype.val_injective.comp ((Infinite.natEmbedding S).injective.comp Encodable.encode_injective)
  refine ⟨_,_,q,hq,m,g,inj.injOn,?_,rfl,rfl⟩
  refine disjoint_left.mpr ?_
  intro x hx j
  obtain ⟨y,_,rfl⟩ := mem_image.mp j
  exact (Infinite.natEmbedding S (Encodable.encode y)).property hx

theorem possibleStep (p : Correct t.net r) (h : t.cell v ∈ t.net.cells) (e : Dir) :
    ∃ u, moveD t u v e := by
  obtain ⟨y,hy⟩ := t.net.cells.exists_notMem
  cases e
  · exact ⟨⟨single t.net (t.cell v) y true,Function.update t.cell (v++[.N]) y⟩,y,rfl,hy,rfl⟩
  · exact ⟨⟨single t.net (t.cell v) y false,Function.update t.cell (v++[.E]) y⟩,y,rfl,hy,rfl⟩
  · obtain ⟨G,z,d⟩ := possibleDup p h false
    exact ⟨⟨G,Function.update t.cell (v++[.S]) z⟩,z,rfl,d⟩
  obtain ⟨G,z,d⟩ := possibleDup p h true
  exact ⟨⟨G,Function.update t.cell (v++[.W]) z⟩,z,rfl,d⟩

theorem realizableRun {Q : Quad} {A B : List Route} (o : orderD Q (A++B)) :
    ∃ t, runD firstScene A t := by
  induction A using List.reverseRecOn generalizing B with
  | nil => exact ⟨firstScene,rfl⟩
  | append_singleton A z ih =>
    have ord : orderD Q (A++z::B) := by simpa using o
    obtain ⟨t,h⟩ := ih ord
    obtain ⟨r,st⟩ := atStage (Q:=Q) (A:=A) (t:=t) ⟨⟨_,ord⟩,h⟩
    cases z using List.reverseRecOn with
    | nil =>
      have nd : (([]::A)++[]::B).Nodup := ord.1
      exact ((List.nodup_append.mp nd).2.2 _ List.mem_cons_self _ List.mem_cons_self rfl).elim
    | append_singleton v e =>
      have hv := List.mem_toFinset.mpr (ord.2.2 A B v e rfl)
      obtain ⟨u,m⟩ := possibleStep st.ok (cellOf (st.bij.mapsTo hv)) e
      exact ⟨u,(runAppend _ A _ _).mpr ⟨t,h,v,e,u,rfl,m,rfl⟩⟩

structure Names14 (F G : Fish) (g : Cell → Cell) : Prop where
  inj : Set.InjOn g (↑F.cells : Set Cell)
  eq : rename g F=G

theorem Names14.cells (p : Names14 F G g) : F.cells.image g=G.cells := by rw [←p.eq];rfl
theorem Names14.filled (p : Names14 F G g) : F.filled.image g=G.filled := by rw [←p.eq];rfl
theorem Names14.edges (p : Names14 F G g) (b : Bool) :
    (bonds F b).image (Prod.map g g)=bonds G b := by rw [←p.eq];cases b <;> rfl

theorem Names14.maps (p : Names14 F G g) (hx : x ∈ F.cells) : g x ∈ G.cells := by
  rw [← p.cells]
  exact mem_image_of_mem _ hx

theorem Names14.walk (p : Names14 F G g) (h : reach F a x y) : reach G a (g x) (g y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rw [←p.edges]
    exact mem_image_of_mem (Prod.map g g) e

theorem Names14.trace (p : Names14 F G g) (d : FrameD F)
    (hx : x ∈ F.cells) (h : reach G a (g x) z) :
    ∃ y ∈ F.cells, g y=z ∧ reach F a x y := by
  induction h with
  | refl => exact ⟨x,hx,rfl,.refl⟩
  | tail _ e ih =>
    obtain ⟨y,hy,rfl,r⟩ := ih
    rw [←p.edges] at e
    obtain ⟨⟨w,v⟩,m,k⟩ := mem_image.mp e
    obtain ⟨hw,hv⟩ := (d.sides a).ends m
    obtain ⟨u,t⟩ := Prod.mk.inj k
    have wy := p.inj hw hy u
    subst w
    exact ⟨v,hv,t,.tail r m⟩

theorem Names14.root (p : Names14 F G g) (d : FrameD F) (hq : q ∈ roots F a) :
    g q ∈ roots G a := by
  obtain ⟨hq,miss⟩ := mem_sdiff.mp hq
  refine mem_sdiff.mpr ⟨p.maps hq,noDst.mpr ?_⟩
  intro z h
  rw [←p.edges] at h
  obtain ⟨⟨x,y⟩,e,k⟩ := mem_image.mp h
  have l := p.inj ((d.sides a).ends e).2 hq (Prod.mk.inj k).2
  subst y
  exact miss (dstOf e)

theorem subTreeMem17 {W : Tree} {i : Slot} {v : Word} :
    v ∈ subT W i ↔ i::v ∈ W := by
  constructor
  · intro h
    obtain ⟨w,m,rfl⟩ := mem_image.mp h
    obtain ⟨mw,eq⟩ := mem_filter.mp m
    cases w with
    | nil => simp at eq
    | cons j w =>
      have : j=i := Option.some.inj eq
      subst j
      exact mw
  exact fun m => mem_image.mpr ⟨i::v,mem_filter.mpr ⟨m,rfl⟩,rfl⟩

-- With initial direction E the three arms are N, E, S.  There is no W arm.
theorem codeTree17 {W : Tree} (rt : [] ∈ W) : qcode (asQ W)=chi .E W := by
  ext z
  constructor
  · intro m
    cases z with
    | nil => exact mem_image.mpr ⟨[],rt,rfl⟩
    | cons d v =>
      obtain ⟨w,h,rfl⟩ := mem_image.mp ((inChi d _ v).mp m)
      cases d with
      | N => exact mem_image.mpr ⟨.L::w,subTreeMem17.mp h,rfl⟩
      | E => exact mem_image.mpr ⟨.M::w,subTreeMem17.mp h,rfl⟩
      | S => exact mem_image.mpr ⟨.R::w,subTreeMem17.mp h,rfl⟩
      | W => exact (notMem_empty w h).elim
  intro m
  obtain ⟨w,h,rfl⟩ := mem_image.mp m
  cases w with
  | nil => simp [pathFrom,qcode]
  | cons i w =>
    rw [pathFrom,inChi]
    have armEq : arm (asQ W) (jump .E i) = subT W i := by cases i <;> rfl
    rw [armEq]
    exact mem_image_of_mem _ (subTreeMem17.mpr h)

theorem cutPath17 {w : Word} {d : Dir} {u v : Route} (e : pathFrom d w=u++v) :
    ∃ l r, w=l++r ∧ pathFrom d l=u := by
  induction u generalizing w d with
  | nil => exact ⟨[],w,rfl,rfl⟩
  | cons a u ih =>
    cases w with
    | nil => simp [pathFrom] at e
    | cons i w =>
      rw [pathFrom,List.cons_append] at e
      obtain ⟨eq,rest⟩ := List.cons.inj e
      obtain ⟨l,r,rfl,b⟩ := ih rest
      exact ⟨i::l,r,rfl,by rw [pathFrom,b,eq]⟩

theorem closedChi17 {W : Tree} (h : closed W) (d : Dir) : closed (chi d W) := by
  intro u v m
  obtain ⟨w,hw,e⟩ := mem_image.mp m
  obtain ⟨l,r,rfl,k⟩ := cutPath17 e
  exact mem_image.mpr ⟨l,h l r hw,k⟩

-- Sorting non-root routes by length puts every parent before its children.
theorem orderCode17 {Q : Quad} (h : closed (qcode Q)) : ∃ L, orderD Q L := by
  let S := (qcode Q).erase []
  let cmp := fun a b : Route => decide (a.length ≤ b.length)
  let L := S.toList.mergeSort cmp
  have perm : L.Perm S.toList := List.mergeSort_perm _ _
  have sorted : L.Pairwise (fun a b => a.length ≤ b.length) := by
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort (le:=cmp)
      (fun a b c => by simp only [cmp,decide_eq_true_eq]; exact Nat.le_trans)
      (fun a b => by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total _ _) S.toList
  have mem (p : Route) : p ∈ L ↔ p ≠ [] ∧ p ∈ qcode Q := by
    rw [perm.mem_iff,mem_toList,mem_erase]
  have all : ([]::L).toFinset=qcode Q := by
    ext p
    rw [List.mem_toFinset,List.mem_cons,mem]
    by_cases e : p=[]
    · simp [e,qcode]
    simp [e]
  refine ⟨L,List.nodup_cons.mpr ⟨fun m => ((mem _).mp m).1 rfl,
    perm.nodup_iff.mpr S.nodup_toList⟩,all,?_⟩
  intro A B p d e
  have child : p++[d] ∈ L := by rw [e]; simp
  have parent : p ∈ ([]::L).toFinset := by
    rw [all]
    exact h p [d] ((mem _).mp child).2
  rw [List.mem_toFinset,e,List.mem_cons,List.mem_append,List.mem_cons] at parent
  rcases parent with r|r|r|r
  · exact List.mem_cons.mpr (.inl r)
  · exact List.mem_cons.mpr (.inr r)
  · simpa using congrArg List.length r
  rw [e] at sorted
  have bad := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 p r
  simp at bad

theorem orderTree17 {W : Tree} (h : closed W) (rt : [] ∈ W) : ∃ L, orderD (asQ W) L :=
  orderCode17 (by rw [codeTree17 rt]; exact closedChi17 h .E)

theorem Names14.mapStems17 (p : Names14 F G g) (h : Correct F r) :
    (stems F).image g=stems G := by
  ext y
  rw [stems,stems,mem_sdiff,←p.cells,←p.filled]
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨mx,miss⟩ := mem_sdiff.mp hx
    refine ⟨mem_image_of_mem _ mx,?_⟩
    intro he
    obtain ⟨z,hz,eq⟩ := mem_image.mp he
    exact miss (p.inj (h.inside hz) mx eq ▸ hz)
  rintro ⟨m,no⟩
  obtain ⟨x,mx,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mx,fun hx => no (mem_image_of_mem _ hx)⟩)

-- The absent west arm rules out any other stem above the root, even
-- when the cells in the drawing have been renamed.
theorem markedTop17 {W : Tree} {Q : Cell} {c : Word → Cell} (m : marked W F Q c) :
    topStem F Q (c []) := by
  obtain ⟨_,rt,_,_,re,L,t,g,o,run,inj,eq,idc⟩ := m
  have init : initialD (asQ W) L t := ⟨⟨[],by simpa using o⟩,run⟩
  obtain ⟨r,st⟩ := atStage init
  rw [o.2.1] at st
  have root : [] ∈ qcode (asQ W) := by simp [qcode]
  have w : t.cell [] ∈ stems t.net := st.bij.mapsTo root
  have back : Back t.net r false (t.cell []) :=
    st.gaps [] root .W (by simp [allowedDir]) (by simp [qcode,asQ,chi])
  have p : Names14 t.net F g := ⟨inj,eq⟩
  refine ⟨?_,re,?_⟩
  · rw [idc [] rt,pathFrom,←p.mapStems17 st.ok]
    exact mem_image_of_mem _ w
  intro x hx _ walk
  rw [←p.mapStems17 st.ok] at hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [idc [] rt,pathFrom] at walk ⊢
  obtain ⟨z,hz,k,j⟩ := p.trace (framesAt init) (cellOf hy) walk
  have zy := p.inj hz (cellOf w) k
  subst z
  exact congrArg g (frontUnique st.ok w back j hy)

theorem existsMarked17 {n : ℕ} (hn : 1 ≤ n) {T : Tree} (h : T ∈ trees n) :
    ∃ F Q c, marked T F Q c ∧ topStem F Q (c []) := by
  have pos : 0 < T.card := by rw [h.2]; exact hn
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have rt : [] ∈ T := h.1 [] i hi
  obtain ⟨L,o⟩ := orderTree17 h.1 rt
  have ord : orderD (asQ T) (L++[]) := by simpa using o
  obtain ⟨t,run⟩ := realizableRun ord
  have init : initialD (asQ T) L t := ⟨⟨[],ord⟩,run⟩
  obtain ⟨r,st⟩ := atStage init
  have frame := framesAt init
  obtain ⟨F,built,g,inj,eq⟩ := realizeD frame st.ok
  have names : Names14 t.net F g := ⟨inj,eq⟩
  have size : sizeF F=T.card := by
    have card : ([]::L).toFinset.card=(stems t.net).card := by
      refine card_bij (fun u _ => t.cell u) (fun _ hu => st.bij.mapsTo hu)
        (fun _ hu _ hv e => st.bij.injOn hu hv e) ?_
      intro y hy
      obtain ⟨u,hu,k⟩ := st.bij.surjOn hy
      exact ⟨u,hu,k⟩
    rw [←(prove_claim_5 F built).2,←names.mapStems17 st.ok,card_image_of_injOn,
      ←card,o.2.1,codeTree17 rt,chi,card_image_of_injective _
        (Function.LeftInverse.injective (invertPath _))]
    exact fun _ hx _ hy e => inj (cellOf hx) (cellOf hy) e
  have w : t.cell [] ∈ stems t.net := st.bij.mapsTo (by simp)
  obtain ⟨q,hq,walk⟩ := backToStart st.ok (cellOf w) false
  let c := fun v => g (t.cell (pathFrom .E v))
  have m : marked T F (g q) c :=
    ⟨⟨h.1,rfl⟩,rt,⟨built,size⟩,names.root frame hq,names.walk walk,L,t,g,o,run,
      inj,eq,fun _ _ => rfl⟩
  exact ⟨F,g q,c,m,markedTop17 m⟩

-- A nonempty part of a strip with no stem in its interior. A duplication
-- may subdivide such a path, but cannot insert a stem into its interior.
inductive Span17 (F : Fish) (b : Bool) (x : Cell) : Cell → Prop where
  | edge {y : Cell} : (x,y) ∈ bonds F b → Span17 F b x y
  | step {y z : Cell} : Span17 F b x y → y ∉ stems F → (y,z) ∈ bonds F b → Span17 F b x z

theorem Span17.join (h : Span17 F b x y) (no : y ∉ stems F) (k : Span17 F b y z) :
    Span17 F b x z := by
  induction k with
  | edge e => exact .step h no e
  | step _ n e ih => exact .step ih n e

def Lift17 (F G : Fish) (g : Cell → Cell) :=
  ∀ {b x y}, (x,y) ∈ bonds F b →
    Span17 G b (g x) (g y) ∧ (x ∉ stems F → g x ∉ stems G)

theorem Span17.map (h : Span17 F b x y) (l : Lift17 F G g) : Span17 G b (g x) (g y) := by
  induction h with
  | edge e => exact (l e).1
  | step _ n e ih => exact ih.join ((l e).2 n) (l e).1

theorem Span17.walk (h : Span17 F b x y) : reach F b x y := by
  induction h with
  | edge e => exact .single e
  | step _ _ e ih => exact .tail ih e

theorem Span17.next (h : Span17 F b x y) (built : Built F)
    (hx : x ∈ stems F) (hy : y ∈ stems F) : nextStem F b x y := by
  have lt : ht x < ht y := by
    clear hy
    induction h with
    | edge e => exact grow built e
    | step _ _ e ih => exact ih.trans (grow built e)
  refine ⟨hx,hy,fun eq => (ne_of_lt lt) (congrArg ht eq),h.walk,?_⟩
  intro z hz xz zy
  clear lt hy
  induction h with
  | edge e =>
    cases zy with
    | refl => exact .inr rfl
    | tail zu f =>
      have eq := (straight built b).back f e
      rw [eq] at zu
      exact .inl (by
        by_contra ne
        exact lt_asymm (climbs built zu ne) (climbs built xz (Ne.symm ne)))
  | step _ n e ih =>
    cases zy with
    | refl => exact .inr rfl
    | tail zu f =>
      rw [(straight built b).back f e] at zu
      exact .inl ((ih zu).resolve_right (fun eq => n (eq ▸ hz)))

def Arc17 (F : Fish) (d : Dir) (x y : Cell) :=
  match d with
  | .N => Span17 F true x y
  | .E => Span17 F false x y
  | .S => Span17 F true y x
  | .W => Span17 F false y x

theorem Arc17.map (h : Arc17 F e x y) (l : Lift17 F G g) : Arc17 G e (g x) (g y) := by
  cases e <;> exact Span17.map h l

theorem Arc17.sideOf (h : Arc17 F e x y) (built : Built F)
    (hx : x ∈ stems F) (hy : y ∈ stems F) : side F e x y := by
  cases e
  · exact Span17.next h built hx hy
  · exact Span17.next h built hx hy
  · exact Span17.next h built hy hx
  exact Span17.next h built hy hx

theorem Cut.lift17 (c : Cut F r w q a g) : Lift17 F (duplicate F a q g) id := by
  intro b u v e
  refine ⟨?_,fun n m => n ((c.oldStem (c.ok.step e).1).mp m)⟩
  rcases splitB b a with rfl|rfl
  · exact .edge (along.mpr (.inl e))
  by_cases hv : v ∈ segmentTo F a q
  · have no : g v ∉ stems (duplicate F a q g) := by
      intro m
      have eq := (c.newStem hv).mp m
      subst v
      exact c.noIncoming e
    exact .step (.edge (across.mpr (.inr (.inl ⟨v,hv,e,rfl⟩)))) no
      (across.mpr (.inr (.inr ⟨hv,rfl⟩)))
  exact .edge (across.mpr (.inl ⟨e,hv⟩))

theorem Cut.span17 (c : Cut F r w q a g) : Span17 (duplicate F a q g) (!a) (g q) w := by
  suffices ∀ v, reach F (!a) q v → reach F (!a) v w →
      Span17 (duplicate F a q g) (!a) (g q) v from this _ c.path .refl
  intro v h
  induction h with
  | refl => exact fun _ => .edge (across.mpr (.inr (.inr ⟨c.endMem,rfl⟩)))
  | @tail u v _ e ih =>
    intro vw
    have uw : reach F (!a) u w := .head e vw
    have n : u ∉ stems F := by
      intro hu
      have eq := frontUnique c.ok c.parent c.space uw hu
      have lt := (c.ok.step e).2.2.1.trans_le (rises c.ok vw)
      exact (ne_of_lt lt) (congrArg r.ht eq)
    exact (ih uw).join ((c.lift17 e).2 n) (c.lift17 e).1

theorem singleArc17 (p : Correct F r) (a : Bool) :
    Lift17 F (single F w y a) id ∧ Arc17 (single F w y a) (posD a) w y := by
  constructor
  · intro b u v e
    refine ⟨.edge (singleEdge.mpr (.inl e)),?_⟩
    intro no m
    have fill : (single F w y a).filled = F.filled := by cases a <;> rfl
    exact no (mem_sdiff.mpr ⟨(p.step e).1,by rw [←fill];exact (mem_sdiff.mp m).2⟩)
  have z : Span17 (single F w y a) a w y :=
    .edge (singleEdge.mpr (.inr ⟨rfl,rfl,rfl⟩))
  cases a <;> exact z

theorem dupArc17 (p : Correct F r) (hw : w ∈ stems F) (k : Back F r (!a) w)
    (m : duplicateAt F G w y a) : Lift17 F G id ∧ Arc17 G (negD (!a)) w y := by
  obtain ⟨q,hq,e,g,inj,dj,rfl,rfl⟩ := m
  have c : Cut F r w q a g := ⟨p,hq,e,hw,k,inj,dj⟩
  refine ⟨c.lift17,?_⟩
  cases a <;> exact c.span17

theorem moveArc17 (p : Correct t.net r) (hw : t.cell v ∈ stems t.net)
    (k : Gap t.net r (t.cell v) e) (m : moveD t u v e) :
    Lift17 t.net u.net id ∧ Arc17 u.net e (t.cell v) (u.cell (v++[e])) ∧
      ∀ j, j ≠ v++[e] → u.cell j = t.cell j := by
  obtain ⟨y,eq,step⟩ := m
  have stay : ∀ j, j ≠ v++[e] → u.cell j = t.cell j := by
    intro j ne
    rw [eq,Function.update_of_ne ne]
  rw [eq,Function.update_self]
  suffices Lift17 t.net u.net id ∧ Arc17 u.net e (t.cell v) y from
    ⟨this.1,this.2,by rw [←eq];exact stay⟩
  cases e
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y true at step
    rw [step.2]
    exact singleArc17 p true
  · change y ∉ t.net.cells ∧ u.net=single t.net (t.cell v) y false at step
    rw [step.2]
    exact singleArc17 p false
  · exact dupArc17 (a:=false) p hw k step
  exact dupArc17 (a:=true) p hw k step

-- Every route extension still joins adjacent stems in the current drawing.
def Drawn17 (V : Trace) (t : Scene) :=
  ∀ p d, p++[d] ∈ V → p ∈ V ∧ Arc17 t.net d (t.cell p) (t.cell (p++[d]))

theorem drawnAt17 {Q : Quad} {A : List Route} (h : initialD Q A t) :
    Drawn17 ([]::A).toFinset t := by
  induction A using List.reverseRecOn generalizing t with
  | nil => intro p d m; simp at m
  | append_singleton A z ih =>
    obtain ⟨⟨B,order⟩,run⟩ := h
    have o : orderD Q (A++z::B) := by simpa using order
    obtain ⟨u,prior,last⟩ := (runAppend _ A [z] _).mp run
    obtain ⟨v,e,l,rfl,m,endEq⟩ := last
    change t=l at endEq
    subst l
    have before : initialD Q A u := ⟨⟨_,o⟩,prior⟩
    obtain ⟨r,st⟩ := atStage before
    have parent : v ∈ ([]::A).toFinset := List.mem_toFinset.mpr (o.2.2 A B v e rfl)
    have new := orderMissing o
    have hg : goodRoute (v++[e]) := by
      apply codeGood Q
      rw [←o.2.1]
      simp
    obtain ⟨lift,arc,same⟩ := moveArc17 st.ok (st.bij.mapsTo parent)
      (st.gaps v parent e (allowedOfGood hg) new) m
    have stay : ∀ j ∈ ([]::A).toFinset, t.cell j=u.cell j :=
      fun j hj => same j (fun eq => new (eq ▸ hj))
    have add : ([]::(A++[v++[e]])).toFinset =
        insert (v++[e]) ([]::A).toFinset := by ext; simp; tauto
    rw [add]
    intro p d mem
    rcases mem_insert.mp mem with eq|old
    · obtain ⟨rfl,one⟩ := List.append_inj' eq (by simp)
      have de := List.cons.inj one |>.1
      subst d
      rw [stay _ parent]
      exact ⟨mem_insert_of_mem parent,arc⟩
    obtain ⟨mem,edge⟩ := ih before p d old
    rw [stay _ mem,stay _ old]
    exact ⟨mem_insert_of_mem mem,edge.map lift⟩

theorem Names14.lift17 (p : Names14 F G g) (c : Correct F r) : Lift17 F G g := by
  intro b x y h
  refine ⟨.edge ?_,?_⟩
  · rw [←p.edges]
    exact mem_image_of_mem (Prod.map g g) h
  intro no m
  rw [←p.mapStems17 c] at m
  obtain ⟨v,hv,e⟩ := mem_image.mp m
  exact no (p.inj (cellOf hv) (c.step h).1 e ▸ hv)

theorem Names14.pull17 (p : Names14 F G g) (fr : FrameD F)
    (hx : x ∈ stems F) (hy : y ∈ stems F) (walk : reach G a (g x) (g y)) : reach F a x y := by
  obtain ⟨z,hz,eq,m⟩ := p.trace fr (cellOf hx) walk
  exact p.inj hz (cellOf hy) eq ▸ m

theorem Names14.gap17 (p : Names14 F G g) (fr : FrameD F) (c : Correct F r)
    (hx : x ∈ stems F) (gap : Gap F r x e) : ¬∃ y, side G e (g x) y := by
  rintro ⟨y,h⟩
  rcases eachDir e with ⟨b,rfl⟩|⟨b,rfl⟩
  · have j : nextStem G b (g x) y := by cases b <;> exact h
    obtain ⟨_,hy,ne,walk,_⟩ := j
    rw [←p.mapStems17 c] at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact ne (congrArg g (lastFree (gapPos.mp gap) (p.pull17 fr hx hz walk)).symm)
  have j : nextStem G b y (g x) := by cases b <;> exact h
  obtain ⟨hy,_,ne,walk,_⟩ := j
  rw [←p.mapStems17 c] at hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact ne (congrArg g (frontUnique c hx (gapNeg.mp gap) (p.pull17 fr hz hx walk) hz))

-- The available directions determine the trace recursively from its root.
structure Reads17 (V : Trace) (F : Fish) (f : Route → Cell) : Prop where
  root : [] ∈ V
  edge : ∀ p d, p++[d] ∈ V → p ∈ V ∧ goodRoute (p++[d]) ∧ side F d (f p) (f (p++[d]))
  missing : ∀ p ∈ V, ∀ d, allowedDir p d → p++[d] ∉ V → ¬∃ y, side F d (f p) y

theorem runReads17 {Q : Quad} {L : List Route} {t : Scene} {g : Cell → Cell}
    (built : Built F) (o : orderD Q L) (run : runD firstScene L t)
    (names : Names14 t.net F g) :
    Reads17 (qcode Q) F (fun p => g (t.cell p)) ∧
      Set.BijOn (fun p => g (t.cell p)) (↑(qcode Q) : Set Route) ↑(stems F) := by
  have init : initialD Q L t := ⟨⟨[],by simpa using o⟩,run⟩
  obtain ⟨r,st⟩ := atStage init
  have arcs := drawnAt17 init
  rw [o.2.1] at st arcs
  have stem : ∀ p ∈ qcode Q, g (t.cell p) ∈ stems F := by
    intro p hp
    rw [←names.mapStems17 st.ok]
    exact mem_image_of_mem g (st.bij.mapsTo hp)
  refine ⟨⟨by simp [qcode],?_,?_⟩,fun _ h => stem _ h,?_,?_⟩
  · intro p d h
    obtain ⟨hp,arc⟩ := arcs p d h
    exact ⟨hp,codeGood _ _ h,
      (arc.map (names.lift17 st.ok)).sideOf built (stem _ hp) (stem _ h)⟩
  · intro p hp d ok no
    exact names.gap17 (framesAt init) st.ok (st.bij.mapsTo hp) (st.gaps p hp d ok no)
  · intro p hp q hq eq
    exact st.bij.injOn hp hq
      (names.inj (cellOf (st.bij.mapsTo hp)) (cellOf (st.bij.mapsTo hq)) eq)
  intro y hy
  change y ∈ stems F at hy
  rw [←names.mapStems17 st.ok] at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨p,hp,rfl⟩ := st.bij.surjOn hx
  exact ⟨p,hp,rfl⟩

theorem markedReadsBij17 {W : Tree} {Q : Cell} {c : Word → Cell} (m : marked W F Q c) :
    ∃ f, Reads17 (qcode (asQ W)) F f ∧ f [] = c [] ∧
      Set.BijOn f (↑(qcode (asQ W)) : Set Route) ↑(stems F) := by
  obtain ⟨_,rt,⟨built,_⟩,_,_,L,t,g,o,run,inj,eq,idc⟩ := m
  obtain ⟨a,b⟩ := runReads17 built o run (g:=g) ⟨inj,eq⟩
  exact ⟨_,a,(idc [] rt).symm,b⟩

theorem markedReads17 {W : Tree} {Q : Cell} {c : Word → Cell} (m : marked W F Q c) :
    ∃ f, Reads17 (qcode (asQ W)) F f ∧ f [] = c [] := by
  obtain ⟨f,a,e,_⟩ := markedReadsBij17 m
  exact ⟨f,a,e⟩

theorem Reads17.include {A B : Trace} {f g : Route → Cell} (a : Reads17 A F f)
    (b : Reads17 B F g) (built : Built F) (rt : f []=g []) :
    ∀ p ∈ A, p ∈ B ∧ f p=g p := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun _ => ⟨b.root,rt⟩
  | append_singleton p d ih =>
    intro hp
    obtain ⟨m,good,edge⟩ := a.edge p d hp
    obtain ⟨n,eq⟩ := ih m
    rw [eq] at edge
    have child : p++[d] ∈ B := by
      by_contra no
      exact b.missing p n d (allowedOfGood good) no ⟨_,edge⟩
    exact ⟨child,sideUnique built edge (b.edge p d child).2.2⟩

theorem topStemUnique17 (built : Built F) (hx : topStem F q x) (hy : topStem F q y) : x=y := by
  rcases Relation.ReflTransGen.total_of_right_unique (r:=fun i j => (i,j) ∈ bonds F false)
    (fun _ _ _ a b => (straight built false).out a b) hx.2.1 hy.2.1 with xy|yx
  · exact hy.2.2 x hx.1 hx.2.1 xy
  exact (hx.2.2 y hy.1 hy.2.1 yx).symm

theorem markedUnique17 {T U : Tree} {F : Fish} {Q : Cell} {c d : Word → Cell}
    (m : marked T F Q c) (n : marked U F Q d)
    (x : topStem F Q (c [])) (y : topStem F Q (d [])) : T=U := by
  obtain ⟨f,a,rf⟩ := markedReads17 m
  obtain ⟨g,b,rg⟩ := markedReads17 n
  have built : Built F := m.2.2.1.1
  have rt : f []=g [] := rf.trans ((topStemUnique17 built x y).trans rg.symm)
  have code : qcode (asQ T)=qcode (asQ U) := by
    ext p
    exact ⟨fun h => (a.include b built rt p h).1,fun h => (b.include a built rt.symm p h).1⟩
  rw [codeTree17 m.2.1,codeTree17 n.2.1] at code
  rw [←invertTree .E T,code,invertTree]

theorem markedOnly17 {T U : Tree} {F : Fish} {Q : Cell} {c d : Word → Cell}
    (m : marked T F Q c) (n : marked U F Q d) : T=U :=
  markedUnique17 m n (markedTop17 m) (markedTop17 n)

theorem markedInj17 (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : Tree → Fish × Cell, Set.MapsTo f (trees n) (withStrip n) ∧ Set.InjOn f (trees n) ∧
      ∀ T ∈ trees n, ∃ c, marked T (f T).1 (f T).2 c ∧ topStem (f T).1 (f T).2 (c []) := by
  have sel : ∀ T : Tree, ∃ b : Fish × Cell, T ∈ trees n →
      ∃ c, marked T b.1 b.2 c ∧ topStem b.1 b.2 (c []) := by
    intro T
    by_cases h : T ∈ trees n
    · obtain ⟨F,Q,c,m,x⟩ := existsMarked17 hn h
      exact ⟨(F,Q),fun _ => ⟨c,m,x⟩⟩
    exact ⟨(seed,headCell),fun e => (h e).elim⟩
  choose f hf using sel
  refine ⟨f,?_,?_,hf⟩
  · intro T h
    obtain ⟨_,m,_⟩ := hf T h
    exact ⟨h.2 ▸ m.2.2.1,m.2.2.2.1⟩
  intro T h U k eq
  obtain ⟨_,m,_⟩ := hf T h
  obtain ⟨_,l,_⟩ := hf U k
  rw [eq] at m
  exact markedOnly17 m l

theorem graphLevel17 {F : Fish} (h : Built F) (t x y : Vtx F) (e : (skeleton F).Adj x y) :
    (skeleton F).dist t y = (skeleton F).dist t x + 1 ∨
    (skeleton F).dist t x = (skeleton F).dist t y + 1 :=
  (prove_claim_6 F h).dist_eq_dist_add_one_of_adj t e.symm

theorem graphParent17 {F : Fish} (h : Built F) (t x : Vtx F) (ne : x ≠ t) :
    ∃! y : Vtx F, (skeleton F).Adj x y ∧
      (skeleton F).dist t x = (skeleton F).dist t y + 1 := by
  have tree := prove_claim_6 F h
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist x t
  have np : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne ne
  have e := p.adj_snd np
  refine ⟨p.snd,⟨e,?_⟩,?_⟩
  · have lt := SimpleGraph.dist_le p.tail
    have add := SimpleGraph.Walk.length_tail_add_one np
    rw [SimpleGraph.dist_comm] at lt len
    exact (graphLevel17 h t x p.snd e).resolve_left (by omega)
  rintro z ⟨ez,dz⟩
  obtain ⟨q,lq⟩ := tree.connected.exists_walk_length_eq_dist z t
  have shortest : (q.cons ez).length = (skeleton F).dist x t := by
    rw [SimpleGraph.Walk.length_cons,lq,SimpleGraph.dist_comm (u := x),
        SimpleGraph.dist_comm (u := z),dz]
  have eq := (tree.existsUnique_path x t).unique
    ((q.cons ez).isPath_of_length_eq_dist shortest) hp
  rw [← eq,SimpleGraph.Walk.snd_cons]

-- The northeast coordinate is read from path names. In a glued cell,
-- the two incoming families of paths give the same maximum.
private def north17 (x : Cell) := x.sup (List.count true)

private theorem northPush17 {x : Cell} (n : x.Nonempty) (b : Bool) :
    north17 (pushName b x) = north17 x + (if b then 1 else 0) := by
  obtain ⟨w,hw,h⟩ := exists_max_image x (List.count true) n
  have top : north17 x ≤ w.count true := Finset.sup_le h
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    have le : u.count true ≤ north17 x := Finset.le_sup hu
    cases b <;> simp [List.count_append,le]
  have l : (w ++ [b]).count true ≤ north17 (pushName b x) :=
    Finset.le_sup (show w ++ [b] ∈ pushName b x from mem_image_of_mem _ hw)
  cases b <;> simp [List.count_append] at l ⊢ <;> omega

private theorem northEdges17 {F : Fish} (h : Built F) :
    (∀ z ∈ F.up, north17 z.2 = north17 z.1 + 1) ∧
    (∀ z ∈ F.down, north17 z.2 = north17 z.1) := by
  induction h with
  | one => simp [seed]
  | @N f x b hx _ _ ih =>
    simp only [upper,forall_mem_insert]
    exact ⟨⟨northPush17 ((levels b).live x hx) true,ih.1⟩,ih.2⟩
  | @E f x b hx _ _ ih =>
    simp only [lower,forall_mem_insert]
    exact ⟨ih.1,northPush17 ((levels b).live x hx) false,ih.2⟩
  | @NE f c u v b _ hu hv cu cv _ _ _ _ ih =>
    have a : north17 u = north17 c + 1 := ih.1 (c,u) cu
    have d : north17 v = north17 c := ih.2 (c,v) cv
    have j : north17 (joinName u v) = north17 c + 1 := by
      change north17 (pushName false u ∪ pushName true v) = _
      have union (s t : Cell) : north17 (s ∪ t) = north17 s ⊔ north17 t :=
        Finset.sup_union
      rw [union,northPush17 ((levels b).live u hu),northPush17 ((levels b).live v hv),a,d]
      simp
    simp only [glue,forall_mem_insert]
    exact ⟨⟨j.trans (congrArg (· + 1) d.symm),ih.1⟩,j.trans a.symm,ih.2⟩

private theorem nextCoords17 {F : Fish} (h : Built F) {x y : Cell} {d : Bool}
    (p : nextStem F d x y) :
    ht x < ht y ∧ (if d then north17 x < north17 y else north17 x = north17 y) := by
  obtain ⟨hx,hy,ne,e,between⟩ := p
  clear hx hy between
  refine ⟨climbs h e ne,?_⟩
  induction e with
  | refl => contradiction
  | @tail u v _ edge ih =>
    cases d
    · have last : north17 v = north17 u := (northEdges17 h).2 (u,v) edge
      by_cases eq : x = u
      · exact eq ▸ last.symm
      exact Eq.trans (ih eq) last.symm
    have last : north17 v = north17 u + 1 := (northEdges17 h).1 (u,v) edge
    change north17 x < north17 v
    by_cases eq : x = u
    · rw [eq,last]; exact Nat.lt_succ_self _
    exact lt_trans (ih eq) (by rw [last]; exact Nat.lt_succ_self _)

theorem dirUnique17 {F : Fish} (h : Built F) {x y : Cell} {d e : Dir}
    (a : side F d x y) (b : side F e x y) : d = e := by
  cases d <;> cases e <;> try rfl
  all_goals
    simp only [side] at a b
    have A := nextCoords17 h a
    have B := nextCoords17 h b
    simp only [Bool.false_eq_true,↓reduceIte] at A B
    omega

-- Choose the first stem on the prescribed descending strip.
theorem findTop17 {Q : Cell} (h : Built F) (q : Q ∈ desc F) :
    ∃ t : Vtx F, topStem F Q t := by
  let A := (stems F).filter (reach F false Q)
  obtain ⟨x,hx⟩ := (cones h (mem_sdiff.mp q).1).stopAt false
  have ne : A.Nonempty := ⟨x,mem_filter.mpr ⟨x.2,hx⟩⟩
  obtain ⟨u,hu,minimal⟩ := exists_min_image A ht ne
  obtain ⟨stem,path⟩ := mem_filter.mp hu
  refine ⟨⟨u,stem⟩,stem,path,?_⟩
  intro y hy yq yu
  by_contra n
  exact (minimal y (mem_filter.mpr ⟨hy,yq⟩)).not_gt (climbs h yu n)

theorem noWest17 {Q : Cell} (h : Built F) (q : Q ∈ desc F) (t : Vtx F)
    (top : topStem F Q t) {y : Vtx F} : ¬side F .W t y := by
  intro e
  have n : nextStem F false y t := e
  let R := fun i j => (i,j) ∈ bonds F false
  have back : Relator.RightUnique (Function.swap R) :=
    fun _ _ _ a b => (straight h false).back a b
  have qy : reach F false Q y := by
    rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr n.2.2.2.1)
      (Relation.reflTransGen_swap.mpr top.2.1) with m|m
    · exact Relation.reflTransGen_swap.mp m
    have eq := firstFree (mem_sdiff.mp q).2 (Relation.reflTransGen_swap.mp m)
    exact eq.symm ▸ (Relation.ReflTransGen.refl : reach F false Q Q)
  exact n.2.2.1 (top.2.2 _ y.2 qy n.2.2.2.1)

theorem sideAdj17 {x y : Vtx F} {d : Dir} (e : side F d x y) :
    (skeleton F).Adj x y := by
  change linked F x y
  cases d
  · exact ⟨true,.inl e⟩
  · exact ⟨false,.inl e⟩
  · exact ⟨true,.inr e⟩
  exact ⟨false,.inr e⟩

theorem adjSide17 {x y : Vtx F} (e : (skeleton F).Adj x y) : ∃ d, side F d x y := by
  obtain ⟨b,a|a⟩ := (show linked F x y from e)
  · exact ⟨posD b,by cases b <;> exact a⟩
  exact ⟨negD b,by cases b <;> exact a⟩

theorem sideEnd17 {x y : Cell} {d : Dir} (e : side F d x y) : y ∈ stems F := by
  cases d
  · exact (show nextStem F true x y from e).2.1
  · exact (show nextStem F false x y from e).2.1
  · exact (show nextStem F true y x from e).1
  exact (show nextStem F false y x from e).1

-- Only edges directed away from t can extend an outward route.
inductive Outward17 {F : Fish} (t : Vtx F) : Route → Vtx F → Prop where
  | root : Outward17 t [] t
  | step {p : Route} {x y : Vtx F} {d : Dir} :
      Outward17 t p x → childE F t x d y → Outward17 t (p++[d]) y

structure Branching17 (F : Fish) : Prop where
  parent : ∀ t x : Vtx F, x ≠ t → ∃! y : Vtx F, (skeleton F).Adj x y ∧
    (skeleton F).dist t x = (skeleton F).dist t y + 1
  level : ∀ t x y : Vtx F, (skeleton F).Adj x y →
    (skeleton F).dist t y = (skeleton F).dist t x + 1 ∨
    (skeleton F).dist t x = (skeleton F).dist t y + 1
  dir : ∀ {x y : Cell} {d e : Dir}, side F d x y → side F e x y → d=e

variable {t x y z : Vtx F} {p q : Route} {d e : Dir}

theorem childParent17 (b : Branching17 F) (a : childE F t x d y)
    (c : childE F t z e y) : x=z := by
  have ne : y ≠ t := by
    intro eq
    have h := a.2
    rw [eq,SimpleGraph.dist_self] at h
    omega
  exact (b.parent t y ne).unique ⟨(sideAdj17 a.1).symm,a.2⟩ ⟨(sideAdj17 c.1).symm,c.2⟩

theorem outwardExists17 (b : Branching17 F) (t x : Vtx F) : ∃ p, Outward17 t p x := by
  induction x using WellFounded.induction (measure ((skeleton F).dist t)).wf with
  | h x ih =>
    by_cases eq : x=t
    · subst x
      exact ⟨[],.root⟩
    obtain ⟨y,⟨edge,level⟩,_⟩ := b.parent t x eq
    obtain ⟨p,m⟩ := ih y (show (skeleton F).dist t y < (skeleton F).dist t x by omega)
    obtain ⟨d,e⟩ := adjSide17 edge.symm
    exact ⟨p++[d],.step m ⟨e,level⟩⟩

theorem Outward17.dist (a : Outward17 t p x) : (skeleton F).dist t x=p.length := by
  induction a with
  | root => simp
  | step _ e ih => simp [e.2,ih]

theorem Outward17.last (a : Outward17 t q x) (eq : q=p++[d]) :
    ∃ y, Outward17 t p y ∧ childE F t y d x := by
  cases a with
  | root => simp at eq
  | step m e =>
    obtain ⟨rfl,u⟩ := List.append_inj' eq (by simp)
    have := (List.cons.inj u).1
    subst d
    exact ⟨_,m,e⟩

theorem Outward17.vertex (h : Built F) (a : Outward17 t p x) (c : Outward17 t p y) :
    x=y := by
  induction a generalizing y with
  | root =>
    generalize eq : ([] : Route) = v at c
    cases c with
    | root => rfl
    | step => simp at eq
  | step _ e ih =>
    obtain ⟨z,m,f⟩ := c.last rfl
    have := ih m
    subst z
    exact (prove_claim_16 F h t).1 _ _ _ _ e f

theorem Outward17.route (b : Branching17 F) (a : Outward17 t p x) (c : Outward17 t q x) :
    p=q := by
  induction a generalizing q with
  | root =>
    have eq := c.dist
    simpa using eq.symm
  | @step p x y d _ e ih =>
    cases c with
    | root =>
      have eq := e.2
      rw [SimpleGraph.dist_self] at eq
      omega
    | @step q z _ f m k =>
      have := childParent17 b e k
      subst z
      rw [ih m,b.dir e.1 k.1]

theorem Outward17.admissible {Q : Cell} (h : Built F) (q0 : Q ∈ desc F)
    (top : topStem F Q t) (a : Outward17 t p x) : admiss .E p := by
  induction a with
  | root => trivial
  | @step p x y d m k ih =>
    refine (admissSnoc _ _ _).mpr ⟨ih,?_⟩
    cases m with
    | root =>
      change d ≠ .W
      intro de
      subst d
      exact noWest17 h q0 t top (y:=y) k.1
    | @step _ u _ e _ f =>
      simp
      intro de
      subst d
      exact (prove_claim_16 F h t).2 u x e y f k

theorem Outward17.extend (b : Branching17 F) (a : Outward17 t p x)
    (ok : allowedDir p d) (m : side F d x y) : Outward17 t (p++[d]) y := by
  rcases b.level t x y (sideAdj17 m) with up|down
  · exact .step a ⟨m,up⟩
  have rev : side F (opp d) y x := by cases d <;> exact m
  cases a with
  | root =>
    rw [SimpleGraph.dist_self] at down
    omega
  | @step q z _ e _ k =>
    have eq := childParent17 b k (show childE F t y (opp d) x from ⟨rev,down⟩)
    subst z
    have back : side F (opp e) x y := by cases e <;> exact k.1
    exact (ok e (by simp) (b.dir m back)).elim

theorem Outward17.good (h : Built F) (a : Outward17 t p x) : goodRoute p := by
  induction a with
  | root => trivial
  | @step p x y d m k ih =>
    cases p with
    | nil => trivial
    | cons i l =>
      refine (admissSnoc i l d).mpr ⟨ih,?_⟩
      induction l using List.reverseRecOn with
      | nil =>
        obtain ⟨_,_,prior⟩ := m.last (p:=[]) (d:=i) rfl
        change d ≠ opp i
        intro eq
        subst d
        exact (prove_claim_16 F h t).2 _ _ _ _ prior k
      | append_singleton l j _ =>
        obtain ⟨_,_,prior⟩ := m.last (p:=i::l) (d:=j) rfl
        simp
        intro eq
        subst d
        exact (prove_claim_16 F h t).2 _ _ _ _ prior k


-- Give each stem its unique outward route and put all these routes in V.
-- On V, inversion of the route map reads the stem at each initial route.
theorem anyTrace17 (h : Built F) (t : Vtx F) :
    ∃ (V : Trace) (f : Route → Cell), closed V ∧ (∀ p ∈ V, ∃ x, Outward17 t p x) ∧
      Reads17 V F f ∧ f []=t ∧ Set.BijOn f (↑V : Set Route) ↑(stems F) := by
  have b : Branching17 F := ⟨graphParent17 h,graphLevel17 h,dirUnique17 h⟩
  choose path ok using outwardExists17 b t
  have inj : Function.Injective path := by
    intro x y eq
    have a := ok x
    rw [eq] at a
    exact a.vertex h (ok y)
  let V : Trace := univ.image path
  let : Nonempty (Vtx F) := ⟨t⟩
  let c := Function.invFun path
  have back : ∀ x, c (path x)=x := Function.leftInverse_invFun inj
  have mem {p : Route} {x : Vtx F} (a : Outward17 t p x) : p ∈ V :=
    mem_image.mpr ⟨x,mem_univ _,(ok x).route b a⟩
  have read : ∀ p ∈ V, Outward17 t p (c p) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    rw [back]
    exact ok x
  have first : [] ∈ V := mem .root
  have readRoot : c []=t := (read [] first).vertex h .root
  refine ⟨V,fun p => (c p).val,?_,fun p hp => ⟨_,read p hp⟩,
    ⟨first,?_,?_⟩,congrArg Subtype.val readRoot,
    fun p _ => (c p).2,?_,?_⟩
  · intro p r
    induction r using List.reverseRecOn with
    | nil => simp
    | append_singleton r d ih =>
      rw [←List.append_assoc]
      intro m
      obtain ⟨y,k,_⟩ := (read _ m).last rfl
      exact ih (mem k)
  · intro p d m
    obtain ⟨y,k,edge⟩ := (read _ m).last rfl
    have eq := (read _ (mem k)).vertex h k
    exact ⟨mem k,(read _ m).good h,by rw [eq];exact edge.1⟩
  · rintro p hp d allowed no ⟨y,edge⟩
    let z : Vtx F := ⟨y,sideEnd17 edge⟩
    exact no (mem ((read p hp).extend b allowed (y:=z) edge))
  · intro p hp r hr eq
    have same : c p=c r := Subtype.ext eq
    have a := read p hp
    rw [same] at a
    exact a.route b (read r hr)
  intro x hx
  let y : Vtx F := ⟨x,hx⟩
  exact ⟨path y,mem (ok y),congrArg Subtype.val (back y)⟩

theorem outwardTrace17 {Q : Cell} (h : Built F) (q : Q ∈ desc F) :
    ∃ (V : Trace) (f : Route → Cell), closed V ∧ (∀ p ∈ V, admiss .E p) ∧
      Reads17 V F f ∧ topStem F Q (f []) ∧ Set.BijOn f (↑V : Set Route) ↑(stems F) := by
  obtain ⟨t,top⟩ := findTop17 h q
  obtain ⟨V,f,cl,m,r,eq,b⟩ := anyTrace17 h t
  refine ⟨V,f,cl,?_,r,by rw [eq];exact top,b⟩
  intro p hp
  obtain ⟨x,a⟩ := m p hp
  exact a.admissible h q top

theorem reverseTree17 {F : Fish} {Q : Cell} (h : Built F) (q : Q ∈ desc F) :
    ∃ T : Tree, T ∈ trees (sizeF F) ∧ [] ∈ T ∧ ∃ f : Route → Cell,
      Reads17 (qcode (asQ T)) F f ∧ topStem F Q (f []) ∧
      Set.BijOn f (↑(qcode (asQ T)) : Set Route) ↑(stems F) ∧
      Set.BijOn (fun w => f (pathFrom .E w)) (↑T : Set Word) ↑(stems F) := by
  obtain ⟨V,f,cl,ad,reads,top,bij⟩ := outwardTrace17 h q
  let T := V.image (recover .E)
  have mem (w : Word) : w ∈ T ↔ pathFrom .E w ∈ V := by
    constructor
    · intro hw
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      rwa [pathRecover (ad p hp)]
    exact fun m => mem_image.mpr ⟨_,m,invertPath _ _⟩
  have rt : [] ∈ T := (mem []).mpr reads.root
  have code : qcode (asQ T)=V := by
    rw [codeTree17 rt]
    ext p
    constructor
    · intro hp
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
      exact (mem w).mp hw
    intro hp
    exact mem_image.mpr ⟨recover .E p,mem_image_of_mem _ hp,pathRecover (ad p hp)⟩
  have words : Set.BijOn (fun w => f (pathFrom .E w)) (↑T : Set Word) ↑(stems F) := by
    refine ⟨fun w hw => bij.mapsTo ((mem w).mp hw),?_,?_⟩
    · intro v hv w hw eq
      exact (Function.LeftInverse.injective (invertPath .E))
        (bij.injOn ((mem v).mp hv) ((mem w).mp hw) eq)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := bij.surjOn hx
    exact ⟨recover .E p,mem_image_of_mem _ hp,congrArg f (pathRecover (ad p hp))⟩
  refine ⟨T,⟨?_,?_⟩,rt,f,by rw [code];exact reads,top,by rw [code];exact bij,words⟩
  · intro v w m
    have e := (mem _).mp m
    rw [pathConcat] at e
    exact (mem _).mpr (cl _ _ e)
  rw [←(prove_claim_5 F h).2]
  refine card_bij (fun w _ => f (pathFrom .E w)) (fun _ hw => words.mapsTo hw)
    (fun _ hv _ hw eq => words.injOn hv hw eq) ?_
  intro y hy
  obtain ⟨v,hv,eq⟩ := words.surjOn hy
  exact ⟨v,hv,eq⟩

-- A records the new cell, the new bonds and the newly filled corner, if any.
-- Foot17 records which cells and bonds must already be present in G.
inductive Foot17 (G : Fish) : Cell → Fish → Prop where
  | N {y : Cell} (hy : y ∈ G.cells) : Foot17 G (pushName true y)
      ⟨{pushName true y},{(y,pushName true y)},∅,∅⟩
  | E {y : Cell} (hy : y ∈ G.cells) : Foot17 G (pushName false y)
      ⟨{pushName false y},∅,{(y,pushName false y)},∅⟩
  | NE {c u v : Cell} (cu : (c,u) ∈ G.up) (cv : (c,v) ∈ G.down) :
      Foot17 G (joinName u v) ⟨{joinName u v},{(v,joinName u v)},{(u,joinName u v)},{c}⟩

def add17 (A G : Fish) : Fish :=
  ⟨A.cells ∪ G.cells, A.up ∪ G.up, A.down ∪ G.down, A.filled ∪ G.filled⟩

def clear17 (A G : Fish) : Prop :=
  Disjoint A.cells G.cells ∧ Disjoint (src A.up) (src G.up) ∧
  Disjoint (src A.down) (src G.down) ∧ Disjoint A.filled G.filled

variable {A B F G : Fish} {x y : Cell}

theorem srcSingleton17 (x y : Cell) : src {(x,y)} = {x} := by simp [src]
theorem srcNone17 : src ∅ = ∅ := by simp [src]

theorem clear17.symm (a : clear17 A B) : clear17 B A :=
  ⟨a.1.symm,a.2.1.symm,a.2.2.1.symm,a.2.2.2.symm⟩

theorem clear17.add : clear17 B (add17 A G) ↔ clear17 B A ∧ clear17 B G := by
  simp only [clear17,add17,src,image_union,disjoint_union_right]
  tauto

theorem addSwitch17 (A B G : Fish) : add17 B (add17 A G)=add17 A (add17 B G) := by
  simp only [add17,union_left_comm]

theorem Foot17.fixed (a : Foot17 G x A) :
    A.cells={x} ∧ ∀ e ∈ A.up ∪ A.down, e.2=x := by
  cases a <;> simp

theorem Foot17.grow (a : Foot17 G x A) (B : Fish) : Foot17 (add17 B G) x A := by
  cases a with
  | N hy => exact .N (mem_union_right _ hy)
  | E hy => exact .E (mem_union_right _ hy)
  | NE cu cv => exact .NE (mem_union_right _ cu) (mem_union_right _ cv)

-- If x is still a tail after B, the step B can use neither x as an
-- attachment point nor a bond ending in x as a side of its square.
theorem Foot17.before (a : Foot17 G x A) (b : Foot17 (add17 A G) y B)
    (free : x ∉ src B.up ∪ src B.down) : Foot17 G y B := by
  obtain ⟨cells,last⟩ := a.fixed
  have old {z} (m : z ∈ (add17 A G).cells) (ne : z ≠ x) : z ∈ G.cells := by
    rcases mem_union.mp m with h|h
    · rw [cells,mem_singleton] at h
      exact (ne h).elim
    exact h
  cases b with
  | N hz =>
    simp [src] at free
    exact .N (old hz (Ne.symm free))
  | E hz =>
    simp [src] at free
    exact .E (old hz (Ne.symm free))
  | @NE c u v cu cv =>
    simp only [src,image_singleton,mem_union,mem_singleton,not_or] at free
    refine .NE ?_ ?_
    · exact (mem_union.mp cu).resolve_left fun h => free.2 (last (c,u) (mem_union_left _ h)).symm
    exact (mem_union.mp cv).resolve_left fun h => free.1 (last (c,v) (mem_union_right _ h)).symm

theorem Foot17.build (h : Built G) (a : Foot17 G x A) (ok : clear17 A G) :
    Built (add17 A G) := by
  cases a with
  | N hy =>
    simp [clear17,srcSingleton17,srcNone17] at ok
    simpa [add17,upper] using Built.N h hy ok.2 ok.1
  | E hy =>
    simp [clear17,srcSingleton17,srcNone17] at ok
    simpa [add17,lower] using Built.E h hy ok.2 ok.1
  | NE cu cv =>
    simp [clear17,srcSingleton17] at ok
    obtain ⟨hc,hu⟩ := (proper h).1.ends cu
    have hv := ((proper h).2.ends cv).2
    simpa [add17,glue] using Built.NE h hc hu hv cu cv ok.2.2.1 ok.2.1 ok.2.2.2 ok.1

def Last17 (F : Fish) (x : Cell) :=
  (F=seed ∧ x=headCell) ∨ ∃ G A, Built G ∧ Foot17 G x A ∧ clear17 A G ∧ F=add17 A G

theorem Last17.add (h : Built F) (b : Foot17 F y B) (ok : clear17 B F)
    (ih : x ∈ tails F → Last17 F x) (p : x ∈ tails (add17 B F)) :
    Last17 (add17 B F) x := by
  by_cases eq : x=y
  · subst x
    exact .inr ⟨F,B,h,b,ok,rfl⟩
  obtain ⟨m,miss⟩ := mem_sdiff.mp p
  have hx : x ∈ F.cells := (mem_union.mp m).resolve_left (by rw [b.fixed.1,mem_singleton]; exact eq)
  have free : x ∉ src B.up ∪ src B.down := by
    simp only [src,add17,image_union,mem_union] at miss ⊢
    tauto
  have tx : x ∈ tails F := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    simp only [src,add17,image_union,mem_union] at miss ⊢
    tauto
  rcases ih tx with ⟨rfl,rfl⟩|⟨G,A,bg,a,ca,rfl⟩
  · cases b with
    | N my => simp [seed] at my; simp [src,my] at free
    | E my => simp [seed] at my; simp [src,my] at free
    | NE cu _ => simp [seed] at cu
  obtain ⟨cb,cg⟩ := clear17.add.mp ok
  have bg' := Foot17.build bg (a.before b free) cg
  exact .inr ⟨add17 B G,A,bg',a.grow B,clear17.add.mpr ⟨cb.symm,ca⟩,addSwitch17 _ _ _⟩

theorem tailLast17 (h : Built F) (p : x ∈ tails F) : Last17 F x := by
  revert p
  induction h with
  | one => intro p; exact .inl ⟨rfl,by simpa [seed] using (mem_sdiff.mp p).1⟩
  | N h hy nu fresh ih =>
    have ok := Last17.add (x:=x) h (.N hy) (by simp [clear17,srcSingleton17,srcNone17,fresh,nu]) ih
    simpa [add17,upper] using ok
  | E h hy nd fresh ih =>
    have ok := Last17.add (x:=x) h (.E hy) (by simp [clear17,srcSingleton17,srcNone17,fresh,nd]) ih
    simpa [add17,lower] using ok
  | NE h _ _ _ cu cv nu nv nc fresh ih =>
    have ok := Last17.add (x:=x) h (.NE cu cv)
      (by simp [clear17,srcSingleton17,fresh,nv,nu,nc]) ih
    simpa [add17,glue] using ok

theorem peel17 {F : Fish} {x : Cell} (h : Built F) (p : x ∈ tails F) :
    (F=seed ∧ x=headCell) ∨
    (∃ G y, Built G ∧ y ∈ G.cells ∧ y ∉ src G.up ∧ x ∉ G.cells ∧
      x=pushName true y ∧ F=upper G y) ∨
    (∃ G y, Built G ∧ y ∈ G.cells ∧ y ∉ src G.down ∧ x ∉ G.cells ∧
      x=pushName false y ∧ F=lower G y) ∨
    (∃ G c u v, Built G ∧ c ∈ G.cells ∧ u ∈ G.cells ∧ v ∈ G.cells ∧
      (c,u) ∈ G.up ∧ (c,v) ∈ G.down ∧ u ∉ src G.down ∧ v ∉ src G.up ∧
      c ∉ G.filled ∧ x ∉ G.cells ∧ x=joinName u v ∧ F=glue G c u v) := by
  rcases tailLast17 h p with e|⟨G,A,bg,a,ok,rfl⟩
  · exact .inl e
  cases a with
  | N hy =>
    simp [clear17,srcSingleton17,srcNone17] at ok
    exact .inr (.inl ⟨G,_,bg,hy,ok.2,ok.1,rfl,by simp [add17,upper]⟩)
  | E hy =>
    simp [clear17,srcSingleton17,srcNone17] at ok
    exact .inr (.inr (.inl ⟨G,_,bg,hy,ok.2,ok.1,rfl,by simp [add17,lower]⟩))
  | NE cu cv =>
    simp [clear17,srcSingleton17] at ok
    obtain ⟨hc,hu⟩ := (proper bg).1.ends cu
    have hv := ((proper bg).2.ends cv).2
    exact .inr (.inr (.inr ⟨G,_,_,_,bg,hc,hu,hv,cu,cv,ok.2.2.1,ok.2.1,
      ok.2.2.2,ok.1,rfl,by simp [add17,glue]⟩))

variable {F G A B : Fish} {x y z u v w c d : Cell} {b : Bool}

structure Shrink17 (F A : Fish) (x : Cell) : Prop where
  built : Built A
  smaller : A.cells.card < F.cells.card
  rest : ∀ z ∈ stems F, z ≠ x → z ∈ stems A
  absent : x ∉ stems A
  walks : ∀ b, ∀ z ∈ stems F, z ≠ x → ∀ w ∈ stems F, w ≠ x →
    (reach A b z w ↔ reach F b z w)

inductive Deletion17 (F : Fish) (x : Cell) : Prop where
  | start (f : F=seed) (r : x=headCell) (none : ∀ b z, (z,x) ∉ bonds F b)
  | single {A : Fish} {i : Bool} {y : Cell} (s : Shrink17 F A x)
      (allOld : ∀ z ∈ stems A, z ∈ stems F) (inc : (y,x) ∈ bonds F i)
      (none : ∀ z, (z,x) ∉ bonds F (!i))
      (name : x=pushName i y) (form : F=if i then upper A y else lower A y)
  | double {A : Fish} {c u v : Cell} (s : Shrink17 F A x)
      (allOld : ∀ z ∈ stems A, z=c ∨ z ∈ stems F) (fresh : c ∉ stems F) (newStem : c ∈ stems A)
      (north : (v,x) ∈ F.up) (east : (u,x) ∈ F.down)
      (across : (c,u) ∈ A.up) (along : (c,v) ∈ A.down)
      (name : x=joinName u v) (form : F=glue A c u v)

theorem getTail17 {F : Fish} (h : Built F) : ∃ x, x ∈ tails F := by
  have count := (prove_claim_5 F h).1
  exact card_pos.mp (by omega)

theorem beforeTail17 {F : Fish} {x y : Cell} {b : Bool} (h : Built F)
    (p : x ∈ tails F) (e : (y,x) ∈ bonds F b) : nextStem F b y x := by
  obtain ⟨mx,none⟩ := mem_sdiff.mp p
  have tx : x ∈ stems F := mem_sdiff.mpr ⟨mx,fun k =>
    none (mem_union_left _ (mem_inter.mp ((valid h).square k)).1)⟩
  have ty : y ∈ stems F := by
    refine mem_sdiff.mpr ⟨((straight h b).ends e).1,?_⟩
    intro filled
    obtain ⟨u,v,w,up,dn,uw,vw⟩ := (levels h).tiles y filled
    cases b
    · have xv := (proper h).2.out e dn
      exact none (mem_union_left _ (xv.symm ▸ inSrc vw))
    have xu := (proper h).1.out e up
    exact none (mem_union_right _ (xu.symm ▸ inSrc uw))
  have ne : y ≠ x := fun eq => (grow h e).ne (congrArg ht eq)
  refine ⟨ty,tx,ne,.single e,?_⟩
  intro z _ yz zx
  cases zx with
  | refl => exact .inr rfl
  | @tail w _ zw wx =>
    have wy := (straight h b).back wx e
    subst w
    left
    by_contra diff
    exact (climbs h zw diff).not_ge (climbs h yz (Ne.symm diff)).le

-- Every new bond ends at x, so a walk ending at an older cell has only
-- old bonds.  The old matching also certifies that its penultimate cell
-- cannot be x.
theorem Foot17.shrink {A B : Fish} {x : Cell} (step : Foot17 A x B)
    (h : Built A) (fresh : x ∉ A.cells) : Shrink17 (add17 B A) A x := by
  obtain ⟨one,last⟩ := step.fixed
  have edge (b : Bool) : bonds (add17 B A) b = bonds B b ∪ bonds A b := by
    cases b <;> rfl
  refine ⟨h,?_,?_,fun k => fresh (mem_sdiff.mp k).1,?_⟩
  · simp [add17,one,card_insert_of_notMem fresh]
  · intro z m ne
    obtain ⟨mz,clear⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨(mem_union.mp mz).resolve_left ?_,fun k => clear (mem_union_right _ k)⟩
    rwa [one,mem_singleton]
  intro b z _ _ w mw diff
  clear mw
  constructor
  · intro fw
    clear diff
    induction fw with
    | refl => exact .refl
    | tail _ e ih =>
      refine .tail ih ?_
      rw [edge]
      exact mem_union_right _ e
  intro bw
  suffices ∀ v, reach (add17 B A) b z v → v ≠ x → reach A b z v from
    this w bw diff
  intro v path
  induction path with
  | refl => exact fun _ => .refl
  | @tail u v _ e ih =>
    intro vx
    rw [edge] at e
    have old : (u,v) ∈ bonds A b := by
      refine (mem_union.mp e).resolve_left fun k => vx (last (u,v) ?_)
      cases b
      · exact mem_union_right _ k
      exact mem_union_left _ k
    exact .tail (ih (fun eq => fresh (eq ▸ ((straight h b).ends old).1))) old

theorem deletion17 {F : Fish} {x : Cell} (h : Built F) (p : x ∈ tails F) : Deletion17 F x := by
  rcases peel17 h p with ⟨rfl,rfl⟩|⟨A,y,ha,my,_,fresh,rfl,rfl⟩|
    ⟨A,y,ha,my,_,fresh,rfl,rfl⟩|⟨A,c,u,v,ha,mc,_,_,cu,cv,_,_,nc,fresh,rfl,rfl⟩
  · exact .start rfl rfl (by intro b z; cases b <;> simp [bonds,seed])
  · refine .single (A:=A) (i:=true) (y:=y) ?_ ?_ (mem_insert_self _ _) ?_ rfl rfl
    · simpa [add17,upper] using (Foot17.N my).shrink ha fresh
    · intro z hz
      obtain ⟨mz,nz⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_insert_of_mem mz,nz⟩
    exact fun z e => fresh ((proper ha).2.ends e).2
  · refine .single (A:=A) (i:=false) (y:=y) ?_ ?_ (mem_insert_self _ _) ?_ rfl rfl
    · simpa [add17,lower] using (Foot17.E my).shrink ha fresh
    · intro z hz
      obtain ⟨mz,nz⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_insert_of_mem mz,nz⟩
    exact fun z e => fresh ((proper ha).1.ends e).2
  · refine .double (A:=A) (c:=c) (u:=u) (v:=v) ?_ ?_ ?_ (mem_sdiff.mpr ⟨mc,nc⟩)
      (mem_insert_self _ _) (mem_insert_self _ _) cu cv rfl rfl
    · simpa [add17,glue] using (Foot17.NE cu cv).shrink ha fresh
    · intro z hz
      obtain ⟨mz,nz⟩ := mem_sdiff.mp hz
      by_cases k : z=c
      · exact .inl k
      exact .inr (mem_sdiff.mpr ⟨mem_insert_of_mem mz,fun m => nz ((mem_insert.mp m).resolve_left k)⟩)
    exact fun k => (mem_sdiff.mp k).2 (mem_insert_self _ _)

variable {F G A B : Fish} {x y z u v w c d : Cell} {b : Bool}
variable {R : Cell → Cell → Prop}

structure IsoStem17 (F G : Fish) (R : Cell → Cell → Prop) : Prop where
  left : ∀ ⦃x y⦄, R x y → x ∈ stems F
  right : ∀ ⦃x y⦄, R x y → y ∈ stems G
  total : ∀ x ∈ stems F, ∃ y, R x y
  onto : ∀ y ∈ stems G, ∃ x, R x y
  tied : ∀ ⦃x y z w⦄, R x y → R z w → (x=z ↔ y=w)
  path : ∀ ⦃x y z w⦄, R x y → R z w → ∀ b, (reach F b x z ↔ reach G b y w)

theorem tailIsStem17 {F : Fish} {x : Cell} (h : Built F) (t : x ∈ tails F) :
    x ∈ stems F := by
  obtain ⟨m,free⟩ := mem_sdiff.mp t
  exact mem_sdiff.mpr ⟨m,fun f => free (mem_union_left _ (mem_inter.mp ((valid h).square f)).1)⟩

-- A stem is a tail exactly when no different stem follows it on either strip.
theorem tailCriterion17 {F : Fish} {x : Cell} (h : Built F) (m : x ∈ stems F) :
    x ∈ tails F ↔ ∀ b, ∀ z ∈ stems F, reach F b x z → x=z := by
  constructor
  · intro t b z _ p
    rcases p.cases_head with eq|⟨v,a,_⟩
    · exact eq
    exfalso
    apply (mem_sdiff.mp t).2
    cases b
    · exact mem_union_right _ (inSrc a)
    exact mem_union_left _ (inSrc a)
  intro done
  have free (b) : x ∉ src (bonds F b) := by
    intro sx
    obtain ⟨⟨u,v⟩,a,rfl⟩ := mem_image.mp sx
    obtain ⟨z,p⟩ := (cones h ((straight h b).ends a).2).stopAt b
    have eq : u=z.val := done b _ z.property (.head a p)
    have step : ht u < ht v := grow h a
    have ne : v ≠ z.val := fun same => step.ne (congrArg ht (eq.trans same.symm))
    exact step.asymm (by simpa only [←eq] using climbs h p ne)
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun j =>
    (mem_union.mp j).elim (free true) (free false)⟩

theorem tailIso17 {F G : Fish} {x y : Cell} {R : Cell → Cell → Prop}
    (h : Built F) (k : Built G) (e : IsoStem17 F G R) (t : x ∈ tails F) (r : R x y) :
    y ∈ tails G := by
  apply (tailCriterion17 k (e.right r)).mpr
  intro b w mw path
  obtain ⟨z,q⟩ := e.onto w mw
  exact (e.tied r q).mp ((tailCriterion17 h (e.left r)).mp t b z (e.left q)
    ((e.path r q b).mpr path))

theorem IsoStem17.sendNext17 (e : IsoStem17 F G R) (r : R x y) (q : R z w)
    (a : nextStem F b x z) : nextStem G b y w := by
  refine ⟨e.right r,e.right q,fun eq => a.2.2.1 ((e.tied r q).mpr eq),
    (e.path r q b).mp a.2.2.2.1,?_⟩
  intro v mv left right
  obtain ⟨u,m⟩ := e.onto v mv
  exact Or.imp (e.tied m r).mp (e.tied m q).mp
    (a.2.2.2.2 u (e.left m) ((e.path r m b).mpr left) ((e.path m q b).mpr right))

-- The last bond of a nonempty walk into a tail comes from a stem.
-- Uniqueness of the previous stem therefore identifies that bond.
theorem parentIso17 {F G : Fish} {x y z : Cell} {b : Bool} {R : Cell → Cell → Prop}
    (h : Built F) (k : Built G) (e : IsoStem17 F G R) (t : x ∈ tails F) (r : R x y)
    (f : (z,x) ∈ bonds F b) : ∃ w, R z w ∧ (w,y) ∈ bonds G b := by
  have a := beforeTail17 h t f
  obtain ⟨w,q⟩ := e.total z a.1
  have n := e.sendNext17 q r a
  have ty := tailIso17 h k e t r
  refine ⟨w,q,?_⟩
  obtain ⟨v,_,last⟩ := n.2.2.2.1.cases_tail.resolve_left n.2.2.1.symm
  rwa [prevUnique k n (beforeTail17 k ty last)]

theorem IsoStem17.symm (e : IsoStem17 F G R) : IsoStem17 G F (fun w z => R z w) :=
  ⟨fun _ _ r => e.right r,fun _ _ r => e.left r,e.onto,e.total,
    fun _ _ _ _ r t => (e.tied r t).symm,fun _ _ _ _ r t b => (e.path r t b).symm⟩

def residual17 (R : Cell → Cell → Prop) (x z w : Cell) := R z w ∧ z≠x

theorem oldWalk17 (e : IsoStem17 F G R) (r : R x y)
    (a : Shrink17 F A x) (b' : Shrink17 G B y)
    (l : residual17 R x z w) (m : residual17 R x u v) (i : Bool) :
    reach A i z u ↔ reach B i w v := by
  rw [a.walks i z (e.left l.1) l.2 u (e.left m.1) m.2,
      b'.walks i w (e.right l.1) (mt (e.tied l.1 r).mpr l.2)
        v (e.right m.1) (mt (e.tied m.1 r).mpr m.2)]
  exact e.path l.1 m.1 i

theorem isoSingle17 (e : IsoStem17 F G R) (r : R x y)
    (a : Shrink17 F A x) (b' : Shrink17 G B y)
    (l : ∀ z ∈ stems A, z ∈ stems F) (m : ∀ z ∈ stems B, z ∈ stems G) :
    IsoStem17 A B (residual17 R x) := by
  refine ⟨fun z w j => a.rest _ (e.left j.1) j.2,
    fun z w j => b'.rest _ (e.right j.1) (mt (e.tied j.1 r).mpr j.2),?_,?_,
    fun _ _ _ _ j k => e.tied j.1 k.1,fun _ _ _ _ j k => oldWalk17 e r a b' j k⟩
  · intro z hz
    obtain ⟨w,j⟩ := e.total _ (l _ hz)
    exact ⟨w,j,fun eq => a.absent (eq ▸ hz)⟩
  intro w hw
  obtain ⟨z,j⟩ := e.onto _ (m _ hw)
  exact ⟨z,j,fun eq => b'.absent ((e.tied j r).mp eq ▸ hw)⟩

theorem beforeCut17 (a : Built A) (l : (c,u) ∈ bonds A b) :
    reach A b z c ↔ reach A b z u ∧ z≠u := by
  constructor
  · intro p
    refine ⟨p.tail l,?_⟩
    rintro rfl
    have k := grow a l
    have m := climbs a p (fun he => (ne_of_lt k) (congrArg ht he.symm))
    omega
  rintro ⟨p,n⟩
  obtain eq|⟨t,walk,f⟩ := Relation.ReflTransGen.cases_tail p
  · exact False.elim (n eq.symm)
  rwa [(straight a b).back l f]

theorem afterCut17 (a : Built A) (l : (c,u) ∈ bonds A b) (n : z≠c) :
    reach A b c z ↔ reach A b u z := by
  refine ⟨fun p => ?_,fun p => .head l p⟩
  obtain eq|⟨t,f,walk⟩ := Relation.ReflTransGen.cases_head p
  · exact False.elim (n eq.symm)
  rwa [(straight a b).out l f]

def replaced17 (R : Cell → Cell → Prop) (x c d z w : Cell) :=
  residual17 R x z w ∨ (z=c ∧ w=d)

theorem isoDouble17 (e : IsoStem17 F G R) (r : R x y)
    (a : Shrink17 F A x) (b' : Shrink17 G B y)
    (l : ∀ z ∈ stems A, z=c ∨ z ∈ stems F) (m : ∀ z ∈ stems B, z=d ∨ z ∈ stems G)
    (fc : c ∉ stems F) (gd : d ∉ stems G) (ac : c ∈ stems A) (bd : d ∈ stems B)
    (co : ∀ i, ∃ u v, residual17 R x u v ∧ (c,u) ∈ bonds A i ∧ (d,v) ∈ bonds B i) :
    IsoStem17 A B (replaced17 R x c d) := by
  have nc : ∀ {z w}, residual17 R x z w → z≠c := by
    rintro z w j rfl
    exact fc (e.left j.1)
  have nd : ∀ {z w}, residual17 R x z w → w≠d := by
    rintro z w j rfl
    exact gd (e.right j.1)
  constructor
  · rintro z w (j|⟨rfl,rfl⟩)
    · exact a.rest _ (e.left j.1) j.2
    exact ac
  · rintro z w (j|⟨rfl,rfl⟩)
    · exact b'.rest _ (e.right j.1) (mt (e.tied j.1 r).mpr j.2)
    exact bd
  · intro z hz
    rcases l _ hz with rfl|k
    · exact ⟨d,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨w,j⟩ := e.total _ k
    exact ⟨w,.inl ⟨j,fun eq => a.absent (eq ▸ hz)⟩⟩
  · intro w hw
    rcases m _ hw with rfl|k
    · exact ⟨c,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨z,j⟩ := e.onto _ k
    exact ⟨z,.inl ⟨j,fun eq => b'.absent ((e.tied j r).mp eq ▸ hw)⟩⟩
  · rintro z w u v (j|⟨rfl,rfl⟩) (k|⟨rfl,rfl⟩)
    · exact e.tied j.1 k.1
    · exact iff_of_false (nc j) (nd j)
    · exact iff_of_false (nc k).symm (nd k).symm
    exact iff_of_true rfl rfl
  intro z w u v j k i
  obtain ⟨p,q,t,g,h⟩ := co i
  rcases j with j|⟨rfl,rfl⟩ <;> rcases k with k|⟨rfl,rfl⟩
  · exact oldWalk17 e r a b' j k i
  · rw [beforeCut17 a.built g,beforeCut17 b'.built h,oldWalk17 e r a b' j t i,ne_eq,e.tied j.1 t.1]
  · rw [afterCut17 a.built g (nc k),afterCut17 b'.built h (nd k),oldWalk17 e r a b' t k i]
  exact iff_of_true .refl .refl

theorem noPair17 (h : Built F) (k : Built G) (e : IsoStem17 F G R)
    (t : x ∈ tails F) (r : R x y) (f : (z,x) ∈ bonds F b)
    (abs : ∀ w, (w,y) ∉ bonds G b) : False := by
  obtain ⟨w,_,d⟩ := parentIso17 h k e t r f
  exact abs _ d

theorem pairIso17 (h : Built F) (k : Built G) (e : IsoStem17 F G R)
    (t : x ∈ tails F) (r : R x y) (f : (z,x) ∈ bonds F b)
    (g : (w,y) ∈ bonds G b) : residual17 R x z w := by
  obtain ⟨w',j,l⟩ := parentIso17 h k e t r f
  rw [(straight k b).back g l]
  exact ⟨j,(beforeTail17 h t f).2.2.1⟩

theorem rigid17 : ∀ F G R, Built F → Built G → IsoStem17 F G R →
    F=G ∧ ∀ x y, R x y → x=y := by
  suffices ∀ n, ∀ (F G : Fish) R, F.cells.card ≤ n → Built F → Built G → IsoStem17 F G R →
      F=G ∧ ∀ x y, R x y → x=y from fun F G R => this _ F G R le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F G R bound h k e
    obtain ⟨x,t⟩ := getTail17 h
    obtain ⟨y,r⟩ := e.total _ (tailIsStem17 h t)
    have s := tailIso17 h k e t r
    have finish (px : x=y) (rest : ∀ z w, residual17 R x z w → z=w) :
        ∀ z w, R z w → z=w := by
      intro z w j
      by_cases q : z=x
      · exact q.trans (px.trans ((e.tied j r).mp q).symm)
      exact rest z w ⟨j,q⟩
    have cutIH {A B : Fish} {J : Cell → Cell → Prop}
        (a : Shrink17 F A x) (b : Shrink17 G B y) (p : IsoStem17 A B J) :
        A=B ∧ ∀ z w, J z w → z=w :=
      ih _ (lt_of_lt_of_le a.smaller bound) _ _ J le_rfl a.built b.built p
    cases deletion17 h t with
    | start f l miss =>
      cases deletion17 k s with
      | start g m _ =>
        refine ⟨f.trans g.symm,finish (l.trans m.symm) ?_⟩
        intro z w j
        have mem := e.left j.1
        have eq : z=x := by simpa [f,stems,seed,l] using mem
        exact (j.2 eq).elim
      | @single B i w _ _ g _ _ _ =>
        exact (noPair17 k h e.symm s r g (miss i)).elim
      | double _ _ _ _ g _ _ _ _ _ =>
        exact (noPair17 k h e.symm s r (b:=true) g (miss true)).elim
    | @single A i z a l f none px fx =>
      cases deletion17 k s with
      | start _ _ miss => exact (noPair17 h k e t r f (miss i)).elim
      | @single B j w b m g stop py gy =>
        have eq : i=j := by
          by_contra ne
          have neq : j=(!i) := by cases i <;> cases j <;> first | rfl | exact (ne rfl).elim
          subst j
          exact noPair17 k h e.symm s r g none
        subst j
        obtain ⟨ab,rest⟩ := cutIH a b (isoSingle17 e r a b l m)
        have zw := rest _ _ (pairIso17 h k e t r f g)
        refine ⟨?_,finish ?_ rest⟩
        · rw [fx,gy,ab,zw]
        rw [px,py,zw]
      | double _ _ _ _ north east _ _ _ _ =>
        cases i
        · exact (noPair17 k h e.symm s r (b:=true) north none).elim
        exact (noPair17 k h e.symm s r (b:=false) east none).elim
    | @double A c u v a l fc ac north east cu cv px fx =>
      cases deletion17 k s with
      | start _ _ miss => exact (noPair17 h k e t r (b:=true) north (miss true)).elim
      | @single B i _ _ _ _ none _ _ =>
        cases i
        · exact (noPair17 h k e t r (b:=true) north none).elim
        exact (noPair17 h k e t r (b:=false) east none).elim
      | @double B d p q b m gd bd up dn dp dq py gy =>
        have vq := pairIso17 h k e t r (b:=true) north up
        have up' := pairIso17 h k e t r (b:=false) east dn
        have iso := isoDouble17 e r a b l m fc gd ac bd (by
          intro i
          cases i
          · exact ⟨_,_,vq,cv,dq⟩
          exact ⟨_,_,up',cu,dp⟩)
        obtain ⟨ab,rest⟩ := cutIH a b iso
        have cd := rest c d (.inr ⟨rfl,rfl⟩)
        have vp := rest v q (.inl vq)
        have uq := rest u p (.inl up')
        refine ⟨?_,finish ?_ (fun z w j => rest z w (.inl j))⟩
        · rw [fx,gy,ab,cd,vp,uq]
        rw [px,py,vp,uq]

private theorem reverseSide17 {F : Fish} {d : Dir} {x y : Cell} (a : side F d x y) :
    side F (opp d) y x := by
  cases d <;> exact a

-- Each side is either a child in the common trace or the edge to the parent.
private theorem readSide17 {F G : Fish} {U : Trace} {f g : Route → Cell}
    (h : Built F) (u : Reads17 U F f) (v : Reads17 U G g)
    (m : Set.BijOn f (↑U : Set Route) ↑(stems F))
    {p q : Route} (hp : p ∈ U) (hq : q ∈ U) {d : Dir} (s : side F d (f p) (f q)) :
    side G d (g p) (g q) := by
  by_cases hd : allowedDir p d
  · have child : p ++ [d] ∈ U := by
      by_contra no
      exact u.missing p hp d hd no ⟨_,s⟩
    have eq := m.injOn hq child (sideUnique h s (u.edge p d child).2.2)
    rw [eq]
    exact (v.edge p d child).2.2
  unfold allowedDir at hd
  push Not at hd
  obtain ⟨a,last,rfl⟩ := hd
  induction p using List.reverseRecOn with
  | nil => simp at last
  | append_singleton r b _ =>
    have eq : b = a := by simpa using last
    subst b
    obtain ⟨hr,_,e⟩ := u.edge r a hp
    have back := m.injOn hq hr (sideUnique h s (reverseSide17 e))
    rw [back]
    exact reverseSide17 (v.edge r a hp).2.2

-- Split at an intermediate stem until each subpath has consecutive stems.
private theorem readAlong17 {F G : Fish} {U : Trace} {f g : Route → Cell}
    (h : Built F) (u : Reads17 U F f) (v : Reads17 U G g)
    (m : Set.BijOn f (↑U : Set Route) ↑(stems F))
    {p q : Route} (hp : p ∈ U) (hq : q ∈ U) {b : Bool} (e : reach F b (f p) (f q)) :
    reach G b (g p) (g q) := by
  suffices ∀ n, ∀ i ∈ U, ∀ j ∈ U, reach F b (f i) (f j) →
      ht (f j) - ht (f i) ≤ n → reach G b (g i) (g j) from this _ _ hp _ hq e le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi j hj path bound
    by_cases eq : f i = f j
    · rw [m.injOn hi hj eq]
      exact .refl
    by_cases gap : ∀ z ∈ stems F, reach F b (f i) z → reach F b z (f j) →
        z = f i ∨ z = f j
    · have step : nextStem F b (f i) (f j) :=
        ⟨m.mapsTo hi,m.mapsTo hj,eq,path,gap⟩
      have image : nextStem G b (g i) (g j) := by
        cases b
        · exact readSide17 h u v m hi hj (d:=.E) step
        exact readSide17 h u v m hi hj (d:=.N) step
      exact image.2.2.2.1
    push Not at gap
    obtain ⟨z,hz,iz,zj,ni,nj⟩ := gap
    obtain ⟨r,hr,rfl⟩ := m.surjOn hz
    have := climbs h iz ni.symm
    have := climbs h zj nj
    exact (ih (ht (f r) - ht (f i)) (by omega) i hi r hr iz le_rfl).trans
      (ih (ht (f j) - ht (f r)) (by omega) r hr j hj zj le_rfl)

theorem readIso17 {F G : Fish} {U : Trace} {f g : Route → Cell} (h : Built F) (k : Built G)
    (u : Reads17 U F f) (v : Reads17 U G g)
    (m : Set.BijOn f (↑U : Set Route) ↑(stems F))
    (n : Set.BijOn g (↑U : Set Route) ↑(stems G)) :
    IsoStem17 F G (fun x y => ∃ p ∈ U, f p=x ∧ g p=y) := by
  constructor
  · rintro _ _ ⟨p,hp,rfl,rfl⟩
    exact m.mapsTo hp
  · rintro _ _ ⟨p,hp,rfl,rfl⟩
    exact n.mapsTo hp
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := m.surjOn hx
    exact ⟨g p,p,hp,rfl,rfl⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := n.surjOn hy
    exact ⟨f p,p,hp,rfl,rfl⟩
  · rintro _ _ _ _ ⟨p,hp,rfl,rfl⟩ ⟨q,hq,rfl,rfl⟩
    exact ⟨fun a => congrArg g (m.injOn hp hq a),fun a => congrArg f (n.injOn hp hq a)⟩
  rintro _ _ _ _ ⟨p,hp,rfl,rfl⟩ ⟨q,hq,rfl,rfl⟩ b
  exact ⟨fun a => readAlong17 h u v m hp hq a,fun a => readAlong17 k v u n hp hq a⟩

-- A common first stem fixes the root of its descending strip.
theorem sameStripRoot17 {F : Fish} {Q R x : Cell} (h : Built F)
    (q : Q ∈ desc F) (r : R ∈ desc F) (a : reach F false Q x) (b : reach F false R x) :
    Q=R := by
  let rel := fun i j => (i,j) ∈ bonds F false
  have back : Relator.RightUnique (Function.swap rel) :=
    fun _ _ _ u v => (straight h false).back u v
  rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr a) (Relation.reflTransGen_swap.mpr b) with p|p
  · exact (firstFree (mem_sdiff.mp q).2 (Relation.reflTransGen_swap.mp p)).symm
  exact firstFree (mem_sdiff.mp r).2 (Relation.reflTransGen_swap.mp p)

theorem bridge17 (iso : ∀ F G R, Built F → Built G → IsoStem17 F G R →
    F=G ∧ ∀ x y, R x y → x=y) : Audit.A8255.claim_17 := by
  intro n hn
  obtain ⟨f,maps,inj,markedOf⟩ := markedInj17 n hn
  refine ⟨f,⟨maps,inj,?_⟩,markedOf⟩
  rintro ⟨F,Q⟩ ⟨⟨built,size⟩,q⟩
  obtain ⟨T,tree,_,g,a,top,m,_⟩ := reverseTree17 built q
  change sizeF F=n at size
  rw [size] at tree
  obtain ⟨c,drawn,_⟩ := markedOf T tree
  obtain ⟨d,b,root,k⟩ := markedReadsBij17 drawn
  have hG : Built (f T).1 := drawn.2.2.1.1
  obtain ⟨fish,same⟩ := iso _ _ _ built hG (readIso17 built hG a b m k)
  have eq : g []=d [] := same _ _ ⟨[],a.root,rfl,rfl⟩
  have r : (f T).2 ∈ desc (f T).1 := drawn.2.2.2.1
  have p : reach (f T).1 false (f T).2 (c []) := drawn.2.2.2.2.1
  rw [←fish] at r p
  rw [←root,←eq] at p
  exact ⟨T,tree,Prod.ext fish.symm (sameStripRoot17 built r q p top.2.1)⟩


variable {F G : Fish} {r s : Guide} {b a : Bool} {x y z w q : Cell} {g : Cell → Cell}
variable {T : Trace} {t u : Scene} {v : Route} {e : Dir}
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

def east21 (p : Route) := p=[] ∨ p.getLast?=some Dir.E

abbrev Book23 := Bool → ℕ → Set Route
def axis23 : Dir → Bool
  | .N | .S => true
  | _ => false
def first23 : Dir → Bool
  | .N | .E => true
  | _ => false

-- The entries at level zero record eastward destinations strictly
-- below a cell in its ascending strip. Higher levels look alternately
-- at the starts of the two strips.
def carry23 (b : Bool) (p : Route) (m : Book23) (n : ℕ) : Set Route :=
  {z | z ∈ m b n ∨ b=true ∧ n=0 ∧ east21 p ∧ z=p}
def forward23 (b : Bool) (p : Route) (m : Book23) : Book23 := fun a n =>
  if a=b then carry23 b p m n else
    match n with
    | 0 => ∅
    | i+1 => carry23 b p m i
def backward23 (b : Bool) (m : Book23) : Book23 := fun a n =>
  if a=b then m b n else m b (n+1)
def atStart23 (b : Bool) (m : Book23) :=
  m b 0=∅ ∧ ∀ i, m b (i+1)=m (!b) i
def base23 (d : Dir) := if first23 d then !axis23 d else axis23 d

def cert23 (x y : Word) (k : ℕ) :=
  leftOf x y ∧ above x y ∧ αx y = αx x + (k:ℤ) ∧
    ∀ u, onPath x y u → label .E u=.E → αx u=αx x → u=x

def valid23 (u : Word) (m : Book23) :=
  atStart23 (base23 (label .E u)) m ∧
  ∀ x k, pathFrom .E x ∈ m (!axis23 (label .E u)) k → cert23 x u k

theorem onLast23 {x y t : Word} {i : Slot} (h : onPath x (y++[i]) t) :
    onPath x y t ∨ t=y++[i] := by
  by_cases e : t=y++[i]
  · exact .inr e
  have l := h.2.length_le
  have b : t.length ≤ y.length := by
    have n : t.length ≠ (y++[i]).length := fun z => e (h.2.eq_of_length z)
    simp only [List.length_append,List.length_singleton] at *
    omega
  exact .inl ⟨h.1, List.prefix_of_prefix_length_le h.2 (List.prefix_append _ _) b⟩

theorem labelLast23 (y : Word) (i : Slot) : label .E (y++[i]) = jump (label .E y) i := by
  simp [label]
theorem alphaLast23 (y : Word) (i : Slot) : αx (y++[i])=αx y+inc i := by
  simp [αx]

theorem extend23 {x y : Word} {k n : ℕ} {i : Slot} (p : cert23 x y k)
    (h : (k:ℤ)+inc i = n) (ok : n=0 → jump (label .E y) i ≠ .E) :
    cert23 x (y++[i]) n := by
  have a : αx (y++[i])=αx x+(n:ℤ) := by rw [alphaLast23,p.2.2.1];omega
  obtain ⟨⟨w,e⟩,g,_,q⟩ := p
  refine ⟨⟨w++[i],by rw [e];simp⟩,?_,a,?_⟩
  · intro u t
    rcases onLast23 t with z|rfl
    · exact g _ z
    omega
  intro u t r m
  rcases onLast23 t with z|rfl
  · exact q _ z r m
  rw [labelLast23] at r
  exact (ok (by omega) r).elim



theorem launch23 {x y : Word} (e : pathFrom .E x=pathFrom .E y) :
    cert23 x (y++[.L]) 1 := by
  have eq : x=y := by simpa only [invertPath] using congrArg (recover .E) e
  subst x
  have base : ∀ t, onPath y y t → t=y :=
    fun _ h => h.2.eq_of_length (le_antisymm h.2.length_le h.1.length_le)
  have a : αx (y++[.L])=αx y+1 := by rw [alphaLast23];rfl
  refine ⟨⟨[],rfl⟩,?_,by omega,?_⟩
  · intro t h
    rcases onLast23 h with g|rfl
    · rw [base _ g]
    omega
  intro t h _ p
  rcases onLast23 h with g|rfl
  · exact base _ g
  omega

theorem eastOf23 {y : Word} (h : east21 (pathFrom .E y)) : label .E y=.E := by
  by_cases z : y=[]
  · subst y;rfl
  rcases h with h|h
  · have := pathLabel y .E z
    rw [h] at this
    contradiction
  exact Option.some.inj ((pathLabel y .E z).symm.trans h)

theorem atForward23 (b : Bool) (p : Route) (m : Book23) :
    atStart23 (!b) (forward23 b p m) := by
  simp [atStart23,forward23]
theorem atBackward23 (b : Bool) (m : Book23) (h : atStart23 b m) :
    atStart23 b (backward23 b m) := by
  simp [atStart23,backward23,h.1]

theorem forwardValid23 {m : Book23} {w : Word} {i : Slot} (v : valid23 w m)
    (d : jump (label .E w) i = posD b) :
    valid23 (w++[i]) (forward23 b (pathFrom .E w) m) := by
  have h : axis23 (posD b)=b := by cases b <;> rfl
  have f : base23 (posD b)=(!b) := by cases b <;> rfl
  unfold valid23
  rw [labelLast23,d,f,h]
  refine ⟨atForward23 _ _ _,?_⟩
  intro x k e
  cases k with
  | zero => simp [forward23] at e
  | succ k =>
    have e' : pathFrom .E x ∈ carry23 b (pathFrom .E w) m k := by simpa [forward23] using e
    cases i with
    | L =>
      have ba : b=(!axis23 (label .E w)) := by
        cases t : label .E w <;> rw [t] at d <;> cases b <;> first | rfl | contradiction
      rcases e' with j|⟨_,rfl,_,eq⟩
      · rw [ba] at j
        exact extend23 (v.2 x k j) (by simp [inc]) (by simp)
      exact launch23 eq
    | M =>
      have ld : label .E w=posD b := by simpa [jump] using d
      have t := v.1
      rw [ld,f] at t
      rcases e' with j|⟨rfl,_,q,_⟩
      · have a := v.2 x (k+1)
        rw [ld,h,t.2,Bool.not_not] at a
        exact extend23 (a j) (by simp [inc]) (by simp)
      rw [eastOf23 q] at ld
      contradiction
    | R => cases t : label .E w <;> rw [t] at d <;> cases b <;> contradiction

theorem backValid23 {m : Book23} {w : Word} {i : Slot} (v : valid23 w m)
    (d : jump (label .E w) i = negD b) (n : Book23)
    (base : atStart23 b n) (p : ∀ j, n (!b) j = m b (j+1)) :
    valid23 (w++[i]) n := by
  have h : axis23 (negD b)=b := by cases b <;> rfl
  have f : base23 (negD b)=b := by cases b <;> rfl
  unfold valid23
  rw [labelLast23,d,f,h]
  refine ⟨base,?_⟩
  intro x k e
  have notE : jump (label .E w) i ≠ .E := by rw [d]; cases b <;> simp [negD]
  rw [p] at e
  cases i with
  | R =>
    have ba : b=(!axis23 (label .E w)) := by
      cases t : label .E w <;> rw [t] at d <;> cases b <;> first | rfl | contradiction
    rw [ba] at e
    exact extend23 (v.2 x (k+1) e) (by simp [inc]) (fun _ => notE)
  | M =>
    have ld : label .E w=negD b := by simpa [jump] using d
    have t := v.1
    rw [ld,f] at t
    have j := v.2 x k
    rw [ld,h,← t.2] at j
    exact extend23 (j e) (by simp [inc]) (fun _ => notE)
  | L => cases t : label .E w <;> rw [t] at d <;> cases b <;> contradiction

structure Map21 where
  dest : Cell → Route
  col : Cell → Set Route
  book : Cell → Book23

structure Rule21 (F : Fish) (T : Trace) (c : Route → Cell) (j : Map21) : Prop where
  filled : F.filled ⊆ F.cells
  mem : ∀ v ∈ T, c v ∈ stems F ∧ j.dest (c v)=v
  tag : ∀ x ∈ F.cells, east21 (j.dest x) → (j.dest x ∈ T ∧ x=c (j.dest x)) ∨ j.dest x ∈ j.col x
  rise : ∀ {x y}, (x,y) ∈ F.up → x ∈ F.cells ∧ y ∈ F.cells ∧ j.col x=j.col y
  flow : ∀ {x y}, (x,y) ∈ F.down → x ∈ F.cells ∧ y ∈ F.cells ∧
    (x ∉ stems F → j.dest x=j.dest y) ∧
    (east21 (j.dest y) → j.dest x=j.dest y ∨
      ∃ p ∈ T, j.dest y=p++[.E] ∧ x=c p)
  start : ∀ b, ∀ x ∈ F.cells, x ∉ dst (bonds F b) → atStart23 b (j.book x)
  step : ∀ b, ∀ {x y}, (x,y) ∈ bonds F b →
    ∀ n, j.book y b n = carry23 b (j.dest x) (j.book x) n
  words : ∀ w : Word, pathFrom .E w ∈ T → valid23 w (j.book (c (pathFrom .E w)))
  many : ∀ v ∈ T, east21 v → j.col (c v)=∅
  west : ∀ v ∈ T, v.getLast?=some .W → j.col (c v)=j.book (c v) true 0

variable {j k : Map21} {C : Route → Cell}

theorem blank21 : ∃ j, Rule21 firstScene.net {[]} firstScene.cell j := by
  refine ⟨⟨fun _ => [],fun _ => ∅,fun _ _ _ => ∅⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [firstScene,seed]
  · simp [firstScene,seed,stems]
  · simp [firstScene,seed]
  · simp [firstScene,seed]
  · simp [firstScene,seed]
  · simp [atStart23]
  · intro b;cases b <;> simp [firstScene,bonds,seed]
  · simp [valid23,atStart23]
  · simp
  simp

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


theorem upTag23 {p : Route} (nv : v ∉ T)
    (h : (p ∈ T ∧ x=C p) ∨ p ∈ j.col x)
    (m : k.col x=j.col x) :
    (p ∈ insert v T ∧ x=Function.update C v y p) ∨ p ∈ k.col x := by
  rw [m]
  rcases h with ⟨hp,e⟩|q
  · exact .inl ⟨mem_insert_of_mem hp, by
      rw [Function.update_of_ne (show p≠v from fun t => nv (t ▸ hp)),e]⟩
  exact .inr q

theorem Rule21.along (s : Rule21 F T C j) (h : reach F b x y) (n : ℕ) :
    j.book y b (n+1)=j.book x b (n+1) := by
  induction h with
  | refl => rfl
  | @tail v z _ e ih =>
    rw [s.step _ e,← ih]
    ext; simp [carry23]

theorem Rule21.history (s : Rule21 F T C j) (h : reach F true x y)
    (ne : x≠y) (k : east21 (j.dest x)) : j.dest x ∈ j.book y true 0 := by
  induction h with
  | refl => contradiction
  | @tail v z _ e ih =>
    rw [s.step _ e]
    by_cases eq : x=v
    · exact .inr ⟨rfl,rfl,eq ▸ k,congrArg j.dest eq⟩
    exact .inl (ih eq)

theorem Rule21.extend (s : Rule21 F T C j) (nv : v++[e] ∉ T)
    (old : ∀ x ∈ F.cells, k.book x=j.book x ∧ k.col x=j.col x)
    (ad : ∀ w i, pathFrom .E w=v → jump (label .E w) i=e → valid23 (w++[i]) (k.book y))
    (pos : east21 (v++[e]) → k.col y=∅)
    (neg : (v++[e]).getLast?=some .W → k.col y=k.book y true 0) :
    let U := insert (v++[e]) T
    let l := Function.update C (v++[e]) y
    (∀ w : Word, pathFrom .E w ∈ U → valid23 w (k.book (l (pathFrom .E w)))) ∧
    (∀ v ∈ U, east21 v → k.col (l v)=∅) ∧
    (∀ v ∈ U, v.getLast?=some .W → k.col (l v)=k.book (l v) true 0) := by
  have stay (z) (h : z ∈ T) :
      k.book (Function.update C (v++[e]) y z)=j.book (C z) ∧
      k.col (Function.update C (v++[e]) y z)=j.col (C z) := by
    rw [Function.update_of_ne (show z≠v++[e] from fun t => nv (t ▸ h))]
    exact old _ (cellOf (s.mem _ h).1)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with d|d
    · rw [d,Function.update_self]
      cases w using List.reverseRecOn with
      | nil => simp [pathFrom] at d
      | append_singleton w i _ =>
        rw [pathConcat,pathFrom,pathFrom] at d
        obtain ⟨a,b⟩ := List.append_inj' d (by simp)
        exact ad w i a (List.cons.inj b).1
    rw [(stay _ d).1]
    exact s.words _ d
  · intro z hz
    rcases mem_insert.mp hz with eq|h
    · rw [eq,Function.update_self];exact pos
    rw [(stay _ h).2]
    exact s.many _ h
  intro z hz
  rcases mem_insert.mp hz with eq|h
  · rw [eq,Function.update_self];exact neg
  rw [(stay _ h).2,(stay _ h).1]
  exact s.west _ h

theorem single21 (s : Rule21 F T C j) (hv : v ∈ T) (a : Bool)
    (hy : y ∉ F.cells) (nv : v++[posD a] ∉ T) :
    ∃ k, Rule21 (single F (C v) y a) (insert (v++[posD a]) T)
      (Function.update C (v++[posD a]) y) k := by
  let u := v++[posD a]
  let k : Map21 := ⟨Function.update j.dest y u,
    Function.update j.col y (if a then j.col (C v) else ∅),
    Function.update j.book y (forward23 a v (j.book (C v)))⟩
  have old (x) (hx : x ∈ F.cells) : k.dest x=j.dest x ∧ k.col x=j.col x := by
    have ne : x ≠ y := fun t => hy (t ▸ hx)
    simp [k,ne]
  have ky : k.dest y=u := by simp [k]
  have ne : y ∉ F.filled := fun h => hy (s.filled h)
  let G := single F (C v) y a
  have stay (x) (hx : x ∈ F.cells) : x ∈ G.cells := by
    rw [show G.cells=_ from singleCells];exact mem_insert_of_mem hx
  have tip : y ∈ G.cells := by rw [show G.cells=_ from singleCells];simp
  have book (x) (hx : x ∈ F.cells) : k.book x=j.book x := by
    have ne : x ≠ y := fun t => hy (t ▸ hx)
    simp [k,ne]
  have byy : k.book y=forward23 a v (j.book (C v)) := by simp [k]
  have fill : G.filled=F.filled := by cases a <;> rfl
  have keep (x) (hx : x ∈ stems F) : x ∈ stems G := by
    rw [stems,fill];exact mem_sdiff.mpr ⟨stay _ (cellOf hx),(mem_sdiff.mp hx).2⟩
  have htip : y ∈ stems G := mem_sdiff.mpr ⟨tip,by rw [fill];exact ne⟩
  have hw := (s.mem _ hv).1

  have help := s.extend (k:=k) (y:=y) nv (fun x h => ⟨book x h,(old x h).2⟩)
    (by
      intro w i e d
      rw [byy,←e]
      exact forwardValid23 (s.words _ (e.symm ▸ hv)) d)
    (by cases a <;> simp [east21,posD,k])
    (by cases a <;> simp [posD])
  refine ⟨k,?_,s.update nv keep (fun x h => (old x h).1) htip ky,?_,?_,?_,?_,?_,
    help.1,help.2.1,help.2.2⟩
  · change G.filled ⊆ G.cells
    rw [fill]; exact fun _ h => stay _ (s.filled h)
  · intro x hx
    rw [singleCells] at hx
    rcases mem_insert.mp hx with h|h
    · subst x

      rw [ky]
      exact fun _ => .inl ⟨mem_insert_self _ _,by simp [u]⟩
    rw [(old _ h).1]
    exact fun e => upTag23 (j:=j) (k:=k) nv (s.tag _ h e) (old _ h).2
  · intro x z e
    rcases (singleEdge (b:=true)).mp e with t|⟨rfl,rfl,rfl⟩
    · obtain ⟨hx,hz,eq⟩ := s.rise t
      exact ⟨stay _ hx,stay _ hz,by rw [(old _ hx).2,(old _ hz).2,eq]⟩
    exact ⟨stay _ (cellOf hw),tip,by rw [(old _ (cellOf hw)).2];simp [k]⟩

  · intro x z e
    rcases (singleEdge (b:=false)).mp e with t|⟨rfl,rfl,rfl⟩
    · obtain ⟨hx,hz,eq,p⟩ := s.flow t
      rw [(old _ hx).1,(old _ hz).1]
      exact ⟨stay _ hx,stay _ hz,fun n => eq (fun h => n (keep _ h)),
        fun m => (p m).imp_right (carry21 nv C)⟩
    exact ⟨stay _ (cellOf hw),tip,fun h => (h (keep _ hw)).elim,fun _ =>
      .inr ⟨v,mem_insert_of_mem hv,ky,by simp⟩⟩
  · intro b x hx miss
    rw [singleCells] at hx
    rcases mem_insert.mp hx with rfl|h
    · have ne : b≠a := by
        rintro rfl
        exact miss (dstOf (singleEdge.mpr (.inr ⟨rfl,rfl,rfl⟩)))
      rw [byy,(splitB b a).resolve_left ne]
      exact atForward23 _ _ _
    rw [book _ h]
    exact s.start _ _ h (noDst.mpr (fun z d => miss (dstOf (singleEdge.mpr (.inl d)))))
  · intro b x z e n
    rcases singleEdge.mp e with t | ⟨rfl,rfl,rfl⟩
    · have m : x ∈ F.cells ∧ z ∈ F.cells := by
        cases b
        · exact ⟨(s.flow t).1,(s.flow t).2.1⟩
        exact ⟨(s.rise t).1,(s.rise t).2.1⟩
      rw [book _ m.2,book _ m.1,(old _ m.1).1]
      exact s.step b t n
    rw [byy,book _ (cellOf hw),(old _ (cellOf hw)).1,(s.mem _ hv).2]
    simp [forward23]

-- Inserting a new strip leaves the level sets on the original cells
-- unchanged. Every copy inherits those sets from its original.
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

    fun x => if x ∈ F.cells then j.col x else if a then j.book q true 0 else j.col (inv x),
    fun x => if x ∈ F.cells then j.book x else j.book (inv x)⟩
  have old (x) (hx : x ∈ F.cells) : k.dest x=j.dest x ∧ k.col x=j.col x := by simp [k,hx]
  have new (x) (hx : x ∈ P) :

      k.dest (g x)=(if a=true ∧ x ≠ q then j.dest x else u) ∧
      k.col (g x)=(if a then j.book q true 0 else j.col x) := by
    have gi : inv (g x)=x := cut.inj.leftInvOn_invFunOn hx
    simp [k,cut.fresh hx,gi]
  have stay (x) (hx : x ∈ F.cells) : x ∈ G.cells := mem_union_left _ hx
  have born (x) (hx : x ∈ P) : g x ∈ G.cells := mem_union_right _ (mem_image_of_mem _ hx)
  have keep (x) (hx : x ∈ stems F) : x ∈ stems G := (cut.oldStem (cellOf hx)).mpr hx
  have tip := (cut.newStem cut.endMem).mpr rfl
  have ky : k.dest (g q)=u := by rw [(new q cut.endMem).1];simp
  have no : ¬east21 u := by cases a <;> simp [u,east21,negD]

  have book (x) (hx : x ∈ F.cells) : k.book x=j.book x := by simp [k,hx]
  have clone (x) (hx : x ∈ P) : k.book (g x)=j.book x := by
    have gi : inv (g x)=x := cut.inj.leftInvOn_invFunOn hx
    simp [k,cut.fresh hx,gi]
  have help := s.extend (k:=k) (y:=g q) nv (fun x h => ⟨book x h,(old x h).2⟩)
    (by
      intro w i e d
      rw [clone q cut.endMem]
      have st := s.start (!a) _ (mem_sdiff.mp cut.tip).1 (mem_sdiff.mp cut.tip).2
      refine backValid23 (s.words _ (e.symm ▸ hv)) d _ st ?_
      intro n
      rw [e,s.along cut.path,st.2])
    (fun h => (no h).elim)
    (by
      intro t
      rw [clone q cut.endMem,(new q cut.endMem).2]
      cases a <;> simp [negD] at t ⊢)
  refine ⟨k,?_,s.update nv keep (fun x h => (old x h).1) tip ky,?_,?_,?_,?_,?_,
    help.1,help.2.1,help.2.2⟩
  · intro x hx
    rcases mem_union.mp hx with t|t
    · exact stay _ (s.filled t)
    obtain ⟨z,h,rfl⟩ := mem_image.mp t
    exact born _ (mem_erase.mp h).2
  · intro x hx
    rcases mem_union.mp hx with t|t

    · rw [(old _ t).1]
      exact fun e => upTag23 (j:=j) (k:=k) nv (s.tag _ t e) (old _ t).2
    obtain ⟨z,h,rfl⟩ := mem_image.mp t
    rw [(new _ h).1,(new _ h).2]
    split
    · rename_i eq
      intro m
      obtain ⟨rfl,ne⟩ := eq
      exact .inr (s.history (mem_filter.mp h).2 ne m)
    exact fun m => (no m).elim
  · intro x y e
    cases a
    · rcases (across (a:=false)).mp e with ⟨m,_⟩|⟨z,hz,m,rfl⟩|⟨h,rfl⟩
      · obtain ⟨hx,hy,eq⟩ := s.rise m
        exact ⟨stay _ hx,stay _ hy,by rw [(old _ hx).2,(old _ hy).2,eq]⟩
      · obtain ⟨hx,_,eq⟩ := s.rise m

        exact ⟨stay _ hx,born _ hz,by rw [(old _ hx).2,(new _ hz).2,eq];simp⟩
      have hy := (mem_filter.mp h).1
      exact ⟨born _ h,stay _ hy,by rw [(new _ h).2,(old _ hy).2]; rfl⟩
    rcases (along (a:=true)).mp e with m|⟨i,hi,l,hl,m,rfl,rfl⟩
    · obtain ⟨hx,hy,eq⟩ := s.rise m
      exact ⟨stay _ hx,stay _ hy,by rw [(old _ hx).2,(old _ hy).2,eq]⟩

    exact ⟨born _ hi,born _ hl,by rw [(new _ hi).2,(new _ hl).2];simp⟩
  · intro x y e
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
  · intro b x hx miss
    rcases mem_union.mp hx with h|h
    · rw [book _ h]
      apply s.start _ _ h
      refine noDst.mpr ?_
      intro i e
      rcases splitB b a with eq|eq <;> subst b
      · exact miss (dstOf (along.mpr (.inl e)))
      by_cases t : x ∈ P
      · exact miss (dstOf (across.mpr (.inr (.inr ⟨t,rfl⟩))))
      exact miss (dstOf (across.mpr (.inl ⟨e,t⟩)))
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [clone _ hv]
    apply s.start _ _ (mem_filter.mp hv).1
    refine noDst.mpr ?_
    intro i e
    rcases splitB b a with eq|eq <;> subst b
    · have hi : i ∈ P := mem_filter.mpr
        ⟨(cut.ok.step e).1,Relation.ReflTransGen.head e (mem_filter.mp hv).2⟩
      exact miss (dstOf (along.mpr (.inr ⟨i,hi,v,hv,e,rfl,rfl⟩)))
    exact miss (dstOf (across.mpr (.inr (.inl ⟨v,hv,e,rfl⟩))))
  intro b x y e n
  have original (b : Bool) (i v : Cell) (m : (i,v) ∈ bonds F b) :
      k.book v b n = carry23 b (k.dest i) (k.book i) n := by
    obtain ⟨hi,hv,_⟩ := cut.ok.step m
    rw [book _ hv,book _ hi,(old _ hi).1]
    exact s.step b m n
  rcases splitB b a with eq|eq <;> subst b
  · rcases along.mp e with h|⟨i,hi,v,hv,m,rfl,rfl⟩
    · exact original _ _ _ h
    rw [clone _ hi,clone _ hv,(new _ hi).1,s.step a m]
    have ne := cut.segmentEnd hi hv m
    cases a
    · ext; simp [carry23]
    simp [ne]
  rcases across.mp e with ⟨m,_⟩|⟨i,hi,m,rfl⟩|⟨h,rfl⟩
  · exact original _ _ _ m
  · rw [clone _ hi,←book _ (mem_filter.mp hi).1]
    exact original _ _ _ m
  rw [clone _ h,book _ (mem_filter.mp h).1,(new _ h).1]
  cases a <;> ext <;> simp [carry23,no]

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

  let k : Map21 := ⟨fun x => j.dest (inv x),fun x => j.col (inv x),fun x => j.book (inv x)⟩
  have pull (x) (h : x ∈ F.cells) : k.dest (g x)=j.dest x ∧ k.col (g x)=j.col x := by
    have e : inv (g x)=x := inj.leftInvOn_invFunOn h
    simp [k,e]
  have cell (x) (h : x ∈ F.cells) : g x ∈ (rename g F).cells := mem_image_of_mem _ h
  have keep (x) (h : x ∈ stems F) : g x ∈ stems (rename g F) := by
    refine mem_sdiff.mpr ⟨cell _ (cellOf h),?_⟩
    intro n
    obtain ⟨z,hz,e⟩ := mem_image.mp n
    exact (mem_sdiff.mp h).2 (inj (s.filled hz) (cellOf h) e ▸ hz)

  have book (x) (h : x ∈ F.cells) : k.book (g x)=j.book x := by
    have e : inv (g x)=x := inj.leftInvOn_invFunOn h
    simp [k,e]
  have bn (b) : bonds (rename g F) b = (bonds F b).image (Prod.map g g) := by cases b <;> rfl
  refine ⟨k,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact image_mono _ s.filled
  · intro v h
    obtain ⟨hv,ev⟩ := s.mem v h
    exact ⟨keep _ hv,(pull _ (cellOf hv)).1.trans ev⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [(pull _ hz).1,(pull _ hz).2]

    intro h
    rcases s.tag z hz h with ⟨t,p⟩|d
    · exact .inl ⟨t,congrArg g p⟩
    exact .inr d
  · intro x y e
    obtain ⟨⟨u,v⟩,uv,t⟩ := mem_image.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    obtain ⟨hu,hv,q⟩ := s.rise uv
    exact ⟨cell _ hu,cell _ hv,by rw [(pull _ hu).2,(pull _ hv).2,q]⟩

  · intro x y e
    obtain ⟨⟨u,v⟩,uv,t⟩ := mem_image.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    obtain ⟨hu,hv,q,n⟩ := s.flow uv
    rw [(pull _ hu).1,(pull _ hv).1]
    refine ⟨cell _ hu,cell _ hv,fun z => q (fun h => z (keep _ h)),?_⟩
    intro p
    rcases n p with eq|⟨w,hw,a,rfl⟩
    · exact .inl eq
    exact .inr ⟨w,hw,a,rfl⟩
  · intro b x hx n
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [book _ hz]
    refine s.start b z hz (noDst.mpr ?_)
    intro w e
    rw [bn] at n
    exact n (dstOf (mem_image_of_mem (Prod.map g g) e))
  · intro b x y h n
    rw [bn] at h
    obtain ⟨⟨u,v⟩,uv,t⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    have m : u ∈ F.cells ∧ v ∈ F.cells := by
      cases b
      · exact ⟨(s.flow uv).1,(s.flow uv).2.1⟩
      exact ⟨(s.rise uv).1,(s.rise uv).2.1⟩
    rw [book _ m.1,book _ m.2,(pull _ m.1).1]
    exact s.step _ uv n
  · intro w h
    rw [book _ (cellOf (s.mem _ h).1)]
    exact s.words _ h
  · intro v h
    rw [(pull _ (cellOf (s.mem _ h).1)).2]
    exact s.many _ h
  intro v h
  rw [(pull _ (cellOf (s.mem _ h).1)).2,book _ (cellOf (s.mem _ h).1)]
  exact s.west _ h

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


theorem crossingCert23 (m : marked W F Q c) (x : Word) (hx : x ∈ W)
    (east : label .E x=.E) (R : Cell) (cross : R ∈ crossing F c x)
    (q : Word) (hq : q ∈ W) (hit : reach F true R (c q)) :
    label .E q ≠ .E ∧ (label .E q=.W → cert23 x q 0) := by
  obtain ⟨⟨cl,_⟩,_,⟨built,_⟩,_,_,L,t,g,o,run,i,eq,z⟩ := m
  obtain ⟨u,p⟩ := assembled21 (W:=W) (A:=L) (t:=t) ⟨⟨[],by simpa using o⟩,run⟩
  obtain ⟨j,s⟩ := rename21 p i
  rw [eq,o.2.1] at s

  obtain ⟨_,y,⟨hy,r,ne,peer⟩,t'⟩ := cross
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
    obtain ⟨path,diff⟩ := peer ne
    exact (climbs built path diff).not_ge (climbs built edge diff.symm).le
  have tag := s.tag y hy (k.symm ▸ e)
  rw [k] at tag
  have entry : pathFrom .E x ∈ j.col y := by
    rcases tag with ⟨_,e⟩|e
    · exact (ne (e.trans (z _ hx).symm)).elim
    exact e
  rw [← s.same t',s.same hit,z _ hq] at entry
  have mq := pathNode hq
  constructor
  · intro p
    have eq : east21 (pathFrom .E q) := by
      by_cases n : q=[]
      · exact .inl (by rw [n,pathFrom])
      exact .inr (by rw [pathLabel _ _ n,p])
    rw [s.many _ mq eq] at entry
    exact entry
  intro p
  have notNil : q ≠ [] := by rintro rfl; contradiction
  rw [s.west _ mq (by rw [pathLabel _ _ notNil,p])] at entry
  have good := (s.words q mq).2 x 0
  rw [p] at good
  exact good entry

theorem crossF22 : Audit.A8255.claim_22 := by
  intro T F Q c m x hx e R r q w
  obtain ⟨hq,_,l,f⟩ := w
  obtain ⟨_,_,a,g⟩ := (crossingCert23 m x hx e R r q hq f).2 l
  rintro ⟨y,_,h,b,ne,t⟩
  exact ne (g y h b (by omega))

theorem crossF23 : Audit.A8255.claim_23 := by
  intro T F Q c m x hx e R r q w
  obtain ⟨hq,_,l,f⟩ := w
  obtain ⟨_,b,a,_⟩ := (crossingCert23 m x hx e R r q hq f).2 l
  exact ⟨by omega,b⟩


-- Tag a strip by the route of the node that created it. The initial
-- cell creates two strips. Each subsequent node creates one.
def creatorD (b : Bool) (v : Route) :=
  match v.getLast? with
  | none => True
  | some d => if b then horiz d else vert d

abbrev PaintD := Bool → Cell → Route

structure UniformD (F : Fish) (r : PaintD) : Prop where
  fill : F.filled ⊆ F.cells
  bond : ∀ {b x y}, (x,y) ∈ bonds F b →
    x ∈ F.cells ∧ y ∈ F.cells ∧ r b x = r b y

structure PaintStep (F G : Fish) (r s : PaintD) (y : Cell) (z : Route) : Prop where
  ok : UniformD G s
  stay : ∀ x ∈ stems F, x ∈ stems G
  old : ∀ b, ∀ x ∈ F.cells, s b x = r b x
  tip : y ∈ stems G
  color : ∀ b, creatorD b z → s b y = z

variable {r s : PaintD} {u : Route}

theorem paintSingle (p : UniformD F r) (hw : w ∈ F.cells) (hy : y ∉ F.cells)
    (a : Bool) (h : ¬ creatorD a u) :
    ∃ s, PaintStep F (single F w y a) r s y u := by
  let s : PaintD := fun b x => if x=y then (if b=a then r b w else u) else r b x
  have old : ∀ b, ∀ x ∈ F.cells, s b x = r b x := by
    intro b x hx
    have ne : x≠y := fun e => hy (e ▸ hx)
    simp [s,ne]
  have f : (single F w y a).filled=F.filled := by cases a <;> rfl
  have sub : F.cells ⊆ (single F w y a).cells := by
    rw [singleCells]; exact subset_insert _ _
  have fresh : y ∈ (single F w y a).cells := by rw [singleCells]; simp
  refine ⟨s,⟨by rw [f]; exact p.fill.trans sub,?_⟩,?_,old,?_,?_⟩
  · intro b x z e
    rcases singleEdge.mp e with t|⟨eq,ex,ez⟩
    · obtain ⟨hx,hz,flat⟩ := p.bond t
      rw [old b x hx,old b z hz]
      exact ⟨sub hx,sub hz,flat⟩
    subst b; subst x; subst z
    rw [old a w hw]
    exact ⟨sub hw,fresh,by simp [s]⟩
  · intro x hx
    rw [stems,f]
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  · rw [stems,f]
    exact mem_sdiff.mpr ⟨fresh,fun hf => hy (p.fill hf)⟩
  intro b hb
  have ne : b ≠ a := by intro e; subst b; exact h hb
  simp [s,ne]

theorem paintCopy (p : UniformD F r) (a : Bool) (h : ¬ creatorD (!a) u)
    (du : duplicateAt F G w y a) :
    ∃ s, PaintStep F G r s y u := by
  obtain ⟨q,hq,_,g,inj,dj,rfl,rfl⟩ := du
  let P := segmentTo F a q
  let inv := Function.invFunOn g (↑P : Set Cell)
  let s : PaintD := fun b x => if x ∈ F.cells then r b x else if b=a then u else r b (inv x)
  have old : ∀ b, ∀ x ∈ F.cells, s b x = r b x := by intro b x hx; simp [s,hx]
  have new : ∀ x ∈ P, g x ∉ F.cells :=
    fun _ hx t => disjoint_left.mp dj t (mem_image_of_mem g hx)
  have parallel : ∀ x ∈ P, s a (g x) = u := by intro x hx; simp [s,new x hx]
  have cross : ∀ x ∈ P, s (!a) (g x) = r (!a) x := by
    intro x hx
    have t : inv (g x)=x := inj.leftInvOn_invFunOn hx
    simp [s,new x hx,t]
  have corner : q ∈ P := mem_filter.mpr ⟨(mem_sdiff.mp hq).1,.refl⟩
  have sub : F.cells ⊆ (duplicate F a q g).cells := fun _ h => mem_union_left _ h
  have copiedCell : ∀ x ∈ P, g x ∈ (duplicate F a q g).cells :=
    fun _ h => mem_union_right _ (mem_image_of_mem g h)
  have stay : ∀ b x z, (x,z) ∈ bonds F b →
      x ∈ (duplicate F a q g).cells ∧ z ∈ (duplicate F a q g).cells ∧ s b x=s b z := by
    intro b x z t
    obtain ⟨hx,hz,flat⟩ := p.bond t
    rw [old b x hx,old b z hz]
    exact ⟨sub hx,sub hz,flat⟩
  refine ⟨s,⟨?_,?_⟩,?_,old,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with t|t
    · exact sub (p.fill t)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp t
    exact copiedCell _ (mem_erase.mp hv).2
  · intro b x z e
    rcases splitB b a with eq|eq
    · subst b
      rcases along.mp e with t|⟨i,hi,j,hj,_,rfl,rfl⟩
      · exact stay _ _ _ t
      exact ⟨copiedCell _ hi,copiedCell _ hj,(parallel _ hi).trans (parallel _ hj).symm⟩
    subst b
    rcases across.mp e with ⟨t,_⟩|⟨j,hj,t,rfl⟩|⟨hz,rfl⟩
    · exact stay _ _ _ t
    · obtain ⟨hx,_,flat⟩ := p.bond t
      rw [old _ x hx,cross _ hj]
      exact ⟨sub hx,copiedCell _ hj,flat⟩
    have t := (mem_filter.mp hz).1
    rw [cross _ hz,old _ _ t]
    exact ⟨copiedCell _ hz,sub t,rfl⟩
  · intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨sub m,?_⟩
    intro t
    rcases mem_union.mp t with e|e
    · exact n e
    obtain ⟨v,hv,rfl⟩ := mem_image.mp e
    exact new v (mem_erase.mp hv).2 m
  · refine mem_sdiff.mpr ⟨copiedCell q corner,?_⟩
    intro t
    rcases mem_union.mp t with e|e
    · exact new q corner (p.fill e)
    obtain ⟨v,hv,eq⟩ := mem_image.mp e
    exact (mem_erase.mp hv).1 (inj (mem_erase.mp hv).2 corner eq)
  intro b hb
  rcases splitB b a with eq|eq <;> subst b
  · exact parallel _ corner
  exact (h hb).elim


structure TaggedD (T : Trace) (t : Scene) (r : PaintD) : Prop where
  ok : UniformD t.net r
  cell : ∀ u ∈ T, t.cell u ∈ stems t.net
  color : ∀ b, ∀ u ∈ T, creatorD b u → r b (t.cell u) = u

variable {l : Scene}

theorem paintMove (p : UniformD t.net r) (w : t.cell v ∈ t.net.cells) (m : moveD t l v e) :
    ∃ y s, l.cell = Function.update t.cell (v++[e]) y ∧
      PaintStep t.net l.net r s y (v++[e]) := by
  obtain ⟨y,h,step⟩ := m
  suffices ∃ s, PaintStep t.net l.net r s y (v++[e]) by
    obtain ⟨s,k⟩ := this
    exact ⟨y,s,h,k⟩
  cases e
  · change y ∉ t.net.cells ∧ l.net=single t.net (t.cell v) y true at step
    rw [step.2]
    exact paintSingle p w step.1 true (by simp [creatorD,horiz])
  · change y ∉ t.net.cells ∧ l.net=single t.net (t.cell v) y false at step
    rw [step.2]
    exact paintSingle p w step.1 false (by simp [creatorD,vert])
  · exact paintCopy p false (by simp [creatorD,horiz]) step
  exact paintCopy p true (by simp [creatorD,vert]) step

theorem TaggedD.add (p : TaggedD T t r) (hv : v ∈ T) (hn : v++[e] ∉ T) (m : moveD t l v e) :
    ∃ s, TaggedD (insert (v++[e]) T) l s := by
  obtain ⟨y,s,eq,k⟩ := paintMove p.ok (mem_sdiff.mp (p.cell v hv)).1 m
  have stay : ∀ u ∈ T, l.cell u=t.cell u := by
    intro u hu
    have ne : u ≠ v++[e] := fun e => hn (e ▸ hu)
    rw [eq,Function.update_of_ne ne]
  have tip : l.cell (v++[e])=y := by rw [eq]; simp
  refine ⟨s,k.ok,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with h|h
    · rw [h,tip]; exact k.tip
    rw [stay u h]
    exact k.stay _ (p.cell u h)
  intro b u hu h
  rcases mem_insert.mp hu with t|t
  · subst u; rw [tip]; exact k.color b h
  rw [stay u t,k.old _ _ (mem_sdiff.mp (p.cell _ t)).1]
  exact p.color b u t h

theorem taggedRun {Q : Quad} {A : List Route} (h : initialD Q A t) :
    ∃ r, TaggedD ([]::A).toFinset t r := by
  induction A using List.reverseRecOn generalizing t with
  | nil =>
    have he : t=firstScene := h.2
    subst t
    refine ⟨fun _ _ => [],⟨by simp [firstScene,seed],?_⟩,?_,?_⟩
    · intro b x y e
      cases b <;> simp [bonds,firstScene,seed] at e
    · simp [stems,firstScene,seed]
    simp
  | append_singleton A z ih =>
    obtain ⟨⟨B,order⟩,run⟩ := h
    have o : orderD Q (A++z::B) := by simpa using order
    obtain ⟨l,prior,last⟩ := (runAppend _ A [z] _).mp run
    obtain ⟨r,inv⟩ := ih (t:=l) ⟨⟨z::B,o⟩,prior⟩
    obtain ⟨p,d,t',rfl,m,endEq⟩ := last
    change t=t' at endEq
    subst t'
    have hp := o.2.2 A B p d rfl
    have same : ([]::(A++[p++[d]])).toFinset =
        insert (p++[d]) ([]::A).toFinset := by ext; simp; tauto
    rw [same]
    exact inv.add (List.mem_toFinset.mpr hp) (orderMissing o) m

theorem paintRename (p : TaggedD T t r) (i : Set.InjOn g (↑t.net.cells : Set Cell)) :
    ∃ s, UniformD (rename g t.net) s ∧
      (∀ u ∈ T, g (t.cell u) ∈ stems (rename g t.net)) ∧
      (∀ b, ∀ u ∈ T, creatorD b u → s b (g (t.cell u))=u) := by
  let s : PaintD := fun b x => r b (Function.invFunOn g (↑t.net.cells : Set Cell) x)
  have old : ∀ b, ∀ x ∈ t.net.cells, s b (g x) = r b x :=
    fun b _ hx => congrArg (r b) (i.leftInvOn_invFunOn hx)
  refine ⟨s,⟨?_,?_⟩,?_,?_⟩
  · exact image_mono g p.ok.fill
  · intro b x y e
    have t' : bonds (rename g t.net) b = (bonds t.net b).image (Prod.map g g) := by
      cases b <;> rfl
    rw [t'] at e
    obtain ⟨⟨x',y'⟩,he,h⟩ := mem_image.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨hx,hy,flat⟩ := p.ok.bond he
    exact ⟨mem_image_of_mem g hx,mem_image_of_mem g hy,
      (old _ _ hx).trans (flat.trans (old _ _ hy).symm)⟩
  · intro u hu
    obtain ⟨hx,nx⟩ := mem_sdiff.mp (p.cell _ hu)
    refine mem_sdiff.mpr ⟨mem_image_of_mem g hx,?_⟩
    intro m
    obtain ⟨x,hx',e⟩ := mem_image.mp m
    exact nx ((i (p.ok.fill hx') hx e) ▸ hx')
  intro b u hu h
  rw [old b _ (mem_sdiff.mp (p.cell _ hu)).1]
  exact p.color _ _ hu h


def madeBy (b : Bool) (w : Word) := if b then horiz (label .E w) else vert (label .E w)
noncomputable def makers (W : Tree) (b : Bool) := W.filter fun w => w=[] ∨ madeBy b w

theorem makerColor {b : Bool} {v : Word} (m : v=[] ∨ madeBy b v) :
    creatorD b (pathFrom .E v) := by
  by_cases h : v=[]
  · subst v; trivial
  unfold creatorD
  rw [pathLabel v .E h]
  exact m.resolve_left h

structure StripTags (W : Tree) (F : Fish) (c : Word → Cell) (s : PaintD) : Prop where
  ok : UniformD F s
  stem : ∀ w ∈ W, c w ∈ stems F
  tag : ∀ b, ∀ w ∈ makers W b, s b (c w) = pathFrom .E w


theorem markedTags (h : marked W F Q c) : ∃ s, StripTags W F c s := by
  obtain ⟨_,_,_,_,_,L,t,g,o,run,i,eq,e⟩ := h
  obtain ⟨r,p⟩ := taggedRun (Q:=asQ W) (A:=L) (t:=t) ⟨⟨[],by simpa using o⟩,run⟩
  obtain ⟨s,ok,mem,tag⟩ := paintRename p i
  rw [o.2.1] at mem tag
  subst F
  refine ⟨s,ok,?_,?_⟩
  · intro w m
    rw [e _ m]
    exact mem _ (pathNode m)
  intro b w m
  obtain ⟨mw,mb⟩ := mem_filter.mp m
  rw [e _ mw]
  exact tag _ _ (pathNode mw) (makerColor mb)

theorem UniformD.same (p : UniformD F s) (t : reach F b x y) : s b x=s b y := by
  induction t with
  | refl => rfl
  | tail _ f ih => exact ih.trans (p.bond f).2.2

theorem StripTags.unique (p : StripTags W F c s) {i j : Word}
    (hi : i ∈ makers W b) (hj : j ∈ makers W b)
    (ri : reach F b x (c i)) (rj : reach F b x (c j)) : i=j := by
  have eq : pathFrom .E i=pathFrom .E j :=
    (p.tag _ _ hi).symm.trans ((p.ok.same ri).symm.trans ((p.ok.same rj).trans (p.tag _ _ hj)))
  simpa only [invertPath] using congrArg (recover .E) eq

theorem existsFirst (h : Built F) (b : Bool) (hx : x ∈ F.cells) :
    ∃ R ∈ roots F b, reach F b R x := by
  suffices ∀ n, ∀ x ∈ F.cells, ht x ≤ n → ∃ R ∈ roots F b, reach F b R x from this _ _ hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu le
    by_cases m : u ∈ dst (bonds F b)
    · obtain ⟨⟨i,j⟩,e,eq⟩ := mem_image.mp m
      change j=u at eq
      subst j
      obtain ⟨R,r,t⟩ := ih (ht i) ((grow h e).trans_le le) i ((straight h b).ends e).1 le_rfl
      exact ⟨R,r,t.tail e⟩
    exact ⟨u,mem_sdiff.mpr ⟨hu,m⟩,.refl⟩


theorem rootUnique (h : Built F) (hx : x ∈ roots F b) (hy : y ∈ roots F b)
    (tx : reach F b x z) (ty : reach F b y z) : x=y := by
  have stop : ∀ i ∈ roots F b, ∀ j, reach F b j i → j=i := by
    intro i hi j e
    cases e with
    | refl => rfl
    | tail _ e => exact ((mem_sdiff.mp hi).2 (dstOf e)).elim
  let r := fun i j => (i,j) ∈ bonds F b
  have back : Relator.RightUnique (Function.swap r) :=
    fun _ _ _ a c => (straight h b).back a c
  rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr tx) (Relation.reflTransGen_swap.mpr ty) with e|e
  · exact (stop x hx _ (Relation.reflTransGen_swap.mp e)).symm
  exact stop y hy _ (Relation.reflTransGen_swap.mp e)

theorem stripCount (h : Built F) (b : Bool) :
    (roots F b).card=(F.cells \ src (bonds F b)).card := by
  have p := straight h b
  have sd : dst (bonds F b) ⊆ F.cells := by
    intro u m
    obtain ⟨⟨x,y⟩,t,rfl⟩ := mem_image.mp m
    exact (p.ends t).2
  have ss : src (bonds F b) ⊆ F.cells := by
    intro u m
    obtain ⟨⟨x,y⟩,t,rfl⟩ := mem_image.mp m
    exact (p.ends t).1
  have ib : Set.InjOn Prod.snd (↑(bonds F b) : Set (Cell × Cell)) := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz t
    change y=w at t
    subst w
    exact Prod.ext (p.back hx hz) rfl
  have io : Set.InjOn Prod.fst (↑(bonds F b) : Set (Cell × Cell)) := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz t
    change x=z at t
    subst z
    exact Prod.ext rfl (p.out hx hz)
  rw [roots,card_sdiff_of_subset sd,card_sdiff_of_subset ss,dst,src,
    card_image_of_injOn ib,card_image_of_injOn io]

theorem parityMakers (w : Word) :
    (madeBy false w ↔ αx w % 2 = 1) ∧ (madeBy true w ↔ αx w % 2 = 0) := by
  have h := parityPath .E w
  simp only [parity,zero_add] at h
  rw [← h]
  unfold madeBy
  cases label .E w <;> simp [horiz,vert]

theorem countsByParity (root : [] ∈ W) :
    (makers W false).card=(odds W).card+1 ∧
    (makers W true).card=(evens W).card ∧
    (odds W).card+(evens W).card=W.card := by
  have d : makers W false = insert [] (odds W) := by
    ext w
    simp only [makers,mem_filter,(parityMakers w).1,mem_insert,odds]
    constructor
    · rintro ⟨m,rfl|t⟩
      · exact .inl rfl
      exact .inr ⟨m,t⟩
    rintro (rfl|⟨m,t⟩)
    · exact ⟨root,.inl rfl⟩
    exact ⟨m,.inr t⟩
  have a : makers W true=evens W := by
    ext w
    simp only [makers,mem_filter,(parityMakers w).2,evens]
    constructor
    · rintro ⟨m,rfl|t⟩
      · exact ⟨m,rfl⟩
      exact ⟨m,t⟩
    exact fun t => ⟨t.1,.inr t.2⟩
  have diff : [] ∉ odds W := by
    intro m
    exact (by decide : αx [] % 2 ≠ 1) (mem_filter.mp m).2
  have complement : evens W = W.filter (fun w => ¬αx w % 2=1) := by
    ext w
    rw [evens,mem_filter,mem_filter]
    apply and_congr_right
    intro _
    omega
  rw [d,a,card_insert_of_notMem diff,complement]
  exact ⟨rfl,rfl,card_filter_add_card_filter_not _⟩

theorem StripTags.cover (p : StripTags W F c s) (h : Built F) (b : Bool) :
    (makers W b).card ≤ (roots F b).card ∧
    ((roots F b).card ≤ (makers W b).card →
      ∀ R ∈ roots F b, ∃ w ∈ makers W b, reach F b R (c w)) := by
  have aux : ∀ w, ∃ R, w ∈ makers W b → R ∈ roots F b ∧ reach F b R (c w) := by
    intro w
    by_cases m : w ∈ makers W b
    · obtain ⟨R,u,v⟩ := existsFirst h b (mem_sdiff.mp (p.stem _ (mem_filter.mp m).1)).1
      exact ⟨R,fun _ => ⟨u,v⟩⟩
    exact ⟨headCell,fun t => (m t).elim⟩
  choose f hf using aux
  have inj : Set.InjOn f (↑(makers W b) : Set Word) := by
    intro i hi j hj t
    have ti := (hf i hi).2
    rw [t] at ti
    exact p.unique hi hj ti (hf j hj).2
  have sub : (makers W b).image f ⊆ roots F b := by
    intro R hR
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hR
    exact (hf i hi).1
  have eq := card_image_of_injOn inj
  refine ⟨eq.symm.le.trans (card_le_card sub),?_⟩
  intro le R hR
  rw [← eq_of_subset_of_card_le sub (le.trans_eq eq.symm)] at hR
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hR
  exact ⟨i,hi,(hf i hi).2⟩


theorem StripTags.marker (p : StripTags W F c s) {R : Cell} {w : Word}
    (m : w ∈ makers W b) (r : reach F b R (c w)) (h : madeBy b w) :
    ∃! v, stripMarker W F c b R v := by
  have mw := (mem_filter.mp m).1
  refine ⟨w,⟨mw,p.stem _ mw,r,h⟩,?_⟩
  rintro v ⟨mv,_,t,l⟩
  exact p.unique (mem_filter.mpr ⟨mv,.inr l⟩) m t r

theorem allMarkers23 : Audit.A8255.claim_18 := by
  intro W F Q c h
  obtain ⟨s,p⟩ := markedTags h
  obtain ⟨_,root,⟨built,size⟩,markedRoot,markedReach,_⟩ := h
  obtain ⟨nd,descCover⟩ := p.cover built false
  obtain ⟨na,ascCover⟩ := p.cover built true
  obtain ⟨md,ma,tot⟩ := countsByParity root
  have count : (roots F false).card + (roots F true).card - 1 = W.card := by
    rw [stripCount built false,stripCount built true,add_comm]
    exact size
  have d : (roots F false).card = (makers W false).card := by omega
  have a : (roots F true).card = (makers W true).card := by omega
  refine ⟨?_,?_,d.trans md,a.trans ma⟩
  · intro R hr ne
    obtain ⟨w,m,r⟩ := descCover d.le R hr
    refine p.marker m r ?_
    apply (mem_filter.mp m).2.resolve_left
    intro eq
    subst w
    exact ne (rootUnique built hr markedRoot r markedReach)
  intro R hr
  obtain ⟨w,m,r⟩ := ascCover a.le R hr
  refine p.marker m r ?_
  rcases (mem_filter.mp m).2 with e|e
  · subst w; exact Or.inl rfl
  exact e



theorem crossF20 : Audit.A8255.claim_20 := by
  intro T F Q c m x hx e R h
  obtain ⟨w,⟨hw,s,r,d⟩,uniq⟩ := (allMarkers23 _ _ _ _ m).2.1 R h.1
  have west : label .E w=.W :=
    (show horiz (label .E w) from d).resolve_left (crossingCert23 m x hx e R h w hw r).1
  refine ⟨⟨w,⟨hw,s,west,r⟩,?_⟩,?_⟩
  · rintro q ⟨k,t,u,g⟩
    exact uniq q ⟨k,t,g,Or.inr u⟩
  rintro q ⟨k,_,u,g⟩
  exact ((crossingCert23 m x hx e R h q k g).2 u).1

variable {F G : Fish} {r s : Guide} {b a : Bool} {x y z w q : Cell} {g : Cell → Cell}
variable {T : Trace} {t u : Scene} {v : Route} {e : Dir}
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

theorem retF19 : Audit.A8255.claim_19 := by
  intro T F Q c m x hx y hy ex ey
  exact ⟨fun _ ha r => return19 m false hx ha ex r,
    fun _ hb r => return19 m true hy hb ey r⟩

variable {T : Tree} {F : Fish} {c : Word → Cell} {i j : ℕ}

theorem spineStep24 (i : ℕ) : spine (i+1) = spine i ++ [.M] := by
  rw [spine,List.replicate_add]
  rfl

theorem spineData24 (i : ℕ) : αx (spine i)=0 ∧ label .E (spine i)=.E := by
  unfold spine
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [List.replicate_succ]
    exact ⟨by simp [αx,inc],ih.2⟩

theorem spinePrefix24 (cl : closed T) (le : i ≤ j) (m : spine j ∈ T) : spine i ∈ T := by
  apply cl _ (spine (j-i))
  rw [spine,spine,←List.replicate_add,Nat.add_sub_of_le le]
  exact m

-- The route description also identifies the cell at a prescribed word.
structure JawGuide24 (T : Tree) (F : Fish) (c : Word → Cell) : Prop where
  built : Built F
  cl : closed T
  rt : [] ∈ T
  top : topStem F headCell (c [])
  stem : ∀ w ∈ T, c w ∈ stems F
  inj : Set.InjOn c (↑T : Set Word)
  edge : ∀ w s, w++[s] ∈ T → side F (jump (label .E w) s) (c w) (c (w++[s]))
  child : ∀ w ∈ T, ∀ s y, side F (jump (label .E w) s) (c w) y →
    w++[s] ∈ T ∧ c (w++[s])=y

theorem jawGuide24 (m : marked T F headCell c) : JawGuide24 T F c := by
  have top := markedTop17 m
  obtain ⟨⟨cl,_⟩,rt,⟨built,_⟩,_,_,L,t,g,o,run,inj,eq,idc⟩ := m
  obtain ⟨a,b⟩ := runReads17 built o run (g:=g) ⟨inj,eq⟩
  have mem (w : Word) : pathFrom .E w ∈ qcode (asQ T) ↔ w ∈ T := by
    rw [codeTree17 rt,chi,mem_image]
    constructor
    · rintro ⟨v,hv,p⟩
      exact (Function.LeftInverse.injective (invertPath .E) p) ▸ hv
    exact fun h => ⟨_,h,rfl⟩
  have step (w : Word) (s : Slot) :
      pathFrom .E (w++[s]) = pathFrom .E w ++ [jump (label .E w) s] := by
    rw [pathConcat]
    rfl
  have edge (w : Word) (s : Slot) (h : w++[s] ∈ T) :
      side F (jump (label .E w) s) (c w) (c (w++[s])) := by
    have key := (mem _).mpr h
    rw [step] at key
    rw [idc w (cl _ _ h),idc _ h,step]
    exact (a.edge _ _ key).2.2
  refine ⟨built,cl,rt,top,?_,?_,edge,?_⟩
  · intro w hw
    rw [idc _ hw]
    exact b.mapsTo ((mem _).mpr hw)
  · intro w hw v hv same
    rw [idc _ hw,idc _ hv] at same
    exact Function.LeftInverse.injective (invertPath .E)
      (b.injOn ((mem _).mpr hw) ((mem _).mpr hv) same)
  intro w hw s y e
  have h : w++[s] ∈ T := by
    rw [←mem,step]
    by_contra no
    have good : goodRoute (pathFrom .E (w++[s])) := by
      have ok := pathAdmiss .E (w++[s])
      cases k : pathFrom .E (w++[s]) with
      | nil => trivial
      | cons d p =>
        rw [k] at ok
        exact ok.2
    rw [step] at good
    rw [idc _ hw] at e
    exact a.missing _ ((mem _).mpr hw) _ (allowedOfGood good) no ⟨y,e⟩
  exact ⟨h,sideUnique built (edge w s h) e⟩

theorem JawGuide24.ordered (u : JawGuide24 T F c) (le : i ≤ j) (m : spine j ∈ T) :
    reach F false (c (spine i)) (c (spine j)) := by
  induction j with
  | zero =>
    rw [show i=0 by omega]
    exact .refl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
      exact .refl
    rw [spineStep24] at m ⊢
    have e := u.edge _ _ m
    rw [(spineData24 j).2] at e
    have a : nextStem F false (c (spine j)) (c (spine j++[.M])) := e
    exact (ih (by omega) (u.cl _ _ m)).trans a.2.2.2.1

theorem JawGuide24.down (u : JawGuide24 T F c) (m : spine i ∈ T) :
    reach F false headCell (c (spine i)) :=
  u.top.2.1.trans (u.ordered (Nat.zero_le i) m)

-- Split a nontrivial strip interval at any intermediate stem, stopping when
-- the two endpoints are consecutive. Each such step extends the spine.
theorem JawGuide24.cover (u : JawGuide24 T F c) {x : Cell} (hx : x ∈ jaw F ∩ stems F) :
    ∃ i, spine i ∈ T ∧ c (spine i)=x := by
  obtain ⟨j,m⟩ := mem_inter.mp hx
  have path : reach F false (c []) x := by
    rcases (mem_filter.mp j).2 with f|f
    · rcases Relation.ReflTransGen.total_of_right_unique (r:=fun a b => (a,b) ∈ bonds F false)
        (fun _ _ _ a b => (straight u.built false).out a b) u.top.2.1 f with k|k
      · exact k
      rw [u.top.2.2 x m f k]
      exact .refl
    have eq : x=headCell := by
      by_contra ne
      have lt := climbs u.built f ne
      simp [ht,headCell] at lt
    have same := u.top.2.2 x m (eq.symm ▸ (Relation.ReflTransGen.refl :
      reach F false headCell headCell)) (f.trans u.top.2.1)
    rw [same]
    exact .refl
  suffices ∀ n i, spine i ∈ T → ∀ z ∈ stems F, reach F false (c (spine i)) z →
      ht z-ht (c (spine i)) ≤ n → ∃ j, spine j ∈ T ∧ c (spine j)=z from
    this _ 0 u.rt x m path le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi z hz walk len
    by_cases eq : c (spine i)=z
    · exact ⟨_,hi,eq⟩
    by_cases gap : ∀ v ∈ stems F, reach F false (c (spine i)) v → reach F false v z →
        v=c (spine i) ∨ v=z
    · have edge : nextStem F false (c (spine i)) z := ⟨u.stem _ hi,hz,eq,walk,gap⟩
      refine ⟨i+1,?_⟩
      rw [spineStep24]
      apply u.child _ hi
      rw [(spineData24 i).2]
      exact edge
    push Not at gap
    obtain ⟨v,hv,a,b,p,q⟩ := gap
    have := climbs u.built a p.symm
    have := climbs u.built b q
    obtain ⟨j,hj,ev⟩ := ih (ht v-ht (c (spine i))) (by omega) i hi v hv a le_rfl
    exact ih (ht z-ht v) (by omega) j hj z hz (by rw [ev];exact b) (by rw [ev])

theorem JawGuide24.indices (u : JawGuide24 T F c) :
    ∀ i, spine i ∈ T ↔ i < (jaw F ∩ stems F).card := by
  let A := (T.image List.length).filter (fun i => spine i ∈ T)
  have mem (i) : i ∈ A ↔ spine i ∈ T := by
    refine ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr ⟨?_,m⟩⟩
    exact mem_image.mpr ⟨_,m,by simp [spine]⟩
  have size : A.card=(jaw F ∩ stems F).card := by
    refine card_bij (fun i _ => c (spine i)) ?_ ?_ ?_
    · intro i hi
      have m := (mem i).mp hi
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨cellOf (u.stem _ m),.inl (u.down m)⟩,u.stem _ m⟩
    · intro i hi j hj eq
      have same := u.inj ((mem i).mp hi) ((mem j).mp hj) eq
      simpa [spine] using congrArg List.length same
    intro x hx
    obtain ⟨i,m,e⟩ := u.cover hx
    exact ⟨i,(mem i).mpr m,e⟩
  have interval : A=range A.card := by
    refine eq_of_subset_of_card_le ?_ (by simp)
    intro i hi
    have sub : range (i+1) ⊆ A := fun j hj =>
      (mem j).mpr (spinePrefix24 u.cl (Nat.le_of_lt_succ (mem_range.mp hj)) ((mem i).mp hi))
    exact mem_range.mpr (by simpa using card_le_card sub)
  intro i
  rw [←mem,←size]
  exact Iff.trans (show i ∈ A ↔ i ∈ range A.card by rw [←interval]) mem_range

-- No ascending strip can enter the jaw from below. The north coordinate
-- stays zero all along the descending strip starting at the head.
theorem JawGuide24.noRight (u : JawGuide24 T F c) (i : ℕ) : spine i ++ [.R] ∉ T := by
  intro m
  have e := u.edge _ _ m
  rw [(spineData24 i).2] at e
  have step : nextStem F true (c (spine i++[.R])) (c (spine i)) := e
  have lt : north17 (c (spine i++[.R])) < north17 (c (spine i)) := (nextCoords17 u.built step).2
  have h : ∀ y, reach F false headCell y → north17 y=0 := by
    intro y p
    induction p with
    | refl => simp [north17,headCell]
    | @tail v w _ a ih => exact ((northEdges17 u.built).2 (v,w) a).trans ih
  rw [h _ (u.down (u.cl _ _ m))] at lt
  omega

def midLength24 : Word → ℕ
  | .M::w => midLength24 w + 1
  | _ => 0

theorem spineSplit24 (w : Word) : let i := midLength24 w
    w=spine i ∨ leftOf (spine i) w ∨ ∃ v, w=spine i ++ .R::v := by
  induction w with
  | nil => exact .inl rfl
  | cons s w ih =>
    cases s with
    | L => exact .inr (.inl ⟨w,rfl⟩)
    | R => exact .inr (.inr ⟨w,rfl⟩)
    | M =>
      simp only [midLength24,spine,List.replicate_succ,leftOf,List.cons_append,List.cons.injEq,
        true_and]
      exact ih

theorem spineUnique24 {w : Word} (e : w=spine i ∨ leftOf (spine i) w) :
    midLength24 w=i := by
  have a : midLength24 (spine i)=i := by
    clear e
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg Nat.succ ih
  have l (v : Word) : midLength24 (spine i ++ .L::v)=i := by
    clear e a
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg Nat.succ ih
  rcases e with rfl|⟨v,rfl⟩
  · exact a
  exact l v

theorem JawGuide24.line (u : JawGuide24 T F c) : alongJaw T F c := by
  refine ⟨u.top,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    have m := (u.indices i).mpr hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨cellOf (u.stem _ m),.inl (u.down m)⟩,u.stem _ m⟩
  · intro i hi j hj eq
    have same := u.inj ((u.indices i).mpr hi) ((u.indices j).mpr hj) eq
    simpa [spine] using congrArg List.length same
  · intro x hx
    obtain ⟨i,m,e⟩ := u.cover hx
    exact ⟨i,(u.indices i).mp m,e⟩
  · exact fun i hi => ⟨(u.indices i).mpr hi,spineData24 i⟩
  · exact fun i j lt m => u.ordered lt.le ((u.indices j).mpr m)
  intro w hw
  have choice : w=spine (midLength24 w) ∨ leftOf (spine (midLength24 w)) w := by
    rcases spineSplit24 w with e|e|⟨v,e⟩
    · exact .inl e
    · exact .inr e
    exact (u.noRight _ (u.cl _ v (by rw [List.append_assoc];exact e ▸ hw))).elim
  refine ⟨midLength24 w,⟨(u.indices _).mp ?_,choice⟩,fun j m => (spineUnique24 m.2).symm⟩
  rcases choice with e | ⟨v,e⟩
  · rwa [←e]
  exact u.cl _ (.L::v) (by rwa [←e])

theorem jaw24 (g : Audit.A8255.claim_17) : Audit.A8255.claim_24 := by
  intro F h
  refine ⟨?_,fun _ _ m => (jawGuide24 m).line⟩
  have head : headCell ∈ F.cells := by
    induction h with
    | one => simp [seed]
    | _ => exact mem_insert_of_mem (by assumption)
  have atTop : headCell ∈ desc F := by
    refine mem_sdiff.mpr ⟨head,noDst.mpr ?_⟩
    intro y a
    have := grow h a
    simp [ht,headCell] at this
  obtain ⟨x,_⟩ := (cones h head).stopAt false
  have pos : 1 ≤ sizeF F := by
    rw [←(prove_claim_5 F h).2]
    exact card_pos.mpr ⟨x,x.2⟩
  obtain ⟨f,bij,draw⟩ := g _ pos
  have target : (F,headCell) ∈ withStrip (sizeF F) := ⟨⟨h,rfl⟩,atTop⟩
  obtain ⟨T,m,eq⟩ := bij.surjOn target
  obtain ⟨c,u,_⟩ := draw T m
  rw [eq] at u
  exact ⟨T,c,u⟩


variable {T : Tree} {F : Fish} {c : Word → Cell} {i : ℕ} {p x y Q : Cell}

theorem earlier4 (h : Built F) (q : Q ∈ desc F)
    (toX : reach F false Q x) (fromP : reach F false p x) : reach F false Q p := by
  let R := fun i j => (i,j) ∈ bonds F false
  have back : Relator.RightUnique (Function.swap R) :=
    fun _ _ _ a b => (straight h false).back a b
  rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr fromP) (Relation.reflTransGen_swap.mpr toX) with e|e
  · exact Relation.reflTransGen_swap.mp e
  have eq := firstFree (mem_sdiff.mp q).2 (Relation.reflTransGen_swap.mp e)
  rw [eq]
  exact .refl

theorem jawAsc4 (h : Built F) (m : p ∈ F.cells) (a : reach F false headCell p) :
    p ∈ asc F := by
  have zero : north17 p=0 := by
    clear m
    induction a with
    | refl => simp [north17,headCell]
    | @tail v w _ e ih => exact ((northEdges17 h).2 (v,w) e).trans ih
  refine mem_sdiff.mpr ⟨m,noDst.mpr ?_⟩
  intro x e
  have up : north17 p=north17 x+1 := (northEdges17 h).1 (x,p) e
  omega

-- A cell strictly between two consecutive spine stems, or before the
-- first stem, belongs to the jaw and cannot itself be a stem.
theorem JawGuide24.between4 (u : JawGuide24 T F c) (q : headCell ∈ desc F)
    (hi : spine i ∈ T) (j : betweenCells F c false (spine i) p) :
    p ∈ jaw F ∧ p ∈ asc F ∧ p ∉ stems F := by
  obtain ⟨mem,walk,ne,prior⟩ := j
  have a := earlier4 u.built q (u.down hi) walk
  refine ⟨mem_filter.mpr ⟨mem,.inl a⟩,jawAsc4 u.built mem a,?_⟩
  intro stem
  cases i with
  | zero => exact ne (u.top.2.2 p stem a walk)
  | succ i =>
    rw [spineStep24] at hi prior walk ne
    obtain ⟨path,n⟩ := prior (by simp)
    simp at path n
    have edge := u.edge _ _ hi
    rw [(spineData24 i).2] at edge
    have step : nextStem F false (c (spine i)) (c (spine i++[.M])) := edge
    exact ne ((step.2.2.2.2 p stem path walk).resolve_left (Ne.symm n))

theorem noLower4 (h : Built F) (root : p ∈ asc F) (gap : p ∉ stems F)
    (first : firstBeyond F true p x) (s : nextStem F true y x) : False := by
  let R := fun i j => (i,j) ∈ bonds F true
  have back : Relator.RightUnique (Function.swap R) :=
    fun _ _ _ a b => (straight h true).back a b
  have ne : y ≠ p := fun e => gap (e ▸ s.1)
  rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr s.2.2.2.1)
      (Relation.reflTransGen_swap.mpr first.2.2.1) with e|e
  · have path := Relation.reflTransGen_swap.mp e
    exact s.2.2.1 ((first.2.2.2 y s.1 path s.2.2.2.1).resolve_left ne)
  exact ne (firstFree (mem_sdiff.mp root).2 (Relation.reflTransGen_swap.mp e))

-- Choose a shortest negative word. All proper prefixes have nonnegative
-- abscissa, so the last step is R from an abscissa-zero parent.
theorem firstNegative4 (cl : closed T) (bad : ¬noRight T) :
    ∃ a, a++[.R] ∈ T ∧ αx a=0 ∧ ∀ z : Word, z <+: a → 0 ≤ αx z := by
  unfold noRight at bad
  push Not at bad
  obtain ⟨w,m,lt⟩ := bad
  let A := T.filter (fun v => αx v < 0)
  have ne : A.Nonempty := ⟨w,mem_filter.mpr ⟨m,lt⟩⟩
  obtain ⟨b,hb,small⟩ := exists_min_image A List.length ne
  obtain ⟨h,neg⟩ := mem_filter.mp hb
  cases b using List.reverseRecOn with
  | nil => simp [αx] at neg
  | append_singleton a s =>
    have pref : ∀ z : Word, z <+: a → 0 ≤ αx z := by
      intro z hz
      by_contra! lo
      obtain ⟨r,eq⟩ := hz
      have inside : z ∈ T := cl z (r++[s]) (by rwa [←List.append_assoc,eq])
      have := small z (mem_filter.mpr ⟨inside,lo⟩)
      rw [←eq] at this
      simp at this
    have pos := pref a (List.prefix_refl _)
    have last : αx a + inc s < 0 := by simpa [αx] using neg
    cases s <;> simp only [inc] at last
    · omega
    · omega
    exact ⟨a,h,by omega,pref⟩

theorem left4 (g : Audit.A8255.claim_24) (ret : Audit.A8255.claim_19)
    {T : Tree} {F : Fish} {c : Word → Cell} (m : marked T F headCell c) : noRight T := by
  have u := jawGuide24 m
  have jawline := (g F u.built).2 T c m
  by_contra bad
  obtain ⟨a,h,zero,pref⟩ := firstNegative4 u.cl bad
  have ha := u.cl a [.R] h
  obtain ⟨i,⟨bound,atNode|left⟩,_⟩ := jawline.2.2.2.2 a ha
  · rw [atNode] at h
    exact u.noRight i h
  obtain ⟨hi,ax,lab⟩ := jawline.2.2.1 i bound
  have north : spine i ++ [.L] ∈ T := by
    obtain ⟨w,eq⟩ := left
    exact u.cl _ w (by rw [List.append_assoc];exact eq ▸ ha)
  have up : label .E (spine i ++ [.L])=.N := by
    change List.foldl jump Dir.E (spine i ++ [.L]) = .N
    rw [List.foldl_append]
    change jump (label .E (spine i)) .L = .N
    rw [lab]
    rfl
  have returns : returnsTo (spine i) a :=
    ⟨left,zero.trans ax.symm,fun z path => ax.le.trans (pref z path.2)⟩
  obtain ⟨west,p,between,first⟩ :=
    (ret T F headCell c m _ hi _ north lab up).1 a ha returns
  obtain ⟨_,root,gap⟩ := u.between4 m.2.2.2.1 hi between
  have edge := u.edge _ _ h
  rw [west] at edge
  exact noLower4 u.built root gap first (y:=c (a++[Slot.R])) edge


variable {T : Tree} {F : Fish} {c : Word → Cell} {R S x : Cell} {w : Word}

theorem jawReach4 (h : Built F) (r : R ∈ jaw F) : reach F false headCell R := by
  rcases (mem_filter.mp r).2 with e|e
  · exact e
  have eq : R=headCell := by
    by_contra ne
    have := climbs h e ne
    simp [ht,headCell] at this
  rw [eq]
  exact .refl

theorem jawRoot4 (h : Built F) (r : R ∈ jaw F) : R ∈ asc F :=
  jawAsc4 h (mem_filter.mp r).1 (jawReach4 h r)

theorem jawRootUnique4 (h : Built F) (r : R ∈ jaw F) (s : S ∈ jaw F)
    (a : reach F true R x) (b : reach F true S x) : R=S := by
  let rel := fun i j => (i,j) ∈ bonds F true
  have back : Relator.RightUnique (Function.swap rel) :=
    fun _ _ _ u v => (straight h true).back u v
  rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr a) (Relation.reflTransGen_swap.mpr b) with p|p
  · exact (firstFree (mem_sdiff.mp (jawRoot4 h r)).2 (Relation.reflTransGen_swap.mp p)).symm
  exact firstFree (mem_sdiff.mp (jawRoot4 h s)).2 (Relation.reflTransGen_swap.mp p)

-- Choose the first spine stem at or after R. If R is not itself a stem,
-- it is strictly after the previous spine stem whenever that parent exists.
theorem JawGuide24.cross4 (u : JawGuide24 T F c) (r : R ∈ jaw F) (no : R ∉ stems F) :
    ∃ i, spine i ∈ T ∧ R ∈ crossing F c (spine i) := by
  have cell := (mem_filter.mp r).1
  have head := jawReach4 u.built r
  obtain ⟨z,hz⟩ := (cones u.built cell).stopAt false
  have j : z.val ∈ jaw F := mem_filter.mpr ⟨cellOf z.2,.inl (head.trans hz)⟩
  obtain ⟨i,hi,e⟩ := u.cover (mem_inter.mpr ⟨j,z.2⟩)
  let A := {n | spine n ∈ T ∧ reach F false R (c (spine n))}
  have n : A.Nonempty := ⟨i,hi,by rw [e];exact hz⟩
  have lowest : IsLeast A (sInf A) := ⟨Nat.sInf_mem n,fun _ a => Nat.sInf_le a⟩
  suffices ∀ k, IsLeast A k → spine k ∈ T ∧ R ∈ crossing F c (spine k) from
    ⟨_,this _ lowest⟩
  intro k a
  obtain ⟨hk,path⟩ := a.1
  have neq : R ≠ c (spine k) := fun t => no (t.symm ▸ u.stem _ hk)
  refine ⟨hk,jawRoot4 u.built r,R,⟨cell,path,neq,?_⟩,.refl⟩
  intro pos
  cases k with
  | zero => exact (pos rfl).elim
  | succ k =>
    have prev := spinePrefix24 u.cl (Nat.le_succ k) hk
    have adjacent : reach F false (c (spine k)) R := by
      rcases Relation.ReflTransGen.total_of_right_unique (r:=fun x y => (x,y) ∈ bonds F false)
          (fun _ _ _ b d => (straight u.built false).out b d) (u.down prev) head with p|p
      · exact p
      exact (Nat.not_succ_le_self k (a.2 (show k ∈ A from ⟨prev,p⟩))).elim
    rw [spineStep24]
    have ne : c (spine k) ≠ R := fun t => no (t ▸ u.stem _ prev)
    simpa using And.intro adjacent ne

theorem jawToAxis4 (cx : Audit.A8255.claim_20) (cw : Audit.A8255.claim_23)
    (m : marked T F headCell c) (r : R ∈ jaw F) :
    ∃ w ∈ onAxis T, stripMarker T F c true R w := by
  have u := jawGuide24 m
  by_cases stem : R ∈ stems F
  · obtain ⟨i,hi,eq⟩ := u.cover (mem_inter.mpr ⟨r,stem⟩)
    obtain ⟨ax,lab⟩ := spineData24 i
    exact ⟨_,mem_filter.mpr ⟨hi,ax⟩,hi,u.stem _ hi,by rw [eq];exact .refl,
      show horiz _ from .inl lab⟩
  obtain ⟨i,hi,cross⟩ := u.cross4 r stem
  obtain ⟨ax,lab⟩ := spineData24 i
  obtain ⟨w,hw,_⟩ := (cx _ _ _ _ m _ hi lab R cross).1
  have zero := (cw _ _ _ _ m _ hi lab R cross w hw).1.trans ax
  exact ⟨w,mem_filter.mpr ⟨hw.1,zero⟩,hw.1,hw.2.1,hw.2.2.2,
    show horiz _ from .inr hw.2.2.1⟩

theorem axisToJaw4 (g : Audit.A8255.claim_24) (ret : Audit.A8255.claim_19)
    (m : marked T F headCell c) (hw : w ∈ onAxis T) :
    ∃ R ∈ jaw F, stripMarker T F c true R w := by
  obtain ⟨h,zero⟩ := mem_filter.mp hw
  have u := jawGuide24 m
  have line := (g F u.built).2 T c m
  obtain ⟨i,⟨bound,choice⟩,_⟩ := line.2.2.2.2 w h
  obtain ⟨hi,ax,lab⟩ := line.2.2.1 i bound
  rcases choice with rfl|left
  · have r := mem_inter.mp (line.2.1.mapsTo bound)
    exact ⟨_,r.1,hi,r.2,.refl,show horiz _ from .inl lab⟩
  have north : spine i ++ [.L] ∈ T := by
    obtain ⟨v,e⟩ := left
    exact u.cl _ v (by rw [List.append_assoc];exact e ▸ h)
  have up : label .E (spine i ++ [.L])=.N := by
    change List.foldl jump Dir.E (spine i ++ [.L]) = .N
    rw [List.foldl_append]
    change jump (label .E (spine i)) .L = .N
    rw [lab]
    rfl
  have back : returnsTo (spine i) w := by
    refine ⟨left,zero.trans ax.symm,?_⟩
    intro z path
    obtain ⟨v,e⟩ := path.2
    exact ax.le.trans (left4 g ret m z (u.cl _ v (by rwa [e])))
  obtain ⟨west,R,between,first⟩ :=
    (ret T F headCell c m _ hi _ north lab up).1 w h back
  exact ⟨R,(u.between4 m.2.2.2.1 hi between).1,h,first.1,first.2.2.1,
    show horiz _ from .inr west⟩

-- A common marker forces a common strip root. Conversely the unique marker
-- of the strip found by axisToJaw4 must be the given axis node.
theorem jawAxis4 (g : Audit.A8255.claim_24) (ret : Audit.A8255.claim_19)
    (mk : Audit.A8255.claim_18) (cx : Audit.A8255.claim_20) (cw : Audit.A8255.claim_23)
    {T : Tree} {F : Fish} {c : Word → Cell} (m : marked T F headCell c) :
    (jaw F).card=(onAxis T).card := by
  have h : Built F := m.2.2.1.1
  choose f hf using (fun R (r : R ∈ jaw F) => jawToAxis4 cx cw m r)
  refine card_bij f (fun R r => (hf R r).1) ?_ ?_
  · intro R r S s eq
    have a := (hf R r).2.2.2.1
    rw [eq] at a
    exact jawRootUnique4 h r s a (hf S s).2.2.2.1
  intro w hw
  obtain ⟨R,r,mark⟩ := axisToJaw4 g ret m hw
  have uniq := (mk _ _ _ _ m).2.1 R (jawRoot4 h r)
  exact ⟨R,r,uniq.unique (hf R r).2 mark⟩


-- Reflection swaps the two moves and complements every bit of every path name.
theorem reflectInvol1 (x : Cell) : reflect (reflect x) = x := by
  simp [reflect,image_image,Function.comp_def,List.map_map]

theorem reflectInj1 : Function.Injective reflect :=
  Function.LeftInverse.injective reflectInvol1

theorem memReflect1 {x : Cell} {s : Finset Cell} : reflect x ∈ s.image reflect ↔ x ∈ s := by
  simp [reflectInj1.eq_iff]

theorem memReflected1 {x y : Cell} {s : Bonds} :
    (reflect x,reflect y) ∈ reflected s ↔ (x,y) ∈ s := by
  simp [reflected,Prod.exists,reflectInj1.eq_iff]

theorem srcReflected1 (s : Bonds) : src (reflected s) = (src s).image reflect := by
  simp [src,reflected,image_image,Function.comp_def]

theorem mirrorInvol1 (F : Fish) : mirror (mirror F) = F := by
  have pair (p : Cell × Cell) :
      Prod.map reflect reflect (Prod.map reflect reflect p) = p := by
    cases p; simp [reflectInvol1]
  simp [mirror,reflected,image_image,Function.comp_def,reflectInvol1,pair]

theorem reflectPush1 (x : Cell) (b : Bool) :
    reflect (pushName b x) = pushName (!b) (reflect x) := by
  simp [reflect,pushName,image_image,Function.comp_def]

theorem reflectJoin1 (u v : Cell) :
    reflect (joinName u v) = joinName (reflect v) (reflect u) := by
  have un (x y : Cell) : reflect (x ∪ y) = reflect x ∪ reflect y := image_union _ _
  rw [joinName,un,reflectPush1,reflectPush1,union_comm]
  rfl

theorem mirrorBuilt1 {F : Fish} (h : Built F) : Built (mirror F) := by
  induction h with
  | one => simpa [seed,mirror,headCell,reflect,reflected] using Built.one
  | @N f x _ hx free fresh ih =>
    have eq : mirror (upper f x) = lower (mirror f) (reflect x) := by
      simp [mirror,upper,lower,reflected,reflectPush1]
    rw [eq]
    apply Built.E ih (memReflect1.mpr hx)
    · simpa only [mirror,srcReflected1,memReflect1] using free
    simpa [mirror,reflectPush1] using (mt memReflect1.mp fresh)
  | @E f x _ hx free fresh ih =>
    have eq : mirror (lower f x) = upper (mirror f) (reflect x) := by
      simp [mirror,upper,lower,reflected,reflectPush1]
    rw [eq]
    apply Built.N ih (memReflect1.mpr hx)
    · simpa only [mirror,srcReflected1,memReflect1] using free
    simpa [mirror,reflectPush1] using (mt memReflect1.mp fresh)
  | @NE f c u v _ hc hu hv cu cv fu fv unfilled fresh ih =>
    have eq : mirror (glue f c u v) = glue (mirror f) (reflect c) (reflect v) (reflect u) := by
      simp [mirror,glue,reflected,reflectJoin1]
    rw [eq]
    refine Built.NE ih (memReflect1.mpr hc) (memReflect1.mpr hv) (memReflect1.mpr hu)
      (memReflected1.mpr cv) (memReflected1.mpr cu) ?_ ?_ (mt memReflect1.mp unfilled) ?_
    · simpa only [mirror,srcReflected1,memReflect1] using fv
    · simpa only [mirror,srcReflected1,memReflect1] using fu
    simpa only [mirror,reflectJoin1] using (mt memReflect1.mp fresh)

private theorem reflectDiff1 (s t : Finset Cell) :
    s.image reflect \ t.image reflect = (s \ t).image reflect := by
  ext x
  rw [← reflectInvol1 x,mem_sdiff,memReflect1,memReflect1,memReflect1,mem_sdiff]

theorem mirrorStems1 (F : Fish) : stems (mirror F) = (stems F).image reflect :=
  reflectDiff1 F.cells F.filled

theorem memMirrorStem1 {F : Fish} {x : Cell} :
    reflect x ∈ stems (mirror F) ↔ x ∈ stems F := by
  rw [mirrorStems1,memReflect1]

theorem mirrorSize1 (F : Fish) : sizeF (mirror F) = sizeF F := by
  simp only [sizeF,mirror,srcReflected1,reflectDiff1,card_image_of_injective _ reflectInj1]
  rw [add_comm]

theorem mirrorRoot3 {F : Fish} {x : Cell} {b : Bool} (h : x ∈ roots F b) :
    reflect x ∈ roots (mirror F) (!b) := by
  have swapped : bonds (mirror F) (!b) = reflected (bonds F b) := by cases b <;> rfl
  have ends (s : Bonds) : dst (reflected s) = (dst s).image reflect := by
    simp [dst,reflected,image_image,Function.comp_def]
  rw [roots,mem_sdiff,swapped,ends]
  exact ⟨memReflect1.mpr (mem_sdiff.mp h).1,mt memReflect1.mp (mem_sdiff.mp h).2⟩

theorem treePair3 (th : Audit.A8255.claim_2) : Audit.A8255.claim_3 := by
  intro n hn
  obtain ⟨f,bij,_⟩ := th n hn
  let tree : ↥(withStrip n) ≃ ↥(trees n) := (Set.BijOn.equiv f bij).symm
  let D := fun F : ↥(fishOf n) => ↥(desc F.val)
  let A := fun F : ↥(fishOf n) => ↥(asc F.val)
  -- Number both kinds of strip together, separately for each fish.
  have count (F : ↥(fishOf n)) : Fintype.card (D F ⊕ A F) = n+1 := by
    rw [Fintype.card_sum]
    change Fintype.card ↥(desc F.val) + Fintype.card ↥(asc F.val) = n+1
    rw [Fintype.card_coe,Fintype.card_coe]
    have size : (desc F.val).card + (asc F.val).card - 1 = n := by
      rw [desc,asc,stripCount F.property.1 false,stripCount F.property.1 true,add_comm]
      exact F.property.2
    omega
  let number : (Σ F, D F ⊕ A F) ≃ (↥(fishOf n) × Fin (n+1)) :=
    Equiv.sigmaEquivProdOfEquiv fun F => Fintype.equivFinOfCardEq (count F)
  let down : (Σ F, D F) ≃ ↥(withStrip n) :=
    ⟨fun p => ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩,
     fun p => ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩⟩,
     by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,
     by rintro ⟨⟨_,_⟩,_⟩; rfl⟩
  -- Reflect the ascending strips. The tag is retained even on symmetric fish.
  let upSet := {p : Fish × Cell | p.1 ∈ fishOf n ∧ p.2 ∈ asc p.1}
  let up : (Σ F, A F) ≃ ↥upSet :=
    ⟨fun p => ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩,
     fun p => ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩⟩,
     by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,
     by rintro ⟨⟨_,_⟩,_⟩; rfl⟩
  have flipF {F : Fish} (h : F ∈ fishOf n) : mirror F ∈ fishOf n :=
    ⟨mirrorBuilt1 h.1,(mirrorSize1 _).trans h.2⟩
  have flipTwice (p : Fish × Cell) : flipPoint (flipPoint p) = p := by
    simp [flipPoint,mirrorInvol1,reflectInvol1]
  let turn : ↥upSet ≃ ↥(withStrip n) :=
    ⟨fun p => ⟨flipPoint p.val,flipF p.property.1,mirrorRoot3 (b:=true) p.property.2⟩,
     fun p => ⟨flipPoint p.val,flipF p.property.1,mirrorRoot3 (b:=false) p.property.2⟩,
     fun p => Subtype.ext (flipTwice _),fun p => Subtype.ext (flipTwice _)⟩
  let tag : (↥(trees n) ⊕ ↥(trees n)) ≃ (↥(trees n) × Bool) :=
    ⟨Sum.elim (fun T => (T,false)) (fun T => (T,true)),
     fun p => bif p.2 then .inr p.1 else .inl p.1,
     by rintro (T|T) <;> rfl,by rintro ⟨T,_|_⟩ <;> rfl⟩
  let pair : (↥(fishOf n) × Fin (n+1)) ≃ (↥(trees n) × Fin 2) :=
    number.symm.trans ((Equiv.sigmaSumDistrib D A).trans
      ((Equiv.sumCongr (down.trans tree) ((up.trans turn).trans tree)).trans
        (tag.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm))))
  refine ⟨⟨pair⟩,?_⟩
  have eq := Nat.card_congr pair
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin] at eq
  rwa [mul_comm (n+1),mul_comm 2]

theorem markedMap2 : Audit.A8255.claim_2 := by
  intro n hn
  obtain ⟨f,bij,ok⟩ := bridge17 rigid17 n hn
  refine ⟨f,bij,?_⟩
  intro T h
  obtain ⟨c,m,_⟩ := ok T h
  exact (allMarkers23 _ _ _ _ m).2.2


open Audit.A8255 Finset PowerSeries Filter
open scoped Classical


-- The floor is at height zero. A tree admitted at height h has
-- h + abscissa strictly positive at every node. In particular the
-- series for left ternary trees is the one at height one.
variable {n m h : ℕ} {T U : Tree} {u v : Word} {i : Slot}

theorem trailBound28 (c : closed T) (hu : u ∈ T) : u.length < T.card := by
  suffices (range (u.length+1)).card ≤ T.card by simpa using this
  apply card_le_card_of_injOn (fun j => u.take j)
  · intro j _
    exact c (u.take j) (u.drop j) (by simpa using hu)
  intro i hi j hj e
  have ai := Nat.le_of_lt_succ (mem_range.mp hi)
  have aj := Nat.le_of_lt_succ (mem_range.mp hj)
  simpa [List.length_take, min_eq_left ai,min_eq_left aj] using congrArg List.length e

theorem alphaBound28 (u : Word) : -(u.length:ℤ) ≤ αx u := by
  induction u with
  | nil => simp [αx]
  | cons i u ih =>
    change -(u.length:ℤ) ≤ (List.map inc u).sum at ih
    cases i <;> simp [αx,inc] <;> omega

noncomputable def forest28 (n : ℕ) : Finset Tree := by
  letI : Fintype Slot := ⟨{.L,.M,.R},by intro x; cases x <;> simp⟩
  exact (List.finite_length_lt Slot n).toFinset.powerset.filter (fun T => T ∈ trees n)

theorem inForest28 : T ∈ forest28 n ↔ T ∈ trees n := by
  unfold forest28
  rw [mem_filter,and_iff_right_iff_imp]
  intro ht
  apply mem_powerset.mpr
  intro u hu
  rw [Set.Finite.mem_toFinset]
  change u.length < n
  rw [← ht.2]
  exact trailBound28 ht.1 hu

def high28 (h : ℕ) (T : Tree) := ∀ w ∈ T, 0 < (h:ℤ) + αx w
noncomputable def row28 (h n : ℕ) := (forest28 n).filter (high28 h)
theorem inRow28 : T ∈ row28 h n ↔ T ∈ trees n ∧ high28 h T := by
  rw [row28,mem_filter,inForest28]

theorem root28 (c : closed T) (k : 0 < T.card) : [] ∈ T := by
  obtain ⟨x,hx⟩ := card_pos.mp k
  exact c [] x hx

theorem emptyRow28 (h : ℕ) : row28 h 0 = {∅} := by
  ext T
  simp [inRow28,trees,closed,high28]
  aesop

theorem wall28 (n : ℕ) : row28 0 (n+1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T j
  obtain ⟨⟨ct,sz⟩,hi⟩ := inRow28.mp j
  have := hi [] (root28 ct (by omega))
  simp [αx] at this

theorem leftRow28 (n : ℕ) : (↑(row28 1 n) : Set Tree) = leftTrees n := by
  ext T
  change T ∈ row28 1 n ↔ T ∈ trees n ∧ noRight T
  rw [inRow28]
  apply and_congr_right
  intro _
  unfold high28 noRight
  simp only [Nat.cast_one]
  exact forall_congr' fun _ => forall_congr' fun _ => by omega

theorem stableRow28 (k : n ≤ h) : row28 h n = forest28 n := by
  ext T
  rw [inRow28,inForest28,and_iff_left_iff_imp]
  intro ht u hu
  have := trailBound28 ht.1 hu
  have := ht.2
  have := alphaBound28 u
  omega


-- Split just below the root. Tuples are in the order right, middle, left.
abbrev Three28 := Tree × Tree × Tree
def node28 (p : Three28) : Tree :=
  insert [] (p.1.image (List.cons .R) ∪
    (p.2.1.image (List.cons .M) ∪ p.2.2.image (List.cons .L)))
def child28 (p : Three28) : Slot → Tree
  | .R => p.1
  | .M => p.2.1
  | .L => p.2.2

theorem childMem28 (p : Three28) : i::u ∈ node28 p ↔ u ∈ child28 p i := by
  cases i <;> simp [node28,child28]

theorem inSub28 : u ∈ subT T i ↔ i::u ∈ T := by
  rw [subT,mem_image]
  constructor
  · rintro ⟨w,m,rfl⟩
    obtain ⟨h,k⟩ := mem_filter.mp m
    cases w with
    | nil => simp at k
    | cons j v =>
      simp at k
      subst i
      exact h
  exact fun j => ⟨_,mem_filter.mpr ⟨j,rfl⟩,rfl⟩

theorem rebuild28 (m : [] ∈ T) :
    node28 (subT T .R,subT T .M,subT T .L) = T := by
  ext w
  cases w with
  | nil => simp [node28,m]
  | cons i u => cases i <;> simp [childMem28,child28,inSub28]

theorem nodeInj28 : Function.Injective node28 := by
  have atChild (p : Three28) (i : Slot) : subT (node28 p) i = child28 p i := by
    ext w; rw [inSub28,childMem28]
  intro p t e
  have r (i : Slot) : child28 p i = child28 t i := by
    rw [← atChild,← atChild,e]
  exact Prod.ext (r .R) (Prod.ext (r .M) (r .L))

theorem sumNode28 (p : Three28) (f : Word → ℚ) :
    ∑ w ∈ node28 p, f w =
       f [] + ((∑ w ∈ p.1, f (.R::w)) +
         ((∑ w ∈ p.2.1, f (.M::w)) + ∑ w ∈ p.2.2, f (.L::w))) := by
  have dis (A B : Tree) (a b : Slot) (ne : a ≠ b) :
      Disjoint (A.image (List.cons a)) (B.image (List.cons b)) := by
    rw [disjoint_left]
    intro w x y
    obtain ⟨u,_,rfl⟩ := mem_image.mp x
    obtain ⟨v,_,h⟩ := mem_image.mp y
    exact ne (List.cons.inj h).1.symm
  have inj (a : Slot) : Function.Injective (List.cons (α:=Slot) a) :=
    fun _ _ t => (List.cons.inj t).2
  unfold node28
  rw [sum_insert (by simp),sum_union (disjoint_union_right.mpr
    ⟨dis _ _ _ _ (by decide),dis _ _ _ _ (by decide)⟩),sum_union (dis _ _ _ _ (by decide)),
    sum_image (inj _).injOn,sum_image (inj _).injOn,sum_image (inj _).injOn]

theorem nodeCard28 (p : Three28) : (node28 p).card = 1 + (p.1.card+(p.2.1.card+p.2.2.card)) := by
  have h := sumNode28 p (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

def qualified28 (h : ℕ) (T : Tree) := closed T ∧ high28 h T

theorem childQual28 (p : Three28) :
    qualified28 (h+1) (node28 p) ↔
      qualified28 h p.1 ∧ qualified28 (h+1) p.2.1 ∧ qualified28 (h+2) p.2.2 := by
  have dec : qualified28 (h+1) (node28 p) ↔
      ∀ i : Slot, ∀ u ∈ child28 p i,
        (∀ v w, u=v++w → v ∈ child28 p i) ∧ 0 < (h+1:ℕ) + αx (i::u) := by
    constructor
    · rintro ⟨c,b⟩ i u t
      have j := (childMem28 p).mpr t
      refine ⟨?_,b _ j⟩
      rintro v w rfl
      exact (childMem28 p).mp (c (i::v) w j)
    intro z
    constructor
    · intro v w j
      cases v with
      | nil => simp [node28]
      | cons i v =>
        exact (childMem28 p).mpr ((z i _ ((childMem28 p).mp j)).1 v w rfl)
    intro u j
    cases u with
    | nil => simp [αx]
    | cons i v => exact (z i _ ((childMem28 p).mp j)).2
  rw [dec]
  have step (a : ℕ) (j : Slot) (eq : (h:ℤ)+1+inc j = a) (W : Tree) :
      (∀ u ∈ W, (∀ v w, u=v++w → v ∈ W) ∧ 0 < (h+1:ℕ) + αx (j::u)) ↔ qualified28 a W := by
    have same (v : Word) : (h+1:ℕ) + αx (j::v) = (a:ℤ) + αx v := by
      simp only [αx,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      omega
    simp only [same]
    constructor
    · intro q
      exact ⟨fun u v k => (q _ k).1 u v rfl,fun u k => (q _ k).2⟩
    rintro ⟨c,b⟩ u m
    exact ⟨fun v w d => c v w (d ▸ m),b u m⟩
  have R := step h .R (by simp [inc]) p.1
  have M := step (h+1) .M (by simp [inc]) p.2.1
  have L := step (h+2) .L (by simp [inc]; omega) p.2.2
  exact ⟨fun o => ⟨R.mp (o .R),M.mp (o .M),L.mp (o .L)⟩,fun t i =>
    by cases i; exact L.mpr t.2.2; exact M.mpr t.2.1; exact R.mpr t.1⟩


-- Sum weights over ordered pairs, indexed by total size.
noncomputable def cut28 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (n : ℕ) : Finset (A × B) :=
  (antidiagonal n).biUnion (fun k => a k.1 ×ˢ b k.2)
def exactSize28 {A : Type} (a : ℕ → Finset A) := ∀ i j : ℕ, ∀ u, u ∈ a i → u ∈ a j → i=j
theorem exactRow28 (h : ℕ) : exactSize28 (row28 h) := by
  intro i j u x y
  exact (inRow28.mp x).1.2.symm.trans (inRow28.mp y).1.2

noncomputable def gen28 {A : Type} (a : ℕ → Finset A) (f : A → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ t ∈ a n, f t

theorem genPair28 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (ok : exactSize28 a) (f : A → ℚ) (g : B → ℚ) :
    gen28 (cut28 a b) (fun t => f t.1 * g t.2) = gen28 a f * gen28 b g := by
  apply PowerSeries.ext
  intro n
  have dis : (↑(antidiagonal n) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun k => a k.1 ×ˢ b k.2) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    have t := ok _ _ _ (mem_product.mp hx).1 (mem_product.mp hy).1
    have p := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    have q := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    exact ne (Prod.ext t (by omega))
  simp only [gen28,cut28,coeff_mul,coeff_mk,sum_biUnion dis,sum_product]
  exact sum_congr rfl (fun i _ => by rw [sum_mul]; simp only [mul_sum])

theorem inCut28 {A B : Type} {a : ℕ → Finset A} {b : ℕ → Finset B} {p : A × B} :
    p ∈ cut28 a b n ↔ ∃ i j : ℕ, i+j=n ∧ p.1 ∈ a i ∧ p.2 ∈ b j := by
  simp [cut28,mem_biUnion,Prod.exists,Finset.HasAntidiagonal.mem_antidiagonal]

noncomputable def triple28 (h : ℕ) :=
  cut28 (row28 h) (cut28 (row28 (h+1)) (row28 (h+2)))

theorem tripleGen28 (h : ℕ) (f g k : Tree → ℚ) :
    gen28 (triple28 h) (fun p => f p.1 * (g p.2.1 * k p.2.2)) =
      gen28 (row28 h) f * (gen28 (row28 (h+1)) g * gen28 (row28 (h+2)) k) := by
  rw [← genPair28 _ _ (exactRow28 (h+1)),← genPair28 _ _ (exactRow28 h)]
  rfl

theorem nodeMem28 (p : Three28) :
    node28 p ∈ row28 (h+1) (n+1) ↔ p ∈ triple28 h n := by
  rw [triple28,inCut28,inRow28]
  constructor
  · rintro ⟨⟨cl,sz⟩,hi⟩
    rw [nodeCard28] at sz
    obtain ⟨⟨cr,hr⟩,⟨cm,hm⟩,⟨cl,hl⟩⟩ := (childQual28 p).mp ⟨cl,hi⟩
    exact ⟨p.1.card,p.2.1.card+p.2.2.card,by omega,inRow28.mpr ⟨⟨cr,rfl⟩,hr⟩,
      inCut28.mpr ⟨_,_,rfl,inRow28.mpr ⟨⟨cm,rfl⟩,hm⟩,inRow28.mpr ⟨⟨cl,rfl⟩,hl⟩⟩⟩
  rintro ⟨i,j,e,w,y⟩
  obtain ⟨k,l,eq,t,u⟩ := inCut28.mp y
  obtain ⟨⟨cr,sr⟩,hr⟩ := inRow28.mp w
  obtain ⟨⟨cm,sm⟩,hm⟩ := inRow28.mp t
  obtain ⟨⟨cl,sl⟩,hl⟩ := inRow28.mp u
  obtain ⟨c,h⟩ := (childQual28 p).mpr ⟨⟨cr,hr⟩,⟨cm,hm⟩,⟨cl,hl⟩⟩
  exact ⟨⟨c,by rw [nodeCard28]; omega⟩,h⟩

theorem rowSucc28 (h n : ℕ) : row28 (h+1) (n+1) = (triple28 h n).image node28 := by
  ext T
  rw [mem_image]
  constructor
  · intro t
    obtain ⟨⟨c,s⟩,_⟩ := inRow28.mp t
    have b := rebuild28 (root28 c (by omega))
    exact ⟨_,(nodeMem28 _).mp (by rw [b]; exact t),b⟩
  rintro ⟨p,g,rfl⟩
  exact (nodeMem28 _).mpr g


-- Weights +1 and -1 on even and odd abscissas. Both outer child
-- subtrees reverse signs. Middle edges keep the weight unchanged.
def weight28 (w : Word) : ℚ := if αx w % 2 = 0 then 1 else -1
def balance28 (T : Tree) := ∑ w ∈ T, weight28 w

theorem balanceNode28 (p : Three28) :
    balance28 (node28 p) = 1 - balance28 p.1 + balance28 p.2.1 - balance28 p.2.2 := by
  have outer (d : Slot) (nd : d ≠ .M) (w : Word) :
      weight28 (d::w) = -weight28 w := by
    have h : αx (d::w) = inc d + αx w := by simp [αx]
    have ne : inc d = 1 ∨ inc d = -1 := by cases d <;> simp_all [inc]
    unfold weight28
    split_ifs <;> first | omega | norm_num
  have middle (w : Word) : weight28 (.M::w) = weight28 w := by simp [weight28,αx,inc]
  have root : weight28 [] = 1 := by simp [weight28,αx]
  unfold balance28
  rw [sumNode28]
  simp only [root,outer .L (by decide),outer .R (by decide),middle,sum_neg_distrib]
  ring

noncomputable def mass28 (h : ℕ) := gen28 (row28 h) (fun _ => 1)
noncomputable def delta28 (h : ℕ) := gen28 (row28 h) balance28
noncomputable def allMass28 := gen28 forest28 (fun _ => 1)
noncomputable def allDelta28 := gen28 forest28 balance28

theorem rowSeries28 (h : ℕ) (f : Tree → ℚ) :
    gen28 (row28 (h+1)) f = PowerSeries.C (f ∅) + X * gen28 (triple28 h) (fun p => f (node28 p)) := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp [gen28,emptyRow28]
  simp only [gen28,map_add,coeff_C,coeff_succ_X_mul,coeff_mk,rowSucc28,
    sum_image nodeInj28.injOn,Nat.succ_ne_zero,ite_false,zero_add]

theorem wallSeries28 : mass28 0 = 1 ∧ delta28 0 = 0 := by
  constructor <;> apply PowerSeries.ext <;> rintro (_|n) <;>
    simp [mass28,delta28,gen28,emptyRow28,wall28,balance28]

theorem massRec28 (h : ℕ) :
    mass28 (h+1) = 1 + X * (mass28 h * (mass28 (h+1) * mass28 (h+2))) := by
  unfold mass28
  rw [← tripleGen28,rowSeries28]
  simp

theorem deltaRec28 (h : ℕ) :
    delta28 (h+1) = X * (mass28 h * (mass28 (h+1) * mass28 (h+2))
      - delta28 h * (mass28 (h+1) * mass28 (h+2))
      + mass28 h * (delta28 (h+1) * mass28 (h+2))
      - mass28 h * (mass28 (h+1) * delta28 (h+2))) := by
  unfold mass28 delta28
  rw [← tripleGen28,← tripleGen28,← tripleGen28,← tripleGen28,rowSeries28]
  have e : balance28 ∅ = 0 := by simp [balance28]
  rw [e,map_zero,zero_add]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [gen28,map_sub,map_add,coeff_mk,balanceNode28,
    sum_sub_distrib,sum_add_distrib,one_mul,mul_one]


-- Coefficient agreement through degree n can be checked at any
-- height at least n. No analytic convergence hypothesis is needed.
def same28 (n : ℕ) (f g : PowerSeries ℚ) := ∀ i ≤ n, coeff i f = coeff i g

variable {p q t s : PowerSeries ℚ}
theorem keep28 (n : ℕ) (p : PowerSeries ℚ) : same28 n p p := fun _ _ => rfl
theorem same28.add (h : same28 n p q) (k : same28 n t s) : same28 n (p+t) (q+s) := by
  intro i j
  rw [map_add,map_add,h i j,k i j]
theorem same28.sub (h : same28 n p q) (k : same28 n t s) : same28 n (p-t) (q-s) := by
  intro i j
  rw [map_sub,map_sub,h i j,k i j]
theorem same28.mul (h : same28 n p q) (k : same28 n t s) : same28 n (p*t) (q*s) := by
  intro i j
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro r hr
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
  rw [h r.1 (by omega),k r.2 (by omega)]

theorem massSame28 (d : n ≤ h) : same28 n (mass28 h) allMass28 := by
  intro i j
  simp only [mass28,gen28,allMass28,coeff_mk,stableRow28 (j.trans d)]

theorem deltaSame28 (d : n ≤ h) : same28 n (delta28 h) allDelta28 := by
  intro i j
  simp only [delta28,gen28,allDelta28,coeff_mk,stableRow28 (j.trans d)]

theorem forestRec28 :
    allMass28 = 1 + X * (allMass28 * (allMass28 * allMass28)) := by
  apply PowerSeries.ext
  intro n
  have a := massSame28 (le_refl n)
  have b := massSame28 (show n ≤ n+1 by omega)
  have c := massSame28 (show n ≤ n+2 by omega)
  rw [← b n le_rfl,massRec28 n]
  exact ((keep28 n 1).add ((keep28 n X).mul (a.mul (b.mul c)))) n le_rfl

-- The first expression is invariant under a shift in height. The
-- analogous signed first variation changes sign at each shift.
noncomputable def first28 (a b c : PowerSeries ℚ) := b + a - (a-1)*c
noncomputable def second28 (a b c i j k : PowerSeries ℚ) :=
  j-b-i+a-(a-1-i)*c+(a-1)*k

noncomputable def invariant28 (h : ℕ) :=
  first28 (mass28 h) (mass28 (h+1)) (mass28 (h+2))
noncomputable def alternating28 (h : ℕ) :=
  second28 (mass28 h) (mass28 (h+1)) (mass28 (h+2))
    (delta28 h) (delta28 (h+1)) (delta28 (h+2))

theorem fixed28 (h : ℕ) : invariant28 0 = invariant28 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [ih]
    unfold invariant28 first28
    linear_combination mass28 (h+3) * massRec28 h - mass28 h * massRec28 (h+1)

theorem shift28 (h : ℕ) : alternating28 h + alternating28 (h+1) = 0 := by
  unfold alternating28 second28
  linear_combination (delta28 h-mass28 h) * massRec28 (h+1) +
    mass28 h * deltaRec28 (h+1) + (delta28 (h+3)-mass28 (h+3)) * massRec28 h +
    mass28 (h+3) * deltaRec28 h

theorem sameSecond28 (nh : n ≤ h) :
    same28 n (alternating28 h)
      (second28 allMass28 allMass28 allMass28 allDelta28 allDelta28 allDelta28) := by
  have a := massSame28 nh
  have b := massSame28 (show n ≤ h+1 by omega)
  have c := massSame28 (show n ≤ h+2 by omega)
  have i := deltaSame28 nh
  have j := deltaSame28 (show n ≤ h+1 by omega)
  have k := deltaSame28 (show n ≤ h+2 by omega)
  have l := a.sub (keep28 n 1)
  exact (((((j.sub b).sub i).add a).sub ((l.sub i).mul c)).add (l.mul k))

theorem alternatingZero28 : alternating28 0 = 0 := by
  apply PowerSeries.ext
  intro n
  have vanish (h : ℕ) : coeff n (alternating28 h) = 0 → coeff n (alternating28 0) = 0 := by
    induction h with
    | zero => exact id
    | succ h ih =>
      intro e
      apply ih
      have z := congrArg (coeff (R:=ℚ) n) (shift28 h)
      rwa [map_add,e,add_zero,map_zero] at z
  rw [map_zero]
  apply vanish n
  have same := ((sameSecond28 (le_refl n)) n le_rfl).trans
    ((sameSecond28 (show n ≤ n+1 by omega)) n le_rfl).symm
  have z := congrArg (coeff (R:=ℚ) n) (shift28 n)
  rw [map_add,map_zero] at z
  linarith

theorem balanceSeries28 : delta28 1 = mass28 1 - 1 := by
  have z := alternatingZero28
  unfold alternating28 second28 at z
  rw [wallSeries28.1,wallSeries28.2] at z
  linear_combination z

theorem leftSeries28 : mass28 1 = allMass28 + allMass28 - (allMass28-1)*allMass28 - 1 := by
  have eq : invariant28 0 = first28 allMass28 allMass28 allMass28 := by
    apply PowerSeries.ext
    intro n
    rw [fixed28 n]
    have a := massSame28 (le_refl n)
    have b := massSame28 (show n ≤ n+1 by omega)
    have c := massSame28 (show n ≤ n+2 by omega)
    exact ((b.add a).sub ((a.sub (keep28 n 1)).mul c)) n le_rfl
  unfold invariant28 first28 at eq
  rw [wallSeries28.1] at eq
  linear_combination eq


-- One more than the number of ways to point a left tree accounts
-- for two copies of the class of all trees, in every positive size.
theorem pointingSeries28 :
    X * PowerSeries.derivative (mass28 1) + mass28 1 + 1 = allMass28 + allMass28 := by
  have d := congrArg PowerSeries.derivative forestRec28
  rw [leftSeries28]
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_one,
    PowerSeries.derivative_X] at d ⊢
  linear_combination X * allMass28 * d -
    (3 * X * PowerSeries.derivative allMass28 + allMass28) * forestRec28

theorem ratio28 (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℚ)+1)*(row28 1 n).card = 2*(forest28 n).card := by
  cases n with
  | zero => omega
  | succ k =>
    have r := congrArg (coeff (R:=ℚ) (k+1)) pointingSeries28
    simp only [map_add,coeff_succ_X_mul,coeff_derivative,coeff_one,Nat.succ_ne_zero,ite_false,
      mass28,allMass28,gen28,coeff_mk,sum_const,nsmul_eq_mul,mul_one] at r
    push_cast
    linarith

theorem difference28 (n : ℕ) (hn : 1 ≤ n) :
    ∑ T ∈ row28 1 n, balance28 T = ((row28 1 n).card:ℚ) := by
  have b := congrArg (coeff (R:=ℚ) n) balanceSeries28
  simpa [map_sub,coeff_one,show n ≠ 0 by omega,delta28,mass28,gen28] using b


noncomputable def color28 (p : ℕ) (T : Tree) := T.filter (fun w => αx w % 2 = (p:ℤ))
noncomputable def points28 (n p : ℕ) :=
  (row28 1 n).biUnion (fun T => ({T} : Finset Tree) ×ˢ color28 p T)

theorem pointSet28 (n p : ℕ) :
    (↑(points28 n p) : Set (Tree × Word)) = pointedLeft n p := by
  ext ⟨T,w⟩
  change (T,w) ∈ points28 n p ↔ T ∈ leftTrees n ∧ w ∈ T ∧ αx w % 2 = (p:ℤ)
  rw [← leftRow28]
  simp [points28,color28,and_assoc]

theorem pointCard28 (n p : ℕ) :
    (points28 n p).card = ∑ T ∈ row28 1 n, (color28 p T).card := by
  unfold points28
  rw [card_biUnion]
  · simp
  intro T _ U _ ne
  apply disjoint_left.mpr
  rintro ⟨t,u⟩ j k
  exact ne ((mem_singleton.mp (mem_product.mp j).1).symm.trans
    (mem_singleton.mp (mem_product.mp k).1))

theorem colors28 (T : Tree) :
    (color28 0 T).card + (color28 1 T).card = T.card ∧
    balance28 T = ((color28 0 T).card:ℚ) - (color28 1 T).card := by
  constructor
  · have same : color28 1 T = T.filter (fun w => ¬ αx w % 2 = (↑(0:ℕ):ℤ)) := by
      ext w
      simp only [color28,mem_filter,Nat.cast_zero,Nat.cast_one]
      apply and_congr_right
      intro _
      omega
    rw [same]
    exact card_filter_add_card_filter_not _
  unfold color28 balance28
  rw [card_filter,card_filter]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold weight28
  split_ifs <;> first | omega | norm_num

theorem pointSum28 (n : ℕ) :
    (points28 n 0).card + (points28 n 1).card = n * (row28 1 n).card := by
  rw [pointCard28,pointCard28,← sum_add_distrib]
  have c : ∀ T ∈ row28 1 n, (color28 0 T).card + (color28 1 T).card = n :=
    fun T m => (colors28 T).1.trans (inRow28.mp m).1.2
  rw [sum_congr rfl c]
  simp [mul_comm]

theorem pointDiff28 (n : ℕ) (hn : 1 ≤ n) :
    (points28 n 0).card = (points28 n 1).card + (row28 1 n).card := by
  apply Nat.cast_injective (R:=ℚ)
  rw [pointCard28,pointCard28,Nat.cast_add,← sub_eq_iff_eq_add',
    ← difference28 n hn,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun T _ => (colors28 T).2.symm)

theorem leftF28 : Audit.A8255.claim_28 := by
  intro n hn
  have fc : (↑(forest28 n) : Set Tree) = trees n := Set.ext fun _ => inForest28
  have incl : row28 1 n ⊆ forest28 n := filter_subset _ _
  have sum := pointSum28 n
  have diff := pointDiff28 n hn
  have ratio : (n+1)*(row28 1 n).card = 2*(forest28 n).card := by
    exact_mod_cast ratio28 n hn
  have total := card_sdiff_add_card_eq_card incl
  rw [← pointSet28,← pointSet28,← leftRow28,← fc,← coe_sdiff]
  refine ⟨⟨equivOfCardEq ?_⟩,⟨equivOfCardEq ?_⟩,?_⟩
  · rw [add_mul,one_mul] at ratio
    omega
  · rw [add_mul,one_mul] at ratio
    omega
  simp only [Nat.card_coe_set_eq,Set.ncard_coe_finset]
  exact ratio

-- [REPAIR] PROOF_COMPLETION L1161-1174: We prove the jaw inverse lands in left trees using the first negative vertex, and establish exhaustiveness by the two independently derived cardinality identities. We then identify axis vertices with the ascending strips that start on the jaw.
theorem prove_claim_4 : Audit.A8255.claim_4 := by
  intro n hn
  have main := bridge17 rigid17
  have jawInfo := jaw24 main
  obtain ⟨f,bij,drawing⟩ := main n hn
  let S := {T | T ∈ trees n ∧ (f T).2=headCell}
  let g := fun T => (f T).1
  have written : ∀ T ∈ S, ∃ c, marked T (g T) headCell c := by
    rintro T ⟨p,e⟩
    obtain ⟨c,m,_⟩ := drawing T p
    rw [e] at m
    exact ⟨c,m⟩
  have restr : Set.BijOn g S (fishOf n) := by
    refine ⟨fun T h => (bij.mapsTo h.1).1,?_,?_⟩
    · intro T h U k eq
      exact bij.injOn h.1 k.1 (Prod.ext eq (h.2.trans k.2.symm))
    intro F a
    obtain ⟨U,c,m⟩ := (jawInfo F a.1).1
    have h : (F,headCell) ∈ withStrip n := ⟨a,m.2.2.2.1⟩
    obtain ⟨T,t,e⟩ := bij.surjOn h
    exact ⟨T,⟨t,congrArg Prod.snd e⟩,congrArg Prod.fst e⟩
  have inc : S ⊆ leftTrees n := by
    intro T h
    obtain ⟨c,m⟩ := written T h
    exact ⟨h.1,left4 jawInfo retF19 m⟩
  have numbers : (leftTrees n).ncard=(fishOf n).ncard := by
    have l := (leftF28 n hn).2.2
    have r := (treePair3 markedMap2 n hn).2
    simpa only [Nat.card_coe_set_eq] using
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (l.trans r.symm)
  have eq := Set.eq_of_subset_of_ncard_le inc
    (le_of_eq (numbers.trans restr.ncard_eq.symm)) (by rw [←leftRow28];exact (row28 1 n).finite_toSet)
  rw [←eq]
  refine ⟨g,restr,?_⟩
  intro T t
  obtain ⟨c,m⟩ := written T t
  exact ⟨(allMarkers23 _ _ _ _ m).2.2,jawAxis4 jawInfo retF19 allMarkers23 crossF20 crossF23 m⟩

end Sub.S10440
