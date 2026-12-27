import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10430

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


def nameLaw14 (F : Fish) (x : Cell) :=
  ([] ∈ x ↔ vacantD F x) ∧
  ∀ (p : List Bool) b, p++[b] ∈ x ↔ ∃ y, (y,x) ∈ bonds F b ∧ p ∈ y

theorem oldLaw14 {F G : Fish} {x : Cell} (a : nameLaw14 F x)
    (e : ∀ b y, (y,x) ∈ bonds G b ↔ (y,x) ∈ bonds F b) : nameLaw14 G x := by
  simpa only [nameLaw14,vacantD,e] using a

theorem builtLaw14 {F : Fish} (f : Built F) : ∀ x ∈ F.cells, nameLaw14 F x := by
  have free {F : Fish} (f : Built F) {x : Cell} (o : x ∉ F.cells) :
      (∀ y, (y,x) ∉ F.up) ∧ (∀ y, (y,x) ∉ F.down) :=
    ⟨fun _ e => o ((straight f true).ends e).2,fun _ e => o ((straight f false).ends e).2⟩
  induction f with
  | one =>
    intro x hx
    have e : x = headCell := mem_singleton.mp hx
    subst x
    simp [nameLaw14,headCell,seed,vacantD,bonds]
  | @N F u f _ _ h ih =>
    intro x hx
    rcases mem_insert.mp hx with e|l
    · subst x
      obtain ⟨a,c⟩ := free f h
      constructor
      · constructor
        · simp [pushName]
        exact fun n => False.elim (n true u (mem_insert_self _ _))
      unfold pushName at a c
      intro p b
      cases b <;> simp [bonds,upper,a,c,pushName]
    apply oldLaw14 (ih x l)
    have ne : x ≠ pushName true u := by rintro rfl; exact h l
    intro b y
    cases b <;> simp [upper,bonds,ne]
  | @E F u f _ _ h ih =>
    intro x hx
    rcases mem_insert.mp hx with e|l
    · subst x
      obtain ⟨a,c⟩ := free f h
      constructor
      · constructor
        · simp [pushName]
        exact fun n => False.elim (n false u (mem_insert_self _ _))
      unfold pushName at a c
      intro p b
      cases b <;> simp [bonds,lower,a,c,pushName]
    apply oldLaw14 (ih x l)
    have ne : x ≠ pushName false u := by rintro rfl; exact h l
    intro b y
    cases b <;> simp [lower,bonds,ne]
  | @NE F d u v f _ _ _ _ _ _ _ _ h ih =>
    intro x hx
    rcases mem_insert.mp hx with e|l
    · subst x
      obtain ⟨a,c⟩ := free f h
      constructor
      · constructor
        · simp [joinName,pushName]
        exact fun n => False.elim (n true v (mem_insert_self _ _))
      unfold joinName pushName at a c
      intro p b
      cases b <;> simp [bonds,glue,a,c,joinName,pushName]
    apply oldLaw14 (ih x l)
    have ne : x ≠ joinName u v := by rintro rfl; exact h l
    intro b y
    cases b <;> simp [glue,bonds,ne]

theorem pullLaw14 {X : Fish} (f : FrameD X) {u : Cell → Cell}
    (i : Set.InjOn u (↑X.cells : Set Cell)) (a : Built (rename u X))
    (x : Cell) (hx : x ∈ X.cells) :
    ([] ∈ u x ↔ vacantD X x) ∧ ∀ (p : List Bool) b, p++[b] ∈ u x ↔
      ∃ y, (y,x) ∈ bonds X b ∧ p ∈ u y := by
  have m := builtLaw14 a (u x) (mem_image_of_mem u hx)
  have edge (b) (y) : (y,u x) ∈ bonds (rename u X) b ↔
      ∃ z, (z,x) ∈ bonds X b ∧ u z = y := by
    have e : bonds (rename u X) b = (bonds X b).image (Prod.map u u) := by
      cases b <;> rfl
    rw [e]
    constructor
    · intro h
      obtain ⟨⟨z,w⟩,a,eq⟩ := mem_image.mp h
      have wx : w=x := i ((f.sides b).ends a).2 hx (Prod.mk.inj eq).2
      subst w
      exact ⟨z,a,(Prod.mk.inj eq).1⟩
    rintro ⟨z,d,rfl⟩
    exact mem_image_of_mem (Prod.map u u) d
  constructor
  · rw [m.1]
    constructor
    · exact fun h b y d => h b (u y) ((edge _ _).mpr ⟨y,d,rfl⟩)
    intro h b y d
    obtain ⟨z,e,_⟩ := (edge b y).mp d
    exact h _ _ e
  intro p b
  rw [m.2]
  constructor
  · rintro ⟨y,d,v⟩
    obtain ⟨z,e,rfl⟩ := (edge b y).mp d
    exact ⟨z,e,v⟩
  rintro ⟨z,d,v⟩
  exact ⟨u z,(edge b _).mpr ⟨z,d,rfl⟩,v⟩

theorem canon14 {X F G : Fish} (f : FrameD X) (r : Built F) (s : Built G)
    (h : presents X F) (k : presents X G) : F=G := by
  obtain ⟨u,i,rfl⟩ := h
  obtain ⟨v,j,rfl⟩ := k
  have path (p : List Bool) (x : Cell) (hx : x ∈ X.cells) : p ∈ u x ↔ p ∈ v x := by
    induction p using List.reverseRecOn generalizing x with
    | nil => exact (pullLaw14 f i r x hx).1.trans (pullLaw14 f j s x hx).1.symm
    | append_singleton p b ih =>
      rw [(pullLaw14 f i r x hx).2,(pullLaw14 f j s x hx).2]
      exact exists_congr fun y => and_congr_right fun e => ih y ((f.sides b).ends e).1
  have same (x : Cell) (hx : x ∈ X.cells) : u x=v x :=
    Finset.ext fun p => path p x hx
  have edges (b) : (bonds X b).image (Prod.map u u) = (bonds X b).image (Prod.map v v) := by
    apply image_congr
    rintro ⟨x,y⟩ e
    exact Prod.ext (same _ ((f.sides b).ends e).1) (same _ ((f.sides b).ends e).2)
  have fill : X.filled.image u = X.filled.image v := by
    apply image_congr
    intro x hx
    obtain ⟨_,_,_,e,_⟩ := f.tile true x hx
    exact same _ ((f.sides true).ends e).1
  have up : X.up.image (Prod.map u u) = X.up.image (Prod.map v v) := edges true
  have dn : X.down.image (Prod.map u u) = X.down.image (Prod.map v v) := edges false
  unfold rename
  rw [image_congr same,up,dn,fill]


variable {Z H : Fish} {i j l : Cell} {P Q V : Finset Cell}
  {h f : Cell → Cell} {A : Bonds}

structure Fresh14 (V P : Finset Cell) (g : Cell → Cell) : Prop where
  inj : Set.InjOn g (↑P : Set Cell)
  free : ∀ x ∈ P, g x ∉ V

theorem Fresh14.dj (c : Fresh14 V P g) : Disjoint V (P.image g) := by
  apply disjoint_left.mpr
  intro x hx m
  obtain ⟨y,my,rfl⟩ := mem_image.mp m
  exact c.free y my hx

theorem Fresh14.shrink (c : Fresh14 V P g) {S U} (s : S ⊆ P) (u : U ⊆ V) :
    Fresh14 U S g := ⟨fun _ i _ j => c.inj (s i) (s j),fun _ i k => c.free _ (s i) (u k)⟩

theorem Fresh14.iff (c : Fresh14 V P g) (hx : x ∈ P) (hy : y ∈ P) :
    g x=g y ↔ x=y := ⟨fun t => c.inj hx hy t,congrArg _⟩

theorem fresh14 (inj : Set.InjOn g (↑P : Set Cell)) (dj : Disjoint V (P.image g)) :
    Fresh14 V P g := ⟨inj,fun _ m n => disjoint_left.mp dj n (mem_image_of_mem _ m)⟩

theorem Cut.fs14 (c : Cut F r w q a g) : Fresh14 F.cells (segmentTo F a q) g :=
  fresh14 c.inj c.apart

theorem sub14 : segmentTo F a q ⊆ F.cells := filter_subset _ _

theorem last14 (hq : q ∈ F.cells) (a : Bool) : q ∈ segmentTo F a q :=
  mem_filter.mpr ⟨hq,.refl⟩

theorem past14 (r : Correct F s) (h : y ∈ segmentTo F a q) (e : (x,y) ∈ bonds F a) :
    x ∈ segmentTo F a q := mem_filter.mpr ⟨(r.step e).1,.head e (mem_filter.mp h).2⟩

theorem before14 (h : x ∈ segmentTo F a q) : segmentTo F a x ⊆ segmentTo F a q := by
  intro y hy
  exact mem_filter.mpr ⟨sub14 hy,((mem_filter.mp hy).2).trans (mem_filter.mp h).2⟩

theorem pred14 (p : Proper F.cells (bonds F a))
    (m : x ∈ roots F a) (h : reach F a x z)
    (n : y ∈ roots F a) (j : reach F a y z) : x=y := by
  induction h generalizing y with
  | refl => exact (firstFree (mem_sdiff.mp m).2 j).symm
  | @tail u v r e ih =>
    cases j with
    | refl => exact ((mem_sdiff.mp n).2 (dstOf e)).elim
    | @tail b _ l t =>
      have eq := p.back e t
      subst b
      exact ih n l

theorem fishEq14 (a : Bool) (c : F.cells=G.cells) (m : F.filled=G.filled)
    (u : bonds F a = bonds G a) (v : bonds F (!a) = bonds G (!a)) : F=G := by
  cases F; cases G
  cases a <;> simp [bonds] at * <;> grind

theorem cut14 (p : Correct F r) (mw : w ∈ stems F) (b : Back F r (!a) w)
    (m : duplicateAt F G w y a) :
    ∃ q g, Cut F r w q a g ∧ G=duplicate F a q g ∧ y=g q := by
  obtain ⟨q,hq,k,g,inj,dj,e,l⟩ := m
  exact ⟨q,g,⟨p,hq,k,mw,b,inj,dj⟩,e,l⟩

def lift14 (P : Finset Cell) (g : Cell → Cell) (x : Cell) :=
  if x ∈ P then g x else x

theorem segMono14 (sub : F.cells ⊆ G.cells)
    (step : ∀ i j, (i,j) ∈ bonds F a → reach G a i j) : segmentTo F a q ⊆ segmentTo G a q := by
  intro x hx
  obtain ⟨m,l⟩ := mem_filter.mp hx
  clear hx
  refine mem_filter.mpr ⟨sub m,?_⟩
  induction l with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (step _ _ e)

theorem segBound14 (h : q ∈ P)
    (step : ∀ i j, (i,j) ∈ bonds F a → j ∈ P → i ∈ P) : segmentTo F a q ⊆ P := by
  intro x hx
  have l := (mem_filter.mp hx).2
  clear hx
  induction l using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head e _ ih => exact step _ _ e ih

theorem root14 (m : q ∈ F.cells) (h : ∀ x, (x,q) ∉ bonds F a) : q ∈ roots F a := by
  apply mem_sdiff.mpr
  refine ⟨m,?_⟩
  intro t
  obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp t
  exact h x e

theorem old14 : F.cells ⊆ (duplicate F a q g).cells := subset_union_left

theorem copy14 (m : x ∈ segmentTo F a q) : g x ∈ (duplicate F a q g).cells :=
  mem_union.mpr (.inr (mem_image_of_mem _ m))

theorem alongRoot14 (c : Cut F r w q a g)
    (m : l ∈ roots F a) (t : reach F a l x) :
    l ∈ roots (duplicate F a q g) a ∧ reach (duplicate F a q g) a l x := by
  constructor
  · apply root14 (old14 (mem_sdiff.mp m).1)
    intro i e
    rcases along.mp e with e | ⟨j,hj,k,mk,_,_,eq⟩
    · exact (mem_sdiff.mp m).2 (dstOf e)
    exact c.neq mk (mem_sdiff.mp m).1 eq
  induction t with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (along.mpr (.inl e))

theorem stepCross14 (e : (i,j) ∈ bonds F (!a)) :
    reach (duplicate F a q g) (!a) i j := by
  by_cases m : j ∈ segmentTo F a q
  · exact .tail (.single (across.mpr (.inr (.inl ⟨j,m,e,rfl⟩))))
      (across.mpr (.inr (.inr ⟨m,rfl⟩)))
  exact .single (across.mpr (.inl ⟨e,m⟩))

theorem crossRoot14 (c : Cut F r w q a g)
    (m : l ∈ roots F (!a)) (t : reach F (!a) l x) :
    lift14 (segmentTo F a q) g l ∈ roots (duplicate F a q g) (!a) ∧
    reach (duplicate F a q g) (!a) (lift14 (segmentTo F a q) g l) x := by
  have mm := (mem_sdiff.mp m).1
  constructor
  · by_cases k : l ∈ segmentTo F a q
    · rw [lift14, ite_eq_left k]
      apply root14 (copy14 k)
      intro i e
      rcases across.mp e with ⟨e,_⟩ | ⟨j,hj,e,eq⟩ | ⟨m,_⟩
      · exact c.fresh k (c.ok.step e).2.1
      · have := c.inj hj k eq
        subst j
        exact (mem_sdiff.mp m).2 (dstOf e)
      exact c.fresh k (sub14 m)
    rw [lift14,ite_eq_right k]
    apply root14 (old14 mm)
    intro i e
    rcases across.mp e with ⟨e,_⟩ | ⟨j,hj,e,eq⟩ | ⟨m,_⟩
    · exact (mem_sdiff.mp m).2 (dstOf e)
    · exact c.neq hj mm eq
    exact k m
  induction t with
  | refl =>
    by_cases k : l ∈ segmentTo F a q
    · rw [lift14,ite_eq_left k]
      exact .single (across.mpr (.inr (.inr ⟨k,rfl⟩)))
    rw [lift14,ite_eq_right k]
    exact .refl
  | tail _ e ih => exact ih.trans (stepCross14 e)

theorem same14old (c : Cut F r w q a g) (m : l ∈ F.cells) :
    segmentTo (duplicate F a q g) a l = segmentTo F a l := by
  apply Subset.antisymm _ (segMono14 old14 fun _ _ e => .single (along.mpr (.inl e)))
  apply segBound14 (last14 m _)
  intro i j e n
  rcases along.mp e with e | ⟨_,_,_,mk,_,_,eq⟩
  · exact past14 c.ok n e
  exact (c.neq mk (sub14 n) eq).elim

theorem same14new (c : Cut F r w q a g) (m : l ∈ segmentTo F a q) :
    segmentTo (duplicate F a q g) a (g l) = (segmentTo F a l).image g := by
  have sub := before14 m
  apply Subset.antisymm
  · apply segBound14 (mem_image_of_mem _ (last14 (sub14 m) _))
    intro i j e n
    obtain ⟨u,mu,rfl⟩ := mem_image.mp n
    rcases along.mp e with e | ⟨k,hk,t,mt,e,rfl,eq⟩
    · exact (c.fresh (sub mu) (c.ok.step e).2.1).elim
    have := c.inj mt (sub mu) eq
    subst t
    exact mem_image_of_mem _ (past14 c.ok mu e)
  intro z mz
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
  refine mem_filter.mpr ⟨copy14 (sub mi),?_⟩
  have path := (mem_filter.mp mi).2
  clear mi mz
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head i j e t ih =>
    have mj : j ∈ segmentTo F a l := mem_filter.mpr ⟨(c.ok.step e).2.1,t⟩
    exact .head (along.mpr (.inr ⟨i,sub (past14 c.ok mj e),j,sub mj,e,rfl,rfl⟩)) ih

def plus14 (Q P : Finset Cell) (g : Cell → Cell) := Q ∪ (P ∩ Q).image g

theorem cross14seg (c : Cut F r w q a g) (m : l ∈ F.cells) :
    segmentTo (duplicate F a q g) (!a) l =
    plus14 (segmentTo F (!a) l) (segmentTo F a q) g := by
  have sub : segmentTo F (!a) l ⊆ segmentTo (duplicate F a q g) (!a) l :=
    segMono14 old14 fun _ _ e => stepCross14 e
  apply Subset.antisymm
  · apply segBound14 (mem_union.mpr (.inl (last14 m _)))
    intro i j e n
    rcases mem_union.mp n with n | n
    · rcases across.mp e with ⟨e,_⟩ | ⟨_,mk,_,eq⟩ | ⟨t,rfl⟩
      · exact mem_union.mpr (.inl (past14 c.ok n e))
      · exact (c.neq mk (sub14 n) eq).elim
      exact mem_union.mpr (.inr (mem_image_of_mem _ (mem_inter.mpr ⟨t,n⟩)))
    obtain ⟨u,mu,rfl⟩ := mem_image.mp n
    obtain ⟨mp,mq⟩ := mem_inter.mp mu
    rcases across.mp e with ⟨e,_⟩ | ⟨k,mk,e,eq⟩ | ⟨t,_⟩
    · exact (c.fresh mp (c.ok.step e).2.1).elim
    · have := c.inj mk mp eq
      subst k
      exact mem_union.mpr (.inl (past14 c.ok mq e))
    exact (c.fresh mp (sub14 t)).elim
  intro z mz
  rcases mem_union.mp mz with h | h
  · exact sub h
  obtain ⟨i,m,rfl⟩ := mem_image.mp h
  obtain ⟨mp,mq⟩ := mem_inter.mp m
  exact mem_filter.mpr ⟨copy14 mp,.head (across.mpr (.inr (.inr ⟨mp,rfl⟩)))
    (mem_filter.mp (sub mq)).2⟩

theorem along14 : bonds (duplicate F a q g) a = copied (bonds F a) (segmentTo F a q) g :=
  by cases a <;> rfl

theorem across14 : bonds (duplicate F a q g) (!a) =
    redirected (bonds F (!a)) (segmentTo F a q) g := by cases a <;> rfl

def part14 (A : Bonds) (P : Finset Cell) (g : Cell → Cell) :=
  (A.filter (fun e => e.1 ∈ P ∧ e.2 ∈ P)).image (Prod.map g g)

def jump14 (P : Finset Cell) (g : Cell → Cell) := P.image (fun x => (g x,x))

def send14 (A : Bonds) (f : Cell → Cell) := A.image (fun e => (e.1,f e.2))

theorem cop14 : copied A P g = A ∪ part14 A P g := rfl
theorem red14 : redirected A P g = send14 A (lift14 P g) ∪ jump14 P g := rfl

theorem partMem14 : (x,y) ∈ part14 A P g ↔
    ∃ i ∈ P, ∃ j ∈ P, (i,j) ∈ A ∧ g i=x ∧ g j=y := by
  simp only [part14,mem_image,mem_filter,Prod.exists,Prod.map_apply,Prod.mk.injEq]
  grind

theorem sendMem14 : (x,y) ∈ send14 A f ↔ ∃ j, (x,j) ∈ A ∧ f j=y := by
  simp [send14]

theorem jumpMem14 : (x,y) ∈ jump14 P g ↔ y ∈ P ∧ g y=x := by
  simp [jump14]

theorem partUnion14 : part14 (A∪B) P g = part14 A P g ∪ part14 B P g := by
  simp [part14,filter_union,image_union]

theorem partIsZero14 (sub : P ⊆ V) (fs : Fresh14 V Q g) :
    part14 (part14 A Q g) P f = ∅ := by
  ext ⟨i,j⟩
  simp only [partMem14,notMem_empty,iff_false]
  rintro ⟨_,m,_,_,⟨u,mu,_,_,_,rfl,_⟩,_,_⟩
  exact fs.free _ mu (sub m)

theorem partMap14 (sub : Q ⊆ P) (p : Proper V A) (fs : Fresh14 V P g)
    (eq : ∀ u ∈ Q, h (g u) = f u) :
    part14 (copied A P g) (Q.image g) h = part14 A Q f := by
  ext ⟨i,j⟩
  rw [partMem14,partMem14]
  constructor
  · rintro ⟨_,m,_,n,e,rfl,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp n
    rcases mem_union.mp e with e | e
    · exact (fs.free _ (sub hx) (p.ends e).1).elim
    obtain ⟨u,mu,v,mv,edge,k,l⟩ := partMem14.mp e
    obtain rfl := fs.inj mu (sub hx) k
    obtain rfl := fs.inj mv (sub hy) l
    exact ⟨_,hx,_,hy,edge,(eq _ hx).symm,(eq _ hy).symm⟩
  rintro ⟨u,mu,v,mv,e,rfl,rfl⟩
  exact ⟨_,mem_image_of_mem _ mu,_,mem_image_of_mem _ mv,
    mem_union.mpr (.inr (partMem14.mpr ⟨u,sub mu,v,sub mv,e,rfl,rfl⟩)),eq _ mu,eq _ mv⟩

theorem single14seg (p : Correct F r) (m : l ∈ F.cells) (hy : y ∉ F.cells) :
    segmentTo (single F w y b) a l = segmentTo F a l := by
  apply Subset.antisymm _ (segMono14 (by rw [singleCells]; exact subset_insert _ _)
    fun _ _ e => .single (singleEdge.mpr (.inl e)))
  apply segBound14 (last14 m _)
  intro i j e n
  rcases singleEdge.mp e with e | ⟨_,_,rfl⟩
  · exact past14 p n e
  exact (hy (sub14 n)).elim

theorem single14root (m : q ∈ roots F a) (t : reach F a q x) (hy : y ∉ F.cells) :
    q ∈ roots (single F w y b) a ∧ reach (single F w y b) a q x := by
  have k := (mem_sdiff.mp m).1
  constructor
  · apply root14 (by rw [singleCells]; exact mem_insert_of_mem k)
    intro i e
    rcases singleEdge.mp e with e | ⟨_,_,rfl⟩
    · exact (mem_sdiff.mp m).2 (dstOf e)
    exact hy k
  induction t with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (singleEdge.mpr (.inl e))

theorem sing14mix (p : Correct F r) (m : l ∈ F.cells) (hy : y ∉ F.cells) :
    duplicate (single F w y b) a l g = single (duplicate F a l g) w y b := by
  have seg := single14seg (a:=a) (w:=w) (b:=b) p m hy
  have ym : y ∉ segmentTo F a l := fun h => hy (sub14 h)
  apply fishEq14 a
  · simp [duplicate,seg,singleCells]
  · have fill : ∀ S : Fish, (single S w y b).filled=S.filled := by
      intro S; cases b <;> rfl
    simp only [fill,duplicate,seg]
  · ext ⟨i,j⟩
    rw [along,singleEdge,seg,singleEdge,along]
    simp only [singleEdge]
    grind
  · ext ⟨i,j⟩
    rw [across,singleEdge,seg,singleEdge,across]
    simp only [singleEdge]
    grind

theorem mix14 (p : Correct F r) (hx : x ∈ stems F) (hy : y ∉ F.cells) :
    duplicateAt (single F w y b) H x z a ↔
    ∃ G, duplicateAt F G x z a ∧ y ∉ G.cells ∧ H=single G w y b := by
  constructor
  · rintro ⟨l,m,t,h,inj,dj,rfl,rfl⟩
    have path : l ∈ segmentTo F (!a) x := by
      rw [← single14seg (b:=b) (w:=w) p (cellOf hx) hy]
      exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩
    have k := sub14 path
    have mm : l ∈ roots F (!a) := by
      apply root14 k
      intro i e
      exact (mem_sdiff.mp m).2 (dstOf (singleEdge.mpr (.inl e)))
    rw [single14seg p k hy] at inj dj
    rw [singleCells] at dj
    rw [disjoint_insert_left] at dj
    exact ⟨duplicate F a l h,⟨l,mm,(mem_filter.mp path).2,h,inj,dj.2,rfl,rfl⟩,
      fun e => (mem_union.mp e).elim hy dj.1,sing14mix p k hy⟩
  rintro ⟨G,⟨l,m,t,h,inj,dj,rfl,rfl⟩,ne,rfl⟩
  have k := (mem_sdiff.mp m).1
  obtain ⟨mm,tt⟩ := single14root (w:=w) (b:=b) m t hy
  refine ⟨l,mm,tt,h,?_,?_,(sing14mix p k hy).symm,rfl⟩
  · rw [single14seg p k hy]
    exact inj
  rw [single14seg p k hy,singleCells,disjoint_insert_left]
  exact ⟨fun h => ne (mem_union.mpr (.inr h)),dj⟩

theorem sendUnion14 : send14 (A ∪ B) f = send14 A f ∪ send14 B f := by
  simp [send14,image_union]

theorem sendTwice14 {k : Cell → Cell} (p : Proper V A)
    (eq : ∀ x ∈ V, g (f x) = k (h x)) :
    send14 (send14 A f) g = send14 (send14 A h) k := by
  simp only [send14,image_image]
  apply image_congr
  rintro ⟨x,y⟩ e
  exact congrArg (Prod.mk x) (eq _ (p.ends e).2)

theorem sendNone14 (dj : Disjoint Q P) : send14 (jump14 Q f) (lift14 P g) = jump14 Q f := by
  simp only [send14,jump14,image_image]
  apply image_congr
  intro x hx
  simp [lift14,disjoint_left.mp dj hx]

theorem sendFull14 (sub : Q ⊆ P) (eq : ∀ u ∈ Q, h (g u) = f u) :
    send14 (jump14 Q f) (lift14 P g) = jump14 (Q.image g) h := by
  simp only [send14,jump14,image_image]
  apply image_congr
  intro x hx
  simp [lift14,sub hx,eq _ hx]

theorem redNest14 (sub : Q ⊆ P) (m : P ⊆ V)
    (p : Proper V A) (fs : Fresh14 V P g) (fo : Fresh14 V Q f)
    (eq : ∀ u ∈ Q, h (g u) = f u) :
    redirected (redirected A P g) (Q.image g) h =
    redirected (redirected A Q f) P g := by
  have dj := fs.dj.mono m (image_subset_image sub)
  simp only [red14,sendUnion14,sendNone14 dj,sendFull14 sub eq]
  rw [union_right_comm]
  congr 2
  apply sendTwice14 p
  intro x hx
  have n : x ∉ Q.image g := fun k => disjoint_left.mp fs.dj hx (image_subset_image sub k)
  by_cases t : x ∈ Q
  · have u : f x ∉ P := fun a => fo.free x t (m a)
    simp [lift14,t,sub t,mem_image_of_mem g t,u,eq _ t]
  by_cases k : x ∈ P
  · have no : g x ∉ Q.image g := by
      intro j
      obtain ⟨i,mi,e⟩ := mem_image.mp j
      exact t (fs.inj (sub mi) k e ▸ mi)
    simp [lift14,t,no,k]
  simp [lift14,t,n,k]

theorem redSep14 (sub : P ⊆ V) (m : Q ⊆ V) (dj : Disjoint P Q)
    (p : Proper V A) (fs : Fresh14 V P g) (fo : Fresh14 V Q f) :
    redirected (redirected A P g) Q f =
    redirected (redirected A Q f) P g := by
  simp only [red14,sendUnion14,sendNone14 dj,sendNone14 dj.symm]
  rw [union_right_comm]
  congr 2
  apply sendTwice14 p
  intro x hx
  by_cases t : x ∈ Q
  · have u : f x ∉ P := fun a => fo.free x t (sub a)
    simp [lift14,t,disjoint_left.mp dj.symm t,u]
  by_cases k : x ∈ P
  · have u : g x ∉ Q := fun a => fs.free x k (m a)
    simp [lift14,t,k,u]
  simp [lift14,t,k]

theorem piece14 (sub : Q ⊆ P) (fs : Fresh14 V P g) (k : l ∈ Q)
    (eq : ∀ u ∈ Q, h (g u) = f u) :
    ((Q.image g).erase (g l)).image h = (Q.erase l).image f := by
  have s : (Q.image g).erase (g l) = (Q.erase l).image g := by
    ext x
    simp only [mem_erase,mem_image]
    constructor
    · rintro ⟨ne,y,m,rfl⟩
      exact ⟨y,⟨fun t => ne (congrArg g t),m⟩,rfl⟩
    rintro ⟨y,⟨ne,m⟩,rfl⟩
    exact ⟨fun t => ne (fs.inj (sub m) (sub k) t),y,m,rfl⟩
  rw [s,image_image]
  exact image_congr fun x hx => eq x (mem_erase.mp hx).2

theorem dupCell14 : (duplicate F a q g).cells = F.cells ∪ (segmentTo F a q).image g := rfl
theorem dupFill14 : (duplicate F a q g).filled =
    F.filled ∪ ((segmentTo F a q).erase q).image g := rfl

theorem nest14 (fr : FrameD F) (c : Cut F r w q a g) (d : Cut F r x l a f)
    (ml : l ∈ segmentTo F a q) (eq : ∀ u ∈ segmentTo F a l, h (g u) = f u) :
    duplicate (duplicate F a q g) a (g l) h = duplicate (duplicate F a l f) a q g := by
  have L := same14new c ml
  have R := same14old d (sub14 c.endMem)
  have sub := before14 ml
  apply fishEq14 a
  · simp only [dupCell14,L,R,image_image]
    have s : (segmentTo F a l).image (h ∘ g) = (segmentTo F a l).image f :=
      image_congr eq
    rw [s,union_right_comm]
  · simp only [dupFill14,L,R,piece14 sub c.fs14 d.endMem eq]
    rw [union_right_comm]
  · simp only [along14,L,R]
    rw [cop14,partMap14 sub (fr.sides a) c.fs14 eq,cop14,cop14,cop14,partUnion14,
      partIsZero14 sub14 d.fs14,union_empty,union_right_comm]
  simp only [across14,L,R]
  exact redNest14 sub sub14 (fr.sides _) c.fs14 d.fs14 eq

theorem sep14 (fr : FrameD F) (c : Cut F r w q a g) (d : Cut F r x l a f)
    (dj : Disjoint (segmentTo F a q) (segmentTo F a l)) :
    duplicate (duplicate F a q g) a l f = duplicate (duplicate F a l f) a q g := by
  have L := same14old c (sub14 d.endMem)
  have R := same14old d (sub14 c.endMem)
  apply fishEq14 a
  · simp only [dupCell14,L,R]
    rw [union_right_comm]
  · simp only [dupFill14,L,R]
    rw [union_right_comm]
  · simp only [along14,L,R,cop14,partUnion14,partIsZero14 sub14 c.fs14,
      partIsZero14 sub14 d.fs14,union_empty]
    rw [union_right_comm]
  simp only [across14,L,R]
  exact redSep14 sub14 sub14 dj (fr.sides _) c.fs14 d.fs14

theorem sepOf14 (p : Proper F.cells (bonds F a)) (n : l ∉ segmentTo F a q)
    (m : q ∉ segmentTo F a l) : Disjoint (segmentTo F a q) (segmentTo F a l) := by
  apply disjoint_left.mpr
  intro i h k
  obtain ⟨mi,t⟩ := mem_filter.mp h
  have u := (mem_filter.mp k).2
  clear h k
  induction t using Relation.ReflTransGen.head_induction_on with
  | refl => exact m (mem_filter.mpr ⟨mi,u⟩)
  | head e s ih =>
    rcases Relation.ReflTransGen.cases_head u with rfl | ⟨v,k,g⟩
    · exact n (mem_filter.mpr ⟨mi,.head e s⟩)
    have := p.out e k
    subst v
    exact ih (p.ends e).2 g

theorem strict14 (p : Correct F r) (ne : q ≠ l) (ml : l ∈ segmentTo F a q) :
    q ∉ segmentTo F a l := by
  intro t
  have k := rises p (mem_filter.mp t).2
  rcases Relation.ReflTransGen.cases_head (mem_filter.mp ml).2 with eq | ⟨v,e,h⟩
  · exact ne eq.symm
  exact (not_lt_of_ge (le_trans (rises p h) k)) (p.step e).2.2.1

theorem Cut.du14 (c : Cut F r w q a g) : duplicateAt F (duplicate F a q g) w (g q) a :=
  ⟨q,c.tip,c.path,g,c.inj,c.apart,rfl,rfl⟩

theorem revFresh14 (fs : Fresh14 V P g) (fo : Fresh14 (V ∪ P.image g) Q f) :
    Fresh14 (V ∪ Q.image f) P g := by
  refine ⟨fs.inj,?_⟩
  intro i hi k
  rcases mem_union.mp k with t | t
  · exact fs.free i hi t
  obtain ⟨j,m,e⟩ := mem_image.mp t
  exact fo.free j m (mem_union.mpr (.inr (e.symm ▸ mem_image_of_mem _ hi)))

theorem revMap14 (fs : Fresh14 V P g) (sub : Q ⊆ P)
    (fo : Fresh14 (V ∪ P.image g) (Q.image g) h) : Fresh14 (V ∪ P.image g) Q (h ∘ g) := by
  constructor
  · intro i mi j mj eq
    exact fs.inj (sub mi) (sub mj)
      (fo.inj (mem_image_of_mem _ mi) (mem_image_of_mem _ mj) eq)
  exact fun i mi => fo.free _ (mem_image_of_mem _ mi)

theorem revInv14 (fs : Fresh14 V Q f) (sub : P ⊆ Q) (fo : Fresh14 (V ∪ Q.image f) P g) :
    ∃ h : Cell → Cell, Fresh14 (V ∪ Q.image f) (P.image f) h ∧
        ∀ i ∈ P, h (f i) = g i := by
  let h := g ∘ Function.invFunOn f (↑Q : Set Cell)
  have eq : ∀ i ∈ P, h (f i) = g i := fun i mi =>
    congrArg g (fs.inj.leftInvOn_invFunOn (sub mi))
  refine ⟨h,⟨?_,?_⟩,eq⟩
  · intro i mi j mj
    obtain ⟨u,mu,rfl⟩ := mem_image.mp mi
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mj
    rw [eq u mu,eq v mv]
    exact fun e => congrArg f (fo.inj mu mv e)
  intro i mi
  obtain ⟨u,mu,rfl⟩ := mem_image.mp mi
  rw [eq u mu]
  exact fo.free u mu

theorem revDup14 (c : Cut F r w q a g) (d : Cut F r x l a f)
    (ml : l ∉ segmentTo F a q) (fs : Fresh14 (duplicate F a q g).cells (segmentTo F a l) f) :
    duplicateAt (duplicate F a q g) (duplicate (duplicate F a q g) a l f) x (f l) a := by
  obtain ⟨m,t⟩ := crossRoot14 c d.tip d.path
  rw [lift14,ite_eq_right ml] at m t
  rw [← same14old c (sub14 d.endMem)] at fs
  exact ⟨_,m,t,_,fs.inj,fs.dj,rfl,rfl⟩

theorem revInside14 (c : Cut F r w q a g) (d : Cut F r x l a f)
    (ml : l ∈ segmentTo F a q) (fs : Fresh14 (duplicate F a q g).cells
      ((segmentTo F a l).image g) h) (eq : ∀ i ∈ segmentTo F a l, h (g i) = f i) :
    duplicateAt (duplicate F a q g) (duplicate (duplicate F a q g) a (g l) h) x (f l) a := by
  obtain ⟨m,t⟩ := crossRoot14 c d.tip d.path
  rw [lift14,ite_eq_left ml] at m t
  rw [← same14new c ml] at fs
  exact ⟨_,m,t,_,fs.inj,fs.dj,rfl,(eq _ d.endMem).symm⟩

theorem swapSame14 (fr : FrameD F) (c : Cut F r w q a g)
    (hx : x ∈ stems F) (gx : Back F r (!a) x) (ne : w ≠ x)
    (v : duplicateAt (duplicate F a q g) H x z a) :
    ∃ Z, duplicateAt F Z x z a ∧ duplicateAt Z H w (g q) a := by
  obtain ⟨l,ml,tl⟩ := backToStart c.ok (cellOf hx) (!a)
  obtain ⟨i,m,t,h,inj,dj,e,k⟩ := v
  obtain ⟨mr,tr⟩ := crossRoot14 c ml tl
  have eq := pred14 ((c.frame fr).sides _) m t mr tr
  subst i H z
  have fo := fresh14 inj dj
  have ql : q ≠ l := by
    rintro rfl
    exact ne ((front c.ok c.parent c.space c.path).symm.trans (front c.ok hx gx tl))
  by_cases inP : l ∈ segmentTo F a q
  · rw [lift14,ite_eq_left inP] at fo ⊢
    rw [same14new c inP] at fo
    have fs := revMap14 c.fs14 (before14 inP) fo
    have fk := fs.shrink (Subset.refl _) subset_union_left
    have d : Cut F r x l a (h ∘ g) := ⟨c.ok,ml,tl,hx,gx,fk.inj,fk.dj⟩
    rw [nest14 fr c d inP (fun _ _ => rfl)]
    exact ⟨_,d.du14,revDup14 d c (strict14 c.ok ql inP) (revFresh14 c.fs14 fs)⟩
  rw [lift14,ite_eq_right inP] at fo ⊢
  rw [same14old c (mem_sdiff.mp ml).1] at fo
  have fk := fo.shrink (Subset.refl _) old14
  have d : Cut F r x l a h := ⟨c.ok,ml,tl,hx,gx,fk.inj,fk.dj⟩
  have fs := revFresh14 c.fs14 fo
  refine ⟨_,d.du14,?_⟩
  by_cases inQ : q ∈ segmentTo F a l
  · obtain ⟨u,fu,eu⟩ := revInv14 d.fs14 (before14 inQ) fs
    rw [← nest14 fr d c inQ eu]
    exact revInside14 d c inQ fu eu
  rw [sep14 fr c d (sepOf14 (fr.sides _) inP inQ)]
  exact revDup14 d c inQ fs

variable {k : Cell → Cell}

theorem oldPlus14 (fs : Fresh14 V P g) (m : x ∈ V) :
    x ∈ plus14 Q P g ↔ x ∈ Q := by
  have n : x ∉ (P ∩ Q).image g :=
    fun t => disjoint_left.mp fs.dj m (image_subset_image inter_subset_left t)
  simp [plus14,n]

theorem newPlus14 (sub : Q ⊆ V) (fs : Fresh14 V P g) (m : x ∈ P) :
    g x ∈ plus14 Q P g ↔ x ∈ Q := by
  constructor
  · intro t
    rcases mem_union.mp t with h | h
    · exact (fs.free _ m (sub h)).elim
    obtain ⟨j,n,e⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_inter.mp n
    exact fs.inj p m e ▸ q
  exact fun t => mem_union.mpr (.inr (mem_image_of_mem _ (mem_inter.mpr ⟨m,t⟩)))

structure Pair14 (V P Q : Finset Cell) (g f h k : Cell → Cell) : Prop where
  subP : P ⊆ V
  subQ : Q ⊆ V
  fs : Fresh14 V P g
  fo : Fresh14 V Q f
  hQ : ∀ x ∈ Q, h x = f x
  kP : ∀ x ∈ P, k x = g x
  box : ∀ x ∈ P, x ∈ Q → h (g x) = k (f x)

theorem Pair14.sym (d : Pair14 V P Q g f h k) : Pair14 V Q P f g k h :=
  ⟨d.subQ,d.subP,d.fo,d.fs,d.kP,d.hQ,fun x m n => (d.box x n m).symm⟩

theorem Pair14.liftOld (d : Pair14 V P Q g f h k) (m : x ∈ V) :
    lift14 (plus14 Q P g) h x = lift14 Q f x := by
  by_cases t : x ∈ Q
  · simp [lift14,oldPlus14 d.fs m,t,d.hQ _ t]
  simp [lift14,oldPlus14 d.fs m,t]

theorem Pair14.liftNew (d : Pair14 V P Q g f h k) (m : x ∈ P) :
    lift14 (plus14 Q P g) h (g x) = k (lift14 Q f x) := by
  by_cases t : x ∈ Q
  · simp [lift14,newPlus14 d.subQ d.fs m,t,d.box _ m t]
  simp [lift14,newPlus14 d.subQ d.fs m,t,d.kP _ m]

theorem Pair14.liftMem (d : Pair14 V P Q g f h k) (m : x ∈ V) :
    lift14 Q f x ∈ plus14 P Q f ↔ x ∈ P := by
  by_cases t : x ∈ Q
  · rw [lift14,ite_eq_left t,newPlus14 d.subP d.fo t]
  rw [lift14,ite_eq_right t,oldPlus14 d.fo m]

theorem Pair14.sameSend (d : Pair14 V P Q g f h k) (p : Proper V A) :
    send14 A (lift14 (plus14 Q P g) h) = send14 A (lift14 Q f) := by
  apply image_congr
  rintro ⟨i,j⟩ e
  exact congrArg (Prod.mk i) (d.liftOld (p.ends e).2)

theorem Pair14.partSend (d : Pair14 V P Q g f h k) (p : Proper V A) :
    send14 (part14 A P g) (lift14 (plus14 Q P g) h) =
    part14 (send14 A (lift14 Q f)) (plus14 P Q f) k := by
  ext ⟨x,y⟩
  rw [sendMem14,partMem14]
  constructor
  · rintro ⟨z,e,rfl⟩
    obtain ⟨i,mi,j,mj,b,rfl,rfl⟩ := partMem14.mp e
    exact ⟨i,mem_union.mpr (.inl mi),_,(d.liftMem (d.subP mj)).mpr mj,
      sendMem14.mpr ⟨_,b,rfl⟩,d.kP _ mi,(d.liftNew mj).symm⟩
  rintro ⟨i,mi,j,mj,e,rfl,rfl⟩
  obtain ⟨l,b,rfl⟩ := sendMem14.mp e
  have m := (oldPlus14 d.fo (p.ends b).1).mp mi
  have n := (d.liftMem (p.ends b).2).mp mj
  exact ⟨_,partMem14.mpr ⟨i,m,l,n,b,(d.kP _ m).symm,rfl⟩, d.liftNew n⟩

theorem Pair14.jump (d : Pair14 V P Q g f h k) :
    jump14 (plus14 Q P g) h =
    jump14 Q f ∪ part14 (jump14 Q f) (plus14 P Q f) k := by
  ext ⟨x,y⟩
  rw [jumpMem14,mem_union,jumpMem14,partMem14]
  constructor
  · rintro ⟨m,rfl⟩
    rcases mem_union.mp m with m | m
    · exact .inl ⟨m,(d.hQ _ m).symm⟩
    obtain ⟨i,mi,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_inter.mp mi
    exact .inr ⟨_,(newPlus14 d.subP d.fo b).mpr a,_,mem_union.mpr (.inl a),
      jumpMem14.mpr ⟨b,rfl⟩,(d.box i a b).symm,d.kP _ a⟩
  rintro (⟨m,rfl⟩|⟨i,mi,j,mj,e,rfl,rfl⟩)
  · exact ⟨mem_union.mpr (.inl m),d.hQ _ m⟩
  obtain ⟨b,rfl⟩ := jumpMem14.mp e
  have a := (oldPlus14 d.fo (d.subQ b)).mp mj
  rw [d.kP _ a]
  exact ⟨(newPlus14 d.subQ d.fs a).mpr b,d.box _ a b⟩

theorem Pair14.bond (d : Pair14 V P Q g f h k) (p : Proper V A) :
    redirected (copied A P g) (plus14 Q P g) h =
    copied (redirected A Q f) (plus14 P Q f) k := by
  rw [cop14,red14,red14,cop14,partUnion14,sendUnion14,d.sameSend p,d.partSend p,d.jump]
  ac_rfl

theorem Pair14.total (d : Pair14 V P Q g f h k) :
    (plus14 Q P g).image h = Q.image f ∪ (P ∩ Q).image (h ∘ g) := by
  rw [plus14,image_union,image_image,image_congr d.hQ]

theorem Pair14.erased (d : Pair14 V P Q g f h k) (m : l ∈ Q) :
    ((plus14 Q P g).erase l).image h =
    (Q.erase l).image f ∪ (P ∩ Q).image (h ∘ g) := by
  have n : l ∉ (P ∩ Q).image g :=
    fun e => disjoint_left.mp d.fs.dj (d.subQ m) (image_subset_image inter_subset_left e)
  have t : (plus14 Q P g).erase l = Q.erase l ∪ (P ∩ Q).image g := by
    ext i
    simp only [plus14,mem_erase,mem_union]
    grind
  have eq : (Q.erase l).image h = (Q.erase l).image f :=
    image_congr fun _ m => d.hQ _ (mem_erase.mp m).2
  rw [t,image_union,image_image,eq]

theorem Pair14.double (d : Pair14 V P Q g f h k) :
    (P ∩ Q).image (h ∘ g) = (Q ∩ P).image (k ∘ f) := by
  rw [inter_comm Q]
  exact image_congr fun _ m => d.box _ (mem_inter.mp m).1 (mem_inter.mp m).2

theorem crossNet14 (fr : FrameD F) (c : Cut F r w q a g) (d : Cut F r x l (!a) f)
    (s : Pair14 F.cells (segmentTo F a q) (segmentTo F (!a) l) g f h k) :
    duplicate (duplicate F a q g) (!a) l h = duplicate (duplicate F (!a) l f) a q k := by
  have L := cross14seg c (sub14 d.endMem)
  have R := cross14seg d (sub14 c.endMem)
  rw [Bool.not_not] at R
  apply fishEq14 a
  · simp only [dupCell14,L,R,s.total,s.sym.total]
    rw [s.double]
    ac_rfl
  · simp only [dupFill14,L,R,s.erased d.endMem,s.sym.erased c.endMem]
    rw [s.double]
    ac_rfl
  · have u := across14 (F:=duplicate F a q g) (a:=!a) (q:=l) (g:=h)
    have v := across14 (F:=F) (a:=!a) (q:=l) (g:=f)
    rw [Bool.not_not] at u v
    rw [u,along14,along14,v,L,R]
    exact s.bond (fr.sides a)
  rw [along14,across14,across14,along14,L,R]
  exact (s.sym.bond (fr.sides (!a))).symm

theorem freshBox14 (mp : P ⊆ V) (mq : Q ⊆ V) (fs : Fresh14 V P g)
    (ft : Fresh14 (V ∪ P.image g) (plus14 Q P g) h) :
    ∃ k, Pair14 V P Q g h h k ∧ Fresh14 (V ∪ Q.image h) (plus14 P Q h) k := by
  have fh : Fresh14 (V ∪ P.image g) Q h := ft.shrink subset_union_left (Subset.refl _)
  have fo : Fresh14 V Q h := fh.shrink (Subset.refl _) subset_union_left
  have fg := revFresh14 fs fh
  let k := fun y => if y ∈ P then g y else h (g (Function.invFunOn h (↑Q : Set Cell) y))
  have kp : ∀ x ∈ P, k x=g x := by intro x m; exact ite_eq_left m
  have box : ∀ x ∈ P, x ∈ Q → h (g x)=k (h x) := by
    intro x m n
    have t : h x ∉ P := fun a => fo.free x n (mp a)
    simp [k,t,fo.inj.leftInvOn_invFunOn n]
  have more : ∀ x ∈ P, x ∈ Q → h (g x) ∉ V ∪ P.image g :=
    fun _ m n => ft.free _ ((newPlus14 mq fs m).mpr n)
  refine ⟨k,⟨mp,mq,fs,fo,fun _ _ => rfl,kp,box⟩,⟨?_,?_⟩⟩
  · intro i mi j mj eq
    rcases mem_union.mp mi with mi | mi <;> rcases mem_union.mp mj with mj | mj
    · rw [kp _ mi,kp _ mj] at eq
      exact fs.inj mi mj eq
    · obtain ⟨u,m,rfl⟩ := mem_image.mp mj
      obtain ⟨n,p⟩ := mem_inter.mp m
      rw [kp _ mi,← box _ p n] at eq
      exact (more u p n (mem_union.mpr (.inr (eq ▸ mem_image_of_mem _ mi)))).elim
    · obtain ⟨u,m,rfl⟩ := mem_image.mp mi
      obtain ⟨n,p⟩ := mem_inter.mp m
      rw [kp _ mj,← box _ p n] at eq
      exact (more u p n (mem_union.mpr (.inr (eq.symm ▸ mem_image_of_mem _ mj)))).elim
    obtain ⟨u,m,rfl⟩ := mem_image.mp mi
    obtain ⟨v,n,rfl⟩ := mem_image.mp mj
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨c,d⟩ := mem_inter.mp n
    rw [← box _ b a,← box _ d c] at eq
    exact congrArg h (fs.inj b d (ft.inj ((newPlus14 mq fs b).mpr a)
      ((newPlus14 mq fs d).mpr c) eq))
  intro i mi
  rcases mem_union.mp mi with mi | mi
  · rw [kp _ mi]; exact fg.free i mi
  obtain ⟨u,m,rfl⟩ := mem_image.mp mi
  obtain ⟨n,p⟩ := mem_inter.mp m
  rw [← box _ p n]
  intro e
  rcases mem_union.mp e with e | e
  · exact more u p n (mem_union.mpr (.inl e))
  obtain ⟨v,t,eq⟩ := mem_image.mp e
  have ev := ft.inj (show v ∈ plus14 Q P g from mem_union.mpr (.inl t))
    ((newPlus14 mq fs p).mpr n) eq
  exact fs.free _ p (ev ▸ mq t)

theorem swapCross14 (fr : FrameD F) (c : Cut F r w q a g)
    (hx : x ∈ stems F) (gx : Back F r a x)
    (v : duplicateAt (duplicate F a q g) H x z (!a)) :
    ∃ Z, duplicateAt F Z x z (!a) ∧ duplicateAt Z H w (g q) a := by
  obtain ⟨l,ml,tl⟩ := backToStart c.ok (cellOf hx) a
  obtain ⟨i,m,t,h,inj,dj,e,k⟩ := v
  rw [Bool.not_not] at m t
  obtain ⟨mr,tr⟩ := alongRoot14 c ml tl
  have eq := pred14 ((c.frame fr).sides _) m t mr tr
  subst i H z
  have fo := fresh14 inj dj
  rw [cross14seg c (mem_sdiff.mp ml).1] at fo
  obtain ⟨k,d,fk⟩ := freshBox14 sub14 sub14 c.fs14 fo
  have b : Cut F r x l (!a) h := ⟨c.ok,by simpa using ml,by simpa using tl,hx,
    by simpa using gx,d.fo.inj,d.fo.dj⟩
  refine ⟨_,b.du14,?_⟩
  rw [crossNet14 fr c b d]
  obtain ⟨mt,tt⟩ := alongRoot14 b c.tip c.path
  have s := cross14seg b (sub14 c.endMem)
  rw [Bool.not_not] at s
  rw [← s] at fk
  exact ⟨q,mt,tt,k,fk.inj,fk.dj,rfl,(d.kP _ c.endMem).symm⟩

def operation14 (F G : Fish) (w y : Cell) (d : Dir) : Prop :=
  match d with
  | .N => y ∉ F.cells ∧ G=single F w y true
  | .E => y ∉ F.cells ∧ G=single F w y false
  | .W => duplicateAt F G w y true
  | .S => duplicateAt F G w y false

theorem opPos14 : operation14 F G w y (posD a) ↔ y ∉ F.cells ∧ G=single F w y a := by
  cases a <;> rfl

theorem opNeg14 : operation14 F G w y (negD (!a)) ↔ duplicateAt F G w y a := by
  cases a <;> rfl

theorem eachD14 (d : Dir) : (∃ a, d=posD a) ∨ (∃ a, d=negD (!a)) := by
  cases d
  · exact .inl ⟨true,rfl⟩
  · exact .inl ⟨false,rfl⟩
  · exact .inr ⟨false,rfl⟩
  exact .inr ⟨true,rfl⟩

theorem singComm14 :
    single (single F w y a) x z b = single (single F x z b) w y a := by
  cases a <;> cases b <;> simp [single,insert_comm]

theorem ops14 (p : Correct F r) (fr : FrameD F) (hw : w ∈ stems F) (hx : x ∈ stems F)
    (d e : Dir) (gw : Gap F r w d) (gx : Gap F r x e) (ne : w=x→d≠e)
    (u : operation14 F G w y d) (v : operation14 G H x z e) :
    ∃ Z, operation14 F Z x z e ∧ operation14 Z H w y d := by
  rcases eachD14 d with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases eachD14 e with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp only [opPos14,opNeg14,gapNeg] at u v gw gx ⊢
  · obtain ⟨hy,rfl⟩ := u
    obtain ⟨hz,rfl⟩ := v
    rw [singleCells,mem_insert,not_or] at hz
    exact ⟨_,⟨hz.2,rfl⟩,by rw [singleCells,mem_insert,not_or]; exact ⟨Ne.symm hz.1,hy⟩,singComm14⟩
  · obtain ⟨hy,rfl⟩ := u
    exact (mix14 p hx hy).mp v
  · obtain ⟨hz,rfl⟩ := v
    obtain ⟨q,g,c,rfl,rfl⟩ := cut14 p hw gw u
    have m : z ∉ F.cells := fun t => hz (old14 t)
    exact ⟨_,⟨m,rfl⟩,(mix14 p hw m).mpr ⟨_,c.du14,hz,rfl⟩⟩
  obtain ⟨q,g,c,rfl,rfl⟩ := cut14 p hw gw u
  by_cases k : a=b
  · subst b
    exact swapSame14 fr c hx gx (fun t => ne t rfl) v
  have t : b=(!a) := by cases a <;> cases b <;> simp_all
  subst b
  rw [Bool.not_not] at gx
  exact swapCross14 fr c hx gx v



-- Compare distinct choices of temporary names on the finite set used so far.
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

theorem Names14.segment (p : Names14 F G g) (d : FrameD F)
    (hq : q ∈ F.cells) (a : Bool) :
    (segmentTo F a q).image g=segmentTo G a (g q) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨p.maps (sub14 hx),p.walk (mem_filter.mp hx).2⟩
  intro h
  obtain ⟨hz,k⟩ := mem_filter.mp h
  rw [←p.cells] at hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,l,r⟩ := p.trace d hx k
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,p.inj hy hq l ▸ r⟩)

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

theorem Names14.old (p : Names14 F G g) (d : FrameD F) (c : Correct F r)
    (u : Set.EqOn f g (↑F.cells : Set Cell)) : rename f F=G := by
  have edge (b : Bool) : (bonds F b).image (Prod.map f f)=bonds G b := by
    rw [←p.edges]
    refine image_congr ?_
    rintro ⟨x,y⟩ e
    obtain ⟨hx,hy⟩ := (d.sides b).ends e
    exact Prod.ext (u hx) (u hy)
  refine fishEq14 true ((image_congr u).trans p.cells) (Eq.trans ?_ p.filled)
    (edge true) (edge false)
  exact image_congr (fun _ h => u (c.inside h))

theorem Names14.adjoin (p : Names14 F G g) (d : FrameD F) (c : Correct F r)
    (hw : w ∈ F.cells) (a : Bool) (hy : y ∉ F.cells) (hz : z ∉ G.cells) :
    ∃ f, Names14 (single F w y a) (single G (g w) z a) f ∧
      Set.EqOn f g (↑F.cells : Set Cell) ∧ f y=z := by
  let f := Function.update g y z
  have u : Set.EqOn f g (↑F.cells : Set Cell) :=
    fun x h => Function.update_of_ne (show x≠y from fun e => hy (e ▸ (show x ∈ F.cells from h))) _ _
  have t : f y=z := Function.update_self _ _ _
  refine ⟨f,⟨?_,?_⟩,u,t⟩
  · rw [singleCells]
    intro x hx v hv e
    rcases mem_insert.mp hx with rfl|i <;> rcases mem_insert.mp hv with rfl|j
    · rfl
    · rw [t,u j] at e
      exact (hz (e.symm ▸ p.maps j)).elim
    · rw [t,u i] at e
      exact (hz (e ▸ p.maps i)).elim
    rw [u i,u j] at e
    exact p.inj i j e
  rw [← p.old d c u]
  cases a <;> simp [rename,single,image_insert,u hw,t]


-- Assign each copied cell to the corresponding copy in the other drawing.
theorem Names14.extend (p : Names14 F G g) (l : Fresh14 F.cells P f)
    (r : Fresh14 G.cells (P.image g) h) (s : P ⊆ F.cells) :
    ∃ k, Set.InjOn k (↑(F.cells ∪ P.image f) : Set Cell) ∧
      Set.EqOn k g (↑F.cells : Set Cell) ∧ ∀ x ∈ P, k (f x)=h (g x) := by
  let k := fun x => if x ∈ F.cells then g x else h (g (Function.invFunOn f (↑P : Set Cell) x))
  have old : Set.EqOn k g (↑F.cells : Set Cell) := fun _ t => ite_eq_left t
  have new (x) (hx : x ∈ P) : k (f x)=h (g x) := by
    simp [k,l.free x hx,l.inj.leftInvOn_invFunOn hx]
  have sep {x y} (hx : x ∈ F.cells) (hy : y ∈ P.image f) : k x ≠ k y := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [old hx,new _ hz]
    exact fun e => r.free _ (mem_image_of_mem _ hz) (e ▸ p.maps hx)
  refine ⟨k,?_,old,new⟩
  intro x mx y my e
  rcases mem_union.mp mx with i|i <;> rcases mem_union.mp my with j|j
  · rw [old i,old j] at e
    exact p.inj i j e
  · exact (sep i j e).elim
  · exact (sep j i e.symm).elim
  obtain ⟨x,hx,rfl⟩ := mem_image.mp i
  obtain ⟨y,hy,rfl⟩ := mem_image.mp j
  rw [new _ hx,new _ hy] at e
  exact congrArg f (p.inj (s hx) (s hy) (r.inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e))

theorem Names14.part (p : Names14 F G g) (s : P ⊆ F.cells) (hx : x ∈ F.cells) :
    g x ∈ P.image g ↔ x ∈ P := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro h
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact p.inj (s hy) hx e ▸ hy

theorem Names14.erase (p : Names14 F G g) (s : P ⊆ F.cells) (hq : q ∈ F.cells) :
    (P.erase q).image g=(P.image g).erase (g q) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun e => ne (p.inj (s m) hq e),mem_image_of_mem _ m⟩
  intro h
  obtain ⟨ne,m⟩ := mem_erase.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_erase.mpr ⟨mt (congrArg g) ne,hx⟩)


variable {k : Cell → Cell}

theorem Names14.copy (p : Names14 F G g) (d : FrameD F) (s : P ⊆ F.cells)
    (old : Set.EqOn k g (↑F.cells : Set Cell)) (new : ∀ x ∈ P, k (f x)=h (g x))
    (b : Bool) :
    (copied (bonds F b) P f).image (Prod.map k k) =
      copied (bonds G b) (P.image g) h := by
  rw [←p.edges b,copied,copied,image_union,filter_image,image_image,image_image]
  congr 1
  · refine image_congr ?_
    rintro ⟨x,y⟩ e
    obtain ⟨i,j⟩ := (d.sides b).ends e
    exact Prod.ext (old i) (old j)
  have filt : ((bonds F b).filter fun e => e.1 ∈ P ∧ e.2 ∈ P) =
      ((bonds F b).filter fun e => (Prod.map g g e).1 ∈ P.image g ∧ (Prod.map g g e).2 ∈ P.image g) := by
    refine filter_congr ?_
    rintro ⟨x,y⟩ e
    obtain ⟨i,j⟩ := (d.sides b).ends e
    exact and_congr (p.part s i).symm (p.part s j).symm
  rw [←filt]
  refine image_congr ?_
  rintro ⟨x,y⟩ e
  obtain ⟨_,hx,hy⟩ := mem_filter.mp e
  exact Prod.ext (new x hx) (new y hy)

theorem Names14.redirect (p : Names14 F G g) (d : FrameD F) (s : P ⊆ F.cells)
    (old : Set.EqOn k g (↑F.cells : Set Cell)) (new : ∀ x ∈ P, k (f x)=h (g x))
    (b : Bool) :
    (redirected (bonds F b) P f).image (Prod.map k k) =
      redirected (bonds G b) (P.image g) h := by
  rw [←p.edges b,redirected,redirected,image_union,image_image,image_image,image_image,image_image]
  congr 1
  · refine image_congr ?_
    rintro ⟨x,y⟩ e
    obtain ⟨i,j⟩ := (d.sides b).ends e
    refine Prod.ext (old i) ?_
    change k (if y ∈ P then f y else y) = if g y ∈ P.image g then h (g y) else g y
    by_cases m : y ∈ P
    · rw [ite_eq_left m,ite_eq_left ((p.part s j).mpr m),new _ m]
    rw [ite_eq_right m,ite_eq_right (mt (p.part s j).mp m),old j]
  exact image_congr fun _ m => Prod.ext (new _ m) (old (s m))


theorem Names14.duplicate (p : Names14 F G g) (d : FrameD F) (c : Correct F r)
    (hq : q ∈ F.cells) (l : Fresh14 F.cells (segmentTo F a q) f)
    (u : Fresh14 G.cells (segmentTo G a (g q)) h) :
    ∃ k, Names14 (duplicate F a q f) (duplicate G a (g q) h) k ∧
      Set.EqOn k g (↑F.cells : Set Cell) ∧ k (f q)=h (g q) := by
  have seg := p.segment d hq a
  rw [←seg] at u
  obtain ⟨k,inj,old,new⟩ := p.extend l u sub14
  refine ⟨k,⟨inj,?_⟩,old,new _ (last14 hq a)⟩
  have imgs (R : Finset Cell) (s : R ⊆ segmentTo F a q) :
      (R.image f).image k=(R.image g).image h := by
    rw [image_image,image_image]
    exact image_congr fun _ m => new _ (s m)
  have cs : F.cells.image k=G.cells := (image_congr old).trans p.cells
  have fs : F.filled.image k=G.filled :=
    (image_congr fun _ m => old (c.inside m)).trans p.filled
  have ce := imgs _ (Finset.Subset.refl (segmentTo F a q))
  have fe := imgs _ (erase_subset q (segmentTo F a q))
  rw [p.erase sub14 hq] at fe
  have al := p.copy d sub14 old new a
  have tr := p.redirect d sub14 old new (!a)
  rw [seg] at al tr ce fe
  cases a <;> simp [rename,Audit.A8255.duplicate,image_union,cs,fs,ce,fe,al] <;> exact tr


theorem Names14.split (p : Names14 F G g) (d : FrameD F) (u : FrameD G)
    (c : Correct F r) (e : duplicateAt F Z w y a) (t : duplicateAt G H (g w) z a) :
    ∃ k, Names14 Z H k ∧ Set.EqOn k g (↑F.cells : Set Cell) ∧ k y=z := by
  obtain ⟨q,hq,path,f,j,l,rfl,rfl⟩ := e
  obtain ⟨v,hv,run,h,i,m,rfl,rfl⟩ := t
  have eq := pred14 (u.sides _) hv run (p.root d hq) (p.walk path)
  subst v
  exact p.duplicate d c (mem_sdiff.mp hq).1 (fresh14 j l) (fresh14 i m)

def sceneNames14 (T : Trace) (t u : Scene) :=
  ∃ g, Names14 t.net u.net g ∧ ∀ v ∈ T, g (t.cell v)=u.cell v

theorem stepNames14 {t' u' : Scene} (d : FrameD t.net) (l : FrameD u.net)
    (c : StateD T t r) (hv : v ∈ T) (p : sceneNames14 T t u)
    (m : moveD t t' v e) (n : moveD u u' v e) :
    sceneNames14 (insert (v++[e]) T) t' u' := by
  obtain ⟨g,s,a⟩ := p
  obtain ⟨y,ty,my⟩ := m
  obtain ⟨z,uz,nz⟩ := n
  rw [←a v hv] at nz
  have h := cellOf (c.bij.mapsTo hv)
  suffices ∃ k, Names14 t'.net u'.net k ∧ Set.EqOn k g (↑t.net.cells : Set Cell) ∧ k y=z by
    obtain ⟨k,r,old,new⟩ := this
    refine ⟨k,r,?_⟩
    intro w hw
    rw [ty,uz]
    by_cases q : w=v++[e]
    · simp [q,new]
    have t := (mem_insert.mp hw).resolve_left q
    rw [Function.update_of_ne q,Function.update_of_ne q,old (cellOf (c.bij.mapsTo t)),a w t]
  cases e
  · change y ∉ t.net.cells ∧ t'.net=single t.net (t.cell v) y true at my
    change z ∉ u.net.cells ∧ u'.net=single u.net (g (t.cell v)) z true at nz
    rw [my.2,nz.2]
    exact s.adjoin d c.ok h true my.1 nz.1
  · change y ∉ t.net.cells ∧ t'.net=single t.net (t.cell v) y false at my
    change z ∉ u.net.cells ∧ u'.net=single u.net (g (t.cell v)) z false at nz
    rw [my.2,nz.2]
    exact s.adjoin d c.ok h false my.1 nz.1
  · exact s.split (a:=false) d l c.ok my nz
  exact s.split (a:=true) d l c.ok my nz


theorem sameRuns14 {R : Quad} {L : List Route}
    (m : initialD R L t) (n : runD firstScene L u) :
    sceneNames14 ([]::L).toFinset t u := by
  induction L using List.reverseRecOn generalizing t u with
  | nil =>
    have h : t=firstScene := m.2
    change u=firstScene at n
    subst t u
    exact ⟨id,⟨Set.injOn_of_injective Function.injective_id,by simp [rename,firstScene,seed]⟩,
      fun _ _ => rfl⟩
  | append_singleton L z ih =>
    obtain ⟨⟨B,o⟩,run⟩ := m
    obtain ⟨s,prev,last⟩ := (runAppend _ L [z] _).mp run
    obtain ⟨l,other,step⟩ := (runAppend _ L [z] _).mp n
    obtain ⟨v,e,w,rfl,k,h⟩ := last
    change t=w at h
    subst w
    obtain ⟨v',e',w,q,k',h⟩ := step
    change u=w at h
    subst w
    obtain ⟨rfl,eq⟩ := List.append_inj' q (by simp)
    obtain rfl := List.cons.inj eq |>.1
    have order : orderD R (L++(v++[e])::B) := by simpa using o
    have init : initialD R L s := ⟨⟨_,order⟩,prev⟩
    have ini : initialD R L l := ⟨⟨_,order⟩,other⟩
    obtain ⟨r,c⟩ := atStage init
    rw [show ([]::(L++[v++[e]])).toFinset = insert (v++[e]) ([]::L).toFinset by ext;simp;tauto]
    exact stepNames14 (framesAt init) (framesAt ini) c
      (List.mem_toFinset.mpr (order.2.2 L B v e rfl)) (ih init other) k k'

theorem Names14.presents (p : Names14 F G g) (m : presents G H) : presents F H := by
  obtain ⟨h,i,rfl⟩ := m
  refine ⟨h ∘ g,i.comp p.inj (fun _ m => p.maps m),?_⟩
  rw [←p.eq]
  simp only [rename,image_image]
  rfl

theorem same14 :
    ∀ n, ∀ q ∈ qtrees n, ∀ L F G, resultD q L F → resultD q L G → F=G := by
  rintro n q _ L F G ⟨o,b,t,m,p⟩ ⟨_,c,u,l,k⟩
  have h : initialD q L t := ⟨⟨[],by simpa using o⟩,m⟩
  obtain ⟨_,r,_⟩ := sameRuns14 h l
  exact canon14 (framesAt h) b c p (r.presents k)


open Audit.A8255 Finset
open scoped Classical

def ready15 (P : List Route) (z : Route) :=
  ∀ p d, z = p++[d] → p ∈ []::P

def deps15 (P L : List Route) :=
  ∀ A B p d, L=A++(p++[d])::B → p ∈ []::(P++A)

theorem cons15 (P L : List Route) (u : Route) :
    deps15 P (u::L) ↔ ready15 P u ∧ deps15 (P++[u]) L := by
  constructor
  · intro h
    refine ⟨fun p d e => ?_,fun A B p d e => ?_⟩
    · simpa using h [] L p d (by simp [e])
    simpa using h (u::A) B p d (by simp [←e])
  rintro ⟨r,s⟩ A B p d eq
  cases A with
  | nil =>
    obtain ⟨e,_⟩ := List.cons.inj eq
    simpa using r p d e
  | cons a A =>
    obtain ⟨rfl,e⟩ := List.cons.inj eq
    simpa using s A B p d e

theorem append15 (P A B : List Route) :
    deps15 P (A++B) ↔ deps15 P A ∧ deps15 (P++A) B := by
  induction A generalizing P with
  | nil => simp [deps15]
  | cons u A ih =>
    rw [List.cons_append,cons15,ih,cons15,and_assoc]
    simp

theorem permParents15 {P Q L : List Route} (m : ∀ z, z ∈ P ↔ z ∈ Q) :
    deps15 P L → deps15 Q L := by
  intro h A B p d eq
  simpa only [List.mem_cons,List.mem_append,m] using h A B p d eq

theorem exchange15 {Q : Quad} {P L : List Route} {u v : Route}
    (o : orderD Q (P++u::v::L)) (r : ready15 P v) :
    orderD Q (P++v::u::L) := by
  have e := ((List.Perm.swap v u L).append_left P).cons ([] : Route)
  have d : deps15 [] (P++u::v::L) := by simpa [deps15] using o.2.2
  rw [append15,cons15,cons15] at d
  have f : deps15 [] (P++v::u::L) := by
    rw [append15,cons15,cons15]
    refine ⟨d.1,by simpa using r,?_,?_⟩
    · intro a b t
      have m := d.2.1 a b t
      simp at m ⊢
      tauto
    refine permParents15 ?_ d.2.2.2
    intro z
    simp
    tauto
  refine ⟨e.nodup_iff.mp o.1,?_,by simpa [deps15] using f⟩
  rw [← o.2.1]
  ext z
  rw [List.mem_toFinset,List.mem_toFinset]
  exact e.mem_iff.symm

def switches15 (Q : Quad) : Prop :=
  ∀ {A B : List Route} {u v : Route} {s : Scene},
    orderD Q (A++u::v::B) → orderD Q (A++v::u::B) →
    runD firstScene (A++u::v::B) s → runD firstScene (A++v::u::B) s

theorem moveFirst15 {Q : Quad} (sw : switches15 Q) {s : Scene}
    {P A B : List Route} {v : Route} (r : ready15 P v)
    (o : orderD Q (P++(A++v::B))) (h : runD firstScene (P++(A++v::B)) s) :
    orderD Q (P++v::(A++B)) ∧ runD firstScene (P++v::(A++B)) s := by
  induction A using List.reverseRecOn generalizing B with
  | nil => exact ⟨o,h⟩
  | append_singleton A u ih =>
    have r' : ready15 (P++A) v := by
      intro p d eq
      have q := r p d eq
      simp at q ⊢
      tauto
    have o' : orderD Q ((P++A)++u::v::B) := by simpa using o
    have w := exchange15 o' r'
    have g := sw o' w (s:=s) (by simpa using h)
    simpa using ih (B:=u::B) (by simpa using w) (by simpa using g)

theorem orderPerm15 {Q : Quad} {L K : List Route} (a : orderD Q L) (b : orderD Q K) :
    L.Perm K := by
  apply List.Perm.cons_inv (a:= ([] : Route))
  apply (List.perm_ext_iff_of_nodup a.1 b.1).mpr
  intro z
  rw [←List.mem_toFinset,a.2.1,←b.2.1,List.mem_toFinset]

theorem sorted15 {Q : Quad} (sw : switches15 Q) {s : Scene} {P L K : List Route}
    (a : orderD Q (P++L)) (b : orderD Q (P++K))
    (h : runD firstScene (P++L) s) : runD firstScene (P++K) s := by
  induction K generalizing P L with
  | nil =>
    have eq := (orderPerm15 a b).length_eq
    simp at eq
    subst L
    exact h
  | cons v K ih =>
    have perm : L.Perm (v::K) := (List.perm_append_left_iff P).mp (orderPerm15 a b)
    obtain ⟨A,B,rfl⟩ := List.append_of_mem (perm.mem_iff.mpr List.mem_cons_self)
    have r : ready15 P v := fun p d e => b.2.2 P K p d (by rw [e])
    obtain ⟨o,w⟩ := moveFirst15 sw r a h
    simpa using ih (L:=A++B) (P:=P++[v]) (by simpa using o) (by simpa using b)
      (by simpa using w)

theorem list15 (sw : ∀ n, ∀ Q ∈ qtrees n, switches15 Q)
    (same : ∀ n, ∀ q ∈ qtrees n, ∀ L F G, resultD q L F → resultD q L G → F=G) :
    Audit.A8255.claim_15 := by
  intro n Q hq L K F G a b
  obtain ⟨p,t,s,h,f⟩ := a
  exact same n Q hq K F G ⟨b.1,t,s,sorted15 (sw n Q hq) (P:=[]) p b.1 h,f⟩ b


theorem unpack14R (t u : Scene) (w : Route) (d : Dir) :
    moveD t u w d ↔ ∃ y, u.cell=Function.update t.cell (w++[d]) y ∧
      operation14 t.net u.net (t.cell w) y d := by
  cases d <;> rfl

theorem runSwap14R (ops : ∀ {F G H : Fish} {r : Guide} {w x y z : Cell},
    Correct F r → FrameD F → w ∈ stems F → x ∈ stems F →
    ∀ d e, Gap F r w d → Gap F r x e → (w=x → d≠e) →
    operation14 F G w y d → operation14 G H x z e →
    ∃ Z, operation14 F Z x z e ∧ operation14 Z H w y d) (Q : Quad) :
    switches15 Q := by
  intro A B u v s o o' run
  obtain ⟨t,h,m⟩ := (runAppend _ _ _ _).mp run
  obtain ⟨p,d,a,rfl,m₁,m⟩ := m
  obtain ⟨q,e,b,rfl,m₂,tail⟩ := m
  have beginD : initialD Q A t := ⟨⟨_,o⟩,h⟩
  obtain ⟨r,st⟩ := atStage beginD
  have hp := List.mem_toFinset.mpr (o.2.2 A _ p d rfl)
  have hq := List.mem_toFinset.mpr (o'.2.2 A _ q e rfl)
  have a1 : goodRoute (p++[d]) := by apply codeGood Q; rw [← o.2.1]; simp
  have a2 : goodRoute (q++[e]) := by apply codeGood Q; rw [← o.2.1]; simp
  have gap := st.gaps _ hp d (allowedOfGood a1) (orderMissing o)
  have gap' := st.gaps _ hq e (allowedOfGood a2) (orderMissing o')
  have np : p ≠ q++[e] := fun eq => orderMissing o' (eq ▸ hp)
  have nq : q ≠ p++[d] := fun eq => orderMissing o (eq ▸ hq)
  have diff : p++[d] ≠ q++[e] := by
    have nd : (([]::A)++(p++[d])::(q++[e])::B).Nodup := o.1
    exact fun eq => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      (List.mem_cons.mpr (.inl eq))
  have ne (w : t.cell p=t.cell q) (eq : d=e) : False :=
    diff (by rw [st.bij.injOn hp hq w,eq])
  obtain ⟨y,ay,h₁⟩ := (unpack14R _ _ _ _).mp m₁
  obtain ⟨z,bz,h₂⟩ := (unpack14R _ _ _ _).mp m₂
  rw [ay,Function.update_of_ne nq] at h₂
  obtain ⟨Z,opv,opu⟩ := ops st.ok (framesAt beginD) (st.bij.mapsTo hp) (st.bij.mapsTo hq)
    d e gap gap' ne h₁ h₂
  let c : Scene := ⟨Z,Function.update t.cell (q++[e]) z⟩
  have first : moveD t c q e := (unpack14R _ _ _ _).mpr ⟨z,rfl,opv⟩
  have second : moveD c b p d := by
    apply (unpack14R _ _ _ _).mpr
    refine ⟨y,?_,?_⟩
    · rw [bz,ay]
      funext w
      by_cases wp : w = p++[d]
      · subst w; simp [c,diff]
      by_cases wq : w = q++[e]
      · subst w; simp [c,diff.symm]
      simp [c,wp,wq]
    simpa [c,np] using opu
  exact (runAppend _ _ _ _).mpr ⟨t,h,q,e,c,rfl,first,p,d,b,rfl,second,tail⟩

theorem final14R (sw : ∀ n, ∀ Q ∈ qtrees n, switches15 Q)
    (same : ∀ n, ∀ q ∈ qtrees n, ∀ L F G, resultD q L F → resultD q L G → F=G) :
    Audit.A8255.claim_14 := by
  intro n Q hq A B u v F G a _ b
  obtain ⟨o,t,s,h,f⟩ := a
  exact same n Q hq _ F G ⟨b.1,t,s,sw n Q hq o b.1 h,f⟩ b

theorem fullSwitch14 : ∀ n, ∀ Q ∈ qtrees n, switches15 Q := fun _ Q _ => runSwap14R ops14 Q
-- [REPAIR] SAFE_GENERALIZATION L690: For claim 14 the explicit requirement of two or more leaves follows from the two legal orders. Neither u nor v can be an ancestor of the other, so their disjoint finite subtrees each have a leaf.
theorem prove_claim_14 : Audit.A8255.claim_14 := final14R fullSwitch14 same14
-- [REPAIR] SAFE_GENERALIZATION L718: For claim 15 equality is proved without imposing size n separately on the two outputs. This includes all outputs of size n. Each of the n minus one moves increases free right edges by one since copying k cells adds 2k minus one bonds.
theorem prove_claim_15 : Audit.A8255.claim_15 := list15 fullSwitch14 same14

end Sub.S10430
