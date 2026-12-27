import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10363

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

theorem prove_claim_11 : Audit.A8255.claim_11 := by
  intro n Q _ A B o
  refine ⟨realizableRun o,?_⟩
  intro t h
  have valid : initialD Q A t := ⟨⟨B,o⟩,h⟩
  obtain ⟨r,st⟩ := atStage valid
  exact realizeD (framesAt valid) st.ok

end Sub.S10363
