import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10344

open Audit.A8255 Finset
open scoped Classical

variable {F G : Fish} {a b : Bool} {x y z w q : Cell} {g : Cell → Cell}

theorem paint_splitB (a b : Bool) : a = b ∨ a = (!b) := by cases a <;> cases b <;> decide

theorem paint_singleEdge :
    (x,z) ∈ bonds (single F w y a) b ↔
      (x,z) ∈ bonds F b ∨ b=a ∧ x=w ∧ z=y := by
  cases a <;> cases b <;> simp [bonds,single,or_comm]

theorem paint_singleCells : (single F w y a).cells = insert y F.cells := by cases a <;> rfl

theorem paint_along {u v : Cell} :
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

theorem paint_across {u v : Cell} :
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

variable {v : Route} {e : Dir}

theorem paint_runAppend (t : Scene) (A B : List Route) (u : Scene) :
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

theorem paint_orderMissing {Q : Quad} {A B : List Route}
    (o : orderD Q (A++(v++[e])::B)) : v++[e] ∉ ([]::A).toFinset := by
  have nd : (([]::A)++(v++[e])::B).Nodup := o.1
  intro a
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_toFinset.mp a) _ List.mem_cons_self rfl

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
    rw [paint_singleCells]; exact subset_insert _ _
  have fresh : y ∈ (single F w y a).cells := by rw [paint_singleCells]; simp
  refine ⟨s,⟨by rw [f]; exact p.fill.trans sub,?_⟩,?_,old,?_,?_⟩
  · intro b x z e
    rcases paint_singleEdge.mp e with t|⟨eq,ex,ez⟩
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
    rcases paint_splitB b a with eq|eq
    · subst b
      rcases paint_along.mp e with t|⟨i,hi,j,hj,_,rfl,rfl⟩
      · exact stay _ _ _ t
      exact ⟨copiedCell _ hi,copiedCell _ hj,(parallel _ hi).trans (parallel _ hj).symm⟩
    subst b
    rcases paint_across.mp e with ⟨t,_⟩|⟨j,hj,t,rfl⟩|⟨hz,rfl⟩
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
  rcases paint_splitB b a with eq|eq <;> subst b
  · exact parallel _ corner
  exact (h hb).elim


structure TaggedD (T : Trace) (t : Scene) (r : PaintD) : Prop where
  ok : UniformD t.net r
  cell : ∀ u ∈ T, t.cell u ∈ stems t.net
  color : ∀ b, ∀ u ∈ T, creatorD b u → r b (t.cell u) = u

variable {T : Trace} {t l : Scene}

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
    obtain ⟨l,prior,last⟩ := (paint_runAppend _ A [z] _).mp run
    obtain ⟨r,inv⟩ := ih (t:=l) ⟨⟨z::B,o⟩,prior⟩
    obtain ⟨p,d,t',rfl,m,endEq⟩ := last
    change t=t' at endEq
    subst t'
    have hp := o.2.2 A B p d rfl
    have same : ([]::(A++[p++[d]])).toFinset =
        insert (p++[d]) ([]::A).toFinset := by ext; simp; tauto
    rw [same]
    exact inv.add (List.mem_toFinset.mpr hp) (paint_orderMissing o) m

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

variable {W : Tree} {Q : Cell} {c : Word → Cell}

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

theorem prove_claim_18 : Audit.A8255.claim_18 := by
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

end Sub.S10344
