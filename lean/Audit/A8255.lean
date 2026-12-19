import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8255

open Finset
open scoped Classical

-- A cell is named canonically by ALL the paths from the head to
-- that cell. Coincident cells on different sheets are not identified.
-- true goes northeast (N), false southeast (E).
abbrev Cell := Finset (List Bool)
abbrev Bonds := Finset (Cell × Cell)
def headCell : Cell := {[]}
def pushName (b : Bool) (u : Cell) : Cell := u.image (fun p => p ++ [b])
def joinName (u v : Cell) := pushName false u ∪ pushName true v

structure Fish where
  cells : Finset Cell
  up : Bonds
  down : Bonds
  filled : Finset Cell

def src (s : Bonds) := s.image Prod.fst
def dst (s : Bonds) := s.image Prod.snd
def seed : Fish := ⟨{headCell},∅,∅,∅⟩
def upper (f : Fish) (x : Cell) : Fish :=
  let y := pushName true x
  ⟨insert y f.cells,insert (x,y) f.up,f.down,f.filled⟩
def lower (f : Fish) (x : Cell) : Fish :=
  let y := pushName false x
  ⟨insert y f.cells,f.up,insert (x,y) f.down,f.filled⟩
def glue (f : Fish) (c u v : Cell) : Fish :=
  let y := joinName u v
  ⟨insert y f.cells,insert (v,y) f.up,insert (u,y) f.down,insert c f.filled⟩

-- In (A3) exactly the internal right corner of c is filled.
inductive Built : Fish → Prop where
  | one : Built seed
  | N {f : Fish} {x : Cell} : Built f → x ∈ f.cells →
      x ∉ src f.up → pushName true x ∉ f.cells → Built (upper f x)
  | E {f : Fish} {x : Cell} : Built f → x ∈ f.cells →
      x ∉ src f.down → pushName false x ∉ f.cells → Built (lower f x)
  | NE {f : Fish} {c u v : Cell} : Built f →
      c ∈ f.cells → u ∈ f.cells → v ∈ f.cells → (c,u) ∈ f.up → (c,v) ∈ f.down →
      u ∉ src f.down → v ∉ src f.up → c ∉ f.filled →
      joinName u v ∉ f.cells → Built (glue f c u v)

def tails (f : Fish) := f.cells \ (src f.up ∪ src f.down)
def branches (f : Fish) := (src f.up ∩ src f.down) \ f.filled
def stems (f : Fish) := f.cells \ f.filled
def sizeF (f : Fish) :=
  (f.cells \ src f.up).card + (f.cells \ src f.down).card - 1
def fishOf (n : ℕ) := {f : Fish | Built f ∧ sizeF f=n}
def reflect (x : Cell) : Cell := x.image (List.map Bool.not)
def reflected (s : Bonds) : Bonds := s.image (Prod.map reflect reflect)
def mirror (f : Fish) : Fish :=
  ⟨f.cells.image reflect,reflected f.down,reflected f.up,f.filled.image reflect⟩
def flipPoint (v : Fish × Cell) := (mirror v.1, reflect v.2)
def withStem (n : ℕ) := {v : Fish × Cell | v.1 ∈ fishOf n ∧ v.2 ∈ stems v.1}
def withTail (n : ℕ) := {v : Fish × Cell | v.1 ∈ fishOf n ∧ v.2 ∈ tails v.1}

-- Maximal strips are indexed by their first cell. A descending
-- strip starts at the top, an ascending strip at the bottom.
def bonds (f : Fish) (b : Bool) := if b then f.up else f.down
def roots (f : Fish) (b : Bool) := f.cells \ dst (bonds f b)
def reach (f : Fish) (b : Bool) := Relation.ReflTransGen fun x y => (x,y) ∈ bonds f b
def sameStrip (f : Fish) (b : Bool) (x y : Cell) := reach f b x y ∨ reach f b y x
noncomputable def strip (f : Fish) (b : Bool) (x : Cell) : Finset Cell :=
  f.cells.filter (sameStrip f b x)
def desc (f : Fish) := roots f false
def asc (f : Fish) := roots f true
def withStrip (n : ℕ) := {v : Fish × Cell | v.1 ∈ fishOf n ∧ v.2 ∈ desc v.1}
noncomputable def jaw (f : Fish) := strip f false headCell

-- Ternary trees are finite sets closed under initial segments of words in L, M, R.
inductive Slot where | L | M | R
  deriving DecidableEq
inductive Dir where | N | E | S | W
  deriving DecidableEq
abbrev Word := List Slot
abbrev Tree := Finset Word
def closed {α : Type} (T : Finset (List α)) :=
  ∀ u v, u ++ v ∈ T → u ∈ T
def trees (n : ℕ) := {T : Tree | closed T ∧ T.card=n}
def inc : Slot → ℤ
  | .L => 1
  | .M => 0
  | .R => -1
def αx (w : Word) : ℤ := (w.map inc).sum
def noRight (T : Tree) := ∀ u ∈ T, 0 ≤ αx u
def leftTrees (n : ℕ) := {T | T ∈ trees n ∧ noRight T}
def odds (T : Tree) := T.filter (fun u => αx u % 2=1)
def evens (T : Tree) := T.filter (fun u => αx u % 2=0)
def onAxis (T : Tree) := T.filter (fun u => αx u=0)
abbrev Quad := Tree × Tree × Tree × Tree
def qtrees (n : ℕ) := {q : Quad | closed q.1 ∧ closed q.2.1 ∧
  closed q.2.2.1 ∧ closed q.2.2.2 ∧
  1+q.1.card+q.2.1.card+q.2.2.1.card+q.2.2.2.card=n}
def swapQ (q : Quad) : Quad := (q.2.1,q.1,q.2.2.2,q.2.2.1)
def pairs (n : ℕ) := {p : Tree × Tree | closed p.1 ∧ closed p.2 ∧ p.1.card+p.2.card=n}

def claim_1 : Prop :=
  ∀ n, 1 ≤ n → ∃ f : Quad → Fish × Cell, Set.BijOn f (qtrees n) (withStem n) ∧
    ∀ q ∈ qtrees n, f (swapQ q) = flipPoint (f q)
def stats (T : Tree) (f : Fish) :=
  (desc f).card=(odds T).card+1 ∧ (asc f).card=(evens T).card
def claim_2 : Prop :=
  ∀ n, 1 ≤ n → ∃ f : Tree → Fish × Cell, Set.BijOn f (trees n) (withStrip n) ∧
    ∀ T ∈ trees n, stats T (f T).1
def claim_3 : Prop :=
  ∀ n, 1 ≤ n → Nonempty ((↥(fishOf n) × Fin (n+1)) ≃ (↥(trees n) × Fin 2)) ∧
    (n+1) * Nat.card (fishOf n) = 2 * Nat.card (trees n)
def claim_4 : Prop :=
  ∀ n, 1 ≤ n → ∃ f : Tree → Fish, Set.BijOn f (leftTrees n) (fishOf n) ∧
    ∀ T ∈ leftTrees n, stats T (f T) ∧ (jaw (f T)).card=(onAxis T).card

def claim_5 : Prop :=
  ∀ f : Fish, Built f →
    (branches f).card+1=(tails f).card ∧ (stems f).card=sizeF f

variable {f : Fish} {u v x y : Cell} {s : Bonds}

theorem srcCons (s : Bonds) (u v : Cell) :
    src (insert (u,v) s) = insert u (src s) := by simp [src]
theorem inSrc (e : (x,y) ∈ s) : x ∈ src s := mem_image_of_mem Prod.fst e

structure Valid (f : Fish) : Prop where
  n : src f.up ⊆ f.cells
  e : src f.down ⊆ f.cells
  square : f.filled ⊆ src f.up ∩ src f.down
  euler : f.cells.card + f.filled.card = (src f.up).card + (src f.down).card + 1

theorem valid (b : Built f) : Valid f := by
  induction b with
  | one => constructor <;> simp [src,seed]
  | @N f x _ hx hu hy ih =>
    constructor
    · simp only [upper,srcCons]
      exact insert_subset (mem_insert_of_mem hx) (ih.n.trans (subset_insert _ _))
    · exact ih.e.trans (subset_insert _ _)
    · simp only [upper,srcCons]
      exact ih.square.trans (inter_subset_inter (subset_insert _ _) (Subset.refl _))
    · simp only [upper,srcCons,card_insert_of_notMem hu,card_insert_of_notMem hy]
      have := ih.euler
      omega
  | @E f x _ hx hd hy ih =>
    constructor
    · exact ih.n.trans (subset_insert _ _)
    · simp only [lower,srcCons]
      exact insert_subset (mem_insert_of_mem hx) (ih.e.trans (subset_insert _ _))
    · simp only [lower,srcCons]
      exact ih.square.trans (inter_subset_inter (Subset.refl _) (subset_insert _ _))
    · simp only [lower,srcCons,card_insert_of_notMem hd,card_insert_of_notMem hy]
      have := ih.euler
      omega
  | @NE f c u v _ _ hu hv cu cv h1 h2 hc hy ih =>
    constructor <;> simp only [glue,srcCons]
    · exact insert_subset (mem_insert_of_mem hv) (ih.n.trans (subset_insert _ _))
    · exact insert_subset (mem_insert_of_mem hu) (ih.e.trans (subset_insert _ _))
    · exact insert_subset
        (mem_inter.mpr ⟨mem_insert_of_mem (inSrc cu),mem_insert_of_mem (inSrc cv)⟩)
        (ih.square.trans (inter_subset_inter (subset_insert _ _) (subset_insert _ _)))
    rw [card_insert_of_notMem hy,card_insert_of_notMem hc,card_insert_of_notMem h1,
      card_insert_of_notMem h2]
    have := ih.euler
    omega

theorem prove_claim_5 : claim_5 := by
  intro f b
  obtain ⟨hn,he,hc,eq⟩ := valid b
  have sq := hc.trans (inter_subset_left.trans hn)
  have uu := union_subset hn he
  have add := card_union_add_card_inter (src f.up) (src f.down)
  have := card_le_card uu
  have := card_le_card hn
  have := card_le_card he
  have := card_le_card hc
  have := card_le_card sq
  simp only [tails,branches,stems,sizeF,card_sdiff_of_subset hc,card_sdiff_of_subset sq,
    card_sdiff_of_subset uu,card_sdiff_of_subset hn,card_sdiff_of_subset he]
  omega

def jump (d : Dir) (u : Slot) : Dir :=
  match d, u with
  | _, .M => d
  | .E, .L | .W, .L => .N
  | .E, .R | .W, .R => .S
  | _, .L => .E
  | _, .R => .W

def opp : Dir → Dir
  | .N => .S
  | .E => .W
  | .S => .N
  | .W => .E

abbrev Route := List Dir
abbrev Trace := Finset Route
def pathFrom (d : Dir) : Word → Route
  | [] => []
  | i::v => jump d i :: pathFrom (jump d i) v
def label (d : Dir) (w : Word) := w.foldl jump d
def chi (d : Dir) (T : Tree) := T.image (pathFrom d)

-- The empty route is the root. A labelled tree with distinct
-- sibling labels is recorded by its root label and its route set.
def qcode (q : Quad) : Trace :=
  insert [] (((chi .N q.1).image (List.cons Dir.N) ∪
    (chi .E q.2.1).image (List.cons Dir.E)) ∪
    ((chi .S q.2.2.1).image (List.cons Dir.S) ∪
    (chi .W q.2.2.2).image (List.cons Dir.W)))

def nextStem (f : Fish) (b : Bool) (x y : Cell) :=
  x ∈ stems f ∧ y ∈ stems f ∧ x ≠ y ∧ reach f b x y ∧
  ∀ z ∈ stems f, reach f b x z → reach f b z y → z=x ∨ z=y
def linked (f : Fish) (x y : Cell) : Prop :=
  ∃ b, nextStem f b x y ∨ nextStem f b y x
def skeleton (f : Fish) : SimpleGraph ↥(stems f) where
  Adj x y := linked f x y
  symm := by
    constructor
    rintro x y ⟨b,h⟩
    exact ⟨b,h.symm⟩
  loopless := by
    constructor
    rintro x ⟨b,h|h⟩ <;> exact h.2.2.1 rfl

def claim_6 : Prop := ∀ f : Fish, Built f → (skeleton f).IsTree
def claim_7 : Prop :=
  ∀ n (d : Dir), Set.BijOn (chi d) (trees n) (chi d '' trees n)

-- Arbitrarily number siblings when representing an input tree.
-- No position or uniqueness of the directional labels is assumed here.
abbrev RNode := List ℕ
abbrev RTree := Finset RNode
def recordPath (g : RNode → Dir) : RNode → Route
  | [] => []
  | i::v => g [i] :: recordPath (fun w => g (i::w)) v

def correctLabels (A : RTree) (g : RNode → Dir) :=
  ∀ x ∈ A, ∀ i : ℕ, x++[i] ∈ A →
    (∀ j, x++[j] ∈ A → g (x++[i])=g (x++[j]) → i=j) ∧
    (x≠[] → g (x++[i]) ≠ opp (g x))

def claim_8 : Prop :=
  ∀ (A : RTree) (g : RNode → Dir), closed A → [] ∈ A →
    ((∃ q ∈ qtrees A.card, Set.BijOn (recordPath g) (↑A : Set RNode) (↑(qcode q) : Set Route))
      ↔ correctLabels A g)

def horiz (d : Dir) := d=.E ∨ d=.W
def vert (d : Dir) := d=.N ∨ d=.S
def claim_9 : Prop :=
  ∀ n, ∀ T ∈ trees n, ∀ u ∈ T, (horiz (label .E u) → αx u%2=0) ∧
    (vert (label .E u) → αx u%2=1)
def claim_10 : Prop :=
  ∀ n, 1 ≤ n → ∃ f : Fish × Cell → Tree × Tree,
    Set.BijOn f (withTail n) (pairs (n-1)) ∧
      ∀ x ∈ withTail n, f (flipPoint x) = (f x).swap

def position (d e : Dir) : Slot :=
  if e=d then .M else if e=.N ∨ e=.E then .L else .R
def recover (d : Dir) : Route → Word
  | [] => []
  | e::w => position d e :: recover e w

theorem readJump (d : Dir) (i : Slot) : position d (jump d i) = i := by
  cases d <;> cases i <;> rfl
theorem readStep (d e : Dir) (h : e ≠ opp d) : jump d (position d e) = e := by
  cases d <;> cases e <;> first | rfl | exact (h rfl).elim
theorem noBack (d : Dir) (i : Slot) : jump d i ≠ opp d := by
  cases d <;> cases i <;> decide

theorem invertPath (d : Dir) (w : Word) : recover d (pathFrom d w)=w := by
  induction w generalizing d with
  | nil => rfl
  | cons i w ih => simp [pathFrom,recover,readJump,ih]

theorem invertTree (d : Dir) (T : Tree) : (chi d T).image (recover d) = T := by
  simp [chi,image_image,Function.comp_def,invertPath]

theorem prove_claim_7 : claim_7 := by
  intro n d
  refine ⟨fun t h => ⟨t,h,rfl⟩,?_,fun _ h => h⟩
  intro X _ Y _ e
  simpa only [invertTree] using congrArg (Finset.image (recover d)) e

def parity : Dir → ℤ
  | .N | .S => 1
  | .E | .W => 0

theorem parityJump (d : Dir) (i : Slot) :
    parity (jump d i)=(parity d + inc i)%2 := by
  cases d <;> cases i <;> decide

theorem parityPath (d : Dir) (w : Word) :
    parity (label d w)=(parity d+αx w)%2 := by
  induction w generalizing d with
  | nil => cases d <;> decide
  | cons i w ih =>
    change parity (label (jump d i) w) = _
    rw [ih,parityJump,Int.emod_add_emod]
    simp [αx,add_assoc]

theorem prove_claim_9 : claim_9 := by
  intro n T _ w _
  have h := parityPath .E w
  simp only [parity,zero_add] at h
  constructor
  · rintro (e|e) <;> rw [←h,e]
  rintro (e|e) <;> rw [←h,e]

def admiss (d : Dir) : Route → Prop
  | [] => True
  | e::w => e≠opp d ∧ admiss e w

def goodRoute : Route → Prop
  | [] => True
  | d::w => admiss d w

theorem pathAdmiss (d : Dir) (w : Word) : admiss d (pathFrom d w) := by
  induction w generalizing d with
  | nil => trivial
  | cons i w ih => exact ⟨noBack _ _,ih _⟩

theorem pathRecover {d : Dir} {w : Route} (h : admiss d w) :
    pathFrom d (recover d w)=w := by
  induction w generalizing d with
  | nil => rfl
  | cons e w ih =>
    rw [recover,pathFrom,readStep d e h.1,ih h.2]

theorem pathConcat (d : Dir) (v w : Word) :
    pathFrom d (v++w)=pathFrom d v ++ pathFrom (label d v) w := by
  induction v generalizing d with
  | nil => rfl
  | cons i v ih =>
    simp only [List.cons_append,pathFrom,ih]
    rfl

theorem recordChild (g : RNode → Dir) (v : RNode) (i : ℕ) :
    recordPath g (v++[i]) = recordPath g v ++ [g (v++[i])] := by
  induction v generalizing g with
  | nil => rfl
  | cons a v ih =>
    rw [List.cons_append,recordPath,ih,recordPath,List.cons_append]

theorem admissSnoc (d : Dir) (w : Route) (e : Dir) :
    admiss d (w++[e]) ↔ admiss d w ∧ e ≠ opp (w.getLast?.getD d) := by
  induction w generalizing d with
  | nil => simp [admiss]
  | cons a w ih =>
    rw [List.cons_append,admiss,ih,admiss,and_assoc]
    cases w <;> simp [List.getLast?_eq_getLast_of_ne_nil]

theorem recordLast (g : RNode → Dir) (w : RNode) (ne : w≠[]) :
    (recordPath g w).getLast?=some (g w) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton a i _ => simp [recordChild]

theorem goodChild (g : RNode → Dir) (v : RNode) (i : ℕ) :
    goodRoute (recordPath g (v++[i])) ↔ goodRoute (recordPath g v) ∧
      (v≠[] → g (v++[i])≠opp (g v)) := by
  rw [recordChild]
  by_cases z : v=[]
  · subst v;simp [recordPath,goodRoute,admiss]
  have h := recordLast g v z
  cases e : recordPath g v with
  | nil => simp [e] at h
  | cons d w =>
    simp only [List.cons_append,goodRoute,admissSnoc,ne_eq,z,not_false_eq_true,true_implies]
    rw [e] at h
    cases w with
    | nil => simp at h; simp [h]
    | cons t w =>
      have he : (t::w).getLast? = some (g v) := by simpa using h
      rw [he];simp

theorem routesInj {A : RTree} {g : RNode → Dir} (cl : closed A) (ok : correctLabels A g) :
    Set.InjOn (recordPath g) (↑A : Set RNode) := by
  intro u hu v hv e
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp [recordPath] at e
  | append_singleton a i ih =>
    induction v using List.reverseRecOn with
    | nil => simp [recordChild,recordPath] at e
    | append_singleton b j _ =>
      rw [recordChild,recordChild] at e
      obtain ⟨same,lab⟩ := List.append_inj' e (by simp)
      have ha := cl a [i] hu
      have hb := cl b [j] hv
      have t := ih ha hb same
      subst b
      have eq := (ok a ha i hu).1 j hv (List.cons.inj lab).1
      rw [eq]

theorem routeClosed {A : RTree} (cl : closed A) (g : RNode → Dir) :
    closed (A.image (recordPath g)) := by
  intro v w h
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  clear h
  induction w using List.reverseRecOn generalizing x with
  | nil => exact mem_image.mpr ⟨x,hx,by simpa using e⟩
  | append_singleton w d ih =>
    induction x using List.reverseRecOn with
    | nil => simp [recordPath] at e
    | append_singleton x j _ =>
      rw [recordChild,←List.append_assoc] at e
      exact ih x (cl x [j] hx) (List.append_inj' e (by simp)).1

theorem routesGood {A : RTree} {g : RNode → Dir} (cl : closed A) (ok : correctLabels A g)
    (z : Route) (h : z ∈ A.image (recordPath g)) : goodRoute z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  clear h
  induction x using List.reverseRecOn with
  | nil => trivial
  | append_singleton x i ih =>
    have h := cl x [i] hx
    exact (goodChild g x i).mpr ⟨ih h,(ok x h i hx).2⟩

def afterD (d : Dir) (V : Trace) := (V.filter (fun w => w.head? = some d)).image List.tail
def partTree (d : Dir) (V : Trace) := (afterD d V).image (recover d)
def replant (V : Trace) : Quad :=
  (partTree .N V,partTree .E V,partTree .S V,partTree .W V)
def arm (q : Quad) : Dir → Tree
  | .N => q.1
  | .E => q.2.1
  | .S => q.2.2.1
  | .W => q.2.2.2

theorem inAfter {d : Dir} {V : Trace} {w : Route} :
    w ∈ afterD d V ↔ d::w ∈ V := by
  constructor
  · intro a
    obtain ⟨_|⟨i,t⟩,h,rfl⟩ := mem_image.mp a
    · simp at h
    simpa using (show i=d from by simpa using (mem_filter.mp h).2) ▸ (mem_filter.mp h).1
  intro h
  exact mem_image.mpr ⟨d::w,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem recoverPart {V : Trace} (ok : ∀ w ∈ V, goodRoute w) (d : Dir) :
    chi d (partTree d V)=afterD d V := by
  unfold chi partTree
  rw [image_image]
  apply image_congr (g := id) (fun w hw => pathRecover (ok _ (inAfter.mp hw))) |>.trans
  simp

theorem partClosed {V : Trace} (ok : ∀ w ∈ V, goodRoute w) (cl : closed V) (d : Dir) :
    closed (partTree d V) := by
  intro u v h
  have m : pathFrom d (u++v) ∈ afterD d V :=
    recoverPart ok d ▸ mem_image_of_mem _ h
  rw [pathConcat] at m
  have p : pathFrom d u ∈ afterD d V :=
    inAfter.mpr (cl (d::pathFrom d u) (pathFrom (label d u) v) (inAfter.mp m))
  exact mem_image.mpr ⟨_,p,invertPath _ _⟩

theorem inChi (d : Dir) (q : Quad) (v : Route) :
    d::v ∈ qcode q ↔ v ∈ chi d (arm q d) := by
  cases d <;> simp [qcode,arm]

theorem replantId {V : Trace} (root : [] ∈ V) (ok : ∀ w ∈ V, goodRoute w) :
    qcode (replant V)=V := by
  ext w
  cases w with
  | nil => simp [qcode,root]
  | cons d w =>
    have e : arm (replant V) d=partTree d V := by cases d <;> rfl
    rw [inChi,e,recoverPart ok,inAfter]

theorem codeGood (q : Quad) (v : Route) (h : v ∈ qcode q) : goodRoute v := by
  cases v with
  | nil => trivial
  | cons d w =>
    obtain ⟨p,_,rfl⟩ := mem_image.mp ((inChi d q w).mp h)
    exact pathAdmiss d p

theorem cardBranch (T : Tree) (d : Dir) : ((chi d T).image (List.cons d)).card=T.card := by
  rw [card_image_of_injective _ (fun x y e => (List.cons.inj e).2),chi,
    card_image_of_injective _ (show Function.Injective (pathFrom d) from
      Function.LeftInverse.injective (invertPath d))]

theorem codeSize (q : Quad) :
    (qcode q).card=1+q.1.card+q.2.1.card+q.2.2.1.card+q.2.2.2.card := by
  unfold qcode
  rw [card_insert_of_notMem,card_union_of_disjoint,card_union_of_disjoint,
    card_union_of_disjoint]
  · simp only [cardBranch]
    omega
  all_goals first | (rw [disjoint_left];intro x;cases x <;> simp;grind) | simp

theorem prove_claim_8 : claim_8 := by
  intro A g cl root
  constructor
  · rintro ⟨q,_,b⟩ x hx i hi
    constructor
    · intro j hj e
      have eq : x++[i]=x++[j] := b.2.1 hi hj (by rw [recordChild,recordChild,e])
      simpa using eq
    exact ((goodChild _ _ _).mp (codeGood q _ (b.1 hi))).2
  intro h
  let V := A.image (recordPath g)
  have inj := routesInj cl h
  have size : V.card=A.card := card_image_iff.mpr inj
  have e : qcode (replant V)=V := replantId (mem_image.mpr ⟨[],root,rfl⟩) (routesGood cl h)
  have pc := partClosed (routesGood cl h) (routeClosed cl g)
  refine ⟨replant V,⟨pc _,pc _,pc _,pc _,?_⟩,?_⟩
  · rw [←codeSize,e,size]
  rw [e]
  exact ⟨fun _ ha => mem_image_of_mem _ ha,inj,fun _ hv => mem_image.mp hv⟩

-- Algorithm D can change the path names of old cells. Work with
-- distinct temporary names during a run and relabel only after the last step.
def rename (s : Cell → Cell) (f : Fish) : Fish :=
  ⟨f.cells.image s,f.up.image (Prod.map s s),f.down.image (Prod.map s s),f.filled.image s⟩
def presents (a b : Fish) := ∃ s : Cell → Cell,
  Set.InjOn s (↑a.cells : Set Cell) ∧ rename s a=b
def isFish (a : Fish) := ∃ b, Built b ∧ presents a b

structure Scene where
  net : Fish
  cell : Route → Cell
def firstScene : Scene := ⟨seed,fun _ => headCell⟩
def single (F : Fish) (w y : Cell) (b : Bool) : Fish :=
  if b then ⟨insert y F.cells,insert (w,y) F.up,F.down,F.filled⟩ else
    ⟨insert y F.cells,F.up,insert (w,y) F.down,F.filled⟩

-- In D3–D4 copy the portion ending at q of the strip of direction b.
-- The transverse bonds formerly entering it now enter the copies.
noncomputable def segmentTo (F : Fish) (b : Bool) (q : Cell) :=
  F.cells.filter (fun x => reach F b x q)
def copied (B : Bonds) (P : Finset Cell) (g : Cell → Cell) :=
  B ∪ ((B.filter fun e => e.1 ∈ P ∧ e.2 ∈ P).image (Prod.map g g))
def redirected (B : Bonds) (P : Finset Cell) (g : Cell → Cell) :=
  (B.image fun e => (e.1,if e.2 ∈ P then g e.2 else e.2)) ∪ P.image (fun x => (g x,x))
noncomputable def duplicate (F : Fish) (b : Bool) (q : Cell) (g : Cell → Cell) : Fish :=
  let P := segmentTo F b q
  let along := copied (bonds F b) P g
  let cross := redirected (bonds F (!b)) P g
  ⟨F.cells ∪ P.image g,if b then along else cross,if b then cross else along,
    F.filled ∪ (P.erase q).image g⟩
def duplicateAt (F G : Fish) (w y : Cell) (b : Bool) :=
  ∃ q ∈ roots F (!b), reach F (!b) q w ∧ ∃ g : Cell → Cell,
    Set.InjOn g (↑(segmentTo F b q) : Set Cell) ∧
    Disjoint F.cells ((segmentTo F b q).image g) ∧ G=duplicate F b q g ∧ y=g q

def moveD (s t : Scene) (p : Route) (d : Dir) :=
  let w := s.cell p
  ∃ y : Cell, t.cell=Function.update s.cell (p++[d]) y ∧
    match d with
    | .N => y ∉ s.net.cells ∧ t.net=single s.net w y true
    | .E => y ∉ s.net.cells ∧ t.net=single s.net w y false
    | .W => duplicateAt s.net t.net w y true
    | .S => duplicateAt s.net t.net w y false

-- A list gives the order of adjoining non-root nodes.
def orderD (q : Quad) (L : List Route) :=
  ([]::L).Nodup ∧ ([]::L).toFinset=qcode q ∧
    ∀ A B p d, L=A++(p++[d])::B → p ∈ []::A
def runD : Scene → List Route → Scene → Prop
  | s,[],t => t=s
  | s,z::L,t => ∃ p d u, z=p++[d] ∧ moveD s u p d ∧ runD u L t
def initialD (q : Quad) (A : List Route) (s : Scene) :=
  (∃ B, orderD q (A++B)) ∧ runD firstScene A s
def resultD (q : Quad) (L : List Route) (F : Fish) :=
  orderD q L ∧ Built F ∧ ∃ s, runD firstScene L s ∧ presents s.net F
def side (F : Fish) (d : Dir) (x y : Cell) :=
  match d with
  | .N => nextStem F true x y
  | .E => nextStem F false x y
  | .S => nextStem F true y x
  | .W => nextStem F false y x

def available (F : Fish) (d : Dir) (x : Cell) :=
  match d with
  | .N => x ∉ src F.up
  | .E => x ∉ src F.down
  | .S | .W => ¬∃ y, side F d x y

def leafRules (F : Fish) (x : Cell) (d : Dir) :=
  match d with
  | .N => x ∉ src F.up ∧ strip F false x = {x}
  | .E => x ∉ src F.down ∧ strip F true x = {x}
  | .W => x ∈ desc F ∧ x ∉ src F.up ∧ strip F true x ∩ stems F = {x}
  | .S => x ∈ asc F ∧ x ∉ src F.down ∧ strip F false x ∩ stems F = {x}

def claim_11 : Prop :=
  ∀ n, ∀ q ∈ qtrees n, ∀ A B, orderD q (A++B) →
    (∃ s, runD firstScene A s) ∧ ∀ s, runD firstScene A s → isFish s.net
def claim_12 : Prop :=
  ∀ n, ∀ q ∈ qtrees n, ∀ A s, initialD q A s →
    (A=[] → s.net=seed) ∧
    (∀ p d B, orderD q (A++(p++[d])::B) →
       s.cell p ∈ stems s.net ∧ available s.net d (s.cell p)) ∧
    Set.BijOn s.cell (↑([]::A).toFinset : Set Route) ↑(stems s.net)
def claim_13 : Prop :=
  ∀ n, ∀ q ∈ qtrees n, ∀ A s, initialD q A s → ∀ p d,
    p++[d] ∈ A → (∀ e, (p++[d])++[e] ∉ A) → leafRules s.net (s.cell (p++[d])) d

def claim_14 : Prop :=
  ∀ n, ∀ q ∈ qtrees n, ∀ A B u v F G,
    resultD q (A++u::v::B) F → (∀ d, v≠u++[d]) →
      resultD q (A++v::u::B) G → F=G
def claim_15 : Prop :=
  ∀ n, ∀ q ∈ qtrees n, ∀ L K F G, resultD q L F → resultD q K G → F=G

-- Algorithm E orients the stem tree away from its chosen root.
-- The direction of the incoming edge labels each non-root vertex.
abbrev Vtx (F : Fish) := ↥(stems F)
def childE (F : Fish) (t x : Vtx F) (d : Dir) (y : Vtx F) :=
  side F d x y ∧ (skeleton F).dist t y = (skeleton F).dist t x + 1

def claim_16 : Prop :=
  ∀ F : Fish, Built F → ∀ t : Vtx F,
    (∀ x d y z, childE F t x d y → childE F t x d z → y=z) ∧
    (∀ x y d z, childE F t x d y → ¬childE F t y (opp d) z)

def subT (T : Tree) (i : Slot) : Tree :=
  (T.filter fun w => w.head? = some i).image List.tail
def asQ (T : Tree) : Quad := (subT T .L,subT T .M,subT T .R,∅)
def marked (T : Tree) (F : Fish) (Q : Cell) (c : Word → Cell) : Prop :=
  T ∈ trees T.card ∧ [] ∈ T ∧ F ∈ fishOf T.card ∧ Q ∈ desc F ∧
  reach F false Q (c []) ∧
  ∃ L s g, orderD (asQ T) L ∧ runD firstScene L s ∧
    Set.InjOn g (↑s.net.cells : Set Cell) ∧ rename g s.net=F ∧
    ∀ w ∈ T, c w = g (s.cell (pathFrom .E w))
def topStem (F : Fish) (Q t : Cell) :=
  t ∈ stems F ∧ reach F false Q t ∧
    ∀ x ∈ stems F, reach F false Q x → reach F false x t → x=t

def claim_17 : Prop :=
  ∀ n, 1 ≤ n → ∃ f : Tree → Fish × Cell, Set.BijOn f (trees n) (withStrip n) ∧
    ∀ T ∈ trees n, ∃ c, marked T (f T).1 (f T).2 c ∧ topStem (f T).1 (f T).2 (c [])

-- D1/D4 create descending strips, D2/D3 ascending ones.
-- The initial cell creates the marked strip and the initial ascending strip.
def stripMarker (T : Tree) (F : Fish) (c : Word → Cell) (b : Bool) (R : Cell) (w : Word) :=
  w ∈ T ∧ c w ∈ stems F ∧ reach F b R (c w) ∧
    if b then horiz (label .E w) else vert (label .E w)

def claim_18 : Prop :=
  ∀ T F Q c, marked T F Q c →
    (∀ R ∈ desc F, R≠Q → ∃! w, stripMarker T F c false R w) ∧
    (∀ R ∈ asc F, ∃! w, stripMarker T F c true R w) ∧ stats T F

def leftOf (x u : Word) := ∃ w, u=x++(.L::w)
def onPath (x y z : Word) := x <+: z ∧ z <+: y
def above (x y : Word) := ∀ z, onPath x y z → αx x ≤ αx z

-- Strictly before x and strictly after its parent. The virtual
-- parent at the root is immediately before the first cell of Q.
def betweenCells (F : Fish) (c : Word → Cell) (b : Bool) (x : Word) (p : Cell) :=
  p ∈ F.cells ∧ reach F b p (c x) ∧ p≠c x ∧
    (x ≠ [] → reach F b (c x.dropLast) p ∧ c x.dropLast ≠ p)
def firstBeyond (F : Fish) (b : Bool) (p y : Cell) :=
  y ∈ stems F ∧ p≠y ∧ reach F b p y ∧
  ∀ z ∈ stems F, reach F b p z → reach F b z y → z=p ∨ z=y
def returnsTo (x u : Word) := leftOf x u ∧ αx u=αx x ∧ above x u

def claim_19 : Prop :=
  ∀ T F Q c, marked T F Q c → ∀ x ∈ T, ∀ y ∈ T, label .E x=.E → label .E y=.N →
    (∀ a ∈ T, returnsTo x a → label .E a=.W ∧
      ∃ p, betweenCells F c false x p ∧ firstBeyond F true p (c a)) ∧
    (∀ b ∈ T, returnsTo y b → label .E b=.S ∧
      ∃ p, betweenCells F c true y p ∧ firstBeyond F false p (c b))

def crossing (F : Fish) (c : Word → Cell) (x : Word) :=
  {R : Cell | R ∈ asc F ∧ ∃ p, betweenCells F c false x p ∧ reach F true R p}
def westIn (T : Tree) (F : Fish) (c : Word → Cell) (R : Cell) (q : Word) :=
  q ∈ T ∧ c q ∈ stems F ∧ label .E q=.W ∧ reach F true R (c q)

def claim_20 : Prop :=
  ∀ T F Q c, marked T F Q c → ∀ x ∈ T, label .E x=.E →
    ∀ R ∈ crossing F c x, (∃! q, westIn T F c R q) ∧
      ∀ q, westIn T F c R q → leftOf x q
def claim_21 : Prop :=
  ∀ T F Q c, marked T F Q c → ∀ x ∈ T, label .E x=.E →
    ∀ a ∈ T, x <+: a → x≠a → label .E a=.E → crossing F c x ∩ crossing F c a=∅
def claim_22 : Prop :=
  ∀ T F Q c, marked T F Q c → ∀ x ∈ T, label .E x=.E →
    ∀ R ∈ crossing F c x, ∀ q, westIn T F c R q →
      ¬∃ a ∈ T, onPath x q a ∧ label .E a=.E ∧ a≠x ∧ αx a=αx q
def claim_23 : Prop :=
  ∀ T F Q c, marked T F Q c → ∀ x ∈ T, label .E x=.E →
    ∀ R ∈ crossing F c x, ∀ q, westIn T F c R q → αx q=αx x ∧ above x q

def spine (i : ℕ) : Word := List.replicate i Slot.M
def alongJaw (T : Tree) (F : Fish) (c : Word → Cell) :=
  let d := (jaw F ∩ stems F).card
  topStem F headCell (c []) ∧
  Set.BijOn (fun i => c (spine i)) (Set.Iio d) ↑(jaw F ∩ stems F) ∧
  (∀ i, i < d → spine i ∈ T ∧ αx (spine i)=0 ∧ label .E (spine i)=.E) ∧
  (∀ i j, i < j → j < d → reach F false (c (spine i)) (c (spine j))) ∧
  ∀ w ∈ T, ∃! i, i < d ∧ (w=spine i ∨ leftOf (spine i) w)
def claim_24 : Prop :=
  ∀ F, Built F → (∃ T c, marked T F headCell c) ∧
    ∀ T c, marked T F headCell c → alongJaw T F c

def claim_25 : Prop :=
  ∀ i j : ℕ, (i+1)*(j+1) *
    Nat.card {T : Tree // T ∈ leftTrees (i+1+j) ∧ (evens T).card=i+1 ∧ (odds T).card=j} =
      Nat.choose (2*i+j+1) j * Nat.choose (i+2*j+1) i

def symF (m : ℕ) := {F : Fish | F ∈ fishOf m ∧ mirror F=F}
def oddF (m : ℕ) := {F : Fish | F ∈ symF m ∧ Odd (tails F).card}
def evenF (m : ℕ) := {F : Fish | F ∈ symF m ∧ Even (tails F).card}
def claim_26 : Prop :=
  ∀ n : ℕ, Nonempty (↥(symF (2*n+1)) ≃ ↥(pairs n)) ∧
    Nonempty (↥(oddF (2*n+1)) ≃ ↥(trees n))
def claim_27 : Prop :=
  ∀ n : ℕ, (n+1) * Nat.card (symF (2*n+1)) = Nat.choose (3*n+1) n ∧
    (2*n+1) * Nat.card (oddF (2*n+1)) = Nat.choose (3*n) n ∧
    (2*n+1) * Nat.card (evenF (2*n+1)) = Nat.choose (3*n) (n+1)

def pointedLeft (n p : ℕ) :=
  {v : Tree × Word | v.1 ∈ leftTrees n ∧ v.2 ∈ v.1 ∧ αx v.2%2=p}
def claim_28 : Prop :=
  ∀ n, 1 ≤ n → Nonempty (↥(pointedLeft n 1) ≃ ↥(trees n \ leftTrees n)) ∧
    Nonempty (↥(pointedLeft n 0) ≃ ↥(trees n)) ∧
    (n+1) * Nat.card (leftTrees n) = 2 * Nat.card (trees n)

-- The cell-centre graph carries the clockwise order N,E,S,W.
-- Corners (x,d) are the sectors just clockwise of d at cell x.
def prevD : Dir → Dir
  | .N => .W
  | .E => .N
  | .S => .E
  | .W => .S
def bond (F : Fish) (d : Dir) (x y : Cell) :=
  match d with
  | .N => (x,y) ∈ F.up
  | .E => (x,y) ∈ F.down
  | .S => (y,x) ∈ F.up
  | .W => (y,x) ∈ F.down
def pairsOf (w : List Cell) := w.zip (w.drop 1 ++ w.take 1)
def circuit (F : Fish) (w : List Cell) :=
  4 ≤ w.length ∧ (∀ x ∈ w, x ∈ F.cells) ∧
    ∀ e ∈ pairsOf w, ∃ d, bond F d e.1 e.2
def crossed (F : Fish) (w : List Cell) (x : Cell) (d : Dir) :=
  ∃ y, bond F d x y ∧ ((x,y) ∈ pairsOf w ∨ (y,x) ∈ pairsOf w)

-- Pass around a cell between neighbouring sectors if the radial
-- segment is unused. A glued side connects the matching corners.
def passage (F : Fish) (w : List Cell) (a b : Cell × Dir) :=
  (a.1=b.1 ∧ b.2=prevD a.2 ∧ ¬crossed F w a.1 a.2) ∨
  (bond F a.2 a.1 b.1 ∧ b.2=prevD (opp a.2))
def inside (F : Fish) (w : List Cell) (x : Cell) (d : Dir) :=
  ¬Relation.EqvGen (passage F w) (headCell,Dir.S) (x,d)
def innerEdge (F : Fish) (w : List Cell) (x : Cell) (d : Dir) :=
  x ∈ F.cells ∧ ¬crossed F w x d ∧ inside F w x d

def claim_29 : Prop :=
  ∀ F, Built F → ¬∃ w, circuit F w ∧ w.Nodup ∧
    (∃ x d, innerEdge F w x d) ∧
    (∀ x d, innerEdge F w x d → ¬∃ y, bond F d x y)
def claim_30 : Prop :=
  ∀ F, Built F → ∀ w, circuit F w →
    ∀ x ∈ w, inside F w x .N → x ∉ stems F

-- A bond is used at most once at either endpoint.
structure Proper (V : Finset Cell) (A : Bonds) : Prop where
  ends : ∀ {x y}, (x,y) ∈ A → x ∈ V ∧ y ∈ V
  out : ∀ {x y z}, (x,y) ∈ A → (x,z) ∈ A → y=z
  back : ∀ {x y z}, (x,z) ∈ A → (y,z) ∈ A → x=y
theorem dstOf (e : (x,y) ∈ s) : y ∈ dst s := mem_image_of_mem Prod.snd e
theorem dstCons (s : Bonds) (x y : Cell) :
    dst (insert (x,y) s)=insert y (dst s) := by simp [dst]
theorem excludeEnd {V : Finset Cell} (p : Proper V s) (h : y ∉ V) : y ∉ dst s := by
  intro h'
  obtain ⟨⟨x,z⟩,e,rfl⟩ := mem_image.mp h'
  exact h (p.ends e).2
theorem larger {V : Finset Cell} (p : Proper V s) (x : Cell) : Proper (insert x V) s :=
  ⟨fun e => ⟨mem_insert_of_mem (p.ends e).1,mem_insert_of_mem (p.ends e).2⟩,
    fun h i => p.out h i, fun h i => p.back h i⟩
theorem addBond {V : Finset Cell} (p : Proper V s)
    (hx : x ∈ V) (fresh : y ∉ V) (free : x ∉ src s) : Proper (insert y V) (insert (x,y) s) := by
  constructor
  · intro a b e
    rcases mem_insert.mp e with h|h
    · cases h; exact ⟨mem_insert_of_mem hx,mem_insert_self _ _⟩
    exact (larger p y).ends h
  · intro a b c e d
    rcases mem_insert.mp e with h|h <;> rcases mem_insert.mp d with k|k
    · cases h;cases k;rfl
    · cases h;exact (free (inSrc k)).elim
    · cases k;exact (free (inSrc h)).elim
    exact p.out h k
  intro a b c e d
  rcases mem_insert.mp e with h|h <;> rcases mem_insert.mp d with k|k
  · cases h;cases k;rfl
  · cases h;exact (fresh (p.ends k).2).elim
  · cases k;exact (fresh (p.ends h).2).elim
  exact p.back h k
theorem proper (b : Built f) : Proper f.cells f.up ∧ Proper f.cells f.down := by
  induction b with
  | one => constructor <;> constructor <;> simp [seed]
  | N _ hx no fresh ih => exact ⟨addBond ih.1 hx fresh no,larger ih.2 _⟩
  | E _ hx no fresh ih => exact ⟨larger ih.1 _,addBond ih.2 hx fresh no⟩
  | NE _ _ u v _ _ nou nov _ fresh ih =>
    exact ⟨addBond ih.1 v fresh nov,addBond ih.2 u fresh nou⟩

-- A truth value propagated through a sector without crossing the
-- circuit. The four names index right, bottom, left, top respectively.
structure Coat (F : Fish) (P : Cell → Dir → Prop) : Prop where
  head : P headCell .S
  north : ∀ {x y}, (x,y) ∈ F.up → (P x .N ↔ P y .E) ∧ (P x .W ↔ P y .S)
  east : ∀ {x y}, (x,y) ∈ F.down → (P x .E ↔ P y .S) ∧ (P x .N ↔ P y .W)
  n : ∀ x ∈ F.cells, x ∉ src F.up → (P x .N ↔ P x .W)
  e : ∀ x ∈ F.cells, x ∉ src F.down → (P x .E ↔ P x .N)
  s : ∀ x ∈ F.cells, x ∉ dst F.up → (P x .S ↔ P x .E)
  w : ∀ x ∈ F.cells, x ∉ dst F.down → (P x .W ↔ P x .S)

structure Outside (F : Fish) (P : Cell → Dir → Prop) : Prop where
  tips : ∀ x ∈ F.cells, x ∉ F.filled → P x .N
  leftN : ∀ x ∈ F.cells, x ∉ dst F.up → P x .S
  leftE : ∀ x ∈ F.cells, x ∉ dst F.down → P x .S

theorem freeUp (h : Built f) (x : Cell) (n : x ∉ src f.up) : x ∉ f.filled :=
  fun y => n (mem_inter.mp ((valid h).square y)).1
theorem freeDown (h : Built f) (x : Cell) (n : x ∉ src f.down) : x ∉ f.filled :=
  fun y => n (mem_inter.mp ((valid h).square y)).2

theorem absentInsert {a b : Cell} {V : Finset Cell} : a ∉ insert b V ↔ a≠b ∧ a ∉ V := by
  simp
theorem outsideNorth (b : Built f) (hx : x ∈ f.cells) (no : x ∉ src f.up)
    (fresh : pushName true x ∉ f.cells) (P : Cell → Dir → Prop)
    (g : Coat (upper f x) P) (ih : Coat f P → Outside f P) : Outside (upper f x) P := by
  let y := pushName true x
  have ne : y ≠ x := fun e => fresh (show y ∈ f.cells by rwa [e])
  have hy : y ∈ (upper f x).cells := mem_insert_self _ _
  have n := g.n y hy (by
    rw [upper,srcCons]
    exact absentInsert.mpr ⟨ne,fun h => fresh ((valid b).n h)⟩)
  have e := g.e y hy (fun h => fresh ((valid b).e h))
  have w := g.w y hy (excludeEnd (proper b).2 fresh)
  obtain ⟨a,d⟩ := g.north (x:=x) (y:=y) (mem_insert_self _ _)
  have old : Coat f P := by
    refine ⟨g.head,fun u => g.north (mem_insert_of_mem u),fun u => g.east u,?_,
      fun i hi => g.e i (mem_insert_of_mem hi),?_,fun i hi => g.w i (mem_insert_of_mem hi)⟩
    · intro i hi free
      by_cases z : i=x
      · subst i; exact a.trans (e.trans (n.trans (w.trans d.symm)))
      exact g.n i (mem_insert_of_mem hi) (by
        rw [upper,srcCons];exact absentInsert.mpr ⟨z,free⟩)
    intro i hi free
    exact g.s i (mem_insert_of_mem hi) (by
      rw [upper,dstCons];exact absentInsert.mpr ⟨fun t => fresh (t ▸ hi),free⟩)
  have H := ih old
  have tip := e.mp (a.mp (H.tips x hx (freeUp b x no)))
  constructor
  · intro i hi free
    rcases mem_insert.mp hi with rfl|u
    · exact tip
    exact H.tips i u free
  · intro i hi free
    change i ∉ dst (insert (x,y) f.up) at free
    rw [dstCons] at free
    obtain ⟨ne,h⟩ := absentInsert.mp free
    exact H.leftN i ((mem_insert.mp hi).resolve_left ne) h
  intro i hi free
  rcases mem_insert.mp hi with rfl|u
  · exact w.mp (n.mp tip)
  exact H.leftE i u free

theorem outsideEast (b : Built f) (hx : x ∈ f.cells) (no : x ∉ src f.down)
    (fresh : pushName false x ∉ f.cells) (P : Cell → Dir → Prop)
    (g : Coat (lower f x) P) (ih : Coat f P → Outside f P) : Outside (lower f x) P := by
  let y := pushName false x
  have ne : y ≠ x := fun e => fresh (show y ∈ f.cells by rwa [e])
  have hy : y ∈ (lower f x).cells := mem_insert_self _ _
  have n := g.n y hy (fun h => fresh ((valid b).n h))
  have e := g.e y hy (by
    rw [lower,srcCons]
    exact absentInsert.mpr ⟨ne,fun h => fresh ((valid b).e h)⟩)
  have south := g.s y hy (excludeEnd (proper b).1 fresh)
  obtain ⟨a,d⟩ := g.east (x:=x) (y:=y) (mem_insert_self _ _)
  have old : Coat f P := by
    refine ⟨g.head,fun u => g.north u,fun u => g.east (mem_insert_of_mem u),
      fun i hi => g.n i (mem_insert_of_mem hi),?_,fun i hi => g.s i (mem_insert_of_mem hi),?_⟩
    · intro i hi free
      by_cases z : i=x
      · subst i;exact a.trans (south.trans (e.trans (n.trans d.symm)))
      exact g.e i (mem_insert_of_mem hi) (by
        rw [lower,srcCons];exact absentInsert.mpr ⟨z,free⟩)
    intro i hi free
    exact g.w i (mem_insert_of_mem hi) (by
      rw [lower,dstCons];exact absentInsert.mpr ⟨fun t => fresh (t ▸ hi),free⟩)
  have H := ih old
  have tip := n.mpr (d.mp (H.tips x hx (freeDown b x no)))
  constructor
  · intro i hi free
    rcases mem_insert.mp hi with rfl|u
    · exact tip
    exact H.tips i u free
  · intro i hi free
    rcases mem_insert.mp hi with rfl|u
    · exact south.mpr (e.mpr tip)
    exact H.leftN i u free
  intro i hi free
  change i ∉ dst (insert (x,y) f.down) at free
  rw [dstCons] at free
  obtain ⟨ne,h⟩ := absentInsert.mp free
  exact H.leftE i ((mem_insert.mp hi).resolve_left ne) h

theorem outsideDouble {c : Cell} (b : Built f) (hu : u ∈ f.cells)
    (cu : (c,u) ∈ f.up) (cv : (c,v) ∈ f.down) (fu : u ∉ src f.down)
    (fv : v ∉ src f.up) (fresh : joinName u v ∉ f.cells) (P : Cell → Dir → Prop)
    (g : Coat (glue f c u v) P) (ih : ∀ Q, Coat f Q → Outside f Q) :
    Outside (glue f c u v) P := by
  let y := joinName u v
  let G := glue f c u v
  have neu : u≠c := fun e => fu (e.symm ▸ inSrc cv)
  have nev : v≠c := fun e => fv (e.symm ▸ inSrc cu)
  have hy : y ∈ G.cells := mem_insert_self _ _
  have n := g.n y hy (by
    rw [glue,srcCons]
    exact absentInsert.mpr ⟨fun e => fresh (by change y ∈ f.cells;rw [e];exact ((proper b).2.ends cv).2),
      fun l => fresh ((valid b).n l)⟩)
  have e := g.e y hy (by
    rw [glue,srcCons]
    exact absentInsert.mpr ⟨fun e => fresh (by change y ∈ f.cells;rw [e];exact hu),fun l => fresh ((valid b).e l)⟩)
  have atU := (g.east (x:=u) (y:=y) (mem_insert_self _ _)).2
  have atV := (g.north (x:=v) (y:=y) (mem_insert_self _ _)).1
  have meet := atV.trans (e.trans (n.trans atU.symm))
  -- Restore the old outside value just at the three sectors closed
  -- off by this gluing; the fourth one belongs to the new cell.
  let Q : Cell → Dir → Prop := fun z d => match d with
    | .N => if z=c then P u .N else P z .N
    | .E => if z=u then P u .N else P z .E
    | .W => if z=v then P u .N else P z .W
    | .S => P z .S
  have old : Coat f Q := by
    refine ⟨g.head,?_,?_,?_,?_,?_,?_⟩
    · intro a d t
      have aa : a≠v := fun l => fv (l ▸ inSrc t)
      obtain ⟨op,op'⟩ := g.north (mem_insert_of_mem t)
      have iff : a=c ↔ d=u := ⟨fun r => (proper b).1.out (r ▸ t) cu,
        fun r => (proper b).1.back (r ▸ t) cu⟩
      simp [Q,iff,aa,op,op']
    · intro a d t
      have aa : a≠u := fun l => fu (l ▸ inSrc t)
      obtain ⟨op,op'⟩ := g.east (mem_insert_of_mem t)
      have iff : a=c ↔ d=v := ⟨fun r => (proper b).2.out (r ▸ t) cv,
        fun r => (proper b).2.back (r ▸ t) cv⟩
      simp [Q,iff,aa,op,op']
    · intro a ha t
      have nc : a≠c := fun eq => t (eq.symm ▸ inSrc cu)
      by_cases r : a=v
      · subst a;simp [Q,nev,meet]
      have op := g.n a (mem_insert_of_mem ha) (by rw [glue,srcCons];exact absentInsert.mpr ⟨r,t⟩)
      simp [Q,nc,r,op]
    · intro a ha t
      have nc : a≠c := fun eq => t (eq.symm ▸ inSrc cv)
      by_cases r : a=u
      · subst a;simp [Q]
      have op := g.e a (mem_insert_of_mem ha) (by rw [glue,srcCons];exact absentInsert.mpr ⟨r,t⟩)
      simp [Q,nc,r,op]
    · intro a ha t
      have nc : a≠u := fun eq => t (eq.symm ▸ dstOf cu)
      have op := g.s a (mem_insert_of_mem ha) (by
        rw [glue,dstCons];exact absentInsert.mpr ⟨fun z => fresh (z ▸ ha),t⟩)
      simp [Q,nc,op]
    intro a ha t
    have nc : a≠v := fun eq => t (eq.symm ▸ dstOf cv)
    have op := g.w a (mem_insert_of_mem ha) (by
      rw [glue,dstCons];exact absentInsert.mpr ⟨fun z => fresh (z ▸ ha),t⟩)
    simp [Q,nc,op]
  have H := ih Q old
  have tip : P u .N := by simpa [Q,neu] using H.tips _ hu (freeDown b u fu)
  constructor
  · intro i hi free
    rcases mem_insert.mp hi with rfl|hx
    · exact n.mpr (atU.mp tip)
    obtain ⟨ne,ok⟩ := absentInsert.mp free
    simpa [Q,ne] using H.tips i hx ok
  · intro i hi free
    rw [glue,dstCons] at free
    obtain ⟨ne,ok⟩ := absentInsert.mp free
    exact H.leftN i ((mem_insert.mp hi).resolve_left ne) ok
  intro i hi free
  rw [glue,dstCons] at free
  obtain ⟨ne,ok⟩ := absentInsert.mp free
  exact H.leftE i ((mem_insert.mp hi).resolve_left ne) ok

theorem allOutside (b : Built f) (P : Cell → Dir → Prop) (g : Coat f P) : Outside f P := by
  induction b generalizing P with
  | one =>
    have h := (g.s headCell (by simp [seed]) (by simp [dst,seed])).mp g.head
    have e := (g.e headCell (by simp [seed]) (by simp [src,seed])).mp h
    constructor <;> intro i hi <;> simp [seed] at hi <;> subst i <;> intro _ <;> first | exact g.head | exact e
  | N b x n h ih => exact outsideNorth b x n h P g (ih P)
  | E b x n h ih => exact outsideEast b x n h P g (ih P)
  | NE b _ u _ cu cv fu fv _ h ih => exact outsideDouble b u cu cv fu fv h P g ih

def exterior (f : Fish) (w : List Cell) (x : Cell) (d : Dir) :=
  Relation.EqvGen (passage f w) (headCell,Dir.S) (x,d)

theorem followSector {w : List Cell} {d e : Dir} (h : passage f w (x,d) (y,e)) :
    exterior f w x d ↔ exterior f w y e :=
  let link := Relation.EqvGen.rel _ _ h
  ⟨fun a => Relation.EqvGen.trans _ _ _ a link,
   fun a => Relation.EqvGen.trans _ _ _ a (Relation.EqvGen.symm _ _ link)⟩

theorem freeSector (w : List Cell) (d : Dir) (n : ¬∃ y, bond f d x y) :
    exterior f w x d ↔ exterior f w x (prevD d) :=
  followSector (Or.inl ⟨rfl,rfl,fun ⟨y,t,_⟩ => n ⟨y,t⟩⟩)

theorem boundaryCoat (f : Fish) (w : List Cell) : Coat f (exterior f w) := by
  constructor
  · exact Relation.EqvGen.refl _
  · intro x y h
    exact ⟨followSector (Or.inr ⟨h,rfl⟩),(followSector (d:=.S) (e:=.W) (x:=y) (y:=x) (f:=f) (w:=w) (Or.inr ⟨h,rfl⟩)).symm⟩
  · intro x y h
    exact ⟨followSector (Or.inr ⟨h,rfl⟩),(followSector (d:=.W) (e:=.N) (x:=y) (y:=x) (f:=f) (w:=w) (Or.inr ⟨h,rfl⟩)).symm⟩
  · intro x _ no
    exact freeSector _ .N (fun ⟨_,e⟩ => no (inSrc e))
  · intro x _ no
    exact freeSector _ .E (fun ⟨_,e⟩ => no (inSrc e))
  · intro x _ no
    exact freeSector _ .S (fun ⟨_,e⟩ => no (dstOf e))
  intro x _ no
  exact freeSector _ .W (fun ⟨_,e⟩ => no (dstOf e))

theorem prove_claim_29 : claim_29 := by
  rintro F b ⟨w,_,_,⟨x,d,m,uncut,inner⟩,free⟩
  have no := free _ _ ⟨m,uncut,inner⟩
  have g := boundaryCoat F w
  have h := allOutside b _ g
  apply inner
  cases d with
  | N =>
    have u : x ∉ src F.up := by simpa [src,Prod.exists,bond] using no
    exact h.tips x m (freeUp b x u)
  | E =>
    have u : x ∉ src F.down := by simpa [src,Prod.exists,bond] using no
    exact (g.e x m u).mpr (h.tips x m (freeDown b x u))
  | S =>
    have u : x ∉ dst F.up := by simpa [dst,Prod.exists,bond] using no
    exact h.leftN x m u
  | W =>
    have u : x ∉ dst F.down := by simpa [dst,Prod.exists,bond] using no
    exact (g.w x m u).mpr (h.leftE x m u)

theorem prove_claim_30 : claim_30 := by
  intro F b w _ x _ interior st
  obtain ⟨m,n⟩ := mem_sdiff.mp st
  exact interior ((allOutside b _ (boundaryCoat F w)).tips x m n)

theorem straight (h : Built f) (b : Bool) : Proper f.cells (bonds f b) := by
  cases b
  · exact (proper h).2
  exact (proper h).1

theorem nextUnique (h : Built f) {b : Bool} (p : nextStem f b x y) (q : nextStem f b x u) :
    y=u := by
  rcases Relation.ReflTransGen.total_of_right_unique (r:=fun i j => (i,j) ∈ bonds f b)
    (fun _ _ _ a c => (straight h b).out a c) p.2.2.2.1 q.2.2.2.1 with a|a
  · exact (q.2.2.2.2 _ p.2.1 p.2.2.2.1 a).resolve_left p.2.2.1.symm
  exact ((p.2.2.2.2 _ q.2.1 q.2.2.2.1 a).resolve_left q.2.2.1.symm).symm

theorem prevUnique (h : Built f) {b : Bool} (p : nextStem f b y x) (q : nextStem f b u x) :
    y=u := by
  let r := fun i j => (i,j) ∈ bonds f b
  have back : Relator.RightUnique (Function.swap r) :=
    fun _ _ _ a c => (straight h b).back a c
  rcases Relation.ReflTransGen.total_of_right_unique back
      (Relation.reflTransGen_swap.mpr p.2.2.2.1) (Relation.reflTransGen_swap.mpr q.2.2.2.1)
      with a|a
  · exact ((q.2.2.2.2 _ p.1 (Relation.reflTransGen_swap.mp a) p.2.2.2.1).resolve_right p.2.2.1)
  exact ((p.2.2.2.2 _ q.1 (Relation.reflTransGen_swap.mp a) q.2.2.2.1).resolve_right q.2.2.1).symm

theorem sideUnique (h : Built f) {d : Dir} (p : side f d x y) (q : side f d x u) : y=u := by
  cases d
  · exact nextUnique h (b:=true) p q
  · exact nextUnique h (b:=false) p q
  · exact prevUnique h (b:=true) p q
  exact prevUnique h (b:=false) p q

theorem prove_claim_16 : claim_16 := by
  intro F b t
  constructor
  · intro x d y z p q
    exact Subtype.ext (sideUnique b p.1 q.1)
  intro x y d z p q
  have rev : side F (opp d) y x := by cases d <;> exact p.1
  have e : x=z := Subtype.ext (sideUnique b rev q.1)
  subst z
  have := p.2
  have := q.2
  omega

theorem edgeCount (h : Built f) (t : Vtx f) :
    Nat.card (skeleton f).edgeSet+1 ≤ Nat.card (Vtx f) := by
  let A := fun b => src (bonds f b) \ f.filled
  let d := fun b x (e : Sym2 (Vtx f)) => ∃ y z : Vtx f, y.val=x ∧
    nextStem f b y z ∧ e=s(y,z)
  let edge := fun b x => if h : ∃ e, d b x e then Classical.choose h else s(t,t)
  let E := fun b => (A b).image (edge b)
  have mem (b) (i j : Vtx f) (hi : nextStem f b i j) : s(i,j) ∈ E b := by
    have e : ∃ e, d b i.val e := ⟨_,i,j,rfl,hi,rfl⟩
    obtain ⟨w,hx,_⟩ := hi.2.2.2.1.cases_head.resolve_left hi.2.2.1
    refine mem_image.mpr ⟨i.val,mem_sdiff.mpr ⟨inSrc hx,(mem_sdiff.mp hi.1).2⟩,?_⟩
    dsimp [edge]
    rw [dite_eq_left e]
    obtain ⟨u,v,r,p,q⟩ := Classical.choose_spec e
    have z : u=i := Subtype.ext r
    subst u
    have z : v=j := Subtype.ext (nextUnique h p hi)
    rwa [z] at q
  have sub : (skeleton f).edgeFinset ⊆ E true ∪ E false := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨b,p⟩ := ((skeleton f).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he))
      have r : s(i,j) ∈ E b := by
        rcases p with l|l
        · exact mem _ _ _ l
        rw [Sym2.eq_swap]
        exact mem _ _ _ l
      cases b
      · exact mem_union_right _ r
      exact mem_union_left _ r
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le (s:=A true) (f:=edge true)) (card_image_le (s:=A false) (f:=edge false))))
  have v := valid h
  have p : f.filled ⊆ src f.up := v.square.trans inter_subset_left
  have q : f.filled ⊆ src f.down := v.square.trans inter_subset_right
  have r := p.trans v.n
  change (skeleton f).edgeFinset.card ≤ (src f.up \ f.filled).card + (src f.down \ f.filled).card at c
  rw [card_sdiff_of_subset p,card_sdiff_of_subset q] at c
  have eq : Nat.card (Vtx f) = (stems f).card := by simp [Vtx,Nat.card_eq_fintype_card]
  rw [eq]
  have size : (stems f).card=f.cells.card-f.filled.card := card_sdiff_of_subset r
  rw [size,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
  have := card_le_card p
  have := card_le_card q
  have := card_le_card r
  have := v.euler
  omega

def ht (x : Cell) := x.sup List.length
theorem advanceHt (n : x.Nonempty) (d : Bool) : ht x < ht (pushName d x) := by
  obtain ⟨w,hw,h⟩ := exists_max_image x List.length n
  have := Finset.sup_le h
  have l : (w ++ [d]).length ≤ ht (pushName d x) :=
    Finset.le_sup (show w++[d] ∈ pushName d x from mem_image_of_mem _ hw)
  simp only [List.length_append,List.length_cons,List.length_nil] at l
  unfold ht at *
  omega

def squareAt (f : Fish) (x : Cell) :=
  ∃ u v y, (x,u) ∈ f.up ∧ (x,v) ∈ f.down ∧ (u,y) ∈ f.down ∧ (v,y) ∈ f.up
structure Levels (F : Fish) : Prop where
  live : ∀ x ∈ F.cells, x.Nonempty
  rising : ∀ z ∈ F.up ∪ F.down, ht z.1 < ht z.2
  tiles : ∀ x ∈ F.filled, squareAt F x
  spread : ∀ P : Cell → Prop, P headCell →
    (∀ z ∈ F.up ∪ F.down, P z.1 → P z.2) → ∀ x ∈ F.cells, P x

theorem levels (b : Built f) : Levels f := by
  induction b with
  | one => constructor <;> simp [seed,headCell]
  | @N F x _ hx _ _ ih =>
    constructor <;> simp only [upper,insert_union,forall_mem_insert]
    · exact ⟨(ih.live x hx).image _,ih.live⟩
    · exact ⟨advanceHt (ih.live _ hx) _,ih.rising⟩
    · intro a h
      obtain ⟨u,v,w,i,j,k,l⟩ := ih.tiles a h
      exact ⟨u,v,w,mem_insert_of_mem i,j,k,mem_insert_of_mem l⟩
    intro P h l
    have old := ih.spread P h l.2
    exact ⟨l.1 (old _ hx),old⟩
  | @E F x _ hx _ _ ih =>
    constructor <;> simp only [lower,union_insert,forall_mem_insert]
    · exact ⟨(ih.live x hx).image _,ih.live⟩
    · exact ⟨advanceHt (ih.live _ hx) _,ih.rising⟩
    · intro a h
      obtain ⟨u,v,w,i,j,k,l⟩ := ih.tiles a h
      exact ⟨u,v,w,i,mem_insert_of_mem j,mem_insert_of_mem k,l⟩
    intro P h l
    have old := ih.spread P h l.2
    exact ⟨l.1 (old _ hx),old⟩
  | @NE F c u v _ _ hu hv i j _ _ _ _ ih =>
    constructor <;> simp only [glue,insert_union,union_insert,forall_mem_insert]
    · exact ⟨((ih.live u hu).image _).mono subset_union_left,ih.live⟩
    · exact ⟨(advanceHt (ih.live u hu) false).trans_le (Finset.sup_mono subset_union_left),
        (advanceHt (ih.live v hv) true).trans_le (Finset.sup_mono subset_union_right),ih.rising⟩
    · refine ⟨⟨u,v,_,mem_insert_of_mem i,mem_insert_of_mem j,mem_insert_self _ _,mem_insert_self _ _⟩,?_⟩
      intro a h
      obtain ⟨l,r,w,m,n,o,p⟩ := ih.tiles a h
      exact ⟨l,r,w,mem_insert_of_mem m,mem_insert_of_mem n,mem_insert_of_mem o,mem_insert_of_mem p⟩
    intro P h l
    have old := ih.spread P h l.2.2
    exact ⟨l.1 (old _ hu),old⟩

theorem grow (b : Built f) {d : Bool} (e : (x,y) ∈ bonds f d) : ht x < ht y := by
  apply (levels b).rising (x,y)
  cases d
  · exact mem_union_right _ e
  exact mem_union_left _ e

theorem climbs (b : Built f) {d : Bool} (e : reach f d x y) (ne : x≠y) : ht x < ht y := by
  induction e with
  | refl => contradiction
  | @tail y z _ h ih =>
    by_cases t : x=y
    · subst y;exact grow b h
    exact (ih t).trans (grow b h)

theorem alongLine (h : Built f) {i j : Vtx f} {d : Bool} (e : reach f d i j) :
    (skeleton f).Reachable i j := by
  suffices ∀ n, ∀ x y : Vtx f, reach f d x y → ht y.val - ht x.val ≤ n →
      (skeleton f).Reachable x y from this _ i j e le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y p le
    by_cases eq : x.val=y.val
    · rw [Subtype.ext eq]
    by_cases q : ∀ z ∈ stems f, reach f d x z → reach f d z y → z=x.val ∨ z=y.val
    · exact SimpleGraph.Adj.reachable (G:=skeleton f)
        (show linked f x y from ⟨d,Or.inl ⟨x.2,y.2,eq,p,q⟩⟩)
    push Not at q
    obtain ⟨z,hz,u,v,nx,ny⟩ := q
    have := climbs h u nx.symm
    have := climbs h v ny
    exact (ih (ht z - ht x.val) (by omega) x ⟨z,hz⟩ u le_rfl).trans
      (ih (ht y.val-ht z) (by omega) ⟨z,hz⟩ y v le_rfl)

-- Every cell has a stem farther along each strip, allowing equality.
-- All these stems are in one connected component.
structure Cone (f : Fish) (x : Cell) : Prop where
  stopAt : ∀ d, ∃ y : Vtx f, reach f d x y
  same : ∀ d e (y z : Vtx f), reach f d x y → reach f e x z → (skeleton f).Reachable y z

theorem cones (h : Built f) (hx : x ∈ f.cells) : Cone f x := by
  let top := f.cells.sup ht
  suffices ∀ n y, y ∈ f.cells → top - ht y ≤ n → Cone f y from this _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x m l
    by_cases stem : x ∉ f.filled
    · let a : Vtx f := ⟨x,mem_sdiff.mpr ⟨m,stem⟩⟩
      exact ⟨fun _ => ⟨a,.refl⟩,fun _ _ y z p q =>
        (alongLine h (i:=a) (j:=y) p).symm.trans (alongLine h (i:=a) (j:=z) q)⟩
    obtain ⟨u,v,w,i,j,a,b⟩ := (levels h).tiles x (not_not.mp stem)
    have later {d z} (k : (x,z) ∈ bonds f d) : Cone f z := by
      have mem := ((straight h d).ends k).2
      have bd : ht z ≤ top := Finset.le_sup mem
      have := grow h k
      exact ih (top-ht z) (by omega) z mem le_rfl
    let r := fun d : Bool => if d then u else v
    have edge (d) : (x,r d) ∈ bonds f d := by cases d;exact j;exact i
    have diag (d) : (r d,w) ∈ bonds f (!d) := by cases d;exact b;exact a
    have mw := ((proper h).2.ends a).2
    have bd : ht w ≤ top := Finset.le_sup mw
    have := grow h (d:=true) i
    have := grow h (d:=false) a
    have last := ih (top-ht w) (by omega) w mw le_rfl
    refine ⟨?_,?_⟩
    · intro d
      obtain ⟨z,hz⟩ := (later (edge d)).stopAt d
      exact ⟨z,.head (edge d) hz⟩
    obtain ⟨z,p⟩ := last.stopAt true
    have link (d) (y : Vtx f) (q : reach f d x y) : (skeleton f).Reachable y z := by
      obtain ⟨v',k,k'⟩ := q.cases_head.resolve_left (fun e =>
        (mem_sdiff.mp y.2).2 (e ▸ not_not.mp stem))
      have eq := (straight h d).out k (edge d)
      subst v'
      obtain ⟨t,l⟩ := last.stopAt (!d)
      exact ((later (edge d)).same d (!d) y t k' (.head (diag d) l)).trans
        (last.same _ _ t z l p)
    exact fun _ _ _ _ e e' => (link _ _ e).trans (link _ _ e').symm

theorem prove_claim_6 : claim_6 := by
  intro F h
  have head : headCell ∈ F.cells := by
    induction h with
    | one => simp [seed]
    | _ => exact mem_insert_of_mem (by assumption)
  obtain ⟨t,r⟩ := (cones h head).stopAt true
  have cover (x : Cell) (m : x ∈ F.cells) :
      ∀ d (z : Vtx F), reach F d x z → (skeleton F).Reachable t z := by
    apply (levels h).spread (fun y => ∀ d (z : Vtx F), reach F d y z →
      (skeleton F).Reachable t z) _ _ x m
    · exact fun _ _ u => (cones h head).same _ _ _ _ r u
    rintro ⟨u,v⟩ edge ih d z p
    obtain ⟨e,b⟩ : ∃ e, (u,v) ∈ bonds F e := by
      rcases mem_union.mp edge with a|a
      · exact ⟨true,a⟩
      exact ⟨false,a⟩
    have c := cones h ((straight h e).ends b).2
    obtain ⟨w,l⟩ := c.stopAt e
    exact (ih _ w (.head b l)).trans (c.same _ _ _ _ l p)
  have link (i : Vtx F) := cover _ (mem_sdiff.mp i.2).1 true i .refl
  have : Nonempty ↥(stems F) := ⟨t⟩
  have conn : (skeleton F).Connected := ⟨fun i j => (link i).symm.trans (link j)⟩
  exact SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨conn,le_antisymm (edgeCount h t) conn.card_vert_le_card_edgeSet_add_one⟩

end Audit.A8255
