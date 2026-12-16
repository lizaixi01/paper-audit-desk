import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546

open Set Filter Topology

abbrev U := ↥unitInterval

abbrev Op := U → U → U

def Cont (T : Op) : Prop := Continuous (Function.uncurry T)

def Increasing {X : Type} [LE X] (S : X → X → X) : Prop :=
  ∀ ⦃x y z w⦄, x ≤ z → y ≤ w → S x y ≤ S z w

def TwoSided {X : Type} (S : X → X → X) (e : X) := ∀ x, S e x = x ∧ S x e = x

structure Conorm {X : Type} [PartialOrder X] [OrderBot X] (S : X → X → X) : Prop where
  mono : Increasing S
  iden : TwoSided S ⊥
  comm : ∀ x y, S x y = S y x
  assoc : ∀ x y z, S (S x y) z = S x (S y z)

theorem Conorm.unit {X : Type} [PartialOrder X] [OrderBot X] {S : X → X → X}
    (s : Conorm S) (x : X) : S ⊥ x = x := (s.iden x).1

theorem Conorm.one {X : Type} [PartialOrder X] [OrderBot X] {S : X → X → X}
    (s : Conorm S) (x : X) : S x ⊥ = x := (s.iden x).2

theorem Conorm.fst {X : Type} [PartialOrder X] [OrderBot X] {S : X → X → X}
    (s : Conorm S) (x y : X) : x ≤ S x y := (s.one x).ge.trans (s.mono le_rfl bot_le)

theorem Conorm.snd {X : Type} [PartialOrder X] [OrderBot X] {S : X → X → X}
    (s : Conorm S) (x y : X) : y ≤ S x y := (s.unit y).ge.trans (s.mono bot_le le_rfl)

theorem Conorm.last {X : Type} [PartialOrder X] [BoundedOrder X] {S : X → X → X}
    (s : Conorm S) (x : X) : S x ⊤ = ⊤ := top_unique (s.snd _ _)

theorem Conorm.top {X : Type} [PartialOrder X] [BoundedOrder X] {S : X → X → X}
    (s : Conorm S) (x : X) : S ⊤ x = ⊤ := top_unique (s.fst _ _)

def Ids (S : Op) := {x | S x x = x}

theorem ids_closed {S : Op} (c : Cont S) : IsClosed (Ids S) :=
  isClosed_eq (c.comp (continuous_id.prodMk continuous_id)) continuous_id

noncomputable def floorId (S : Op) (x : U) := sSup (Iic x ∩ Ids S)

noncomputable def ceilId (S : Op) (x : U) := sInf (Ici x ∩ Ids S)

theorem floor_great {S : Op} (s : Conorm S) (c : Cont S) (x : U) :
    IsGreatest (Iic x ∩ Ids S) (floorId S x) :=
  ⟨(isClosed_Iic.inter (ids_closed c)).sSup_mem ⟨⊥,show (⊥:U) ≤ x from bot_le,s.one _⟩,
    fun _ h => le_sSup h⟩

theorem ceil_least {S : Op} (s : Conorm S) (c : Cont S) (x : U) :
    IsLeast (Ici x ∩ Ids S) (ceilId S x) :=
  ⟨(isClosed_Ici.inter (ids_closed c)).sInf_mem ⟨⊤,show x ≤ (⊤:U) from le_top,s.top _⟩,
    fun _ h => sInf_le h⟩

structure Component (S : Op) (a b : U) : Prop where
  s : Conorm S
  c : Cont S
  lt : a < b
  lid : S a a = a
  rid : S b b = b
  gap : ∀ y, a < y → y < b → S y y ≠ y

theorem component_at {S : Op} (s : Conorm S) (c : Cont S) {x : U} (h : S x x ≠ x) :
    Component S (floorId S x) (ceilId S x) ∧ floorId S x < x ∧ x < ceilId S x := by
  have p := floor_great s c x
  have q := ceil_least s c x
  have l : floorId S x < x := lt_of_le_of_ne p.1.1 fun e => h (e ▸ (show _ ∈ Ids S from p.1.2))
  have r : x < ceilId S x := lt_of_le_of_ne q.1.1 fun e => h (e.symm ▸ (show _ ∈ Ids S from q.1.2))
  refine ⟨⟨s,c,l.trans r,p.1.2,q.1.2,?_⟩,l,r⟩
  intro y u v k
  rcases le_total y x with m|m
  · exact u.not_ge (p.2 (show y ∈ Iic x ∩ Ids S from ⟨m,k⟩))
  exact v.not_ge (q.2 (show y ∈ Ici x ∩ Ids S from ⟨m,k⟩))

theorem idem_neutral {S : Op} (s : Conorm S) (c : Cont S) {a y : U}
    (h : S a a = a) (p : a ≤ y) : S y a = y := by
  have m : Continuous (fun r => S r a) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨z,_,k⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤) m.continuousOn
    (show y ∈ Icc (S ⊥ a) (S ⊤ a) by rw [s.unit,s.top];exact ⟨p,le_top⟩)
  change S z a = y at k
  rw [← k,s.assoc,h]

theorem Component.left_unit {S : Op} {a b : U} (c : Component S a b) {y : U} (h : a ≤ y) :
    S a y = y := (c.s.comm _ _).trans (idem_neutral c.s c.c c.lid h)

theorem Component.right_unit {S : Op} {a b : U} (c : Component S a b) {y : U} (h : a ≤ y) :
    S y a = y := idem_neutral c.s c.c c.lid h

theorem Component.cap {S : Op} {a b : U} (c : Component S a b) {x y : U} (p : x ≤ b) (q : y ≤ b) :
    S x y ≤ b := (c.s.mono p q).trans_eq c.rid

theorem Component.absorb {S : Op} {a b : U} (c : Component S a b) {x : U} (p : x ≤ b) :
    S b x = b := le_antisymm (c.cap le_rfl p) (c.s.fst _ _)

def reps (S : Op) (a x : U) : ℕ → U
  | 0 => a
  | n+1 => S (reps S a x n) x

theorem reps_zero (S : Op) (a x : U) : reps S a x 0 = a := rfl

theorem reps_succ (S : Op) (a x : U) (n : ℕ) :
    reps S a x (n+1) = S (reps S a x n) x := rfl

theorem reps_mono {S : Op} (s : Conorm S) (a x : U) : Monotone (reps S a x) :=
  monotone_nat_of_le_succ fun _ => s.fst _ _

theorem reps_lo {S : Op} (s : Conorm S) (a x : U) (n : ℕ) : a ≤ reps S a x n :=
  reps_mono s a x (Nat.zero_le n)

theorem reps_hi {S : Op} {a b : U} (c : Component S a b) {x : U} (h : x ≤ b) (n : ℕ) :
    reps S a x n ≤ b := by
  induction n with
  | zero => exact c.lt.le
  | succ n l => exact c.cap l h

theorem reps_one {S : Op} {a b : U} (c : Component S a b) {x : U} (h : a ≤ x) :
    reps S a x 1 = x := c.left_unit h

theorem reps_add {S : Op} {a b : U} (c : Component S a b) (x : U) (n m : ℕ) :
    reps S a x (n+m) = S (reps S a x n) (reps S a x m) := by
  induction m with
  | zero => exact (c.right_unit (reps_lo c.s _ _ _)).symm
  | succ m l =>
    rw [Nat.add_succ,reps_succ,l,reps_succ S a x m,c.s.assoc]

theorem reps_double {S : Op} {a b : U} (c : Component S a b) (x : U) (k : ℕ) :
    reps S a x (k*2) = reps S a (S x x) k := by
  induction k with
  | zero => rfl
  | succ n h =>
    rw [Nat.succ_mul,reps_succ,reps_succ,h,c.s.assoc]
    rfl

theorem reps_large {S : Op} {a b : U} (c : Component S a b) {x y : U}
    (h : a < x) (k : y < b) : ∃ n, y < reps S a x n := by
  by_contra! p
  let z := ⨆ i, reps S a x i
  have l : x ≤ z := (reps_one c h.le).ge.trans (le_iSup _ 1)
  have r : z ≤ y := iSup_le p
  have v : Tendsto (reps S a x) atTop (𝓝 z) := tendsto_atTop_iSup (reps_mono c.s _ _)
  have w : Tendsto (fun i => S (reps S a x i) (reps S a x i)) atTop (𝓝 (S z z)) :=
    c.c.continuousAt.tendsto.comp (v.prodMk_nhds v)
  refine c.gap _ (h.trans_le l) (r.trans_lt k) (le_antisymm (le_of_tendsto w ?_) (c.s.fst _ _))
  exact Eventually.of_forall fun n => (reps_add c x n n).ge.trans (le_iSup _ _)

theorem Component.progress {S : Op} {a b : U} (c : Component S a b)
    {x y : U} (h : a < x) (l : a ≤ y) (r : y < b) : y < S y x := by
  by_contra! k
  obtain ⟨n,p⟩ := reps_large c h r
  apply p.not_ge
  clear p
  induction n with
  | zero => exact l
  | succ n v => exact (c.s.mono v le_rfl).trans k

theorem component_strict {S : Op} {a b : U} (c : Component S a b) {x y z : U}
    (p : a ≤ x) (q : a ≤ y) (h : y < z) (l : S x z < b) : S x y < S x z := by
  have k : Continuous (fun u => S y u) := c.c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r,_,e⟩ := intermediate_value_Icc (le_top : a ≤ ⊤) k.continuousOn
    (show z ∈ Icc (S y a) (S y ⊤) by rw [c.right_unit q,c.s.last];exact ⟨h.le,le_top⟩)
  change S y r = z at e
  have v : a < r := lt_of_not_ge fun v =>
    h.not_ge (e.ge.trans ((c.s.mono le_rfl v).trans_eq (c.right_unit q)))
  have w := c.progress v (p.trans (c.s.fst x y)) ((c.s.mono le_rfl h.le).trans_lt l)
  rwa [c.s.assoc,e] at w

def Arch (S : Op) : Prop :=
  ∀ x ∈ Ioo (⊥ : U) ⊤, ∀ y ∈ Ioo (⊥ : U) ⊤, ∃ n : ℕ, 0 < n ∧ y < reps S ⊥ x n

theorem arch_iff {S : Op} (s : Conorm S) (c : Cont S) :
    Arch S ↔ Component S ⊥ ⊤ := by
  constructor
  · intro h
    refine ⟨s,c,bot_lt_top,s.one _,s.top _,?_⟩
    intro x l r e
    obtain ⟨n,hn,p⟩ := h x ⟨l,r⟩ x ⟨l,r⟩
    apply p.not_ge
    clear p hn
    induction n with
    | zero => exact bot_le
    | succ n ih => exact (s.mono ih le_rfl).trans_eq e
  intro h x hx y hy
  obtain ⟨n,p⟩ := reps_large h hx.1 hy.2
  exact ⟨n,Nat.pos_of_ne_zero (by rintro rfl; exact (not_lt_of_ge bot_le) p),p⟩

noncomputable def linU (a b x : U) : U :=
  ⟨a.val * (1 - x.val) + b.val * x.val, by
    have p : 0 ≤ 1 - x.val := sub_nonneg.mpr x.property.2
    refine ⟨add_nonneg (mul_nonneg a.property.1 p) (mul_nonneg b.property.1 x.property.1),?_⟩
    nlinarith [mul_le_mul_of_nonneg_right a.property.2 p,
      mul_le_mul_of_nonneg_right b.property.2 x.property.1]⟩

theorem lin_bot (a b : U) : linU a b ⊥ = a := by
  apply Subtype.ext
  change a.val * (1 - 0) + b.val * 0 = a.val
  ring

theorem lin_top (a b : U) : linU a b ⊤ = b := by
  apply Subtype.ext
  change a.val * (1 - 1) + b.val * 1 = b.val
  ring

theorem lin_ct (a b : U) : Continuous (linU a b) := by
  unfold linU
  fun_prop

theorem lin_lt {a b : U} (h : a < b) : StrictMono (linU a b) := by
  intro x y p
  change a.val < b.val at h
  change x.val < y.val at p
  change a.val * (1 - x.val) + b.val * x.val < a.val * (1 - y.val) + b.val * y.val
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr p)]

theorem lin_mem {a b : U} (h : a < b) (x : U) : linU a b x ∈ Icc a b :=
  ⟨(lin_bot _ _).ge.trans ((lin_lt h).monotone bot_le),
    ((lin_lt h).monotone le_top).trans_eq (lin_top _ _)⟩

theorem lin_range {a b x : U} (hx : x ∈ Icc a b) : ∃ t, linU a b t = x := by
  obtain ⟨t,_,p⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤)
    (lin_ct a b).continuousOn (show x ∈ Icc (linU a b ⊥) (linU a b ⊤) by
      rw [lin_bot,lin_top]; exact hx)
  exact ⟨t,p⟩

theorem lin_inside {a b x : U} (h : a < b) :
    linU a b x ∈ Ioo a b ↔ x ∈ Ioo ⊥ ⊤ := by
  have t := lin_lt h
  have p := t.lt_iff_lt (a := ⊥) (b := x)
  have q := t.lt_iff_lt (a := x) (b := ⊤)
  rw [lin_bot] at p
  rw [lin_top] at q
  exact and_congr p q

def RelScale (S : Op) (a b : U) (A : Op) : Prop :=
  Conorm A ∧ Cont A ∧ Arch A ∧ ∀ x y, S (linU a b x) (linU a b y) = linU a b (A x y)

def Tile (S : Op) (a b : U) : Prop := a < b ∧ ∃ A, RelScale S a b A

theorem scale_unique {S A B : Op} {a b : U} (h : a < b)
    (p : RelScale S a b A) (q : RelScale S a b B) : A = B := by
  funext x y
  exact (lin_lt h).injective ((p.2.2.2 x y).symm.trans (q.2.2.2 x y))

noncomputable def unlin (a b y : U) : U := sSup {x | linU a b x ≤ y}

theorem unlin_lin {a b : U} (h : a < b) (x : U) : unlin a b (linU a b x) = x :=
  le_antisymm (sSup_le fun _ p => (lin_lt h).le_iff_le.mp p)
    (le_sSup (show x ∈ {t | linU a b t ≤ linU a b x} from le_refl (linU a b x)))

theorem lin_back {a b y : U} (h : a < b) (p : y ∈ Icc a b) :
    linU a b (unlin a b y) = y := by
  obtain ⟨x,rfl⟩ := lin_range p
  rw [unlin_lin h]

theorem Component.tile {S : Op} {a b : U} (h : Component S a b) : Tile S a b := by
  let A : Op := fun x y => unlin a b (S (linU a b x) (linU a b y))
  have lt := lin_lt h.lt
  have e : ∀ x y, S (linU a b x) (linU a b y) = linU a b (A x y) := by
    intro x y
    exact (lin_back h.lt ⟨(lin_mem h.lt x).1.trans (h.s.fst _ _),
      h.cap (lin_mem h.lt x).2 (lin_mem h.lt y).2⟩).symm
  have s : Conorm A := by
    constructor
    · intro x y z w p q
      apply lt.le_iff_le.mp
      rw [← e,← e]
      exact h.s.mono (lt.monotone p) (lt.monotone q)
    · intro x
      constructor
      · apply lt.injective
        rw [← e,lin_bot,h.left_unit (lin_mem h.lt x).1]
      apply lt.injective
      rw [← e,lin_bot,h.right_unit (lin_mem h.lt x).1]
    · intro x y
      apply lt.injective
      rw [← e,← e,h.s.comm]
    intro x y z
    apply lt.injective
    rw [← e,← e,← e,← e,h.s.assoc]
  have ct : Cont A := by
    apply ((lin_ct a b).isClosedEmbedding lt.injective).isEmbedding.continuous_iff.mpr
    have p : linU a b ∘ Function.uncurry A =
        fun v : U × U => S (linU a b v.1) (linU a b v.2) := by
      funext v
      exact (e _ _).symm
    rw [p]
    exact h.c.comp (((lin_ct a b).comp continuous_fst).prodMk ((lin_ct a b).comp continuous_snd))
  refine ⟨h.lt,A,s,ct,(arch_iff s ct).mpr ⟨s,ct,bot_lt_top,s.one _,s.top _,?_⟩,e⟩
  intro x l r w
  have p := (lin_inside h.lt).mpr (show x ∈ Ioo ⊥ ⊤ from ⟨l,r⟩)
  exact h.gap _ p.1 p.2 ((e _ _).trans (congrArg (linU a b) w))

theorem Tile.ends {S : Op} {a b : U} (h : Tile S a b) :
    S a a = a ∧ S b b = b ∧ ∀ x ∈ Ioo a b, S x x ≠ x := by
  obtain ⟨l,A,s,c,d,e⟩ := h
  have v := e ⊥ ⊥
  have w := e ⊤ ⊤
  rw [s.one,lin_bot] at v
  rw [s.top,lin_top] at w
  refine ⟨v,w,?_⟩
  intro x hx j
  obtain ⟨x,rfl⟩ := lin_range (Ioo_subset_Icc_self hx)
  have p := (lin_inside l).mp hx
  exact ((arch_iff s c).mp d).gap x p.1 p.2 ((lin_lt l).injective ((e x x).symm.trans j))

theorem Tile.component {S : Op} {a b : U} (s : Conorm S) (c : Cont S) (h : Tile S a b) :
    Component S a b :=
  ⟨s,c,h.1,h.ends.1,h.ends.2.1,fun _ p q => h.ends.2.2 _ ⟨p,q⟩⟩

theorem Tile.localOp {S : Op} {a b : U} (h : Tile S a b) {x y : U}
    (p : x ∈ Icc a b) (q : y ∈ Icc a b) :
    max x y ≤ S x y ∧ S x y ≤ b ∧ (x = a → S x y = y) ∧ S x y = S y x := by
  obtain ⟨w,A,s,_,_,e⟩ := h
  obtain ⟨x,rfl⟩ := lin_range p
  obtain ⟨y,rfl⟩ := lin_range q
  have l := lin_lt w
  rw [e,e]
  refine ⟨max_le (l.monotone (s.fst _ _)) (l.monotone (s.snd _ _)),
    (lin_mem w _).2,?_,congrArg _ (s.comm _ _)⟩
  intro d
  rw [l.injective (d.trans (lin_bot _ _).symm),s.unit]

theorem Tile.localThree {S : Op} {a b : U} (h : Tile S a b) {x y z : U}
    (p : x ∈ Icc a b) (q : y ∈ Icc a b) (r : z ∈ Icc a b) :
    (y ≤ z → S x y ≤ S x z) ∧ S (S x y) z = S x (S y z) := by
  obtain ⟨w,A,s,_,_,e⟩ := h
  obtain ⟨x,rfl⟩ := lin_range p
  obtain ⟨y,rfl⟩ := lin_range q
  obtain ⟨z,rfl⟩ := lin_range r
  have l := lin_lt w
  rw [e,e,e,e,e]
  exact ⟨fun u => l.monotone (s.mono le_rfl (l.le_iff_le.mp u)),congrArg _ (s.assoc _ _ _)⟩

theorem Tile.reach {S : Op} {a b : U} (h : Tile S a b) {x y : U}
    (p : x ∈ Icc a b) (q : y ∈ Icc a b) (u : x ≤ y) : ∃ z, S x z = y := by
  obtain ⟨w,A,s,c,_,e⟩ := h
  obtain ⟨x,rfl⟩ := lin_range p
  obtain ⟨y,rfl⟩ := lin_range q
  have k : Continuous (A x) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,_,v⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤) k.continuousOn
    (show y ∈ Icc (A x ⊥) (A x ⊤) by
      rw [s.one,s.last];exact ⟨(lin_lt w).le_iff_le.mp u,le_top⟩)
  exact ⟨linU a b z,(e x z).trans (congrArg _ v)⟩

def spanU (i : U × U) := Ioo i.1 i.2

structure OrdRep (S : Op) (F : Set (U × U)) : Prop where
  count : F.Countable
  separate : F.PairwiseDisjoint spanU
  parts : ∀ i ∈ F, Tile S i.1 i.2
  outside : ∀ x y, (¬ ∃ i ∈ F, x ∈ spanU i ∧ y ∈ spanU i) → S x y = max x y

theorem OrdRep.fixed {S : Op} {F : Set (U × U)} (h : OrdRep S F) {e x y : U}
    (u : S e e = e) (p : x ≤ e) (q : e ≤ y) : S x y = y := by
  refine (h.outside x y ?_).trans (max_eq_right (p.trans q))
  rintro ⟨i,hi,l,r⟩
  exact (h.parts i hi).ends.2.2 e ⟨l.1.trans_le p,q.trans_lt r.2⟩ u

theorem OrdRep.basics {S : Op} {F : Set (U × U)} (h : OrdRep S F) (x y : U) :
    max x y ≤ S x y ∧ S x y = S y x ∧ (x ≤ y → ∃ z, S x z = y) := by
  by_cases w : ∃ i ∈ F, x ∈ spanU i ∧ y ∈ spanU i
  · obtain ⟨i,hi,p,q⟩ := w
    have a := h.parts i hi
    have b := a.localOp (Ioo_subset_Icc_self p) (Ioo_subset_Icc_self q)
    exact ⟨b.1,b.2.2.2,a.reach (Ioo_subset_Icc_self p) (Ioo_subset_Icc_self q)⟩
  have v := h.outside x y w
  refine ⟨v.ge,v.trans ?_,fun p => ⟨y,v.trans (max_eq_right p)⟩⟩
  rw [h.outside y x,max_comm]
  rintro ⟨i,hi,p,q⟩
  exact w ⟨i,hi,q,p⟩

theorem OrdRep.row {S : Op} {F : Set (U × U)} (h : OrdRep S F) (x : U) :
    Monotone (S x) := by
  intro y z p
  by_cases w : ∃ i ∈ F, x ∈ spanU i ∧ y ∈ spanU i
  · obtain ⟨i,hi,r,u⟩ := w
    have a := h.parts i hi
    have hx := Ioo_subset_Icc_self r
    have hy := Ioo_subset_Icc_self u
    rcases le_total z i.2 with v|v
    · exact (a.localThree hx hy ⟨hy.1.trans p,v⟩).1 p
    exact (a.localOp hx hy).2.1.trans (v.trans ((le_max_right _ _).trans (h.basics x z).1))
  exact (h.outside x y w).le.trans ((max_le_max le_rfl p).trans (h.basics x z).1)

theorem OrdRep.outer {S : Op} {F : Set (U × U)} (h : OrdRep S F) {x y e : U}
    (u : S e e = e) (p : x ≤ e) (q : e ≤ y) (z : U) :
    S (S x y) z = S x (S y z) ∧ S (S y x) z = S y (S x z) := by
  have c := fun a b => (h.basics a b).2.1
  have d := fun a b => (le_max_left _ _).trans (h.basics a b).1
  rw [c y x,h.fixed u p q,h.fixed u p (q.trans (d _ _))]
  refine ⟨rfl,?_⟩
  rcases le_total e z with v|v
  · rw [h.fixed u p v]
  have k : S x z ≤ e := by
    calc S x z ≤ S x e := h.row _ v
         _ = e := h.fixed u p le_rfl
  rw [c y z,c y (S x z),h.fixed u v q,h.fixed u k q]

theorem OrdRep.assoc {S : Op} {F : Set (U × U)} (h : OrdRep S F) (x y z : U) :
    S (S x y) z = S x (S y z) := by
  have swap (w : S (S z y) x = S z (S y x)) : S (S x y) z = S x (S y z) := by
    rw [(h.basics x y).2.1,(h.basics y z).2.1,(h.basics (S y x) z).2.1,
      (h.basics x (S z y)).2.1,w]
  by_cases p : S y y = y
  · rcases le_total x y with q|q
    · exact (h.outer p q le_rfl z).1
    exact (h.outer p le_rfl q z).2
  have v : ∃ i ∈ F, y ∈ spanU i ∧ y ∈ spanU i :=
    by_contra fun r => p ((h.outside y y r).trans (max_self y))
  obtain ⟨i,hi,m,_⟩ := v
  have a := h.parts i hi
  have r := a.ends
  rcases le_total x i.1 with l|l
  · exact (h.outer r.1 l m.1.le z).1
  rcases le_total i.2 x with u|u
  · exact (h.outer r.2.1 m.2.le u z).2
  rcases le_total z i.1 with o|o
  · exact swap (h.outer r.1 o m.1.le x).1
  rcases le_total i.2 z with d|d
  · exact swap (h.outer r.2.1 m.2.le d x).2
  exact (a.localThree ⟨l,u⟩ (Ioo_subset_Icc_self m) ⟨o,d⟩).2

theorem OrdRep.conorm {S : Op} {F : Set (U × U)} (h : OrdRep S F) : Conorm S := by
  have c := fun a b => (h.basics a b).2.1
  refine ⟨?_,?_,c,h.assoc⟩
  · intro x y z w p q
    rw [c x y,c z w]
    apply (h.row _ p).trans
    rw [c y z,c w z]
    exact h.row _ q
  intro x
  have p : S ⊥ x = x := by
    refine (h.outside ⊥ x ?_).trans (max_eq_right bot_le)
    rintro ⟨i,_,k,_⟩
    exact k.1.not_ge bot_le
  exact ⟨p,(c _ _).trans p⟩

def DivisibleS (S : Op) : Prop := ∀ x y, x ≤ y → ∃ z, S x z = y

theorem low_near {S : Op} (s : Conorm S) (d : DivisibleS S) {x y b : U}
    (l : b < S x y) : ∃ z, b < S x z ∧ ∀ᶠ t in 𝓝 y, z ≤ t := by
  rcases lt_or_ge b x with h|h
  · exact ⟨⊥,h.trans_le (s.fst _ _),Eventually.of_forall fun _ => bot_le⟩
  obtain ⟨a,u,v⟩ := exists_between l
  obtain ⟨z,rfl⟩ := d x a (h.trans u.le)
  have p := lt_of_not_ge fun q => v.not_ge (s.mono le_rfl q)
  exact ⟨z,u,eventually_ge_nhds p⟩

theorem high_near {S : Op} (s : Conorm S) (d : DivisibleS S) {x y b : U}
    (l : S x y < b) : ∃ z, S x z < b ∧ ∀ᶠ t in 𝓝 y, t ≤ z := by
  obtain ⟨a,u,v⟩ := exists_between l
  obtain ⟨z,rfl⟩ := d x a ((s.fst _ _).trans u.le)
  have p := lt_of_not_ge fun q => u.not_ge (s.mono le_rfl q)
  exact ⟨z,v,eventually_le_nhds p⟩

theorem from_div {S : Op} (s : Conorm S) (d : DivisibleS S) : Cont S := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  apply tendsto_order.mpr
  constructor
  · intro b p
    obtain ⟨v,l,q⟩ := low_near s d (show b < S x y from p)
    rw [s.comm] at l
    obtain ⟨u,r,t⟩ := low_near s d l
    rw [s.comm] at r
    filter_upwards [(continuous_fst.tendsto (x,y)).eventually t,
      (continuous_snd.tendsto (x,y)).eventually q] with w a c
    exact r.trans_le (s.mono a c)
  intro b p
  obtain ⟨v,l,q⟩ := high_near s d (show S x y < b from p)
  rw [s.comm] at l
  obtain ⟨u,r,t⟩ := high_near s d l
  rw [s.comm] at r
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually t,
    (continuous_snd.tendsto (x,y)).eventually q] with w a c
  exact lt_of_le_of_lt (s.mono a c) r

theorem OrdRep.cont {S : Op} {F : Set (U × U)} (h : OrdRep S F) : Cont S :=
  from_div h.conorm fun x y => (h.basics x y).2.2

def allParts (S : Op) := {i : U × U | Component S i.1 i.2}

theorem Component.unique {S : Op} {a b d e x : U} (p : Component S a b)
    (q : Component S d e) (l : x ∈ Ioo a b) (r : x ∈ Ioo d e) : a = d ∧ b = e := by
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun u => q.gap _ u (l.1.trans r.2) p.lid
  · exact le_of_not_gt fun u => p.gap _ u (r.1.trans l.2) q.lid
  · exact le_of_not_gt fun u => p.gap _ (l.1.trans r.2) u q.rid
  exact le_of_not_gt fun u => q.gap _ (r.1.trans l.2) u p.rid

theorem max_out {S : Op} (s : Conorm S) (c : Cont S) {x y : U}
    (p : x ≤ y) (v : ¬ ∃ i ∈ allParts S, x ∈ spanU i ∧ y ∈ spanU i) : S x y = y := by
  have w := ceil_least s c x
  have l : ceilId S x ≤ y := by
    by_contra! h
    have r : S x x ≠ x := fun j =>
      h.not_ge ((w.2 (show x ∈ Ici x ∩ Ids S from ⟨le_refl x,j⟩)).trans p)
    obtain ⟨a,b,e⟩ := component_at s c r
    exact v ⟨(floorId S x,ceilId S x),a,⟨b,e⟩,⟨b.trans_le p,h⟩⟩
  rw [s.comm]
  exact le_antisymm ((s.mono le_rfl w.1.1).trans_eq (idem_neutral s c w.1.2 l)) (s.fst _ _)

theorem canonical {S : Op} (s : Conorm S) (c : Cont S) : OrdRep S (allParts S) := by
  have d : (allParts S).PairwiseDisjoint spanU := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro x l r
    have k := Component.unique hi hj l r
    exact ne (Prod.ext k.1 k.2)
  refine ⟨d.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun _ h => nonempty_Ioo.mpr (Component.lt h)),d,fun _ h => Component.tile h,?_⟩
  intro x y p
  rcases le_total x y with l|l
  · exact (max_out s c l p).trans (max_eq_right l).symm
  rw [s.comm,max_eq_left l]
  apply max_out s c l
  rintro ⟨i,h,q,r⟩
  exact p ⟨i,h,r,q⟩

theorem OrdRep.unique {S : Op} {F : Set (U × U)} (h : OrdRep S F) : F = allParts S := by
  apply Set.Subset.antisymm
  · exact fun i hi => (h.parts _ hi).component h.conorm h.cont
  intro i p
  have a : Component S i.1 i.2 := p
  obtain ⟨x,l,r⟩ := exists_between a.lt
  have z : ∃ j ∈ F, x ∈ spanU j ∧ x ∈ spanU j :=
    by_contra fun t => a.gap _ l r ((h.outside x x t).trans (max_self x))
  obtain ⟨j,hj,q,_⟩ := z
  have w := a.unique ((h.parts j hj).component h.conorm h.cont) ⟨l,r⟩ q
  exact (show i = j from Prod.ext w.1 w.2).symm ▸ hj

def claim_1 : Prop :=
  ∀ S : Op, Conorm S ∧ Cont S ↔
    ∃! F : Set (U × U), OrdRep S F ∧ ∀ i ∈ F, ∃! A, RelScale S i.1 i.2 A

theorem prove_claim_1 : claim_1 := by
  intro S
  constructor
  · rintro ⟨s,c⟩
    have h := canonical s c
    refine ⟨allParts S,⟨h,?_⟩,fun _ r => r.1.unique⟩
    intro i p
    obtain ⟨l,A,e⟩ := h.parts _ p
    exact ⟨A,e,fun _ q => scale_unique l q e⟩
  rintro ⟨_,⟨h,_⟩,_⟩
  exact ⟨h.conorm,h.cont⟩

abbrev MapU := U → U

noncomputable def pinv (f : MapU) (y : U) := sSup {x | f x < y}
noncomputable def low (f : MapU) (x : U) := sSup (f '' Iio x)
noncomputable def high (f : MapU) (x : U) := sInf (f '' Ioi x)
noncomputable def origin (f : MapU) := high f ⊥
noncomputable def retractU (f : MapU) (y : U) := f (pinv f y)
noncomputable def generated (S : Op) (f : MapU) : Op :=
  fun x y => pinv f (S (f x) (f y))
noncomputable def onRange (S : Op) (f : MapU) : Op :=
  fun x y => retractU f (S x y)

theorem low_le {f : MapU} (h : StrictMono f) (x : U) : low f x ≤ f x := by
  apply sSup_le
  rintro _ ⟨a,p,rfl⟩
  exact (h p).le

theorem le_high {f : MapU} (h : StrictMono f) (x : U) : f x ≤ high f x := by
  apply le_sInf
  rintro _ ⟨a,p,rfl⟩
  exact (h p).le

theorem high_low {f : MapU} (h : StrictMono f) {x y : U} (l : x < y) :
    high f x < low f y := by
  obtain ⟨u,p,q⟩ := exists_between l
  obtain ⟨v,m,n⟩ := exists_between q
  exact lt_of_le_of_lt (sInf_le (mem_image_of_mem f (show u ∈ Ioi x from p)))
    ((h m).trans_le (le_sSup (mem_image_of_mem f (show v ∈ Iio y from n))))

theorem high_lt {f : MapU} (h : StrictMono f) {x y : U} (l : x < y) :
    high f x < f y := (high_low h l).trans_le (low_le h _)

theorem lt_low {f : MapU} (h : StrictMono f) {x y : U} (l : x < y) :
    f x < low f y := (le_high h _).trans_lt (high_low h l)

theorem pinv_mono (f : MapU) : Monotone (pinv f) :=
  fun _ _ h => sSup_le_sSup fun _ p => lt_of_lt_of_le p h

theorem pinv_le {f : MapU} (h : StrictMono f) (x y : U) :
    pinv f y ≤ x ↔ y ≤ high f x := by
  constructor
  · intro l
    apply le_sInf
    rintro _ ⟨z,p,rfl⟩
    exact le_of_not_gt fun r => (show x < z from p).not_ge
      ((le_sSup (show z ∈ {t | f t < y} from r)).trans l)
  intro l
  apply sSup_le
  intro z p
  exact le_of_not_gt fun r => (high_lt h r).not_ge ((show f z < y from p).le.trans l)

theorem le_pinv {f : MapU} (h : StrictMono f) (x y : U) :
    x ≤ pinv f y ↔ low f x ≤ y := by
  constructor
  · intro l
    apply sSup_le
    rintro _ ⟨z,p,rfl⟩
    obtain ⟨t,q,r⟩ := lt_sSup_iff.mp ((show z < x from p).trans_le l)
    exact ((h r).trans q).le
  intro l
  by_contra! p
  obtain ⟨z,q,r⟩ := exists_between p
  exact q.not_ge (le_sSup (show z ∈ {t | f t < y} from (lt_low h r).trans_le l))

theorem pinv_iff {f : MapU} (h : StrictMono f) (x y : U) :
    pinv f y = x ↔ y ∈ Icc (low f x) (high f x) := by
  rw [eq_comm,le_antisymm_iff,le_pinv h,pinv_le h]
  rfl

theorem pinv_f {f : MapU} (h : StrictMono f) (x : U) : pinv f (f x) = x :=
  (pinv_iff h x _).mpr ⟨low_le h _,le_high h _⟩

theorem pinv_ct {f : MapU} (h : StrictMono f) : Continuous (pinv f) :=
  (pinv_mono f).continuous_of_surjective fun x => ⟨f x,pinv_f h x⟩

theorem ret_mono {f : MapU} (h : StrictMono f) : Monotone (retractU f) :=
  h.monotone.comp (pinv_mono f)

theorem ret_f {f : MapU} (h : StrictMono f) (x : U) : retractU f (f x) = f x :=
  congrArg f (pinv_f h x)

theorem ret_mem {f : MapU} (h : StrictMono f) {x : U} (p : x ∈ range f) :
    retractU f x = x := by
  obtain ⟨x,rfl⟩ := p
  exact ret_f h x

theorem ret_le {f : MapU} (h : StrictMono f) {x y : U} (p : y ∈ range f) (q : x ≤ y) :
    retractU f x ≤ y := (ret_mono h q).trans_eq (ret_mem h p)

theorem le_ret {f : MapU} (h : StrictMono f) {x y : U} (p : x ∈ range f) (q : x ≤ y) :
    x ≤ retractU f y := (ret_mem h p).ge.trans (ret_mono h q)

theorem origin_lt {f : MapU} (h : StrictMono f) {x : U} (p : ⊥ < x) :
    origin f < f x := high_lt h p

theorem origin_lim {f : MapU} (h : StrictMono f) :
    Tendsto f (𝓝[>] (⊥:U)) (𝓝 (origin f)) := by
  have := nhdsGT_neBot_of_exists_gt (show ∃ x : U, ⊥ < x from ⟨⊤,bot_lt_top⟩)
  simpa only [h.monotone.rightLim_eq_sInf,origin,high] using h.monotone.tendsto_rightLim ⊥

def AtZero (T : Op) : Prop := ContinuousAt (Function.uncurry T) (⊥,⊥) ∧ T ⊥ ⊥ = ⊥

def Border (T : Op) : Prop :=
  ∀ p : U × U, (p.1 = ⊥ ∨ p.1 = ⊤ ∨ p.2 = ⊥ ∨ p.2 = ⊤) →
    ContinuousAt (Function.uncurry T) p

def BConorm (T : Op) : Prop := Border T ∧ Conorm T

def IdOrigin (S : Op) (f : MapU) : Prop := S (origin f) (origin f) = origin f

theorem gen_comm {S : Op} (s : Conorm S) (f : MapU) (x y : U) :
    generated S f x y = generated S f y x := congrArg (pinv f) (s.comm _ _)

theorem gen_mono {S : Op} {f : MapU} (s : Conorm S) (h : StrictMono f) :
    Increasing (generated S f) :=
  fun _ _ _ _ p q => pinv_mono _ (s.mono (h.monotone p) (h.monotone q))

theorem gen_fst {S : Op} {f : MapU} (s : Conorm S) (h : StrictMono f) (x y : U) :
    x ≤ generated S f x y := (pinv_f h x).ge.trans (pinv_mono _ (s.fst _ _))

theorem atzero_id {S : Op} {f : MapU} (s : Conorm S) (c : Cont S) (h : StrictMono f)
    (p : AtZero (generated S f)) : IdOrigin S f := by
  have := nhdsGT_neBot_of_exists_gt (show ∃ x : U, ⊥ < x from ⟨⊤,bot_lt_top⟩)
  have v : Tendsto (fun x => generated S f x x) (𝓝[>] (⊥:U))
      (𝓝 (pinv f (S (origin f) (origin f)))) :=
    (pinv_ct h).continuousAt.tendsto.comp
      (c.continuousAt.tendsto.comp ((origin_lim h).prodMk_nhds (origin_lim h)))
  have w : Tendsto (fun x => generated S f x x) (𝓝[>] (⊥:U)) (𝓝 (generated S f ⊥ ⊥)) :=
    p.1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.prodMk_nhds tendsto_id))
  exact le_antisymm ((pinv_le h ⊥ _).mp ((tendsto_nhds_unique v w).trans p.2).le) (s.fst _ _)

theorem gen_base {S : Op} {f : MapU} (s : Conorm S) (c : Cont S) (h : StrictMono f)
    (p : IdOrigin S f) (x : U) : generated S f x ⊥ = x := by
  refine le_antisymm ((pinv_le h x _).mpr ?_) (gen_fst s h _ _)
  rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ x) with q|q
  · subst x
    exact (s.mono (le_high h _) (le_high h _)).trans_eq p
  exact (s.mono le_rfl (le_high h ⊥)).trans
    ((idem_neutral s c p (origin_lt h q).le).le.trans (le_high h _))

theorem gen_bot_ct {S : Op} {f : MapU} (s : Conorm S) (c : Cont S) (h : StrictMono f)
    (p : IdOrigin S f) (x : U) : ContinuousAt (Function.uncurry (generated S f)) (x,⊥) := by
  apply tendsto_order.mpr
  change (∀ a < generated S f x ⊥, _) ∧ (∀ a, generated S f x ⊥ < a → _)
  rw [gen_base s c h p]
  constructor
  · intro a l
    filter_upwards [(continuous_fst.tendsto (x,⊥)).eventually (lt_mem_nhds l)] with v q
    exact lt_of_lt_of_le q (gen_fst s h v.1 v.2)
  intro b l
  obtain ⟨z,u,v⟩ := exists_between l
  have t : Tendsto (generated S f z) (𝓝[>] (⊥:U)) (𝓝 (pinv f (S (f z) (origin f)))) :=
    (pinv_ct h).continuousAt.tendsto.comp
      (c.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (origin_lim h)))
  rw [idem_neutral s c p (origin_lt h (bot_lt_of_lt u)).le,pinv_f h] at t
  have := nhdsGT_neBot_of_exists_gt (show ∃ x : U, ⊥ < x from ⟨⊤,bot_lt_top⟩)
  obtain ⟨w,k,r⟩ := (eventually_mem_nhdsWithin.and (t.eventually (gt_mem_nhds v))).exists
  filter_upwards [(continuous_fst.tendsto (x,⊥)).eventually (gt_mem_nhds u),
    (continuous_snd.tendsto (x,⊥)).eventually (gt_mem_nhds (show ⊥ < w from k))] with a i j
  exact (gen_mono s h i.le j.le).trans_lt r

theorem gen_top_ct {S : Op} {f : MapU} (s : Conorm S) (h : StrictMono f) (x : U) :
    ContinuousAt (Function.uncurry (generated S f)) (⊤,x) := by
  apply tendsto_order.mpr
  have p : generated S f ⊤ x = ⊤ := top_unique (gen_fst s h _ _)
  change (∀ a < generated S f ⊤ x, _) ∧ (∀ a, generated S f ⊤ x < a → _)
  rw [p]
  refine ⟨?_,fun _ l => (l.not_ge le_top).elim⟩
  intro a l
  filter_upwards [(continuous_fst.tendsto (⊤,x)).eventually (lt_mem_nhds l)] with v q
  exact lt_of_lt_of_le q (gen_fst s h v.1 v.2)

theorem swap_ct {S : Op} {f : MapU} (s : Conorm S) {x y : U}
    (p : ContinuousAt (Function.uncurry (generated S f)) (x,y)) :
    ContinuousAt (Function.uncurry (generated S f)) (y,x) := by
  have e : Function.uncurry (generated S f) = Function.uncurry (generated S f) ∘ Prod.swap := by
    funext v
    exact gen_comm s _ _ _
  rw [e]
  exact ContinuousAt.comp (x := (y,x)) (f := Prod.swap) p continuous_swap.continuousAt

theorem gen_border {S : Op} {f : MapU} (s : Conorm S) (c : Cont S) (h : StrictMono f)
    (p : IdOrigin S f) : Border (generated S f) := by
  rintro ⟨x,y⟩ (e|e|e|e)
  · change x = ⊥ at e
    subst x
    exact swap_ct s (gen_bot_ct s c h p y)
  · change x = ⊤ at e
    subst x
    exact gen_top_ct s h y
  · change y = ⊥ at e
    subst y
    exact gen_bot_ct s c h p x
  change y = ⊤ at e
  subst y
  exact swap_ct s (gen_top_ct s h x)

def claim_2 : Prop :=
  ∀ (f : MapU) (S : Op), StrictMono f → Conorm S → Cont S →
    (AtZero (generated S f) ↔ IdOrigin S f) ∧
    (IdOrigin S f ↔ Border (generated S f) ∧ ∀ x, generated S f x ⊥ = x)

theorem prove_claim_2 : claim_2 := by
  intro f S h s c
  have a := atzero_id s c h
  exact ⟨⟨a,fun p => ⟨gen_bot_ct s c h p _,gen_base s c h p _⟩⟩,
    ⟨fun p => ⟨gen_border s c h p,gen_base s c h p⟩,
      fun r => a ⟨r.1 _ (Or.inl rfl),r.2 _⟩⟩⟩

def AssocOn (T : Op) (M : Set U) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, T (T x y) z = T x (T y z)

def Semi (T : Op) (M : Set U) : Prop :=
  (∀ x ∈ M, ∀ y ∈ M, T x y ∈ M) ∧ AssocOn T M

theorem sem_iff {f : MapU} (h : StrictMono f) (S : Op) :
    Semi (onRange S f) (range f) ↔
      ∀ x y z, generated S f (generated S f x y) z = generated S f x (generated S f y z) := by
  constructor
  · intro v x y z
    exact h.injective (v.2 _ (mem_range_self x) _ (mem_range_self y) _ (mem_range_self z))
  intro v
  refine ⟨fun _ _ _ _ => ⟨_,rfl⟩,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
  exact congrArg f (v x y z)

theorem bconorm_iff {S : Op} {f : MapU} (s : Conorm S) (c : Cont S) (h : StrictMono f) :
    BConorm (generated S f) ↔ IdOrigin S f ∧ Semi (onRange S f) (range f) := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨(prove_claim_2 f S h s c).2.mpr ⟨p,q.one⟩,(sem_iff h S).mpr q.assoc⟩
  rintro ⟨p,q⟩
  have v := gen_base s c h p
  exact ⟨gen_border s c h p,gen_mono s h,fun x => ⟨(gen_comm s f _ _).trans (v x),v x⟩,
    gen_comm s f,(sem_iff h S).mp q⟩

def Single (S : Op) (f : MapU) : Prop :=
  ∃ a b, Component S a b ∧ ∀ x ∈ Ioo (⊥:U) ⊤, f x ∈ Ioo a b

abbrev Triple := U × U × U
abbrev GroupU := Set Triple

def window (i : Triple) := Icc i.1 i.2.2
def middle (G : GroupU) := (fun i : Triple => i.2.1) '' G
def initial (f : MapU) (G : GroupU) :=
  {u | ∃ i ∈ G, i.2.1 ≠ f ⊥ ∧ u ∈ Icc i.1 i.2.1}

structure Gaps (M : Set U) (G : GroupU) : Prop where
  ne : G.Nonempty
  count : G.Countable
  sep : G.PairwiseDisjoint window
  good : ∀ i ∈ G, i.1 < i.2.2 ∧ M ∩ window i = {i.2.1}
  covers : ∀ y, y ∉ M → ∃ i ∈ G, y ∈ window i

def Associated (M : Set U) (G : GroupU) : Prop :=
  (M = univ ∧ G = {(⊤,⊤,⊤)}) ∨ (M ≠ univ ∧ Gaps M G)

def D0 (f : MapU) (G : GroupU) : Prop :=
  ∀ i ∈ G, i.2.1 ≠ f ⊥ → i.2.2 < ⊤ → i.2.1 < i.2.2

def D1 (S : Op) (f : MapU) (G : GroupU) : Prop :=
  ∀ x ∈ range f \ {⊤}, ∀ y ∈ middle G \ {f ⊥}, S x y ∉ range f \ middle G

def D2 (S : Op) (f : MapU) (G : GroupU) : Prop :=
  ∀ x ∈ range f \ {⊤}, ∀ y ∈ initial f G, S x y ∉ range f \ middle G

def D3 (S : Op) (f : MapU) (G : GroupU) : Prop :=
  ∀ x ∈ range f, ∀ y ∈ range f \ middle G, ∀ i ∈ G, i.2.1 ≠ f ⊥ → i.2.2 < ⊤ → S x y ≠ i.2.2

def D4 (S : Op) (f : MapU) (G : GroupU) : Prop := Semi (onRange S f) (middle G)

def D5 (S : Op) (f : MapU) (G : GroupU) : Prop :=
  ∀ x ∈ (range f \ {⊤}) ∪ initial f G, ∀ y ∈ initial f G, S x y ∉ range f \ middle G

def D234 (S : Op) (f : MapU) (G : GroupU) := D2 S f G ∧ D3 S f G ∧ D4 S f G
def Dall (S : Op) (f : MapU) (G : GroupU) := D0 f G ∧ D1 S f G ∧ D234 S f G ∧ D5 S f G

theorem ret_single {f : MapU} (h : StrictMono f) {a b u y : U}
    (v : range f ∩ Icc a b = {u}) (p : y ∈ Icc a b) : retractU f y = u := by
  have m : u ∈ range f ∩ Icc a b := v.symm ▸ mem_singleton _
  obtain ⟨x,rfl⟩ := m.1
  apply congrArg f
  apply (pinv_iff h _ _).mpr
  constructor
  · apply sSup_le
    rintro _ ⟨z,q,rfl⟩
    have l := h (show z < x from q)
    by_contra! k
    have b' : f z ∈ range f ∩ Icc a b :=
      ⟨mem_range_self _,p.1.trans k.le,l.le.trans m.2.2⟩
    rw [v] at b'
    exact l.ne b'
  apply le_sInf
  rintro _ ⟨z,q,rfl⟩
  have l := h (show x < z from q)
  by_contra! k
  have b' : f z ∈ range f ∩ Icc a b :=
    ⟨mem_range_self _,m.2.1.trans l.le,k.le.trans p.2⟩
  rw [v] at b'
  exact l.ne' b'

theorem Associated.reps {M : Set U} {G : GroupU} (p : Associated M G) (i : Triple)
    (k : i ∈ G) : M ∩ window i = {i.2.1} := by
  rcases p with ⟨rfl,rfl⟩|⟨_,a⟩
  · obtain rfl := mem_singleton_iff.mp k
    simp [window]
  exact (a.good i k).2

theorem Associated.at {M : Set U} {G : GroupU} (p : Associated M G) {i : Triple}
    (k : i ∈ G) : i.2.1 ∈ M ∩ window i := by
  rw [p.reps _ k]
  exact mem_singleton _

theorem Associated.sub {M : Set U} {G : GroupU} (p : Associated M G) : middle G ⊆ M := by
  rintro _ ⟨i,q,rfl⟩
  exact (p.at q).1

theorem d21 {S : Op} {f : MapU} {G : GroupU} (p : Associated (range f) G)
    (d : D2 S f G) : D1 S f G := by
  rintro x hx _ ⟨⟨i,q,rfl⟩,r⟩
  exact d x hx _ ⟨i,q,r,(p.at q).2.1,le_refl _⟩

noncomputable def paste (a b : U) (A : Op) : Op := fun x y =>
  if x ∈ Ioo a b ∧ y ∈ Ioo a b then linU a b (A (unlin a b x) (unlin a b y))
  else max x y

theorem paste_scale {a b : U} (l : a < b) {A : Op} (s : Conorm A)
    (x y : U) : paste a b A (linU a b x) (linU a b y) = linU a b (A x y) := by
  unfold paste
  simp only [lin_inside l]
  split_ifs with h
  · rw [unlin_lin l,unlin_lin l]
  rw [← (lin_lt l).monotone.map_max]
  apply congrArg
  rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ x) with rfl|u
  · rw [max_eq_right bot_le,s.unit]
  rcases eq_or_lt_of_le (le_top : x ≤ (⊤:U)) with d|v
  · rw [d,max_eq_left le_top,s.top]
  rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ y) with d|w
  · rw [← d,max_eq_left bot_le,s.one]
  rcases eq_or_lt_of_le (le_top : y ≤ (⊤:U)) with d|t
  · rw [d,max_eq_right le_top,s.last]
  exact (h ⟨⟨u,v⟩,w,t⟩).elim

theorem paste_rep {a b : U} (l : a < b) {A : Op} (k : Component A ⊥ ⊤) :
    OrdRep (paste a b A) {(a,b)} := by
  refine ⟨countable_singleton _,?_,?_,?_⟩
  · intro i hi j hj ne
    exact (ne ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm)).elim
  · intro i hi
    obtain rfl := mem_singleton_iff.mp hi
    exact ⟨l,A,k.s,k.c,(arch_iff k.s k.c).mpr k,paste_scale l k.s⟩
  intro x y p
  exact ite_eq_right fun r => p ⟨(a,b),mem_singleton _,r⟩

theorem paste_component {a b : U} (l : a < b) {A : Op} (k : Component A ⊥ ⊤) :
    Component (paste a b A) a b := by
  have p := paste_rep l k
  exact (p.parts (a,b) (mem_singleton _)).component p.conorm p.cont

theorem lift_pinv {a b : U} (l : a < b) (g : MapU) (t : U) :
    pinv (linU a b ∘ g) (linU a b t) = pinv g t := by
  unfold pinv
  simp only [Function.comp_apply,(lin_lt l).lt_iff_lt]

theorem lift_on {a b : U} (l : a < b) {A : Op} (s : Conorm A) (g : MapU) (x y : U) :
    onRange (paste a b A) (linU a b ∘ g) (linU a b x) (linU a b y) =
      linU a b (onRange A g x y) := by
  unfold onRange retractU
  rw [paste_scale l s,lift_pinv l]
  rfl

theorem lift_gen {a b : U} (l : a < b) {A : Op} (s : Conorm A) (g : MapU) :
    generated (paste a b A) (linU a b ∘ g) = generated A g := by
  funext x y
  unfold generated
  simp only [Function.comp_apply,paste_scale l s,lift_pinv l]

theorem lift_single {a b : U} (l : a < b) {A : Op} (k : Component A ⊥ ⊤)
    {g : MapU} (h : StrictMono g) : Single (paste a b A) (linU a b ∘ g) := by
  refine ⟨a,b,paste_component l k,?_⟩
  intro x p
  exact (lin_inside l).mpr ⟨bot_lt_of_lt (h p.1),lt_top_of_lt (h p.2)⟩

noncomputable def plusU (x y : U) : U :=
  ⟨min 1 (x.val + y.val),le_min zero_le_one (add_nonneg x.property.1 y.property.1),
    min_le_left _ _⟩

theorem add_val (x y : U) : (plusU x y).val = min 1 (x.val + y.val) := rfl

theorem plus_model : Component plusU ⊥ ⊤ := by
  have c : ∀ x y, plusU x y = plusU y x := by
    intro x y
    apply Subtype.ext
    rw [add_val,add_val,add_comm]
  have u : ∀ x, plusU x ⊥ = x := by
    intro x
    apply Subtype.ext
    change min 1 (x.val + 0) = x.val
    rw [add_zero,min_eq_right x.property.2]
  have s : Conorm plusU := by
    refine ⟨?_,fun x => ⟨(c _ _).trans (u x),u x⟩,c,?_⟩
    · intro x y z w p q
      exact min_le_min (le_refl (1:ℝ)) (add_le_add (show x.val ≤ z.val from p)
        (show y.val ≤ w.val from q))
    intro x y z
    apply Subtype.ext
    simp only [add_val]
    have a := x.property.1
    have b := z.property.1
    grind
  refine ⟨s,?_,bot_lt_top,u _,s.top _,?_⟩
  · unfold Cont Function.uncurry plusU
    fun_prop
  intro x l r v
  change 0 < x.val at l
  change x.val < 1 at r
  have p := congrArg Subtype.val v
  rw [add_val] at p
  grind

noncomputable def probU (x y : U) : U :=
  ⟨x.val + y.val - x.val * y.val,by
    constructor
    · nlinarith [x.property.1,y.property.1,x.property.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr y.property.2)]⟩

theorem prob_val (x y : U) : (probU x y).val = x.val + y.val - x.val * y.val := rfl

theorem prob_model : Component probU ⊥ ⊤ := by
  have c : ∀ x y, probU x y = probU y x := by
    intro x y
    apply Subtype.ext
    rw [prob_val,prob_val]
    ring
  have u : ∀ x, probU x ⊥ = x := by
    intro x
    apply Subtype.ext
    change x.val + 0 - x.val * 0 = x.val
    ring
  have s : Conorm probU := by
    refine ⟨?_,fun x => ⟨(c _ _).trans (u x),u x⟩,c,?_⟩
    · intro x y z w p q
      change x.val ≤ z.val at p
      change y.val ≤ w.val at q
      change (probU x y).val ≤ (probU z w).val
      rw [prob_val,prob_val]
      nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr y.property.2),
        mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr z.property.2)]
    intro x y z
    apply Subtype.ext
    simp only [prob_val]
    ring
  refine ⟨s,?_,bot_lt_top,u _,s.top _,?_⟩
  · unfold Cont Function.uncurry probU
    fun_prop
  intro x l r v
  change 0 < x.val at l
  change x.val < 1 at r
  have p := congrArg Subtype.val v
  rw [prob_val] at p
  nlinarith

theorem gaps_of_cover {f : MapU} (h : StrictMono f) {G : GroupU}
    (ne : G.Nonempty) (missing : ∃ x, x ∉ range f)
    (p : ∀ i ∈ G, i.1 < i.2.2 ∧ range f ∩ window i = {i.2.1})
    (q : ∀ y, y ∉ range f → ∃ i ∈ G, y ∈ window i)
    (u : ∀ i ∈ G, ∀ j ∈ G, i.2.1 = j.2.1 → i = j) :
    Associated (range f) G := by
  have d : G.PairwiseDisjoint window := by
    intro i hi j hj v
    apply Set.disjoint_left.mpr
    intro x a b
    exact v (u i hi j hj ((ret_single h (p i hi).2 a).symm.trans (ret_single h (p j hj).2 b)))
  have r : G.Countable := d.countable_of_nonempty_interior fun i hi => by
    obtain ⟨z,w⟩ := nonempty_Ioo.mpr (p i hi).1
    exact ⟨z,interior_maximal Ioo_subset_Icc_self isOpen_Ioo w⟩
  obtain ⟨x,v⟩ := missing
  exact Or.inr ⟨fun e => v (e.symm ▸ mem_univ _),ne,r,d,p,q⟩

def adjStart (a : U) (G : GroupU) : GroupU := {i | i ∈ G ∨ ⊥ < a ∧ i = (⊥,a,a)}

theorem gaps_start {f : MapU} (h : StrictMono f) {G : GroupU}
    (ne : G.Nonempty) (missing : ∃ x, x ∉ range f)
    (p : ∀ i ∈ G, f ⊥ < i.2.1 ∧ i.1 < i.2.2 ∧ range f ∩ window i = {i.2.1})
    (q : ∀ y, f ⊥ < y → y ∉ range f → ∃ i ∈ G, y ∈ window i)
    (u : ∀ i ∈ G, ∀ j ∈ G, i.2.1 = j.2.1 → i = j) :
    Associated (range f) (adjStart (f ⊥) G) := by
  obtain ⟨i,hi⟩ := ne
  apply gaps_of_cover h ⟨i,Or.inl hi⟩ missing
  · rintro j (v|⟨a,rfl⟩)
    · exact (p j v).2
    refine ⟨a,?_⟩
    ext y
    constructor
    · rintro ⟨⟨z,rfl⟩,_,b⟩
      exact mem_singleton_iff.mpr (le_antisymm b (h.monotone bot_le))
    rintro r
    obtain rfl := mem_singleton_iff.mp r
    exact ⟨mem_range_self _,bot_le,le_refl _⟩
  · intro y v
    rcases lt_trichotomy y (f ⊥) with a|a|a
    · exact ⟨(⊥,f ⊥,f ⊥),Or.inr ⟨bot_lt_of_lt a,rfl⟩,bot_le,a.le⟩
    · exact (v ⟨⊥,a.symm⟩).elim
    obtain ⟨j,b,k⟩ := q _ a v
    exact ⟨j,Or.inl b,k⟩
  rintro j (v|⟨_,rfl⟩) k (w|⟨_,rfl⟩) e
  · exact u j v k w e
  · exact ((p _ v).1.ne' e).elim
  · exact ((p _ w).1.ne e).elim
  rfl

noncomputable def third : U := ⟨1 / 3, by norm_num, by norm_num⟩
noncomputable def twoThirds : U := ⟨2 / 3, by norm_num, by norm_num⟩
noncomputable def halfU : U := ⟨1 / 2, by norm_num, by norm_num⟩
noncomputable def quarter : U := ⟨1 / 4, by norm_num, by norm_num⟩

noncomputable def jumpF (x : U) : U :=
  ⟨if x.val ≤ 1 / 2 then 2 * x.val / 3 else (2 * x.val + 1) / 3,by
    have l := x.property.1
    have r := x.property.2
    split_ifs <;> constructor <;> linarith⟩

theorem jumpF_strict : StrictMono jumpF := by
  intro x y p
  change x.val < y.val at p
  change (jumpF x).val < (jumpF y).val
  unfold jumpF
  simp only
  split_ifs <;> linarith

theorem jumpF_bot : jumpF ⊥ = ⊥ := by
  apply Subtype.ext
  change (if (0:ℝ) ≤ 1/2 then 2*0/3 else (2*0+1)/3) = 0
  norm_num

theorem jumpF_range (x : U) : x ∈ range jumpF ↔ x ≤ third ∨ twoThirds < x := by
  change _ ↔ x.val ≤ 1/3 ∨ 2/3 < x.val
  constructor
  · rintro ⟨t,rfl⟩
    unfold jumpF
    simp only
    split_ifs <;> [left;right] <;> linarith
  rintro (l|r)
  · refine ⟨⟨3*x.val/2,by constructor <;> linarith [x.property.1]⟩,?_⟩
    apply Subtype.ext
    unfold jumpF
    simp only
    split_ifs <;> linarith
  refine ⟨⟨(3*x.val-1)/2,by constructor <;> linarith [x.property.2]⟩,?_⟩
  apply Subtype.ext
  unfold jumpF
  simp only
  split_ifs <;> linarith

theorem jump_gap : range jumpF ∩ Icc third twoThirds = {third} := by
  ext x
  rw [mem_inter_iff,jumpF_range,mem_Icc,mem_singleton_iff]
  have : third < twoThirds := by change (1:ℝ)/3 < 2/3; norm_num
  grind

theorem jump_table {x y : U} (p : x ∈ range jumpF) (q : y ∈ range jumpF) :
    (onRange plusU jumpF x y).val =
      if x.val ≤ 1/3 ∧ y.val ≤ 1/3 then min (1/3) (x.val + y.val) else min 1 (x.val + y.val) := by
  have r : x.val ≤ 1/3 ∨ 2/3 < x.val := (jumpF_range _).mp p
  have t : y.val ≤ 1/3 ∨ 2/3 < y.val := (jumpF_range _).mp q
  have k := x.property.1
  have l := y.property.1
  unfold onRange
  by_cases e : plusU x y ∈ range jumpF
  · rw [ret_mem jumpF_strict e,add_val]
    have w : (plusU x y).val ≤ 1/3 ∨ 2/3 < (plusU x y).val := (jumpF_range _).mp e
    rw [add_val] at w
    grind
  rw [jumpF_range] at e
  change ¬ ((plusU x y).val ≤ 1/3 ∨ 2/3 < (plusU x y).val) at e
  rw [add_val] at e
  have v : plusU x y ∈ Icc third twoThirds := by
    change 1/3 ≤ (plusU x y).val ∧ (plusU x y).val ≤ 2/3
    rw [add_val]
    grind
  rw [ret_single jumpF_strict jump_gap v]
  change (1:ℝ)/3 = _
  grind

theorem jump_semi : Semi (onRange plusU jumpF) (range jumpF) := by
  have a (x y : U) : onRange plusU jumpF x y ∈ range jumpF := ⟨_,rfl⟩
  refine ⟨fun x _ y _ => a x y,?_⟩
  intro x hx y hy z hz
  have r : x.val ≤ 1/3 ∨ 2/3 < x.val := (jumpF_range _).mp hx
  have t : y.val ≤ 1/3 ∨ 2/3 < y.val := (jumpF_range _).mp hy
  have u : z.val ≤ 1/3 ∨ 2/3 < z.val := (jumpF_range _).mp hz
  have l := x.property.1
  have m := y.property.1
  have n := z.property.1
  apply Subtype.ext
  rw [jump_table (a x y) hz,jump_table hx (a y z),jump_table hx hy,jump_table hy hz]
  clear a hx hy hz
  have reduce (a b v w : ℝ) (h : a ≤ b + w) :
      min a (min b v + w) = min a (v+w) := by
    rcases le_total b v with h'|h'
    · rw [min_eq_left h',min_eq_left h,min_eq_left (h.trans (add_le_add_left h' _))]
    rw [min_eq_right h']
  split_ifs <;> first
  | (rw [reduce _ _ _ _ (by grind),add_comm x.val (min _ _),reduce _ _ _ _ (by grind)]
     exact congrArg (min _) (show x.val + y.val + z.val = y.val + z.val + x.val by ring))
  | grind

def PlusAcc (M : Set U) (x : U) : Prop :=
  x < ⊤ ∧ ∀ y, x < y → ∃ z ∈ M, x < z ∧ z < y

def MinusAcc (M : Set U) (x : U) : Prop :=
  ⊥ < x ∧ ∀ y, y < x → ∃ z ∈ M, y < z ∧ z < x

def A0 (f : MapU) : Prop := ¬ PlusAcc (range f)ᶜ (origin f)

theorem first_full {f : MapU} (h : StrictMono f) {a b : U} (p : f ⊥ = a)
    (l : a < b) (m : Ioc a b ⊆ range f) : origin f = a ∧ A0 f := by
  have q : origin f = a := by
    refine le_antisymm ?_ (p.ge.trans (le_high h _))
    by_contra! k
    obtain ⟨z,i,j⟩ := exists_between (lt_min l k)
    obtain ⟨x,rfl⟩ := m ⟨i,(lt_min_iff.mp j).1.le⟩
    have u := h.lt_iff_lt.mp (p.trans_lt i)
    exact (origin_lt h u).not_ge (lt_min_iff.mp j).2.le
  refine ⟨q,?_⟩
  unfold A0
  rw [q]
  intro t
  obtain ⟨x,k,i,j⟩ := t.2 b l
  exact k (m ⟨i,j.le⟩)

theorem full_interval {f : MapU} (h : StrictMono f) (p : A0 f) :
    ∃ b ∈ Ioo (origin f) ⊤, Ioc (origin f) b ⊆ range f := by
  have lt : origin f < ⊤ := lt_top_of_lt (origin_lt h bot_lt_top)
  unfold A0 PlusAcc at p
  rw [and_iff_right lt] at p
  push Not at p
  obtain ⟨y,l,v⟩ := p
  obtain ⟨b,u,w⟩ := exists_between l
  refine ⟨b,⟨u,lt_top_of_lt w⟩,?_⟩
  intro z q
  by_contra n
  exact (v z n q.1).not_gt (q.2.trans_lt w)

theorem two_gaps {f : MapU} {a p q : U} (h : StrictMono f) (k : f ⊥ = a)
    (l : a < p) (r : p < q) (e : ∀ x, x ∈ range f ↔ x ∈ Icc a p ∨ q < x) :
    Associated (range f) (adjStart a {(p,p,q)}) := by
  have w : q ∉ range f := by
    rw [e]
    exact fun z => z.elim (fun v => r.not_ge v.2) (lt_irrefl _)
  rw [← k]
  apply gaps_start h (singleton_nonempty _) ⟨q,w⟩
  · intro i v
    obtain rfl := mem_singleton_iff.mp v
    refine ⟨k.trans_lt l,r,?_⟩
    ext x
    change x ∈ range f ∧ (p ≤ x ∧ x ≤ q) ↔ x = p
    rw [e,mem_Icc]
    grind
  · intro y v n
    rw [e] at n
    refine ⟨(p,p,q),mem_singleton _,?_,le_of_not_gt fun t => n (Or.inr t)⟩
    exact le_of_not_gt fun t => n (Or.inl ⟨k.ge.trans v.le,t.le⟩)
  intro i v j u _
  exact (mem_singleton_iff.mp v).trans (mem_singleton_iff.mp u).symm

theorem lin_range_iff {a b : U} (l : a < b) (g : MapU) (x : U) :
    linU a b x ∈ range (linU a b ∘ g) ↔ x ∈ range g := by
  constructor
  · rintro ⟨y,p⟩
    exact ⟨y,(lin_lt l).injective p⟩
  rintro ⟨y,rfl⟩
  exact ⟨y,rfl⟩

noncomputable def jumpLift (a : U) := linU a ⊤ ∘ jumpF
noncomputable def jumpS (a : U) := paste a ⊤ plusU
noncomputable def jumpG (a : U) :=
  adjStart a {(linU a ⊤ third,linU a ⊤ third,linU a ⊤ twoThirds)}

theorem third_pos : (⊥:U) < third := by change (0:ℝ) < 1/3; norm_num
theorem third_lt : third < twoThirds := by change (1:ℝ)/3 < 2/3; norm_num
theorem twothirds_lt : twoThirds < (⊤:U) := by change (2:ℝ)/3 < 1; norm_num
theorem half_pos : (⊥:U) < halfU := by change (0:ℝ) < 1/2; norm_num
theorem half_lt : halfU < (⊤:U) := by change (1:ℝ)/2 < 1; norm_num

theorem jump_start {a : U} (l : a < ⊤) : a < linU a ⊤ third :=
  (lin_bot _ _).symm.trans_lt (lin_lt l third_pos)

theorem jump_bot (a : U) : jumpLift a ⊥ = a := by
  unfold jumpLift
  rw [Function.comp_apply,jumpF_bot,lin_bot]

theorem jump_range {a : U} (l : a < ⊤) (x : U) : x ∈ range (jumpLift a) ↔
    x ∈ Icc a (linU a ⊤ third) ∨ linU a ⊤ twoThirds < x := by
  rcases lt_or_ge x a with p|p
  · constructor
    · rintro ⟨z,rfl⟩
      exact (p.not_ge (lin_mem l _).1).elim
    rintro (v|v)
    · exact (p.not_ge v.1).elim
    exact (p.not_ge ((lin_mem l _).1.trans v.le)).elim
  obtain ⟨z,rfl⟩ := lin_range (show x ∈ Icc a ⊤ from ⟨p,le_top⟩)
  unfold jumpLift
  rw [lin_range_iff l,jumpF_range,mem_Icc,(lin_lt l).lt_iff_lt,(lin_lt l).le_iff_le]
  simp only [p,true_and]

theorem jump_associated {a : U} (l : a < ⊤) : Associated (range (jumpLift a)) (jumpG a) :=
  two_gaps ((lin_lt l).comp jumpF_strict) (jump_bot _) (jump_start l) (lin_lt l third_lt)
    (jump_range l)

theorem jump_origin {a : U} (l : a < ⊤) : origin (jumpLift a) = a ∧ A0 (jumpLift a) :=
  first_full ((lin_lt l).comp jumpF_strict) (jump_bot _) (jump_start l) fun x v =>
    (jump_range l x).mpr (Or.inl ⟨v.1.le,v.2⟩)

theorem jump_bcon {a : U} (l : a < ⊤) : BConorm (generated (jumpS a) (jumpLift a)) := by
  have p := first_full jumpF_strict jumpF_bot third_pos
    (fun x v => (jumpF_range x).mpr (Or.inl v.2))
  unfold jumpS jumpLift
  rw [lift_gen l plus_model.s,bconorm_iff plus_model.s plus_model.c jumpF_strict]
  refine ⟨?_,jump_semi⟩
  unfold IdOrigin
  rw [p.1,plus_model.lid]

theorem jump_d1 {a : U} (l : a < ⊤) : ¬ D1 (jumpS a) (jumpLift a) (jumpG a) := by
  intro v
  obtain ⟨x,k,r⟩ := exists_between twothirds_lt
  have q := lin_lt l
  have m : linU a ⊤ x ∈ range (jumpLift a) \ {⊤} :=
    ⟨(jump_range l _).mpr (Or.inr (q k)),notMem_singleton_iff.mpr ((q r).trans_eq (lin_top _ _)).ne⟩
  have n : linU a ⊤ third ∈ middle (jumpG a) \ {jumpLift a ⊥} := by
    refine ⟨⟨(_,_,_),Or.inl (mem_singleton _),rfl⟩,?_⟩
    rw [jump_bot]
    exact notMem_singleton_iff.mpr (jump_start l).ne'
  have e : plusU x third = ⊤ := by
    apply Subtype.ext
    change min 1 (x.val + 1/3) = 1
    change 2/3 < x.val at k
    exact min_eq_left (by linarith)
  have z := v _ m _ n
  unfold jumpS at z
  rw [paste_scale l plus_model.s,e,lin_top] at z
  apply z
  refine ⟨(jump_range l _).mpr (Or.inr ((q twothirds_lt).trans_eq (lin_top _ _))),?_⟩
  rintro ⟨i,(d|⟨_,rfl⟩),w⟩
  · obtain rfl := mem_singleton_iff.mp d
    exact ((q (third_lt.trans twothirds_lt)).trans_eq (lin_top _ _)).ne w
  exact l.ne w

def claim_3 : Prop :=
  ∀ (S : Op) (f : MapU) (G : GroupU), Associated (range f) G →
    Conorm S → Cont S → StrictMono f → IdOrigin S f → Single S f →
      Semi (onRange S f) (range f) → Dall S f G

theorem refute_claim_3 : ¬ claim_3 := by
  intro v
  have l : (⊥:U) < ⊤ := bot_lt_top
  have p := paste_component l plus_model
  have h : StrictMono (jumpLift ⊥) := (lin_lt l).comp jumpF_strict
  have u := (bconorm_iff p.s p.c h).mp (jump_bcon l)
  exact jump_d1 l (v _ _ _ (jump_associated l) p.s p.c h u.1
    (lift_single l plus_model jumpF_strict) u.2).2.1

def claim_4 : Prop :=
  ∀ (S : Op) (f : MapU) (G : GroupU), Associated (range f) G →
    Conorm S → Cont S → StrictMono f → Single S f →
      BConorm (generated S f) → IdOrigin S f ∧ Dall S f G

theorem refute_claim_4 : ¬ claim_4 := by
  intro v
  have p := paste_component half_lt plus_model
  have h : StrictMono (jumpLift halfU) := (lin_lt half_lt).comp jumpF_strict
  exact jump_d1 half_lt (v _ _ _ (jump_associated half_lt) p.s p.c h
    (lift_single half_lt plus_model jumpF_strict) (jump_bcon half_lt)).2.2.1

structure Rows where
  len : ℕ
  a : ℕ → U
  b : ℕ → U
  c : ℕ → U

def Rows.live (R : Rows) (i : ℕ) : Prop := R.len = 0 ∨ i < R.len

def Rows.cell (R : Rows) (i : ℕ) := Ioo (R.a i) (R.b i) ∪ {R.c i}

def Rows.tips (R : Rows) := {u | ∃ i, R.live i ∧ u = R.c i}

structure Layout (f : MapU) (R : Rows) : Prop where
  start : R.a 0 = origin f
  valid : ∀ i, R.live i → R.a i < R.b i ∧ R.b i ≤ R.c i
  sep : ∀ i, R.live (i+1) → R.b i < R.a (i+1) ∧ R.c i ≤ R.a (i+1)
  padding : ∀ i, ¬ R.live i → R.a i = ⊥ ∧ R.b i = ⊥ ∧ R.c i = ⊥
  cover : ∀ x, x ∈ range f ↔ x = f ⊥ ∨ (∃ i, R.live i ∧ x ∈ R.cell i) ∨
    (R.len = 0 ∧ x = f ⊤)

structure Form (f : MapU) (R : Rows) : Prop extends Layout f R where
  finite : 2 ≤ R.len → R.b (R.len - 1) < ⊤
  infinite : R.len = 0 → Tendsto R.c atTop (𝓝 ⊤)
  end_one : R.len = 0 → f ⊤ = ⊤

def D6 (f : MapU) := ∃! R, Form f R

def D7 (S : Op) (R : Rows) : Prop :=
  ∀ i, R.live i → ∀ j, R.live j → ∀ k, R.live k →
    (R.a k ≤ S (R.a i) (R.a j) ∧
      R.b k ≤ min (S (R.a i) (R.b j)) (S (R.a j) (R.b i))) ∨
      S (R.c i) (R.c j) ≤ R.a k

def D8 (S : Op) (f : MapU) (R : Rows) := Semi (onRange S f) (insert (f ⊥) R.tips)
def D8p (S : Op) (f : MapU) (R : Rows) := Semi (onRange S f) R.tips

def Dend (S : Op) (f : MapU) (R : Rows) : Prop :=
  if ⊥ < origin f then D8 S f R else D8p S f R

def D678 (S : Op) (f : MapU) : Prop :=
  D6 f ∧ ∃ R, Form f R ∧ D7 S R ∧ Dend S f R

def Basic (S : Op) (f : MapU) : Prop :=
  Conorm S ∧ Cont S ∧ StrictMono f ∧ IdOrigin S f ∧ A0 f ∧ Single S f

theorem Rows.zero (R : Rows) : R.live 0 :=
  (Nat.eq_zero_or_pos R.len).imp_right id

theorem Rows.earlier {R : Rows} {i j : ℕ} (h : R.live j) (l : i ≤ j) : R.live i :=
  h.imp_right fun p => l.trans_lt p

theorem Layout.asc {R : Rows} {f : MapU} (d : Layout f R) {i j : ℕ}
    (p : R.live j) (l : i < j) : R.b i < R.a j ∧ R.c i ≤ R.a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with r|r
    · subst i
      exact d.sep _ p
    have u := Rows.earlier p (Nat.le_succ j)
    have w := ih u r
    have t := (d.valid _ u).1.trans (d.sep _ p).1
    exact ⟨w.1.trans t,w.2.trans t.le⟩

theorem Layout.ord {R : Rows} {f : MapU} (d : Layout f R) {i j : ℕ}
    (p : R.live j) (l : i < j) : R.a i < R.a j ∧ R.b i < R.b j ∧ R.c i < R.c j := by
  have a := d.asc p l
  have b := d.valid _ p
  exact ⟨(d.valid _ (Rows.earlier p l.le)).1.trans a.1,
    a.1.trans b.1,a.2.trans_lt (b.1.trans_le b.2)⟩

theorem Layout.base {R : Rows} {f : MapU} (d : Layout f R) {i : ℕ}
    (p : R.live i) : origin f ≤ R.a i := by
  rw [← d.start]
  rcases Nat.eq_zero_or_pos i with r|r
  · rw [r]
  exact (d.ord p r).1.le

theorem Layout.incl {R : Rows} {f : MapU} (d : Layout f R) {i : ℕ}
    (p : R.live i) {x : U} (h : x ∈ R.cell i) : x ∈ range f :=
  (d.cover _).mpr (Or.inr (Or.inl ⟨_,p,h⟩))

theorem Layout.tip {R : Rows} {f : MapU} (d : Layout f R) {i : ℕ}
    (p : R.live i) : R.c i ∈ range f := d.incl p (Or.inr (mem_singleton _))

theorem Layout.bounds {R : Rows} {f : MapU} (d : Layout f R) {i : ℕ}
    (p : R.live i) {x : U} (h : x ∈ R.cell i) : R.a i < x ∧ x ≤ R.c i := by
  have a := d.valid _ p
  rcases h with q|q
  · exact ⟨q.1,q.2.le.trans a.2⟩
  obtain rfl := mem_singleton_iff.mp q
  exact ⟨a.1.trans_le a.2,le_rfl⟩

theorem Layout.top_of_last {R : Rows} {f : MapU} (d : Layout f R) (h : StrictMono f)
    {i : ℕ} (p : R.live i) (n : ¬ R.live (i+1)) : R.c i = f ⊤ := by
  obtain ⟨x,e⟩ := d.tip p
  refine le_antisymm (e.ge.trans (h.monotone le_top)) ?_
  rcases (d.cover _).mp (mem_range_self (⊤:U)) with v|⟨j,q,t⟩|⟨g,_⟩
  · exact v.le.trans ((le_high h ⊥).trans ((d.base p).trans
      ((d.valid _ p).1.le.trans (d.valid _ p).2)))
  · rcases lt_trichotomy j i with l|l|l
    · exact (d.bounds q t).2.trans (d.ord p l).2.2.le
    · subst j
      exact (d.bounds q t).2
    exact (n (Rows.earlier q l)).elim
  exact (n (Or.inl g)).elim

theorem Layout.window {R : Rows} {f : MapU} (d : Layout f R) (h : StrictMono f)
    {i : ℕ} (p : R.live (i+1)) : range f ∩ Icc (R.b i) (R.a (i+1)) = {R.c i} := by
  have q := Rows.earlier p (Nat.le_succ i)
  have a := d.valid _ q
  ext x
  constructor
  · rintro ⟨v,l,r⟩
    rcases (d.cover x).mp v with u|⟨j,m,w⟩|⟨_,u⟩
    · exact (a.1.not_ge (l.trans (u.le.trans ((le_high h ⊥).trans (d.base q))))).elim
    · rcases lt_trichotomy j i with k|k|k
      · exact (a.1.not_ge (l.trans ((d.bounds m w).2.trans (d.asc q k).2))).elim
      · subst j
        exact w.elim (fun t => (t.2.not_ge l).elim) id
      have o := (d.bounds m w).1
      rcases Nat.eq_or_lt_of_le k with z|z
      · subst j
        exact (o.not_ge r).elim
      exact (((d.ord m z).1.trans o).not_ge r).elim
    obtain ⟨t,e⟩ := d.tip p
    have y := (d.valid _ p).2.trans (e.ge.trans (h.monotone le_top))
    exact ((d.valid _ p).1.not_ge (y.trans (u.ge.trans r))).elim
  intro k
  obtain rfl := mem_singleton_iff.mp k
  exact ⟨d.tip q,a.2,(d.sep _ p).2⟩

theorem Layout.last_window {R : Rows} {f : MapU} (d : Layout f R) (h : StrictMono f)
    {i : ℕ} (p : R.live i) (n : ¬ R.live (i+1)) :
    range f ∩ Icc (R.b i) ⊤ = {R.c i} := by
  have a := d.valid _ p
  ext x
  constructor
  · rintro ⟨v,l,_⟩
    rcases (d.cover x).mp v with u|⟨j,m,w⟩|⟨g,_⟩
    · exact (a.1.not_ge (l.trans (u.le.trans ((le_high h ⊥).trans (d.base p))))).elim
    · rcases lt_trichotomy j i with k|k|k
      · exact (a.1.not_ge (l.trans ((d.bounds m w).2.trans (d.asc p k).2))).elim
      · subst j
        exact w.elim (fun t => (t.2.not_ge l).elim) id
      exact (n (Rows.earlier m k)).elim
    exact (n (Or.inl g)).elim
  intro k
  obtain rfl := mem_singleton_iff.mp k
  exact ⟨d.tip p,a.2,le_top⟩

theorem two_free {M : Set U} {q a b c : U} (t : Ioi q ⊆ M)
    (v : M ∩ Icc a b = {c}) (l : a < b) (r : q < b) : False := by
  obtain ⟨z,w,k⟩ := exists_between (max_lt r l)
  have e : z ∈ M ∩ Icc a b := ⟨t ((max_lt_iff.mp w).1), (max_lt_iff.mp w).2.le,k.le⟩
  have d : b ∈ M ∩ Icc a b := ⟨t r,l.le,le_rfl⟩
  rw [v] at e d
  exact k.ne ((mem_singleton_iff.mp e).trans (mem_singleton_iff.mp d).symm)

theorem tail_excluded {f : MapU} (h : StrictMono f) {q : U} (l : origin f < q)
    (r : q < ⊤) (t : Ioi q ⊆ range f) (n : q ∉ range f) {R : Rows} (d : Form f R) : False := by
  rcases Nat.eq_zero_or_pos R.len with u|u
  · obtain ⟨i,p⟩ := ((d.infinite u).eventually (lt_mem_nhds r)).exists
    have v : R.live (i+1) := Or.inl u
    exact two_free t (d.window h v) (d.sep _ v).1 (lt_of_lt_of_le p (d.sep _ v).2)
  have p : R.live (R.len-1) := Or.inr (by omega)
  have w : ¬ R.live ((R.len-1)+1) := by unfold Rows.live;omega
  have a : R.b (R.len - 1) = ⊤ := top_unique
    (le_of_not_gt fun j => two_free t (d.last_window h p w) j r)
  have z : R.len = 1 := by
    by_contra j
    exact (d.finite (by omega)).ne a
  rw [z] at a
  exact n (d.incl R.zero (Or.inl ⟨d.start.trans_lt l,r.trans_eq a.symm⟩))

theorem jump_no_rows {a : U} (l : a < ⊤) {R : Rows} (d : Form (jumpLift a) R) : False := by
  have q := lin_lt l
  have p := q third_lt
  apply tail_excluded (q.comp jumpF_strict)
    ((jump_origin l).1.trans_lt ((jump_start l).trans p))
    ((q twothirds_lt).trans_eq (lin_top _ _)) _ _ d
  · exact fun x v => (jump_range l x).mpr (Or.inr v)
  rw [show linU a ⊤ ∘ jumpF = jumpLift a from rfl,jump_range l]
  exact fun r => r.elim (fun k => p.not_ge k.2) (lt_irrefl _)

theorem jump_basic {a : U} (l : a < ⊤) : Basic (jumpS a) (jumpLift a) := by
  have p := paste_component l plus_model
  refine ⟨p.s,p.c,(lin_lt l).comp jumpF_strict,?_,(jump_origin l).2,
    lift_single l plus_model jumpF_strict⟩
  unfold IdOrigin
  rw [(jump_origin l).1]
  exact p.lid

theorem jump_complete {a : U} (l : a < ⊤) :
    Basic (jumpS a) (jumpLift a) ∧ Semi (onRange (jumpS a) (jumpLift a)) (range (jumpLift a)) ∧
      BConorm (generated (jumpS a) (jumpLift a)) ∧ ¬ D678 (jumpS a) (jumpLift a) := by
  have p := jump_basic l
  have w := jump_bcon l
  refine ⟨p,((bconorm_iff p.1 p.2.1 p.2.2.1).mp w).2,w,?_⟩
  rintro ⟨⟨_,d,_⟩,_⟩
  exact jump_no_rows l d

noncomputable def dy (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem dy_pos (n : ℕ) : 0 < dy n := pow_pos (by norm_num) _

theorem dy_succ (n : ℕ) : dy (n+1) = dy n / 2 := by
  unfold dy
  rw [pow_succ]
  ring

theorem dy_anti : StrictAnti dy := strictAnti_nat_of_succ_lt fun n => by
  rw [dy_succ]
  linarith [dy_pos n]

theorem dy_le (n : ℕ) : dy n ≤ 1 := by
  simpa [dy] using dy_anti.antitone (Nat.zero_le n)

noncomputable def pt (n : ℕ) (t : U) : U :=
  ⟨1 - dy n * t.val,sub_nonneg.mpr (by
    simpa using mul_le_mul (dy_le n) t.property.2 t.property.1 zero_le_one),
    sub_le_self _ (mul_nonneg (dy_pos _).le t.property.1)⟩

theorem pt_val (n : ℕ) (t : U) : (pt n t).val = 1 - dy n * t.val := rfl

theorem pt_anti (n : ℕ) : StrictAnti (pt n) := by
  intro x y h
  change x.val < y.val at h
  change 1 - dy n * y.val < 1 - dy n * x.val
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h (dy_pos _)) _

theorem pt_mono {n m : ℕ} (l : n ≤ m) (t : U) : pt n t ≤ pt m t :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (dy_anti.antitone l) t.property.1) (1:ℝ)

theorem pt_next (n : ℕ) : pt n halfU = pt (n+1) ⊤ := by
  apply Subtype.ext
  change 1 - dy n * (1/2) = 1 - dy (n+1) * 1
  rw [dy_succ]
  ring

theorem pt_bot : pt 0 ⊤ = ⊥ := by
  apply Subtype.ext
  change 1 - dy 0 * 1 = 0
  simp [dy]

theorem pt_lt_top {t : U} (l : ⊥ < t) (n : ℕ) : pt n t < ⊤ := by
  change 1 - dy n * t.val < 1
  exact sub_lt_self _ (mul_pos (dy_pos _) l)

theorem pt_step {i j : ℕ} (p : i < j) {t : U} (h : halfU ≤ t) :
    pt i t ≤ pt j ⊤ :=
  ((pt_anti i).antitone h).trans ((pt_next _).le.trans (pt_mono p _))

def Digit (i : ℕ) (t : U) := halfU ≤ t ∧ (t = ⊤ → i = 0)

theorem digit_lt {i j : ℕ} {t u : U} (p : i < j) (l : Digit i t) (r : Digit j u) :
    pt i t < pt j u :=
  (pt_step p l.1).trans_lt (pt_anti _ (lt_of_le_of_ne le_top
    (fun e => Nat.ne_of_gt (Nat.zero_lt_of_lt p) (r.2 e))))

theorem digit_order {i j : ℕ} {t u : U} (l : Digit i t) (r : Digit j u) :
    pt i t < pt j u ↔ i < j ∨ i = j ∧ u < t := by
  constructor
  · intro h
    rcases lt_trichotomy i j with p|p|p
    · exact Or.inl p
    · subst j
      exact Or.inr ⟨rfl,(pt_anti i).lt_iff_gt.mp h⟩
    exact (h.not_ge (digit_lt p r l).le).elim
  rintro (p|⟨rfl,p⟩)
  · exact digit_lt p l r
  exact pt_anti _ p

theorem pt_rep {x : U} (l : x < ⊤) : ∃ n t, Digit n t ∧ pt n t = x := by
  change x.val < 1 at l
  obtain ⟨n,p,q⟩ := exists_nat_pow_near_of_lt_one (sub_pos.mpr l)
    (sub_le_self 1 x.property.1) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  change dy (n+1) < 1 - x.val at p
  change 1 - x.val ≤ dy n at q
  rw [dy_succ] at p
  let t : U := ⟨(1 - x.val) / dy n,div_nonneg (sub_nonneg.mpr l.le) (dy_pos n).le,
    (div_le_one (dy_pos n)).mpr q⟩
  have a : halfU < t := by
    change (1:ℝ)/2 < (1 - x.val) / dy n
    rw [lt_div_iff₀ (dy_pos n)]
    linarith
  have e : pt n t = x := by
    apply Subtype.ext
    change 1 - dy n * ((1 - x.val) / dy n) = x.val
    rw [mul_div_cancel₀ _ (dy_pos n).ne']
    ring
  by_cases w : t = ⊤ ∧ n ≠ 0
  · obtain ⟨r,v⟩ := w
    rw [r] at e
    cases n with
    | zero => exact (v rfl).elim
    | succ n => exact ⟨n,halfU,⟨le_rfl,fun y => (half_lt.ne y).elim⟩,(pt_next n).trans e⟩
  exact ⟨n,t,⟨a.le,fun r => by_contra fun g => w ⟨r,g⟩⟩,e⟩

theorem digit_double {i : ℕ} {t : U} (p : Digit i t) : Digit (2*i) t :=
  ⟨p.1,fun e => by rw [p.2 e,mul_zero]⟩

theorem digit_unique {i j : ℕ} {t u : U} (l : Digit i t) (r : Digit j u)
    (e : pt i t = pt j u) : i = j ∧ t = u := by
  rcases lt_trichotomy i j with p|p|p
  · exact ((digit_lt p l r).ne e).elim
  · subst j
    exact ⟨rfl,(pt_anti _).injective e⟩
  exact ((digit_lt p r l).ne' e).elim

def GeoGraph (x y : U) : Prop := (x = ⊤ ∧ y = ⊤) ∨
  ∃ n t, Digit n t ∧ x = pt n t ∧ y = pt (2*n) t

theorem geo_exists (x : U) : ∃ y, GeoGraph x y := by
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with v|v
  · exact ⟨⊤,Or.inl ⟨v,rfl⟩⟩
  obtain ⟨n,t,h,rfl⟩ := pt_rep v
  exact ⟨_,Or.inr ⟨n,t,h,rfl,rfl⟩⟩

noncomputable def geo (x : U) := (geo_exists x).choose

theorem geo_eval {n : ℕ} {t : U} (p : Digit n t) : geo (pt n t) = pt (2*n) t := by
  rcases (geo_exists (pt n t)).choose_spec with ⟨q,_⟩|⟨i,u,v,r,e⟩
  · exact ((pt_lt_top (half_pos.trans_le p.1) _).ne q).elim
  obtain ⟨rfl,rfl⟩ := digit_unique p v r
  exact e

theorem geo_top : geo ⊤ = ⊤ := by
  rcases (geo_exists ⊤).choose_spec with ⟨_,q⟩|⟨i,u,v,r,_⟩
  · exact q
  exact ((pt_lt_top (half_pos.trans_le v.1) _).ne' r).elim

theorem geo_bot : geo ⊥ = ⊥ := by
  have e := geo_eval (show Digit 0 ⊤ from ⟨le_top,fun _ => rfl⟩)
  rw [mul_zero,pt_bot] at e
  exact e

theorem geo_strict : StrictMono geo := by
  intro x y p
  obtain ⟨i,t,l,rfl⟩ := pt_rep (lt_top_of_lt p)
  rw [geo_eval l]
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with r|r
  · rw [r,geo_top]
    exact pt_lt_top (half_pos.trans_le l.1) _
  obtain ⟨j,u,w,rfl⟩ := pt_rep r
  rw [geo_eval w,digit_order (digit_double l) (digit_double w)]
  exact ((digit_order l w).mp p).imp (fun v => by omega) fun v =>
    ⟨congrArg (2 * ·) v.1,v.2⟩

noncomputable def edge (i : ℕ) := pt (2*i) halfU
noncomputable def roof (i : ℕ) := pt (2*(i+1)) ⊤

theorem digit_half (n : ℕ) : Digit n halfU :=
  ⟨le_rfl, fun h => (half_lt.ne h).elim⟩

theorem geo_range (x : U) :
    x ∈ range geo ↔ x = ⊤ ∨ ∃ n t, Digit n t ∧ x = pt (2*n) t := by
  constructor
  · rintro ⟨x,rfl⟩
    rcases (geo_exists x).choose_spec with ⟨_,p⟩|⟨n,t,k,_,p⟩
    · exact Or.inl p
    exact Or.inr ⟨n,t,k,p⟩
  rintro (rfl|⟨n,t,k,rfl⟩)
  · exact ⟨_,geo_top⟩
  exact ⟨_,geo_eval k⟩

theorem edge_mem (i : ℕ) : edge i ∈ range geo := ⟨_,geo_eval (digit_half i)⟩

theorem edge_pos (i : ℕ) : ⊥ < edge i := by
  rw [← pt_bot]
  exact (pt_anti _ half_lt).trans_le (pt_mono (Nat.zero_le (2*i)) _)

theorem roof_top (i : ℕ) : roof i < ⊤ := pt_lt_top bot_lt_top _

theorem edge_roof (i : ℕ) : edge i < roof i := by
  unfold edge roof
  rw [pt_next]
  change 1 - dy (2*i+1)*1 < 1 - dy (2*(i+1))*1
  linarith [dy_anti (show 2*i+1 < 2*(i+1) by omega)]

theorem geo_gap (i : ℕ) : range geo ∩ Icc (edge i) (roof i) = {edge i} := by
  ext x
  constructor
  · rintro ⟨v,l,r⟩
    rcases (geo_range _).mp v with e|⟨n,t,k,rfl⟩
    · exact ((roof_top i).not_ge (e.ge.trans r)).elim
    rcases le_or_gt n i with p|p
    · exact mem_singleton_iff.mpr (le_antisymm
        (((pt_anti _).antitone k.1).trans (pt_mono (by omega) _)) l)
    have h : t < ⊤ := lt_of_le_of_ne le_top fun e => (Nat.ne_of_gt (Nat.zero_lt_of_lt p)) (k.2 e)
    exact ((lt_of_le_of_lt (pt_mono (show 2*(i+1) ≤ 2*n by omega) ⊤)
      (pt_anti _ h)).not_ge r).elim
  rintro k
  obtain rfl := mem_singleton_iff.mp k
  exact ⟨edge_mem i,le_rfl,(edge_roof _).le⟩

theorem roof_out (i : ℕ) : roof i ∉ range geo := by
  intro p
  have q : roof i ∈ range geo ∩ Icc (edge i) (roof i) := ⟨p,(edge_roof i).le,le_rfl⟩
  rw [geo_gap] at q
  exact (edge_roof i).ne' q

theorem geo_cover {x : U} (v : x ∉ range geo) : ∃ i, x ∈ Icc (edge i) (roof i) := by
  have p := lt_of_le_of_ne (le_top : x ≤ ⊤) fun e => v ⟨⊤,geo_top.trans e.symm⟩
  obtain ⟨n,t,k,rfl⟩ := pt_rep p
  rcases Nat.mod_two_eq_zero_or_one n with z|z
  · have w : Digit (n/2) t := ⟨k.1,fun e => by rw [k.2 e]⟩
    exact (v ((geo_range _).mpr (Or.inr ⟨n/2,t,w,by rw [show 2 * (n/2) = n by omega]⟩))).elim
  refine ⟨n/2,?_,?_⟩
  · unfold edge
    rw [pt_next,show 2 * (n/2)+1 = n by omega]
    exact (pt_anti _).antitone le_top
  exact pt_step (show n < 2*(n/2+1) by omega) k.1

theorem geo_first : Ioc (⊥:U) (edge 0) ⊆ range geo := by
  intro x p
  by_contra v
  obtain ⟨i,l,_⟩ := geo_cover v
  have q : edge 0 ≤ edge i := pt_mono (by omega) _
  exact v ((le_antisymm p.2 (q.trans l)).symm ▸ edge_mem 0)

theorem pt_add (i j : ℕ) (t u : U) : probU (pt i t) (pt j u) = pt (i+j) (t*u) := by
  apply Subtype.ext
  rw [prob_val,pt_val,pt_val,pt_val]
  change _ = 1 - dy (i+j) * (t.val * u.val)
  unfold dy
  rw [pow_add]
  ring

theorem pt_under (n : ℕ) {t : U} (l : (1:ℝ)/4 ≤ t.val) :
    pt (2*n) t ≤ roof n := by
  change 1 - dy (2*n) * t.val ≤ 1 - dy (2*(n+1)) * 1
  rw [show 2*(n+1) = 2*n+1+1 by omega,dy_succ,dy_succ]
  nlinarith [dy_pos (2*n)]

theorem geo_mul_low {t u : U} {i j : ℕ} (p : Digit i t) (q : Digit j u) :
    (1:ℝ)/4 ≤ (t*u).val := by
  have l : (1:ℝ)/2 ≤ t.val := p.1
  have r : (1:ℝ)/2 ≤ u.val := q.1
  change 1/4 ≤ t.val*u.val
  nlinarith

theorem geo_digit {i j : ℕ} {t u : U} (p : Digit i t) (q : Digit j u) :
    Digit (i+j) (max halfU (t*u)) := by
  refine ⟨le_max_left _ _,?_⟩
  intro k
  have a : (⊤:U) ≤ t*u := (le_max_iff.mp k.ge).resolve_left half_lt.not_ge
  rw [p.2 (top_unique (a.trans unitInterval.mul_le_left)),
    q.2 (top_unique (a.trans unitInterval.mul_le_right)),add_zero]

theorem geo_table {i j : ℕ} {t u : U} (p : Digit i t) (q : Digit j u) :
    onRange probU geo (pt (2*i) t) (pt (2*j) u) = pt (2*(i+j)) (max halfU (t*u)) := by
  unfold onRange
  rw [pt_add,← mul_add]
  rcases le_total halfU (t*u) with v|v
  · have w := geo_digit p q
    rw [max_eq_right v] at w ⊢
    exact ret_mem geo_strict ⟨_,geo_eval w⟩
  rw [max_eq_left v]
  exact ret_single geo_strict (geo_gap _) ⟨(pt_anti _).antitone v,pt_under _ (geo_mul_low p q)⟩

theorem geo_assoc (t u v : U) :
    max halfU (max halfU (t*u) * v) = max halfU (t * max halfU (u*v)) := by
  have lem (x y : U) : max halfU (max halfU x * y) = max halfU (x*y) := by
    rcases le_total halfU x with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,max_eq_left unitInterval.mul_le_left,
      max_eq_left (unitInterval.mul_le_left.trans h)]
  rw [lem,mul_comm t (max _ _),lem,mul_assoc, mul_comm t]

theorem geo_semi : Semi (onRange probU geo) (range geo) := by
  have a (x : U) : onRange probU geo ⊤ x = ⊤ := by
    unfold onRange
    rw [prob_model.s.top,ret_mem geo_strict (show ⊤ ∈ range geo from ⟨_,geo_top⟩)]
  have b (x : U) : onRange probU geo x ⊤ = ⊤ := by
    unfold onRange
    rw [prob_model.s.last,ret_mem geo_strict (show ⊤ ∈ range geo from ⟨_,geo_top⟩)]
  refine ⟨fun _ _ _ _ => ⟨_,rfl⟩,?_⟩
  intro x p y q z r
  rcases (geo_range _).mp p with rfl|⟨i,t,l,rfl⟩
  · rw [a,a,a]
  rcases (geo_range _).mp q with rfl|⟨j,u,m,rfl⟩
  · rw [b,a,b]
  rcases (geo_range _).mp r with rfl|⟨k,v,n,rfl⟩
  · rw [b,b,b]
  rw [geo_table l m,geo_table m n,geo_table (geo_digit l m) n,geo_table l (geo_digit m n),
    Nat.add_assoc,geo_assoc]

noncomputable def geoLift (a b : U) := linU a b ∘ geo
noncomputable def geoS (a b : U) := paste a b probU
noncomputable def geoCore (a b : U) : GroupU :=
  {w | w = (b,b,⊤) ∨ ∃ n, w = (linU a b (edge n),linU a b (edge n),linU a b (roof n))}
noncomputable def geoG (a b : U) : GroupU := adjStart a (geoCore a b)

theorem geo_start (a b : U) : geoLift a b ⊥ = a := by
  unfold geoLift
  rw [Function.comp_apply,geo_bot,lin_bot]

theorem geo_end (a b : U) : geoLift a b ⊤ = b := by
  unfold geoLift
  rw [Function.comp_apply,geo_top,lin_top]

theorem geo_member {a b x : U} (_l : a < b) (p : x ∈ range (geoLift a b)) :
    x = b ∨ ∃ n t, Digit n t ∧ x = linU a b (pt (2*n) t) := by
  obtain ⟨y,rfl⟩ := p
  change linU a b (geo y) = b ∨ _
  rcases (geo_range _).mp (mem_range_self y) with k|⟨n,t,h,k⟩
  · exact Or.inl ((congrArg (linU a b) k).trans (lin_top _ _))
  exact Or.inr ⟨n,t,h,congrArg (linU a b) k⟩

theorem geo_origin {a b : U} (l : a < b) : origin (geoLift a b) = a ∧ A0 (geoLift a b) := by
  have p := lin_lt l
  apply first_full (p.comp geo_strict) (geo_start _ _)
    ((lin_bot _ _).symm.trans_lt (p (edge_pos 0)))
  intro x h
  obtain ⟨y,rfl⟩ := lin_range (show x ∈ Icc a b from ⟨h.1.le,h.2.trans (lin_mem l _).2⟩)
  exact (lin_range_iff l _ _).mpr (geo_first
    ⟨p.lt_iff_lt.mp ((lin_bot _ _).trans_lt h.1),p.le_iff_le.mp h.2⟩)

theorem geo_basic {a b : U} (l : a < b) : Basic (geoS a b) (geoLift a b) := by
  have k := paste_component l prob_model
  refine ⟨k.s,k.c,(lin_lt l).comp geo_strict,?_,(geo_origin l).2,
    lift_single l prob_model geo_strict⟩
  unfold IdOrigin
  rw [(geo_origin l).1]
  exact k.lid

theorem geo_bcon {a b : U} (l : a < b) :
    BConorm (generated (geoS a b) (geoLift a b)) := by
  unfold geoS geoLift
  rw [lift_gen l prob_model.s,bconorm_iff prob_model.s prob_model.c geo_strict]
  refine ⟨?_,geo_semi⟩
  unfold IdOrigin
  rw [(first_full geo_strict geo_bot (edge_pos _) geo_first).1,prob_model.lid]

theorem geo_sem {a b : U} (l : a < b) :
    Semi (onRange (geoS a b) (geoLift a b)) (range (geoLift a b)) :=
  ((bconorm_iff (geo_basic l).1 (geo_basic l).2.1 (geo_basic l).2.2.1).mp (geo_bcon l)).2

theorem geo_lift_gap {a b : U} (l : a < b) (n : ℕ) :
    range (geoLift a b) ∩ Icc (linU a b (edge n)) (linU a b (roof n)) = {linU a b (edge n)} := by
  ext x
  constructor
  · rintro ⟨⟨y,rfl⟩,p,q⟩
    have w : geo y ∈ range geo ∩ Icc (edge n) (roof n) :=
      ⟨mem_range_self _,(lin_lt l).le_iff_le.mp p,(lin_lt l).le_iff_le.mp q⟩
    rw [geo_gap] at w
    exact mem_singleton_iff.mpr (congrArg (linU a b) (mem_singleton_iff.mp w))
  intro v
  obtain rfl := mem_singleton_iff.mp v
  exact ⟨(lin_range_iff l _ _).mpr (edge_mem n),le_rfl,((lin_lt l) (edge_roof n)).le⟩

theorem geo_associated {a b : U} (l : a < b) (r : b < ⊤) :
    Associated (range (geoLift a b)) (geoG a b) := by
  have h : StrictMono (geoLift a b) := (lin_lt l).comp geo_strict
  have top : ∀ x ∈ range (geoLift a b), x ≤ b := by
    rintro _ ⟨x,rfl⟩
    exact (lin_mem l _).2
  unfold geoG
  have e := geo_start a b
  have eq : adjStart a (geoCore a b) = adjStart (geoLift a b ⊥) (geoCore a b) :=
    congrArg (fun t => adjStart t (geoCore a b)) e.symm
  rw [eq]
  apply gaps_start h ⟨(b,b,⊤),Or.inl rfl⟩ ⟨⊤,fun p => r.not_ge (top _ p)⟩
  · rintro i (rfl|⟨n,rfl⟩)
    · refine ⟨e.trans_lt l,r,?_⟩
      ext x
      constructor
      · rintro ⟨p,q,_⟩
        exact mem_singleton_iff.mpr (le_antisymm (top _ p) q)
      intro p
      obtain rfl := mem_singleton_iff.mp p
      exact ⟨⟨⊤,geo_end _ _⟩,le_refl _,le_top⟩
    exact ⟨e.trans_lt ((lin_bot _ _).symm.trans_lt (lin_lt l (edge_pos n))),
      lin_lt l (edge_roof n),geo_lift_gap l n⟩
  · intro y p q
    rcases le_total b y with v|v
    · exact ⟨(b,b,⊤),Or.inl rfl,v,le_top⟩
    obtain ⟨x,rfl⟩ := lin_range (show y ∈ Icc a b from ⟨e.ge.trans p.le,v⟩)
    obtain ⟨n,m,j⟩ := geo_cover (fun w => q ((lin_range_iff l _ _).mpr w))
    exact ⟨_,Or.inr ⟨n,rfl⟩,(lin_lt l).monotone m,(lin_lt l).monotone j⟩
  rintro i (rfl|⟨n,rfl⟩) j (rfl|⟨m,rfl⟩) q
  · rfl
  · exact ((((lin_lt l) ((edge_roof m).trans (roof_top m))).trans_eq (lin_top _ _)).ne' q).elim
  · exact ((((lin_lt l) ((edge_roof n).trans (roof_top n))).trans_eq (lin_top _ _)).ne q).elim
  have t : n = m := by
    have w := digit_unique (digit_double (digit_half n)) (digit_double (digit_half m))
      ((lin_lt l).injective q)
    omega
  rw [t]

theorem geo_edge {a b : U} (n : ℕ) : linU a b (edge n) ∈ middle (geoG a b) :=
  ⟨_,Or.inl (Or.inr ⟨n,rfl⟩),rfl⟩

theorem geo_b {a b : U} : b ∈ middle (geoG a b) := ⟨_,Or.inl (Or.inl rfl),rfl⟩

theorem geo_edge_prod {a b : U} (l : a < b) {x : U} (h : x ∈ range (geoLift a b)) (j : ℕ) :
    geoS a b x (linU a b (edge j)) = b ∨
    ∃ k, geoS a b x (linU a b (edge j)) ∈ Icc (linU a b (edge k)) (linU a b (roof k)) := by
  rcases geo_member l h with rfl|⟨i,t,p,rfl⟩
  · exact Or.inl ((paste_component l prob_model).absorb (lin_mem l _).2)
  right
  refine ⟨i+j,?_⟩
  unfold geoS
  rw [paste_scale l prob_model.s]
  unfold edge
  rw [pt_add,← mul_add]
  exact ⟨(lin_lt l).monotone ((pt_anti _).antitone unitInterval.mul_le_right),
    (lin_lt l).monotone (pt_under _ (geo_mul_low p (digit_half j)))⟩

theorem geo_initial {a b : U} {x : U} (p : x ∈ initial (geoLift a b) (geoG a b)) :
    x ∈ range (geoLift a b) ∧ (x = b ∨ ∃ n, x = linU a b (edge n)) := by
  rcases p with ⟨i,(k|⟨_,rfl⟩),v,h⟩
  · rcases k with rfl|⟨n,rfl⟩
    · have e : x = b := le_antisymm h.2 h.1
      exact ⟨⟨_,(geo_end a b).trans e.symm⟩,Or.inl e⟩
    have e : x = linU a b (edge n) := le_antisymm h.2 h.1
    exact ⟨⟨_,(congrArg (linU a b) (geo_eval (digit_half n))).trans e.symm⟩,Or.inr ⟨n,e⟩⟩
  exact (v (geo_start _ _).symm).elim

theorem geo_no_hit {a b : U} (l : a < b) {x y : U} (p : x ∈ range (geoLift a b))
    (q : y ∈ initial (geoLift a b) (geoG a b)) :
    geoS a b x y ∉ range (geoLift a b) \ middle (geoG a b) := by
  rintro ⟨v,n⟩
  rcases (geo_initial q).2 with eq|⟨j,rfl⟩
  · subst y
    obtain ⟨z,rfl⟩ := p
    have e : geoS a b (geoLift a b z) b = b :=
      ((paste_component l prob_model).s.comm _ _).trans
        ((paste_component l prob_model).absorb (lin_mem l _).2)
    exact n (e.symm ▸ geo_b)
  rcases geo_edge_prod l p j with e|⟨k,e⟩
  · exact n (e.symm ▸ geo_b)
  have u := mem_singleton_iff.mp ((geo_lift_gap l k) ▸
    (show geoS a b x (linU a b (edge j)) ∈ range (geoLift a b) ∩
      Icc (linU a b (edge k)) (linU a b (roof k)) from ⟨v,e⟩))
  exact n (u.symm ▸ geo_edge k)

theorem pt_not_roof {i j : ℕ} {t u : U} (p : Digit i t) (q : Digit j u) (v : halfU < u)
    (k : ℕ) : pt (2*(i+j)) (t*u) ≠ roof k := by
  have w : (1:ℝ)/4 < (t*u).val := by
    have l : (1:ℝ)/2 ≤ t.val := p.1
    have r : (1:ℝ)/2 < u.val := v
    change 1/4 < t.val*u.val
    nlinarith
  rcases le_or_gt (i+j) k with e|e
  · have a : pt (2*k) (t*u) < roof k := by
      change 1 - dy (2*k) * (t*u).val < 1 - dy (2*(k+1)) * 1
      rw [show 2*(k+1) = 2*k+1+1 by omega,dy_succ,dy_succ]
      nlinarith [dy_pos (2*k)]
    exact (lt_of_le_of_lt (pt_mono (by omega) _) a).ne
  have a : t*u < ⊤ := lt_of_le_of_ne le_top fun r => by
    have t1 := p.2 (top_unique (r.ge.trans unitInterval.mul_le_left))
    have u1 := q.2 (top_unique (r.ge.trans unitInterval.mul_le_right))
    omega
  exact (lt_of_le_of_lt (pt_mono (show 2*(k+1) ≤ 2*(i+j) by omega) ⊤)
    (pt_anti _ a)).ne'

theorem geo_d3 {a b : U} (l : a < b) : D3 (geoS a b) (geoLift a b) (geoG a b) := by
  rintro x p y ⟨q,n⟩ w (e|⟨_,rfl⟩) ne lt
  · rcases e with rfl|⟨k,rfl⟩
    · exact (lt_irrefl _ lt).elim
    rcases geo_member l q with rfl|⟨j,u,r,rfl⟩
    · exact (n geo_b).elim
    have m : halfU < u := lt_of_le_of_ne r.1 fun h => n (h ▸ geo_edge j)
    rcases geo_member l p with rfl|⟨i,t,v,rfl⟩
    · exact fun w => ((lin_lt l (roof_top k)).trans_eq (lin_top _ _)).ne'
        (((paste_component l prob_model).absorb (lin_mem l _).2).symm.trans w)
    unfold geoS
    rw [paste_scale l prob_model.s,pt_add,← mul_add]
    exact fun w => pt_not_roof v r m k ((lin_lt l).injective w)
  exact (ne (geo_start _ _).symm).elim

theorem geo_close {a b : U} (l : a < b) {x y : U} (p : x ∈ range (geoLift a b))
    (q : y ∈ middle (geoG a b)) (u : x ∈ middle (geoG a b)) :
    onRange (geoS a b) (geoLift a b) x y ∈ middle (geoG a b) := by
  have h := (geo_basic l).2.2.1
  rcases q with ⟨i,(k|⟨_,rfl⟩),rfl⟩
  · rcases k with rfl|⟨j,rfl⟩
    · obtain ⟨z,rfl⟩ := p
      have e : geoS a b (geoLift a b z) b = b :=
        ((paste_component l prob_model).s.comm _ _).trans
          ((paste_component l prob_model).absorb (lin_mem l _).2)
      unfold onRange
      change retractU (geoLift a b) (geoS a b (geoLift a b z) b) ∈ _
      rw [e,ret_mem h (show b ∈ range (geoLift a b) from ⟨_,geo_end _ _⟩)]
      exact geo_b
    change retractU (geoLift a b) (geoS a b x (linU a b (edge j))) ∈ _
    rcases geo_edge_prod l p j with e|⟨k,e⟩
    · rw [e,ret_mem h (show b ∈ range (geoLift a b) from ⟨_,geo_end _ _⟩)]
      exact geo_b
    rw [ret_single h (geo_lift_gap l k) e]
    exact geo_edge _
  obtain ⟨z,rfl⟩ := p
  change retractU (geoLift a b) (geoS a b (geoLift a b z) a) ∈ _
  have e : geoS a b (geoLift a b z) a = geoLift a b z :=
    (paste_component l prob_model).right_unit (lin_mem l _).1
  rw [e,ret_f h]
  exact u

theorem geo_all {a b : U} (l : a < b) (r : b < ⊤) :
    Dall (geoS a b) (geoLift a b) (geoG a b) := by
  have s := geo_associated l r
  have d : D2 (geoS a b) (geoLift a b) (geoG a b) := fun _ p _ q => geo_no_hit l p.1 q
  refine ⟨?_,d21 s d,⟨d,geo_d3 l,?_,?_⟩,?_⟩
  · rintro i (p|⟨_,rfl⟩) k h
    · rcases p with rfl|⟨n,rfl⟩
      · exact (lt_irrefl _ h).elim
      exact lin_lt l (edge_roof _)
    exact (k (geo_start _ _).symm).elim
  · exact fun _ p _ q => geo_close l (s.sub p) q p
  · exact fun _ p _ q _ u => (geo_sem l).2 _ (s.sub p) _ (s.sub q) _ (s.sub u)
  rintro x (p|p) y q
  · exact geo_no_hit l p.1 q
  exact geo_no_hit l (geo_initial p).1 q

theorem geo_near {a b x : U} (l : a < b) (p : x < b) :
    ∃ n, x < linU a b (edge n) := by
  rcases lt_or_ge x a with r|r
  · exact ⟨0,r.trans_le (lin_mem l _).1⟩
  obtain ⟨y,rfl⟩ := lin_range (show x ∈ Icc a b from ⟨r,p.le⟩)
  have h := (lin_lt l).lt_iff_lt.mp (p.trans_eq (lin_top a b).symm)
  obtain ⟨n,t,q,rfl⟩ := pt_rep h
  exact ⟨n+1,lin_lt l (digit_lt (show n < 2*(n+1) by omega) q (digit_half _))⟩

theorem geo_no_rows {a b : U} (l : a < b) (r : b < ⊤) {R : Rows}
    (d : Form (geoLift a b) R) : False := by
  have h := (geo_basic l).2.2.1
  rcases Nat.eq_zero_or_pos R.len with u|u
  · exact r.ne ((geo_end a b).symm.trans (d.end_one u))
  let i := R.len - 1
  have p : R.live i := Or.inr (by unfold i; omega)
  have n : ¬ R.live (i+1) := by unfold Rows.live i;omega
  have e := (d.top_of_last h p n).trans (geo_end _ _)
  have w : R.b i = b := by
    refine le_antisymm ((d.valid i p).2.trans_eq e) (le_of_not_gt ?_)
    intro q
    obtain ⟨j,v⟩ := geo_near l q
    have k : linU a b (edge j) ∈ range (geoLift a b) ∩ Icc (R.b i) ⊤ :=
      ⟨(lin_range_iff l _ _).mpr (edge_mem _),v.le,le_top⟩
    rw [d.last_window h p n,e] at k
    exact (((lin_lt l) ((edge_roof j).trans (roof_top j))).trans_eq (lin_top _ _)).ne k
  obtain ⟨j,v⟩ := geo_near l ((d.valid _ p).1.trans_eq w)
  have k : linU a b (roof j) ∈ range (geoLift a b) :=
    d.incl p (Or.inl ⟨v.trans (lin_lt l (edge_roof _)),
      ((lin_lt l (roof_top _)).trans_eq (lin_top _ _)).trans_eq w.symm⟩)
  exact roof_out j ((lin_range_iff l _ _).mp k)

theorem geo_witness {a b : U} (l : a < b) (r : b < ⊤) :
    Associated (range (geoLift a b)) (geoG a b) ∧ Basic (geoS a b) (geoLift a b) ∧
    Dall (geoS a b) (geoLift a b) (geoG a b) ∧
    BConorm (generated (geoS a b) (geoLift a b)) ∧ ¬ D6 (geoLift a b) := by
  refine ⟨geo_associated l r,geo_basic l,geo_all l r,geo_bcon l,?_⟩
  rintro ⟨_,d,_⟩
  exact geo_no_rows l r d

def claim_5 : Prop :=
  ∀ S f G, Associated (range f) G → Basic S f → ⊥ < origin f →
    D234 S f G → D678 S f

theorem refute_claim_5 : ¬ claim_5 := by
  intro v
  have l : quarter < halfU := by change (1:ℝ)/4 < 1/2; norm_num
  have q : (⊥:U) < quarter := by change (0:ℝ) < 1/4; norm_num
  obtain ⟨p,h,k,_,n⟩ := geo_witness l half_lt
  exact n (v _ _ _ p h (q.trans_eq (geo_origin l).1.symm) k.2.2.1).1

def claim_6 : Prop :=
  ∀ S f, Basic S f → ⊥ < origin f → (Semi (onRange S f) (range f) ↔ D678 S f)

theorem refute_claim_6 : ¬ claim_6 := by
  intro v
  obtain ⟨p,q,_,n⟩ := jump_complete half_lt
  exact n ((v _ _ p (half_pos.trans_eq (jump_origin half_lt).1.symm)).mp q)

def claim_7 : Prop :=
  ∀ S f G, Associated (range f) G → Basic S f → origin f = ⊥ →
    D234 S f G → D678 S f

theorem refute_claim_7 : ¬ claim_7 := by
  intro v
  obtain ⟨p,h,k,_,n⟩ := geo_witness half_pos half_lt
  exact n (v _ _ _ p h (geo_origin half_pos).1 k.2.2.1).1

def claim_8 : Prop :=
  ∀ S f, Basic S f → origin f = ⊥ → (Semi (onRange S f) (range f) ↔ D678 S f)

theorem refute_claim_8 : ¬ claim_8 := by
  intro v
  obtain ⟨p,q,_,n⟩ := jump_complete bot_lt_top
  exact n ((v _ _ p (jump_origin bot_lt_top).1).mp q)

def claim_9 : Prop :=
  ∀ S f, Basic S f → (BConorm (generated S f) ↔ D678 S f)

theorem refute_claim_9 : ¬ claim_9 := by
  intro v
  obtain ⟨p,_,q,n⟩ := jump_complete bot_lt_top
  exact n ((v _ _ p).mp q)

structure Frame (S : Op) (f : MapU) (R : Rows) (a b : U) : Prop where
  mono : StrictMono f
  layout : Layout f R
  comp : Component S a b
  start : origin f = a
  inside : ∀ x ∈ Ioo (⊥:U) ⊤, f x ∈ Ioo a b

theorem make_frame {S : Op} {f : MapU} {R : Rows} (p : Basic S f) (d : Layout f R) :
    ∃ a b, Frame S f R a b := by
  obtain ⟨_,_,h,e,_,a,b,c,u⟩ := p
  have l : a ≤ origin f := by
    apply le_sInf
    rintro _ ⟨x,v,rfl⟩
    obtain ⟨z,m,n⟩ := exists_between (show ⊥ < x from v)
    exact ((u z ⟨m,lt_top_of_lt n⟩).1.trans (h n)).le
  have r := (origin_lt h half_pos).trans (u halfU ⟨half_pos,half_lt⟩).2
  exact ⟨a,b,h,d,c,le_antisymm (le_of_not_gt fun v => c.gap _ v r e) l,u⟩

theorem Frame.lower {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) : a ≤ R.a i := d.start.ge.trans (d.layout.base v)

theorem Frame.upper {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) : R.b i ≤ b := by
  by_contra! l
  obtain ⟨x,p,q⟩ := exists_between (max_lt (d.layout.valid _ v).1 l)
  obtain ⟨z,r,s⟩ := exists_between q
  obtain ⟨t,rfl⟩ := d.layout.incl v (Or.inl ⟨(max_lt_iff.mp p).1,q⟩)
  obtain ⟨u,rfl⟩ := d.layout.incl v (Or.inl ⟨(max_lt_iff.mp p).1.trans r,s⟩)
  have k : ⊥ < t := d.mono.lt_iff_lt.mp
    ((le_high d.mono ⊥).trans_lt ((d.layout.base v).trans_lt (max_lt_iff.mp p).1))
  exact (d.inside t ⟨k,lt_top_of_lt (d.mono.lt_iff_lt.mp r)⟩).2.not_ge (max_lt_iff.mp p).2.le

theorem Frame.lo_top {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) : R.a i < b := (d.layout.valid _ v).1.trans_le (d.upper v)

theorem Frame.pos {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) : a < R.b i := (d.lower v).trans_lt (d.layout.valid _ v).1

theorem Frame.input {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) {x : U} (p : x ∈ R.cell i) : a < x :=
  (d.lower v).trans_lt (d.layout.bounds v p).1

theorem Frame.ctip {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) : f ⊥ < R.c i :=
  (le_high d.mono ⊥).trans_lt ((d.layout.base v).trans_lt
    ((d.layout.valid _ v).1.trans_le (d.layout.valid _ v).2))

theorem Frame.start0 {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b) :
    R.a 0 = a := d.layout.start.trans d.start

theorem Frame.ret_b {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) : retractU f (R.b i) = R.c i := by
  by_cases p : R.live (i+1)
  · exact ret_single d.mono (d.layout.window d.mono p) ⟨le_rfl,(d.layout.sep _ p).1.le⟩
  exact ret_single d.mono (d.layout.last_window d.mono v p) ⟨le_rfl,le_top⟩

theorem Frame.ret_next {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live (i+1)) : retractU f (R.a (i+1)) = R.c i :=
  ret_single d.mono (d.layout.window d.mono v) ⟨(d.layout.sep _ v).1.le,le_rfl⟩

theorem Frame.ret_below {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) {x y : U} (px : x ∈ Ioc (R.a i) (R.b i)) (q : y < x) :
    retractU f y < x := by
  obtain ⟨z,l,r⟩ := exists_between (max_lt px.1 q)
  exact (ret_le d.mono (d.layout.incl v (Or.inl
    ⟨(max_lt_iff.mp l).1,r.trans_le px.2⟩)) (max_lt_iff.mp l).2.le).trans_lt r

theorem Frame.ret_above {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) {x y : U} (px : x ∈ Ico (R.a i) (R.b i)) (q : x < y) :
    x < retractU f y := by
  obtain ⟨z,l,r⟩ := exists_between (lt_min px.2 q)
  exact l.trans_le (le_ret d.mono (d.layout.incl v (Or.inl
    ⟨px.1.trans_lt l,(lt_min_iff.mp r).1⟩)) (lt_min_iff.mp r).2.le)

theorem Frame.ret_at {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live i) {x : U} (p : retractU f x = R.c i) : R.b i ≤ x := by
  by_contra! h
  have q := d.layout.valid _ v
  exact (d.ret_below v ⟨q.1,le_rfl⟩ h).not_ge (q.2.trans_eq p.symm)

theorem Frame.neutral {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {x : U} (p : x ∈ range f) : onRange S f x (f ⊥) = x := by
  obtain ⟨x,rfl⟩ := p
  have e : IdOrigin S f := by
    unfold IdOrigin
    rw [d.start]
    exact d.comp.lid
  exact congrArg f (gen_base d.comp.s d.comp.c d.mono e x)

theorem range_comm {S : Op} (s : Conorm S) (f : MapU) (x y : U) :
    onRange S f x y = onRange S f y x := congrArg (retractU f) (s.comm _ _)

theorem range_mono {S : Op} {f : MapU} (s : Conorm S) (h : StrictMono f) :
    Increasing (onRange S f) := fun _ _ _ _ u v => ret_mono h (s.mono u v)

theorem range_above {S : Op} {f : MapU} (s : Conorm S) (h : StrictMono f)
    {x : U} (p : x ∈ range f) (y : U) : x ≤ onRange S f x y := le_ret h p (s.fst _ _)

theorem range_max {S : Op} {f : MapU} (h : StrictMono f) (x y : U) :
    onRange S f x y ≤ f ⊤ := h.monotone le_top

def CrossI (S : Op) (R : Rows) : Prop :=
  ∀ i, R.live i → ∀ j, R.live j → ∀ k, R.live k → ∀ z ∈ Ioo (R.a k) (R.b k),
    z ∉ Ioo (min (S (R.a i) (R.b j)) (S (R.a j) (R.b i))) (S (R.c i) (R.c j))

def CrossII (S : Op) (R : Rows) : Prop :=
  ∀ i, R.live i → ∀ j, R.live j → ∀ k, R.live k →
    R.a k ∉ Ioo (S (R.a i) (R.a j)) (S (R.b i) (R.b j))

theorem cross_iff {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b) :
    D7 S R ↔ CrossI S R ∧ CrossII S R := by
  have s := d.comp.s
  constructor
  · intro p
    constructor
    · intro i u j v k w z l r
      rcases p i u j v k w with q|q
      · exact l.2.not_ge (q.2.trans r.1.le)
      exact l.1.not_ge (r.2.le.trans q)
    intro i u j v k w h
    rcases p i u j v k w with q|q
    · exact h.1.not_ge q.1
    exact h.2.not_ge ((s.mono (d.layout.valid _ u).2 (d.layout.valid _ v).2).trans q)
  rintro ⟨p,q⟩ i u j v k w
  rcases le_or_gt (S (R.c i) (R.c j)) (R.a k) with l|l
  · exact Or.inr l
  left
  have h := d.layout.valid _ u
  have g := d.layout.valid _ v
  have z := d.layout.valid _ w
  have r : R.b k ≤ min (S (R.a i) (R.b j)) (S (R.a j) (R.b i)) := by
    by_contra! e
    have t : min (S (R.a i) (R.b j)) (S (R.a j) (R.b i)) < S (R.c i) (R.c j) := by
      by_contra! n
      have m := n.trans_lt (e.trans_le (d.upper w))
      have t1 := component_strict d.comp ((d.lower v).trans (g.1.le.trans g.2))
        (d.lower u) (h.1.trans_le h.2) ((s.comm _ _).trans_lt m)
      rw [s.comm (R.c j) (R.a i),s.comm (R.c j) (R.c i)] at t1
      exact t1.not_ge (n.trans ((min_le_left _ _).trans (s.mono le_rfl g.2)))
    obtain ⟨y,m,n⟩ := exists_between (max_lt (lt_min z.1 l) (lt_min e t))
    have b₁ := max_lt_iff.mp m
    have b₂ := lt_min_iff.mp n
    exact p i u j v k w y ⟨b₁.1,b₂.1⟩ ⟨b₁.2,b₂.2⟩
  refine ⟨le_of_not_gt fun e => q i u j v k w ⟨e,?_⟩,r⟩
  exact z.1.trans_le (r.trans ((min_le_left _ _).trans (s.mono h.1.le le_rfl)))

theorem insert_neutral {T : Op} {M : Set U} {e : U} (h : Semi T M)
    (c : ∀ x y, T x y = T y x) (u : ∀ x ∈ insert e M, T x e = x) :
    Semi T (insert e M) := by
  have v := fun x hx => (c e x).trans (u x hx)
  constructor
  · intro x p y q
    rcases mem_insert_iff.mp p with rfl|l
    · rw [v y q]
      exact q
    rcases mem_insert_iff.mp q with rfl|r
    · rw [u x p]
      exact p
    exact mem_insert_of_mem _ (h.1 x l y r)
  intro x p y q z r
  rcases mem_insert_iff.mp q with rfl|b
  · rw [u x p,v z r]
  rcases mem_insert_iff.mp p with rfl|a
  · rw [v y q]
    rcases mem_insert_iff.mp r with rfl|w
    · rw [u y q,v y q]
    rw [v _ (mem_insert_of_mem _ (h.1 _ b _ w))]
  rcases mem_insert_iff.mp r with rfl|w
  · rw [u y q,u _ (mem_insert_of_mem _ (h.1 _ a _ b))]
  exact h.2 x a y b z w

theorem tip_equiv {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b) :
    D8 S f R ↔ D8p S f R := by
  have s := d.comp.s
  constructor
  · intro p
    constructor
    · rintro x ⟨i,h,rfl⟩ y v
      have w := p.1 _ (mem_insert_of_mem _ (show R.c i ∈ R.tips from ⟨i,h,rfl⟩))
        y (mem_insert_of_mem _ v)
      exact (mem_insert_iff.mp w).resolve_left
        (d.ctip h |>.trans_le (range_above s d.mono (d.layout.tip h) _)).ne'
    exact fun x u y v z w => p.2 x (mem_insert_of_mem _ u) y (mem_insert_of_mem _ v)
      z (mem_insert_of_mem _ w)
  intro q
  apply insert_neutral q (range_comm s f)
  rintro x (rfl|⟨i,p,rfl⟩)
  · exact d.neutral (mem_range_self _)
  exact d.neutral (d.layout.tip p)

theorem end_equiv {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b) :
    Dend S f R ↔ D8p S f R := by
  unfold Dend
  split
  · exact tip_equiv d
  exact Iff.rfl

theorem Frame.hit {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) {i j k : ℕ} (p : R.live i) (q : R.live j) (w : R.live k)
    (e : onRange S f (R.c i) (R.c j) = R.c k) :
    R.a k ≤ S (R.a i) (R.a j) ∧ R.b k ≤ min (S (R.a i) (R.b j)) (S (R.a j) (R.b i)) :=
  (h i p j q k w).resolve_right ((d.layout.valid _ w).1.trans_le (d.ret_at w e)).not_ge

noncomputable def emit (R : Rows) (i : ℕ) (t : U) := if t < R.b i then t else R.c i

theorem Frame.product {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) {i j k : ℕ} (p : R.live i) (q : R.live j) (w : R.live k)
    (e : onRange S f (R.c i) (R.c j) = R.c k) {x y : U} (u : x ∈ R.cell i)
    (v : y ∈ R.cell j) :
    onRange S f x y ∈ R.cell k ∧ onRange S f x y = emit R k (S x y) := by
  have l := d.hit h p q w e
  have g := d.layout.bounds p u
  have m := d.layout.bounds q v
  have s := d.comp.s
  have above : R.a k < S x y := by
    by_contra! t
    have c := component_strict d.comp (d.lower p) (d.lower q) m.1
      ((s.mono g.1.le le_rfl).trans_lt (t.trans_lt (d.lo_top w)))
    exact c.not_ge ((s.mono g.1.le le_rfl).trans (t.trans l.1))
  unfold emit
  split_ifs with z
  · have a' : S x y ∈ R.cell k := Or.inl ⟨above,z⟩
    have b' := ret_mem d.mono (d.layout.incl w a')
    exact ⟨(show onRange S f x y = S x y from b').symm ▸ a',b'⟩
  have o : onRange S f x y = R.c k := le_antisymm
    ((range_mono s d.mono g.2 m.2).trans_eq e)
    ((d.ret_b w).ge.trans (ret_mono d.mono (le_of_not_gt z)))
  exact ⟨Or.inr (mem_singleton_iff.mpr o),o⟩

theorem Frame.three {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) {i j k m n : ℕ}
    (p : R.live i) (q : R.live j) (r : R.live k) (v : R.live m) (w : R.live n)
    (e : onRange S f (R.c i) (R.c j) = R.c m)
    (t : onRange S f (R.c m) (R.c k) = R.c n)
    {x y z : U} (px : x ∈ R.cell i) (py : y ∈ R.cell j) (pz : z ∈ R.cell k) :
    onRange S f (onRange S f x y) z = emit R n (S (S x y) z) := by
  have g := d.product h p q v e px py
  rw [(d.product h v r w t g.1 pz).2,g.2]
  have s := d.comp.s
  have j' := d.hit h v r w t
  have y' : R.b n ≤ S (R.b m) z :=
    (j'.2.trans (min_le_right _ _)).trans ((s.comm _ _).le.trans
      (s.mono le_rfl (d.layout.bounds r pz).1.le))
  unfold emit
  by_cases b' : S x y < R.b m
  · rw [ite_eq_left b']
  rw [ite_eq_right b',ite_eq_right (not_lt_of_ge
    (y'.trans (s.mono (d.layout.valid _ v).2 le_rfl))),
    ite_eq_right (not_lt_of_ge (y'.trans (s.mono (le_of_not_gt b') le_rfl)))]

def cells (R : Rows) := {x | ∃ i, R.live i ∧ x ∈ R.cell i}

theorem Frame.semi_cells {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) (c : D8p S f R) : Semi (onRange S f) (cells R) := by
  have tc (i) (p : R.live i) : R.c i ∈ R.tips := ⟨i,p,rfl⟩
  constructor
  · rintro x ⟨i,p,u⟩ y ⟨j,q,v⟩
    obtain ⟨m,r,e⟩ := c.1 _ (tc _ p) _ (tc _ q)
    exact ⟨m,r,(d.product h p q r e u v).1⟩
  rintro x ⟨i,p,u⟩ y ⟨j,q,v⟩ z ⟨k,r,w⟩
  have s := d.comp.s
  have g := range_comm s f
  obtain ⟨m,l,e⟩ := c.1 _ (tc _ p) _ (tc _ q)
  obtain ⟨o,t,j'⟩ := c.1 _ (tc _ r) _ (tc _ q)
  obtain ⟨n,b',a'⟩ := c.1 _ (tc _ l) _ (tc _ r)
  have t' : onRange S f (R.c o) (R.c i) = R.c n := by
    rw [← j',g (R.c k) (R.c j),g _ (R.c i),
      ← c.2 _ (tc _ p) _ (tc _ q) _ (tc _ r),e,a']
  rw [d.three h p q r l b' e a' u v w,g y z,g x (onRange S f z y),
    d.three h r q p t b' j' t' w v u,s.assoc,s.comm z y,s.comm x (S y z)]

theorem Frame.sem_from {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) (c : Dend S f R) : Semi (onRange S f) (range f) := by
  have m := d.semi_cells h ((end_equiv d).mp c)
  have n := insert_neutral m (range_comm d.comp.s f) (e := f ⊥) (by
    rintro x (rfl|⟨i,p,u⟩)
    · exact d.neutral (mem_range_self _)
    exact d.neutral (d.layout.incl p u))
  have e (x : U) (p : x ∈ range f) : x ∈ insert (f ⊥) (cells R) ∨ x = f ⊤ := by
    rcases (d.layout.cover _).mp p with r|r|r
    · exact Or.inl (mem_insert_iff.mpr (Or.inl r))
    · exact Or.inl (mem_insert_of_mem _ r)
    exact Or.inr r.2
  have a' (x : U) : onRange S f (f ⊤) x = f ⊤ :=
    le_antisymm (range_max d.mono _ _) (range_above d.comp.s d.mono (mem_range_self _) _)
  have b' (x : U) : onRange S f x (f ⊤) = f ⊤ :=
    (range_comm d.comp.s _ _ _).trans (a' _)
  refine ⟨fun _ _ _ _ => ⟨_,rfl⟩,?_⟩
  intro x p y q z r
  rcases e x p with u|rfl
  · rcases e y q with v|rfl
    · rcases e z r with w|rfl
      · exact n.2 _ u _ v _ w
      rw [b',b',b']
    rw [b',a',b']
  rw [a',a',a']

theorem Frame.strict_inc {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (v : R.live (i+1)) : R.c i < b :=
  (d.layout.sep _ v).2.trans_lt (d.lo_top v)

theorem Frame.step_bound {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) {i : ℕ} (v : R.live (i+1)) : S (R.b i) (R.b 0) ≤ R.a (i+1) := by
  have q := Rows.earlier v (Nat.le_succ i)
  have m := ((cross_iff d).mp h).2 i q 0 R.zero _ v
  rw [d.start0,d.comp.right_unit (d.lower q)] at m
  exact le_of_not_gt fun p => m ⟨(d.layout.ord v (Nat.lt_succ_self i)).1,p⟩

theorem Frame.iter_bound {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) (o : R.len = 0) (i n : ℕ) :
    S (R.c i) (reps S a (R.b 0) n) ≤ R.a (i+1+n) := by
  have e : ∀ k, R.live k := fun _ => Or.inl o
  have s := d.comp.s
  induction n with
  | zero =>
    rw [reps_zero,d.comp.right_unit ((d.pos (e i)).le.trans (d.layout.valid _ (e i)).2)]
    exact (d.layout.sep _ (e _)).2
  | succ n u =>
    rw [reps_succ,← s.assoc,Nat.add_succ]
    exact (s.mono (u.trans (d.layout.valid _ (e _)).1.le) le_rfl).trans (d.step_bound h (e _))

theorem Frame.tip_closed {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    (h : D7 S R) {i j : ℕ} (p : R.live i) (q : R.live j) :
    onRange S f (R.c i) (R.c j) ∈ R.tips := by
  have s := d.comp.s
  let z := S (R.c i) (R.c j)
  have l : f ⊥ < retractU f z := (d.ctip p).trans_le
    (range_above s d.mono (d.layout.tip p) _)
  rcases (d.layout.cover (retractU f z)).mp ⟨_,rfl⟩ with v|⟨k,r,w⟩|⟨o,u⟩
  · exact (l.ne' v).elim
  · rcases w with m|m
    · rcases h i p j q k r with e|e
      · have t : R.b k ≤ z := (e.2.trans (min_le_left _ _)).trans
          (s.mono ((d.layout.valid _ p).1.le.trans (d.layout.valid _ p).2)
            (d.layout.valid _ q).2)
        exact (m.2.not_ge ((d.layout.valid _ r).2.trans
          ((d.ret_b r).ge.trans (ret_mono d.mono t)))).elim
      have r' := d.ret_below r ⟨m.1,m.2.le⟩ (show z < retractU f z from e.trans_lt m.1)
      exact (lt_irrefl _ r').elim
    exact ⟨k,r,mem_singleton_iff.mp m⟩
  have live : ∀ k, R.live k := fun _ => Or.inl o
  obtain ⟨n,g⟩ := reps_large d.comp (d.pos R.zero) (d.strict_inc (live (j+1)))
  have v : z ≤ R.a (i+1+n) := (s.mono le_rfl g.le).trans (d.iter_bound h o _ _)
  have w : retractU f z < R.b (i+1+n) := d.ret_below (live _)
    ⟨(d.layout.valid _ (live _)).1,le_rfl⟩ (v.trans_lt (d.layout.valid _ (live _)).1)
  obtain ⟨x,e⟩ := d.layout.tip (live (i+1+n))
  have t := (d.layout.valid _ (live (i+1+n))).2.trans (e.ge.trans (d.mono.monotone le_top))
  exact (w.not_ge (t.trans_eq u.symm)).elim

theorem small_gt {x y : U} {P : U → Prop} (l : x < y) (p : ∀ᶠ z in 𝓝 x, P z) :
    ∃ z ∈ Ioo x y, P z := by
  have := nhdsGT_neBot_of_exists_gt (show ∃ z, x < z from ⟨y,l⟩)
  obtain ⟨z,a,b,c⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds l).and p).filter_mono (nhdsWithin_le_nhds (s := Ioi x)))).exists
  exact ⟨z,⟨a,b⟩,c⟩

theorem small_lt {x y : U} {P : U → Prop} (l : x < y) (p : ∀ᶠ z in 𝓝 y, P z) :
    ∃ z ∈ Ioo x y, P z := by
  have := nhdsLT_neBot_of_exists_lt (show ∃ z, z < y from ⟨x,l⟩)
  obtain ⟨z,a,b,c⟩ := (eventually_mem_nhdsWithin.and
    (((lt_mem_nhds l).and p).filter_mono (nhdsWithin_le_nhds (s := Iio y)))).exists
  exact ⟨z,⟨b,a⟩,c⟩

theorem Frame.limit {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {x : U} (p : a ≤ x) : Tendsto (S x) (𝓝 a) (𝓝 x) := by
  have q : Continuous (S x) := d.comp.c.comp (continuous_const.prodMk continuous_id)
  simpa only [d.comp.right_unit p] using q.tendsto a

theorem Frame.small {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {x : U} (p : x ∈ Ioo a (R.b 0)) : x ∈ range f :=
  d.layout.incl R.zero (Or.inl ⟨d.start0.trans_lt p.1,p.2⟩)

theorem Frame.cross_left {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i : ℕ} (p : R.live i) {u : U} (v : a < u) (l : R.b i < b) :
    ∃ y ∈ Ioo (R.a i) (R.b i), R.b i < S y u := by
  have w := d.comp.progress v (d.pos p).le l
  have c : Continuous (fun y => S y u) := d.comp.c.comp (continuous_id.prodMk continuous_const)
  exact small_lt (d.layout.valid _ p).1 ((c.tendsto _).eventually (lt_mem_nhds w))

theorem Frame.no_right_anchor {S : Op} {f : MapU} {R : Rows} {a b : U}
    (d : Frame S f R a b) (h : Semi (onRange S f) (range f)) {i : ℕ}
    (p : R.live (i+1)) : R.c i < R.a (i+1) := by
  have s := d.comp.s
  have k := d.layout.sep _ p
  have q := Rows.earlier p (Nat.le_succ i)
  refine lt_of_le_of_ne k.2 ?_
  intro e
  obtain ⟨u,hu,m⟩ := small_gt (d.pos R.zero)
    ((d.limit (d.pos q).le).eventually (gt_mem_nhds k.1))
  obtain ⟨y,hy,g⟩ := d.cross_left q hu.1 (k.1.trans (d.lo_top p))
  have r : onRange S f y u = R.c i :=
    ret_single d.mono (d.layout.window d.mono p) ⟨g.le,(s.mono hy.2.le le_rfl).trans m.le⟩
  obtain ⟨v,hv,t,w⟩ := small_gt (d.pos R.zero)
    (((d.limit hu.1.le).eventually (gt_mem_nhds hu.2)).and
      ((d.limit (show a ≤ S (R.b i) u from (d.pos q).le.trans (s.fst _ _))).eventually
        (gt_mem_nhds m)))
  have f' : onRange S f u v = S u v :=
    ret_mem d.mono (d.small ⟨hu.1.trans_le (s.fst _ _),t⟩)
  have j := h.2 y (d.layout.incl q (Or.inl hy)) u (d.small hu) v (d.small hv)
  rw [r,e,f'] at j
  have j₁ : R.a (i+1) < onRange S f (R.a (i+1)) v :=
    d.ret_above p ⟨le_rfl,(d.layout.valid _ p).1⟩
      (d.comp.progress hv.1 (d.lower p) (d.lo_top p))
  have j₂ : onRange S f y (S u v) ≤ R.c i := by
    unfold onRange
    rw [← s.assoc]
    exact (ret_mono d.mono ((s.mono (s.mono hy.2.le le_rfl) le_rfl).trans w.le)).trans_eq
      (d.ret_next p)
  exact j₁.not_ge (j.le.trans (j₂.trans_eq e))

theorem Frame.small_fix {S : Op} {f : MapU} {R : Rows} {a b : U}
    (d : Frame S f R a b) (h : Semi (onRange S f) (range f)) {i : ℕ}
    (p : R.live i) :
    ∀ᶠ u in 𝓝 a, onRange S f (R.c i) u = R.c i := by
  have s := d.comp.s
  by_cases w : R.live (i+1)
  · have m := d.no_right_anchor h w
    have z := (d.pos p).le.trans (d.layout.valid _ p).2
    filter_upwards [(d.limit z).eventually (gt_mem_nhds m)] with u l
    exact ret_single d.mono (d.layout.window d.mono w)
      ⟨(d.layout.valid _ p).2.trans (s.fst _ _),l.le⟩
  exact Eventually.of_forall fun u =>
    le_antisymm ((range_max d.mono _ _).trans_eq (d.layout.top_of_last d.mono p w).symm)
      (range_above s d.mono (d.layout.tip p) _)

theorem between_S {S : Op} (c : Cont S) {a b x y z : U} (p : a < b) (q : x < y)
    (l : S a x < z) (r : z < S b y) :
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo x y, S u v = z := by
  let g := fun t => S (linU a b t) (linU x y t)
  have w : Continuous g := c.comp ((lin_ct _ _).prodMk (lin_ct _ _))
  have m : g ⊥ < z := by unfold g; rw [lin_bot,lin_bot]; exact l
  have n : z < g ⊤ := by unfold g; rw [lin_top,lin_top]; exact r
  obtain ⟨t,_,e⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤) w.continuousOn
    (show z ∈ Icc (g ⊥) (g ⊤) from ⟨m.le,n.le⟩)
  have v : t ∈ Ioo (⊥:U) ⊤ :=
    ⟨lt_of_le_of_ne bot_le fun k => m.ne (k ▸ e),
      lt_of_le_of_ne le_top fun k => n.ne' (k ▸ e)⟩
  exact ⟨_,(lin_inside p).mpr v,_,(lin_inside q).mpr v,e⟩

theorem Frame.cross_two {S : Op} {f : MapU} {R : Rows} {a b : U}
    (d : Frame S f R a b) (h : Semi (onRange S f) (range f)) : CrossII S R := by
  rintro i p j q k w ⟨l,r⟩
  have s := d.comp.s
  cases k with
  | zero => exact l.not_ge (d.start0.le.trans ((d.lower p).trans (s.fst _ _)))
  | succ k =>
    obtain ⟨x,u,y,v,e⟩ := between_S d.comp.c (d.layout.valid _ p).1 (d.layout.valid _ q).1 l r
    have n := Rows.earlier w (Nat.le_succ k)
    obtain ⟨z,t,m,o⟩ := small_gt (d.pos R.zero)
      ((d.small_fix h n).and (((d.limit ((d.lower q).trans v.1.le)).eventually (gt_mem_nhds v.2))))
    have d' : onRange S f x y = R.c k := by unfold onRange;rw [e,d.ret_next w]
    have f' : onRange S f y z = S y z :=
      ret_mem d.mono (d.layout.incl q (Or.inl ⟨v.1.trans_le (s.fst _ _),o⟩))
    have e' := h.2 x (d.layout.incl p (Or.inl u)) y (d.layout.incl q (Or.inl v)) z (d.small t)
    rw [d',m,f'] at e'
    have j' : R.a (k+1) < onRange S f x (S y z) := by
      unfold onRange
      rw [← s.assoc,e]
      exact d.ret_above w ⟨le_rfl,(d.layout.valid _ w).1⟩
        (d.comp.progress t.1 (d.lower w) (d.lo_top w))
    exact j'.not_ge (e'.ge.trans (d.layout.sep _ w).2)

theorem Frame.flat {S : Op} {f : MapU} {R : Rows} {a b : U}
    (d : Frame S f R a b) (h : Semi (onRange S f) (range f)) {i j : ℕ}
    (p : R.live i) (q : R.live j) {x : U} (hx : x ∈ Ioo (R.a i) (R.b i)) :
    onRange S f x (R.c j) = onRange S f (R.c i) (R.c j) := by
  have s := d.comp.s
  have m := range_mono s d.mono
  let z := onRange S f x (R.c j)
  refine le_antisymm (m (hx.2.le.trans (d.layout.valid _ p).2) le_rfl) (le_of_not_gt ?_)
  intro g
  obtain ⟨u,v,w⟩ := small_gt (d.pos R.zero) (d.small_fix h q)
  let y := fun n => S x (reps S a u n)
  have run (n : ℕ) : y n ∈ Ioo (R.a i) (R.b i) ∧ onRange S f (y n) (R.c j) = z := by
    induction n with
    | zero =>
      have f₀ : y 0 = x := d.comp.right_unit ((d.lower p).trans hx.1.le)
      rw [f₀]
      exact ⟨hx,rfl⟩
    | succ n ih =>
      have t := h.2 (y n) (d.layout.incl p (Or.inl ih.1)) u (d.small v) (R.c j) (d.layout.tip q)
      rw [range_comm s f u (R.c j),w,ih.2] at t
      have e : y (n+1) = S (y n) u := (s.assoc _ _ _).symm
      have l : y (n+1) < R.b i := by
        by_contra! a'
        rw [e] at a'
        have n' : R.c i ≤ onRange S f (y n) u :=
          (d.ret_b p).ge.trans (ret_mono d.mono a')
        exact g.not_ge ((m n' le_rfl).trans_eq t)
      have r : y (n+1) ∈ Ioo (R.a i) (R.b i) :=
        ⟨hx.1.trans_le (s.fst _ _),l⟩
      have k : onRange S f (y n) u = y (n+1) := by
        unfold onRange
        rw [← e,ret_mem d.mono (d.layout.incl p (Or.inl r))]
      rw [k] at t
      exact ⟨r,t⟩
  rcases lt_or_ge (R.b i) b with v'|v'
  · obtain ⟨n,t⟩ := reps_large d.comp v.1 v'
    exact (run n).1.2.not_ge (t.le.trans (s.snd _ _))
  have k : ¬ R.live (i+1) := fun l => (d.layout.sep _ l).1.not_ge ((d.lo_top l).le.trans v')
  have e : z < R.c i := g.trans_le
    ((range_max d.mono _ _).trans_eq (d.layout.top_of_last d.mono p k).symm)
  have r : z < R.b i := lt_of_not_ge fun t =>
    e.not_ge ((d.ret_b p).ge.trans (ret_le d.mono (show z ∈ range f from ⟨_,rfl⟩) t))
  obtain ⟨n,m'⟩ := reps_large d.comp v.1 (r.trans_le (d.upper p))
  have t := range_above s d.mono (d.layout.incl p (Or.inl (run n).1)) (R.c j)
  exact m'.not_ge ((s.snd _ _).trans (t.trans_eq (run n).2))

theorem Frame.no_cross {S : Op} {f : MapU} {R : Rows} {a b : U}
    (d : Frame S f R a b) (h : Semi (onRange S f) (range f)) {i j k : ℕ}
    (p : R.live i) (q : R.live j) (w : R.live k) {z : U} (hz : z ∈ Ioo (R.a k) (R.b k))
    (l : S (R.a i) (R.b j) < z) (r : z < S (R.c i) (R.c j)) : False := by
  have s := d.comp.s
  have c : Continuous (fun x => S x (R.b j)) := d.comp.c.comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨x,hx,tx⟩ := small_gt (d.layout.valid _ p).1
    ((c.tendsto _).eventually (gt_mem_nhds l))
  have k' : R.b j < b := (s.snd _ _).trans_lt (l.trans (hz.2.trans_le (d.upper w)))
  have j' := d.limit ((d.lower p).trans hx.1.le)
  obtain ⟨u,v,g,m⟩ := small_gt (d.pos R.zero)
    (((j'.eventually (gt_mem_nhds hx.2))).and
      (((c.tendsto _).comp j').eventually (gt_mem_nhds tx)))
  obtain ⟨y,hy,t⟩ := d.cross_left q v.1 k'
  have z₁ := d.ret_above w ⟨hz.1.le,hz.2⟩ r
  have z₂ := d.ret_below w ⟨hz.1,hz.2.le⟩ ((s.mono le_rfl hy.2.le).trans_lt
    (show S (S x u) (R.b j) < z from m))
  have e : onRange S f x u = S x u :=
    ret_mem d.mono (d.layout.incl p (Or.inl ⟨hx.1.trans_le (s.fst _ _),g⟩))
  have n : R.c j ≤ onRange S f u y :=
    (d.ret_b q).ge.trans (ret_mono d.mono (t.le.trans_eq (s.comm _ _)))
  have o := h.2 x (d.layout.incl p (Or.inl hx)) u (d.small v) y (d.layout.incl q (Or.inl hy))
  rw [e] at o
  have kk : onRange S f (R.c i) (R.c j) ≤ onRange S f (S x u) y := by
    rw [o,← d.flat h p q hx]
    exact range_mono s d.mono le_rfl n
  exact z₁.not_ge (kk.trans z₂.le)

theorem Frame.cross_one {S : Op} {f : MapU} {R : Rows} {a b : U}
    (d : Frame S f R a b) (h : Semi (onRange S f) (range f)) : CrossI S R := by
  rintro i p j q k w z v ⟨l,r⟩
  rcases min_lt_iff.mp l with m|m
  · exact d.no_cross h p q w v m r
  exact d.no_cross h q p w v m (r.trans_eq (d.comp.s.comm _ _))

theorem Frame.sem_iff {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b) :
    Semi (onRange S f) (range f) ↔ D7 S R ∧ Dend S f R := by
  constructor
  · intro h
    have v := (cross_iff d).mpr ⟨d.cross_one h,d.cross_two h⟩
    refine ⟨v,(end_equiv d).mpr ⟨?_,?_⟩⟩
    · rintro _ ⟨i,p,rfl⟩ _ ⟨j,q,rfl⟩
      exact d.tip_closed v p q
    rintro _ ⟨i,p,rfl⟩ _ ⟨j,q,rfl⟩ _ ⟨k,r,rfl⟩
    exact h.2 _ (d.layout.tip p) _ (d.layout.tip q) _ (d.layout.tip r)
  exact fun h => d.sem_from h.1 h.2

def claim_10 : Prop :=
  ∀ S f R, Basic S f → Form f R → (Semi (onRange S f) (range f) ↔
    CrossI S R ∧ CrossII S R ∧ Dend S f R)

theorem prove_claim_10 : claim_10 := by
  intro S f R p t
  obtain ⟨a,b,d⟩ := make_frame p t.toLayout
  rw [d.sem_iff,cross_iff d,and_assoc]

def Conditional (S : Op) : Prop :=
  ∀ x y z, S x y = S x z → S x y < ⊤ → y = z

def claim_11 : Prop :=
  ∀ S : Op, Conorm S → S ⊥ ⊥ = ⊥ ∧ S ⊤ ⊤ = ⊤

theorem prove_claim_11 : claim_11 := fun _ s => ⟨s.one _,s.top _⟩

def claim_12 : Prop :=
  ∀ S : Op, Conorm S → Conditional S →
    ∀ x y z, y < z → min (S x y) (S x z) < ⊤ → S x y < S x z

theorem prove_claim_12 : claim_12 := by
  intro S s p x y z l m
  have h := s.mono (le_refl x) l.le
  rw [min_eq_left h] at m
  exact lt_of_le_of_ne h fun e => l.ne (p _ _ _ e m)

def claim_13 : Prop := ∀ S, Conorm S → Cont S → Arch S → Conditional S

theorem prove_claim_13 : claim_13 := by
  intro S s c a x y z e l
  have h := (arch_iff s c).mp a
  rcases lt_trichotomy y z with u|u|u
  · exact ((component_strict h bot_le bot_le u (e.symm.trans_lt l)).ne e).elim
  · exact u
  exact ((component_strict h bot_le bot_le u l).ne' e).elim

def claim_14 : Prop :=
  ∀ S : Op, Conorm S → Cont S → ∀ a, S a a = a ↔ ∀ x, S a x = max a x

theorem prove_claim_14 : claim_14 := by
  intro S s c a
  constructor
  · intro e x
    rcases le_total a x with u|u
    · rw [s.comm,idem_neutral s c e u,max_eq_right u]
    rw [max_eq_left u]
    exact le_antisymm ((s.mono le_rfl u).trans_eq e) (s.fst _ _)
  intro v
  exact (v a).trans (max_self _)

noncomputable def pseudo (f : MapU) (y : U) : U :=
  sSup {x | ((f x).val - y.val) * ((f ⊤).val - (f ⊥).val) < 0}

noncomputable def inverseDown (f : MapU) (y : U) := sSup {x | y < f x}

noncomputable def generalOp (S : Op) (f : MapU) : Op :=
  fun x y => pseudo f (S (f x) (f y))

def claim_15 : Prop :=
  ∀ f : MapU, (f ⊥ < f ⊤ → pseudo f = pinv f) ∧
    (f ⊤ < f ⊥ → pseudo f = inverseDown f) ∧ (f ⊥ = f ⊤ → ∀ y, pseudo f y = ⊥)

theorem prove_claim_15 : claim_15 := by
  intro f
  refine ⟨?_,?_,?_⟩
  · intro h
    funext y
    apply congrArg sSup
    ext x
    change ((f x).val - y.val) * ((f ⊤).val - (f ⊥).val) < 0 ↔ (f x).val < y.val
    have k : (f ⊥).val < (f ⊤).val := h
    rw [mul_neg_iff,sub_neg,sub_pos,sub_neg,sub_pos]
    grind
  · intro h
    funext y
    apply congrArg sSup
    ext x
    change ((f x).val - y.val) * ((f ⊤).val - (f ⊥).val) < 0 ↔ y.val < (f x).val
    have k : (f ⊤).val < (f ⊥).val := h
    rw [mul_neg_iff,sub_neg,sub_pos,sub_neg,sub_pos]
    grind
  intro h y
  unfold pseudo
  simp [h]

def claim_16 : Prop :=
  ∀ (S : Op) (f : MapU), (Monotone f ∨ Antitone f) → Increasing S → (∀ x y, S x y = S y x) →
    (∀ x y, generalOp S f x y = generalOp S f y x) ∧ Increasing (generalOp S f)

theorem prove_claim_16 : claim_16 := by
  intro S f h p c
  refine ⟨fun _ _ => congrArg _ (c _ _),?_⟩
  intro x y z w l r
  unfold generalOp
  rcases lt_trichotomy (f ⊥) (f ⊤) with q|q|q
  · have u := h.resolve_right fun j => q.not_ge (j bot_le)
    rw [(prove_claim_15 f).1 q]
    exact pinv_mono _ (p (u l) (u r))
  · rw [(prove_claim_15 f).2.2 q,(prove_claim_15 f).2.2 q]
  have u := h.resolve_left fun j => q.not_ge (j bot_le)
  rw [(prove_claim_15 f).2.1 q]
  exact sSup_le_sSup fun _ a => lt_of_le_of_lt (p (u l) (u r)) a

noncomputable def shortF (x : U) : U :=
  if x ≤ halfU then ⟨2*x.val/3,by
    constructor <;> linarith [x.property.1,x.property.2]⟩ else x

theorem short_strict : StrictMono shortF := by
  intro x y p
  unfold shortF
  split_ifs with a b e
  · change 2*x.val/3 < 2*y.val/3
    linarith [show x.val < y.val from p]
  · change 2*x.val/3 < y.val
    linarith [show x.val < y.val from p,x.property.1]
  · exact (a (p.le.trans e)).elim
  exact p

theorem short_range (x : U) : x ∈ range shortF ↔ x ≤ third ∨ halfU < x := by
  constructor
  · rintro ⟨t,rfl⟩
    unfold shortF
    split_ifs with h
    · left
      change 2*t.val/3 ≤ 1/3
      linarith [show t.val ≤ 1/2 from h]
    exact Or.inr (not_le.mp h)
  rintro (p|p)
  · have l : x.val ≤ 1/3 := p
    let t : U := ⟨3*x.val/2,by constructor <;> linarith [x.property.1]⟩
    have v : t ≤ halfU := by change 3*x.val/2 ≤ 1/2; linarith
    refine ⟨t,?_⟩
    unfold shortF
    rw [ite_eq_left v]
    apply Subtype.ext
    change 2*(3*x.val/2)/3 = x.val
    ring
  exact ⟨x,ite_eq_right p.not_ge⟩

theorem short_gap : range shortF ∩ Icc third halfU = {third} := by
  ext x
  rw [mem_inter_iff,short_range,mem_Icc,mem_singleton_iff]
  have : third < halfU := by change (1:ℝ)/3 < 1/2;norm_num
  grind

def claim_17 : Prop :=
  ∃ (S : Op) (f : MapU), Conorm S ∧ Cont S ∧ StrictMono f ∧
    ¬ ∀ x y z, generalOp S f (generalOp S f x y) z = generalOp S f x (generalOp S f y z)

theorem prove_claim_17 : claim_17 := by
  refine ⟨plusU,shortF,plus_model.s,plus_model.c,short_strict,?_⟩
  have w : generalOp plusU shortF = generated plusU shortF := by
    unfold generalOp generated
    rw [(prove_claim_15 _).1 (short_strict bot_lt_top)]
  rw [w,← sem_iff short_strict]
  intro g
  let v : U := ⟨1/6,by norm_num,by norm_num⟩
  have h : v ∈ range shortF := (short_range _).mpr (Or.inl (by
    change (1:ℝ)/6 ≤ 1/3;norm_num))
  have p : third ∈ range shortF := (short_range _).mpr (Or.inl le_rfl)
  have q : plusU v v = third := by
    apply Subtype.ext
    change min (1:ℝ) (1/6+1/6) = 1/3
    norm_num
  have r : plusU third v = halfU := by
    apply Subtype.ext
    change min (1:ℝ) (1/3+1/6) = 1/2
    norm_num
  have t : plusU third third = twoThirds := by
    apply Subtype.ext
    change min (1:ℝ) (1/3+1/3) = 2/3
    norm_num
  have z : twoThirds ∈ range shortF :=
    (short_range _).mpr (Or.inr (by change (1:ℝ)/2 < 2/3;norm_num))
  have k : retractU shortF halfU = third :=
    ret_single short_strict short_gap ⟨by change (1:ℝ)/3 ≤ 1/2;norm_num,le_rfl⟩
  have e := g.2 _ p _ h _ h
  unfold onRange at e
  rw [r,k,r,k,q,ret_mem short_strict p,t,ret_mem short_strict z] at e
  exact third_lt.ne e

def claim_18 : Prop :=
  ∀ (M : Set U) (x : U), MinusAcc M x ↔
    ∃ u : ℕ → U, StrictMono u ∧ Tendsto u atTop (𝓝 x) ∧ ∀ n, u n ∈ M

theorem prove_claim_18 : claim_18 := by
  intro M x
  constructor
  · rintro ⟨l,p⟩
    have s : IsLUB (M ∩ Iio x) x := by
      refine ⟨fun _ h => le_of_lt h.2,?_⟩
      intro y h
      by_contra! v
      obtain ⟨z,q,r,u⟩ := p y v
      exact r.not_ge (h (show z ∈ M ∩ Iio x from ⟨q,u⟩))
    obtain ⟨z,q,_,r⟩ := p ⊥ l
    obtain ⟨u,v,_,w,b⟩ := s.exists_seq_strictMono_tendsto_of_notMem
      (fun m => lt_irrefl x m.2) ⟨z,q,r⟩
    exact ⟨u,v,w,fun n => (b n).1⟩
  rintro ⟨u,v,w,p⟩
  have l (n : ℕ) : u n < x :=
    (v (Nat.lt_succ_self n)).trans_le (ge_of_tendsto w
      ((eventually_ge_atTop (n+1)).mono fun _ k => v.monotone k))
  refine ⟨bot_lt_of_lt (l 0),?_⟩
  intro y r
  obtain ⟨n,q⟩ := (w.eventually (lt_mem_nhds r)).exists
  exact ⟨_,p n,q,l n⟩

def claim_19 : Prop :=
  ∀ (M : Set U) (x : U), PlusAcc M x ↔
    ∃ u : ℕ → U, StrictAnti u ∧ Tendsto u atTop (𝓝 x) ∧ ∀ n, u n ∈ M

theorem prove_claim_19 : claim_19 := by
  intro M x
  constructor
  · rintro ⟨l,p⟩
    have s : IsGLB (M ∩ Ioi x) x := by
      refine ⟨fun _ h => le_of_lt h.2,?_⟩
      intro y h
      by_contra! v
      obtain ⟨z,q,r,u⟩ := p y v
      exact u.not_ge (h (show z ∈ M ∩ Ioi x from ⟨q,r⟩))
    obtain ⟨z,q,r,_⟩ := p ⊤ l
    obtain ⟨u,v,_,w,b⟩ := s.exists_seq_strictAnti_tendsto_of_notMem
      (fun m => lt_irrefl x m.2) ⟨z,q,r⟩
    exact ⟨u,v,w,fun n => (b n).1⟩
  rintro ⟨u,v,w,p⟩
  have l (n : ℕ) : x < u n :=
    lt_of_le_of_lt (le_of_tendsto w ((eventually_ge_atTop (n+1)).mono
      fun _ k => v.antitone k)) (v (Nat.lt_succ_self n))
  refine ⟨lt_top_of_lt (l 0),?_⟩
  intro y r
  obtain ⟨n,q⟩ := (w.eventually (gt_mem_nhds r)).exists
  exact ⟨_,p n,l n,q⟩

noncomputable def gapAt (f : MapU) (t : U) : Triple := (low f t,f t,high f t)
def indexedGaps (f : MapU) : GroupU := {i | ∃ t, low f t < high f t ∧ i = gapAt f t}

theorem fibre_range {f : MapU} (h : StrictMono f) (x : U) :
    range f ∩ Icc (low f x) (high f x) = {f x} := by
  ext y
  constructor
  · rintro ⟨⟨z,rfl⟩,v⟩
    exact mem_singleton_iff.mpr (congrArg f ((pinv_f h z).symm.trans ((pinv_iff h _ _).mpr v)))
  intro p
  obtain rfl := mem_singleton_iff.mp p
  exact ⟨mem_range_self _,low_le h _,le_high h _⟩

theorem fibre_cover {f : MapU} (h : StrictMono f) {y : U} (p : y ∉ range f) :
    ∃ i ∈ indexedGaps f, y ∈ window i := by
  have q := (pinv_iff h (pinv f y) y).mp rfl
  have v := low_le h (pinv f y)
  have w := le_high h (pinv f y)
  have m : low f (pinv f y) < high f (pinv f y) := by
    by_contra! k
    exact p ⟨_,le_antisymm (w.trans (k.trans q.1)) (q.2.trans (k.trans v))⟩
  exact ⟨_,⟨_,m,rfl⟩,q⟩

def claim_20 : Prop :=
  ∀ f : MapU, StrictMono f → range f ≠ univ → Associated (range f) (indexedGaps f)

theorem prove_claim_20 : claim_20 := by
  intro f h p
  obtain ⟨x,m⟩ : ∃ x, x ∉ range f := by
    by_contra! k
    exact p (eq_univ_of_forall k)
  obtain ⟨i,q,_⟩ := fibre_cover h m
  apply gaps_of_cover h ⟨i,q⟩ ⟨x,m⟩ _ (fun _ => fibre_cover h)
  · rintro _ ⟨y,_,rfl⟩ _ ⟨z,_,rfl⟩ e
    exact congrArg _ (h.injective e)
  rintro _ ⟨t,l,rfl⟩
  exact ⟨l,fibre_range h _⟩

theorem Associated.covers' {M : Set U} {G : GroupU} (p : Associated M G) {x : U}
    (h : x ∉ M) : ∃ i ∈ G, x ∈ window i := by
  rcases p with ⟨e,_⟩|⟨_,q⟩
  · exact (h (e.symm ▸ mem_univ _)).elim
  exact q.covers x h

theorem Associated.same {M : Set U} {G : GroupU} (p : Associated M G)
    {i j : Triple} (hi : i ∈ G) (hj : j ∈ G) (e : i.2.1 = j.2.1) : i = j := by
  have a := (p.at hi).2
  have b := (p.at hj).2
  rcases p with ⟨_,rfl⟩|⟨_,q⟩
  · exact (mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm
  exact q.sep.elim hi hj (fun u => disjoint_left.mp u a (e.symm ▸ b))

theorem Associated.fibre {f : MapU} {G : GroupU} (h : StrictMono f) (p : Associated (range f) G)
    {i : Triple} (hi : i ∈ G) (x : U) : x ∈ window i ↔ retractU f x = i.2.1 := by
  refine ⟨fun u => ret_single h (p.reps _ hi) u,?_⟩
  intro v
  by_cases n : x ∈ range f
  · exact ((ret_mem h n).symm.trans v).symm ▸ (p.at hi).2
  obtain ⟨j,hj,w⟩ := p.covers' n
  have e := p.same hj hi ((ret_single h (p.reps _ hj) w).symm.trans v)
  exact e ▸ w

theorem Associated.endpoints {f : MapU} {G : GroupU} (h : StrictMono f)
    (p : Associated (range f) G) {i : Triple} (hi : i ∈ G) {t : U} (e : f t = i.2.1) :
    i.1 = low f t ∧ i.2.2 = high f t := by
  have wh (x : U) : x ∈ window i ↔ x ∈ Icc (low f t) (high f t) := by
    rw [Associated.fibre h p hi,← e]
    exact h.injective.eq_iff.trans (pinv_iff h _ _)
  have l := (p.at hi).2.1.trans (p.at hi).2.2
  have r := (low_le h t).trans (le_high h t)
  exact ⟨le_antisymm (((wh _).mpr ⟨le_rfl,r⟩).1) (((wh _).mp ⟨le_rfl,l⟩).1),
    le_antisymm (((wh _).mp ⟨l,le_rfl⟩).2) (((wh _).mpr ⟨r,le_rfl⟩).2)⟩

theorem Associated.recovers {f : MapU} {G : GroupU} (h : StrictMono f)
    (p : Associated (range f) G) {t : U} (l : low f t < high f t) :
    gapAt f t ∈ G := by
  have n : ∃ x ∈ Icc (low f t) (high f t), x ∉ range f := by
    by_contra! k
    have a : low f t ∈ range f ∩ Icc (low f t) (high f t) :=
      ⟨k _ ⟨le_rfl,l.le⟩,le_rfl,l.le⟩
    have b : high f t ∈ range f ∩ Icc (low f t) (high f t) :=
      ⟨k _ ⟨l.le,le_rfl⟩,l.le,le_rfl⟩
    rw [fibre_range h] at a b
    exact l.ne ((mem_singleton_iff.mp a).trans (mem_singleton_iff.mp b).symm)
  obtain ⟨x,q,r⟩ := n
  obtain ⟨i,v,w⟩ := p.covers' r
  have e : f t = i.2.1 :=
    (ret_single h (fibre_range h t) q).symm.trans (ret_single h (p.reps _ v) w)
  have a := Associated.endpoints h p v e
  have eq : i = gapAt f t := Prod.ext a.1 (Prod.ext e.symm a.2)
  exact eq ▸ v

def claim_21 : Prop :=
  ∀ f : MapU, StrictMono f →
    (∀ x, ⊥ < x → Tendsto f (𝓝[<] x) (𝓝 (low f x))) ∧
    (∀ x, x < ⊤ → Tendsto f (𝓝[>] x) (𝓝 (high f x))) ∧
    low f ⊥ = ⊥ ∧ high f ⊤ = ⊤

theorem prove_claim_21 : claim_21 := by
  intro f h
  refine ⟨?_,?_,by simp [low],by simp [high]⟩
  · intro x l
    have := nhdsLT_neBot_of_exists_lt (show ∃ z, z < x from ⟨_,l⟩)
    simpa only [h.monotone.leftLim_eq_sSup,low] using h.monotone.tendsto_leftLim x
  intro x l
  have := nhdsGT_neBot_of_exists_gt (show ∃ z, x < z from ⟨_,l⟩)
  simpa only [h.monotone.rightLim_eq_sInf,high] using h.monotone.tendsto_rightLim x

def claim_22 : Prop :=
  ∀ (M : Set U) G, Associated M G →
    (M \ middle G)ᶜ = {x | ∃ i ∈ G, x ∈ window i} ∧ (middle G).Nonempty ∧
    ∀ i ∈ G, M ∩ window i = {i.2.1} ∧ middle G ∩ window i = {i.2.1}

theorem prove_claim_22 : claim_22 := by
  intro M G a
  refine ⟨?_,?_,?_⟩
  · ext x
    constructor
    · intro p
      by_cases v : x ∈ M
      · have k : x ∈ middle G := by_contra fun l => p ⟨v,l⟩
        obtain ⟨i,q,rfl⟩ := k
        exact ⟨i,q,(a.at q).2⟩
      exact a.covers' v
    rintro ⟨i,h,t⟩ ⟨m,n⟩
    have z : x ∈ M ∩ window i := ⟨m,t⟩
    rw [a.reps _ h] at z
    exact n ⟨i,h,(mem_singleton_iff.mp z).symm⟩
  · have u : G.Nonempty := by
      rcases a with ⟨_,rfl⟩|⟨_,q⟩
      · exact singleton_nonempty _
      exact q.ne
    exact u.image _
  intro i h
  refine ⟨a.reps _ h,Set.Subset.antisymm ?_ ?_⟩
  · rw [← a.reps _ h]
    exact fun _ z => ⟨a.sub z.1,z.2⟩
  exact singleton_subset_iff.mpr ⟨⟨i,h,rfl⟩,(a.at h).2⟩

theorem acc_low {f : MapU} (h : StrictMono f) {x : U} (l : ⊥ < low f x) :
    MinusAcc (range f) (low f x) := by
  refine ⟨l,?_⟩
  intro y p
  obtain ⟨_,⟨z,q,rfl⟩,v⟩ := lt_sSup_iff.mp p
  exact ⟨_,mem_range_self _,v,lt_low h q⟩

theorem acc_high {f : MapU} (h : StrictMono f) {x : U} (l : high f x < ⊤) :
    PlusAcc (range f) (high f x) := by
  refine ⟨l,?_⟩
  intro y p
  obtain ⟨_,⟨z,q,rfl⟩,v⟩ := sInf_lt_iff.mp p
  exact ⟨_,mem_range_self _,high_lt h q,v⟩

def claim_23 : Prop :=
  ∀ (f : MapU) G, StrictMono f → Associated (range f) G → ∀ i ∈ G,
    (⊥ < i.1 → MinusAcc (range f) i.1) ∧ (i.2.2 < ⊤ → PlusAcc (range f) i.2.2)

theorem prove_claim_23 : claim_23 := by
  intro f G h p i v
  obtain ⟨t,e⟩ := (p.at v).1
  have w := Associated.endpoints h p v e
  rw [w.1,w.2]
  exact ⟨acc_low h,acc_high h⟩

def claim_24 : Prop :=
  ∀ (f : MapU) G, StrictMono f → Associated (range f) G →
    ((range f \ middle G) ∩ Ioo ⊥ ⊤) = {x | MinusAcc (range f) x ∧ PlusAcc (range f) x}

theorem prove_claim_24 : claim_24 := by
  intro f G h p
  ext x
  constructor
  · rintro ⟨⟨⟨t,rfl⟩,n⟩,l,r⟩
    have e : high f t ≤ low f t :=
      le_of_not_gt fun k => n ⟨_,Associated.recovers h p k,rfl⟩
    have a : low f t = f t := le_antisymm (low_le h _) ((le_high h _).trans e)
    have b : high f t = f t := le_antisymm (e.trans (low_le h _)) (le_high h _)
    refine ⟨?_,?_⟩
    · rw [← a] at l ⊢
      exact acc_low h l
    rw [← b] at r ⊢
    exact acc_high h r
  rintro ⟨u,v⟩
  refine ⟨?_,u.1,v.1⟩
  by_contra k
  have w : x ∈ (range f \ middle G)ᶜ := k
  rw [(prove_claim_22 _ _ p).1] at w
  obtain ⟨i,q,l,r⟩ := w
  rcases p with ⟨_,rfl⟩|⟨_,g⟩
  · obtain rfl := mem_singleton_iff.mp q
    exact v.1.not_ge l
  have m := g.good i q
  have one (y : U) (p₁ : y ∈ range f) (p₂ : i.1 ≤ y) (p₃ : y ≤ i.2.2) : y = i.2.1 :=
    mem_singleton_iff.mp ((m.2) ▸ (show y ∈ range f ∩ window i from ⟨p₁,p₂,p₃⟩))
  rcases lt_or_eq_of_le l with t|t
  · obtain ⟨y,a,b,c⟩ := u.2 _ t
    obtain ⟨z,d,e,k⟩ := u.2 _ c
    exact e.ne ((one _ a b.le (c.le.trans r)).trans
      (one _ d (b.le.trans e.le) (k.le.trans r)).symm)
  obtain ⟨y,a,b,c⟩ := v.2 _ (t.symm.trans_lt m.1)
  obtain ⟨z,d,e,k⟩ := v.2 _ b
  exact k.ne ((one _ d (l.trans e.le) (k.le.trans c.le)).trans
    (one _ a (l.trans b.le) c.le).symm)

def claim_25 : Prop :=
  ∀ (f : MapU) G, StrictMono f → Associated (range f) G →
    (∀ x ∈ range f, retractU f x = x) ∧
    (∀ i ∈ G, ∀ x ∈ window i, retractU f x = i.2.1) ∧
    ∀ y, range f ∩ Icc (sSup (Iic y ∩ range f)) (sInf (Ici y ∩ range f)) = {retractU f y}

theorem prove_claim_25 : claim_25 := by
  intro f G h p
  refine ⟨fun _ => ret_mem h,fun _ q x => (Associated.fibre h p q x).mp,?_⟩
  intro y
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,l,r⟩
    apply mem_singleton_iff.mpr
    apply congrArg f
    apply le_antisymm
    · apply (le_pinv h _ _).mpr
      apply sSup_le
      rintro _ ⟨z,m,rfl⟩
      exact le_of_not_gt fun k => (h (show z < t from m)).not_ge
        (r.trans (sInf_le (show f z ∈ Ici y ∩ range f from ⟨k.le,mem_range_self _⟩)))
    apply (pinv_le h _ _).mpr
    apply le_sInf
    rintro _ ⟨z,m,rfl⟩
    exact le_of_not_gt fun k => (h (show t < z from m)).not_ge
      ((le_sSup (show f z ∈ Iic y ∩ range f from ⟨k.le,mem_range_self _⟩)).trans l)
  intro q
  obtain rfl := mem_singleton_iff.mp q
  exact ⟨⟨_,rfl⟩,sSup_le fun _ w => le_ret h w.2 w.1,le_sInf fun _ w => ret_le h w.2 w.1⟩

def claim_26 : Prop :=
  ∀ (f : MapU) (S : Op), StrictMono f →
    (∀ x ∈ range f, ∀ y ∈ range f,
      f (generated S f (pinv f x) (pinv f y)) = onRange S f x y) ∧
    (Semi (onRange S f) (range f) ↔ ∀ x y z,
      generated S f (generated S f x y) z = generated S f x (generated S f y z))

theorem prove_claim_26 : claim_26 := by
  intro f S h
  refine ⟨?_,sem_iff h S⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [pinv_f h,pinv_f h]
  rfl

def claim_27 : Prop :=
  ∀ (f : MapU) (S : Op) G, StrictMono f → Associated (range f) G → ∀ x y,
    (S x y ∈ range f → onRange S f x y = S x y) ∧
    ∀ i ∈ G, S x y ∈ window i → onRange S f x y = i.2.1

theorem prove_claim_27 : claim_27 := by
  intro f S G h p x y
  exact ⟨ret_mem h,fun i v => (Associated.fibre h p v _).mp⟩

theorem ret_left {f : MapU} (h : StrictMono f) {x y : U} (p : MinusAcc (range f) x)
    (v : y < x) : retractU f y < x := by
  obtain ⟨z,q,m,n⟩ := p.2 _ v
  exact (ret_le h q m.le).trans_lt n

theorem ret_right {f : MapU} (h : StrictMono f) {x y : U} (p : PlusAcc (range f) x)
    (v : x < y) : x < retractU f y := by
  obtain ⟨z,q,m,n⟩ := p.2 _ v
  exact m.trans_le (le_ret h q n.le)

def claim_28 : Prop :=
  ∀ (f : MapU) (S : Op), StrictMono f → ∀ x y z,
    (z ∈ range f → S x y ≤ z → onRange S f x y ≤ z) ∧
    (z ∈ range f → z ≤ S x y → z ≤ onRange S f x y) ∧
    (MinusAcc (range f) z → S x y < z → onRange S f x y < z) ∧
    (PlusAcc (range f) z → z < S x y → z < onRange S f x y)

theorem prove_claim_28 : claim_28 := by
  intro f S h x y z
  exact ⟨ret_le h,le_ret h,ret_left h,ret_right h⟩

def claim_29 : Prop :=
  ∀ (f g : MapU), StrictMono f → StrictMono g → range f = range g →
    retractU f = retractU g ∧ ∀ S, onRange S f = onRange S g

theorem prove_claim_29 : claim_29 := by
  intro f g h k e
  have r : retractU f = retractU g := by
    funext x
    have a : ∃ G, Associated (range f) G := by
      by_cases p : range f = univ
      · exact ⟨_,Or.inl ⟨p,rfl⟩⟩
      exact ⟨_,prove_claim_20 _ h p⟩
    obtain ⟨G,v⟩ := a
    have u := (prove_claim_25 f G h v).2.2 x
    rw [e,(prove_claim_25 g G k (e ▸ v)).2.2 x] at u
    exact singleton_eq_singleton_iff.mp u.symm
  exact ⟨r,fun S => by unfold onRange;rw [r]⟩

def claim_30 : Prop :=
  ∀ (S : Op) (f : MapU), Conorm S → Cont S → StrictMono f →
    (BConorm (generated S f) ↔ IdOrigin S f ∧ Semi (onRange S f) (range f))

theorem prove_claim_30 : claim_30 := fun _ _ s c h => bconorm_iff s c h

def claim_31 : Prop :=
  ∀ S f G, Associated (range f) G →
    (D5 S f G → D2 S f G) ∧ (D2 S f G → D1 S f G) ∧
    ((∀ i ∈ G, i.2.1 ≠ f ⊥ → i.1 = i.2.1) → (D2 S f G ↔ D1 S f G))

theorem prove_claim_31 : claim_31 := by
  intro S f G p
  refine ⟨fun v x q => v _ (Or.inl q),d21 p,fun w => ⟨d21 p,?_⟩⟩
  rintro u x q y ⟨i,k,l,v⟩
  have e := le_antisymm v.2 ((w _ k l).ge.trans v.1)
  exact u x q y ⟨⟨i,k,e.symm⟩,notMem_singleton_iff.mpr (e ▸ l)⟩

theorem gap_lo {f : MapU} {G : GroupU} (h : StrictMono f) (p : Associated (range f) G)
    {i : Triple} (v : i ∈ G) (e : i.2.1 ≠ f ⊥) : origin f < i.1 := by
  obtain ⟨t,q⟩ := (p.at v).1
  have r : ⊥ < t := lt_of_le_of_ne bot_le fun z => e (q.symm.trans (congrArg _ z.symm))
  rw [(Associated.endpoints h p v q).1]
  exact high_low h r

theorem avoid_segment {S : Op} {f : MapU} {G : GroupU} (c : Cont S)
    (p : Associated (range f) G) (d : D2 S f G)
    {x z : U} (q : x ∈ range f \ {⊤}) {i : Triple} (v : i ∈ G) (e : i.2.1 ≠ f ⊥)
    (l : S x i.1 ≤ z) (r : z ≤ S x i.2.1) : z ∉ range f \ middle G := by
  have w : Continuous (S x) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,h,rfl⟩ := intermediate_value_Icc (p.at v).2.1 w.continuousOn
    (show z ∈ Icc (S x i.1) (S x i.2.1) from ⟨l,r⟩)
  exact d _ q _ ⟨_,v,e,h⟩

def claim_32 : Prop :=
  ∀ (S : Op) (f : MapU) G, StrictMono f → Associated (range f) G → Conorm S → Cont S →
    (D2 S f G ↔ D5 S f G)

theorem prove_claim_32 : claim_32 := by
  intro S f G h p s c
  refine ⟨?_,(prove_claim_31 S f G p).1⟩
  rintro d x (q|⟨i,u,m,k⟩) y w
  · exact d _ q _ w
  obtain ⟨j,v,n,r⟩ := w
  rcases le_or_gt (S i.1 j.2.1) (S x y) with t|t
  · by_cases o : j.2.1 = ⊤
    · rw [o,s.last] at t
      exact fun z => z.2 ⟨j,v,o.trans (top_unique t).symm⟩
    rw [s.comm] at t
    exact avoid_segment c p d ⟨(p.at v).1,notMem_singleton_iff.mpr o⟩ u m t
      ((s.mono k.2 r.2).trans_eq (s.comm _ _))
  have a := (prove_claim_23 f G h p i u).1 (bot_lt_of_lt (gap_lo h p u m))
  obtain ⟨z,l,g,b⟩ := (prove_claim_18 _ _).mp a
  have j' : Continuous (fun a => S a j.2.1) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨w,e⟩ := (((j'.tendsto _).comp g).eventually (lt_mem_nhds t)).exists
  have o : z w < i.1 := (l (Nat.lt_succ_self w)).trans_le
    (ge_of_tendsto g ((eventually_ge_atTop (w+1)).mono fun _ t' => l.monotone t'))
  exact avoid_segment c p d ⟨b _,notMem_singleton_iff.mpr (lt_top_of_lt o).ne⟩ v n
    (s.mono (o.le.trans k.1) r.1) e.le

def claim_33 : Prop :=
  ∀ f, StrictMono f → (A0 f ↔ ∃ b ∈ Ioo (origin f) ⊤, Ioc (origin f) b ⊆ range f)

theorem prove_claim_33 : claim_33 := by
  intro f h
  refine ⟨full_interval h,?_⟩
  rintro ⟨b,v,p⟩ k
  obtain ⟨x,n,q,r⟩ := k.2 b v.1
  exact n (p ⟨q,r.le⟩)

structure Inside (S : Op) (f : MapU) (G : GroupU) (a b : U) : Prop where
  h : StrictMono f
  gaps : Associated (range f) G
  k : Component S a b
  start : origin f = a
  interior : ∀ x ∈ Ioo (⊥:U) ⊤, f x ∈ Ioo a b

theorem find_inside {S : Op} {f : MapU} {G : GroupU} (h : StrictMono f)
    (g : Associated (range f) G) (p : IdOrigin S f) (v : Single S f) :
    ∃ a b, Inside S f G a b := by
  obtain ⟨a,b,k,w⟩ := v
  have l : a ≤ origin f := by
    apply le_sInf
    rintro _ ⟨x,u,rfl⟩
    obtain ⟨t,r,s⟩ := exists_between (show ⊥ < x from u)
    exact ((w t ⟨r,lt_top_of_lt s⟩).1.trans (h s)).le
  have r := (origin_lt h half_pos).trans (w halfU ⟨half_pos,half_lt⟩).2
  exact ⟨a,b,h,g,k,le_antisymm (le_of_not_gt fun m => k.gap _ m r p) l,w⟩

theorem Inside.bounds {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) {i : Triple} (u : i ∈ G)
    (m : i.2.1 ≠ f ⊥) (l : i.2.2 < ⊤) :
    a < i.1 ∧ i.1 < i.2.2 ∧ i.2.2 < b := by
  have k := d.gaps
  obtain ⟨x,e⟩ := (k.at u).1
  have q := (Associated.endpoints d.h k u e).2
  have t : x < ⊤ := lt_of_le_of_ne le_top fun z => l.ne
    (q.trans (z.symm ▸ (prove_claim_21 _ d.h).2.2.2))
  obtain ⟨y,p,r⟩ := exists_between t
  have v := (high_lt d.h p).trans (d.interior y ⟨bot_lt_of_lt p,r⟩).2
  refine ⟨d.start.ge.trans_lt (gap_lo d.h k u m),?_,q.trans_lt v⟩
  rcases k with ⟨_,w⟩|⟨_,w⟩
  · rw [w] at u
    obtain rfl := mem_singleton_iff.mp u
    exact (lt_irrefl _ l).elim
  exact (w.good i u).1

theorem Inside.plus {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) : PlusAcc (range f) a := by
  rw [← d.start]
  exact acc_high d.h (d.start.trans_lt (lt_top_of_lt d.k.lt))

theorem PlusAcc.near {M : Set U} {x : U} (h : PlusAcc M x) {P : U → Prop}
    (p : ∀ᶠ t in 𝓝 x, P t) : ∃ t ∈ M, x < t ∧ P t := by
  obtain ⟨u,v,w,k⟩ := (prove_claim_19 M x).mp h
  obtain ⟨i,q⟩ := (w.eventually p).exists
  exact ⟨_,k i,lt_of_le_of_lt (le_of_tendsto w
    ((eventually_ge_atTop (i+1)).mono fun _ t => v.antitone t)) (v (Nat.lt_succ_self i)),q⟩

theorem MinusAcc.near {M : Set U} {x : U} (h : MinusAcc M x) {P : U → Prop}
    (p : ∀ᶠ t in 𝓝 x, P t) : ∃ t ∈ M, t < x ∧ P t := by
  obtain ⟨u,v,w,k⟩ := (prove_claim_18 M x).mp h
  obtain ⟨i,q⟩ := (w.eventually p).exists
  exact ⟨_,k i,(v (Nat.lt_succ_self i)).trans_le (ge_of_tendsto w
    ((eventually_ge_atTop (i+1)).mono fun _ t => v.monotone t)),q⟩

theorem Inside.limit {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) {x : U} (p : a ≤ x) : Tendsto (S x) (𝓝 a) (𝓝 x) := by
  have g : Continuous (S x) := d.k.c.comp (continuous_const.prodMk continuous_id)
  simpa only [d.k.right_unit p] using g.tendsto a

theorem Inside.d0 {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) (h : Semi (onRange S f) (range f)) : D0 f G := by
  intro i u m l
  have s := d.k.s
  have j := d.bounds u m l
  have k := d.gaps.at u
  have e := prove_claim_23 f G d.h d.gaps i u
  have left := e.1 (bot_lt_of_lt j.1)
  refine lt_of_le_of_ne k.2.2 ?_
  intro eq
  obtain ⟨x,hx,tx,vx⟩ := d.plus.near ((d.limit j.1.le).eventually (gt_mem_nhds j.2.1))
  have w := d.k.progress tx j.1.le (j.2.1.trans j.2.2)
  rw [s.comm] at w
  have q : Continuous (S x) := d.k.c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,hy,ty,vy⟩ := left.near ((q.tendsto _).eventually (lt_mem_nhds w))
  have r : onRange S f x y = i.2.1 := ret_single d.h (d.gaps.reps i u)
    ⟨vy.le,(s.mono le_rfl ty.le).trans ((s.comm _ _).le.trans vx.le)⟩
  have gy : S y a < i.1 := by
    rcases le_total a y with ha|ha
    · exact (d.k.right_unit ha).trans_lt ty
    exact (s.mono ha le_rfl).trans_lt (d.k.lid.trans_lt j.1)
  have cy : Continuous (S y) := d.k.c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,hz,tz,vz⟩ := d.plus.near ((cy.tendsto _).eventually (gt_mem_nhds gy))
  have a₁ : i.2.2 < onRange S f i.2.2 z :=
    ret_right d.h (e.2 l) (d.k.progress tz (j.1.le.trans j.2.1.le) j.2.2)
  have b₁ : onRange S f x (onRange S f y z) ≤ i.2.1 := by
    have k' : onRange S f y z < i.1 := ret_left d.h left vz
    have v : S x (onRange S f y z) ≤ i.2.2 :=
      (s.mono le_rfl k'.le).trans ((s.comm _ _).le.trans vx.le)
    exact (ret_mono d.h v).trans_eq (ret_single d.h (d.gaps.reps _ u) ⟨j.2.1.le,le_rfl⟩)
  rw [← h.2 _ hx _ hy _ hz,r,eq] at b₁
  exact a₁.not_ge b₁

theorem Inside.free {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) {x : U} (p : x ∈ range f \ middle G) (l : x < ⊤) :
    a ≤ x ∧ PlusAcc (range f) x := by
  obtain ⟨⟨t,rfl⟩,n⟩ := p
  have g : high f t ≤ low f t :=
    le_of_not_gt fun v => n ⟨_,Associated.recovers d.h d.gaps v,rfl⟩
  have e := le_antisymm (g.trans (low_le d.h t)) (le_high d.h t)
  have b₁ : a ≤ f t := by
    rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ t) with w|w
    · subst t
      exact d.start.ge.trans e.le
    exact d.start.ge.trans (origin_lt d.h w).le
  refine ⟨b₁,?_⟩
  rw [← e] at l ⊢
  exact acc_high d.h l

theorem Inside.d3 {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) (h : Semi (onRange S f) (range f)) : D3 S f G := by
  rintro x px y py i u m l e
  have s := d.k.s
  have k := d.gaps.at u
  have b₁ := d.bounds u m l
  have w := d.d0 h i u m l
  have hy := (s.snd x y).trans_eq e
  have f' := d.free py (hy.trans_lt l)
  have hx : a < x := by
    by_contra! p
    have q := (s.mono p (le_refl y)).trans_eq (d.k.left_unit f'.1)
    have t : y ∈ range f ∩ window i :=
      ⟨py.1,b₁.2.1.le.trans (e.ge.trans q),hy⟩
    rw [d.gaps.reps _ u] at t
    exact w.not_ge ((e.ge.trans q).trans_eq (mem_singleton_iff.mp t))
  obtain ⟨z,pz,vz,qz⟩ := d.plus.near
    ((d.limit (b₁.1.le.trans k.2.1)).eventually (gt_mem_nhds w))
  have v : y < onRange S f y z :=
    ret_right d.h f'.2 (d.k.progress vz f'.1 (hy.trans_lt b₁.2.2))
  have o : i.2.2 < S x (onRange S f y z) :=
    lt_of_not_ge fun j => (component_strict d.k hx.le f'.1 v (j.trans_lt b₁.2.2)).not_ge
      (j.trans_eq e.symm)
  have r : i.2.2 < onRange S f x (onRange S f y z) :=
    ret_right d.h ((prove_claim_23 _ _ d.h d.gaps i u).2 l) o
  have m₁ : onRange S f x y = i.2.1 := ret_single d.h (d.gaps.reps _ u)
    ⟨b₁.2.1.le.trans_eq e.symm,e.le⟩
  have m₂ : onRange S f i.2.1 z = i.2.1 := ret_single d.h (d.gaps.reps _ u)
    ⟨k.2.1.trans (s.fst _ _),qz.le⟩
  rw [← h.2 _ px _ py.1 _ pz,m₁,m₂] at r
  exact w.not_ge r.le

theorem Inside.free_lt {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) {x : U} (p : x ∈ range f \ middle G) (l : x < ⊤) : x < b := by
  obtain ⟨y,⟨t,rfl⟩,u,_⟩ := (d.free p l).2.2 ⊤ l
  obtain ⟨z,q,r⟩ := (d.free p l).2.2 _ u
  obtain ⟨w,rfl⟩ := q
  have g := d.h.lt_iff_lt.mp r.2
  have k := (d.free p l).1.trans_lt r.1
  have w' := d.h.lt_iff_lt.mp (((le_high d.h ⊥).trans d.start.le).trans_lt k)
  exact r.1.trans (d.interior w ⟨w',lt_top_of_lt g⟩).2

theorem Inside.hit_one {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) (h : Semi (onRange S f) (range f))
    {x : U} (p : x ∈ range f) {i : Triple} (u : i ∈ G) (m : i.2.1 ≠ f ⊥)
    (v : S x i.2.1 ∈ range f \ middle G) : S x i.2.1 = ⊤ := by
  by_contra n
  have s := d.k.s
  have c := d.gaps.at u
  have l := lt_of_le_of_ne le_top n
  have b' := d.free_lt v l
  have q := d.free v l
  have g : i.2.1 < i.2.2 := by
    rcases eq_or_lt_of_le (le_top : i.2.2 ≤ ⊤) with e|e
    · exact ((s.snd _ _).trans_lt l).trans_eq e.symm
    exact d.d0 h i u m e
  have z := ((gap_lo d.h d.gaps u m).le.trans c.2.1)
  obtain ⟨t,w,r,k⟩ := d.plus.near ((d.limit (d.start.ge.trans z)).eventually (gt_mem_nhds g))
  have j : onRange S f i.2.1 t = i.2.1 :=
    ret_single d.h (d.gaps.reps _ u) ⟨c.2.1.trans (s.fst _ _),k.le⟩
  have r' : onRange S f x i.2.1 = S x i.2.1 := ret_mem d.h v.1
  have w' := h.2 x p _ c.1 t w
  rw [j,r'] at w'
  exact (ret_right d.h q.2 (d.k.progress r q.1 b')).ne w'.symm

theorem Inside.hit_two {S : Op} {f : MapU} {G : GroupU} {a b : U}
    (d : Inside S f G a b) (h : Semi (onRange S f) (range f))
    {x y : U} (p : x ∈ range f) (q : y ∈ initial f G)
    (v : S x y ∈ range f \ middle G) : S x y = ⊤ := by
  obtain ⟨i,u,m,g⟩ := q
  by_contra n
  have s := d.k.s
  have l := lt_of_le_of_ne le_top n
  have t := d.free v l
  have k : S x y < S x i.2.1 := by
    refine lt_of_le_of_ne (s.mono le_rfl g.2) ?_
    intro e
    exact n (e.trans (d.hit_one h p u m (e ▸ v)))
  obtain ⟨z,pz,qz,rz⟩ := t.2.2 _ k
  obtain ⟨w,pw,qw,rw'⟩ := t.2.2 _ qz
  obtain ⟨b',pb,gb,wb⟩ := d.plus.near ((d.limit t.1).eventually (gt_mem_nhds qw))
  have a' := d.start.ge.trans_lt (gap_lo d.h d.gaps u m)
  have z' := d.k.progress gb a'.le ((g.1.trans (s.snd x y)).trans_lt (d.free_lt v l))
  have ct : Continuous (fun r => S r b') := d.k.c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t',pt,lt',vt⟩ := ((prove_claim_23 _ _ d.h d.gaps i u).1 (bot_lt_of_lt a')).near
    ((ct.tendsto _).eventually (lt_mem_nhds z'))
  have k' : i.2.1 ≤ onRange S f t' b' :=
    (ret_single d.h (d.gaps.reps _ u) (show i.1 ∈ window i from
      ⟨le_refl _,(d.gaps.at u).2.1.trans (d.gaps.at u).2.2⟩)).ge.trans (ret_mono d.h vt.le)
  have j : onRange S f x t' ≤ S x y := ret_le d.h v.1 (s.mono le_rfl (lt'.le.trans g.1))
  have e : onRange S f (onRange S f x t') b' ≤ w :=
    ret_le d.h pw ((s.mono j le_rfl).trans wb.le)
  rw [h.2 _ p _ pt _ pb] at e
  exact rw'.not_ge ((le_ret d.h pz (rz.le.trans (s.mono le_rfl k'))).trans e)

def Main3 (S : Op) (f : MapU) (G : GroupU) :=
  Associated (range f) G ∧ Conorm S ∧ Cont S ∧ StrictMono f ∧ IdOrigin S f ∧ Single S f ∧
  Semi (onRange S f) (range f)

theorem Main3.inside {S : Op} {f : MapU} {G : GroupU} (p : Main3 S f G) :
    ∃ a b, Inside S f G a b := find_inside p.2.2.2.1 p.1 p.2.2.2.2.1 p.2.2.2.2.2.1

def claim_34 : Prop := ∀ S f G, Main3 S f G → D0 f G

theorem prove_claim_34 : claim_34 := by
  intro S f G p
  obtain ⟨_,_,d⟩ := p.inside
  exact d.d0 p.2.2.2.2.2.2

def claim_35 : Prop := ∀ S f G, Main3 S f G → D1 S f G

theorem jump_main {a : U} (l : a < ⊤) : Main3 (jumpS a) (jumpLift a) (jumpG a) := by
  obtain ⟨⟨s,c,h,u,_,v⟩,q,_⟩ := jump_complete l
  exact ⟨jump_associated l,s,c,h,u,v,q⟩

theorem refute_claim_35 : ¬ claim_35 :=
  fun p => jump_d1 half_lt (p _ _ _ (jump_main half_lt))

def claim_36 : Prop := ∀ S f G, Main3 S f G → D2 S f G

theorem refute_claim_36 : ¬ claim_36 :=
  fun v => refute_claim_35 fun S f G h => d21 h.1 (v S f G h)

def claim_37 : Prop := ∀ S f G, Main3 S f G → D3 S f G

theorem prove_claim_37 : claim_37 := by
  intro S f G p
  obtain ⟨_,_,d⟩ := p.inside
  exact d.d3 p.2.2.2.2.2.2

def claim_38 : Prop := ∀ S f G, Main3 S f G → D5 S f G

theorem refute_claim_38 : ¬ claim_38 :=
  fun v => refute_claim_36 fun S f G h => (prove_claim_31 S f G h.1).1 (v S f G h)

def claim_39 : Prop :=
  ∀ S f G, Main3 S f G → ∀ x ∈ range f, ∀ y ∈ initial f G,
    S x y ∈ range f \ middle G → S x y = ⊤

theorem prove_claim_39 : claim_39 := by
  intro S f G p
  obtain ⟨_,_,d⟩ := p.inside
  exact fun _ h _ k => d.hit_two p.2.2.2.2.2.2 h k

noncomputable def fifthU : U := ⟨1/5,by norm_num,by norm_num⟩
noncomputable def fifth2 : U := ⟨2/5,by norm_num,by norm_num⟩
noncomputable def fifth3 : U := ⟨3/5,by norm_num,by norm_num⟩
noncomputable def fifth4 : U := ⟨4/5,by norm_num,by norm_num⟩

noncomputable def r3 (x y z : U) (i : ℕ) := if i = 0 then x else if i = 1 then y else
  if i = 2 then z else ⊥

noncomputable def threeRows (a b c d e g : U) : Rows :=
  ⟨3,r3 a c e,r3 b d g,r3 b d g⟩

theorem r3_layout {f : MapU} {a b c d e g : U} (h : origin f = a)
    (p : a < b) (q : b < c) (r : c < d) (t : d < e) (u : e < g)
    (m : ∀ x, x ∈ range f ↔ x = f ⊥ ∨ x ∈ Ioc a b ∨ x ∈ Ioc c d ∨ x ∈ Ioc e g) :
    Layout f (threeRows a b c d e g) := by
  have v (l w : U) (x : U) (z : l < w) : x ∈ Ioo l w ∪ {w} ↔ x ∈ Ioc l w := by
    simp only [mem_union,mem_Ioo,mem_singleton_iff,mem_Ioc]
    grind
  have o (i) : (threeRows a b c d e g).live i ↔ i < 3 := by simp [Rows.live,threeRows]
  refine ⟨h.symm,?_,?_,?_,?_⟩
  · intro i k
    have l := (o _).mp k
    interval_cases i <;> exact ⟨by assumption,le_rfl⟩
  · intro i k
    have l : i < 2 := by have := (o _).mp k;omega
    interval_cases i
    · exact ⟨q,q.le⟩
    exact ⟨t,t.le⟩
  · intro i k
    rw [o] at k
    simp [threeRows,r3,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  intro x
  rw [m]
  have a₀ : x ∈ (threeRows a b c d e g).cell 0 ↔ x ∈ Ioc a b := v _ _ _ p
  have a₁ : x ∈ (threeRows a b c d e g).cell 1 ↔ x ∈ Ioc c d := v _ _ _ r
  have a₂ : x ∈ (threeRows a b c d e g).cell 2 ↔ x ∈ Ioc e g := v _ _ _ u
  apply or_congr_right
  constructor
  · rintro (k|k|k)
    · exact Or.inl ⟨0,(o 0).mpr (by decide),a₀.mpr k⟩
    · exact Or.inl ⟨1,(o 1).mpr (by decide),a₁.mpr k⟩
    exact Or.inl ⟨2,(o 2).mpr (by decide),a₂.mpr k⟩
  rintro (⟨i,k,j⟩|⟨k,_⟩)
  · have l := (o _).mp k
    interval_cases i
    · exact Or.inl (a₀.mp j)
    · exact Or.inr (Or.inl (a₁.mp j))
    exact Or.inr (Or.inr (a₂.mp j))
  exact (show 3 ≠ 0 by decide) k |>.elim

noncomputable def tripleF (x : U) : U :=
  ⟨if x.val ≤ 1/3 then 3*x.val/5 else if x.val ≤ 2/3 then (3*x.val+1)/5
    else (3*x.val+2)/5,by
    split_ifs <;> constructor <;> linarith [x.property.1,x.property.2]⟩

theorem triple_strict : StrictMono tripleF := by
  intro x y h
  change (tripleF x).val < (tripleF y).val
  unfold tripleF
  simp only
  split_ifs <;> linarith [show x.val < y.val from h]

theorem triple_bot : tripleF ⊥ = ⊥ := by
  apply Subtype.ext
  change (if (0:ℝ) ≤ 1/3 then 3*0/5 else if (0:ℝ) ≤ 2/3 then (3*0+1)/5 else (3*0+2)/5) = 0
  norm_num

theorem triple_range (x : U) : x ∈ range tripleF ↔
    x = tripleF ⊥ ∨ x ∈ Ioc ⊥ fifthU ∨ x ∈ Ioc fifth2 fifth3 ∨ x ∈ Ioc fifth4 ⊤ := by
  rw [triple_bot]
  have l := x.property.1
  have r := x.property.2
  rw [← Subtype.val_inj]
  change _ ↔ x.val = 0 ∨ 0 < x.val ∧ x.val ≤ 1/5 ∨ 2/5 < x.val ∧ x.val ≤ 3/5 ∨
    4/5 < x.val ∧ x.val ≤ 1
  constructor
  · rintro ⟨y,rfl⟩
    unfold tripleF at *
    simp only at *
    split_ifs at * <;> grind
  rintro (k|k|k|k)
  · exact ⟨⊥,triple_bot.trans (Subtype.ext k.symm)⟩
  · refine ⟨⟨5*x.val/3,by constructor <;> linarith [k.1,k.2]⟩,?_⟩
    apply Subtype.ext
    unfold tripleF
    simp only
    split_ifs <;> linarith [k.1,k.2]
  · refine ⟨⟨(5*x.val-1)/3,by constructor <;> linarith [k.1,k.2]⟩,?_⟩
    apply Subtype.ext
    unfold tripleF
    simp only
    split_ifs <;> linarith [k.1,k.2]
  refine ⟨⟨(5*x.val-2)/3,by constructor <;> linarith [k.1,k.2]⟩,?_⟩
  apply Subtype.ext
  unfold tripleF
  simp only
  split_ifs <;> linarith [k.1,k.2]

noncomputable def rowsF := threeRows ⊥ fifthU fifth2 fifth3 fifth4 ⊤

theorem triple_origin : origin tripleF = ⊥ ∧ A0 tripleF := by
  apply first_full triple_strict triple_bot (b := fifthU) (by change (0:ℝ) < 1/5;norm_num)
  exact fun x k => (triple_range x).mpr (Or.inr (Or.inl k))

theorem triple_layout : Layout tripleF rowsF := by
  apply r3_layout triple_origin.1 _ _ _ _ _ triple_range
  · change (0:ℝ) < 1/5;norm_num
  · change (1:ℝ)/5 < 2/5;norm_num
  · change (2:ℝ)/5 < 3/5;norm_num
  · change (3:ℝ)/5 < 4/5;norm_num
  change (4:ℝ)/5 < 1;norm_num

theorem triple_frame : Frame plusU tripleF rowsF ⊥ ⊤ :=
  ⟨triple_strict,triple_layout,plus_model,triple_origin.1,
   fun _ p => ⟨bot_lt_of_lt (triple_strict p.1),lt_top_of_lt (triple_strict p.2)⟩⟩

theorem rowsF_live (i : ℕ) : rowsF.live i ↔ i < 3 := by simp [Rows.live,rowsF,threeRows]

theorem rowsF_val {i : ℕ} (p : rowsF.live i) :
    (rowsF.a i).val = 2*i/5 ∧ (rowsF.b i).val = (2*i+1)/5 ∧ (rowsF.c i).val = (2*i+1)/5 := by
  have h := (rowsF_live _).mp p
  interval_cases i
  · change (0:ℝ) = _ ∧ (1:ℝ)/5 = _ ∧ (1:ℝ)/5 = _
    norm_num
  · change (2:ℝ)/5 = _ ∧ (3:ℝ)/5 = _ ∧ (3:ℝ)/5 = _
    norm_num
  change (4:ℝ)/5 = _ ∧ (1:ℝ) = _ ∧ (1:ℝ) = _
  norm_num

theorem triple_d7 : D7 plusU rowsF := by
  intro i p j q k r
  have g := rowsF_val p
  have h := rowsF_val q
  have t := rowsF_val r
  rcases le_or_gt k (i+j) with l|l
  · have w : (k:ℝ) ≤ i+j := by exact_mod_cast l
    left
    rw [le_min_iff]
    refine ⟨?_,?_,?_⟩
    all_goals
      change Subtype.val _ ≤ (plusU _ _).val
      rw [add_val,le_min_iff]
      refine ⟨(show ∀ x : U, x.val ≤ 1 from fun x => x.property.2) _,?_⟩
      linarith [g.1,g.2.1,h.1,h.2.1,t.1,t.2.1]
  right
  have w : (i:ℝ)+j+1 ≤ k := by exact_mod_cast l
  change (plusU _ _).val ≤ Subtype.val _
  rw [add_val]
  exact (min_le_right _ _).trans (by linarith [g.2.2,h.2.2,t.1])

theorem triple_tip : rowsF.tips = insert fifthU ({fifth3,⊤} : Set U) := by
  ext x
  constructor
  · rintro ⟨i,p,rfl⟩
    have k := (rowsF_live i).mp p
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr (mem_singleton _))
  rintro (rfl|rfl|h)
  · exact ⟨0,rowsF.zero,rfl⟩
  · exact ⟨1,(rowsF_live 1).mpr (by decide),rfl⟩
  exact ⟨2,(rowsF_live 2).mpr (by decide),mem_singleton_iff.mp h⟩

theorem triple_top : tripleF ⊤ = ⊤ := by
  have k : (⊤:U) ∈ range tripleF := triple_layout.tip ((rowsF_live 2).mpr (by decide))
  obtain ⟨x,p⟩ := k
  exact top_unique (p.ge.trans (triple_strict.monotone le_top))

theorem triple_absorb (x : U) : onRange plusU tripleF x ⊤ = ⊤ := by
  unfold onRange
  rw [plus_model.s.last,ret_mem triple_strict (show ⊤ ∈ range tripleF from ⟨_,triple_top⟩)]

theorem triple_pair : onRange plusU tripleF fifth3 fifth3 = ⊤ := by
  have q : plusU fifth3 fifth3 = ⊤ := by
    apply Subtype.ext
    change min (1:ℝ) (3/5+3/5) = 1
    norm_num
  unfold onRange
  rw [q,ret_mem triple_strict (show ⊤ ∈ range tripleF from ⟨_,triple_top⟩)]

theorem triple_semi : Semi (onRange plusU tripleF) (range tripleF) := by
  have p : ∀ x ∈ ({fifth3,⊤}:Set U), ∀ y ∈ ({fifth3,⊤}:Set U),
      onRange plusU tripleF x y = ⊤ := by
    rintro x (rfl|k) y (rfl|t)
    · exact triple_pair
    · obtain rfl := mem_singleton_iff.mp t
      exact triple_absorb _
    · obtain rfl := mem_singleton_iff.mp k
      exact (range_comm plus_model.s _ _ _).trans (triple_absorb _)
    obtain rfl := mem_singleton_iff.mp t
    exact triple_absorb _
  have m : (⊤:U) ∈ ({fifth3,⊤}:Set U) := Or.inr (mem_singleton _)
  have v : Semi (onRange plusU tripleF) {fifth3,⊤} :=
    ⟨fun _ h _ g => (p _ h _ g).symm ▸ m,fun x a y b z c => by
      rw [p _ a _ b,p _ b _ c,p _ m _ c,p _ a _ m]⟩
  apply triple_frame.sem_from triple_d7 ((end_equiv triple_frame).mpr ?_)
  unfold D8p
  rw [triple_tip]
  apply insert_neutral v (range_comm plus_model.s _)
  rintro x (rfl|rfl|t)
  · have k : plusU fifthU fifthU = fifth2 := by
      apply Subtype.ext
      change min (1:ℝ) (1/5+1/5) = 2/5
      norm_num
    unfold onRange
    rw [k]
    exact triple_frame.ret_next (i := 0) ((rowsF_live 1).mpr (by decide))
  · have k : plusU fifth3 fifthU = fifth4 := by
      apply Subtype.ext
      change min (1:ℝ) (3/5+1/5) = 4/5
      norm_num
    unfold onRange
    rw [k]
    exact triple_frame.ret_next (i := 1) ((rowsF_live 2).mpr (by decide))
  obtain rfl := mem_singleton_iff.mp t
  exact (range_comm plus_model.s _ _ _).trans (triple_absorb _)

def claim_40 : Prop := ∀ S f G, Main3 S f G → D4 S f G

theorem refute_claim_40 : ¬ claim_40 := by
  have m : fifth4 ∉ range tripleF := by
    intro p
    have e : retractU tripleF fifth4 = fifth3 :=
      triple_frame.ret_next (i := 1) ((rowsF_live 2).mpr (by decide))
    have v : fifth3 < fifth4 := by change (3:ℝ)/5 < 4/5;norm_num
    exact v.ne (e.symm.trans (ret_mem triple_strict p))
  have g := prove_claim_20 _ triple_strict (fun k => m (k.symm ▸ mem_univ _))
  have n : fifth3 ∈ middle (indexedGaps tripleF) := by
    obtain ⟨i,h,u⟩ := g.covers' m
    have e : retractU tripleF fifth4 = fifth3 :=
      triple_frame.ret_next (i := 1) ((rowsF_live 2).mpr (by decide))
    exact ⟨i,h,((Associated.fibre triple_strict g h _).mp u).symm.trans e⟩
  intro v
  have e : IdOrigin plusU tripleF := by unfold IdOrigin;rw [triple_origin.1,plus_model.lid]
  have w : Main3 plusU tripleF (indexedGaps tripleF) :=
    ⟨g,plus_model.s,plus_model.c,triple_strict,e,⟨_,_,plus_model,triple_frame.inside⟩,triple_semi⟩
  have top := (v _ _ _ w).1 _ n _ n
  rw [triple_pair] at top
  obtain ⟨i,p,q⟩ := top
  have r : i.1 < ⊤ := by
    obtain ⟨t,h,rfl⟩ := p
    exact lt_top_of_lt h
  have z : fifth4 < (⊤:U) := by change (4:ℝ)/5 < 1;norm_num
  obtain ⟨x,k,l⟩ := exists_between (max_lt r z)
  have b := (max_lt_iff.mp k)
  have hx : x ∈ range tripleF :=
    (triple_range x).mpr (Or.inr (Or.inr (Or.inr ⟨b.2,le_top⟩)))
  have j : x ∈ range tripleF ∩ window i :=
    ⟨hx,b.1.le,l.le.trans (q.ge.trans (g.at p).2.2)⟩
  change i.2.1 = ⊤ at q
  rw [g.reps _ p,q] at j
  exact l.ne j

theorem Layout.right_gap {f : MapU} {R : Rows} (d : Layout f R) (h : StrictMono f)
    {i : ℕ} (p : R.live i) (q : R.b i < ⊤) :
    ∃ z, R.b i < z ∧ range f ∩ Icc (R.b i) z = {R.c i} := by
  by_cases w : R.live (i+1)
  · exact ⟨_,(d.sep _ w).1,d.window h w⟩
  exact ⟨_,q,d.last_window h p w⟩

theorem Layout.b_le {f : MapU} {R P : Rows} (d : Layout f R) (e : Layout f P)
    (h : StrictMono f) {i : ℕ} (p : R.live i) (q : P.live i) (k : R.a i = P.a i) :
    R.b i ≤ P.b i := by
  by_contra! l
  obtain ⟨z,t,u⟩ := e.right_gap h q (lt_top_of_lt l)
  obtain ⟨x,r,v⟩ := exists_between (lt_min l t)
  obtain ⟨y,m,n⟩ := exists_between r
  have a := k.trans_lt (e.valid _ q).1
  have g : x ∈ range f ∩ Icc (P.b i) z :=
    ⟨d.incl p (Or.inl ⟨a.trans r,(lt_min_iff.mp v).1⟩),r.le,(lt_min_iff.mp v).2.le⟩
  have w : y ∈ range f ∩ Icc (P.b i) z :=
    ⟨d.incl p (Or.inl ⟨a.trans m,n.trans (lt_min_iff.mp v).1⟩),m.le,
      (n.trans (lt_min_iff.mp v).2).le⟩
  rw [u] at g w
  exact n.ne ((mem_singleton_iff.mp w).trans (mem_singleton_iff.mp g).symm)

theorem Layout.point {f : MapU} {R : Rows} (d : Layout f R) (h : StrictMono f)
    {i : ℕ} (p : R.live i) : retractU f (R.b i) = R.c i := by
  by_cases w : R.live (i+1)
  · exact ret_single h (d.window h w) ⟨le_rfl,(d.sep _ w).1.le⟩
  exact ret_single h (d.last_window h p w) ⟨le_rfl,le_top⟩

theorem Layout.next_forced {f : MapU} {R P : Rows} (d : Layout f R) (e : Layout f P)
    (h : StrictMono f) {i : ℕ} (p : R.live (i+1)) (q : P.live i)
    (k : R.b i = P.b i) (r : R.c i = P.c i) : P.live (i+1) ∧ P.a (i+1) ≤ R.a (i+1) := by
  have w : P.live (i+1) := by
    by_contra z
    obtain ⟨x,v⟩ := d.tip p
    exact (d.ord p (Nat.lt_succ_self i)).2.2.not_ge
      (v.ge.trans ((h.monotone le_top).trans_eq (r.trans (e.top_of_last h q z)).symm))
  refine ⟨w,le_of_not_gt ?_⟩
  intro l
  obtain ⟨x,t,u⟩ := exists_between (lt_min l (d.valid _ p).1)
  have b : x ∈ range f ∩ Icc (P.b i) (P.a (i+1)) :=
    ⟨d.incl p (Or.inl ⟨t,(lt_min_iff.mp u).2⟩),
      (k.symm.trans_lt ((d.sep _ p).1.trans t)).le,(lt_min_iff.mp u).1.le⟩
  rw [e.window h w] at b
  exact t.not_ge ((mem_singleton_iff.mp b).le.trans (r.ge.trans (d.sep _ p).2))

theorem layout_unique {f : MapU} {R P : Rows} (d : Layout f R) (e : Layout f P)
    (h : StrictMono f) : R = P := by
  have v (i : ℕ) : (R.live i ↔ P.live i) ∧ R.a i = P.a i := by
    induction i with
    | zero => exact ⟨iff_of_true R.zero P.zero,d.start.trans e.start.symm⟩
    | succ i ih =>
      by_cases w : R.live i
      · have j := ih.1.mp w
        have k := le_antisymm (d.b_le e h w j ih.2) (e.b_le d h j w ih.2.symm)
        have r := (d.point h w).symm.trans ((congrArg _ k).trans (e.point h j))
        have a := fun p : R.live (i+1) => d.next_forced e h p j k r
        have b := fun p : P.live (i+1) => e.next_forced d h p w k.symm r.symm
        have t : R.live (i+1) ↔ P.live (i+1) := ⟨fun p => (a p).1,fun p => (b p).1⟩
        refine ⟨t,?_⟩
        by_cases p : R.live (i+1)
        · exact le_antisymm (b (t.mp p)).2 (a p).2
        exact (d.padding _ p).1.trans (e.padding _ (mt t.mpr p)).1.symm
      have m : ¬ R.live (i+1) := fun p => w (Rows.earlier p (Nat.le_succ _))
      have n : ¬ P.live (i+1) := fun p => w (ih.1.mpr (Rows.earlier p (Nat.le_succ _)))
      exact ⟨iff_of_false m n,(d.padding _ m).1.trans (e.padding _ n).1.symm⟩
  have z : R.len = P.len := by
    have a := (v R.len).1
    have b := (v P.len).1
    unfold Rows.live at a b
    omega
  have eq (i : ℕ) : R.b i = P.b i ∧ R.c i = P.c i := by
    by_cases p : R.live i
    · have u := (v i).1.mp p
      have w := (v i).2
      have k := le_antisymm (d.b_le e h p u w) (e.b_le d h u p w.symm)
      exact ⟨k,(d.point h p).symm.trans ((congrArg _ k).trans (e.point h u))⟩
    have r := (d.padding _ p).2
    have s := (e.padding _ (mt (v i).1.mpr p)).2
    exact ⟨r.1.trans s.1.symm,r.2.trans s.2.symm⟩
  cases R
  cases P
  rw [Rows.mk.injEq]
  exact ⟨z,funext fun i => (v i).2,funext fun i => (eq i).1,funext fun i => (eq i).2⟩

def claim_41 : Prop :=
  ∀ f R, StrictMono f → Form f R → ∀ P, Form f P → P = R

theorem prove_claim_41 : claim_41 :=
  fun _ _ h r _ p => layout_unique p.toLayout r.toLayout h

def claim_42 : Prop :=
  ∀ S f R, Basic S f → Form f R → (D7 S R ↔ CrossI S R ∧ CrossII S R)

theorem prove_claim_42 : claim_42 := by
  intro S f R p q
  obtain ⟨_,_,k⟩ := make_frame p q.toLayout
  exact cross_iff k

def claim_43 : Prop := ∀ S f R, Basic S f → Form f R → (D8 S f R ↔ D8p S f R)

theorem prove_claim_43 : claim_43 := by
  intro S f R p q
  obtain ⟨_,_,k⟩ := make_frame p q.toLayout
  exact tip_equiv k

def claim_44 : Prop :=
  ∀ S f R, Basic S f → Form f R → (Semi (onRange S f) (range f) ↔ D7 S R ∧ Dend S f R)

theorem prove_claim_44 : claim_44 := by
  intro S f R p q
  obtain ⟨_,_,k⟩ := make_frame p q.toLayout
  exact k.sem_iff

def claim_45 : Prop := ∀ S f, Basic S f → D678 S f → BConorm (generated S f)

theorem prove_claim_45 : claim_45 := by
  rintro S f p ⟨_,R,q,h,t⟩
  exact (bconorm_iff p.1 p.2.1 p.2.2.1).mpr
    ⟨p.2.2.2.1,(prove_claim_44 S f R p q).mpr ⟨h,t⟩⟩

theorem Frame.step_gt {S : Op} {f : MapU} {R : Rows} {a b : U} (d : Frame S f R a b)
    {i j k : ℕ} (p : R.live i) (q : R.live j) (w : R.live k)
    (l : R.a k ≤ S (R.a i) (R.a j)) {x y : U} (u : R.a i < x) (v : R.a j < y) :
    R.a k < S x y := by
  by_contra! t
  have z := d.comp.s.mono u.le (le_refl y)
  have m := component_strict d.comp (d.lower p) (d.lower q) v
    (z.trans_lt (t.trans_lt (d.lo_top w)))
  exact m.not_ge (z.trans (t.trans l))

def IndexFor (S : Op) (R : Rows) (i j k : ℕ) :=
  IsGreatest {n | R.live n ∧ R.a n ≤ S (R.a i) (R.a j)} k

def claim_46 : Prop :=
  ∀ S f R, Basic S f → Form f R → D7 S R → ∀ i, R.live i → ∀ j, R.live j →
    ∃ k, IndexFor S R i j k ∧
      retractU f (min (S (R.a i) (R.b j)) (S (R.a j) (R.b i))) = R.c k ∧
      onRange S f (R.c i) (R.c j) = R.c k

theorem prove_claim_46 : claim_46 := by
  intro S f R g d h i p j q
  obtain ⟨a,b,t⟩ := make_frame g d.toLayout
  obtain ⟨k,w,e⟩ := t.tip_closed h p q
  have k' := t.hit h p q w e
  have s := t.comp.s
  have m := d.valid _ p
  have n := d.valid _ q
  have u : min (S (R.a i) (R.b j)) (S (R.a j) (R.b i)) ≤ S (R.c i) (R.c j) :=
    (min_le_left _ _).trans (s.mono (m.1.le.trans m.2) n.2)
  refine ⟨k,⟨⟨w,k'.1⟩,?_⟩,le_antisymm ((ret_mono t.mono u).trans_eq e)
    ((t.ret_b w).ge.trans (ret_mono t.mono k'.2)),e⟩
  rintro l ⟨v,r⟩
  by_contra! z
  have c := t.step_gt p q v r (m.1.trans_le m.2) (n.1.trans_le n.2)
  have y := ((h i p j q l v).resolve_right c.not_ge).2
  exact (d.ord v z).2.2.not_ge
    ((t.ret_b v).ge.trans ((ret_mono t.mono (y.trans u)).trans_eq e))

def claim_47 : Prop :=
  ∀ S f R, Basic S f → Form f R → D7 S R → ∀ i, R.live i → ∀ j, R.live j →
    ∀ x ∈ R.cell i, onRange S f x (R.c j) = onRange S f (R.c i) (R.c j)

theorem prove_claim_47 : claim_47 := by
  intro S f R g d h i p j q x u
  obtain ⟨_,_,m,e⟩ := prove_claim_46 S f R g d h i p j q
  have s := g.1
  have z := d.bounds p u
  have w := g.2.2.1
  exact le_antisymm (range_mono s w z.2 le_rfl) (e.le.trans
    (m.ge.trans (ret_mono w ((min_le_left _ _).trans (s.mono z.1.le (d.valid _ q).2)))))

def claim_48 : Prop :=
  ∀ S f R, Basic S f → Form f R → D7 S R → ∀ i, R.live i → ∀ j, R.live j →
    ∀ k, IndexFor S R i j k → ∀ x ∈ R.cell i, ∀ y ∈ R.cell j,
      (∀ l, R.live l → S x y ∉ Ioo (R.a l) (R.b l)) →
        R.b k ≤ S x y ∧ onRange S f x y = onRange S f (R.c i) (R.c j)

theorem prove_claim_48 : claim_48 := by
  intro S f R g d h i p j q k w x u y v r
  obtain ⟨a,b,t⟩ := make_frame g d.toLayout
  obtain ⟨n,j',_,e⟩ := prove_claim_46 S f R g d h i p j q
  have eq : n = k := IsGreatest.unique j' w
  subst n
  have l := t.step_gt p q w.1.1 w.1.2 (d.bounds p u).1 (d.bounds q v).1
  have z : R.b k ≤ S x y := le_of_not_gt fun z => r k w.1.1 ⟨l,z⟩
  rw [(t.product h p q w.1.1 e u v).2,e,emit,ite_eq_right z.not_gt]
  exact ⟨z,rfl⟩

def claim_49 : Prop :=
  ∀ S f R, Basic S f → Form f R →
    (CrossI S R ∧ CrossII S R ↔ CrossI S R ∧ CrossII S R ∧
      ∀ i, R.live i → ∀ j, R.live j → ∀ k, R.live k →
        R.a k ∉ Ioo (S (R.a i) (R.c j)) (S (R.b i) (R.c j)))

theorem prove_claim_49 : claim_49 := by
  intro S f R p q
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  rintro i u j v k w ⟨l,r⟩
  have s := p.1
  have d := (prove_claim_42 _ _ _ p q).mpr h
  rcases d i u j v k w with t|t
  · exact l.not_ge (t.1.trans (s.mono le_rfl
      ((q.valid _ v).1.le.trans (q.valid _ v).2)))
  exact r.not_ge ((s.mono (q.valid _ u).2 le_rfl).trans t)

noncomputable def twoP (x y : U) :=
  if x ≤ halfU ∧ y ≤ halfU then paste ⊥ halfU probU x y else paste halfU ⊤ probU x y

theorem twoP_lo {x y : U} (p : x ≤ halfU) (q : y ≤ halfU) :
    twoP x y = paste ⊥ halfU probU x y := ite_eq_left ⟨p,q⟩

theorem twoP_hi {x y : U} (p : halfU ≤ x) (q : halfU ≤ y) :
    twoP x y = paste halfU ⊤ probU x y := by
  unfold twoP
  split_ifs with h
  · have e := le_antisymm h.1 p
    have r := le_antisymm h.2 q
    rw [e,r,(paste_component half_pos prob_model).rid,(paste_component half_lt prob_model).lid]
  rfl

theorem twoP_rep : OrdRep twoP {(⊥,halfU),(halfU,⊤)} := by
  refine ⟨(countable_singleton _).insert _,?_,?_,?_⟩
  · rintro i (rfl|u) j (rfl|v) n
    · exact (n rfl).elim
    · obtain rfl := mem_singleton_iff.mp v
      exact disjoint_left.mpr fun _ m t =>
        (show _ < halfU from m.2).not_ge (le_of_lt t.1)
    · obtain rfl := mem_singleton_iff.mp u
      exact disjoint_left.mpr fun _ m t =>
        (show _ < halfU from t.2).not_ge (le_of_lt m.1)
    exact (n ((mem_singleton_iff.mp u).trans (mem_singleton_iff.mp v).symm)).elim
  · rintro i (rfl|u)
    · refine ⟨half_pos,probU,prob_model.s,prob_model.c,
        (arch_iff prob_model.s prob_model.c).mpr prob_model,?_⟩
      intro x y
      exact (twoP_lo (lin_mem half_pos x).2 (lin_mem half_pos y).2).trans
        (paste_scale half_pos prob_model.s x y)
    obtain rfl := mem_singleton_iff.mp u
    refine ⟨half_lt,probU,prob_model.s,prob_model.c,
      (arch_iff prob_model.s prob_model.c).mpr prob_model,?_⟩
    intro x y
    exact (twoP_hi (lin_mem half_lt x).1 (lin_mem half_lt y).1).trans
      (paste_scale half_lt prob_model.s x y)
  intro x y n
  unfold twoP
  split_ifs
  · exact ite_eq_right fun w => n ⟨(⊥,halfU),Or.inl rfl,w⟩
  exact ite_eq_right fun w => n ⟨(halfU,⊤),Or.inr (mem_singleton _),w⟩

theorem twoP_loval {x y : U} (p : x ≤ halfU) (q : y ≤ halfU) :
    (twoP x y).val = x.val + y.val - 2*x.val*y.val := by
  rw [twoP_lo p q]
  obtain ⟨x,rfl⟩ := lin_range (show x ∈ Icc ⊥ halfU from ⟨bot_le,p⟩)
  obtain ⟨y,rfl⟩ := lin_range (show y ∈ Icc ⊥ halfU from ⟨bot_le,q⟩)
  rw [paste_scale half_pos prob_model.s]
  have e (t : U) : (linU ⊥ halfU t).val = t.val/2 := by
    change 0*(1-t.val)+(1/2)*t.val = _
    ring
  rw [e,e,e,prob_val]
  ring

theorem paste_hival {x y : U} (p : halfU ≤ x) (q : halfU ≤ y) :
    (paste halfU ⊤ probU x y).val = 2*x.val + 2*y.val - 2*x.val*y.val - 1 := by
  obtain ⟨x,rfl⟩ := lin_range (show x ∈ Icc halfU ⊤ from ⟨p,le_top⟩)
  obtain ⟨y,rfl⟩ := lin_range (show y ∈ Icc halfU ⊤ from ⟨q,le_top⟩)
  rw [paste_scale half_lt prob_model.s]
  have e (t : U) : (linU halfU ⊤ t).val = (1+t.val)/2 := by
    change (1/2)*(1-t.val)+1*t.val = _
    ring
  rw [e,e,e,prob_val]
  ring

theorem twoP_cross {x y : U} (p : x ≤ halfU) (q : halfU ≤ y) : twoP x y = y :=
  twoP_rep.fixed (by rw [twoP_lo le_rfl le_rfl,(paste_component half_pos prob_model).rid]) p q

noncomputable def ex3 (x : U) : U :=
  ⟨if x.val ≤ 1/2 then 4*x.val/5 else (2*x.val+1)/3,
    by split_ifs <;> constructor <;> linarith [x.property.1,x.property.2]⟩

theorem ex3_lo {x : U} (p : x ≤ halfU) : (ex3 x).val = 4*x.val/5 :=
  ite_eq_left (show x.val ≤ 1/2 from p)

theorem ex3_hi {x : U} (p : halfU < x) : (ex3 x).val = (2*x.val+1)/3 :=
  ite_eq_right (show 1/2 < x.val from p).not_ge

theorem ex3_strict : StrictMono ex3 := by
  intro x y p
  change (ex3 x).val < (ex3 y).val
  unfold ex3
  simp only
  split_ifs <;> linarith [show x.val < y.val from p]

theorem ex3_bot : ex3 ⊥ = ⊥ := by
  apply Subtype.ext
  rw [ex3_lo bot_le]
  change (4:ℝ)*0/5 = 0
  norm_num

theorem ex3_half : ex3 halfU = fifth2 := by
  apply Subtype.ext
  rw [ex3_lo le_rfl]
  change (4:ℝ)*(1/2)/5 = 2/5
  norm_num

theorem ex3_range (x : U) : x ∈ range ex3 ↔ x ∈ Icc ⊥ fifth2 ∨ twoThirds < x := by
  constructor
  · rintro ⟨y,rfl⟩
    rcases le_or_gt y halfU with p|p
    · exact Or.inl ⟨bot_le,(ex3_strict.monotone p).trans_eq ex3_half⟩
    right
    change 2/3 < (ex3 y).val
    rw [ex3_hi p]
    linarith [show 1/2 < y.val from p]
  rintro (p|p)
  · have k : x.val ≤ 2/5 := p.2
    let t : U := ⟨5*x.val/4,by constructor <;> linarith [x.property.1]⟩
    have w : t ≤ halfU := by change 5*x.val/4 ≤ 1/2;linarith
    refine ⟨t,Subtype.ext ?_⟩
    rw [ex3_lo w]
    change 4*(5*x.val/4)/5 = _
    ring
  have k : 2/3 < x.val := p
  let t : U := ⟨(3*x.val-1)/2,by constructor <;> linarith [x.property.2]⟩
  have w : halfU < t := by change 1/2 < (3*x.val-1)/2;linarith
  refine ⟨t,Subtype.ext ?_⟩
  rw [ex3_hi w]
  change (2*((3*x.val-1)/2)+1)/3 = _
  ring

theorem fifth2_lt : fifth2 < halfU := by change (2:ℝ)/5 < 1/2;norm_num
theorem half_thirds : halfU < twoThirds := by change (1:ℝ)/2 < 2/3;norm_num
theorem fifth2_pos : (⊥:U) < fifth2 := by change (0:ℝ) < 2/5;norm_num

noncomputable def ex3G : GroupU := {(fifth2,fifth2,twoThirds)}

theorem ex3_associated : Associated (range ex3) ex3G := by
  have p := two_gaps ex3_strict ex3_bot fifth2_pos (fifth2_lt.trans half_thirds) ex3_range
  simpa [adjStart,ex3G] using p

theorem ex3_gap {z : U} (p : fifth2 ≤ z) (q : z ≤ twoThirds) : retractU ex3 z = fifth2 :=
  ret_single ex3_strict (ex3_associated.reps _ (mem_singleton _)) ⟨p,q⟩

theorem twoP_cap {x y : U} (p : x ≤ halfU) (q : y ≤ halfU) : twoP x y ≤ halfU := by
  rw [twoP_lo p q]
  exact (paste_component half_pos prob_model).cap p q

theorem ex3_slide {x y : U} (u : x ∈ range ex3) (v : y ∈ range ex3) (z : U) :
    onRange twoP ex3 (onRange twoP ex3 x y) z = onRange twoP ex3 (twoP x y) z := by
  by_cases n : twoP x y ∈ range ex3
  · exact congrArg (fun t => onRange twoP ex3 t z) (ret_mem ex3_strict n)
  have s := twoP_rep.conorm
  rw [ex3_range] at n
  have l : fifth2 < twoP x y := lt_of_not_ge fun h => n (Or.inl ⟨bot_le,h⟩)
  have q : twoP x y ≤ twoThirds := le_of_not_gt fun h => n (Or.inr h)
  have a := ((ex3_range _).mp u).resolve_right
    (not_lt_of_ge ((s.fst _ _).trans q))
  have b := ((ex3_range _).mp v).resolve_right
    (not_lt_of_ge ((s.snd _ _).trans q))
  have k := twoP_cap (a.2.trans fifth2_lt.le) (b.2.trans fifth2_lt.le)
  have e : onRange twoP ex3 x y = fifth2 := ex3_gap l.le q
  rw [e]
  rcases le_total z halfU with p|p
  · exact (ex3_gap (s.fst _ _) ((twoP_cap fifth2_lt.le p).trans half_thirds.le)).trans
      (ex3_gap (l.le.trans (s.fst _ _)) ((twoP_cap k p).trans half_thirds.le)).symm
  unfold onRange
  rw [twoP_cross fifth2_lt.le p,twoP_cross k p]

theorem ex3_semi : Semi (onRange twoP ex3) (range ex3) := by
  refine ⟨fun _ _ _ _ => ⟨_,rfl⟩,?_⟩
  intro x u y v z w
  have s := twoP_rep.conorm
  rw [ex3_slide u v,range_comm s ex3 x (onRange twoP ex3 y z),ex3_slide v w,range_comm s ex3 _ x]
  unfold onRange
  rw [s.assoc]

theorem ex3_origin : origin ex3 = ⊥ ∧ A0 ex3 :=
  first_full ex3_strict ex3_bot fifth2_pos fun x p =>
    (ex3_range x).mpr (Or.inl ⟨bot_le,p.2⟩)

def claim_50 : Prop :=
  StrictMono ex3 ∧ range ex3 = Icc ⊥ fifth2 ∪ Ioc twoThirds ⊤ ∧
    Associated (range ex3) ex3G ∧ origin ex3 = ⊥ ∧ IdOrigin twoP ex3 ∧
    (∀ x ≤ halfU, ex3 x ≤ halfU) ∧ (∀ x, halfU < x → halfU ≤ ex3 x)

theorem prove_claim_50 : claim_50 := by
  refine ⟨ex3_strict,?_,ex3_associated,ex3_origin.1,?_,?_,?_⟩
  · ext x
    simp only [ex3_range,mem_union,mem_Ioc,le_top,and_true]
  · unfold IdOrigin
    rw [ex3_origin.1,twoP_rep.conorm.one]
  · exact fun _ p => (ex3_strict.monotone p).trans (ex3_half.le.trans fifth2_lt.le)
  intro x p
  change 1/2 ≤ (ex3 x).val
  rw [ex3_hi p]
  linarith [show 1/2 < x.val from p]

def claim_51 : Prop :=
  OrdRep twoP {(⊥,halfU),(halfU,⊤)} ∧ Conorm twoP ∧ Cont twoP ∧
    (∀ x y, x ≤ halfU → y ≤ halfU → (twoP x y).val = x.val + y.val - 2*x.val*y.val) ∧
    (∀ x y, halfU ≤ x → halfU ≤ y →
      (twoP x y).val = 2*x.val + 2*y.val - 2*x.val*y.val - 1) ∧
    (∀ x y, x ≤ halfU → halfU ≤ y → twoP x y = y)

theorem prove_claim_51 : claim_51 := by
  refine ⟨twoP_rep,twoP_rep.conorm,twoP_rep.cont,fun _ _ => twoP_loval,?_,
    fun _ _ => twoP_cross⟩
  intro x y p q
  rw [twoP_hi p q,paste_hival p q]

def claim_52 : Prop :=
  ∀ y, (pinv ex3 y).val =
    if y ≤ fifth2 then 5*y.val/4 else if y ≤ twoThirds then 1/2 else (3*y.val-1)/2

theorem prove_claim_52 : claim_52 := by
  intro y
  split_ifs with p q
  · obtain ⟨x,rfl⟩ := (ex3_range y).mpr (Or.inl ⟨bot_le,p⟩)
    have v := ex3_strict.le_iff_le.mp (p.trans_eq ex3_half.symm)
    rw [pinv_f ex3_strict,ex3_lo v]
    ring
  · have w := ex3_strict.injective ((ex3_gap (not_le.mp p).le q).trans ex3_half.symm)
    change pinv ex3 y = halfU at w
    rw [w]
    rfl
  obtain ⟨x,rfl⟩ := (ex3_range y).mpr (Or.inr (not_le.mp q))
  have v := ex3_strict.lt_iff_lt.mp (ex3_half.trans_lt (not_le.mp p))
  rw [pinv_f ex3_strict,ex3_hi v]
  ring

noncomputable def loPoly (x y : U) : ℝ := x.val + y.val - 8/5*x.val*y.val

noncomputable def twlv : U := ⟨12/25,by norm_num,by norm_num⟩

theorem twoP_edge : twoP fifth2 fifth2 = twlv := by
  apply Subtype.ext
  rw [twoP_loval fifth2_lt.le fifth2_lt.le]
  change (2:ℝ)/5+2/5-2*(2/5)*(2/5) = 12/25
  norm_num

theorem ex3_low_poly {x y : U} (p : x ≤ halfU) (q : y ≤ halfU) :
    (twoP (ex3 x) (ex3 y)).val = 4/5 * loPoly x y ∧
      0 ≤ loPoly x y ∧ loPoly x y ≤ 3/5 := by
  have l := (ex3_strict.monotone p).trans_eq ex3_half
  have r := (ex3_strict.monotone q).trans_eq ex3_half
  have a := (twoP_rep.conorm.mono l r).trans_eq twoP_edge
  have e : (twoP (ex3 x) (ex3 y)).val = 4/5 * loPoly x y := by
    rw [twoP_loval (l.trans fifth2_lt.le) (r.trans fifth2_lt.le),ex3_lo p,ex3_lo q]
    unfold loPoly
    ring
  change (twoP (ex3 x) (ex3 y)).val ≤ 12/25 at a
  exact ⟨e,by linarith [(twoP (ex3 x) (ex3 y)).property.1],by linarith⟩

def claim_53 : Prop :=
  (∀ x y, x ≤ halfU → y ≤ halfU → 0 ≤ loPoly x y ∧ loPoly x y ≤ 3/5) ∧
  ∀ x y, (generated twoP ex3 x y).val =
    if x ≤ halfU ∧ y ≤ halfU then
      if loPoly x y ≤ 1/2 then loPoly x y else 1/2
    else if halfU < x ∧ halfU < y then (4*x.val + 4*y.val - 4*x.val*y.val - 1)/3
    else max x.val y.val

theorem prove_claim_53 : claim_53 := by
  refine ⟨fun _ _ p q => (ex3_low_poly p q).2,?_⟩
  intro x y
  unfold generated
  have s := twoP_rep.conorm
  have v := prove_claim_50.2.2.2.2.2
  split_ifs with k p l
  · have t := (ex3_low_poly k.1 k.2).1
    have z : twoP (ex3 x) (ex3 y) ≤ fifth2 := by
      change (twoP (ex3 x) (ex3 y)).val ≤ 2/5
      linarith
    rw [prove_claim_52,ite_eq_left z,t]
    ring
  · have t := ex3_low_poly k.1 k.2
    have z : fifth2 < twoP (ex3 x) (ex3 y) := by
      change 2/5 < (twoP (ex3 x) (ex3 y)).val
      linarith [t.1]
    rw [prove_claim_52,ite_eq_right z.not_ge,ite_eq_left
      ((twoP_cap (v.1 _ k.1) (v.1 _ k.2)).trans half_thirds.le)]
  · have a := v.2 _ l.1
    have b := v.2 _ l.2
    have z : twoThirds < ex3 x := by
      change 2/3 < (ex3 x).val
      rw [ex3_hi l.1]
      linarith [show 1/2 < x.val from l.1]
    have t := z.trans_le (s.fst _ (ex3 y))
    rw [prove_claim_52,ite_eq_right ((fifth2_lt.trans half_thirds).trans t).not_ge,
      ite_eq_right t.not_ge,twoP_hi a b,paste_hival a b,ex3_hi l.1,ex3_hi l.2]
    ring
  rcases le_or_gt x halfU with p|p
  · have q := lt_of_not_ge (fun q => k ⟨p,q⟩)
    rw [twoP_cross (v.1 _ p) (v.2 _ q),pinv_f ex3_strict,max_eq_right (show x.val ≤ y.val from p.trans q.le)]
  have q := le_of_not_gt (fun q => l ⟨p,q⟩)
  rw [s.comm,twoP_cross (v.1 _ q) (v.2 _ p),pinv_f ex3_strict,
    max_eq_left (show y.val ≤ x.val from q.trans p.le)]

def claim_54 : Prop :=
  BConorm (generated twoP ex3) ∧ Semi (onRange twoP ex3) (range ex3)

theorem prove_claim_54 : claim_54 :=
  ⟨(bconorm_iff twoP_rep.conorm twoP_rep.cont ex3_strict).mpr
    ⟨prove_claim_50.2.2.2.2.1,ex3_semi⟩,ex3_semi⟩

def prodSet (S : Op) (X Y : Set U) := {t | ∃ x ∈ X, ∃ y ∈ Y, S x y = t}

theorem ex3_mid : middle ex3G = {fifth2} := by simp [middle,ex3G]

theorem ex3_initial : initial ex3 ex3G = {fifth2} := by
  ext x
  simp [initial,ex3G,ex3_bot,fifth2_pos.ne']
  exact le_antisymm_iff.symm.trans eq_comm

theorem ex3_image :
    prodSet twoP (range ex3 \ {⊤}) {fifth2} = Icc fifth2 twlv ∪ Ioo twoThirds ⊤ := by
  have s := twoP_rep.conorm
  ext z
  constructor
  · rintro ⟨x,⟨p,q⟩,y,k,rfl⟩
    obtain rfl := mem_singleton_iff.mp k
    rcases (ex3_range _).mp p with u|u
    · exact Or.inl ⟨s.snd _ _,(s.mono u.2 le_rfl).trans_eq twoP_edge⟩
    rw [s.comm,twoP_cross fifth2_lt.le (half_thirds.trans u).le]
    exact Or.inr ⟨u,lt_of_le_of_ne le_top (notMem_singleton_iff.mp q)⟩
  rintro (v|v)
  · have c : Continuous (fun x => twoP x fifth2) :=
      twoP_rep.cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x,t,e⟩ := intermediate_value_Icc fifth2_pos.le c.continuousOn
      (show z ∈ Icc (twoP ⊥ fifth2) (twoP fifth2 fifth2) by rw [s.unit,twoP_edge];exact v)
    exact ⟨x,⟨(ex3_range _).mpr (Or.inl t),
      notMem_singleton_iff.mpr (t.2.trans_lt (fifth2_lt.trans half_lt)).ne⟩,_,mem_singleton _,e⟩
  exact ⟨z,⟨(ex3_range _).mpr (Or.inr v.1),notMem_singleton_iff.mpr v.2.ne⟩,
    _,mem_singleton _,(s.comm _ _).trans (twoP_cross fifth2_lt.le (half_thirds.trans v.1).le)⟩

def claim_55 : Prop :=
  prodSet twoP (range ex3 \ {⊤}) (middle ex3G \ {ex3 ⊥}) = Icc fifth2 twlv ∪ Ioo twoThirds ⊤ ∧
  prodSet twoP (range ex3 \ {⊤}) (initial ex3 ex3G) = Icc fifth2 twlv ∪ Ioo twoThirds ⊤ ∧
  range ex3 \ middle ex3G = Ico ⊥ fifth2 ∪ Ioc twoThirds ⊤ ∧
  (Icc fifth2 twlv ∪ Ioo twoThirds ⊤) ∩ (range ex3 \ middle ex3G) = Ioo twoThirds ⊤

theorem prove_claim_55 : claim_55 := by
  have a : middle ex3G \ {ex3 ⊥} = {fifth2} := by
    ext x
    rw [ex3_mid,ex3_bot,Set.mem_sdiff,mem_singleton_iff,mem_singleton_iff]
    grind [fifth2_pos]
  have b : range ex3 \ middle ex3G = Ico ⊥ fifth2 ∪ Ioc twoThirds ⊤ := by
    ext x
    rw [ex3_mid,Set.mem_sdiff,ex3_range,mem_singleton_iff,mem_union,mem_Ico,mem_Icc,mem_Ioc]
    have := fifth2_lt.trans half_thirds
    simp only [bot_le,le_top,and_true,true_and]
    grind
  unfold claim_55
  rw [a,ex3_initial,ex3_image,b]
  refine ⟨rfl,rfl,rfl,?_⟩
  ext x
  simp only [mem_inter_iff,mem_union,mem_Icc,mem_Ioo,mem_Ico,mem_Ioc]
  have : twlv < twoThirds := by change (12:ℝ)/25 < 2/3;norm_num
  grind

def claim_56 : Prop :=
  ¬ D1 twoP ex3 ex3G ∧ ¬ D2 twoP ex3 ex3G ∧ ¬ D5 twoP ex3 ex3G ∧ ¬ Single twoP ex3

theorem prove_claim_56 : claim_56 := by
  have m : ¬ D1 twoP ex3 ex3G := by
    intro v
    obtain ⟨z,g⟩ := nonempty_Ioo.mpr twothirds_lt
    rw [← prove_claim_55.2.2.2,← prove_claim_55.1] at g
    obtain ⟨⟨x,p,y,q,rfl⟩,t⟩ := g
    exact v x p y q t
  have n := mt (d21 (S := twoP) ex3_associated) m
  refine ⟨m,n,mt (prove_claim_31 _ _ _ ex3_associated).1 n,?_⟩
  rintro ⟨a,b,p,q⟩
  have l := q halfU ⟨half_pos,half_lt⟩
  rw [ex3_half] at l
  obtain ⟨x,u,v⟩ := exists_between half_lt
  exact p.gap halfU (l.1.trans fifth2_lt)
    ((prove_claim_50.2.2.2.2.2.2 x u).trans_lt (q x ⟨half_pos.trans u,v⟩).2)
    (twoP_cross le_rfl le_rfl)

noncomputable def singleRow (a b c : U) : Rows :=
  ⟨1,fun i => if i = 0 then a else ⊥,fun i => if i = 0 then b else ⊥,
    fun i => if i = 0 then c else ⊥⟩

theorem one_live (a b c : U) (i : ℕ) : (singleRow a b c).live i ↔ i = 0 := by
  simp [Rows.live,singleRow]

theorem one_form {f : MapU} {a b c : U} (r : origin f = a) (l : a < b) (p : b ≤ c)
    (q : ∀ x, x ∈ range f ↔ x = f ⊥ ∨ x ∈ Ioo a b ∨ x = c) : Form f (singleRow a b c) := by
  refine ⟨⟨r.symm,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i v
    obtain rfl := (one_live _ _ _ _).mp v
    exact ⟨l,p⟩
  · intro i w
    exact (Nat.succ_ne_zero i ((one_live _ _ _ _).mp w)).elim
  · intro i w
    simp [singleRow,mt (one_live _ _ _ _).mpr w]
  · intro x
    rw [q]
    simp only [one_live,exists_eq_left,Rows.cell,mem_union,mem_singleton_iff]
    simp [singleRow]
  all_goals simp [singleRow]

theorem one_ready {S : Op} {f : MapU} {a b c : U} (p : Basic S f)
    (q : Form f (singleRow a b c)) :
    D7 S (singleRow a b c) ∧ D8 S f (singleRow a b c) ∧ D8p S f (singleRow a b c) ∧
      BConorm (generated S f) := by
  obtain ⟨u,v,d⟩ := make_frame p q.toLayout
  have s := p.1
  have k : D7 S (singleRow a b c) := by
    intro i hi j hj n hn
    obtain rfl := (one_live _ _ _ _).mp hi
    obtain rfl := (one_live _ _ _ _).mp hj
    obtain rfl := (one_live _ _ _ _).mp hn
    exact Or.inl ⟨s.fst _ _,le_min (s.snd _ _) (s.snd _ _)⟩
  have e : (singleRow a b c).tips = {c} := by
    ext x
    simp only [Rows.tips,mem_ofPred_eq,one_live,exists_eq_left,mem_singleton_iff]
    rfl
  have h : D8p S f (singleRow a b c) := by
    unfold D8p
    rw [e]
    have l : onRange S f c c ∈ ({c}:Set U) :=
      e ▸ (show onRange S f c c ∈ (singleRow a b c).tips from
        d.tip_closed k (singleRow a b c).zero (singleRow a b c).zero)
    have t := mem_singleton_iff.mp l
    constructor
    · simpa only [forall_mem_singleton] using l
    simp only [AssocOn,forall_mem_singleton,t]
  have m := (end_equiv d).mpr h
  exact ⟨k,(tip_equiv d).mpr h,h,prove_claim_45 _ _ p
    ⟨⟨_,q,prove_claim_41 _ _ d.mono q⟩,_,q,k,m⟩⟩

noncomputable def ex41 (x : U) : U :=
  if x < ⊤ then ⟨(x.val+3)/6,by constructor <;> linarith [x.property.1,x.property.2]⟩ else ⊤

noncomputable def star41 := paste halfU ⊤ probU
noncomputable def star42 := paste ⊥ halfU plusU
noncomputable def ex42 : MapU := linU ⊥ halfU

theorem e41low {x : U} (p : x < ⊤) : (ex41 x).val = (x.val+3)/6 := by
  unfold ex41
  rw [ite_eq_left p]

theorem e41top : ex41 ⊤ = ⊤ := ite_eq_right (lt_irrefl _)

theorem e41bot : ex41 ⊥ = halfU := by
  apply Subtype.ext
  rw [e41low bot_lt_top]
  change ((0:ℝ)+3)/6 = 1/2
  norm_num

theorem e41hi {x : U} (p : x < ⊤) : ex41 x < twoThirds := by
  change (ex41 x).val < 2/3
  rw [e41low p]
  linarith [show x.val < 1 from p]

theorem e41strict : StrictMono ex41 := by
  intro x y p
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with e|e
  · rw [e,e41top]
    exact (e41hi (lt_top_of_lt p)).trans twothirds_lt
  change (ex41 x).val < (ex41 y).val
  rw [e41low e,e41low (lt_top_of_lt p)]
  linarith [show x.val < y.val from p]

theorem e41range (x : U) : x ∈ range ex41 ↔ x ∈ Ico halfU twoThirds ∨ x = ⊤ := by
  constructor
  · rintro ⟨t,rfl⟩
    rcases eq_or_lt_of_le (le_top : t ≤ ⊤) with h|h
    · exact Or.inr ((congrArg _ h).trans e41top)
    exact Or.inl ⟨e41bot.ge.trans (e41strict.monotone bot_le),e41hi h⟩
  rintro (⟨l,r⟩|rfl)
  · change 1/2 ≤ x.val at l
    change x.val < 2/3 at r
    let t : U := ⟨6*x.val-3,by constructor <;> linarith⟩
    have p : t < ⊤ := by change 6*x.val-3 < 1;linarith
    refine ⟨t,Subtype.ext ?_⟩
    rw [e41low p]
    change (6*x.val-3+3)/6 = _
    ring
  exact ⟨_,e41top⟩

theorem e41start : origin ex41 = halfU ∧ A0 ex41 := by
  obtain ⟨b,p,q⟩ := exists_between half_thirds
  exact first_full e41strict e41bot p fun x v =>
    (e41range _).mpr (Or.inl ⟨v.1.le,v.2.trans_lt q⟩)

theorem e41basic : Basic star41 ex41 := by
  have d := paste_component half_lt prob_model
  refine ⟨d.s,d.c,e41strict,?_,e41start.2,_,_,d,?_⟩
  · unfold IdOrigin
    rw [e41start.1]
    exact d.lid
  intro x p
  exact ⟨e41bot.symm.trans_lt (e41strict p.1),lt_top_of_lt (e41strict p.2)⟩

theorem e41form : Form ex41 (singleRow halfU twoThirds ⊤) := by
  apply one_form e41start.1 half_thirds le_top
  intro x
  rw [e41range,e41bot,mem_Ico,mem_Ioo]
  have := half_thirds
  grind

def claim_57 : Prop :=
  Basic star41 ex41 ∧ origin ex41 = halfU ∧
    range ex41 = Ico halfU twoThirds ∪ {⊤} ∧ Form ex41 (singleRow halfU twoThirds ⊤) ∧
    OrdRep star41 {(halfU,⊤)} ∧ D7 star41 (singleRow halfU twoThirds ⊤) ∧
    D8 star41 ex41 (singleRow halfU twoThirds ⊤) ∧ BConorm (generated star41 ex41)

theorem prove_claim_57 : claim_57 := by
  obtain ⟨p,q,_,v⟩ := one_ready e41basic e41form
  exact ⟨e41basic,e41start.1,Set.ext e41range,e41form,paste_rep half_lt prob_model,p,q,v⟩

theorem e41inv {w : U} (l : halfU ≤ w) : (pinv ex41 w).val = min 1 (6*w.val-3) := by
  rcases lt_or_ge w twoThirds with r|r
  · obtain ⟨t,rfl⟩ := (e41range _).mpr (Or.inl ⟨l,r⟩)
    have k : t < ⊤ := lt_of_le_of_ne le_top fun z =>
      (lt_top_of_lt r).ne ((congrArg _ z).trans e41top)
    rw [pinv_f e41strict,e41low k]
    have q : 6*((t.val+3)/6)-3 = t.val := by ring
    rw [q,min_eq_right t.property.2]
  have q : pinv ex41 w = ⊤ := by
    apply top_unique
    apply (le_pinv e41strict _ _).mpr
    apply sSup_le
    rintro _ ⟨x,p,rfl⟩
    exact (e41hi p).le.trans r
  rw [q,min_eq_left (show (1:ℝ) ≤ 6*w.val-3 by linarith [show 2/3 ≤ w.val from r])]
  rfl

noncomputable def ePoly (x y : U) : ℝ := x.val+y.val-1/3*x.val*y.val

def claim_58 : Prop :=
  ∀ x y, (generated star41 ex41 x y).val =
    if x < ⊤ ∧ y < ⊤ ∧ ePoly x y ∈ Ico (0:ℝ) 1 then ePoly x y else 1

theorem prove_claim_58 : claim_58 := by
  intro x y
  have s := e41basic.1
  unfold generated
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with p|p
  · rw [p,e41top,s.top,← e41top,pinv_f e41strict,ite_eq_right (fun k => lt_irrefl _ k.1)]
    rfl
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with q|q
  · rw [q,e41top,s.last,← e41top,pinv_f e41strict,ite_eq_right (fun k => lt_irrefl _ k.2.1)]
    rfl
  have m (z : U) : halfU ≤ ex41 z := e41bot.ge.trans (e41strict.monotone bot_le)
  have g : 6 * (star41 (ex41 x) (ex41 y)).val - 3 = ePoly x y := by
    unfold star41 ePoly
    rw [paste_hival (m x) (m y),e41low p,e41low q]
    ring
  have n : 0 ≤ ePoly x y := by
    unfold ePoly
    nlinarith [x.property.1,y.property.1,x.property.2]
  rw [e41inv ((m x).trans (s.fst _ _)),g]
  split_ifs with h
  · exact min_eq_right h.2.2.2.le
  exact min_eq_left (le_of_not_gt fun l => h ⟨p,q,n,l⟩)

theorem e42val (x : U) : (ex42 x).val = x.val/2 := by
  change 0*(1-x.val)+1/2*x.val = _
  ring

theorem e42range (x : U) : x ∈ range ex42 ↔ x ∈ Icc ⊥ halfU := by
  constructor
  · rintro ⟨t,rfl⟩
    exact lin_mem half_pos t
  exact lin_range

theorem e42start : origin ex42 = ⊥ ∧ A0 ex42 :=
  first_full (lin_lt half_pos) (lin_bot _ _) half_pos fun x p =>
    (e42range x).mpr ⟨bot_le,p.2⟩

theorem e42basic : Basic star42 ex42 := by
  have t := paste_component half_pos plus_model
  refine ⟨t.s,t.c,lin_lt half_pos,?_,e42start.2,_,_,t,fun _ q => (lin_inside half_pos).mpr q⟩
  unfold IdOrigin
  rw [e42start.1]
  exact t.lid

theorem e42form : Form ex42 (singleRow ⊥ halfU halfU) := by
  apply one_form e42start.1 half_pos le_rfl
  intro x
  rw [e42range,show ex42 ⊥ = ⊥ from lin_bot _ _,mem_Icc,mem_Ioo]
  have := half_pos
  grind

def claim_59 : Prop :=
  (∀ x, (ex42 x).val = x.val/2) ∧ Basic star42 ex42 ∧ origin ex42 = ⊥ ∧
    range ex42 = Icc ⊥ halfU ∧ Form ex42 (singleRow ⊥ halfU halfU) ∧
    OrdRep star42 {(⊥,halfU)} ∧ D7 star42 (singleRow ⊥ halfU halfU) ∧
    D8p star42 ex42 (singleRow ⊥ halfU halfU) ∧ BConorm (generated star42 ex42)

theorem prove_claim_59 : claim_59 := by
  obtain ⟨p,_,q,v⟩ := one_ready e42basic e42form
  exact ⟨e42val,e42basic,e42start.1,Set.ext e42range,e42form,paste_rep half_pos plus_model,p,q,v⟩

def claim_60 : Prop := generated star42 ex42 = plusU ∧ BConorm plusU

theorem prove_claim_60 : claim_60 := by
  refine ⟨?_,fun _ _ => plus_model.c.continuousAt,plus_model.s⟩
  funext x y
  unfold generated star42 ex42
  rw [paste_scale half_pos plus_model.s,pinv_f (lin_lt half_pos)]

noncomputable def one100 : U := ⟨1/100,by norm_num,by norm_num⟩
noncomputable def five6 : U := ⟨5/6,by norm_num,by norm_num⟩
noncomputable def seven8 : U := ⟨7/8,by norm_num,by norm_num⟩
noncomputable def eight9 : U := ⟨8/9,by norm_num,by norm_num⟩

noncomputable def listF (x : U) : U :=
  ⟨if x.val = 0 then 1/100 else if x.val ≤ 1/3 then (1+3*x.val)/4
    else if x.val ≤ 2/3 then (1+x.val)/2 else (61+3*x.val)/72,by
    split_ifs <;> constructor <;> linarith [x.property.1,x.property.2]⟩

theorem list_strict : StrictMono listF := by
  intro x y h
  have p := x.property.1
  have q := y.property.2
  have l : x.val < y.val := h
  have r : y.val ≠ 0 := (p.trans_lt l).ne'
  change (listF x).val < (listF y).val
  unfold listF
  simp only [ite_eq_right r]
  split_ifs <;> linarith

theorem list_bot : listF ⊥ = one100 := by
  apply Subtype.ext
  unfold listF
  simp only
  rw [ite_eq_left (show (⊥:U).val = 0 from rfl)]
  rfl

theorem list_range (x : U) : x ∈ range listF ↔ x = one100 ∨
    x ∈ Ioc quarter halfU ∨ x ∈ Ioc twoThirds five6 ∨ x ∈ Ioc seven8 eight9 := by
  rw [← Subtype.val_inj]
  change _ ↔ x.val = 1/100 ∨ 1/4 < x.val ∧ x.val ≤ 1/2 ∨
    2/3 < x.val ∧ x.val ≤ 5/6 ∨ 7/8 < x.val ∧ x.val ≤ 8/9
  constructor
  · rintro ⟨y,rfl⟩
    have l := y.property.1
    have r := y.property.2
    unfold listF
    simp only
    split_ifs with e k t
    · exact Or.inl rfl
    · have w := lt_of_le_of_ne l (Ne.symm e)
      exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith⟩))
    exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
  rintro (w|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩)
  · exact ⟨⊥,list_bot.trans (Subtype.ext w.symm)⟩
  · refine ⟨⟨(4*x.val-1)/3,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    unfold listF
    simp only
    split_ifs <;> linarith
  · refine ⟨⟨2*x.val-1,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    unfold listF
    simp only
    split_ifs <;> linarith
  refine ⟨⟨(72*x.val-61)/3,by constructor <;> linarith⟩,Subtype.ext ?_⟩
  unfold listF
  simp only
  split_ifs <;> linarith

theorem list_origin : origin listF = quarter ∧ A0 listF := by
  have l : quarter < halfU := by change (1:ℝ)/4 < 1/2;norm_num
  have t : Ioc quarter halfU ⊆ range listF := fun x p =>
    (list_range x).mpr (Or.inr (Or.inl p))
  have e : origin listF = quarter := by
    apply le_antisymm
    · by_contra! p
      obtain ⟨x,h,q⟩ := exists_between (lt_min l p)
      obtain ⟨y,rfl⟩ := t ⟨h,(lt_min_iff.mp q).1.le⟩
      have m : one100 < quarter := by change (1:ℝ)/100 < 1/4;norm_num
      exact (origin_lt list_strict (list_strict.lt_iff_lt.mp
        (list_bot.trans_lt (m.trans h)))).not_ge (lt_min_iff.mp q).2.le
    apply le_sInf
    rintro _ ⟨x,p,rfl⟩
    rcases (list_range _).mp (mem_range_self x) with k|k|k|k
    · exact ((list_strict p).ne' (k.trans list_bot.symm)).elim
    · exact k.1.le
    · exact (l.trans (half_thirds.trans k.1)).le
    have w : quarter < seven8 := by change (1:ℝ)/4 < 7/8;norm_num
    exact (w.trans k.1).le
  exact ⟨e,(prove_claim_33 _ list_strict).mpr ⟨halfU,⟨e.trans_lt l,half_lt⟩,by rw [e];exact t⟩⟩

def claim_61 : Prop :=
  StrictMono listF ∧ A0 listF ∧ range listF =
    {x | x = one100 ∨ x ∈ Ioc quarter halfU ∨ x ∈ Ioc twoThirds five6 ∨ x ∈ Ioc seven8 eight9} ∧
    Form listF (threeRows quarter halfU twoThirds five6 seven8 eight9) ∧ D6 listF

theorem prove_claim_61 : claim_61 := by
  have v : Form listF (threeRows quarter halfU twoThirds five6 seven8 eight9) := by
    refine ⟨r3_layout list_origin.1 ?_ half_thirds ?_ ?_ ?_ ?_,?_,?_,?_⟩
    · change (1:ℝ)/4 < 1/2;norm_num
    · change (2:ℝ)/3 < 5/6;norm_num
    · change (5:ℝ)/6 < 7/8;norm_num
    · change (7:ℝ)/8 < 8/9;norm_num
    · intro x
      rw [list_bot,list_range]
    · intro _
      change (8:ℝ)/9 < 1
      norm_num
    all_goals simp [threeRows]
  exact ⟨list_strict,list_origin.2,Set.ext list_range,v,_,v,prove_claim_41 _ _ list_strict v⟩

def claim_62 : Prop :=
  StrictMono shortF ∧ range shortF = Icc ⊥ third ∪ Ioc halfU ⊤ ∧ A0 shortF ∧
    ¬ ∃ R, Form shortF R

theorem prove_claim_62 : claim_62 := by
  have e : shortF ⊥ = ⊥ := by
    apply Subtype.ext
    unfold shortF
    rw [ite_eq_left (bot_le : (⊥:U) ≤ halfU)]
    change (2:ℝ)*0/3 = 0
    norm_num
  have a := first_full short_strict e third_pos fun x t => (short_range x).mpr (Or.inl t.2)
  refine ⟨short_strict,?_,a.2,?_⟩
  · ext x
    simp only [short_range,mem_union,mem_Icc,mem_Ioc,bot_le,le_top,true_and,and_true]
  rintro ⟨R,h⟩
  apply tail_excluded short_strict (a.1.trans_lt half_pos) half_lt _ _ h
  · exact fun x p => (short_range _).mpr (Or.inr p)
  rw [short_range]
  have l : third < halfU := by change (1:ℝ)/3 < 1/2;norm_num
  exact fun p => p.elim l.not_ge (lt_irrefl _)

noncomputable def tridy (n : ℕ) := (1/3:ℝ)^(n+1)

theorem tri_pos (n : ℕ) : 0 < tridy n := by unfold tridy; positivity

theorem tri_sep (n : ℕ) : tridy (n+1) < dy (n+2) := by
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

noncomputable def seqA (n : ℕ) : U :=
  ⟨1 - dy (n+1) - tridy n,by
    have w : tridy n ≤ 1/3 := by
      simpa only [tridy,pow_one] using
        pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
          (show 1 ≤ n+1 by omega)
    have v : dy (n+1) ≤ 1/2 := by simpa [dy] using dy_anti.antitone (show 1 ≤ n+1 by omega)
    constructor <;> linarith [tri_pos n,dy_pos (n+1)]⟩

noncomputable def seqB (n : ℕ) : U :=
  ⟨1-dy (n+1),sub_nonneg.mpr (dy_le _),sub_le_self _ (dy_pos _).le⟩

theorem seq_valid (n : ℕ) : seqA n < seqB n :=
  sub_lt_self _ (tri_pos n)

theorem seq_sep (n : ℕ) : seqB n < seqA (n+1) := by
  have t := tri_sep n
  change 1 - dy (n+1) < 1 - dy (n+2) - tridy (n+1)
  rw [dy_succ (n+1)] at t ⊢
  linarith

theorem seq_order {i j : ℕ} (q : i < j) : seqB i < seqA j := by
  have k : StrictMono seqA := strictMono_nat_of_lt_succ fun i => (seq_valid i).trans (seq_sep i)
  exact (seq_sep i).trans_le (k.monotone q)

theorem seq_top (i : ℕ) : seqB i < ⊤ := sub_lt_self _ (dy_pos _)

theorem seq_tendsto : Tendsto seqB atTop (𝓝 ⊤) := by
  have k : Tendsto dy atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := k.comp (tendsto_atTop_mono (f := id) (g := fun n : ℕ => n+1)
    (fun n => Nat.le_succ n) tendsto_id)
  apply tendsto_subtype_rng.mpr
  have r : Tendsto (fun n => 1 - dy (n+1)) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub h
  rw [sub_zero] at r
  exact r

noncomputable def fracU (t : U) : U :=
  ⟨min 1 (2 - 2*t.val),le_min zero_le_one (by linarith [t.property.2]),min_le_left _ _⟩

theorem frac_val {t : U} (v : halfU ≤ t) : (fracU t).val = 2 - 2*t.val :=
  min_eq_right (by linarith [show 1/2 ≤ t.val from v])

theorem frac_pos {n : ℕ} {t : U} (v : Digit n t) (q : ⊥ < pt n t) : ⊥ < fracU t := by
  have r : t < ⊤ := lt_of_le_of_ne le_top fun e => by
    rw [v.2 e,e,pt_bot] at q
    exact lt_irrefl _ q
  change 0 < (fracU t).val
  rw [frac_val v.1]
  linarith [show t.val < 1 from r]

noncomputable def valueD (n : ℕ) (t : U) := linU (seqA n) (seqB n) (fracU t)

theorem valueD_mem {n : ℕ} {t : U} (v : Digit n t) (q : ⊥ < pt n t) :
    valueD n t ∈ Ioc (seqA n) (seqB n) :=
  ⟨(lin_bot _ _).symm.trans_lt (lin_lt (seq_valid _) (frac_pos v q)),(lin_mem (seq_valid _) _).2⟩

theorem valueD_fill {n : ℕ} {x : U} (p : x ∈ Ioc (seqA n) (seqB n)) :
    ∃ t, Digit n t ∧ ⊥ < pt n t ∧ valueD n t = x := by
  obtain ⟨v,rfl⟩ := lin_range (show x ∈ Icc (seqA n) (seqB n) from ⟨p.1.le,p.2⟩)
  have u := (lin_lt (seq_valid n)).lt_iff_lt.mp ((lin_bot _ _).trans_lt p.1)
  change 0 < v.val at u
  let t : U := ⟨1-v.val/2,by constructor <;> linarith [v.property.2]⟩
  have l : halfU ≤ t := by change 1/2 ≤ 1-v.val/2;linarith [v.property.2]
  have r : t < ⊤ := by change 1-v.val/2 < 1;linarith
  refine ⟨t,⟨l,fun e => (r.ne e).elim⟩,?_,?_⟩
  · exact pt_bot.symm.trans_lt ((pt_mono (Nat.zero_le n) _).trans_lt (pt_anti _ r))
  apply congrArg (linU (seqA n) (seqB n))
  apply Subtype.ext
  rw [frac_val l]
  change 2-2*(1-v.val/2) = _
  ring

def SeqGraph (x y : U) : Prop := (x = ⊥ ∧ y = ⊥) ∨ (x = ⊤ ∧ y = ⊤) ∨
  ∃ n t, Digit n t ∧ x = pt n t ∧ ⊥ < pt n t ∧ y = valueD n t

theorem seq_exists (x : U) : ∃ y, SeqGraph x y := by
  rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ x) with p|p
  · exact ⟨_,Or.inl ⟨p.symm,rfl⟩⟩
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with h|h
  · exact ⟨_,Or.inr (Or.inl ⟨h,rfl⟩)⟩
  obtain ⟨n,t,q,rfl⟩ := pt_rep h
  exact ⟨_,Or.inr (Or.inr ⟨n,t,q,rfl,p,rfl⟩)⟩

noncomputable def seqF (x : U) := (seq_exists x).choose

theorem seq_bot : seqF ⊥ = ⊥ := by
  rcases (seq_exists ⊥).choose_spec with ⟨_,p⟩|⟨p,_⟩|⟨_,_,_,e,k,_⟩
  · exact p
  · exact (bot_ne_top p).elim
  exact (k.ne e).elim

theorem seq_end : seqF ⊤ = ⊤ := by
  rcases (seq_exists ⊤).choose_spec with ⟨p,_⟩|⟨_,p⟩|⟨_,_,q,e,_,_⟩
  · exact (top_ne_bot p).elim
  · exact p
  exact ((pt_lt_top (half_pos.trans_le q.1) _).ne' e).elim

theorem seq_eval {n : ℕ} {t : U} (p : Digit n t) (v : ⊥ < pt n t) :
    seqF (pt n t) = valueD n t := by
  rcases (seq_exists (pt n t)).choose_spec with ⟨k,_⟩|⟨k,_⟩|⟨i,u,q,e,_,w⟩
  · exact (v.ne' k).elim
  · exact ((pt_lt_top (half_pos.trans_le p.1) _).ne k).elim
  obtain ⟨rfl,rfl⟩ := digit_unique p q e
  exact w

theorem seq_strict : StrictMono seqF := by
  intro x y l
  rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ x) with p|p
  · subst x
    rw [seq_bot]
    rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with q|q
    · rw [q,seq_end]
      exact bot_lt_top
    obtain ⟨i,t,m,rfl⟩ := pt_rep q
    rw [seq_eval m l]
    exact bot_lt_of_lt (valueD_mem m l).1
  obtain ⟨i,t,m,rfl⟩ := pt_rep (lt_top_of_lt l)
  rw [seq_eval m p]
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with q|q
  · rw [q,seq_end]
    exact (valueD_mem m p).2.trans_lt (seq_top _)
  obtain ⟨j,u,n,rfl⟩ := pt_rep q
  rw [seq_eval n (p.trans l)]
  rcases (digit_order m n).mp l with r|⟨rfl,r⟩
  · exact (valueD_mem m p).2.trans_lt ((seq_order r).trans (valueD_mem n (p.trans l)).1)
  apply lin_lt (seq_valid _)
  change (fracU t).val < (fracU u).val
  rw [frac_val m.1,frac_val n.1]
  linarith [show u.val < t.val from r]

theorem seq_range (x : U) : x ∈ range seqF ↔
    x = ⊥ ∨ (∃ n, x ∈ Ioc (seqA n) (seqB n)) ∨ x = ⊤ := by
  constructor
  · rintro ⟨t,rfl⟩
    rcases (seq_exists t).choose_spec with ⟨_,e⟩|⟨_,e⟩|⟨n,u,k,_,w,e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    exact Or.inr (Or.inl ⟨n,(show seqF t = valueD n u from e).symm ▸ valueD_mem k w⟩)
  rintro (rfl|⟨n,p⟩|rfl)
  · exact ⟨_,seq_bot⟩
  · obtain ⟨u,k,w,rfl⟩ := valueD_fill p
    exact ⟨_,seq_eval k w⟩
  exact ⟨_,seq_end⟩

theorem seq_origin : origin seqF = seqA 0 ∧ A0 seqF := by
  have a : Ioc (seqA 0) (seqB 0) ⊆ range seqF :=
    fun x h => (seq_range _).mpr (Or.inr (Or.inl ⟨0,h⟩))
  have e : origin seqF = seqA 0 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨x,p,q⟩ := exists_between (lt_min (seq_valid 0) h)
      obtain ⟨t,rfl⟩ := a ⟨p,(lt_min_iff.mp q).1.le⟩
      have v := seq_strict.lt_iff_lt.mp (seq_bot.trans_lt (bot_lt_of_lt p))
      exact (origin_lt seq_strict v).not_ge (lt_min_iff.mp q).2.le
    apply le_sInf
    rintro _ ⟨x,h,rfl⟩
    rcases (seq_range _).mp (mem_range_self x) with p|⟨n,p⟩|p
    · exact ((seq_strict h).ne' (p.trans seq_bot.symm)).elim
    · rcases Nat.eq_zero_or_pos n with u|u
      · subst n
        exact p.1.le
      exact ((seq_valid 0).trans ((seq_order u).trans p.1)).le
    exact le_top.trans_eq p.symm
  exact ⟨e,(prove_claim_33 _ seq_strict).mpr
    ⟨_,⟨e.trans_lt (seq_valid 0),seq_top 0⟩,by rw [e]; exact a⟩⟩

noncomputable def seqR : Rows := ⟨0,seqA,seqB,seqB⟩

def claim_63 : Prop :=
  StrictMono seqF ∧ A0 seqF ∧
    range seqF = {x | x = ⊥ ∨ (∃ n, x ∈ Ioc (seqA n) (seqB n)) ∨ x = ⊤} ∧
    Form seqF seqR ∧ D6 seqF

theorem prove_claim_63 : claim_63 := by
  have p : Form seqF seqR := by
    refine ⟨⟨seq_origin.1.symm,fun i _ => ⟨seq_valid i,le_rfl⟩,
      fun i _ => ⟨seq_sep i,(seq_sep i).le⟩,fun i n => (n (Or.inl rfl)).elim,?_⟩,
      fun h => (show ¬ 2 ≤ 0 by decide) h |>.elim,fun _ => seq_tendsto,fun _ => seq_end⟩
    intro x
    have q (i : ℕ) : x ∈ seqR.cell i ↔ x ∈ Ioc (seqA i) (seqB i) := by
      change (x ∈ Ioo (seqA i) (seqB i) ∨ x = seqB i) ↔ _
      rw [mem_Ioo,mem_Ioc]
      have := seq_valid i
      grind
    have g (i : ℕ) : seqR.live i := Or.inl rfl
    rw [seq_range,seq_bot]
    simp only [g,q,true_and,show seqR.len = 0 from rfl,seq_end]
  exact ⟨seq_strict,seq_origin.2,Set.ext seq_range,p,_,p,prove_claim_41 _ _ seq_strict p⟩

def claim_64 : Prop :=
  ∀ a, a < ⊤ → Basic (jumpS a) (jumpLift a) ∧
    BConorm (generated (jumpS a) (jumpLift a)) ∧ ¬ ∃ R, Form (jumpLift a) R

theorem prove_claim_64 : claim_64 :=
  fun _ l => ⟨jump_basic l,jump_bcon l,fun ⟨_,h⟩ => jump_no_rows l h⟩

def claim_65 : Prop :=
  ∀ a b, a < b → b < ⊤ → Associated (range (geoLift a b)) (geoG a b) ∧
    Basic (geoS a b) (geoLift a b) ∧ Dall (geoS a b) (geoLift a b) (geoG a b) ∧
    BConorm (generated (geoS a b) (geoLift a b)) ∧ ¬ D6 (geoLift a b)

theorem prove_claim_65 : claim_65 := fun _ _ l r => geo_witness l r

def claim_66 : Prop :=
  ∀ S f R, Basic S f → Layout f R →
    (BConorm (generated S f) ↔ D7 S R ∧ Dend S f R)

theorem prove_claim_66 : claim_66 := by
  intro S f R g h
  obtain ⟨_,_,w⟩ := make_frame g h
  rw [bconorm_iff g.1 g.2.1 g.2.2.1,and_iff_right g.2.2.2.1,w.sem_iff]

def AsOp {X : Type} (S : X → X → X) := ∀ x y z, S (S x y) z = S x (S y z)

theorem neutral_end {S : Op} {e : U} (p : Increasing S) (c : Cont S)
    (s : AsOp S) (u : TwoSided S e) : e = ⊥ ∨ e = ⊤ := by
  have m : S ⊥ ⊥ = ⊥ := bot_unique ((p le_rfl bot_le).trans_eq (u ⊥).2)
  have n : S ⊤ ⊤ = ⊤ := top_unique ((u ⊤).1.ge.trans (p le_top le_rfl))
  rcases le_total (S ⊥ ⊤) e with v|v
  · have k : Continuous (fun x => S x ⊤) := c.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x,_,r⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤) k.continuousOn
      (show e ∈ Icc (S ⊥ ⊤) (S ⊤ ⊤) from ⟨v,le_top.trans n.ge⟩)
    change S x ⊤ = e at r
    have d : S e ⊤ = e := by rw [← r,s,n]
    exact Or.inr (d.symm.trans (u ⊤).1)
  have k : Continuous (S ⊥) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,_,r⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤) k.continuousOn
    (show e ∈ Icc (S ⊥ ⊥) (S ⊥ ⊤) from ⟨m.le.trans bot_le,v⟩)
  have d : S ⊥ e = e := by rw [← r,← s,m]
  exact Or.inl (d.symm.trans (u ⊥).2)

theorem ordered_comm {X : Type} [CompleteLinearOrder X] [DenselyOrdered X]
    [TopologicalSpace X] [OrderTopology X] {S : X → X → X} (p : Increasing S)
    (c : Continuous (Function.uncurry S)) (s : AsOp S) (u : TwoSided S ⊥)
    (x y : X) (w : x < y) : S x y = S y x := by
  have f (a b : X) : a ≤ S a b := (u a).2.ge.trans (p le_rfl bot_le)
  have g (a b : X) : b ≤ S a b := (u b).1.ge.trans (p bot_le le_rfl)
  have left (a : X) : Continuous (S a) := c.comp (continuous_const.prodMk continuous_id)
  have right (a : X) : Continuous (fun t => S t a) := c.comp (continuous_id.prodMk continuous_const)
  have op (a b : X) (i : S a a = a) (l : a ≤ b) : S a b = b ∧ S b a = b := by
    obtain ⟨z,_,e⟩ := intermediate_value_Icc (bot_le : (⊥:X) ≤ ⊤) (left a).continuousOn
      (show b ∈ Icc (S a ⊥) (S a ⊤) from ⟨(u a).2.le.trans l,le_top.trans (g a _)⟩)
    obtain ⟨t,_,k⟩ := intermediate_value_Icc (bot_le : (⊥:X) ≤ ⊤) (right a).continuousOn
      (show b ∈ Icc (S ⊥ a) (S ⊤ a) from ⟨(u a).1.le.trans l,le_top.trans (f _ a)⟩)
    change S t a = b at k
    constructor
    · rw [← e,← s,i]
    rw [← k,s,i]
  let sq : X → X := fun t => S t t
  let B := {r | ∃ n : ℕ, sq^[n] r = y}
  let e := sInf B
  have h : e ≤ y := sInf_le (show y ∈ B from ⟨0,rfl⟩)
  have ie : S e e = e := by
    refine le_antisymm (le_sInf ?_) (f _ _)
    rintro r ⟨n,m⟩
    have q : Continuous sq := c.comp (continuous_id.prodMk continuous_id)
    obtain ⟨v,_,k⟩ := intermediate_value_Icc (bot_le : (⊥:X) ≤ ⊤) q.continuousOn
      (show r ∈ Icc (sq ⊥) (sq ⊤) from ⟨(u ⊥).1.le.trans bot_le,le_top.trans (f _ _)⟩)
    have o : e ≤ v := sInf_le (show v ∈ B from ⟨n+1,by rw [Function.iterate_succ_apply,k,m]⟩)
    exact (p o o).trans_eq k
  rcases le_or_gt x e with q|q
  · have r := op e y ie h
    exact (le_antisymm ((p q le_rfl).trans_eq r.1) (g _ _)).trans
      (le_antisymm ((p le_rfl q).trans_eq r.2) (f _ _)).symm
  let A := Iic x ∩ {r | S r y = S y r}
  have m : e ∈ A := ⟨q.le,(op e y ie h).1.trans (op e y ie h).2.symm⟩
  let a := sSup A
  have aA : a ∈ A := (isClosed_Iic.inter (isClosed_eq (right y) (left y))).sSup_mem ⟨e,m⟩
  have l : a ≤ x := aA.1
  have w' : S a y = S y a := aA.2
  rcases eq_or_lt_of_le l with t|t
  · exact t ▸ w'
  obtain ⟨z,k,d⟩ := exists_between t
  obtain ⟨v,_,j⟩ := intermediate_value_Icc (bot_le : (⊥:X) ≤ ⊤) (left a).continuousOn
    (show z ∈ Icc (S a ⊥) (S a ⊤) from ⟨(u a).2.le.trans k.le,le_top.trans (g a _)⟩)
  have i : e < v := lt_of_not_ge fun o => k.not_ge
    (j.ge.trans ((p le_rfl o).trans_eq (op e a ie (le_sSup m)).2))
  obtain ⟨r,⟨n,n'⟩,b⟩ := sInf_lt_iff.mp i
  have comm (k : ℕ) : S r (sq^[k] r) = S (sq^[k] r) r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change S r (S _ _) = S (S _ _) r
      rw [← s,ih,s,ih,← s]
  have ry : S r y = S y r := by rw [← n'];exact comm n
  have ar : S a r ∈ A := by
    refine ⟨(p le_rfl b.le).trans (j.le.trans d.le),?_⟩
    change S (S a r) y = S y (S a r)
    rw [s,ry,← s,w',s]
  have ar' : S a r = a := le_antisymm (le_sSup ar) (f _ _)
  have fixed (k : ℕ) : S a (sq^[k] r) = a := by
    induction k with
    | zero => exact ar'
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change S a (S _ _) = a
      rw [← s,ih,ih]
  exact ((t.trans w).not_ge ((g a y).trans_eq (n' ▸ fixed n))).elim

theorem at_zero_conorm {X : Type} [CompleteLinearOrder X] [DenselyOrdered X]
    [TopologicalSpace X] [OrderTopology X] {S : X → X → X} (p : Increasing S)
    (c : Continuous (Function.uncurry S)) (s : AsOp S) (u : TwoSided S ⊥) :
    Conorm S := by
  refine ⟨p,u,?_,s⟩
  intro x y
  rcases lt_trichotomy x y with r|r|r
  · exact ordered_comm p c s u x y r
  · rw [r]
  exact (ordered_comm p c s u y x r).symm

structure PreT {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop where
  one : ∀ x, T x ⊤ = x
  comm : ∀ x y, T x y = T y x
  mono : ∀ {x y z w}, x ≤ z → y ≤ w → T x y ≤ T z w

structure Tri {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop
    extends PreT T where
  assoc : ∀ x y z, T (T x y) z = T x (T y z)

theorem PreT.unit {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊤ x = x := (h.comm _ _).trans (h.one _)

theorem PreT.fst {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ x := (h.mono le_rfl le_top).trans (h.one _).le

theorem PreT.snd {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : PreT T) (x y : X) : T x y ≤ y := (h.comm _ _).le.trans (h.fst _ _)

theorem PreT.zero {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T ⊥ x = ⊥ := bot_unique (h.fst _ _)

theorem PreT.zero' {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : PreT T) (x : X) : T x ⊥ = ⊥ := bot_unique (h.snd _ _)

theorem dual_conorm {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X} :
    Tri T ↔ @Conorm Xᵒᵈ _ _ T := by
  constructor
  · intro t
    exact ⟨fun _ _ _ _ l r => t.mono l r,fun x => ⟨t.unit x,t.one x⟩,t.comm,t.assoc⟩
  intro s
  exact ⟨⟨s.one,s.comm,fun l r => s.mono l r⟩,s.assoc⟩

def claim_67 : Prop :=
  ∀ (S : Op) (e : U), Cont S → Increasing S → AsOp S → TwoSided S e →
    (Conorm S ∧ Cont S) ∨ (Tri S ∧ Cont S)

theorem prove_claim_67 : claim_67 := by
  intro S e c p s u
  rcases neutral_end p c s u with rfl|rfl
  · exact Or.inl ⟨at_zero_conorm p c s u,c⟩
  exact Or.inr ⟨dual_conorm.mpr (at_zero_conorm (X := Uᵒᵈ)
    (fun _ _ _ _ l r => p l r) c s u),c⟩

structure Halves (S : Op) (a b : U) (w : ℕ → U) : Prop where
  mem : ∀ n, w n ∈ Ioo a b
  halve : ∀ n, S (w (n+1)) (w (n+1)) = w n

theorem build_halves {S : Op} {a b : U} (c : Component S a b) {z : U} (hz : z ∈ Ioo a b) :
    ∃ w : ℕ → U, w 0 = z ∧ Halves S a b w := by
  have sq : ∀ y, ∃ x, S x x = y := by
    intro y
    have ct : Continuous (fun x => S x x) := c.c.comp (continuous_id.prodMk continuous_id)
    obtain ⟨x,_,e⟩ := intermediate_value_Icc (bot_le : (⊥:U) ≤ ⊤) ct.continuousOn
      (show y ∈ Icc (S ⊥ ⊥) (S ⊤ ⊤) by rw [c.s.one,c.s.top];exact ⟨bot_le,le_top⟩)
    exact ⟨x,e⟩
  choose root h using sq
  let w : ℕ → U := fun n => root^[n] z
  have step (n : ℕ) : S (w (n+1)) (w (n+1)) = w n := by rw [show w (n+1) = root (w n) from
    Function.iterate_succ_apply' _ _ _,h]
  refine ⟨w,rfl,⟨?_,step⟩⟩
  intro n
  induction n with
  | zero => exact hz
  | succ n m =>
    refine ⟨lt_of_not_ge fun k => m.1.not_ge ((step n).ge.trans ((c.s.mono k k).trans_eq c.lid)),
      ((c.s.fst _ _).trans_eq (step n)).trans_lt m.2⟩

theorem halves_lim {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b) (h : Halves S a b w) :
    Tendsto w atTop (𝓝 a) := by
  have k : Antitone w := antitone_nat_of_succ_le fun n =>
    (c.s.fst _ _).trans_eq (h.halve n)
  let z := ⨅ n,w n
  have p : Tendsto w atTop (𝓝 z) := tendsto_atTop_iInf k
  have q := p.comp (tendsto_add_atTop_nat 1)
  have l : Tendsto (fun n => S (w (n+1)) (w (n+1))) atTop (𝓝 (S z z)) :=
    c.c.continuousAt.tendsto.comp (q.prodMk_nhds q)
  have e : S z z = z := tendsto_nhds_unique (l.congr' (Eventually.of_forall h.halve)) p
  have v : z = a := le_antisymm
    (le_of_not_gt fun r => c.gap _ r ((iInf_le w 0).trans_lt (h.mem 0).2) e)
    (le_iInf fun i => (h.mem i).1.le)
  rw [v] at p
  exact p

noncomputable def path (S : Op) (a : U) (w : ℕ → U) (t : ℝ) :=
   ⨆ n : ℕ, ⨆ k : ℕ, ⨆ (_ : (k:ℝ) ≤ t*2^n), reps S a (w n) k

theorem path_mono (S : Op) (a : U) (w : ℕ → U) : Monotone (path S a w) := by
  intro x y p
  refine iSup_le fun n => iSup_le fun k => iSup_le fun h => le_iSup₂_of_le n k
    (le_iSup_of_le (h.trans (mul_le_mul_of_nonneg_right p (by positivity))) le_rfl)

theorem path_lower (S : Op) (a : U) (w : ℕ → U) {t : ℝ} {n k : ℕ} (h : (k:ℝ) ≤ t*2^n) :
    reps S a (w n) k ≤ path S a w t :=
  le_iSup₂_of_le n k (le_iSup_of_le h le_rfl)

theorem rep_refine {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) (n k m : ℕ) : reps S a (w (n+m)) (k*2^m) = reps S a (w n) k := by
  induction m with
  | zero => simp
  | succ m e =>
    rw [Nat.add_succ,pow_succ,← mul_assoc,reps_double c,h.halve,e]

theorem path_upper {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {t : ℝ} {n k : ℕ} (l : t*2^n ≤ (k:ℝ)) :
    path S a w t ≤ reps S a (w n) k := by
  refine iSup_le fun m => iSup_le fun j => iSup_le fun p => ?_
  rw [← rep_refine c h m j n,← rep_refine c h n k m,Nat.add_comm n m]
  apply reps_mono c.s
  have r : (j:ℝ)*2^n ≤ (k:ℝ)*2^m :=
    (mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ 2^n)).trans
      ((mul_right_comm t (2^m) (2^n)).le.trans (mul_le_mul_of_nonneg_right l (by positivity)))
  exact_mod_cast r

theorem path_exact {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {t : ℝ} {n k : ℕ} (l : t*2^n = (k:ℝ)) :
    path S a w t = reps S a (w n) k :=
  le_antisymm (path_upper c h l.le) (path_lower _ _ _ l.ge)

theorem path_zero {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) : path S a w 0 = a :=
  path_exact c h (n:=0) (k:=0) (by simp)

theorem path_nat {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) (k : ℕ) : path S a w k = reps S a (w 0) k :=
  path_exact c h (by simp)

theorem path_unit {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) (n : ℕ) : path S a w (1/2^n) = w n :=
  (path_exact c h (k:=1) (n:=n) (by field_simp;norm_num)).trans (reps_one c (h.mem n).1.le)

theorem path_bounds {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {t : ℝ} (p : 0 ≤ t) : path S a w t ∈ Icc a b :=
  ⟨(path_zero c h).ge.trans (path_mono _ _ _ p),iSup_le fun n => iSup_le fun k =>
    iSup_le fun _ => reps_hi c (h.mem n).2.le k⟩

theorem path_bounds_add {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {u v : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) (n : ℕ) :
    let x := path S a w (u+v)
    let y := S (path S a w u) (path S a w v)
    x ≤ S y (S (w n) (w n)) ∧ y ≤ S x (S (w n) (w n)) := by
  let i := ⌊u*2^n⌋₊
  let j := ⌊v*2^n⌋₊
  have l : (i:ℝ) ≤ u*2^n := Nat.floor_le (by positivity)
  have r : (j:ℝ) ≤ v*2^n := Nat.floor_le (by positivity)
  have l' : u*2^n ≤ (↑(i+1:ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_one];exact (Nat.lt_floor_add_one _).le
  have r' : v*2^n ≤ (↑(j+1:ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_one];exact (Nat.lt_floor_add_one _).le
  have xlo := path_lower S a w (n:=n) (k:=i+j)
    (show (↑(i+j:ℕ):ℝ) ≤ (u+v)*2^n by rw [add_mul,Nat.cast_add];exact add_le_add l r)
  have xhi := path_upper c h (n:=n) (k:=i+1+(j+1))
    (show (u+v)*2^n ≤ (↑(i+1+(j+1):ℕ):ℝ) by rw [add_mul,Nat.cast_add];exact add_le_add l' r')
  have ylo : reps S a (w n) (i+j) ≤ S (path S a w u) (path S a w v) := by
    rw [reps_add c];exact c.s.mono (path_lower _ _ _ l) (path_lower _ _ _ r)
  have yhi : S (path S a w u) (path S a w v) ≤ reps S a (w n) (i+1+(j+1)) := by
    rw [reps_add c];exact c.s.mono (path_upper c h l') (path_upper c h r')
  have e : reps S a (w n) (i+1+(j+1)) = S (reps S a (w n) (i+j)) (S (w n) (w n)) := by
    rw [show i+1+(j+1) = i+j+1+1 by omega,reps_succ,reps_succ,c.s.assoc]
  exact ⟨xhi.trans (e.le.trans (c.s.mono ylo le_rfl)),yhi.trans (e.le.trans (c.s.mono xlo le_rfl))⟩

theorem path_add {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {u v : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) :
    path S a w (u+v) = S (path S a w u) (path S a w v) := by
  have l := halves_lim c h
  have g : Tendsto (fun n => S (w n) (w n)) atTop (𝓝 a) := by
    have z : Tendsto (fun n => S (w n) (w n)) atTop (𝓝 (S a a)) :=
      c.c.continuousAt.tendsto.comp (l.prodMk_nhds l)
    rwa [c.lid] at z
  have k {x : U} (m : a ≤ x) : Tendsto (fun n => S x (S (w n) (w n))) atTop (𝓝 x) := by
    have z : Tendsto (fun n => S x (S (w n) (w n))) atTop (𝓝 (S x a)) :=
      c.c.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds g)
    rwa [c.right_unit m] at z
  exact le_antisymm
    (ge_of_tendsto (k ((path_bounds c h p).1.trans (c.s.fst _ _)))
      (Eventually.of_forall fun n => (path_bounds_add c h p q n).1))
    (ge_of_tendsto (k (path_bounds c h (add_nonneg p q)).1)
      (Eventually.of_forall fun n => (path_bounds_add c h p q n).2))

theorem path_pos {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {t : ℝ} (p : 0 < t) : a < path S a w t := by
  obtain ⟨n,l⟩ := exists_pow_lt_of_lt_one p (show (1/2:ℝ) < 1 by norm_num)
  rw [div_pow,one_pow] at l
  exact (h.mem n).1.trans_le ((path_unit c h n).ge.trans (path_mono _ _ _ l.le))

theorem path_strict {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {x y : ℝ} (p : 0 ≤ x) (q : x < y) (m : path S a w x < b) :
    path S a w x < path S a w y := by
  have k := c.progress (path_pos c h (sub_pos.mpr q)) (path_bounds c h p).1 m
  rwa [← path_add c h p (sub_nonneg.mpr q.le),add_sub_cancel] at k

theorem add_halves_lim {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {x : U} (p : a ≤ x) :
    Tendsto (fun n => S x (w n)) atTop (𝓝 x) := by
  have l : Tendsto (fun n => S x (w n)) atTop (𝓝 (S x a)) :=
    c.c.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (halves_lim c h))
  rwa [c.right_unit p] at l

theorem path_cont {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) : ContinuousOn (path S a w) (Ici 0) := by
  intro t p
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · rcases lt_or_ge r a with l|l
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact l.trans_le (path_bounds c h hs).1
    obtain ⟨n,k⟩ := ((add_halves_lim c h l).eventually (eventually_lt_nhds hr)).exists
    have d : (0:ℝ) < 1/2^n := by positivity
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (show t-1/2^n < t from sub_lt_self t d))] with s hs u
    have f := path_mono S a w (show t ≤ s+1/2^n from (sub_lt_iff_lt_add.mp u).le)
    rw [path_add c h hs d.le,path_unit c h] at f
    exact lt_of_not_ge fun v => k.not_ge (f.trans (c.s.mono v le_rfl))
  obtain ⟨n,k⟩ := ((add_halves_lim c h (path_bounds c h p).1).eventually (eventually_lt_nhds hr)).exists
  have d : (0:ℝ) < 1/2^n := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < t+1/2^n from lt_add_of_pos_right t d))] with s u
  have f := path_mono S a w (show s ≤ t+1/2^n from le_of_lt u)
  rw [path_add c h p d.le,path_unit c h] at f
  exact f.trans_lt k

theorem path_hit {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) {y : U} (p : a ≤ y) (q : y < b) :
    ∃ t : ℝ, 0 ≤ t ∧ path S a w t = y := by
  obtain ⟨n,l⟩ := reps_large c (h.mem 0).1 q
  obtain ⟨t,k,v⟩ := intermediate_value_Icc (show (0:ℝ) ≤ n by positivity)
    ((path_cont c h).mono Icc_subset_Ici_self)
    (show y ∈ Icc (path S a w 0) (path S a w n) by rw [path_zero c h,path_nat c h];exact ⟨p,l.le⟩)
  exact ⟨t,k.1,v⟩

noncomputable def boundSum (u v : U) : U := ⟨min (u.val+v.val) 1,le_min
  (add_nonneg u.property.1 v.property.1) zero_le_one,min_le_right _ _⟩

def SegmentIsom (S : Op) (a b : U) : Prop :=
    (∃ f : ENNReal ≃o Icc a b, (f 0).val = a ∧ ∀ u v, (f (u+v)).val = S (f u).val (f v).val) ∨
    (∃ f : U ≃o Icc a b, (f ⊥).val = a ∧ ∀ u v, (f (boundSum u v)).val = S (f u).val (f v).val)

def Capped (S : Op) (a b : U) (w : ℕ → U) := ∃ t, 0 ≤ t ∧ path S a w t = b

theorem first_cap {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) (p : Capped S a b w) :
    ∃ m : ℝ, 0 < m ∧ path S a w m = b ∧
      (∀ t, 0 ≤ t → t < m → path S a w t < b) ∧ (∀ t, m ≤ t → path S a w t = b) := by
  let A := Ici (0 : ℝ) ∩ (path S a w) ⁻¹' {b}
  have l : IsClosed A :=
    (path_cont c h).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have n : A.Nonempty := by obtain ⟨t,u,v⟩ := p; exact ⟨t,u,v⟩
  have r : BddBelow A := ⟨0,fun _ k => k.1⟩
  let m := sInf A
  have e : m ∈ A := l.csInf_mem n r
  have v : 0 ≤ m := e.1
  have f : path S a w m = b := e.2
  have pm := lt_of_le_of_ne v fun eq => c.lt.ne
    ((path_zero c h).symm.trans ((congrArg (path S a w) eq).trans f))
  refine ⟨m,pm,f,fun t u k => ?_,fun t z => ?_⟩
  · exact lt_of_le_of_ne (path_bounds c h u).2 (fun b => k.not_ge (csInf_le r (show t ∈ A from ⟨u,b⟩)))
  exact le_antisymm (path_bounds c h (v.trans z)).2 (f.ge.trans (path_mono _ _ _ z))

theorem bounded_model {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) (p : Capped S a b w) :
    ∃ f : U ≃o Icc a b, (f ⊥).val = a ∧ ∀ u v, (f (boundSum u v)).val = S (f u).val (f v).val := by
  obtain ⟨m,pm,e,l,r⟩ := first_cap c h p
  let g : U → Icc a b := fun x =>
    ⟨path S a w (m*x.val),path_bounds c h (mul_nonneg pm.le x.property.1)⟩
  have g0 : (g ⊥).val = a := by change path S a w (m*0) = a;rw [mul_zero,path_zero c h]
  have g1 : (g ⊤).val = b := by change path S a w (m*1) = b;rw [mul_one,e]
  have k : StrictMono g := by
    intro x y z
    have v : x.val < y.val := z
    have q := mul_lt_mul_of_pos_left v pm
    have o : m*x.val < m := (mul_lt_mul_of_pos_left (v.trans_le y.property.2) pm).trans_eq (mul_one m)
    have t := mul_nonneg pm.le x.property.1
    exact path_strict c h t q (l _ t o)
  have surj : Function.Surjective g := by
    intro y
    rcases eq_or_lt_of_le y.property.2 with q|q
    · exact ⟨⊤,Subtype.ext (g1.trans q.symm)⟩
    obtain ⟨t,d,ht⟩ := path_hit c h y.property.1 q
    have tm : t < m := lt_of_not_ge fun u => q.ne (ht.symm.trans (r _ u))
    let x : U := ⟨t/m,div_nonneg d pm.le,(div_le_one pm).mpr tm.le⟩
    refine ⟨x,Subtype.ext ?_⟩
    change path S a w (m*(t/m)) = y.val
    rw [mul_div_cancel₀ t pm.ne',ht]
  refine ⟨StrictMono.orderIsoOfSurjective g k surj,g0,fun u v => ?_⟩
  change path S a w (m*min (u.val+v.val) 1) = S (path S a w (m*u.val)) (path S a w (m*v.val))
  rw [← path_add c h (mul_nonneg pm.le u.property.1) (mul_nonneg pm.le v.property.1),← mul_add]
  rcases le_total (u.val+v.val) 1 with z|z
  · rw [min_eq_left z]
  rw [min_eq_right z,mul_one,e,r _ ((mul_one m).ge.trans (mul_le_mul_of_nonneg_left z pm.le))]

theorem unbounded_model {S : Op} {a b : U} {w : ℕ → U} (c : Component S a b)
    (h : Halves S a b w) (p : ¬ Capped S a b w) :
    ∃ f : ENNReal ≃o Icc a b, (f 0).val = a ∧ ∀ u v, (f (u+v)).val = S (f u).val (f v).val := by
  let g : ENNReal → Icc a b := fun x =>
    if x = ⊤ then ⟨b,c.lt.le,le_rfl⟩ else
      ⟨path S a w x.toReal,path_bounds c h ENNReal.toReal_nonneg⟩
  have gf {x : ENNReal} (e : x ≠ ⊤) : (g x).val = path S a w x.toReal := by simp [g,e]
  have gt : (g ⊤).val = b := by simp [g]
  have g0 : (g 0).val = a := by rw [gf ENNReal.zero_ne_top,ENNReal.toReal_zero,path_zero c h]
  have v (t : ℝ) (l : 0 ≤ t) : path S a w t < b :=
    lt_of_le_of_ne (path_bounds c h l).2 (fun e => p ⟨t,l,e⟩)
  have k : StrictMono g := by
    intro x y z
    have nx := (lt_top_of_lt z).ne
    change (g x).val < (g y).val
    rw [gf nx]
    by_cases ny : y = ⊤
    · rw [ny,gt];exact v _ ENNReal.toReal_nonneg
    rw [gf ny]
    exact path_strict c h ENNReal.toReal_nonneg ((ENNReal.toReal_lt_toReal nx ny).mpr z)
      (v _ ENNReal.toReal_nonneg)
  have surj : Function.Surjective g := by
    intro y
    rcases eq_or_lt_of_le y.property.2 with l|l
    · exact ⟨⊤,Subtype.ext (gt.trans l.symm)⟩
    obtain ⟨t,d,ht⟩ := path_hit c h y.property.1 l
    refine ⟨ENNReal.ofReal t,Subtype.ext ?_⟩
    rw [gf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal d,ht]
  refine ⟨StrictMono.orderIsoOfSurjective g k surj,g0,fun u v => ?_⟩
  change (g (u+v)).val = S (g u).val (g v).val
  by_cases f : u = ⊤
  · rw [f,top_add,gt,c.absorb (g v).property.2]
  by_cases l : v = ⊤
  · rw [l,add_top,gt,c.s.comm,c.absorb (g u).property.2]
  rw [gf (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr f,lt_top_iff_ne_top.mpr l⟩).ne,
    gf f,gf l,ENNReal.toReal_add f l,path_add c h ENNReal.toReal_nonneg ENNReal.toReal_nonneg]

theorem segment_rep {S : Op} {a b : U} (c : Component S a b) : SegmentIsom S a b := by
  obtain ⟨z,p,q⟩ := exists_between c.lt
  obtain ⟨w,_,h⟩ := build_halves c (show z ∈ Ioo a b from ⟨p,q⟩)
  by_cases k : Capped S a b w
  · exact Or.inr (bounded_model c h k)
  · exact Or.inl (unbounded_model c h k)

def WholeIsom (S : Op) : Prop :=
    (∃ f : ENNReal ≃o U, f 0 = ⊥ ∧ ∀ u v, f (u+v) = S (f u) (f v)) ∨
    (∃ f : U ≃o U, f ⊥ = ⊥ ∧ ∀ u v, f (boundSum u v) = S (f u) (f v))

def unbox : Icc (⊥:U) ⊤ ≃o U :=
  ⟨⟨Subtype.val,fun u => ⟨u,bot_le,le_top⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩

noncomputable def negU (x : U) : U :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

theorem nInv (x : U) : negU (negU x) = x := Subtype.ext (by change 1-(1-x.val)=x.val; ring)

theorem nTop : negU ⊤ = ⊥ := Subtype.ext (by change (1:ℝ)-1=0; norm_num)

theorem nBot : negU ⊥ = ⊤ := Subtype.ext (by change (1:ℝ)-0=1; norm_num)

theorem nle {x y : U} : negU x ≤ y ↔ negU y ≤ x := by
  change 1-x.val ≤ y.val ↔ 1-y.val ≤ x.val
  constructor <;> intro h <;> linarith

theorem nrev {x y : U} : negU x ≤ negU y ↔ y ≤ x := by rw [nle, nInv]

theorem neg_cont : Continuous negU := by
  unfold negU
  exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

noncomputable def dualOp (R : Op) (x y : U) := negU (R (negU x) (negU y))

theorem whole_model {S : Op} (d : Component S ⊥ ⊤) : WholeIsom S := by
  rcases segment_rep d with ⟨f,e,h⟩|⟨f,e,h⟩
  · exact Or.inl ⟨f.trans unbox,e,h⟩
  · exact Or.inr ⟨f.trans unbox,e,h⟩

theorem neg_strict : StrictAnti negU := by
  intro x y h
  exact lt_of_not_ge (mt nrev.mp h.not_ge)

theorem dual_conorm_of_tri {T : Op} (h : Tri T) : Conorm (dualOp T) := by
  constructor
  · intro x y z w p q
    exact nrev.mpr (h.mono (nrev.mpr p) (nrev.mpr q))
  · intro x
    simp only [dualOp,nBot,h.unit,h.one,nInv,and_self]
  · intro x y
    unfold dualOp
    rw [h.comm]
  intro x y z
  simp only [dualOp,nInv,h.assoc]

theorem dual_cont {T : Op} (c : Cont T) : Cont (dualOp T) :=
  neg_cont.comp (c.comp ((neg_cont.comp continuous_fst).prodMk
    (neg_cont.comp continuous_snd)))

theorem neg_mem {x : U} (m : x ∈ Ioo (⊥:U) ⊤) : negU x ∈ Ioo (⊥:U) ⊤ :=
  ⟨nTop.symm.trans_lt (neg_strict m.2),(neg_strict m.1).trans_eq nBot⟩

noncomputable def invE (f : U → ENNReal) (y : ENNReal) : U := sSup {x | y < f x}

def AddGen (T : Op) (f : U → ENNReal) : Prop :=
  StrictAnti f ∧ Continuous f ∧ f ⊤ = 0 ∧
    (∀ x y, f x + f y ∈ range f ∪ Ici (f ⊥)) ∧
    ∀ x y, T x y = invE f (f x + f y)

theorem invE_of_eq {f : U → ENNReal} (h : StrictAnti f) {x : U} {y : ENNReal}
    (p : f x = min (f ⊥) y) : invE f y = x := by
  apply le_antisymm
  · apply sSup_le
    intro z r
    exact (h.lt_iff_gt.mp ((p.le.trans (min_le_right _ _)).trans_lt r)).le
  by_contra! k
  obtain ⟨z,m,n⟩ := exists_between k
  have w := h n
  rw [p] at w
  have l := (min_lt_iff.mp w).resolve_left (not_lt_of_ge (h.antitone bot_le))
  exact m.not_ge (le_sSup (show z ∈ {t | y < f t} from l))

theorem gen_repr {f : U → ENNReal} (h : StrictAnti f) (c : Continuous f)
    (e : f ⊤ = 0) (y : ENNReal) : f (invE f y) = min (f ⊥) y := by
  obtain ⟨x,_,v⟩ := intermediate_value_Icc' (bot_le : (⊥:U) ≤ ⊤) c.continuousOn
    (show min (f ⊥) y ∈ Icc (f ⊤) (f ⊥) from ⟨e.le.trans bot_le,min_le_left _ _⟩)
  rw [invE_of_eq h v,v]

theorem gen_of_repr {T : Op} {f : U → ENNReal} (h : StrictAnti f) (c : Continuous f)
    (e : f ⊤ = 0) (k : ∀ x y, f (T x y) = min (f ⊥) (f x + f y)) : AddGen T f := by
  refine ⟨h,c,e,?_,fun x y => (invE_of_eq h (k x y)).symm⟩
  intro x y
  rcases le_total (f ⊥) (f x + f y) with m|m
  · exact Or.inr m
  exact Or.inl ⟨_,(k x y).trans (min_eq_right m)⟩

def powersT (T : Op) (x : U) : ℕ → U
  | 0 => ⊤
  | n+1 => T (powersT T x n) x

def ArchT (T : Op) : Prop :=
  ∀ x ∈ Ioo (⊥:U) ⊤, ∀ y ∈ Ioo (⊥:U) ⊤, ∃ n : ℕ, 0 < n ∧ powersT T x n < y

theorem dual_arch (T : Op) : ArchT T ↔ Arch (dualOp T) := by
  have e (x : U) (n : ℕ) : reps (dualOp T) ⊥ (negU x) n = negU (powersT T x n) := by
    induction n with
    | zero => exact nTop.symm
    | succ n v =>
      rw [reps_succ,v]
      simp only [dualOp,nInv,powersT]
  constructor
  · intro h x l y r
    obtain ⟨n,p,q⟩ := h _ (neg_mem l) _ (neg_mem r)
    have a := neg_strict q
    rw [← e,nInv,nInv] at a
    exact ⟨n,p,a⟩
  intro h x l y r
  obtain ⟨n,p,q⟩ := h _ (neg_mem l) _ (neg_mem r)
  rw [e] at q
  exact ⟨n,p,neg_strict.lt_iff_gt.mp q⟩

theorem dual_calc (T : Op) (x y : U) : dualOp T (negU x) (negU y) = negU (T x y) := by
  simp only [dualOp,nInv]

theorem whole_generator {T : Op} (h : WholeIsom (dualOp T)) : ∃ f, AddGen T f := by
  rcases h with ⟨g,_,e⟩|⟨g,_,e⟩
  · let f (x : U) := g.symm (negU x)
    have v : StrictAnti f := g.symm.strictMono.comp_strictAnti neg_strict
    have c : Continuous f := g.symm.continuous.comp neg_cont
    have a : f ⊤ = 0 := by unfold f;rw [nTop,g.symm.map_bot];rfl
    refine ⟨f,gen_of_repr v c a ?_⟩
    intro x y
    have k : f ⊥ = ⊤ := by unfold f;rw [nBot,g.symm.map_top]
    rw [k,min_eq_right le_top]
    apply g.injective
    unfold f
    rw [g.apply_symm_apply,e,g.apply_symm_apply,g.apply_symm_apply,dual_calc]
  let r (x : U) := g.symm (negU x)
  have v : StrictAnti r := g.symm.strictMono.comp_strictAnti neg_strict
  let f (x : U) := ENNReal.ofReal (r x).val
  have w : StrictAnti f := by
    intro x y p
    have k : (r y).val < (r x).val := v p
    exact (ENNReal.ofReal_lt_ofReal_iff ((r y).property.1.trans_lt k)).mpr k
  have c : Continuous f := ENNReal.continuous_ofReal.comp
    (continuous_subtype_val.comp (g.symm.continuous.comp neg_cont))
  have a : f ⊤ = 0 := by
    unfold f r
    rw [nTop,g.symm.map_bot]
    exact ENNReal.ofReal_zero
  refine ⟨f,gen_of_repr w c a ?_⟩
  intro x y
  have t : r (T x y) = boundSum (r x) (r y) := by
    apply g.injective
    unfold r
    rw [g.apply_symm_apply,e,g.apply_symm_apply,g.apply_symm_apply,dual_calc]
  have k : r ⊥ = ⊤ := by unfold r;rw [nBot,g.symm.map_top]
  unfold f
  rw [t,k]
  change ENNReal.ofReal (min ((r x).val+(r y).val) 1) = min (ENNReal.ofReal 1) _
  rw [ENNReal.ofReal_min,ENNReal.ofReal_add (r x).property.1 (r y).property.1,min_comm]

def claim_68 : Prop :=
  ∀ T : Op, Tri T → (Cont T ∧ ArchT T ↔ ∃ f, AddGen T f)

theorem prove_claim_68 : claim_68 := by
  intro T t
  constructor
  · rintro ⟨c,h⟩
    exact whole_generator (whole_model ((arch_iff (dual_conorm_of_tri t) (dual_cont c)).mp
      ((dual_arch T).mp h)))
  rintro ⟨f,h,c,e,_,k⟩
  have v (x y) : f (T x y) = min (f ⊥) (f x + f y) := by rw [k,gen_repr h c e]
  have ct : Cont T := by
    apply (c.isClosedEmbedding h.injective).isEmbedding.continuous_iff.mpr
    have u : f ∘ Function.uncurry T = fun p : U × U => min (f ⊥) (f p.1 + f p.2) := by
      funext p
      exact v _ _
    rw [u]
    exact continuous_const.min ((c.comp continuous_fst).add (c.comp continuous_snd))
  have s := dual_conorm_of_tri t
  have r := dual_cont ct
  refine ⟨ct,(dual_arch _).mpr ((arch_iff s r).mpr ⟨s,r,bot_lt_top,s.one _,s.top _,?_⟩)⟩
  intro x p q w
  have m := neg_mem (show x ∈ Ioo (⊥:U) ⊤ from ⟨p,q⟩)
  have g : T (negU x) (negU x) = negU x := by
    apply neg_strict.injective
    rw [← dual_calc,nInv,w]
  have r' := v (negU x) (negU x)
  rw [g] at r'
  have u := h m.1
  have l := e.symm.trans_lt (h m.2)
  exact (lt_min u (ENNReal.lt_add_right (lt_top_of_lt u).ne l.ne')).ne r'

def AbelSystem (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z, F x (F y z) = F z (F x y) ∧ F z (F x y) = F y (F z x) ∧
    F y (F z x) = F x (F z y) ∧ F x (F z y) = F z (F y x) ∧ F z (F y x) = F y (F x z)

def claim_69 : Prop :=
  ∀ F : ℝ → ℝ → ℝ, Differentiable ℝ (Function.uncurry F) → AbelSystem F →
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ Function.Injective g ∧ ∀ x y, g (F x y) = g x + g y

theorem refute_claim_69 : ¬ claim_69 := by
  intro p
  obtain ⟨g,_,h,e⟩ := p (fun _ _ => 0) (differentiable_const 0)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩)
  exact zero_ne_one (h (show g 0 = g 1 from by linarith [e 0 0,e 1 0]))

noncomputable def prodU : Op := fun x y => x * y

theorem prod_tri : Tri prodU := by
  refine ⟨⟨mul_one, mul_comm, ?_⟩, mul_assoc⟩
  intro x y u v h k
  exact mul_le_mul (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)
    y.property.1 u.property.1

theorem prod_cont : Cont prodU := by
  change Continuous (fun p : U × U => p.1 * p.2)
  exact continuous_fst.mul continuous_snd

noncomputable def eInv (y : ENNReal) : U :=
  if y = ⊤ then ⊥ else
    ⟨Real.exp (-y.toReal), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

noncomputable def nLog (x : U) : ENNReal :=
  if x = ⊥ then ⊤ else ENNReal.ofReal (-Real.log x.val)

theorem eInf : eInv ⊤ = ⊥ := by simp [eInv]

theorem logZero : nLog ⊥ = ⊤ := by simp [nLog]

theorem eZero : eInv 0 = ⊤ := by
  apply Subtype.ext
  simp [eInv]

theorem ePos {y : ENNReal} (h : y ≠ ⊤) : ⊥ < eInv y := by
  rw [eInv, ite_eq_right h]
  exact Real.exp_pos _

theorem exp_log_u (x : U) : eInv (nLog x) = x := by
  by_cases h : x = ⊥
  · rw [h, logZero, eInf]
  rw [nLog, ite_eq_right h, eInv, ite_eq_right ENNReal.ofReal_ne_top]
  have hp : 0 < x.val := bot_lt_iff_ne_bot.mpr h
  have hn := neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)
  apply Subtype.ext
  change Real.exp (-(ENNReal.ofReal (-Real.log x.val)).toReal) = x.val
  rw [ENNReal.toReal_ofReal hn, neg_neg, Real.exp_log hp]

theorem log_exp_d (y : ENNReal) : nLog (eInv y) = y := by
  by_cases h : y = ⊤
  · rw [h, eInf, logZero]
  rw [nLog, ite_eq_right (ePos h).ne', eInv, ite_eq_right h]
  change ENNReal.ofReal (-Real.log (Real.exp (-y.toReal))) = y
  rw [Real.log_exp, neg_neg, ENNReal.ofReal_toReal h]

theorem logOne : nLog ⊤ = 0 := by rw [← eZero, log_exp_d]

theorem eAnti : Antitone eInv := by
  intro x y xy
  by_cases h : y = ⊤
  · rw [h, eInf]; exact bot_le
  have k := ne_top_of_le_ne_top h xy
  rw [eInv, ite_eq_right h, eInv, ite_eq_right k]
  exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono h xy))

theorem eStrict : StrictAnti eInv :=
  fun x y h => lt_of_le_of_ne (eAnti h.le) (fun e => h.ne' ((log_exp_d y).symm.trans
    ((congrArg nLog e).trans (log_exp_d x))))

theorem e_le {x y : ENNReal} : eInv x ≤ eInv y ↔ y ≤ x :=
  ⟨fun h => le_of_not_gt fun l => (eStrict l).not_ge h, fun h => eAnti h⟩

theorem e_lt {x y : ENNReal} : eInv x < eInv y ↔ y < x :=
  ⟨fun h => lt_of_not_ge fun l => h.not_ge (eAnti l), fun h => eStrict h⟩

theorem log_le {x y : U} : nLog x ≤ nLog y ↔ y ≤ x := by
  rw [← e_le, exp_log_u, exp_log_u]

theorem log_lt {x y : U} : nLog x < nLog y ↔ y < x := by
  rw [← e_lt, exp_log_u, exp_log_u]

theorem logFin {x : U} (p : ⊥ < x) : nLog x ≠ ⊤ := by
  rw [nLog, ite_eq_right p.ne']
  exact ENNReal.ofReal_ne_top

noncomputable def expIso : (ENNReal)ᵒᵈ ≃o U :=
  ⟨⟨fun y => eInv y, fun x => nLog x, log_exp_d, exp_log_u⟩, e_le⟩

theorem eCont : Continuous eInv := expIso.continuous

theorem logCont : Continuous nLog := expIso.symm.continuous

def claim_70 : Prop :=
  ∃ (f : U → ENNReal) (g : ENNReal → U), StrictAnti f ∧ Continuous f ∧
    Tendsto f (𝓝[>] (⊥:U)) (𝓝 ⊤) ∧ f ⊤ = 0 ∧ Function.LeftInverse g f ∧
    Function.RightInverse g f ∧ (∀ x y, g (f x + f y) = prodU x y) ∧
    Tri prodU ∧ Cont prodU ∧ ∀ x, ⊥ < x → StrictMono (prodU x)

theorem prove_claim_70 : claim_70 := by
  have v : Tendsto nLog (𝓝[>] (⊥:U)) (𝓝 ⊤) := by
    rw [← logZero]
    exact tendsto_nhdsWithin_of_tendsto_nhds (logCont.tendsto _)
  refine ⟨nLog,eInv,fun _ _ h => log_lt.mpr h,logCont,v,logOne,exp_log_u,log_exp_d,
    ?_,prod_tri,prod_cont,?_⟩
  · intro x y
    rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ x) with h|h
    · subst x
      rw [logZero,top_add,eInf,prod_tri.zero]
    rcases eq_or_lt_of_le (bot_le : (⊥:U) ≤ y) with p|p
    · subst y
      rw [logZero,add_top,eInf,prod_tri.zero']
    have e (a b : ENNReal) (l : a ≠ ⊤) (r : b ≠ ⊤) :
        eInv (a+b) = prodU (eInv a) (eInv b) := by
      unfold eInv
      rw [ite_eq_right (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr l,lt_top_iff_ne_top.mpr r⟩).ne,
        ite_eq_right l,ite_eq_right r]
      apply Subtype.ext
      change Real.exp (-(a+b).toReal) = Real.exp (-a.toReal) * Real.exp (-b.toReal)
      rw [ENNReal.toReal_add l r,neg_add,Real.exp_add]
    rw [e _ _ (logFin h) (logFin p),exp_log_u,exp_log_u]
  intro x h y z l
  exact mul_lt_mul_of_pos_left (show y.val < z.val from l) (show 0 < x.val from h)

theorem dual_tri_of_conorm {S : Op} (s : Conorm S) : Tri (dualOp S) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    simp only [dualOp,nTop,s.one,nInv]
  · intro x y
    unfold dualOp
    rw [s.comm]
  · intro x y z w p q
    exact nrev.mpr (s.mono (nrev.mpr p) (nrev.mpr q))
  intro x y z
  simp only [dualOp,nInv,s.assoc]

theorem dual_dual (T : Op) : dualOp (dualOp T) = T := by
  funext x y
  simp only [dualOp,nInv]

theorem dual_border {S : Op} (p : Border S) : Border (dualOp S) := by
  rintro ⟨x,y⟩ h
  have w : negU x = ⊥ ∨ negU x = ⊤ ∨ negU y = ⊥ ∨ negU y = ⊤ := by
    change x = ⊥ ∨ x = ⊤ ∨ y = ⊥ ∨ y = ⊤ at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [nBot,nTop]
  have m : Continuous (fun t : U × U => (negU t.1,negU t.2)) :=
    (neg_cont.comp continuous_fst).prodMk (neg_cont.comp continuous_snd)
  exact neg_cont.continuousAt.comp
    (ContinuousAt.comp (x := (x,y)) (f := fun t : U × U => (negU t.1,negU t.2))
      (p (negU x,negU y) w) m.continuousAt)

theorem flip_pinv {f : MapU} (h : StrictMono f) (y : U) :
    inverseDown (f ∘ negU) y = negU (pinv f y) := by
  apply le_antisymm
  · apply sSup_le
    intro x p
    have q : pinv f y ≤ negU x := (pinv_mono f (show y < f (negU x) from p).le).trans_eq
      (pinv_f h _)
    exact (nInv x).ge.trans (nrev.mpr q)
  by_contra! l
  obtain ⟨z,p,q⟩ := exists_between l
  have r : pinv f y < negU z := (nInv _).symm.trans_lt (neg_strict q)
  have w : y < f (negU z) := lt_of_not_ge fun t =>
    r.not_ge ((pinv_f h _).ge.trans (pinv_mono _ t))
  exact p.not_ge (le_sSup (show z ∈ {t | y < (f ∘ negU) t} from w))

theorem flip_gen {f : MapU} (h : StrictMono f) (S : Op) :
    generalOp S (f ∘ negU) = dualOp (generated S f) := by
  have k : StrictAnti (f ∘ negU) := h.comp_strictAnti neg_strict
  funext x y
  unfold generalOp
  rw [(prove_claim_15 _).2.1 (k bot_lt_top),flip_pinv h]
  rfl

def claim_71 : Prop :=
  ∀ S f, Conorm S → Cont S → StrictMono f →
    (Border (generalOp S (f ∘ negU)) ∧ Tri (generalOp S (f ∘ negU)) ↔
      IdOrigin S f ∧ Semi (onRange S f) (range f))

theorem prove_claim_71 : claim_71 := by
  intro S f s c h
  rw [flip_gen h,← bconorm_iff s c h]
  constructor
  · rintro ⟨p,q⟩
    have u := dual_border p
    have v := dual_conorm_of_tri q
    rw [dual_dual] at u v
    exact ⟨u,v⟩
  exact fun p => ⟨dual_border p.1,dual_tri_of_conorm p.2⟩

def claim_72 : Prop :=
  ∀ S f, Basic S f →
    (Border (generalOp S (f ∘ negU)) ∧ Tri (generalOp S (f ∘ negU)) ↔ D678 S f)

theorem refute_claim_72 : ¬ claim_72 := by
  intro p
  obtain ⟨g,h,_,n⟩ := jump_complete half_lt
  exact n ((p _ _ g).mp ((prove_claim_71 _ _ g.1 g.2.1 g.2.2.1).mpr ⟨g.2.2.2.1,h⟩))

theorem general_increasing {f : MapU} (h : StrictMono f) (S : Op) :
    generalOp S f = generated S f := by
  unfold generalOp generated
  rw [(prove_claim_15 f).1 (h bot_lt_top)]

theorem general_decreasing {f : MapU} (h : StrictAnti f) (S : Op) :
    generalOp S f = generated (dualOp S) (negU ∘ f) := by
  funext x y
  unfold generalOp generated dualOp
  rw [(prove_claim_15 _).2.1 (h bot_lt_top)]
  simp only [Function.comp_apply,nInv]
  apply congrArg sSup
  ext z
  exact neg_strict.lt_iff_gt.symm

theorem tri_excludes {S : Op} {f : MapU} (s : Tri S) (h : StrictMono f) :
    ¬ BConorm (generated S f) := by
  intro p
  have q : generated S f ⊤ ⊥ ≤ (⊥:U) :=
    (pinv_mono f (s.snd _ _)).trans_eq (pinv_f h _)
  rw [p.2.one] at q
  exact bot_lt_top.not_ge q

def claim_73 : Prop :=
  ∀ S f, Cont S → Increasing S → AsOp S → (∃ e, TwoSided S e) → StrictMono f →
    (BConorm (generalOp S f) ↔ Conorm S ∧ IdOrigin S f ∧ Semi (onRange S f) (range f))

theorem prove_claim_73 : claim_73 := by
  rintro S f c p k ⟨e,w⟩ h
  rw [general_increasing h]
  constructor
  · intro q
    rcases prove_claim_67 S e c p k w with s|s
    · exact ⟨s.1,(bconorm_iff s.1 c h).mp q⟩
    exact (tri_excludes s.1 h q).elim
  exact fun q => (bconorm_iff q.1 c h).mpr q.2

def claim_74 : Prop :=
  ∀ S f, Cont S → Increasing S → AsOp S → (∃ e, TwoSided S e) → StrictAnti f →
    (BConorm (generalOp S f) ↔ Tri S ∧ IdOrigin (dualOp S) (negU ∘ f) ∧
      Semi (onRange (dualOp S) (negU ∘ f)) (range (negU ∘ f)))

theorem prove_claim_74 : claim_74 := by
  rintro S f c p k ⟨e,w⟩ h
  have m : StrictMono (negU ∘ f) := neg_strict.comp h
  rw [general_decreasing h]
  constructor
  · intro q
    rcases prove_claim_67 S e c p k w with s|s
    · exact (tri_excludes (dual_tri_of_conorm s.1) m q).elim
    exact ⟨s.1,(bconorm_iff (dual_conorm_of_tri s.1) (dual_cont c) m).mp q⟩
  exact fun q => (bconorm_iff (dual_conorm_of_tri q.1) (dual_cont c) m).mpr q.2

def claim_75 : Prop := ∀ S f G, Main3 S f G →
  Semi (onRange S f) (insert (f ⊤) (middle G))

theorem prove_claim_75 : claim_75 := by
  intro S f G p
  obtain ⟨a,b,d⟩ := p.inside
  have s := d.k.s
  have k := p.2.2.2.2.2.2
  have u : insert (f ⊤) (middle G) ⊆ range f := insert_subset (mem_range_self _) d.gaps.sub
  have last (x : U) : onRange S f (f ⊤) x = f ⊤ := le_antisymm
    (range_max d.h _ _) (range_above s d.h (mem_range_self _) _)
  refine ⟨?_,fun _ h _ l _ m => k.2 _ (u h) _ (u l) _ (u m)⟩
  intro x q y r
  rcases mem_insert_iff.mp q with v|v
  · rw [v,last]
    exact mem_insert _ _
  rcases mem_insert_iff.mp r with w|w
  · rw [w,range_comm s,last]
    exact mem_insert _ _
  obtain ⟨i,hi,rfl⟩ := w
  change onRange S f x i.2.1 ∈ _
  by_cases n : i.2.1 = f ⊥
  · rw [n]
    obtain ⟨z,rfl⟩ := d.gaps.sub v
    exact (show onRange S f (f z) (f ⊥) = f z from
      congrArg f (gen_base s d.k.c d.h p.2.2.2.2.1 z)).symm ▸ q
  by_cases g : S x i.2.1 ∈ range f
  · rw [show onRange S f x i.2.1 = S x i.2.1 from ret_mem d.h g]
    by_cases o : S x i.2.1 ∈ middle G
    · exact mem_insert_of_mem _ o
    have t := d.hit_one k (d.gaps.sub v) hi n ⟨g,o⟩
    obtain ⟨y,e⟩ := g
    exact Or.inl (le_antisymm (e.ge.trans (d.h.monotone le_top)) (le_top.trans_eq t.symm))
  obtain ⟨j,w,v'⟩ := d.gaps.covers' g
  exact Or.inr ⟨j,w,(ret_single d.h (d.gaps.reps _ w) v').symm⟩

def claim_76 : Prop :=
  ∀ (S : Op) f G, Associated (range f) G → Basic S f → ⊥ < origin f → D234 S f G →
    ∀ x, MinusAcc (middle G) x ∨ PlusAcc (middle G) x → x = ⊤

theorem refute_claim_76 : ¬ claim_76 := by
  intro p
  have l : quarter < halfU := by change (1:ℝ)/4 < 1/2;norm_num
  have z : (⊥:U) < quarter := by change (0:ℝ) < 1/4;norm_num
  obtain ⟨g,v,h,_,_⟩ := geo_witness l half_lt
  refine half_lt.ne (p _ _ _ g v (z.trans_eq (geo_origin l).1.symm)
    h.2.2.1 _ (Or.inl ⟨half_pos,?_⟩))
  intro y w
  obtain ⟨i,q⟩ := geo_near l w
  exact ⟨_,geo_edge i,q,((lin_lt l) ((edge_roof i).trans (roof_top i))).trans_eq (lin_top _ _)⟩

noncomputable def fullHigh := linU halfU ⊤
noncomputable def fullG : GroupU := {(⊥,halfU,halfU)}

theorem high_range (x : U) : x ∈ range fullHigh ↔ halfU ≤ x := by
  constructor
  · rintro ⟨t,rfl⟩
    exact (lin_mem half_lt _).1
  exact fun p => lin_range ⟨p,le_top⟩

theorem high_associated : Associated (range fullHigh) fullG := by
  apply gaps_of_cover (lin_lt half_lt) (singleton_nonempty _)
    ⟨⊥,fun k => half_pos.not_ge ((high_range _).mp k)⟩
  · intro i p
    obtain rfl := mem_singleton_iff.mp p
    refine ⟨half_pos,?_⟩
    ext x
    change x ∈ range fullHigh ∧ (⊥ ≤ x ∧ x ≤ halfU) ↔ x = halfU
    rw [high_range]
    exact ⟨fun v => le_antisymm v.2.2 v.1,fun v => ⟨v.ge,bot_le,v.le⟩⟩
  · exact fun y v => ⟨_,mem_singleton _,bot_le,(not_le.mp (mt (high_range _).mpr v)).le⟩
  exact fun _ p _ q _ => (mem_singleton_iff.mp p).trans (mem_singleton_iff.mp q).symm

theorem high_ready : Basic star41 fullHigh ∧ origin fullHigh = halfU ∧
    Form fullHigh (singleRow halfU ⊤ ⊤) ∧ Dall star41 fullHigh fullG := by
  have h : StrictMono fullHigh := lin_lt half_lt
  have t : fullHigh ⊥ = halfU := lin_bot _ _
  have a := first_full h t half_lt fun x p => (high_range x).mpr p.1.le
  have b := paste_component half_lt prob_model
  have e : IdOrigin star41 fullHigh := by unfold IdOrigin;rw [a.1];exact b.lid
  have k : Basic star41 fullHigh :=
    ⟨b.s,b.c,h,e,a.2,_,_,b,fun _ v => (lin_inside half_lt).mpr v⟩
  have d : Form fullHigh (singleRow halfU ⊤ ⊤) := by
    apply one_form a.1 half_lt le_rfl
    intro x
    rw [high_range,t,mem_Ioo]
    have w := (le_top : x ≤ ⊤)
    have := half_lt
    grind
  have s := (bconorm_iff b.s b.c h).mp (one_ready k d).2.2.2
  have nope (i : Triple) (v : i ∈ fullG) : i.2.1 = fullHigh ⊥ := by
    obtain rfl := mem_singleton_iff.mp v
    exact t.symm
  have d2 : D2 star41 fullHigh fullG := by
    rintro _ _ _ ⟨i,v,m,_⟩
    exact (m (nope i v)).elim
  have m : Main3 star41 fullHigh fullG := ⟨high_associated,b.s,b.c,h,e,k.2.2.2.2.2,s.2⟩
  refine ⟨k,a.1,d,prove_claim_34 _ _ _ m,d21 high_associated d2,⟨d2,prove_claim_37 _ _ _ m,?_⟩,
    (prove_claim_32 _ _ _ h high_associated b.s b.c).mp d2⟩
  have y : middle fullG = {fullHigh ⊥} := by simp [middle,fullG,t]
  have w : onRange star41 fullHigh (fullHigh ⊥) (fullHigh ⊥) = fullHigh ⊥ :=
    congrArg fullHigh (gen_base b.s b.c h e ⊥)
  unfold D4 Semi AssocOn
  rw [y]
  simp [w]

def claim_77 : Prop :=
  ∀ S f G, Associated (range f) G → Basic S f → ⊥ < origin f → D234 S f G →
    (∀ x, ¬ MinusAcc (middle G) x ∧ ¬ PlusAcc (middle G) x) →
      ∃ c ∈ middle G, f ⊥ < c

theorem refute_claim_77 : ¬ claim_77 := by
  intro v
  obtain ⟨h,p,_,d⟩ := high_ready
  have w : middle fullG = {halfU} := by simp [middle,fullG]
  have k (x : U) : ¬ MinusAcc (middle fullG) x ∧ ¬ PlusAcc (middle fullG) x := by
    rw [w]
    constructor
    · intro a
      obtain ⟨y,m,_,l⟩ := a.2 _ a.1
      obtain ⟨z,n,r,_⟩ := a.2 _ l
      exact r.ne ((mem_singleton_iff.mp m).trans (mem_singleton_iff.mp n).symm)
    intro a
    obtain ⟨y,m,l,_⟩ := a.2 _ a.1
    obtain ⟨z,n,_,r⟩ := a.2 _ l
    exact r.ne ((mem_singleton_iff.mp n).trans (mem_singleton_iff.mp m).symm)
  obtain ⟨x,m,l⟩ := v _ _ _ high_associated h (half_pos.trans_eq p.symm) d.2.2.1 k
  rw [w] at m
  exact l.ne ((lin_bot _ _).trans (mem_singleton_iff.mp m).symm)

noncomputable def listedGaps (f : MapU) (R : Rows) : GroupU := insert (⊥,f ⊥,origin f)
  {w | ∃ i, R.live i ∧ w = (R.b i,R.c i,if R.len = 0 ∨ i+1 < R.len then R.a (i+1) else ⊤)}

def claim_78 : Prop :=
  ∀ S f R, Basic S f → ⊥ < origin f → Form f R → D7 S R → D8 S f R →
    Associated (range f) (listedGaps f R)

theorem refute_claim_78 : ¬ claim_78 := by
  intro v
  obtain ⟨p,u,q,_⟩ := high_ready
  have k := one_ready p q
  have h := v _ _ _ p (half_pos.trans_eq u.symm) q k.1 k.2.1
  rcases h with ⟨e,_⟩ | ⟨_,a⟩
  · exact half_pos.not_ge ((high_range _).mp (e.symm ▸ mem_univ _))
  have t : (⊤,⊤,⊤) ∈ listedGaps fullHigh (singleRow halfU ⊤ ⊤) :=
    Or.inr ⟨0,(singleRow _ _ _).zero,by simp [singleRow]⟩
  exact lt_irrefl (⊤:U) (a.good _ t).1

end Audit.A5546
