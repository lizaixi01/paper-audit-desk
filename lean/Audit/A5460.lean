import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5460

open Set Filter Topology

abbrev U := ↥unitInterval

abbrev Op := U → U → U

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

def Cont (T : Op) : Prop := Continuous (Function.uncurry T)

noncomputable def leftV {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) (x : X) : Y := ⨅ t, ⨅ (_ : t < x), f t

def ClosedDown {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y] (f : X → Y) : Prop :=
  ∀ x, f x = leftV f x

theorem leftAnti {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y] (f : X → Y) :
    Antitone (leftV f) :=
  fun _ _ h => le_iInf fun a => le_iInf fun p => iInf₂_le_of_le a (p.trans_le h) le_rfl

theorem leftClosed {X Y : Type} [LinearOrder X] [DenselyOrdered X] [CompleteLinearOrder Y]
    (f : X → Y) : ClosedDown (leftV f) := by
  intro x
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => leftAnti f p.le) ?_
  refine le_iInf fun a => le_iInf fun p => ?_
  obtain ⟨b,ab,bx⟩ := exists_between p
  exact iInf₂_le_of_le b bx (iInf₂_le_of_le a ab le_rfl)

theorem ClosedDown.anti {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    {f : X → Y} (h : ClosedDown f) : Antitone f := fun x y p =>
  (h y).le.trans ((leftAnti _ p).trans_eq (h x).symm)

theorem ClosedDown.first {X Y : Type} [LinearOrder X] [OrderBot X] [CompleteLinearOrder Y]
    {f : X → Y} (h : ClosedDown f) : f ⊥ = ⊤ := by
  rw [h ⊥]; simp [leftV]

theorem cutL {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (h : ClosedDown f) (a : U) : Tendsto f (𝓝[<] a) (𝓝 (f a)) := by
  refine tendsto_order.mpr ⟨fun t p => ?_, fun t p => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact p.trans_le (h.anti (mem_Iio.mp hb).le)
  · rw [h a] at p
    obtain ⟨b,k⟩ := iInf_lt_iff.mp p
    obtain ⟨ba,k⟩ := iInf_lt_iff.mp k
    filter_upwards [Ioo_mem_nhdsLT ba] with z hz
    exact (h.anti hz.1.le).trans_lt k

theorem closedOfLimits {Y : Type} [CompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : U → Y} (m : Antitone f) (z : f ⊥ = ⊤)
    (h : ∀ a, ⊥ < a → Tendsto f (𝓝[<] a) (𝓝 (f a))) : ClosedDown f := by
  intro a
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => m p.le) ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with e|p
  · rw [← e,z]; exact le_top
  have := nhdsLT_neBot_of_exists_lt ⟨_,p⟩
  apply ge_of_tendsto (h a p)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact iInf₂_le_of_le b (mem_Iio.mp hb) le_rfl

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

structure Ct (T : Op) : Prop where
  mono : Increasing T
  iden : TwoSided T ⊤

theorem Ct.unit {T : Op} (t : Ct T) (x : U) : T ⊤ x = x := (t.iden x).1
theorem Ct.one {T : Op} (t : Ct T) (x : U) : T x ⊤ = x := (t.iden x).2

theorem Ct.fst {T : Op} (t : Ct T) (x y : U) : T x y ≤ x :=
  (t.mono le_rfl le_top).trans_eq (t.one _)

theorem Ct.snd {T : Op} (t : Ct T) (x y : U) : T x y ≤ y :=
  (t.mono le_top le_rfl).trans_eq (t.unit _)

theorem Ct.zero {T : Op} (t : Ct T) (x : U) : T ⊥ x = ⊥ := bot_unique (t.fst _ _)
theorem Ct.zero' {T : Op} (t : Ct T) (x : U) : T x ⊥ = ⊥ := bot_unique (t.snd _ _)

theorem Tri.ct {T : Op} (h : Tri T) : Ct T := ⟨fun _ _ _ _ => h.mono,fun x => ⟨h.unit x,h.one x⟩⟩

def smallSquare := (Iio (⊤ : U)) ×ˢ (Iio (⊤ : U))

structure Cs (S : Op) : Prop where
  surj : Function.Surjective (Function.uncurry S)
  mono : Increasing S
  inner : ContinuousOn (Function.uncurry S) smallSquare

theorem Conorm.cs {S : Op} (s : Conorm S) (h : Cont S) : Cs S :=
  ⟨fun x => ⟨(x,⊥),s.one x⟩,s.mono,h.continuousOn⟩

def RightC (T : Op) : Prop := ∀ x y : U, x < ⊤ → y < ⊤ →
    T x y = ⨅ u, ⨅ (_ : x < u), ⨅ v, ⨅ (_ : y < v), T u v

def LeftC (T : Op) : Prop := ∀ x y : U, ⊥ < x → ⊥ < y →
    T x y = ⨆ u, ⨆ (_ : u < x), ⨆ v, ⨆ (_ : v < y), T u v

def Zone (k : Bool) (x : U) := k = false ∨ x < ⊤

structure Valid (k : Bool) (f : U → U) : Prop where
  first : f ⊥ = ⊤
  anti : Antitone f
  left : ∀ x, Zone k x → f x = leftV f x
  last : k = true → f ⊤ = ⊥

def Tensor (k : Bool) := {f : U → U // Valid k f}

instance {k : Bool} : CoeFun (Tensor k) (fun _ => U → U) := ⟨fun f => f.val⟩

instance {k : Bool} : PartialOrder (Tensor k) := PartialOrder.lift (fun f : Tensor k => f.val)
  Subtype.val_injective

abbrev E := Tensor false

abbrev Eprime := Tensor true

theorem teq {k : Bool} {f g : Tensor k} (h : ∀ x, f x = g x) : f = g := Subtype.ext (funext h)

theorem Tensor.anti {k : Bool} (f : Tensor k) : Antitone f := f.property.anti

theorem Tensor.first {k : Bool} (f : Tensor k) : f ⊥ = ⊤ := f.property.first

theorem Tensor.left {k : Bool} (f : Tensor k) {x : U} (h : Zone k x) : f x = leftV f x :=
  f.property.left x h

theorem Tensor.last {k : Bool} (f : Tensor k) (p : k = true) : f ⊤ = ⊥ := f.property.last p

theorem allZ (x : U) : Zone false x := Or.inl rfl
theorem lowZ {k : Bool} {x : U} (h : x < ⊤) : Zone k x := Or.inr h

theorem usc_tensor {k : Bool} (f : Tensor k) {x : U} (p : Zone k x) :
    UpperSemicontinuousAt f x := by
  intro y h
  rw [f.left p,leftV] at h
  obtain ⟨t,h⟩ := iInf_lt_iff.mp h
  obtain ⟨l,h⟩ := iInf_lt_iff.mp h
  filter_upwards [lt_mem_nhds l] with z hz
  exact (f.anti (le_of_lt hz)).trans_lt h

def claim_1 : Prop := ∀ f : E, UpperSemicontinuous f

theorem prove_claim_1 : claim_1 := fun f x => usc_tensor f (allZ x)

theorem max_lower {S : Op} (m : Increasing S) (e : TwoSided S ⊥) (x y : U) :
    max x y ≤ S x y := max_le ((e x).2.ge.trans (m le_rfl bot_le)) ((e y).1.ge.trans (m bot_le le_rfl))

def claim_2 : Prop := ∀ S : Op, Cs S → TwoSided S ⊥ →
    ∀ x y, max x y ≤ S x y ∧ S x ⊤ = ⊤ ∧ S ⊤ y = ⊤

theorem prove_claim_2 : claim_2 := fun _ s e x y =>
  ⟨max_lower s.mono e x y,top_unique ((e ⊤).1.ge.trans (s.mono bot_le le_rfl)),
    top_unique ((e ⊤).2.ge.trans (s.mono le_rfl bot_le))⟩

def claim_3 : Prop := ∀ S : Op, Cs S → TwoSided S ⊥ → Cont S

theorem prove_claim_3 : claim_3 := by
  intro S s e
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases k : p ∈ smallSquare
  · exact (s.inner p k).continuousAt ((isOpen_Iio.prod isOpen_Iio).mem_nhds k)
  have v : max p.1 p.2 = ⊤ := by
    by_contra h
    exact k (max_lt_iff.mp (lt_top_iff_ne_top.mpr h))
  have u : S p.1 p.2 = ⊤ := top_unique (v.ge.trans (max_lower s.mono e _ _))
  change Tendsto (Function.uncurry S) (𝓝 p) (𝓝 (S p.1 p.2))
  rw [u]
  have l : Tendsto (fun x : U × U => max x.1 x.2) (𝓝 p) (𝓝 ⊤) := by
    rw [← v]
    exact (continuous_fst.max continuous_snd).continuousAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun x => max_lower s.mono e x.1 x.2) (fun _ => le_top)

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

def SegmentLaws (S : Op) (a b : U) : Prop :=
    (∀ x ∈ Icc a b, S a x = x ∧ S x a = x) ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, S x y ∈ Icc a b) ∧ Increasing S ∧
    (∀ x y z, S (S x y) z = S x (S y z))

theorem component_laws {S : Op} {a b : U} (c : Component S a b) : SegmentLaws S a b :=
  ⟨fun _ p => ⟨c.left_unit p.1,c.right_unit p.1⟩,
    fun _ p _ q => ⟨p.1.trans (c.s.fst _ _),c.cap p.2 q.2⟩,c.s.mono,c.s.assoc⟩

def unbox : Icc (⊥:U) ⊤ ≃o U :=
  ⟨⟨Subtype.val,fun u => ⟨u,bot_le,le_top⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩

def claim_4 : Prop := ∀ S : Op, Conorm S → Cont S →
    (∀ x ∈ Ioo (⊥:U) ⊤, S x x ≠ x →
      IsGreatest (Iic x ∩ Ids S) (floorId S x) ∧ IsLeast (Ici x ∩ Ids S) (ceilId S x) ∧
      SegmentLaws S (floorId S x) (ceilId S x) ∧ SegmentIsom S (floorId S x) (ceilId S x)) ∧
    ((∀ x, S x x = x → x = ⊥ ∨ x = ⊤) → WholeIsom S)

theorem prove_claim_4 : claim_4 := by
  intro S s c
  refine ⟨fun x _ k => ⟨floor_great s c x,ceil_least s c x,component_laws (component_at s c k).1,
    segment_rep (component_at s c k).1⟩,fun k => ?_⟩
  have d : Component S ⊥ ⊤ :=
    ⟨s,c,bot_lt_top,s.one _,s.top _,fun x p q l => (k x l).elim p.ne' q.ne⟩
  rcases segment_rep d with ⟨f,e,h⟩|⟨f,e,h⟩
  · exact Or.inl ⟨f.trans unbox,e,h⟩
  · exact Or.inr ⟨f.trans unbox,e,h⟩

noncomputable def Block (c p x : U) : U := if x = ⊥ then ⊤ else if x ≤ c then p else ⊥

theorem block_anti (c p : U) : Antitone (Block c p) := by
  intro x y h
  by_cases l : x = ⊥
  · simp [Block,l]
  have r : y ≠ ⊥ := fun e => l (bot_unique (h.trans e.le))
  simp only [Block,l,r,↓reduceIte]
  by_cases u : y ≤ c
  · simp [u,h.trans u]
  simp [u]

theorem block_left (c p x : U) : Block c p x = leftV (Block c p) x := by
  refine le_antisymm (le_iInf fun _ => le_iInf fun h => block_anti c p h.le) ?_
  by_cases l : x = ⊥
  · simp [Block,l]
  rcases le_or_gt x c with h|h
  · obtain ⟨y,k,q⟩ := exists_between (bot_lt_iff_ne_bot.mpr l)
    exact iInf₂_le_of_le y q (by simp [Block,l,h,k.ne',q.le.trans h])
  obtain ⟨y,k,q⟩ := exists_between h
  exact iInf₂_le_of_le y q (by simp [Block,(bot_lt_of_lt k).ne',k.not_ge])

theorem block_valid {k : Bool} {c : U} (q : Zone k c) (p : U) : Valid k (Block c p) := by
  refine ⟨by simp [Block],block_anti c p,fun x _ => block_left _ _ x,fun e => ?_⟩
  have l := q.resolve_left (by simp [e])
  simp [Block,l.not_ge]

noncomputable def block {k : Bool} {c : U} (q : Zone k c) (p : U) : Tensor k :=
  ⟨Block c p,block_valid q p⟩

noncomputable def om (r x : U) := if x ≤ r then (⊤:U) else ⊥

theorem om_valid {k : Bool} {r : U} (h : Zone k r) : Valid k (om r) := by
  have e : om r = Block r ⊤ := by
    funext x
    by_cases l : x = ⊥ <;> simp [om,Block,l]
  rw [e]
  exact block_valid h _

noncomputable def omegaE {k : Bool} {r : U} (h : Zone k r) : Tensor k := ⟨om r,om_valid h⟩

theorem omega_val {k : Bool} {r : U} (h : Zone k r) (x : U) : omegaE h x = om r x := rfl

theorem om_inj : Function.Injective om := by
  have m {r s : U} (h : om r = om s) : r ≤ s := by
    by_contra! l
    have e := congrFun h r
    simp [om,l.not_ge] at e
  exact fun _ _ h => le_antisymm (m h) (m h.symm)

noncomputable instance {k : Bool} : OrderBot (Tensor k) where
  bot := omegaE (lowZ bot_lt_top)
  bot_le f x := by
    change om ⊥ x ≤ f x
    by_cases h : x = ⊥
    · rw [h,f.first];exact le_top
    simp [om,h]

theorem tensor_bottom {k : Bool} : (⊥ : Tensor k).val = om ⊥ := rfl

theorem tensor_bot_pt {k : Bool} (x : U) : (⊥ : Tensor k) x = om ⊥ x := rfl

noncomputable def conv (S T : Op) (f g : U → U) (x : U) :=
  ⨆ u, ⨆ v, ⨆ (_ : S u v = x), T (f u) (g v)

theorem conv_le {S T : Op} {f g : U → U} {x z : U} :
    conv S T f g x ≤ z ↔ ∀ u v, S u v = x → T (f u) (g v) ≤ z := by
  simp only [conv,iSup_le_iff]

theorem conv_term {S T : Op} {f g : U → U} {x u v : U} (l : S u v = x) :
    T (f u) (g v) ≤ conv S T f g x := conv_le.mp le_rfl u v l

theorem rect_range {S : Op} (e : TwoSided S ⊥) (c : Cont S) {u v x : U} (p : x ≤ S u v) :
    ∃ r s, r ≤ u ∧ s ≤ v ∧ S r s = x := by
  by_cases h : x ≤ u
  · exact ⟨x,⊥,h,bot_le,(e x).2⟩
  have k : Continuous (fun z => S u z) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,m,l⟩ := intermediate_value_Icc (bot_le : ⊥ ≤ v) k.continuousOn
    (show x ∈ Icc (S u ⊥) (S u v) from ⟨(e _).2.le.trans (le_of_not_ge h),p⟩)
  exact ⟨u,z,le_rfl,m.2,l⟩

theorem conv_anti {S T : Op} (e : TwoSided S ⊥) (c : Cont S) (t : Ct T)
    {f g : U → U} (p : Antitone f) (q : Antitone g) : Antitone (conv S T f g) := by
  intro x y l
  refine conv_le.mpr fun u v h => ?_
  obtain ⟨r,s,rp,sq,m⟩ := rect_range e c (l.trans_eq h.symm)
  exact (t.mono (p rp) (q sq)).trans (conv_term m)

theorem conv_first {k : Bool} {S T : Op} (e : TwoSided S ⊥) (t : Ct T) (f g : Tensor k) :
    conv S T f g ⊥ = ⊤ :=
  top_unique ((show T (f ⊥) (g ⊥) = ⊤ by rw [f.first,g.first,t.one]).ge.trans (conv_term (e _).1))

theorem conv_mono {S T : Op} (t : Ct T) {f g h l : U → U}
    (p : f ≤ h) (q : g ≤ l) : conv S T f g ≤ conv S T h l :=
  fun _ => conv_le.mpr fun _ _ m => (t.mono (p _) (q _)).trans (conv_term m)

def claim_5 : Prop := ∀ S T : Op, Ct T → Cs S → TwoSided S ⊥ →
    (∀ f g : E, Antitone (conv S T f g) ∧ conv S T f g ⊥ = ⊤) ∧
    ∀ f g h l : E, f ≤ h → g ≤ l → conv S T f g ≤ conv S T h l

theorem prove_claim_5 : claim_5 := fun _ _ t s e =>
  ⟨fun f g => ⟨conv_anti e (prove_claim_3 _ s e) t f.anti g.anti,conv_first e t f g⟩,
    fun _ _ _ _ p q => conv_mono t p q⟩

theorem upper_pair {T : Op} (t : Ct T) (h : RightC T) {X : Type} [TopologicalSpace X]
    {f g : X → U} {x : X} (p : UpperSemicontinuousAt f x) (q : UpperSemicontinuousAt g x) :
    UpperSemicontinuousAt (fun u => T (f u) (g u)) x := by
  intro r l
  change T (f x) (g x) < r at l
  rcases eq_or_lt_of_le (le_top : f x ≤ ⊤) with k|k
  · rw [k,t.unit] at l
    filter_upwards [q _ l] with u hu
    exact (t.snd _ _).trans_lt hu
  rcases eq_or_lt_of_le (le_top : g x ≤ ⊤) with m|m
  · rw [m,t.one] at l
    filter_upwards [p _ l] with u hu
    exact (t.fst _ _).trans_lt hu
  rw [h _ _ k m] at l
  obtain ⟨v,l⟩ := iInf_lt_iff.mp l
  obtain ⟨j,l⟩ := iInf_lt_iff.mp l
  obtain ⟨w,l⟩ := iInf_lt_iff.mp l
  obtain ⟨i,l⟩ := iInf_lt_iff.mp l
  filter_upwards [p _ j,q _ i] with u a b
  exact (t.mono a.le b.le).trans_lt l

noncomputable def score (T : Op) (f g : U → U) (p : U × U) := T (f p.1) (g p.2)

def fibre (S : Op) (x : U) := {p : U × U | S p.1 p.2 = x}

theorem fibre_compact {S : Op} (c : Cont S) (x : U) : IsCompact (fibre S x) :=
  (isClosed_eq c (continuous_const (y:=x))).isCompact

theorem score_upper {T : Op} (t : Ct T) (k : RightC T) (f g : E) :
    UpperSemicontinuous (score T f g) := by
  intro p
  exact upper_pair t k ((prove_claim_1 f p.1).comp (g:=Prod.fst) continuous_fst.continuousAt)
    ((prove_claim_1 g p.2).comp (g:=Prod.snd) continuous_snd.continuousAt)

theorem attained_E {S T : Op} (s : Conorm S) (c : Cont S) (t : Ct T) (k : RightC T)
    (f g : E) (x : U) : ∃ u v, S u v = x ∧ conv S T f g x = T (f u) (g v) := by
  have ne : (fibre S x).Nonempty := ⟨(x,⊥),s.one x⟩
  obtain ⟨p,l,m⟩ := UpperSemicontinuousOn.exists_isMaxOn ne (fibre_compact c x)
    ((score_upper t k f g).upperSemicontinuousOn _)
  refine ⟨p.1,p.2,l,le_antisymm (conv_le.mpr fun a b h => ?_) (conv_term l)⟩
  exact m (show (a,b) ∈ fibre S x from h)

def claim_6 : Prop := ∀ S T : Op, Tri T → RightC T → Conorm S → Cont S →
    ∀ (f g : E) (x : U), ∃ u v, S u v = x ∧ conv S T f g x = T (f u) (g v)

theorem prove_claim_6 : claim_6 := fun _ _ t k s c => attained_E s c t.ct k

theorem conv_upper {S T : Op} (s : Conorm S) (c : Cont S) (t : Ct T) (k : RightC T)
    (f g : E) : UpperSemicontinuous (conv S T f g) := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun r => ?_
  have e : conv S T f g ⁻¹' Ici r = Function.uncurry S '' (score T f g ⁻¹' Ici r) := by
    ext x
    constructor
    · intro p
      obtain ⟨a,b,h,m⟩ := attained_E s c t k f g x
      exact ⟨(a,b),(show r ≤ conv S T f g x from p).trans_eq m,h⟩
    rintro ⟨⟨u,v⟩,p,rfl⟩
    exact (show r ≤ T (f u) (g v) from p).trans (conv_term rfl)
  rw [e]
  exact (((score_upper t k f g).isClosed_preimage r).isCompact.image c).isClosed

theorem upper_left {f : U → U} (v : f ⊥ = ⊤) (m : Antitone f) {x : U} (k : UpperSemicontinuousAt f x) :
    f x = leftV f x := by
  refine le_antisymm (le_iInf fun _ => le_iInf fun p => m p.le) (le_of_not_gt fun h => ?_)
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with e|p
  · rw [← e,v] at h;exact not_top_lt h
  have := nhdsLT_neBot_of_exists_lt ⟨_,p⟩
  obtain ⟨u,l,v⟩ := ((eventually_mem_nhdsWithin (s:=Iio x) (a:=x)).and ((k _ h).filter_mono nhdsWithin_le_nhds)).exists
  exact v.not_ge (iInf₂_le_of_le u (mem_Iio.mp l) le_rfl)

theorem conv_valid {S T : Op} (s : Conorm S) (c : Cont S) (t : Ct T) (k : RightC T)
    (f g : E) : Valid false (conv S T f g) := by
  have m := conv_anti s.iden c t f.anti g.anti
  have v := conv_first s.iden t f g
  exact ⟨v,m,fun x _ => upper_left v m (conv_upper s c t k f g x),by simp⟩

def claim_7 : Prop := ∀ S T : Op, Conorm S → Cont S → Tri T → RightC T →
    ∀ f g : E, Valid false (conv S T f g)

theorem prove_claim_7 : claim_7 := fun _ _ s c t k => conv_valid s c t.ct k

def ClosedConv (k : Bool) (S T : Op) : Prop := ∀ f g : Tensor k, Valid k (conv S T f g)

def Hits (k : Bool) (S T : Op) : Prop :=
  ∀ (f g : Tensor k) (x : U), ∃ u v, S u v = x ∧ conv S T f g x = T (f u) (g v)

def Convolution (k : Bool) (S T : Op) :=
  ∃ W : Tensor k → Tensor k → Tensor k, Conorm W ∧ ∀ f g x, W f g x = conv S T f g x

theorem conv_comm {S T : Op} (s : Conorm S) (t : Tri T) (f g : U → U) :
    conv S T f g = conv S T g f := by
  have h (p q : U → U) : conv S T p q ≤ conv S T q p := by
    intro x
    refine conv_le.mpr fun u v e => ?_
    rw [t.comm]
    exact conv_term ((s.comm v u).trans e)
  exact le_antisymm (h f g) (h g f)

theorem conv_identity {S T : Op} (s : Conorm S) (t : Ct T) (f : U → U) :
    conv S T f (om ⊥) = f := by
  funext x
  refine le_antisymm (conv_le.mpr fun u v p => ?_) ?_
  · by_cases h : v = ⊥
    · rw [h,s.one] at p
      rw [p];exact t.fst _ _
    simp [om,h,t.zero']
  have e : T (f x) (om ⊥ ⊥) = f x := by simp [om,t.one]
  exact e.ge.trans (conv_term (s.one _))

theorem conv_assoc_left {k : Bool} {S T : Op} (s : Conorm S) (t : Tri T) (hit : Hits k S T)
    (f g h : Tensor k) (x : U) :
    conv S T (conv S T f g) h x ≤ conv S T f (conv S T g h) x := by
  refine conv_le.mpr fun p w l => ?_
  obtain ⟨u,v,q,r⟩ := hit f g p
  rw [r,t.assoc]
  exact (t.mono le_rfl (conv_term (S:=S) (f:=g) (g:=h) (u:=v) (v:=w) rfl)).trans
    (conv_term ((s.assoc u v w).symm.trans ((congrArg (fun a => S a w) q).trans l)))

theorem conv_assoc {k : Bool} {S T : Op} (s : Conorm S) (t : Tri T) (hit : Hits k S T)
    (f g h : Tensor k) : conv S T (conv S T f g) h = conv S T f (conv S T g h) := by
  funext x
  apply le_antisymm (conv_assoc_left s t hit f g h x)
  rw [conv_comm s t f,conv_comm s t g,conv_comm s t (conv S T f g) h,conv_comm s t f g]
  exact conv_assoc_left s t hit h g f x

theorem conv_algebra {k : Bool} {S T : Op} (s : Conorm S) (t : Tri T)
    (v : ClosedConv k S T) (hit : Hits k S T) : Convolution k S T := by
  let W (f g : Tensor k) : Tensor k := ⟨conv S T f g,v f g⟩
  have i (f : Tensor k) : W f ⊥ = f :=
    Subtype.ext (show conv S T f (om ⊥) = f.val from conv_identity s t.ct f)
  have e (f g : Tensor k) : W f g = W g f := Subtype.ext (conv_comm s t f g)
  exact ⟨W,⟨fun _ _ _ _ h l => conv_mono t.ct h l,fun f => ⟨(e _ _).trans (i f),i f⟩,
    e,fun f g h => Subtype.ext (conv_assoc s t hit f g h)⟩,fun _ _ _ => rfl⟩

def claim_8 : Prop := ∀ S T : Op, Conorm S → Cont S → Tri T → RightC T →
    Convolution false S T

theorem prove_claim_8 : claim_8 := fun _ _ s c t k =>
  conv_algebra s t (conv_valid s c t.ct k) (attained_E s c t.ct k)

theorem Convolution.closed {k : Bool} {S T : Op} (h : Convolution k S T) : ClosedConv k S T := by
  obtain ⟨W,_,e⟩ := h
  intro f g
  have v : (W f g).val = conv S T f g := funext (e f g)
  rw [← v]
  exact (W f g).property

theorem Convolution.units {k : Bool} {S T : Op} (h : Convolution k S T) (f : Tensor k) :
    conv S T (om ⊥) f = f.val ∧ conv S T f (om ⊥) = f.val := by
  obtain ⟨W,w,e⟩ := h
  exact ⟨(funext (e ⊥ f)).symm.trans (congrArg Subtype.val (w.unit f)),
    (funext (e f ⊥)).symm.trans (congrArg Subtype.val (w.one f))⟩

theorem Convolution.comm {k : Bool} {S T : Op} (h : Convolution k S T) (f g : Tensor k) :
    conv S T f g = conv S T g f := by
  obtain ⟨W,w,e⟩ := h
  exact (funext (e f g)).symm.trans ((congrArg Subtype.val (w.comm f g)).trans (funext (e g f)))

theorem Convolution.assoc {k : Bool} {S T : Op} (h : Convolution k S T) (f g l : Tensor k) :
    conv S T (conv S T f g) l = conv S T f (conv S T g l) := by
  obtain ⟨W,w,e⟩ := h
  have v (x y : Tensor k) : (W x y).val = conv S T x y := funext (e x y)
  rw [← v,← v g l,← v,← v f (W g l),w.assoc]

theorem om_product {k : Bool} {S T : Op} (s : Cs S) (t : Ct T) (h : Convolution k S T)
    {x y : U} (p : Zone k x) (q : Zone k y) :
    conv S T (om x) (om y) = om (S x y) ∧ Zone k (S x y) := by
  have m : Valid k (conv S T (om x) (om y)) := h.closed (omegaE p) (omegaE q)
  have e : conv S T (om x) (om y) (S x y) = ⊤ :=
    top_unique ((show T (om x x) (om y y) = ⊤ by simp [om,t.one]).ge.trans (conv_term rfl))
  refine ⟨funext fun z => ?_,?_⟩
  · by_cases l : z ≤ S x y
    · rw [om,ite_eq_left l];exact top_unique (e.ge.trans (m.anti l))
    rw [om,ite_eq_right l]
    refine bot_unique (conv_le.mpr fun u v w => ?_)
    by_cases a : u ≤ x
    · have b : ¬ v ≤ y := fun b => l (w.ge.trans (s.mono a b))
      simp [om,b,t.zero']
    simp [om,a,t.zero]
  · by_cases f : k = false
    · exact Or.inl f
    have r : k = true := by cases k <;> simp_all
    right
    refine lt_top_iff_ne_top.mpr fun z => ?_
    rw [z,m.last r] at e
    exact bot_ne_top e

theorem recover_S {k : Bool} {S T : Op} (s : Cs S) (t : Ct T) (h : Convolution k S T) :
    Conorm S ∧ Cont S := by
  have u {x : U} (p : Zone k x) : S ⊥ x = x ∧ S x ⊥ = x :=
    ⟨om_inj ((om_product s t h (lowZ bot_lt_top) p).1.symm.trans (h.units (omegaE p)).1),
      om_inj ((om_product s t h p (lowZ bot_lt_top)).1.symm.trans (h.units (omegaE p)).2)⟩
  have left (y : U) : S ⊤ y = ⊤ :=
    top_unique (le_of_forall_lt_imp_le_of_dense fun x p =>
      (u (lowZ p)).2.ge.trans (s.mono le_top bot_le))
  have right (y : U) : S y ⊤ = ⊤ :=
    top_unique (le_of_forall_lt_imp_le_of_dense fun x p =>
      (u (lowZ p)).1.ge.trans (s.mono bot_le le_top))
  have iden : TwoSided S ⊥ := by
    intro x
    rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl|p
    · exact ⟨right _,left _⟩
    exact u (lowZ p)
  refine ⟨⟨s.mono,iden,fun x y => ?_,fun x y z => ?_⟩,prove_claim_3 _ s iden⟩
  · rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl|p
    · rw [left,right]
    rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl|q
    · rw [left,right]
    apply om_inj
    rw [← (om_product s t h (lowZ p) (lowZ q)).1,← (om_product s t h (lowZ q) (lowZ p)).1]
    exact h.comm (omegaE (lowZ p)) (omegaE (lowZ q))
  · rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl|p
    · simp only [left]
    rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl|q
    · simp only [left,right]
    rcases eq_or_lt_of_le (le_top : z ≤ ⊤) with rfl|r
    · simp only [right]
    have l := om_product s t h (lowZ p) (lowZ q)
    have m := om_product s t h (lowZ q) (lowZ r)
    apply om_inj
    rw [← (om_product s t h l.2 (lowZ r)).1,← (om_product s t h (lowZ p) m.2).1,
      ← l.1,← m.1]
    exact h.assoc (omegaE (lowZ p)) (omegaE (lowZ q)) (omegaE (lowZ r))

def claim_9 : Prop := ∀ S T : Op, Ct T → Cs S → Convolution false S T → Conorm S ∧ Cont S

theorem prove_claim_9 : claim_9 := fun _ _ t s => recover_S s t

theorem not_max {S : Op} (s : Conorm S) (m : S ≠ max) : ∃ z, S z z ≠ z := by
  by_contra! h
  apply m
  funext x y
  exact le_antisymm ((s.mono (le_max_left x y) (le_max_right x y)).trans_eq (h _))
    (max_lower s.mono s.iden x y)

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

structure Breakpoint (S : Op) (c : U) : Prop where
  pos : ⊥ < c
  dbl : c < S c c
  trip : S c c < S (S c c) c
  fin : S (S c c) c < ⊤
  strict : ∀ u < c, S c u < S c c

theorem Breakpoint.small {S : Op} {c : U} (p : Breakpoint S c) : c < ⊤ :=
  p.dbl.trans (p.trip.trans p.fin)

theorem Breakpoint.corner {S : Op} (s : Conorm S) {c u v : U} (p : Breakpoint S c)
    (h : S u v = S c c) (l : u ≤ c) (r : v ≤ c) : u = c ∧ v = c := by
  constructor
  · exact l.eq_or_lt.resolve_right fun e =>
      (p.strict _ e).not_ge (h.ge.trans ((s.comm u v).le.trans (s.mono r le_rfl)))
  exact r.eq_or_lt.resolve_right fun e => (p.strict _ e).not_ge (h.ge.trans (s.mono l le_rfl))

theorem breakpoint_exists {S : Op} (s : Conorm S) (ct : Cont S) (m : S ≠ max) :
    ∃ c, Breakpoint S c := by
  obtain ⟨z,h⟩ := not_max s m
  obtain ⟨C,l,r⟩ := component_at s ct h
  obtain ⟨w,_,g⟩ := build_halves C (show z ∈ Ioo _ _ from ⟨l,r⟩)
  let c := w 2
  have pc := (g.mem 2).1
  have d : c < S c c := C.progress pc pc.le (g.mem 2).2
  have v : S c c < ceilId S z := (g.halve 1).trans_lt (g.mem 1).2
  have q : S (S c c) c < ceilId S z := by
    have u : S (S c c) (S c c) = w 0 := by
      rw [show S c c = w 1 from g.halve 1,g.halve 0]
    exact (s.mono le_rfl d.le).trans_lt (u.trans_lt (g.mem 0).2)
  refine ⟨c,⟨bot_lt_of_lt pc,d,C.progress pc (pc.trans d).le v,lt_top_of_lt q,?_⟩⟩
  intro u k
  rcases le_total (floorId S z) u with e|e
  · exact component_strict C pc.le e k v
  exact ((s.mono le_rfl e).trans_eq (C.right_unit pc.le)).trans_lt d

theorem block_val {x c : U} (p : ⊥ < x) (h : x ≤ c) (r : U) : Block c r x = r := by
  simp [Block,p.ne',h]

theorem block_end {c x : U} (p : c < x) (r : U) : Block c r x = ⊥ := by
  simp [Block,(bot_lt_of_lt p).ne',p.not_ge]

theorem block_pair_up {S T : Op} (s : Conorm S) (t : Ct T) {c x : U}
    (p : c < x) (r u : U) :
    conv S T (Block c r) (Block c u) x ≤ T r u := by
  refine conv_le.mpr fun z w e => ?_
  by_cases a : c < z
  · rw [block_end a,t.zero];exact bot_le
  by_cases b : c < w
  · rw [block_end b,t.zero'];exact bot_le
  have h : z ≠ ⊥ := fun k => b (p.trans_eq (e.symm.trans (by rw [k,s.unit])))
  have l : w ≠ ⊥ := fun k => a (p.trans_eq (e.symm.trans (by rw [k,s.one])))
  rw [block_val (bot_lt_iff_ne_bot.mpr h) (le_of_not_gt a),
    block_val (bot_lt_iff_ne_bot.mpr l) (le_of_not_gt b)]

theorem block_support {S T : Op} (s : Conorm S) (t : Ct T) {c x : U}
    (p : S c c < x) (r u : U) : conv S T (Block c r) (Block c u) x = ⊥ := by
  refine bot_unique (conv_le.mpr fun z w e => ?_)
  rcases le_or_gt z c with h|h
  · have k : c < w := lt_of_not_ge fun k => p.not_ge (e.ge.trans (s.mono h k))
    rw [block_end k,t.zero']
  rw [block_end h,t.zero]

theorem block_pair {S T : Op} (s : Conorm S) (ct : Cont S) (t : Ct T)
    {c x : U} (p : c < x) (l : x ≤ S c c) (r u : U) :
    conv S T (Block c r) (Block c u) x = T r u := by
  obtain ⟨a,b,k,q,e⟩ := rect_range s.iden ct l
  have pa : ⊥ < a := bot_lt_iff_ne_bot.mpr fun h =>
    p.not_ge (e.ge.trans ((show S a b = b by rw [h,s.unit]).le.trans q))
  have pb : ⊥ < b := bot_lt_iff_ne_bot.mpr fun h =>
    p.not_ge (e.ge.trans ((show S a b = a by rw [h,s.one]).le.trans k))
  refine le_antisymm (block_pair_up s t p r u) ?_
  have h := conv_term (f:=Block c r) (g:=Block c u) (T:=T) e
  rwa [block_val pa k,block_val pb q] at h

theorem block_triple {S T : Op} (s : Conorm S) (ct : Cont S) (t : Ct T)
    {c x : U} (p : S c c < x) (l : x ≤ S (S c c) c) (r u v : U) :
    conv S T (conv S T (Block c r) (Block c u)) (Block c v) x = T (T r u) v := by
  have e {a b : U} (z : S a b = x) (k : a ≤ S c c) (q : b ≤ c) :
      T (conv S T (Block c r) (Block c u) a) (Block c v b) = T (T r u) v := by
    have pa : c < a := lt_of_not_ge fun h => p.not_ge (z.ge.trans (s.mono h q))
    have pb : ⊥ < b := bot_lt_iff_ne_bot.mpr fun h =>
      p.not_ge (z.ge.trans ((show S a b = a by rw [h,s.one]).le.trans k))
    rw [block_pair s ct t pa k,block_val pb q]
  refine le_antisymm (conv_le.mpr fun a b z => ?_) ?_
  · rcases le_or_gt a (S c c) with h|h
    · rcases le_or_gt b c with d|d
      · exact (e z h d).le
      rw [block_end d,t.zero'];exact bot_le
    rw [block_support s t h,t.zero];exact bot_le
  obtain ⟨a,b,k,q,z⟩ := rect_range s.iden ct l
  exact (e z k q).ge.trans (conv_term z)

theorem recover_T {k : Bool} {S T : Op} (s : Cs S) (t : Ct T)
    (h : Convolution k S T) (m : S ≠ max) : Tri T := by
  obtain ⟨d,ct⟩ := recover_S s t h
  obtain ⟨c,p⟩ := breakpoint_exists d ct m
  let f (x : U) : Tensor k := block (lowZ p.small) x
  have comm (r u : U) : T r u = T u r := by
    have e := congrFun (h.comm (f r) (f u)) (S c c)
    change conv S T (Block c r) (Block c u) (S c c) =
      conv S T (Block c u) (Block c r) (S c c) at e
    rwa [block_pair d ct t p.dbl le_rfl,block_pair d ct t p.dbl le_rfl] at e
  refine ⟨⟨t.one,comm,fun {_ _ _ _} l q => t.mono l q⟩,fun r u v => ?_⟩
  have e := h.assoc (f r) (f u) (f v)
  let g : Tensor k := ⟨conv S T (f u) (f v),h.closed _ _⟩
  have y := congrFun (e.trans (h.comm (f r) g)) (S (S c c) c)
  change conv S T (conv S T (Block c r) (Block c u)) (Block c v) (S (S c c) c) =
    conv S T (conv S T (Block c u) (Block c v)) (Block c r) (S (S c c) c) at y
  rwa [block_triple d ct t p.trip le_rfl,block_triple d ct t p.trip le_rfl,comm (T u v) r] at y

def claim_10 : Prop := ∀ S T : Op, Ct T → Cs S → Convolution false S T → S ≠ max → Tri T

theorem prove_claim_10 : claim_10 := fun _ _ t s => recover_T s t

noncomputable def incline (c t x : U) : ℝ := t.val + (1-t.val)*((c.val-x.val)/c.val)

theorem incline_pos {c : U} (p : ⊥ < c) {x : U} (q : x ≤ c) (t : U) :
    incline c t x ∈ Icc (0:ℝ) 1 := by
  have l : 0 < c.val := p
  have r := sub_nonneg.mpr (show x.val ≤ c.val from q)
  have k : (c.val-x.val)/c.val ≤ 1 := (div_le_one l).mpr (sub_le_self _ x.property.1)
  have w := sub_nonneg.mpr t.property.2
  exact ⟨add_nonneg t.property.1 (mul_nonneg w (div_nonneg r l.le)),
    (add_le_add_right (mul_le_of_le_one_right w k) _).trans_eq (add_sub_cancel _ _)⟩

noncomputable def ramp {c : U} (p : ⊥ < c) (t x : U) : U :=
  if h : x ≤ c then ⟨incline c t x,incline_pos p h t⟩ else ⊥

theorem ramp_val {c x : U} (p : ⊥ < c) (q : x ≤ c) (t : U) :
    (ramp p t x).val = incline c t x := by rw [ramp,dite_eq_left q]

theorem ramp_cut {c x : U} (p : ⊥ < c) (q : c < x) (t : U) :
    ramp p t x = ⊥ := by rw [ramp,dite_eq_right q.not_ge]

theorem ramp_base {c : U} (p : ⊥ < c) (t : U) : ramp p t c = t := by
  apply Subtype.ext
  rw [ramp_val p le_rfl]
  simp [incline]

theorem ramp_high {c x t : U} (p : ⊥ < c) (q : x < c) (h : t < ⊤) : t < ramp p t x := by
  change t.val < (ramp p t x).val
  rw [ramp_val p q.le,incline]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (show t.val < 1 from h))
    (div_pos (sub_pos.mpr (show x.val < c.val from q)) (show 0 < c.val from p)))

theorem ramp_first {c : U} (p : ⊥ < c) (t : U) : ramp p t ⊥ = ⊤ := by
  apply Subtype.ext
  rw [ramp_val p bot_le]
  change t.val+(1-t.val)*((c.val-0)/c.val) = 1
  rw [sub_zero,div_self (show 0 < c.val from p).ne',mul_one,add_sub_cancel]

theorem ramp_anti {c : U} (p : ⊥ < c) (t : U) : Antitone (ramp p t) := by
  intro x y l
  rcases le_or_gt y c with q|q
  · change (ramp p t y).val ≤ (ramp p t x).val
    rw [ramp_val p q,ramp_val p (l.trans q),incline,incline]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub_left (show x.val ≤ y.val from l) _) c.property.1)
      (sub_nonneg.mpr t.property.2)) _
  rw [ramp_cut p q];exact bot_le

theorem ramp_upper {c : U} (p : ⊥ < c) (t : U) : UpperSemicontinuous (ramp p t) := by
  intro x y h
  rcases le_or_gt x c with l|l
  · have k : incline c t x < y.val := (ramp_val p l t).ge.trans_lt
      (show (ramp p t x).val < y.val from h)
    have f : Continuous (incline c t) := by unfold incline;fun_prop
    filter_upwards [f.continuousAt.tendsto.eventually (eventually_lt_nhds k)] with z hz
    rcases le_or_gt z c with q|q
    · exact (ramp_val p q t).trans_lt hz
    rw [ramp_cut p q];exact bot_lt_of_lt h
  filter_upwards [lt_mem_nhds l] with z hz
  rw [ramp_cut p hz];exact bot_lt_of_lt h

theorem ramp_valid {k : Bool} {c : U} (p : ⊥ < c) (l : c < ⊤) (t : U) : Valid k (ramp p t) :=
  ⟨ramp_first p t,ramp_anti p t,fun x _ => upper_left (ramp_first p t)
    (ramp_anti p t) (ramp_upper p t x),fun _ => ramp_cut p l t⟩

theorem ramp_corner {S T : Op} (s : Conorm S) (t : Ct T) {c : U} (p : Breakpoint S c)
    (x y : U) : conv S T (ramp p.pos x) (ramp p.pos y) (S c c) = T x y := by
  refine le_antisymm (conv_le.mpr fun u v e => ?_) ?_
  · rcases le_or_gt u c with h|h
    · rcases le_or_gt v c with l|l
      · obtain ⟨rfl,rfl⟩ := p.corner s e h l
        rw [ramp_base,ramp_base]
      rw [ramp_cut _ l,t.zero'];exact bot_le
    rw [ramp_cut _ h,t.zero];exact bot_le
  have m := conv_term (S:=S) (T:=T) (f:=ramp p.pos x) (g:=ramp p.pos y) (u:=c) (v:=c) rfl
  rwa [ramp_base,ramp_base] at m

theorem diag_below {S : Op} (s : Conorm S) (ct : Cont S) {x c : U} (p : x < S c c) :
    ∃ r < c, S r r = x := by
  have u : Continuous (fun r => S r r) := ct.comp (continuous_id.prodMk continuous_id)
  obtain ⟨r,l,k⟩ := intermediate_value_Icc (bot_le : ⊥ ≤ c) u.continuousOn
    (show x ∈ Icc (S ⊥ ⊥) (S c c) by rw [s.one];exact ⟨bot_le,p.le⟩)
  exact ⟨r,lt_of_not_ge fun h => p.not_ge ((s.mono h h).trans_eq k),k⟩

theorem recover_right {k : Bool} {S T : Op} (s : Cs S) (t : Ct T)
    (h : Convolution k S T) (m : S ≠ max) : RightC T := by
  obtain ⟨d,ct⟩ := recover_S s t h
  obtain ⟨c,p⟩ := breakpoint_exists d ct m
  intro x y px py
  refine le_antisymm (le_iInf fun _ => le_iInf fun hx => le_iInf fun _ =>
    le_iInf fun hy => t.mono hx.le hy.le) ?_
  let f (z : U) : Tensor k := ⟨ramp p.pos z,ramp_valid p.pos p.small z⟩
  have l : Valid k (conv S T (ramp p.pos x) (ramp p.pos y)) := h.closed (f x) (f y)
  rw [← ramp_corner d t p x y,l.left _ (lowZ (p.trip.trans p.fin))]
  refine le_iInf fun z => le_iInf fun q => ?_
  obtain ⟨r,b,e⟩ := diag_below d ct q
  exact iInf₂_le_of_le _ (ramp_high p.pos b px) (iInf₂_le_of_le _
    (ramp_high p.pos b py) (conv_term e))

def claim_11 : Prop := ∀ S T : Op, Ct T → Cs S → Convolution false S T → S ≠ max → RightC T

theorem prove_claim_11 : claim_11 := fun _ _ t s => recover_right s t

theorem conv_max {k : Bool} {T : Op} (t : Ct T) (f g : Tensor k) (x : U) :
    conv max T f g x = max (f x) (g x) := by
  refine le_antisymm (conv_le.mpr fun u v h => ?_) (max_le ?_ ?_)
  · rcases max_choice u v with e|e
    · rw [← h,e];exact le_max_of_le_left (t.fst _ _)
    rw [← h,e];exact le_max_of_le_right (t.snd _ _)
  · have e := conv_term (f:=f) (g:=g) (T:=T) (S:=max) (u:=x) (v:=⊥) (max_eq_left bot_le)
    rwa [g.first,t.one] at e
  · have e := conv_term (f:=f) (g:=g) (T:=T) (S:=max) (u:=⊥) (v:=x) (max_eq_right bot_le)
    rwa [f.first,t.unit] at e

theorem valid_max {k : Bool} (f g : Tensor k) : Valid k (fun x => max (f x) (g x)) := by
  have z : max (f ⊥) (g ⊥) = ⊤ := by rw [f.first,g.first,max_self]
  have m : Antitone (fun x => max (f x) (g x)) :=
    fun _ _ p => max_le_max (f.anti p) (g.anti p)
  refine ⟨z,m,fun x p => upper_left z m ?_,fun l => ?_⟩
  · intro y h
    obtain ⟨a,b⟩ := max_lt_iff.mp h
    filter_upwards [usc_tensor f p y a,usc_tensor g p y b] with t l r
    exact max_lt l r
  rw [f.last l,g.last l,max_self]

theorem max_convolution {k : Bool} {T : Op} (t : Ct T) : Convolution k max T := by
  let W (f g : Tensor k) : Tensor k := ⟨fun x => max (f x) (g x),valid_max f g⟩
  have q (f : Tensor k) : W f ⊥ = f := teq fun x =>
    max_eq_left ((show (⊥ : Tensor k) ≤ f from bot_le) x)
  have e (f g : Tensor k) : W f g = W g f := teq fun _ => max_comm _ _
  exact ⟨W,⟨fun _ _ _ _ p h x => max_le_max (p x) (h x),
    fun f => ⟨(e _ _).trans (q f),q f⟩,e,fun _ _ _ => teq fun _ => max_assoc _ _ _⟩,
    fun _ _ _ => (conv_max t _ _ _).symm⟩

def claim_12 : Prop := ∀ S T : Op, Ct T → Cs S →
    (Convolution false S T ↔ Conorm S ∧ Cont S ∧ (S ≠ max → Tri T ∧ RightC T))

theorem prove_claim_12 : claim_12 := by
  intro S T t s
  constructor
  · intro h
    exact ⟨(recover_S s t h).1,(recover_S s t h).2,
      fun m => ⟨recover_T s t h m,recover_right s t h m⟩⟩
  rintro ⟨u,v,k⟩
  by_cases m : S = max
  · rw [m];exact max_convolution t
  exact prove_claim_8 _ _ u v (k m).1 (k m).2

open scoped ENNReal

def DCond (F : ℝ≥0∞ → U) : Prop :=
  Monotone F ∧ F 0 = ⊥ ∧ F ⊤ = ⊤ ∧
    ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousWithinAt F (Iic x) x

def Ddf := {F : ℝ≥0∞ → U // DCond F}

instance : CoeFun Ddf (fun _ => ℝ≥0∞ → U) := ⟨fun F => F.val⟩
instance : PartialOrder Ddf := PartialOrder.lift (fun F : Ddf => F.val) Subtype.val_injective

theorem Ddf.mono (F : Ddf) : Monotone F := F.property.1

theorem Ddf.zero (F : Ddf) : F 0 = ⊥ := F.property.2.1

theorem Ddf.inf (F : Ddf) : F ⊤ = ⊤ := F.property.2.2.1

noncomputable def leftD (F : Ddf) (t : ℝ≥0∞) := ⨆ r, ⨆ (_ : r < t), F r

theorem Ddf.left (F : Ddf) {t : ℝ≥0∞} (p : t ≠ ⊤) : leftD F t = F t := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun h => F.mono h.le) ?_
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e | h
  · rw [← e, F.zero]; exact bot_le
  have := nhdsLT_neBot_of_exists_lt ⟨_,h⟩
  apply le_of_tendsto (continuousWithinAt_Iio_iff_Iic.mpr
    (F.property.2.2.2 t h (lt_top_iff_ne_top.mpr p)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_iSup₂_of_le r (mem_Iio.mp hr) le_rfl

theorem ddf_ext {F G : Ddf} (h : ∀ t, F t = G t) : F = G := Subtype.ext (funext h)

noncomputable def step0 : Ddf :=
  ⟨fun x => if x = 0 then ⊥ else ⊤,by
    refine ⟨?_,by simp,by simp,fun x p _ => ?_⟩
    · intro x y h
      by_cases l : x = 0
      · simp [l]
      have v : y ≠ 0 := fun k => l (bot_unique (h.trans k.le))
      simp [l,v]
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (by filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p)] with t ht
          exact ite_eq_right (ne_of_gt ht)) (ite_eq_right p.ne')⟩

noncomputable instance : OrderTop Ddf where
  top := step0
  le_top f t := by
    change f t ≤ if t = 0 then ⊥ else ⊤
    split
    · rw [‹t = 0›,f.zero]
    exact le_top

theorem top_ddf (t : ℝ≥0∞) : (⊤:Ddf) t = if t = 0 then ⊥ else ⊤ := rfl

def WeakTo (F : ℕ → Ddf) (G : Ddf) := ∀ x, ContinuousAt G x →
  Tendsto (fun n => F n x) atTop (𝓝 (G x))

def Segment := {p : ℝ≥0∞ × ℝ≥0∞ // p.1 < p.2}

theorem avoid (p : Segment) (u : ℝ≥0∞) :
    ∃ q : Segment, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧ u ∉ Icc q.val.1 q.val.2 := by
  obtain ⟨a,h,k⟩ := exists_between p.property
  rcases lt_or_ge u a with ua|au
  · exact ⟨⟨(a,p.val.2),k⟩,h.le,le_rfl,fun q => ua.not_ge q.1⟩
  obtain ⟨b,l,m⟩ := exists_between h
  exact ⟨⟨(p.val.1,b),l⟩,le_rfl,m.le.trans k.le,fun q => (m.trans_le au).not_ge q.2⟩

theorem ddf_point (F : Ddf) {a b : ℝ≥0∞} (h : a < b) :
    ∃ z ∈ Ioo a b, ContinuousAt F z := by
  obtain ⟨l,p,q⟩ := exists_between h
  obtain ⟨r,d,e⟩ := exists_between q
  by_contra! k
  have v : {x | ¬ ContinuousAt F x}.Nonempty := ⟨l,k _ ⟨p,q⟩⟩
  obtain ⟨u,hu⟩ := F.mono.countable_not_continuousAt.exists_eq_range v
  choose f hf using avoid
  let boxes : ℕ → Segment := Nat.rec ⟨(l,r),d⟩ (fun n s => f s (u n))
  have left : Monotone (fun n => (boxes n).val.1) :=
    monotone_nat_of_le_succ fun n => (hf (boxes n) (u n)).1
  have right : Antitone (fun n => (boxes n).val.2) :=
    antitone_nat_of_succ_le fun n => (hf (boxes n) (u n)).2.1
  let x := ⨆ n, (boxes n).val.1
  have mem : ∀ i, x ∈ Icc (boxes i).val.1 (boxes i).val.2 := by
    intro i
    refine ⟨le_iSup (fun n => (boxes n).val.1) i, iSup_le fun j => ?_⟩
    rcases le_total i j with m|m
    · exact (boxes j).property.le.trans (right m)
    · exact (left m).trans (boxes i).property.le
  have z : x ∈ {t | ¬ ContinuousAt F t} := k x ⟨p.trans_le (mem 0).1,(mem 0).2.trans_lt e⟩
  rw [hu] at z
  obtain ⟨n,hn⟩ := z
  have w : u n ∉ Icc (boxes (n+1)).val.1 (boxes (n+1)).val.2 := (hf _ _).2.2
  exact w (hn.symm ▸ mem (n+1))

noncomputable def atR (F : Ddf) (x : ℝ) : ℝ := (F (ENNReal.ofReal x)).val

theorem atR_mono (F : Ddf) : Monotone (atR F) :=
  fun _ _ h => F.mono (ENNReal.ofReal_le_ofReal h)

theorem atR_neg (F : Ddf) {x : ℝ} (p : x ≤ 0) : atR F x = 0 := by
  rw [atR,ENNReal.ofReal_of_nonpos p,F.zero];rfl

theorem atR_bounds (F : Ddf) (x : ℝ) : atR F x ∈ Icc (0:ℝ) 1 := (F (ENNReal.ofReal x)).property

theorem atR_dense (F : Ddf) {x y : ℝ} (p : 0 ≤ x) (q : x < y) :
    ∃ t ∈ Ioo x y, ContinuousAt F (ENNReal.ofReal t) := by
  obtain ⟨z,l,k⟩ := ddf_point F ((ENNReal.ofReal_lt_ofReal_iff (p.trans_lt q)).mpr q)
  have n := (lt_of_lt_of_le l.2 (le_top : ENNReal.ofReal y ≤ ⊤)).ne
  refine ⟨z.toReal,⟨?_,?_⟩,by rwa [ENNReal.ofReal_toReal n]⟩
  · simpa [ENNReal.toReal_ofReal p] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top n).mpr l.1
  simpa [ENNReal.toReal_ofReal (p.trans q.le)] using
    (ENNReal.toReal_lt_toReal n ENNReal.ofReal_ne_top).mpr l.2

def LevySide (F G : Ddf) (t : ℝ) :=
  ∀ x ∈ Ico 0 (1/t), atR F (x-t) - t ≤ atR G x ∧ atR G x ≤ atR F (x+t) + t

def LevyOK (F G : Ddf) (t : ℝ) := 0 < t ∧ t ≤ 1 ∧ LevySide F G t ∧ LevySide G F t

def Advance (F G : Ddf) (t : ℝ) :=
  ∀ x ∈ Ico 0 (1/t), atR F x ≤ atR G (x+t) + t

theorem advance_side {F G : Ddf} {t : ℝ} (p : 0 < t) (h : Advance F G t) (k : Advance G F t) :
    LevySide F G t := by
  intro x l
  refine ⟨?_,k _ l⟩
  rcases le_total (x-t) 0 with q|q
  · rw [atR_neg _ q]
    exact (sub_nonpos.mpr p.le).trans (atR_bounds _ _).1
  have e := h (x-t) ⟨q,(sub_lt_self x p).trans l.2⟩
  rw [sub_add_cancel] at e
  exact sub_le_iff_le_add.mpr e

theorem levy_iff (F G : Ddf) (t : ℝ) :
    LevyOK F G t ↔ 0 < t ∧ t ≤ 1 ∧ Advance F G t ∧ Advance G F t := by
  exact ⟨fun ⟨p,q,h,k⟩ => ⟨p,q,fun _ l => (k _ l).2,fun _ l => (h _ l).2⟩,
    fun ⟨p,q,h,k⟩ => ⟨p,q,advance_side p h k,advance_side p k h⟩⟩

noncomputable def levy (F G : Ddf) := sInf {t | LevyOK F G t}

theorem adv_one (F G : Ddf) : Advance F G 1 :=
  fun x _ => (atR_bounds _ _).2.trans (le_add_of_nonneg_left (atR_bounds G (x+1)).1)

theorem levy_one (F G : Ddf) : LevyOK F G 1 :=
  (levy_iff _ _ _).mpr ⟨zero_lt_one,le_rfl,adv_one _ _,adv_one _ _⟩

theorem levy_set (F G : Ddf) : {t | LevyOK F G t}.Nonempty := ⟨1,levy_one F G⟩

theorem levy_lb (F G : Ddf) : BddBelow {t | LevyOK F G t} := ⟨0,fun _ h => h.1.le⟩

theorem levy_le {F G : Ddf} {t : ℝ} (h : LevyOK F G t) : levy F G ≤ t :=
  csInf_le (levy_lb F G) h

theorem levy_nonneg (F G : Ddf) : 0 ≤ levy F G := le_csInf (levy_set _ _) fun _ h => h.1.le

theorem levy_small (F G : Ddf) : levy F G ≤ 1 := levy_le (levy_one F G)

theorem levy_symm (F G : Ddf) : levy F G = levy G F := by
  have h : {t | LevyOK F G t} = {t | LevyOK G F t} := by
    ext t
    exact and_congr Iff.rfl (and_congr Iff.rfl and_comm)
  exact congrArg sInf h

theorem advance_grow {F G : Ddf} {t u : ℝ} (p : 0 < t) (q : t ≤ u) (h : Advance F G t) :
    Advance F G u := fun x hx =>
  (h x ⟨hx.1,hx.2.trans_le (one_div_le_one_div_of_le p q)⟩).trans
    (add_le_add (atR_mono G (add_le_add_right q x)) q)

theorem dist_gives {F G : Ddf} {t : ℝ} (p : levy F G < t) :
    Advance F G t ∧ Advance G F t := by
  obtain ⟨u,h,q⟩ := exists_lt_of_csInf_lt (levy_set _ _) p
  obtain ⟨k,_,f,g⟩ := (levy_iff _ _ _).mp h
  exact ⟨advance_grow k q.le f,advance_grow k q.le g⟩

theorem levy_refl (F : Ddf) : levy F F = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t p => ?_) (levy_nonneg _ _)
  rcases le_total t 1 with h|h
  · have k : Advance F F t := fun _ _ =>
      (atR_mono _ (le_add_of_nonneg_right p.le)).trans (le_add_of_nonneg_right p.le)
    exact levy_le ((levy_iff _ _ _).mpr ⟨p,h,k,k⟩)
  exact (levy_small _ _).trans h

theorem step_room {x t u : ℝ} (p : 0 < t) (q : 0 < u) (r : t+u ≤ 1) (h : x < 1/(t+u)) :
    x+t < 1/u := by
  have k : 1 ≤ 1/(t+u) := (one_le_div (add_pos p q)).mpr r
  have v : t*u ≤ t := mul_le_of_le_one_right p.le (by linarith)
  have w : 1/(t+u)*u + 1/(t+u)*t = 1 := by
    rw [← mul_add,add_comm u t,div_mul_cancel₀ _ (add_pos p q).ne']
  rw [lt_div_iff₀ q,add_mul]
  linarith [mul_lt_mul_of_pos_right h q,mul_le_mul_of_nonneg_right k p.le]

theorem advance_add {F G H : Ddf} {t u : ℝ} (p : 0 < t) (q : 0 < u)
    (r : t+u ≤ 1) (h : Advance F G t) (k : Advance G H u) : Advance F H (t+u) := by
  intro x hx
  have a := h x ⟨hx.1,hx.2.trans_le (one_div_le_one_div_of_le p (le_add_of_nonneg_right q.le))⟩
  have b := k (x+t) ⟨add_nonneg hx.1 p.le,step_room p q r hx.2⟩
  rw [add_assoc x t u] at b
  linarith

theorem levy_triangle (F G H : Ddf) : levy F H ≤ levy F G + levy G H := by
  refine le_of_forall_gt_imp_ge_of_dense fun r h => ?_
  let e := (r - (levy F G + levy G H))/2
  let t := levy F G + e
  let u := levy G H + e
  have d : 0 < e := half_pos (sub_pos.mpr h)
  have a : 0 < t := add_pos_of_nonneg_of_pos (levy_nonneg _ _) d
  have b : 0 < u := add_pos_of_nonneg_of_pos (levy_nonneg _ _) d
  have p := dist_gives (show levy F G < t from lt_add_of_pos_right _ d)
  have q := dist_gives (show levy G H < u from lt_add_of_pos_right _ d)
  have v : r = t+u := by unfold t u e;ring
  rcases le_total 1 r with k|k
  · exact (levy_small _ _).trans k
  rw [v] at k ⊢
  refine levy_le ((levy_iff _ _ _).mpr ⟨add_pos a b,k,advance_add a b k p.1 q.1,?_⟩)
  rw [add_comm t u]
  exact advance_add b a (by rwa [add_comm u t]) q.2 p.2

theorem room_at {x t : ℝ} (p : 0 ≤ x) (q : 0 < t) (h : t < 1/(x+1)) : x < 1/t := by
  rw [lt_div_iff₀ q,mul_comm]
  exact (mul_lt_mul_of_pos_left (lt_add_one x) q).trans
    ((lt_div_iff₀ (by linarith : 0 < x+1)).mp h)

theorem separatedR {F G : Ddf} (h : levy F G = 0) {x y : ℝ} (p : 0 ≤ x) (q : x < y) :
    atR F x ≤ atR G y := by
  by_contra! k
  obtain ⟨t,a,b⟩ := exists_between (lt_min (lt_min (sub_pos.mpr q) (sub_pos.mpr k))
    (one_div_pos.mpr (by linarith : 0 < x+1)))
  obtain ⟨⟨l,m⟩,r⟩ := (and_congr lt_min_iff Iff.rfl).mp (lt_min_iff.mp b)
  have v := (dist_gives (show levy F G < t by rwa [h])).1 x ⟨p,room_at p a r⟩
  linarith [atR_mono G (show x+t ≤ y by linarith)]

theorem separated_le {F G : Ddf} (h : levy F G = 0) : F ≤ G := by
  intro x
  change F x ≤ G x
  by_cases e : x = ⊤
  · rw [e,G.inf];exact le_top
  rw [← F.left e]
  refine iSup_le fun y => iSup_le fun p => ?_
  have k : y ≠ ⊤ := (p.trans_le le_top).ne
  have a := separatedR h ENNReal.toReal_nonneg ((ENNReal.toReal_lt_toReal k e).mpr p)
  rwa [atR,atR,ENNReal.ofReal_toReal k,ENNReal.ofReal_toReal e] at a

theorem levy_sep {F G : Ddf} (h : levy F G = 0) : F = G :=
  le_antisymm (separated_le h) (separated_le ((levy_symm _ _).trans h))

noncomputable instance : MetricSpace Ddf where
  dist := levy
  dist_self := levy_refl
  dist_comm := levy_symm
  dist_triangle := levy_triangle
  eq_of_dist_eq_zero := levy_sep

theorem dist_levy (F G : Ddf) : dist F G = levy F G := rfl

theorem atR_cont {F : Ddf} {x : ℝ} (h : ContinuousAt F (ENNReal.ofReal x)) :
    ContinuousAt (atR F) x :=
  continuous_subtype_val.continuousAt.comp (h.comp ENNReal.continuous_ofReal.continuousAt)

theorem near_levy {F : Ddf} {x : ℝ} (p : 0 ≤ x) (h : ContinuousAt (atR F) x)
    {e : ℝ} (a : 0 < e) : ∃ t > 0, ∀ G : Ddf, levy G F < t → dist (atR G x) (atR F x) < e := by
  obtain ⟨d,b,c⟩ := Metric.continuousAt_iff.mp h _ (half_pos a)
  obtain ⟨t,l,r⟩ := exists_between (lt_min (lt_min b (half_pos a))
    (one_div_pos.mpr (by linarith : 0 < x+1)))
  obtain ⟨⟨u,v⟩,w⟩ := (and_congr lt_min_iff Iff.rfl).mp (lt_min_iff.mp r)
  have m := c (x := x-t) (by simpa [Real.dist_eq,abs_of_pos l] using u)
  have n := c (x := x+t) (by simpa [Real.dist_eq,abs_of_pos l] using u)
  refine ⟨t,l,fun G k => ?_⟩
  obtain ⟨i,j⟩ := advance_side l (dist_gives k).2 (dist_gives k).1 x ⟨p,room_at p l w⟩
  rw [Real.dist_eq,abs_lt] at m n ⊢
  constructor <;> linarith

theorem weak_of_levy {u : ℕ → Ddf} {F : Ddf} (h : Tendsto u atTop (𝓝 F)) : WeakTo u F := by
  intro x c
  by_cases p : x = ⊤
  · simp [p,Ddf.inf]
  have k : ContinuousAt F (ENNReal.ofReal x.toReal) := by rwa [ENNReal.ofReal_toReal p]
  refine Metric.tendsto_nhds.mpr fun e a => ?_
  obtain ⟨t,l,r⟩ := near_levy ENNReal.toReal_nonneg (atR_cont k) a
  filter_upwards [Metric.tendsto_nhds.mp h _ l] with n hn
  have v := r _ hn
  rw [atR,atR,ENNReal.ofReal_toReal p] at v
  exact v

def ContSites (F : Ddf) := {z : ℝ // ContinuousAt F (ENNReal.ofReal z)}

theorem levy_of_weak {u : ℕ → Ddf} {F : Ddf} (h : WeakTo u F) : Tendsto u atTop (𝓝 F) := by
  refine Metric.tendsto_nhds.mpr fun e a => ?_
  obtain ⟨t,p,k⟩ := exists_between (lt_min a zero_lt_one)
  let I : ContSites F → Set ℝ := fun z => Ioo (z.val-t) z.val
  have co : Icc 0 (1/t) ⊆ ⋃ z, I z := by
    intro x q
    obtain ⟨z,⟨l,r⟩,c⟩ := atR_dense F q.1 (lt_add_of_pos_right x p)
    exact mem_iUnion.mpr ⟨⟨z,c⟩,show z-t < x ∧ x < z from ⟨by linarith,l⟩⟩
  obtain ⟨b,hb⟩ := isCompact_Icc.elim_finite_subcover I (fun _ => isOpen_Ioo) co
  have samples : ∀ᶠ n in atTop, ∀ z ∈ (b : Set (ContSites F)),
      dist (atR (u n) z.val) (atR F z.val) < t :=
    (eventually_all_finite b.finite_toSet).mpr fun z _ =>
      Metric.tendsto_nhds.mp (h _ z.property) _ p
  filter_upwards [samples] with n hn
  refine lt_of_le_of_lt (levy_le ((levy_iff _ _ _).mpr ⟨p,(lt_min_iff.mp k).2.le,?_⟩))
    (lt_min_iff.mp k).1
  have both : ∀ x ∈ Ico 0 (1/t),
      atR (u n) x ≤ atR F (x+t)+t ∧ atR F x ≤ atR (u n) (x+t)+t := by
    intro x q
    obtain ⟨z,hz,l⟩ := mem_iUnion₂.mp (hb ⟨q.1,q.2.le⟩)
    change z.val - t < x ∧ x < z.val at l
    have w : z.val ≤ x+t := by linarith
    have v := hn z hz
    rw [Real.dist_eq,abs_lt] at v
    constructor <;> linarith [atR_mono (u n) l.2.le,atR_mono F l.2.le,atR_mono F w,atR_mono (u n) w]
  exact ⟨fun x l => (both x l).1,fun x l => (both x l).2⟩

theorem ddf_tendsto {u : ℕ → Ddf} {F : Ddf} : Tendsto u atTop (𝓝 F) ↔ WeakTo u F :=
  ⟨weak_of_levy,levy_of_weak⟩

def claim_13 : Prop := ∀ (u : ℕ → Ddf) (F : Ddf), WeakTo u F ↔
  Tendsto (fun n => levy (u n) F) atTop (𝓝 0)

theorem prove_claim_13 : claim_13 := fun _ _ =>
  ddf_tendsto.symm.trans tendsto_iff_dist_tendsto_zero

def NoDiv {X : Type} [LE X] [OrderTop X] (S : X → X → X) :=
  ∀ x y, S x y = ⊤ → x = ⊤ ∨ y = ⊤

noncomputable def extendE (f : Eprime) : E :=
  ⟨leftV f,(leftClosed f).first,leftAnti f,fun x _ => leftClosed f x,by simp⟩

theorem extendE_eq (f : Eprime) {x : U} (h : x < ⊤) : extendE f x = f x :=
  (f.left (lowZ h)).symm

theorem extended_term {S T : Op} (s : Conorm S) (f g : Eprime) {x u v : U}
    (p : x < ⊤) (h : S u v = x) : T (extendE f u) (extendE g v) = T (f u) (g v) := by
  subst x
  rw [extendE_eq f ((s.fst u v).trans_lt p),extendE_eq g ((s.snd u v).trans_lt p)]

theorem extended_conv {S T : Op} (s : Conorm S) (f g : Eprime) {x : U} (p : x < ⊤) :
    conv S T (extendE f) (extendE g) x = conv S T f g x := by
  exact le_antisymm (conv_le.mpr fun u v h => (extended_term s f g p h).le.trans (conv_term h))
    (conv_le.mpr fun u v h => (extended_term s f g p h).ge.trans (conv_term h))

theorem ep_zero {S T : Op} (s : NoDiv S) (t : Ct T) (f g : Eprime) :
    conv S T f g ⊤ = ⊥ := by
  refine bot_unique (conv_le.mpr fun u v h => ?_)
  rcases s u v h with rfl|rfl
  · rw [f.last rfl,t.zero]
  rw [g.last rfl,t.zero']

theorem ep_closed {S T : Op} (s : Conorm S) (c : Cont S) (n : NoDiv S) (t : Ct T) (k : RightC T) :
    ClosedConv true S T := by
  intro f g
  have m := conv_anti s.iden c t f.anti g.anti
  refine ⟨conv_first s.iden t f g,m,fun x h => ?_,fun _ => ep_zero n t f g⟩
  have p : x < ⊤ := h.resolve_left (by decide)
  refine le_antisymm (le_iInf fun _ => le_iInf fun l => m l.le) ?_
  rw [← extended_conv s f g p,(conv_valid s c t k (extendE f) (extendE g)).left x (allZ x)]
  refine le_iInf fun y => le_iInf fun hy => ?_
  rw [extended_conv s f g (hy.trans p)]
  exact iInf₂_le_of_le y hy le_rfl

theorem ep_hits {S T : Op} (s : Conorm S) (c : Cont S) (n : NoDiv S) (t : Ct T) (k : RightC T) :
    Hits true S T := by
  intro f g x
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with e|p
  · subst x
    exact ⟨⊤,⊥,s.one _,by rw [ep_zero n t f g,f.last rfl,t.zero]⟩
  obtain ⟨u,v,l,h⟩ := attained_E s c t k (extendE f) (extendE g) x
  exact ⟨u,v,l,(extended_conv s f g p).symm.trans (h.trans (extended_term s f g p l))⟩

def claim_14 : Prop := ∀ S T : Op, Conorm S → Cont S → Tri T → RightC T → NoDiv S →
    Convolution true S T

theorem prove_claim_14 : claim_14 := fun _ _ s c t k n =>
  conv_algebra s t (ep_closed s c n t.ct k) (ep_hits s c n t.ct k)

theorem ep_required {S T : Op} (s : Cs S) (t : Ct T) (h : Convolution true S T) : NoDiv S := by
  intro x y e
  by_contra! k
  have v := (om_product s t h (lowZ (lt_top_iff_ne_top.mpr k.1))
    (lowZ (lt_top_iff_ne_top.mpr k.2))).2
  exact e.not_lt (v.resolve_left (by decide))

theorem ep_iff {S T : Op} (s : Cs S) (t : Ct T) :
    Convolution true S T ↔ Conorm S ∧ Cont S ∧ NoDiv S ∧ (S ≠ max → Tri T ∧ RightC T) := by
  constructor
  · intro h
    exact ⟨(recover_S s t h).1,(recover_S s t h).2,ep_required s t h,
      fun m => ⟨recover_T s t h m,recover_right s t h m⟩⟩
  rintro ⟨u,c,n,k⟩
  by_cases m : S = max
  · rw [m];exact max_convolution t
  exact prove_claim_14 _ _ u c (k m).1 (k m).2 n

noncomputable def eInv (y : ℝ≥0∞) : U :=
  if y = ⊤ then ⊥ else
    ⟨Real.exp (-y.toReal), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

noncomputable def nLog (x : U) : ℝ≥0∞ :=
  if x = ⊥ then ⊤ else ENNReal.ofReal (-Real.log x.val)

theorem eInf : eInv ⊤ = ⊥ := by simp [eInv]

theorem logZero : nLog ⊥ = ⊤ := by simp [nLog]

theorem eZero : eInv 0 = ⊤ := by
  apply Subtype.ext
  simp [eInv]

theorem ePos {y : ℝ≥0∞} (h : y ≠ ⊤) : ⊥ < eInv y := by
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

theorem log_exp_d (y : ℝ≥0∞) : nLog (eInv y) = y := by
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

theorem e_le {x y : ℝ≥0∞} : eInv x ≤ eInv y ↔ y ≤ x :=
  ⟨fun h => le_of_not_gt fun l => (eStrict l).not_ge h, fun h => eAnti h⟩

theorem e_lt {x y : ℝ≥0∞} : eInv x < eInv y ↔ y < x :=
  ⟨fun h => lt_of_not_ge fun l => h.not_ge (eAnti l), fun h => eStrict h⟩

theorem log_le {x y : U} : nLog x ≤ nLog y ↔ y ≤ x := by
  rw [← e_le, exp_log_u, exp_log_u]

theorem log_lt {x y : U} : nLog x < nLog y ↔ y < x := by
  rw [← e_lt, exp_log_u, exp_log_u]

theorem logFin {x : U} (p : ⊥ < x) : nLog x ≠ ⊤ := by
  rw [nLog, ite_eq_right p.ne']
  exact ENNReal.ofReal_ne_top

noncomputable def expIso : (ℝ≥0∞)ᵒᵈ ≃o U :=
  ⟨⟨fun y => eInv y, fun x => nLog x, log_exp_d, exp_log_u⟩, e_le⟩

theorem eCont : Continuous eInv := expIso.continuous

theorem logCont : Continuous nLog := expIso.symm.continuous

noncomputable def negU (x : U) : U :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

theorem nInv (x : U) : negU (negU x) = x := Subtype.ext (by change 1-(1-x.val)=x.val; ring)

theorem nTop : negU ⊤ = ⊥ := Subtype.ext (by change (1:ℝ)-1=0; norm_num)

theorem nBot : negU ⊥ = ⊤ := Subtype.ext (by change (1:ℝ)-0=1; norm_num)

theorem nle {x y : U} : negU x ≤ y ↔ negU y ≤ x := by
  change 1-x.val ≤ y.val ↔ 1-y.val ≤ x.val
  constructor <;> intro h <;> linarith

theorem nlt {x y : U} : negU x < y ↔ negU y < x := by
  change 1-x.val < y.val ↔ 1-y.val < x.val
  constructor <;> intro h <;> linarith

theorem len {x y : U} : x ≤ negU y ↔ y ≤ negU x := by
  rw [← not_lt, nlt, not_lt]

theorem ltn {x y : U} : x < negU y ↔ y < negU x := by
  rw [← not_le, nle, not_le]

theorem nrev {x y : U} : negU x ≤ negU y ↔ y ≤ x := by rw [nle, nInv]

theorem nrev_lt {x y : U} : negU x < negU y ↔ y < x := by rw [nlt, nInv]

theorem npos {x : U} : ⊥ < negU x ↔ x < ⊤ := by rw [ltn, nBot]

theorem nsmall {x : U} : negU x < ⊤ ↔ ⊥ < x := by rw [nlt,nTop]

theorem neg_cont : Continuous negU := by
  unfold negU
  exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

noncomputable def phi : ℝ≥0∞ ≃o U :=
  ⟨⟨fun x => negU (eInv x),fun u => nLog (negU u),
    fun x => by simp only [nInv,log_exp_d],fun y => by simp only [exp_log_u,nInv]⟩,by
    intro x y;exact nrev.trans e_le⟩

theorem phi_zero : phi 0 = ⊥ := phi.map_bot

theorem iphi_zero : phi.symm ⊥ = 0 := phi.symm.map_bot

noncomputable def project (F : ℝ≥0∞ → U) (x : U) := negU (F (phi.symm x))

theorem proj_anti (F : Ddf) : Antitone (project F) := fun _ _ h => nrev.mpr (F.mono (phi.symm.monotone h))

theorem proj_valid (F : Ddf) : Valid true (project F) := by
  refine ⟨by rw [project,iphi_zero,F.zero,nBot],proj_anti F,fun x h => ?_,
    fun _ => by rw [project,phi.symm.map_top,F.inf,nTop]⟩
  have p := h.resolve_left (by decide)
  have q : phi.symm x ≠ ⊤ := (phi.symm.strictMono p).ne.trans_eq phi.symm.map_top
  refine le_antisymm (le_iInf fun _ => le_iInf fun l => proj_anti F l.le) ?_
  rw [project,len,← F.left q]
  refine iSup_le fun y => iSup_le fun k => len.mpr ?_
  have b : phi y < x := (phi.lt_symm_apply).mp k
  refine iInf₂_le_of_le (phi y) b ?_
  simp only [project,phi.symm_apply_apply,le_refl]

noncomputable def proj (F : Ddf) : Eprime := ⟨project F,proj_valid F⟩

theorem proj_apply (F : Ddf) (x : U) : proj F x = negU (F (phi.symm x)) := rfl

theorem ep_left_cont (f : Eprime) {x : U} (p : x < ⊤) :
    ContinuousWithinAt f (Iic x) x := by
  apply continuousWithinAt_Iio_iff_Iic.mp
  refine tendsto_order.mpr ⟨fun z l => ?_,fun z l => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact l.trans_le (f.anti (mem_Iio.mp hy).le)
  rw [f.left (lowZ p)] at l
  obtain ⟨y,m⟩ := iInf_lt_iff.mp l
  obtain ⟨k,v⟩ := iInf_lt_iff.mp m
  filter_upwards [Ioo_mem_nhdsLT k] with t ht
  exact (f.anti ht.1.le).trans_lt v

noncomputable def unproj (f : Eprime) : Ddf :=
  ⟨fun t => negU (f (phi t)),by
    refine ⟨fun _ _ h => nrev.mpr (f.anti (phi.monotone h)),
      by simp only [phi_zero,f.first,nTop],by simp only [phi.map_top,f.last rfl,nBot],fun x _ p => ?_⟩
    have q : phi x < ⊤ := (phi.strictMono p).trans_eq phi.map_top
    exact neg_cont.continuousAt.comp_continuousWithinAt
      ((ep_left_cont f q).comp phi.continuous.continuousWithinAt
        (fun _ h => phi.monotone h))⟩

theorem unproj_apply (f : Eprime) (t : ℝ≥0∞) : unproj f t = negU (f (phi t)) := rfl

theorem pu (f : Eprime) : proj (unproj f) = f := teq fun x => by
  rw [proj_apply,unproj_apply,phi.apply_symm_apply,nInv]

theorem up (F : Ddf) : unproj (proj F) = F := ddf_ext fun t => by
  rw [unproj_apply,proj_apply,phi.symm_apply_apply,nInv]

theorem project_le {F G : Ddf} : proj F ≤ proj G ↔ G ≤ F := by
  constructor
  · intro h t
    have p := nrev.mp (show negU (F (phi.symm (phi t))) ≤ negU (G (phi.symm (phi t))) from h (phi t))
    rwa [phi.symm_apply_apply] at p
  exact fun h x => nrev.mpr (h _)

noncomputable def projectIso : Ddfᵒᵈ ≃o Eprime := ⟨⟨proj,unproj,up,pu⟩,project_le⟩

theorem project_top : proj ⊤ = ⊥ := projectIso.map_bot

theorem dual_conorm {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X} :
    Tri T ↔ @Conorm Xᵒᵈ _ _ T := by
  constructor
  · intro t
    exact ⟨fun _ _ _ _ l r => t.mono l r,fun x => ⟨t.unit x,t.one x⟩,t.comm,t.assoc⟩
  intro s
  exact ⟨⟨s.one,s.comm,fun l r => s.mono l r⟩,s.assoc⟩

theorem transport_conorm {X Y : Type} [PartialOrder X] [PartialOrder Y] [OrderBot X] [OrderBot Y]
    {R : X → X → X} {S : Y → Y → Y} (f : X ≃o Y) (k : ∀ x y, f (R x y) = S (f x) (f y))
    (s : Conorm S) : Conorm R := by
  refine ⟨?_,fun x => ⟨?_,?_⟩,fun x y => ?_,fun x y z => ?_⟩
  · intro x y z w p q
    rw [← f.le_iff_le,k,k]
    exact s.mono (f.monotone p) (f.monotone q)
  · apply f.injective;rw [k,f.map_bot,s.unit]
  · apply f.injective;rw [k,f.map_bot,s.one]
  · apply f.injective;rw [k,k,s.comm]
  apply f.injective
  rw [k,k,k,k,s.assoc]

theorem transport_iff {X Y : Type} [PartialOrder X] [PartialOrder Y] [OrderBot X] [OrderBot Y]
    {R : X → X → X} {S : Y → Y → Y} (f : X ≃o Y) (k : ∀ x y, f (R x y) = S (f x) (f y)) :
    Conorm R ↔ Conorm S := by
  refine ⟨transport_conorm f.symm ?_,transport_conorm f k⟩
  intro x y
  apply f.injective
  rw [k,f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply]

abbrev OpL := ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞

def ContL (L : OpL) := Continuous (Function.uncurry L)

structure Cr (R : Op) : Prop where
  mono : Increasing R
  iden : TwoSided R ⊥

structure Cl (L : OpL) : Prop where
  surj : Function.Surjective (Function.uncurry L)
  mono : Increasing L
  cont : ∀ p, p ≠ (0,⊤) → p ≠ (⊤,0) → ContinuousAt (Function.uncurry L) p

noncomputable def induced (L : OpL) (x y : U) : U :=
  phi (L (phi.symm x) (phi.symm y))

noncomputable def dualOp (R : Op) (x y : U) := negU (R (negU x) (negU y))

theorem induced_apply (L : OpL) (u v : ℝ≥0∞) :
    induced L (phi u) (phi v) = phi (L u v) := by simp [induced]

theorem dual_apply (R : Op) (u v : U) :
    dualOp R (negU u) (negU v) = negU (R u v) := by simp [dualOp,nInv]

noncomputable def negIso : Uᵒᵈ ≃o U := ⟨⟨negU,negU,nInv,nInv⟩,nrev⟩

theorem induced_conorm (L : OpL) : Conorm (induced L) ↔ Conorm L :=
  (transport_iff phi (fun _ _ => (induced_apply L _ _).symm)).symm

theorem dual_tri (R : Op) : Tri (dualOp R) ↔ Conorm R := by
  rw [dual_conorm]
  exact transport_iff negIso (fun x y => nInv _)

theorem induced_nodiv (L : OpL) : NoDiv (induced L) ↔ NoDiv L := by
  constructor
  · intro h u v e
    have k := h (phi u) (phi v) (by rw [induced_apply,e,phi.map_top])
    exact k.imp (fun t => phi.injective (t.trans phi.map_top.symm))
      (fun t => phi.injective (t.trans phi.map_top.symm))
  intro h x y e
  have k := h (phi.symm x) (phi.symm y) (phi.injective (e.trans phi.map_top.symm))
  simpa only [phi.symm_apply_eq,phi.map_top] using k

theorem induced_max (L : OpL) : induced L = max ↔ L = max := by
  constructor
  · intro k
    funext u v
    apply phi.injective
    rw [← induced_apply,k,phi.monotone.map_max]
  intro k
  funext x y
  rw [induced,k,phi.monotone.map_max,phi.apply_symm_apply,phi.apply_symm_apply]

theorem induced_cont (L : OpL) : Cont (induced L) ↔ ContL L := by
  constructor
  · intro h
    have v := phi.symm.continuous.comp (h.comp
      ((phi.continuous.comp continuous_fst).prodMk (phi.continuous.comp continuous_snd)))
    simp only [Function.comp_def,Function.uncurry,induced_apply,phi.symm_apply_apply] at v
    exact v
  intro h
  exact phi.continuous.comp (h.comp
    ((phi.symm.continuous.comp continuous_fst).prodMk (phi.symm.continuous.comp continuous_snd)))

theorem induced_cs {L : OpL} (h : Cl L) : Cs (induced L) := by
  refine ⟨fun x => ?_,fun _ _ _ _ p q => phi.monotone (h.mono
    (phi.symm.monotone p) (phi.symm.monotone q)),fun x hx => ?_⟩
  · obtain ⟨⟨u,v⟩,l⟩ := h.surj (phi.symm x)
    change L u v = _ at l
    exact ⟨(phi u,phi v),by change induced L _ _ = _;rw [induced_apply,l,phi.apply_symm_apply]⟩
  have p : phi.symm x.1 < ⊤ := (phi.symm.strictMono hx.1).trans_eq phi.symm.map_top
  have q : phi.symm x.2 < ⊤ := (phi.symm.strictMono hx.2).trans_eq phi.symm.map_top
  have d := h.cont (phi.symm x.1,phi.symm x.2)
    (fun e => q.ne (congrArg Prod.snd e)) (fun e => p.ne (congrArg Prod.fst e))
  let m := fun z : U × U => (phi.symm z.1,phi.symm z.2)
  have mc : Continuous m := (phi.symm.continuous.comp continuous_fst).prodMk
    (phi.symm.continuous.comp continuous_snd)
  have dc : ContinuousAt (Function.uncurry L) (m x) := d
  exact (phi.continuous.continuousAt.comp (dc.comp (mc.continuousAt (x:=x)))).continuousWithinAt

theorem dual_ct {R : Op} (r : Cr R) : Ct (dualOp R) := by
  refine ⟨fun _ _ _ _ p q => nrev.mpr (r.mono (nrev.mpr p) (nrev.mpr q)),fun x => ?_⟩
  simp only [dualOp,nTop,(r.iden _).1,(r.iden _).2,nInv,and_self]

theorem dual_cuts (R : Op) (x y : U) :
    (⨅ u, ⨅ (_ : x < u), ⨅ v, ⨅ (_ : y < v), dualOp R u v) =
      negU (⨆ a, ⨆ (_ : a < negU x), ⨆ b, ⨆ (_ : b < negU y), R a b) := by
  refine le_antisymm (len.mpr (iSup_le fun a => iSup_le fun p => iSup_le fun b =>
    iSup_le fun q => len.mpr ?_)) (le_iInf fun u => le_iInf fun p => le_iInf fun v =>
      le_iInf fun q => nrev.mpr ?_)
  · refine iInf₂_le_of_le (negU a) (ltn.mp p) (iInf₂_le_of_le (negU b) (ltn.mp q) ?_)
    rw [dual_apply]
  exact le_iSup₂_of_le (negU u) (nrev_lt.mpr p)
    (le_iSup₂_of_le (negU v) (nrev_lt.mpr q) le_rfl)

theorem dual_right (R : Op) : RightC (dualOp R) ↔ LeftC R := by
  constructor
  · intro h x y p q
    have e := h _ _ (nsmall.mpr p) (nsmall.mpr q)
    rw [dual_cuts,dual_apply,nInv,nInv] at e
    exact negIso.injective e
  intro h x y p q
  rw [dual_cuts,dualOp,h _ _ (npos.mpr p) (npos.mpr q)]

noncomputable def tau (R : Op) (L : OpL) (F G : ℝ≥0∞ → U) (x : ℝ≥0∞) :=
  ⨅ u, ⨅ v, ⨅ (_ : L u v = x), R (F u) (G v)

theorem tau_ge {R : Op} {L : OpL} {F G : ℝ≥0∞ → U} {x : ℝ≥0∞} {z : U} :
    z ≤ tau R L F G x ↔ ∀ u v, L u v = x → z ≤ R (F u) (G v) := by
  simp only [tau,le_iInf_iff]

theorem tau_term {R : Op} {L : OpL} {F G : ℝ≥0∞ → U} {x u v : ℝ≥0∞} (h : L u v = x) :
    tau R L F G x ≤ R (F u) (G v) := tau_ge.mp le_rfl _ _ h

def Triangle (R : Op) (L : OpL) :=
  ∃ W : Ddf → Ddf → Ddf, Tri W ∧ ∀ F G x, W F G x = tau R L F G x

theorem intertwine (R : Op) (L : OpL) (F G : ℝ≥0∞ → U) (x : U) :
    project (tau R L F G) x =
    conv (induced L) (dualOp R) (project F) (project G) x := by
  rw [project]
  refine le_antisymm (nle.mpr (tau_ge.mpr fun u v l => nle.mpr ?_))
    (conv_le.mpr fun a b l => ?_)
  · have h : induced L (phi u) (phi v) = x := by rw [induced_apply,l,phi.apply_symm_apply]
    have e := conv_term (T:=dualOp R) (f:=project F) (g:=project G) h
    simpa only [project,phi.symm_apply_apply,dual_apply] using e
  change phi (L (phi.symm a) (phi.symm b)) = x at l
  rw [project,project,dual_apply]
  exact nrev.mpr (tau_term (phi.eq_symm_apply.mpr l))

theorem ddf_conv_eq (R : Op) (L : OpL) (F G : Ddf) (x : U) :
    negU (tau R L F G (phi.symm x)) =
    conv (induced L) (dualOp R) (proj F) (proj G) x := intertwine R L _ _ _

theorem triangle_iff (R : Op) (L : OpL) :
    Triangle R L ↔ Convolution true (induced L) (dualOp R) := by
  constructor
  · rintro ⟨W,h,w⟩
    let V := fun f g : Eprime => proj (W (unproj f) (unproj g))
    have k : ∀ F G : Ddf, proj (W F G) = V (proj F) (proj G) := by
      intro F G;dsimp [V]; rw [up,up]
    refine ⟨V,(transport_iff (X:=Ddfᵒᵈ) (R:=W) (S:=V) projectIso k).mp (dual_conorm.mp h),
      fun f g x => ?_⟩
    change proj (W (unproj f) (unproj g)) x = _
    rw [proj_apply,w,ddf_conv_eq,pu,pu]
  rintro ⟨V,h,v⟩
  let W := fun F G : Ddf => unproj (V (proj F) (proj G))
  have k : ∀ F G : Ddf, proj (W F G) = V (proj F) (proj G) := fun F G => pu _
  refine ⟨W,dual_conorm.mpr ((transport_iff (X:=Ddfᵒᵈ) (R:=W) (S:=V) projectIso k).mpr h),
    fun F G x => ?_⟩
  change unproj (V (proj F) (proj G)) x = _
  rw [unproj_apply,v,← ddf_conv_eq,phi.symm_apply_apply,nInv]

def claim_15 : Prop := ∀ (R : Op) (L : OpL), Cr R → Cl L →
    (Triangle R L ↔ Conorm L ∧ ContL L ∧ NoDiv L ∧ (L ≠ max → Conorm R ∧ LeftC R))

theorem prove_claim_15 : claim_15 := by
  intro R L r l
  rw [triangle_iff,ep_iff (induced_cs l) (dual_ct r),induced_conorm,induced_cont,induced_nodiv,
    ne_eq,induced_max,dual_tri,dual_right]

def Represents (W : Ddf → Ddf → Ddf) (R : Op) (L : OpL) :=
  ∀ F G x, W F G x = tau R L F G x

def ContinuousTriangle (R : Op) (L : OpL) :=
  ∃ W : Ddf → Ddf → Ddf, Tri W ∧ Represents W R L ∧ Continuous (Function.uncurry W)

theorem cont_left {R : Op} (r : Increasing R) (h : Cont R) : LeftC R := by
  intro x y p q
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,p⟩
  have : (𝓝[<] y).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,q⟩
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun l =>
    iSup_le fun _ => iSup_le fun k => r l.le k.le)
  have v : Continuous (fun t => R t y) := h.comp (continuous_id.prodMk continuous_const)
  apply le_of_tendsto (v.tendsto x |>.mono_left (nhdsWithin_le_nhds (s:=Iio x)))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have w : Continuous (R a) := h.comp (continuous_const.prodMk continuous_id)
  apply le_of_tendsto (w.tendsto y |>.mono_left (nhdsWithin_le_nhds (s:=Iio y)))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact le_iSup₂_of_le a (mem_Iio.mp ha) (le_iSup₂_of_le b (mem_Iio.mp hb) le_rfl)

theorem tau_max {R : Op} (r : Cr R) (F G : Ddf) (x : ℝ≥0∞) :
    tau R max F G x = min (F x) (G x) := by
  refine le_antisymm (le_min ?_ ?_) (tau_ge.mpr fun u v l => ?_)
  · have k := tau_term (R:=R) (L:=max) (F:=F) (G:=G)
      (show max x 0 = x from max_eq_left bot_le)
    rwa [G.zero,(r.iden _).2] at k
  · have k := tau_term (R:=R) (L:=max) (F:=F) (G:=G)
      (show max 0 x = x from max_eq_right bot_le)
    rwa [F.zero,(r.iden _).1] at k
  rcases max_choice u v with e|e
  · rw [← l,e]
    exact (min_le_left _ _).trans ((le_max_left _ _).trans (max_lower r.mono r.iden _ _))
  rw [← l,e]
  exact (min_le_right _ _).trans ((le_max_right _ _).trans (max_lower r.mono r.iden _ _))

theorem min_advance {R : Op} {W : Ddf → Ddf → Ddf} (r : Cr R) (w : Represents W R max)
    {F G H K : Ddf} {t : ℝ} (p : Advance F H t) (q : Advance G K t) :
    Advance (W F G) (W H K) t := by
  intro x hx
  have v (A B : Ddf) (z : ℝ) : atR (W A B) z = min (atR A z) (atR B z) := by
    rw [atR,w,tau_max r]
    rfl
  rw [v,v,← min_add_add_right]
  exact min_le_min (p _ hx) (q _ hx)

theorem levy_from_adv {F G : Ddf} {t : ℝ} (p : 0 < t)
    (h : Advance F G t) (k : Advance G F t) : levy F G ≤ t := by
  rcases le_total t 1 with q|q
  · exact levy_le ((levy_iff _ _ _).mpr ⟨p,q,h,k⟩)
  exact (levy_small _ _).trans q

theorem min_bound {R : Op} {W : Ddf → Ddf → Ddf} (r : Cr R) (w : Represents W R max)
    (F G H K : Ddf) : levy (W F G) (W H K) ≤ max (levy F H) (levy G K) := by
  refine le_of_forall_gt_imp_ge_of_dense fun t h => ?_
  obtain ⟨k,l⟩ := max_lt_iff.mp h
  obtain ⟨a,b⟩ := dist_gives k
  obtain ⟨c,d⟩ := dist_gives l
  exact levy_from_adv ((levy_nonneg _ _).trans_lt k)
    (min_advance r w a c) (min_advance r w b d)

theorem min_cont {R : Op} {W : Ddf → Ddf → Ddf} (r : Cr R) (w : Represents W R max) :
    Continuous (Function.uncurry W) := by
  refine Metric.continuous_iff.mpr fun x e p => ⟨e,p,fun y k => ?_⟩
  rw [Prod.dist_eq] at k
  exact (min_bound r w _ _ _ _).trans_lt k

theorem finite_L {L : OpL} (n : NoDiv L) (x y : ℝ) :
    L (ENNReal.ofReal x) (ENNReal.ofReal y) ≠ ⊤ :=
  fun h => (n _ _ h).elim ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

noncomputable def realL (L : OpL) (p : ℝ × ℝ) :=
  (L (ENNReal.ofReal p.1) (ENNReal.ofReal p.2)).toReal

theorem realL_cont {L : OpL} (c : ContL L) (n : NoDiv L) : Continuous (realL L) := by
  let q := fun p : ℝ × ℝ => L (ENNReal.ofReal p.1) (ENNReal.ofReal p.2)
  have h : Continuous q := c.comp ((ENNReal.continuous_ofReal.comp continuous_fst).prodMk
    (ENNReal.continuous_ofReal.comp continuous_snd))
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have l : q x ≠ ⊤ := finite_L n _ _
  exact (ENNReal.continuousAt_toReal l).comp h.continuousAt

def LShift (L : OpL) (t b d : ℝ) :=
  ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, realL L (x,y) < realL L (x-d,y-d) + t

theorem LShift_small {L : OpL} (c : ContL L) (n : NoDiv L) {t : ℝ} (p : 0 < t) (b : ℝ) :
    ∃ e > 0, ∀ d ∈ Ioo 0 e, LShift L t b d := by
  let j := Icc (-1:ℝ) b
  have k : IsCompact (j ×ˢ j) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨a,h,l⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous (realL_cont c n).continuousOn) _ p
  refine ⟨min a 1,lt_min h zero_lt_one,fun d hd x hx y hy => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp hd.2
  have i : (x,y) ∈ j ×ˢ j :=
    ⟨⟨by dsimp;linarith [hx.1],hx.2⟩,⟨by dsimp;linarith [hy.1],hy.2⟩⟩
  have w : (x-d,y-d) ∈ j ×ˢ j := by
    change (-1 ≤ x-d ∧ x-d ≤ b) ∧ (-1 ≤ y-d ∧ y-d ≤ b)
    constructor <;> constructor <;> linarith [hd.1,hx.1,hx.2,hy.1,hy.2]
  have z := l _ i _ w (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hd.1] using u)
  rw [Real.dist_eq,abs_lt] at z
  linarith

def RShift (R : Op) (t d : ℝ) :=
  ∀ a b x y : U, a.val ≤ x.val + d → b.val ≤ y.val + d → (R a b).val ≤ (R x y).val + t

theorem dist_cut {d e : ℝ} (p : 0 < d) (q : d < e) {a x : U}
    (k : a.val ≤ x.val + d) : dist a (min a x) < e := by
  rcases le_total a x with l|l
  · rw [min_eq_left l,dist_self];exact p.trans q
  rw [min_eq_right l,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ a.val from l))]
  linarith

theorem RShift_small {R : Op} (r : Increasing R) (c : Cont R) {t : ℝ} (p : 0 < t) :
    ∃ e > 0, ∀ d ∈ Ioo 0 e, RShift R t d := by
  obtain ⟨e,h,k⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) _ p
  refine ⟨e,h,fun d hd a b x y l m => ?_⟩
  have u := k (a:=(a,b)) (b:=(min a x,min b y))
    (max_lt (dist_cut hd.1 hd.2 l) (dist_cut hd.1 hd.2 m))
  change dist (R a b) (R (min a x) (min b y)) < t at u
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt] at u
  have v : (R (min a x) (min b y)).val ≤ (R x y).val := r (min_le_right _ _) (min_le_right _ _)
  linarith

theorem tau_upper_real {R : Op} {L : OpL} {F G : Ddf} {x : ℝ≥0∞} {z : U}
    {t : ℝ} (p : 0 < t) (h : ∀ u v, L u v = x → z.val ≤ (R (F u) (G v)).val + t) :
    z.val ≤ (tau R L F G x).val + t := by
  let r : U := ⟨max 0 (z.val-t),le_max_left _ _,max_le zero_le_one
    ((sub_le_self _ p.le).trans z.property.2)⟩
  have k : r ≤ tau R L F G x := tau_ge.mpr fun u v e =>
    max_le (R (F u) (G v)).property.1 (sub_le_iff_le_add.mpr (h u v e))
  exact sub_le_iff_le_add.mp ((le_max_right _ _).trans k)

theorem advance_previous {F H : Ddf} {d b : ℝ} (h : Advance F H d) (p : 0 < d)
    (q : b < 1/d) {u : ℝ≥0∞} (l : u ≠ ⊤) (k : u.toReal ≤ b) :
    atR F (u.toReal-d) ≤ (H u).val + d := by
  rcases le_total (u.toReal-d) 0 with a|a
  · rw [atR_neg _ a]
    exact add_nonneg (H _).property.1 p.le
  have z := h _ ⟨a,(sub_le_self _ p.le).trans_lt (k.trans_lt q)⟩
  rwa [sub_add_cancel,atR,atR,ENNReal.ofReal_toReal l] at z

theorem advance_tau {R : Op} {L : OpL} {W : Ddf → Ddf → Ddf}
    (s : Conorm L) (n : NoDiv L) (w : Represents W R L)
    {t d b : ℝ} (p : 0 < t) (q : 0 < d) (i : 1/t+t ≤ b) (j : b < 1/d)
    (l : LShift L t b d) (r : RShift R t d) {F G H K : Ddf}
    (a : Advance F H d) (c : Advance G K d) : Advance (W F G) (W H K) t := by
  intro x hx
  rw [atR,atR,w H K]
  refine tau_upper_real p fun u v e => ?_
  have ux : u ≤ ENNReal.ofReal (x+t) := (s.fst u v).trans_eq e
  have vx : v ≤ ENNReal.ofReal (x+t) := (s.snd u v).trans_eq e
  have uf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ux
  have vf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top vx
  have h := add_nonneg hx.1 p.le
  have xb := (add_le_add_left hx.2.le t).trans i
  have ub := ((ENNReal.le_ofReal_iff_toReal_le uf h).mp ux).trans xb
  have vb := ((ENNReal.le_ofReal_iff_toReal_le vf h).mp vx).trans xb
  let m := ENNReal.ofReal (u.toReal-d)
  let o := ENNReal.ofReal (v.toReal-d)
  have f := l u.toReal ⟨ENNReal.toReal_nonneg,ub⟩ v.toReal ⟨ENNReal.toReal_nonneg,vb⟩
  have z : realL L (u.toReal,v.toReal) = x+t := by
    change (L _ _).toReal = _
    simp only [ENNReal.ofReal_toReal uf,ENNReal.ofReal_toReal vf,e,ENNReal.toReal_ofReal h]
  have g : ENNReal.ofReal x ≤ L m o := by
    rw [ENNReal.ofReal_le_iff_le_toReal (finite_L n _ _)]
    change x ≤ realL L (u.toReal-d,v.toReal-d)
    linarith
  have y := (W F G).mono g
  rw [w F G,w F G] at y
  have upper : (W F G (ENNReal.ofReal x)).val ≤ (R (F m) (G o)).val := by
    rw [w F G]
    exact y.trans (tau_term rfl)
  exact upper.trans (r _ _ _ _ (advance_previous a q j uf ub) (advance_previous c q j vf vb))

theorem uniform_tau {R : Op} {L : OpL} {W : Ddf → Ddf → Ddf}
    (s : Conorm L) (c : ContL L) (n : NoDiv L) (m : Increasing R) (h : Cont R)
    (w : Represents W R L) : UniformContinuous (Function.uncurry W) := by
  refine Metric.uniformContinuous_iff.mpr fun e g => ?_
  let t := e/2
  have p : 0 < t := half_pos g
  let b := 1/t+t
  have f : 0 < b := add_pos (one_div_pos.mpr p) p
  obtain ⟨u,a,l⟩ := LShift_small c n p b
  obtain ⟨v,i,r⟩ := RShift_small m h p
  obtain ⟨d,q,k⟩ := exists_between (lt_min (lt_min a i) (one_div_pos.mpr (f.trans (lt_add_one b))))
  obtain ⟨⟨j,o⟩,z⟩ := (and_congr lt_min_iff Iff.rfl).mp (lt_min_iff.mp k)
  refine ⟨d,q,fun x y txy => ?_⟩
  rw [Prod.dist_eq] at txy
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp txy
  obtain ⟨h₃,h₄⟩ := dist_gives h₁
  obtain ⟨h₅,h₆⟩ := dist_gives h₂
  have go := @advance_tau R L W s n w t d b p q le_rfl (room_at f.le q z) (l d ⟨q,j⟩) (r d ⟨q,o⟩)
  exact (levy_from_adv p (go h₃ h₅) (go h₄ h₆)).trans_lt (half_lt_self g)

noncomputable def bar {c : U} (p : c < ⊤) (a : U) : Ddf :=
  unproj (block (lowZ p) (negU a))

theorem bar_value {c : U} (p : c < ⊤) (a : U) (x : ℝ≥0∞) :
    bar p a x = if x = 0 then ⊥ else if x ≤ phi.symm c then a else ⊤ := by
  change negU (Block c (negU a) (phi x)) = _
  have z : phi x = ⊥ ↔ x = 0 := by rw [← phi_zero,phi.injective.eq_iff]
  simp only [Block,z,← phi.le_symm_apply]
  split_ifs <;> simp only [nTop,nBot,nInv]

theorem bar_cont {c : U} (p : c < ⊤) : Continuous (bar p) := by
  apply continuous_iff_seqContinuous.mpr
  intro f a k
  apply ddf_tendsto.mpr
  intro x _
  simp only [Function.comp_apply,bar_value]
  split_ifs
  · exact tendsto_const_nhds
  · exact k
  exact tendsto_const_nhds

theorem bar_tau {R : Op} {L : OpL} (r : Cr R) (s : Conorm L) (l : ContL L)
    {c : U} (p : c < ⊤) {x : ℝ≥0∞} (u : phi.symm c < x) (v : x ≤ phi.symm (induced L c c))
    (a b : U) : tau R L (bar p a) (bar p b) x = R a b := by
  have e := ddf_conv_eq R L (bar p a) (bar p b) (phi x)
  rw [phi.symm_apply_apply,bar,bar,pu,pu] at e
  have k := block_pair ((induced_conorm L).mpr s) ((induced_cont L).mpr l)
    (dual_ct r) (phi.symm_apply_lt.mp u) (phi.le_symm_apply.mp v) (negU a) (negU b)
  rw [dual_apply] at k
  exact negIso.injective (e.trans k)

theorem tau_needs_cont {R : Op} {L : OpL} (r : Cr R) (s : Conorm L) (l : ContL L)
    (m : L ≠ max) {W : Ddf → Ddf → Ddf} (w : Represents W R L)
    (h : Continuous (Function.uncurry W)) : Cont R := by
  have z := (induced_conorm L).mpr s
  obtain ⟨c,d⟩ := not_max z (mt (induced_max L).mp m)
  have k : c < induced L c c := lt_of_le_of_ne (z.fst c c) (Ne.symm d)
  have p := k.trans_le le_top
  let V := fun y : U × U => W (bar p y.1) (bar p y.2)
  have a : Continuous V := h.comp (((bar_cont p).comp continuous_fst).prodMk
    ((bar_cont p).comp continuous_snd))
  apply continuous_iff_seqContinuous.mpr
  intro f y hy
  obtain ⟨x,⟨u,v⟩,j⟩ := ddf_point (V y) (phi.symm.strictMono k)
  have e (b : U × U) : V b x = R b.1 b.2 := (w _ _ _).trans (bar_tau r s l p u v.le _ _)
  have q := ddf_tendsto.mp (a.seqContinuous hy) x j
  simp only [Function.comp_apply,e] at q
  exact q

def claim_16 : Prop := ∀ (R : Op) (L : OpL), Cr R → Cl L →
    (ContinuousTriangle R L ↔ Conorm L ∧ ContL L ∧ NoDiv L ∧ (L ≠ max → Conorm R ∧ Cont R))

theorem prove_claim_16 : claim_16 := by
  intro R L r l
  constructor
  · rintro ⟨W,t,w,h⟩
    obtain ⟨s,c,n,k⟩ := (prove_claim_15 R L r l).mp ⟨W,t,w⟩
    exact ⟨s,c,n,fun m => ⟨(k m).1,tau_needs_cont r s c m w h⟩⟩
  rintro ⟨s,c,n,k⟩
  obtain ⟨W,t,w⟩ := (prove_claim_15 R L r l).mpr
    ⟨s,c,n,fun m => ⟨(k m).1,cont_left (k m).1.mono (k m).2⟩⟩
  refine ⟨W,t,w,?_⟩
  by_cases m : L = max
  · subst L;exact min_cont r w
  exact (uniform_tau s c n (k m).1.mono (k m).2 w).continuous

theorem supremum_open (x : U) : sSup (Iio x) = x := by
  refine le_antisymm (sSup_le fun _ h => (mem_Iio.mp h).le) ?_
  exact le_of_forall_lt_imp_le_of_dense fun y h => le_sSup (mem_Iio.mpr h)

theorem valid_closed {f : U → U} : Valid false f ↔ ClosedDown f :=
  ⟨fun h x => h.left x (allZ x),fun h => ⟨h.first,h.anti,fun x _ => h x,by simp⟩⟩

def claim_17 : Prop := ∀ f : U → U,
    Valid false f ↔ ∀ A : Set U, f (sSup A) = sInf (f '' A)

theorem prove_claim_17 : claim_17 := by
  intro f
  rw [valid_closed]
  constructor
  · intro h A
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨x,p,rfl⟩
      exact h.anti (le_sSup p)
    rw [h (sSup A)]
    refine le_iInf fun y => le_iInf fun p => ?_
    obtain ⟨x,k,l⟩ := lt_sSup_iff.mp p
    exact (sInf_le (mem_image_of_mem f k)).trans (h.anti l.le)
  intro h x
  have l := h (Iio x)
  rw [supremum_open] at l
  rw [l]
  refine le_antisymm (le_iInf fun y => le_iInf fun k => sInf_le (mem_image_of_mem f k)) ?_
  apply le_sInf
  rintro _ ⟨y,k,rfl⟩
  exact iInf₂_le_of_le y (mem_Iio.mp k) le_rfl

def claim_18 : Prop := ∀ f : U → U, Valid false f ↔
    f ⊥ = ⊤ ∧ Antitone f ∧ (∀ x, ⊥ < x → ContinuousWithinAt f (Iic x) x)

theorem prove_claim_18 : claim_18 := by
  intro f
  rw [valid_closed]
  exact ⟨fun h => ⟨h.first,h.anti,fun x _ => continuousWithinAt_Iio_iff_Iic.mp (cutL h x)⟩,
    fun ⟨z,m,l⟩ => closedOfLimits m z (fun x p => continuousWithinAt_Iio_iff_Iic.mpr (l x p))⟩

theorem tensor_glb (A : Set E) : ∃ f : E, IsGLB A f ∧ ∀ x, f x = ⨅ g ∈ A, g x := by
  let F (x : U) := ⨅ g ∈ A, g x
  have a : Antitone F := fun _ _ l => iInf_mono fun g => iInf_mono fun _ => g.anti l
  have b : ClosedDown F := by
    intro x
    refine le_antisymm (le_iInf fun _ => le_iInf fun p => a p.le)
      (le_iInf fun g => le_iInf fun hg => ?_)
    rw [g.left (allZ x)]
    exact le_iInf fun y => le_iInf fun p =>
      iInf₂_le_of_le y p (iInf₂_le_of_le g hg le_rfl)
  refine ⟨⟨F,valid_closed.mpr b⟩,⟨?_,?_⟩,fun _ => rfl⟩
  · intro g hg x
    exact iInf₂_le_of_le g hg le_rfl
  intro g hg x
  exact le_iInf fun u => le_iInf fun hu => hg hu x

def claim_19 : Prop := ∀ A : Set E, (∃ f, IsGLB A f) ∧ (∃ g, IsLUB A g)

theorem prove_claim_19 : claim_19 := by
  intro A
  obtain ⟨f,h,_⟩ := tensor_glb A
  obtain ⟨g,k,_⟩ := tensor_glb (upperBounds A)
  exact ⟨⟨f,h⟩,⟨g,fun _ p => k.2 (fun _ l => l p),fun _ q => k.1 q⟩⟩

def claim_20 : Prop := (∀ r : U, Valid false (om r)) ∧
    (∀ x, (⊥:E) x = om ⊥ x) ∧ (∀ f : E, ∀ x, om ⊥ x ≤ f x)

theorem prove_claim_20 : claim_20 :=
  ⟨fun r => om_valid (allZ r),tensor_bot_pt,fun f x => (show (⊥:E) ≤ f from bot_le) x⟩

theorem meet_value {f g : U → U} (h : Antitone f) (k : Antitone g) (x : U) :
    conv min min f g x = min (f x) (g x) := by
  refine le_antisymm (conv_le.mpr fun u v e => ?_) (conv_term (min_self x))
  rw [← e]
  exact min_le_min (h (min_le_left _ _)) (k (min_le_right _ _))

def claim_21 : Prop := ∀ f g : E, (∀ x, conv min min f g x = min (f x) (g x)) ∧
    (conv min min f g = f.val ↔ f ≤ g)

theorem prove_claim_21 : claim_21 := by
  intro f g
  have p := meet_value f.anti g.anti
  refine ⟨p,fun h x => min_eq_left_iff.mp ?_,fun h => funext fun x => (p x).trans
    (min_eq_left (h x))⟩
  exact (p x).symm.trans (congrFun h x)

abbrev Truth := U → U

noncomputable def meetM (f g : Truth) := conv min min f g

theorem meet_symm (f g : Truth) : meetM f g = meetM g f := by
  suffices ∀ a b : Truth, meetM a b ≤ meetM b a from le_antisymm (this f g) (this g f)
  intro a b x
  refine conv_le.mpr fun u v e => ?_
  rw [min_comm]
  exact conv_term ((min_comm v u).trans e)

theorem meet_le (f g h : Truth) : meetM (meetM f g) h ≤ meetM f (meetM g h) := by
  intro x
  refine conv_le.mpr fun a b e => le_of_forall_lt_imp_le_of_dense fun z p => ?_
  obtain ⟨l,r⟩ := lt_min_iff.mp p
  obtain ⟨u,l⟩ := lt_iSup_iff.mp l
  obtain ⟨v,l⟩ := lt_iSup_iff.mp l
  obtain ⟨k,l⟩ := lt_iSup_iff.mp l
  have m : z ≤ min (f u) (min (g v) (h b)) := by rw [← min_assoc];exact le_min l.le r.le
  have n : min u (min v b) = x := by rw [← min_assoc,k,e]
  exact m.trans ((min_le_min le_rfl (conv_term (S:=min) (T:=min) (f:=g) (g:=h)
    (u:=v) (v:=b) rfl)).trans (conv_term n))

theorem meet_assoc (f g h : Truth) : meetM (meetM f g) h = meetM f (meetM g h) := by
  refine le_antisymm (meet_le _ _ _) ?_
  rw [meet_symm f (meetM g h),meet_symm g h,meet_symm (meetM f g) h,meet_symm f g]
  exact meet_le _ _ _

def meetRel (f g : Truth) := meetM f g = f

def claim_22 : Prop := (∀ f, meetRel f f) ∧
    (∀ f g, meetRel f g → meetRel g f → f = g) ∧
    (∀ f g h, meetRel f g → meetRel g h → meetRel f h)

theorem prove_claim_22 : claim_22 := by
  refine ⟨fun f => funext fun x => le_antisymm (conv_le.mpr fun u v e => ?_)
    ((min_self (f x)).ge.trans (conv_term (min_self x))),
    fun f g h k => h.symm.trans ((meet_symm _ _).trans k),fun f g h p q => ?_⟩
  · rcases min_choice u v with a|a
    · rw [← e,a];exact min_le_left _ _
    rw [← e,a];exact min_le_right _ _
  unfold meetRel at *
  calc
    meetM f h = meetM (meetM f g) h := congrArg (fun a => meetM a h) p.symm
    _ = f := by rw [meet_assoc,q,p]

noncomputable def spike (x y : U) := if x = ⊥ then y else if y = ⊥ then x else ⊤

theorem spike_zero (y : U) : spike ⊥ y = y := by simp [spike]
theorem spike_zero' (x : U) : spike x ⊥ = x := by by_cases h : x = ⊥ <;> simp [spike,h]

theorem spike_pos {x y : U} (p : x ≠ ⊥) (q : y ≠ ⊥) : spike x y = ⊤ := by simp [spike,p,q]

theorem spike_conorm : Conorm spike := by
  refine ⟨?_,fun x => ⟨spike_zero _,spike_zero' _⟩,?_,?_⟩
  · intro x y z w a b
    by_cases l : z = ⊥
    · have v := bot_unique (a.trans l.le);rw [l,v,spike_zero,spike_zero];exact b
    by_cases m : w = ⊥
    · have v := bot_unique (b.trans m.le);rw [m,v,spike_zero',spike_zero'];exact a
    rw [spike_pos l m];exact le_top
  · intro x y
    by_cases u : x = ⊥
    · rw [u,spike_zero,spike_zero']
    by_cases v : y = ⊥
    · rw [v,spike_zero,spike_zero']
    rw [spike_pos u v,spike_pos v u]
  intro x y z
  by_cases u : x = ⊥
  · rw [u,spike_zero,spike_zero]
  by_cases v : y = ⊥
  · rw [v,spike_zero',spike_zero]
  by_cases w : z = ⊥
  · rw [w,spike_zero',spike_zero']
  rw [spike_pos u v,spike_pos v w,spike_pos top_ne_bot w,spike_pos u top_ne_bot]

noncomputable def halfU : U := ⟨1/2,by norm_num,by norm_num⟩
noncomputable def fourFifths : U := ⟨4/5,by norm_num,by norm_num⟩

theorem half_posU : ⊥ < halfU := by change (0:ℝ) < 1/2; norm_num
theorem half_gap : halfU < fourFifths := by change (1:ℝ)/2 < 4/5; norm_num
theorem upper_gap : fourFifths < ⊤ := by change (4:ℝ)/5 < 1; norm_num

theorem spike_formula {T : Op} (t : Ct T) :
    conv spike T (om halfU) (om halfU) ⊤ = ⊤ ∧
    ∀ x ∈ Ico fourFifths (⊤:U), conv spike T (om halfU) (om halfU) x = ⊥ := by
  refine ⟨top_unique ?_,fun x h => bot_unique (conv_le.mpr fun u v e => ?_)⟩
  · have z := conv_term (T:=T) (f:=om halfU) (g:=om halfU) (spike_pos half_posU.ne' half_posU.ne')
    simpa only [om,le_refl,ite_true,t.one] using z
  have k := (half_gap.trans_le h.1).not_ge
  by_cases a : u = ⊥
  · rw [a,spike_zero] at e
    rw [e]
    simp [om,k,t.zero']
  by_cases b : v = ⊥
  · rw [b,spike_zero'] at e
    rw [e]
    simp [om,k,t.zero]
  exact (h.2.ne' ((spike_pos a b).symm.trans e)).elim

theorem spike_fails {T : Op} (t : Ct T) :
    ¬ Antitone (conv spike T (om halfU) (om halfU)) := by
  intro h
  have k := h upper_gap.le
  rw [(spike_formula t).1,(spike_formula t).2 _ ⟨le_rfl,upper_gap⟩] at k
  exact bot_lt_top.not_ge k

def claim_23 : Prop := Conorm spike ∧ ¬ Cont spike ∧
    ¬ ContinuousOn (Function.uncurry spike) smallSquare ∧
    ∀ T : Op, Ct T → conv spike T (om halfU) (om halfU) ⊤ = ⊤ ∧
      (∀ x ∈ Ico fourFifths (⊤:U), conv spike T (om halfU) (om halfU) x = ⊥) ∧
      ¬ Antitone (conv spike T (om halfU) (om halfU)) ∧
      ¬ Valid false (conv spike T (om halfU) (om halfU))

theorem prove_claim_23 : claim_23 := by
  have v : ¬ Cont spike := by
    intro h
    have f := (prove_claim_20.1 halfU).anti
    have t : Ct min := ⟨fun _ _ _ _ => min_le_min,fun _ => ⟨min_eq_right le_top,min_eq_left le_top⟩⟩
    exact spike_fails t (conv_anti spike_conorm.iden h t f f)
  exact ⟨spike_conorm,v,fun p => v (prove_claim_3 spike
    ⟨fun x => ⟨(x,⊥),spike_zero' x⟩,spike_conorm.mono,p⟩ spike_conorm.iden),fun T t =>
    ⟨(spike_formula t).1,(spike_formula t).2,spike_fails t,fun k => spike_fails t k.anti⟩⟩

def SeparateRight (T : Op) : Prop := ∀ x y : U, x < ⊤ → y < ⊤ →
    T x y = (⨅ u, ⨅ (_ : x < u), T u y) ∧ T x y = (⨅ v, ⨅ (_ : y < v), T x v)

def claim_24 : Prop := ∀ T : Op, Increasing T → (RightC T ↔ SeparateRight T)

theorem prove_claim_24 : claim_24 := by
  intro T m
  constructor
  · intro h x y p q
    constructor
    · refine le_antisymm (le_iInf fun _ => le_iInf fun v => m v.le le_rfl) ?_
      rw [h _ _ p q]
      exact le_iInf fun a => le_iInf fun l => le_iInf fun b => le_iInf fun r =>
        iInf₂_le_of_le a l (m le_rfl r.le)
    refine le_antisymm (le_iInf fun _ => le_iInf fun v => m le_rfl v.le) ?_
    rw [h _ _ p q]
    exact le_iInf fun a => le_iInf fun l => le_iInf fun b => le_iInf fun r =>
      iInf₂_le_of_le b r (m l.le le_rfl)
  intro h x y p q
  refine le_antisymm (le_iInf fun _ => le_iInf fun l => le_iInf fun _ => le_iInf fun r =>
    m l.le r.le) ?_
  rw [(h x y p q).1]
  refine le_iInf fun a => le_iInf fun l => ?_
  obtain ⟨u,v,w⟩ := exists_between l
  refine le_trans ?_ (m w.le (le_refl y))
  rw [(h u y (w.trans_le le_top) q).2]
  exact iInf₂_le_of_le u v le_rfl

theorem cont_right {T : Op} (m : Increasing T) (h : Cont T) : RightC T := by
  intro x y p q
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,p⟩
  have : (𝓝[>] y).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,q⟩
  refine le_antisymm (le_iInf fun _ => le_iInf fun l =>
    le_iInf fun _ => le_iInf fun k => m l.le k.le) ?_
  have v : Continuous (fun t => T t y) := h.comp (continuous_id.prodMk continuous_const)
  apply ge_of_tendsto (v.tendsto x |>.mono_left (nhdsWithin_le_nhds (s:=Ioi x)))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have w : Continuous (T a) := h.comp (continuous_const.prodMk continuous_id)
  apply ge_of_tendsto (w.tendsto y |>.mono_left (nhdsWithin_le_nhds (s:=Ioi y)))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact iInf₂_le_of_le a (mem_Ioi.mp ha) (iInf₂_le_of_le b (mem_Ioi.mp hb) le_rfl)

def claim_25 : Prop := ∀ T : Op, Ct T → (Cont T ↔ LeftC T ∧ RightC T)

theorem prove_claim_25 : claim_25 := by
  intro T m
  refine ⟨fun h => ⟨cont_left m.mono h,cont_right m.mono h⟩,fun ⟨l,r⟩ =>
    continuous_iff_continuousAt.mpr fun z => tendsto_order.mpr ⟨fun a p => ?_,
      upper_pair m r (continuous_fst.upperSemicontinuous z) (continuous_snd.upperSemicontinuous z)⟩⟩
  change a < T z.1 z.2 at p
  have i := (bot_le.trans_lt p).trans_le (m.fst _ _)
  have j := (bot_le.trans_lt p).trans_le (m.snd _ _)
  rw [l _ _ i j] at p
  obtain ⟨x,p⟩ := lt_iSup_iff.mp p
  obtain ⟨k,p⟩ := lt_iSup_iff.mp p
  obtain ⟨y,p⟩ := lt_iSup_iff.mp p
  obtain ⟨f,p⟩ := lt_iSup_iff.mp p
  filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds k),
    (continuous_snd.tendsto z).eventually (lt_mem_nhds f)] with u e v
  exact p.trans_le (m.mono e.le v.le)

def claim_26 : Prop := ∀ S : Op, Conorm S → Cont S → IsClosed (Ids S) ∧
    ⊥ ∈ Ids S ∧ ⊤ ∈ Ids S ∧ ∀ x, S x x ≠ x →
      Component S (floorId S x) (ceilId S x) ∧ x ∈ Ioo (floorId S x) (ceilId S x)

theorem prove_claim_26 : claim_26 := fun _ s h =>
  ⟨ids_closed h,s.one _,s.top _,fun _ l => component_at s h l⟩

def claim_27 : Prop := ∀ (S : Op), Cs S → TwoSided S ⊥ → ∀ u v x, x ≤ S u v →
    ∃ a b, a ≤ u ∧ b ≤ v ∧ S a b = x

theorem prove_claim_27 : claim_27 := fun _ s e _ _ _ k =>
  rect_range e (prove_claim_3 _ s e) k

def claim_28 : Prop := ∀ S T : Op, Conorm S → Cont S → Tri T → RightC T →
    (∀ x, (fibre S x).Nonempty ∧ IsCompact (fibre S x)) ∧
    ∀ f g : E, UpperSemicontinuous (score T f g) ∧ UpperSemicontinuous (conv S T f g)

theorem prove_claim_28 : claim_28 := fun _ _ s h t r =>
  ⟨fun x => ⟨⟨(x,⊥),s.one x⟩,fibre_compact h x⟩,fun f g =>
    ⟨score_upper t.ct r f g,conv_upper s h t.ct r f g⟩⟩

def claim_29 : Prop := ∀ S T : Op, Conorm S → Tri T →
    (∀ f : Truth, conv S T f (om ⊥) = f ∧ conv S T (om ⊥) f = f) ∧
    ∀ f g : Truth, conv S T f g = conv S T g f

theorem prove_claim_29 : claim_29 := fun _ _ s t =>
  ⟨fun f => ⟨conv_identity s t.ct f,(conv_comm s t _ _).trans (conv_identity s t.ct f)⟩,
    conv_comm s t⟩

def claim_30 : Prop := ∀ S T : Op, Conorm S → Cont S → Tri T → RightC T →
    ∀ (f g h : E) (x : U), conv S T (conv S T f g) h x =
      ⨆ a, ⨆ b, ⨆ c, ⨆ (_ : S (S a b) c = x), T (T (f a) (g b)) (h c)

theorem prove_claim_30 : claim_30 := by
  intro S T s l t r f g h x
  refine le_antisymm (conv_le.mpr fun u v p => ?_)
    (iSup_le fun a => iSup_le fun b => iSup_le fun c => iSup_le fun e => ?_)
  · obtain ⟨a,b,k,m⟩ := attained_E s l t.ct r f g u
    rw [m]
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup₂_of_le v (by rw [k,p]) le_rfl))
  exact (t.mono (conv_term (S:=S) (u:=a) (v:=b) rfl) le_rfl).trans (conv_term e)

def claim_31 : Prop := ∀ S T : Op, Cs S → Ct T → Convolution false S T →
    (∀ x y, conv S T (om x) (om y) = om (S x y)) ∧ Function.Injective om

theorem prove_claim_31 : claim_31 := fun _ _ s t h =>
  ⟨fun x y => (om_product s t h (allZ x) (allZ y)).1,om_inj⟩

def claim_32 : Prop := ∀ S : Op, Conorm S → Cont S → S ≠ max →
    (∃ z ∈ Ioo (⊥:U) ⊤, S z z ≠ z) ∧
    (∀ z, S z z ≠ z → ∃ c ∈ Ioo (floorId S z) (ceilId S z),
      c < S c c ∧ S c c < S (S c c) c ∧ S (S c c) c < ceilId S z)

theorem prove_claim_32 : claim_32 := by
  intro S s l m
  obtain ⟨r,h⟩ := not_max s m
  obtain ⟨_,a,b⟩ := component_at s l h
  refine ⟨⟨r,⟨bot_lt_of_lt a,lt_top_of_lt b⟩,h⟩,fun z e => ?_⟩
  obtain ⟨C,i,j⟩ := component_at s l e
  obtain ⟨w,_,g⟩ := build_halves C (show z ∈ Ioo _ _ from ⟨i,j⟩)
  let c := w 2
  have pc := (g.mem 2).1
  have d : c < S c c := C.progress pc pc.le (g.mem 2).2
  have v : S c c < ceilId S z := (g.halve 1).trans_lt (g.mem 1).2
  refine ⟨c,g.mem 2,d,C.progress pc (pc.trans d).le v,?_⟩
  have u : S (S c c) (S c c) = w 0 := by
    rw [show S c c = w 1 from g.halve 1,g.halve 0]
  exact (s.mono le_rfl d.le).trans_lt (u.trans_lt (g.mem 0).2)

theorem block_origin {S T : Op} (s : Conorm S) (t : Ct T) (c a b : U) :
    conv S T (Block c a) (Block c b) ⊥ = ⊤ :=
  conv_first s.iden t (block (allZ c) a) (block (allZ c) b)

theorem block_initial {S T : Op} (s : Conorm S) (t : Ct T) {x c : U}
    (p : ⊥ < x) (l : x ≤ c) (a b : U) :
    conv S T (Block c a) (Block c b) x = max a b := by
  refine le_antisymm (conv_le.mpr fun u v e => ?_) (max_le ?_ ?_)
  · by_cases h : u = ⊥
    · rw [h,s.unit] at e
      rw [e,block_val p l]
      exact (t.snd _ _).trans (le_max_right _ _)
    rw [block_val (bot_lt_iff_ne_bot.mpr h) ((s.fst u v).trans (e.le.trans l))]
    exact (t.fst _ _).trans (le_max_left _ _)
  · have m := conv_term (T:=T) (f:=Block c a) (g:=Block c b) (s.one x)
    rw [block_val p l,show Block c b ⊥ = ⊤ by simp [Block],t.one] at m
    exact m
  have m := conv_term (T:=T) (f:=Block c a) (g:=Block c b) (s.unit x)
  rw [block_val p l,show Block c a ⊥ = ⊤ by simp [Block],t.unit] at m
  exact m

def claim_33 : Prop := ∀ S T : Op, Conorm S → Cont S → Ct T → ∀ c a b x : U,
    Valid false (Block c a) ∧ conv S T (Block c a) (Block c b) x =
      if x = ⊥ then ⊤ else if x ≤ c then max a b else if x ≤ S c c then T a b else ⊥

theorem prove_claim_33 : claim_33 := by
  intro S T s h t c a b x
  refine ⟨block_valid (allZ c) a,?_⟩
  split_ifs with p q r
  · subst x;exact block_origin s t _ _ _
  · exact block_initial s t (bot_lt_iff_ne_bot.mpr p) q a b
  · exact block_pair s h t (lt_of_not_ge q) r a b
  exact block_support s t (lt_of_not_ge r) a b

theorem conv_flip {S T : Op} (s : Conorm S) (f g : Truth) :
    conv S T f g = conv S (flip T) g f := by
  funext x
  exact le_antisymm (conv_le.mpr fun u v e => conv_term ((s.comm v u).trans e))
    (conv_le.mpr fun u v e => conv_term ((s.comm v u).trans e))

theorem ct_flip {T : Op} (t : Ct T) : Ct (flip T) :=
  ⟨fun _ _ _ _ l r => t.mono r l,fun _ => ⟨t.one _,t.unit _⟩⟩

def claim_34 : Prop := ∀ S T : Op, Conorm S → Cont S → Ct T → ∀ c a b d x : U,
    S c c < x → x ≤ S (S c c) c →
    (∃ y ∈ Ioc ⊥ c, S (S c c) y = x) ∧
    conv S T (conv S T (Block c a) (Block c b)) (Block c d) x = T (T a b) d ∧
    conv S T (Block c a) (conv S T (Block c b) (Block c d)) x = T a (T b d)

theorem prove_claim_34 : claim_34 := by
  intro S T s h t c a b d x p q
  refine ⟨?_,block_triple s h t p q _ _ _,?_⟩
  · have k : Continuous (S (S c c)) := h.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,l,e⟩ := intermediate_value_Icc (bot_le : ⊥ ≤ c) k.continuousOn
      (show x ∈ Icc (S (S c c) ⊥) (S (S c c) c) by rw [s.one];exact ⟨p.le,q⟩)
    exact ⟨y,⟨bot_lt_iff_ne_bot.mpr (by intro f;rw [f,s.one] at e;exact p.ne e),l.2⟩,e⟩
  rw [conv_flip s,conv_flip (T:=T) s (Block c b)]
  exact block_triple s h (ct_flip t) p q d b a

def claim_35 : Prop := ∀ S : Op, Conorm S → Cont S →
    ∀ a b c, Component S a b → a ≤ c → S c c < b →
      ∀ x ∈ Icc a c, (StrictMonoOn (S x) (Icc a c) ∧ StrictMonoOn (fun y => S y x) (Icc a c))

theorem prove_claim_35 : claim_35 := by
  intro S s _ a b c C _ p x hx
  have k : StrictMonoOn (S x) (Icc a c) :=
    fun _ hy _ hz l => component_strict C hx.1 hy.1 l ((s.mono hx.2 hz.2).trans_lt p)
  refine ⟨k,fun y hy z hz l => ?_⟩
  simp only [s.comm y x,s.comm z x]
  exact k hy hz l

def claim_36 : Prop := ∀ S : Op, Conorm S → Cont S → S ≠ max →
    ∃ c, ∃ h : Breakpoint S c,
      (∀ x, Valid false (ramp h.pos x) ∧ Valid true (ramp h.pos x) ∧
        ramp h.pos x c = x ∧ ∀ t < c, x < ⊤ → x < ramp h.pos x t) ∧
      (∀ u v, S u v = S c c → u ≤ c → v ≤ c → u = c ∧ v = c)

theorem prove_claim_36 : claim_36 := by
  intro S s c m
  obtain ⟨x,h⟩ := breakpoint_exists s c m
  exact ⟨x,h,fun z => ⟨ramp_valid h.pos h.small z,ramp_valid h.pos h.small z,
    ramp_base h.pos z,fun _ l => ramp_high h.pos l⟩,fun _ _ => h.corner s⟩

def claim_37 : Prop := ∀ S T : Op, Conorm S → Cont S → Ct T →
    ∀ c, ∀ h : Breakpoint S c, ∀ a b, a < ⊤ → b < ⊤ →
    conv S T (ramp h.pos a) (ramp h.pos b) (S c c) = T a b ∧
    ∀ x < S c c, (∃ u < c, S u u = x) ∧
      (⨅ u, ⨅ (_ : a < u), ⨅ v, ⨅ (_ : b < v), T u v) ≤
        conv S T (ramp h.pos a) (ramp h.pos b) x

theorem prove_claim_37 : claim_37 := by
  intro S T s l t c h a b p q
  refine ⟨ramp_corner s t h a b,fun x k => ⟨diag_below s l k,?_⟩⟩
  obtain ⟨u,v,e⟩ := diag_below s l k
  exact iInf₂_le_of_le _ (ramp_high h.pos v p) (iInf₂_le_of_le _
    (ramp_high h.pos v q) (conv_term e))

def claim_38 : Prop := ∀ T : Op, Ct T →
    (∀ f g : E, ∀ x, conv max T f g x = max (f x) (g x)) ∧
    Convolution false max T ∧ Convolution true max T

theorem prove_claim_38 : claim_38 := fun _ t =>
  ⟨conv_max t,max_convolution t,max_convolution t⟩

def claim_39 : Prop := ∀ F G : Ddf, 0 ≤ levy F G ∧ levy F G ≤ 1 ∧
    (levy F G = 0 ↔ F = G) ∧ levy F G = levy G F ∧
    (∀ H, levy F H ≤ levy F G + levy G H) ∧ dist F G = levy F G

theorem prove_claim_39 : claim_39 := fun F G =>
  ⟨levy_nonneg _ _,levy_small _ _,⟨levy_sep,fun h => by rw [h,levy_refl]⟩,
    levy_symm _ _,levy_triangle _ _,dist_levy _ _⟩

noncomputable def lateD : Ddf :=
  ⟨fun x => if x = ⊤ then ⊤ else ⊥,by
    refine ⟨?_,by simp,by simp,fun x _ p => ?_⟩
    · intro x y h
      by_cases e : x = ⊤
      · have z := top_unique (e.ge.trans h)
        simp only [e,z,ite_true,le_refl]
      simp [e]
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (by filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t ht
          exact ite_eq_right (ne_of_lt ht)) (ite_eq_right p.ne)⟩

def claim_40 : Prop := ∃ F : Ddf, leftD F ⊤ < F ⊤ ∧
    ∀ t : ℝ, t < 0 → atR F t = 0

theorem prove_claim_40 : claim_40 := by
  refine ⟨lateD,?_,fun _ p => atR_neg _ p.le⟩
  have e : leftD lateD ⊤ = ⊥ := bot_unique (iSup_le fun x => iSup_le fun p =>
    (show lateD x = ⊥ from ite_eq_right p.ne).le)
  rw [e,lateD.inf];exact bot_lt_top

structure Copula (C : Op) : Prop where
  low : ∀ x, C x ⊥ = ⊥ ∧ C ⊥ x = ⊥
  marg : TwoSided C ⊤
  rect : ∀ a b x y, a ≤ x → b ≤ y →
    (C a y).val + (C x b).val ≤ (C a b).val + (C x y).val

theorem cop_v {C : Op} (h : Copula C) (a : U) {b y : U} (k : b ≤ y) :
    0 ≤ (C a y).val - (C a b).val ∧ (C a y).val - (C a b).val ≤ y.val - b.val := by
  have p := h.rect ⊥ b a y bot_le k
  have q := h.rect a b ⊤ y le_top k
  rw [(h.low y).2,(h.low b).2] at p
  rw [(h.marg b).1,(h.marg y).1] at q
  constructor <;> linarith

theorem cop_h {C : Op} (h : Copula C) (b : U) {a x : U} (k : a ≤ x) :
    0 ≤ (C x b).val - (C a b).val ∧ (C x b).val - (C a b).val ≤ x.val - a.val := by
  have p := h.rect a ⊥ x b k bot_le
  have q := h.rect a b x ⊤ k le_top
  rw [(h.low x).1,(h.low a).1] at p
  rw [(h.marg a).2,(h.marg x).2] at q
  constructor <;> linarith

theorem cop_bounds {C : Op} (h : Copula C) (a b : U) :
    a.val + b.val - (C a b).val ∈ Icc (0:ℝ) 1 := by
  have v := cop_v h a (le_top : b ≤ ⊤)
  rw [(h.marg a).2] at v
  have w : (⊤:U).val = 1 := rfl
  constructor <;> linarith [b.property.1]

noncomputable def csum {C : Op} (h : Copula C) (a b : U) : U :=
  ⟨a.val + b.val - (C a b).val,cop_bounds h a b⟩

theorem csum_val {C : Op} (h : Copula C) (a b : U) :
    (csum h a b).val = a.val + b.val - (C a b).val := rfl

theorem csum_incr {C : Op} (h : Copula C) {a b x y : U} (p : a ≤ x) (q : b ≤ y) :
    csum h a b ≤ csum h x y ∧
    (csum h x y).val - (csum h a b).val ≤ x.val-a.val + (y.val-b.val) := by
  rw [← Subtype.coe_le_coe,csum_val,csum_val]
  constructor <;> linarith [cop_h h b p,cop_v h x q]

theorem csum_cr {C : Op} (h : Copula C) : Cr (csum h) := by
  refine ⟨fun _ _ _ _ p q => (csum_incr h p q).1,fun x => ?_⟩
  constructor <;> apply Subtype.ext <;> simp [csum_val,(h.low x).1,(h.low x).2]

theorem csum_bound {C : Op} (h : Copula C) (a b x y : U) :
    (csum h a b).val - (csum h x y).val ≤ dist a x + dist b y := by
  have k := (csum_incr h (le_max_right a x) (le_max_right b y)).2
  have w : (csum h a b).val ≤ (csum h (max a x) (max b y)).val :=
    (csum_incr h (le_max_left _ _) (le_max_left _ _)).1
  have p (u v : U) : (max u v).val - v.val ≤ dist u v := by
    rcases max_choice u v with e|e
    · rw [e,Subtype.dist_eq,Real.dist_eq];exact le_abs_self _
    rw [e,sub_self];exact dist_nonneg
  linarith [p a x,p b y]

theorem csum_cont {C : Op} (h : Copula C) : Cont (csum h) := by
  refine Metric.continuous_iff.mpr fun ⟨x,y⟩ e p => ⟨e/2,half_pos p,fun ⟨a,b⟩ k => ?_⟩
  have l : max (dist a x) (dist b y) < e/2 := k
  obtain ⟨q,r⟩ := max_lt_iff.mp l
  change dist (csum h a b) (csum h x y) < e
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  have w := csum_bound h x y a b
  rw [dist_comm x a,dist_comm y b] at w
  constructor <;> linarith [csum_bound h a b x y]

noncomputable def rho {C : Op} (h : Copula C) (L : OpL) (F G : Ddf) (x : ℝ≥0∞) : U :=
  ⨅ u, ⨅ v, ⨅ (_ : L u v = x),
    (⟨(F u).val + (G v).val - (C (F u) (G v)).val,cop_bounds h _ _⟩ : U)

def claim_41 : Prop := ∀ C : Op, ∀ h : Copula C, Cr (csum h) ∧ Cont (csum h) ∧
    (∀ x y, (csum h x y).val = x.val + y.val - (C x y).val) ∧
    ∀ L F G, rho h L F G = tau (csum h) L F G

theorem prove_claim_41 : claim_41 := fun _ h =>
  ⟨csum_cr h,csum_cont h,csum_val h,fun _ _ _ => rfl⟩

def claim_42 : Prop := ∀ C : Op, ∀ h : Copula C, ∀ L, Cl L →
    let crit := Conorm L ∧ ContL L ∧ NoDiv L ∧ (L ≠ max → Conorm (csum h))
    ((∃ W : Ddf → Ddf → Ddf, Tri W ∧ ∀ F G x, W F G x = rho h L F G x) ↔ crit) ∧
    ((∃ W : Ddf → Ddf → Ddf, Tri W ∧ (∀ F G x, W F G x = rho h L F G x) ∧
      Continuous (Function.uncurry W)) ↔ crit)

theorem prove_claim_42 : claim_42 := by
  intro C h L l
  change (Triangle (csum h) L ↔ _) ∧ (ContinuousTriangle (csum h) L ↔ _)
  have r := csum_cr h
  have c := csum_cont h
  rw [prove_claim_15 _ _ r l,prove_claim_16 _ _ r l]
  simp only [cont_left r.mono c,c,and_true,iff_self,and_self]

def claim_43 : Prop := Continuous phi ∧ Continuous phi.symm ∧ phi ⊤ = ⊤ ∧
    (∀ x : ℝ≥0∞, x ≠ ⊤ → (phi x).val = 1 - Real.exp (-x.toReal)) ∧
    ∀ y : U, y < ⊤ → phi.symm y = ENNReal.ofReal (-Real.log (1-y.val))

theorem prove_claim_43 : claim_43 := by
  refine ⟨phi.continuous,phi.symm.continuous,phi.map_top,fun x k => ?_,fun y k => ?_⟩
  · change 1 - (eInv x).val = _
    rw [eInv,ite_eq_right k]
  change nLog (negU y) = _
  rw [nLog,ite_eq_right (npos.mpr k).ne']
  rfl

def claim_44 : Prop := Function.Bijective proj ∧
    (∀ F G : Ddf, proj F ≤ proj G ↔ G ≤ F) ∧
    (∀ F : Ddf, (∀ x : U, x < ⊤ → (proj F x).val =
      1 - (F (ENNReal.ofReal (-Real.log (1-x.val)))).val) ∧ proj F ⊤ = ⊥) ∧
    proj ⊤ = ⊥

theorem prove_claim_44 : claim_44 := by
  refine ⟨⟨Function.LeftInverse.injective up,Function.RightInverse.surjective pu⟩,
    fun _ _ => project_le,fun F => ⟨fun x p => ?_,(proj F).last rfl⟩,project_top⟩
  rw [proj_apply,prove_claim_43.2.2.2.2 x p]
  rfl

def claim_45 : Prop := ∀ (R : Op) (L : OpL), Cr R → Cl L →
    Cs (induced L) ∧ Ct (dualOp R) ∧
    (∀ F G : ℝ≥0∞ → U, project (tau R L F G) =
      conv (induced L) (dualOp R) (project F) (project G)) ∧
    (Triangle R L ↔ Convolution true (induced L) (dualOp R))

theorem prove_claim_45 : claim_45 := fun _ _ r l =>
  ⟨induced_cs l,dual_ct r,fun _ _ => funext (intertwine _ _ _ _),triangle_iff _ _⟩

def claim_46 : Prop := ∀ S T : Op, Conorm S → Cont S → NoDiv S → Tri T → RightC T →
    (∀ x y, x ≤ y → ∀ p ∈ fibre S x, p ∈ Icc (⊥:U) y ×ˢ Icc (⊥:U) y) ∧
    (∀ f g : Eprime, conv S T f g ⊤ = ⊥) ∧ Hits true S T ∧ ClosedConv true S T

theorem prove_claim_46 : claim_46 := fun _ _ s h n t r =>
  ⟨fun _ _ k p e => ⟨⟨bot_le,(s.fst p.1 p.2).trans (Eq.le e |>.trans k)⟩,
    ⟨bot_le,(s.snd p.1 p.2).trans (Eq.le e |>.trans k)⟩⟩,
    ep_zero n t.ct,ep_hits s h n t.ct r,ep_closed s h n t.ct r⟩

def claim_47 : Prop := ∀ S T : Op, Cs S → Ct T →
    (Convolution true S T ↔ Conorm S ∧ Cont S ∧ NoDiv S ∧ (S ≠ max → Tri T ∧ RightC T))

theorem prove_claim_47 : claim_47 := fun _ _ => ep_iff

def claim_48 : Prop := ∀ (R : Op) (L : OpL),
    (Conorm (induced L) ↔ Conorm L) ∧ (Cont (induced L) ↔ ContL L) ∧
    (NoDiv (induced L) ↔ NoDiv L) ∧ (induced L = max ↔ L = max) ∧
    (Tri (dualOp R) ↔ Conorm R) ∧ (RightC (dualOp R) ↔ LeftC R)

theorem prove_claim_48 : claim_48 := fun _ _ =>
  ⟨induced_conorm _,induced_cont _,induced_nodiv _,induced_max _,dual_tri _,dual_right _⟩

def claim_49 : Prop := ∀ R : Op, Cr R → (∀ (F G : Ddf) x, tau R max F G x = min (F x) (G x)) ∧
    Triangle R max ∧ ∀ W, Represents W R max → ∀ F G H K,
    levy (W F G) (W H K) ≤ max (levy F H) (levy G K)

theorem prove_claim_49 : claim_49 := by
  intro R r
  refine ⟨tau_max r,(triangle_iff R max).mpr ?_,fun _ w => min_bound r w⟩
  rw [(induced_max max).mpr rfl]
  exact max_convolution (dual_ct r)

def Lfiber (L : OpL) (x : ℝ≥0∞) := {p : ℝ≥0∞ × ℝ≥0∞ | L p.1 p.2 = x}

def claim_50 : Prop := ∀ L : OpL, Conorm L → ContL L → ∀ x : ℝ≥0∞,
    (Lfiber L x).Nonempty ∧ IsCompact (Lfiber L x) ∧
    Lfiber L x ⊆ Icc 0 x ×ˢ Icc 0 x

theorem prove_claim_50 : claim_50 := by
  intro L s l x
  refine ⟨⟨(x,0),s.one x⟩,(isClosed_eq l (continuous_const (y:=x))).isCompact,fun p e =>
    ⟨⟨bot_le,(s.fst p.1 p.2).trans_eq e⟩,⟨bot_le,(s.snd p.1 p.2).trans_eq e⟩⟩⟩

def claim_51 : Prop := ∀ (R : Op) (L : OpL), Conorm R → LeftC R → Conorm L →
    ContL L → NoDiv L → ∀ (F G : Ddf) (x : ℝ≥0∞),
    ∃ u v, L u v = x ∧ tau R L F G x = R (F u) (G v)

theorem prove_claim_51 : claim_51 := by
  intro R L r d s l n F G x
  obtain ⟨a,b,h,k⟩ := ep_hits ((induced_conorm L).mpr s) ((induced_cont L).mpr l)
    ((induced_nodiv L).mpr n) ((dual_tri R).mpr r).ct ((dual_right R).mpr d) (proj F) (proj G) (phi x)
  refine ⟨phi.symm a,phi.symm b,phi.injective h,?_⟩
  rw [← ddf_conv_eq,phi.symm_apply_apply,proj_apply,proj_apply,dual_apply] at k
  exact negIso.injective k

theorem weak_lower {F : ℕ → Ddf} {G : Ddf} (h : WeakTo F G)
    {x : ℝ≥0∞} (p : x ≠ ⊤) {u : ℕ → ℝ≥0∞} (q : Tendsto u atTop (𝓝 x)) :
    G x ≤ liminf (fun n => F n (u n)) atTop := by
  rw [← G.left p]
  refine iSup_le fun a => iSup_le fun k => le_of_forall_lt_imp_le_of_dense fun z l => ?_
  obtain ⟨b,⟨m,v⟩,c⟩ := ddf_point G k
  refine le_liminf_of_le (h := ?_)
  filter_upwards [(h b c).eventually (lt_mem_nhds (l.trans_le (G.mono m.le))),
    q.eventually (lt_mem_nhds v)] with n i j
  exact i.le.trans ((F n).mono j.le)

noncomputable def afterD (G : Ddf) (x : ℝ≥0∞) := ⨅ b, ⨅ (_ : x < b), G b

theorem weak_upper {F : ℕ → Ddf} {G : Ddf} (h : WeakTo F G)
    {x : ℝ≥0∞} {u : ℕ → ℝ≥0∞} (q : Tendsto u atTop (𝓝 x)) :
    limsup (fun n => F n (u n)) atTop ≤ afterD G x := by
  refine le_iInf fun a => le_iInf fun k => le_of_forall_gt_imp_ge_of_dense fun z l => ?_
  obtain ⟨b,⟨m,v⟩,c⟩ := ddf_point G k
  refine limsup_le_of_le (h := ?_)
  filter_upwards [(h b c).eventually (gt_mem_nhds ((G.mono v.le).trans_lt l)),
    q.eventually (gt_mem_nhds m)] with n i j
  exact ((F n).mono j.le).trans i.le

theorem ddf_right (G : Ddf) (x : ℝ≥0∞) : Tendsto G (𝓝[>] x) (𝓝 (afterD G x)) := by
  refine tendsto_order.mpr ⟨fun z p => ?_,fun z p => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact p.trans_le (iInf₂_le_of_le u (mem_Ioi.mp hu) le_rfl)
  obtain ⟨b,l⟩ := iInf_lt_iff.mp p
  obtain ⟨k,l⟩ := iInf_lt_iff.mp l
  filter_upwards [Ioo_mem_nhdsGT k] with v hv
  exact (G.mono hv.2.le).trans_lt l

def claim_52 : Prop := ∀ (F : ℕ → Ddf) (G : Ddf), WeakTo F G →
    ∀ (x : ℝ≥0∞), x ≠ ⊤ → ∀ u : ℕ → ℝ≥0∞, Tendsto u atTop (𝓝 x) →
      G x ≤ liminf (fun n => F n (u n)) atTop ∧
      limsup (fun n => F n (u n)) atTop ≤ afterD G x

theorem prove_claim_52 : claim_52 := fun _ _ h _ p _ q =>
  ⟨weak_lower h p q,weak_upper h q⟩

theorem weak_binary {W : Ddf → Ddf → Ddf} (c : Continuous (Function.uncurry W))
    {f g : ℕ → Ddf} {F G : Ddf} (p : WeakTo f F) (q : WeakTo g G) :
    WeakTo (fun n => W (f n) (g n)) (W F G) :=
  ddf_tendsto.mp ((c.tendsto (F,G)).comp
    ((ddf_tendsto.mpr p).prodMk_nhds (ddf_tendsto.mpr q)))

def claim_53 : Prop := ∀ (R : Op) (L : OpL), Conorm L → ContL L → NoDiv L →
    Conorm R → Cont R → ∀ W, Represents W R L →
      UniformContinuous (Function.uncurry W) ∧ ∀ (f g : ℕ → Ddf) (F G : Ddf),
        WeakTo f F → WeakTo g G → WeakTo (fun n => W (f n) (g n)) (W F G)

theorem prove_claim_53 : claim_53 := by
  intro R L s c n r h W w
  have v := uniform_tau s c n r.mono h w
  exact ⟨v,fun _ _ _ _ => weak_binary v.continuous⟩

def claim_54 : Prop := ∀ (R : Op) (L : OpL), Conorm L → ContL L → NoDiv L →
    Conorm R → Cont R → ∀ W, Represents W R L →
    ∀ (f g : ℕ → Ddf) (F G : Ddf), WeakTo f F → WeakTo g G →
    ∀ x : ℝ≥0∞, x ≠ ⊤ →
    let h := fun n => W (f n) (g n) x
    let H := W F G
    H x ≤ liminf h atTop ∧ liminf h atTop ≤ limsup h atTop ∧
      limsup h atTop ≤ afterD H x ∧ Tendsto H (𝓝[>] x) (𝓝 (afterD H x)) ∧
      (ContinuousAt H x → Tendsto h atTop (𝓝 (H x)))

theorem prove_claim_54 : claim_54 := by
  intro R L s c n r k W w f g F G p q x b
  have h := (prove_claim_53 R L s c n r k W w).2 f g F G p q
  exact ⟨weak_lower h b tendsto_const_nhds,liminf_le_limsup,
    weak_upper h tendsto_const_nhds,ddf_right _ _,h x⟩

def claim_55 : Prop := ∀ R : Op, Increasing R → ¬ RightC R →
    ∃ x y, x < ⊤ ∧ y < ⊤ ∧ R x y <
      ⨅ a, ⨅ (_ : x < a), ⨅ b, ⨅ (_ : y < b), R a b

theorem prove_claim_55 : claim_55 := by
  intro R m h
  unfold RightC at h
  push Not at h
  obtain ⟨x,y,p,q,l⟩ := h
  exact ⟨x,y,p,q,lt_of_le_of_ne (le_iInf fun _ => le_iInf fun a =>
    le_iInf fun _ => le_iInf fun b => m a.le b.le) l⟩

def claim_56 : Prop := ∀ L : OpL, Conorm L → L ≠ max →
    ∃ c ∈ Ioo (0:ℝ≥0∞) ⊤, c < L c c

theorem prove_claim_56 : claim_56 := by
  intro L h k
  obtain ⟨z,p⟩ := not_max ((induced_conorm L).mpr h) (mt (induced_max L).mp k)
  have u : z ≠ ⊥ := by intro e;rw [e] at p;exact p (((induced_conorm L).mpr h).one _)
  have v := lt_of_le_of_ne (((induced_conorm L).mpr h).fst z z) (Ne.symm p)
  exact ⟨phi.symm z,⟨iphi_zero.symm.trans_lt (phi.symm.strictMono (bot_lt_iff_ne_bot.mpr u)),
    (phi.symm.strictMono (lt_top_of_lt v)).trans_eq phi.symm.map_top⟩,phi.symm_apply_lt.mpr v⟩

noncomputable def shelf {c : ℝ≥0∞} (p : c < ⊤) (a : U) : Ddf :=
  bar ((phi.strictMono p).trans_eq phi.map_top) a

theorem shelf_value {c : ℝ≥0∞} (p : c < ⊤) (a : U) (x : ℝ≥0∞) :
    shelf p a x = if x = 0 then ⊥ else if x ≤ c then a else ⊤ := by
  simp only [shelf,bar_value,phi.symm_apply_apply]

theorem shelf_middle {R : Op} {L : OpL} (r : Cr R) (s : Conorm L) (l : ContL L)
    {c x : ℝ≥0∞} (p : c < ⊤) (i : c < x) (j : x ≤ L c c) (a b : U) :
    tau R L (shelf p a) (shelf p b) x = R a b := by
  exact bar_tau r s l ((phi.strictMono p).trans_eq phi.map_top)
    (by rwa [phi.symm_apply_apply]) (by rwa [induced_apply,phi.symm_apply_apply]) a b

theorem negate_max (x y : U) : negU (max (negU x) (negU y)) = min x y := by
  rcases le_total x y with l|l
  · rw [max_eq_left (nrev.mpr l),nInv,min_eq_left l]
  rw [max_eq_right (nrev.mpr l),nInv,min_eq_right l]

def claim_57 : Prop := ∀ (R : Op) (L : OpL), Cr R → Conorm L → ContL L →
    ∀ c, ∀ p : c < ⊤, ∀ a b x,
      tau R L (shelf p a) (shelf p b) x =
        if x = 0 then ⊥ else if x ≤ c then min a b else if x ≤ L c c then R a b else ⊤

theorem prove_claim_57 : claim_57 := by
  intro R L r s l c p a b x
  have z := ddf_conv_eq R L (shelf p a) (shelf p b) (phi x)
  rw [phi.symm_apply_apply,shelf,shelf,bar,bar,pu,pu] at z
  have q := (prove_claim_33 _ _ ((induced_conorm L).mpr s) ((induced_cont L).mpr l)
    (dual_ct r) (phi c) (negU a) (negU b) (phi x)).2
  have e : phi x = ⊥ ↔ x = 0 := by rw [← phi_zero,phi.injective.eq_iff]
  have k := congrArg negU (z.trans q)
  simp only [nInv,e,phi.le_iff_le,induced_apply,dual_apply] at k
  refine k.trans ?_
  split_ifs <;> simp only [nTop,nBot,negate_max,nInv]

noncomputable def powTestR (c : ℝ≥0∞) (a : U) (n : ℕ) (x : ℝ≥0∞) : ℝ :=
  a.val + (1-a.val)*(x.toReal/c.toReal)^n

theorem powTest_bounds {c x : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ)
    (h : x ≤ c) : powTestR c a n x ∈ Icc (0:ℝ) 1 := by
  have i := ENNReal.toReal_pos p.ne' q.ne
  have l := div_nonneg (ENNReal.toReal_nonneg (a:=x)) i.le
  have k := (div_le_one i).mpr (ENNReal.toReal_mono q.ne h)
  have w := sub_nonneg.mpr a.property.2
  refine ⟨add_nonneg a.property.1 (mul_nonneg w (pow_nonneg l _)),?_⟩
  unfold powTestR
  linarith [mul_le_of_le_one_right w (pow_le_one₀ (n:=n) l k)]

noncomputable def powTest {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ) (x : ℝ≥0∞) : U :=
  if x = 0 then ⊥ else if h : x ≤ c then ⟨powTestR c a n x,powTest_bounds p q a n h⟩ else ⊤

theorem powTest_value {c x : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ)
    (v : 0 < x) (h : x ≤ c) : (powTest p q a n x).val = powTestR c a n x := by
  simp [powTest,v.ne',h]

theorem powTest_mono {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ) :
    Monotone (powTest p q a n) := by
  intro x y l
  by_cases z : x = 0
  · rw [powTest,ite_eq_left z];exact bot_le
  have i : 0 < x := pos_iff_ne_zero.mpr z
  have j := i.trans_le l
  by_cases h : y ≤ c
  · rw [← Subtype.coe_le_coe,powTest_value p q a n i (l.trans h),powTest_value p q a n j h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_le_div_of_nonneg_right (ENNReal.toReal_mono (h.trans_lt q).ne l)
          ENNReal.toReal_nonneg) _) (sub_nonneg.mpr a.property.2))
  have e : powTest p q a n y = ⊤ := by simp [powTest,h,j.ne']
  rw [e];exact le_top

theorem powTest_good {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ) :
    DCond (powTest p q a n) := by
  refine ⟨powTest_mono p q a n,by simp [powTest],by simp [powTest,q.not_ge],fun x v w => ?_⟩
  rcases le_or_gt x c with h|h
  · have d : ContinuousAt (powTestR c a n) x :=
      continuousAt_const.add (continuousAt_const.mul
        (((ENNReal.continuousAt_toReal w.ne).div_const _).pow n))
    apply tendsto_subtype_rng.mpr
    have e := d.continuousWithinAt (s:=Iic x)
    rw [powTest_value p q a n v h]
    refine e.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds v)] with y hy r
    exact (powTest_value p q a n r ((mem_Iic.mp hy).trans h)).symm
  exact (continuousWithinAt_const (b:=(⊤:U))).congr_of_eventuallyEq
    (by filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy
        simp [powTest,hy.not_ge,(p.trans hy).ne']) (by simp [powTest,h.not_ge,v.ne'])

noncomputable def powersD {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ) : Ddf :=
  ⟨powTest p q a n,powTest_good p q a n⟩

theorem powers_above {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) (a : U) (n : ℕ) {x : ℝ≥0∞}
    (h : c ≤ x) : powersD p q a n x = ⊤ := by
  rcases eq_or_lt_of_le h with rfl|l
  · apply Subtype.ext
    change (powTest p q a n c).val = 1
    rw [powTest_value p q a n p le_rfl,powTestR,div_self (ENNReal.toReal_pos p.ne' q.ne).ne',one_pow]
    ring
  change powTest p q a n x = ⊤
  simp [powTest,l.not_ge,(p.trans l).ne']

theorem powers_high {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) {a : U} (s : a < ⊤)
    (n : ℕ) {x : ℝ≥0∞} (h : 0 < x) : a < powersD p q a n x := by
  rcases le_total c x with l|l
  · rw [powers_above p q a n l];exact s
  change a.val < (powTest p q a n x).val
  rw [powTest_value p q a n h l,powTestR]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (show a.val < 1 from s))
    (pow_pos (div_pos (ENNReal.toReal_pos h.ne' (l.trans_lt q).ne)
      (ENNReal.toReal_pos p.ne' q.ne)) n))

def claim_58 : Prop := ∀ c, ∀ p : 0 < c, ∀ q : c < ⊤, ∀ a n,
    powersD p q a n 0 = ⊥ ∧ (∀ x, c ≤ x → powersD p q a n x = ⊤) ∧
    (∀ x ∈ Ioc 0 c, (powersD p q a n x).val = a.val + (1-a.val)*(x.toReal/c.toReal)^n) ∧
    (a < ⊤ → ∀ x, 0 < x → a < powersD p q a n x)

theorem prove_claim_58 : claim_58 := fun _ p q a n =>
  ⟨(powersD p q a n).zero,fun _ => powers_above p q a n,fun _ l => powTest_value p q a n l.1 l.2,
    fun s _ h => powers_high p q s n h⟩

theorem shelf_cont_at_cut {c : ℝ≥0∞} (p : 0 < c) (q : c < ⊤) {a : U}
    (h : ContinuousAt (shelf q a) c) : a = ⊤ := by
  have : (𝓝[>] c).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,q⟩
  have v : Tendsto (shelf q a) (𝓝[>] c) (𝓝 ⊤) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have l := mem_Ioi.mp hx
    simp [shelf_value,l.not_ge,(p.trans l).ne']
  have k := tendsto_nhds_unique (h.mono_left nhdsWithin_le_nhds) v
  simpa only [shelf_value,ite_eq_right p.ne',ite_eq_left le_rfl] using k

def claim_59 : Prop := ∀ c, ∀ p : 0 < c, ∀ q : c < ⊤, ∀ a,
    WeakTo (powersD p q a) (shelf q a) ∧
      Tendsto (fun n => levy (powersD p q a n) (shelf q a)) atTop (𝓝 0)

theorem prove_claim_59 : claim_59 := by
  intro c p q a
  suffices k : WeakTo (powersD p q a) (shelf q a) from ⟨k,(prove_claim_13 _ _).mp k⟩
  intro x h
  rcases eq_or_lt_of_le (show 0 ≤ x from bot_le) with z|i
  · simp [← z,Ddf.zero]
  rcases lt_trichotomy x c with l|rfl|l
  · have v := ENNReal.toReal_pos p.ne' q.ne
    have r := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg ENNReal.toReal_nonneg v.le)
      ((div_lt_one v).mpr ((ENNReal.toReal_lt_toReal (l.trans q).ne q.ne).mpr l))
    have k : Tendsto (fun n => powTestR c a n x) atTop (𝓝 a.val) := by
      simpa only [powTestR,mul_zero,add_zero] using
        (tendsto_const_nhds (x:=a.val)).add ((tendsto_const_nhds (x:=1-a.val)).mul r)
    rw [shelf_value,ite_eq_right i.ne',ite_eq_left l.le]
    apply tendsto_subtype_rng.mpr
    exact k.congr' (Eventually.of_forall fun n => (powTest_value p q a n i l.le).symm)
  · have v := shelf_cont_at_cut p q h
    simp only [powers_above p q a _ le_rfl,shelf_value,ite_eq_right p.ne',ite_eq_left le_rfl]
    rw [v]
    exact tendsto_const_nhds
  simp only [powers_above p q a _ l.le,shelf_value,ite_eq_right i.ne',ite_eq_right l.not_ge]
  exact tendsto_const_nhds

noncomputable def upperR (R : Op) (a b : U) :=
  ⨅ x, ⨅ (_ : a < x), ⨅ y, ⨅ (_ : b < y), R x y

def claim_60 : Prop := ∀ (R : Op) (L : OpL), Conorm R → Conorm L →
    ∀ c, ∀ p : 0 < c, ∀ q : c < ⊤, ∀ a b, a < ⊤ → b < ⊤ → ∀ n x, c < x →
      (∀ u v, L u v = x → upperR R a b ≤ R (powersD p q a n u) (powersD p q b n v)) ∧
      upperR R a b ≤ tau R L (powersD p q a n) (powersD p q b n) x

theorem prove_claim_60 : claim_60 := by
  intro R L r s c p q a b h k n x l
  refine (fun z => ⟨z,tau_ge.mpr z⟩) ?_
  intro u v e
  by_cases i : u = 0
  · rw [i,show L 0 v = v from s.unit v] at e
    rw [e,powers_above p q b n l.le,r.last];exact le_top
  by_cases j : v = 0
  · rw [j,show L u 0 = u from s.one u] at e
    rw [e,powers_above p q a n l.le,r.top];exact le_top
  exact iInf₂_le_of_le _ (powers_high p q h n (pos_iff_ne_zero.mpr i))
    (iInf₂_le_of_le _ (powers_high p q k n (pos_iff_ne_zero.mpr j)) le_rfl)

def claim_61 : Prop := ∀ (R : Op) (L : OpL), Conorm R → Conorm L → ContL L →
    ∀ c, ∀ p : 0 < c, ∀ q : c < ⊤, ∀ a b, a < ⊤ → b < ⊤ →
    R a b < upperR R a b → ∀ x ∈ Ioo c (L c c),
      let h := fun n => tau R L (powersD p q a n) (powersD p q b n) x
      tau R L (shelf q a) (shelf q b) x < upperR R a b ∧
      upperR R a b ≤ liminf h atTop ∧ (∀ n, upperR R a b ≤ h n) ∧
      ¬ Tendsto h atTop (𝓝 (tau R L (shelf q a) (shelf q b) x))

theorem prove_claim_61 : claim_61 := by
  intro R L r s l c p q a b i j d x k h
  have m : ∀ n, upperR R a b ≤ h n := fun n => (prove_claim_60 R L r s c p q a b i j n x k.1).2
  have e := shelf_middle (R:=R) ⟨r.mono,r.iden⟩ s l q k.1 k.2.le a b
  have g := e.trans_lt d
  exact ⟨g,le_liminf_of_le (h:=Eventually.of_forall m),m,
    fun w => g.not_ge (ge_of_tendsto w (Eventually.of_forall m))⟩

def claim_62 : Prop := ∀ (R : Op) (L : OpL), Conorm R → Conorm L → ContL L →
    ∀ W, Represents W R L → ∀ c, ∀ p : 0 < c, ∀ q : c < ⊤, c < L c c →
    ∀ a b, a < ⊤ → b < ⊤ → R a b < upperR R a b →
    (∀ x ∈ Ioo c (L c c), ContinuousAt (W (shelf q a) (shelf q b)) x) ∧
    ¬ WeakTo (fun n => W (powersD p q a n) (powersD p q b n)) (W (shelf q a) (shelf q b)) ∧
    ¬ Continuous (Function.uncurry W)

theorem prove_claim_62 : claim_62 := by
  intro R L r s l W w c p q m a b i j d
  have v : ∀ x ∈ Ioo c (L c c), ContinuousAt (W (shelf q a) (shelf q b)) x := by
    intro x k
    refine (continuousAt_const (y:=R a b)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds k.1 k.2] with y hy
    exact (w _ _ _).trans (shelf_middle ⟨r.mono,r.iden⟩ s l q hy.1 hy.2.le a b)
  have z : ¬ WeakTo (fun n => W (powersD p q a n) (powersD p q b n))
      (W (shelf q a) (shelf q b)) := by
    intro h
    obtain ⟨x,k,t⟩ := exists_between m
    have u := h x (v x ⟨k,t⟩)
    unfold Represents at w
    simp only [w] at u
    exact (prove_claim_61 R L r s l c p q a b i j d x ⟨k,t⟩).2.2.2 u
  exact ⟨v,z,fun h => z (weak_binary h (prove_claim_59 c p q a).1 (prove_claim_59 c p q b).1)⟩

noncomputable def flat (x y : ℝ≥0∞) := max (max x y) (min (x+y) 4)

theorem flat_below (x y : ℝ≥0∞) : flat x y ≤ x+y :=
  max_le (max_le le_self_add le_add_self) (min_le_left _ _)

theorem flat_comm (x y : ℝ≥0∞) : flat x y = flat y x := by
  rw [flat,flat,max_comm x y,add_comm x y]

theorem flat_expand (x y z : ℝ≥0∞) :
    flat (flat x y) z = max (max (max x y) z) (min (x+y+z) 4) := by
  have e : min (x+y+z) 4 ≤ flat x y + z := by
    refine le_trans ?_ (add_le_add_left (le_max_right _ (min (x+y) 4)) z)
    rw [← min_add_add_right]
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans le_self_add)
  have t : min (x+y) 4 ≤ min (x+y+z) 4 := min_le_min le_self_add le_rfl
  apply le_antisymm
  · exact max_le (max_le (max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right t)) (le_max_of_le_left (le_max_right _ _)))
      (le_max_of_le_right (min_le_min (add_le_add_left (flat_below x y) z) le_rfl))
  exact max_le (le_max_of_le_left (max_le_max (le_max_left _ _) le_rfl))
    (le_max_of_le_right (le_min e (min_le_right _ _)))

theorem flat_laws : Conorm flat := by
  have e : ∀ x, flat x 0 = x := fun x => by
    rw [flat,max_eq_left (show (0:ℝ≥0∞) ≤ x from bot_le),add_zero,max_eq_left (min_le_left _ _)]
  refine ⟨fun _ _ _ _ a b => max_le_max (max_le_max a b)
    (min_le_min (add_le_add a b) le_rfl),fun x => ⟨(flat_comm _ _).trans (e x),e x⟩,flat_comm,
    fun x y z => ?_⟩
  rw [flat_expand,flat_comm x (flat y z),flat_expand]
  rw [max_comm (max y z) x,max_assoc x y z,add_comm (y+z) x,add_assoc]

theorem flat_cont : ContL flat :=
  (continuous_fst.max continuous_snd).max ((continuous_fst.add continuous_snd).min continuous_const)

theorem flat_nd : NoDiv flat := by
  intro x y k
  by_contra! h
  exact (ENNReal.add_ne_top.mpr h) (top_unique (k.ge.trans (flat_below _ _)))

def LS (L : OpL) :=
  ∀ a b x y, a < x → b < y → L a b < L x y

def claim_63 : Prop := ∃ L : OpL, Cl L ∧ Conorm L ∧ ContL L ∧ NoDiv L ∧ ¬ LS L ∧
    ∀ R : Op, Conorm R → Cont R → ContinuousTriangle R L

theorem prove_claim_63 : claim_63 := by
  have h : Cl flat := ⟨fun x => ⟨(x,0),flat_laws.one x⟩,flat_laws.mono,
    fun _ _ _ => flat_cont.continuousAt⟩
  refine ⟨flat,h,flat_laws,flat_cont,flat_nd,fun l => ?_,fun R r c =>
    (prove_claim_16 R flat ⟨r.mono,r.iden⟩ h).mpr ⟨flat_laws,flat_cont,flat_nd,fun _ => ⟨r,c⟩⟩⟩
  have u := l 2 2 3 3 (by norm_num) (by norm_num)
  norm_num [flat,max_def,min_def] at u

noncomputable def rect (a b : U) : E := block (allZ a) b

theorem rect_le {f : E} {a b : U} : rect a b ≤ f ↔ b ≤ f a := by
  constructor
  · intro h
    by_cases p : a = ⊥
    · rw [p,f.first];exact le_top
    have v : Block a b a ≤ f a := h a
    rwa [block_val (bot_lt_iff_ne_bot.mpr p) le_rfl] at v
  intro h x
  change Block a b x ≤ f x
  by_cases p : x = ⊥
  · rw [p,f.first];exact le_top
  rcases le_or_gt x a with l|l
  · rw [block_val (bot_lt_iff_ne_bot.mpr p) l];exact h.trans (f.anti l)
  rw [block_end l];exact bot_le

theorem rect_density (f : E) : IsLUB (range (fun x => rect x (f x))) f := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact rect_le.mpr le_rfl
  exact fun g h x => rect_le.mp (h (mem_range_self (f:=fun x => rect x (f x)) x))

def Bimorphism {X : Type} [CompleteLattice X] (M : U → U → X) :=
  (∀ (A : Set U) b, M (sSup A) b = ⨆ a ∈ A, M a b) ∧
    (∀ a (B : Set U), M a (sSup B) = ⨆ b ∈ B, M a b)

def SupMap {X : Type} [CompleteLattice X] (K : E → X) :=
  ∀ (A : Set E) (f : E), IsLUB A f → K f = ⨆ g ∈ A, K g

noncomputable def adjCut {X : Type} [CompleteLattice X] (M : U → U → X) (z : X) (a : U) :=
  sSup {b | M a b ≤ z}

theorem adj_le {X : Type} [CompleteLattice X] {M : U → U → X} (h : Bimorphism M)
    {z : X} {a b : U} : b ≤ adjCut M z a ↔ M a b ≤ z := by
  refine ⟨fun l => ?_,fun p => le_sSup (show b ∈ {x | M a x ≤ z} from p)⟩
  have k : M a (adjCut M z a) ≤ z := by
    rw [adjCut,h.2]
    exact iSup_le fun _ => iSup_le fun p => p
  have e : sSup ({b,adjCut M z a} : Set U) = adjCut M z a := by
    refine le_antisymm (sSup_le ?_) (le_sSup (by simp))
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    exact hx.elim (fun v => v.le.trans l) Eq.le
  refine le_trans ?_ k
  have w := h.2 a {b,adjCut M z a}
  rw [e] at w
  rw [w]
  exact le_iSup₂_of_le b (by simp) le_rfl

theorem adj_valid {X : Type} [CompleteLattice X] {M : U → U → X} (h : Bimorphism M)
    (z : X) : Valid false (adjCut M z) := by
  apply (prove_claim_17 _).mpr
  intro A
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨a,k,rfl⟩
    apply (adj_le h).mpr
    have w := (adj_le h (a:=sSup A) (z:=z)).mp le_rfl
    rw [h.1] at w
    exact (le_iSup₂_of_le a k le_rfl).trans w
  rw [adj_le h,h.1]
  exact iSup_le fun a => iSup_le fun k => (adj_le h).mp (sInf_le (mem_image_of_mem _ k))

noncomputable def liftM {X : Type} [CompleteLattice X] (M : U → U → X) (f : E) :=
  ⨆ x, M x (f x)

theorem liftM_le {X : Type} [CompleteLattice X] {M : U → U → X} (h : Bimorphism M)
    (f : E) (z : X) : liftM M f ≤ z ↔ f ≤ (⟨adjCut M z,adj_valid h z⟩ : E) :=
  ⟨fun k x => (adj_le h).mpr ((le_iSup (fun x => M x (f x)) x).trans k),
    fun k => iSup_le fun x => (adj_le h).mp (k x)⟩

theorem liftM_sup {X : Type} [CompleteLattice X] {M : U → U → X} (h : Bimorphism M) :
    SupMap (liftM M) := by
  intro A f p
  apply le_antisymm
  · rw [liftM_le h]
    exact p.2 fun g k => (liftM_le h _ _).mp (le_iSup₂_of_le g k le_rfl)
  refine iSup_le fun g => iSup_le fun k => (liftM_le h _ _).mpr ?_
  exact (p.1 k).trans ((liftM_le h _ _).mp le_rfl)

theorem liftM_rect {X : Type} [CompleteLattice X] {M : U → U → X} (h : Bimorphism M)
    (a b : U) : liftM M (rect a b) = M a b := by
  have e (z : X) : liftM M (rect a b) ≤ z ↔ M a b ≤ z :=
    (liftM_le h _ _).trans (rect_le.trans (adj_le h))
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

def claim_64 : Prop := (∀ (A : Set U) (b : U), IsLUB ((fun a => rect a b) '' A) (rect (sSup A) b)) ∧
    (∀ (a : U) (B : Set U), IsLUB (rect a '' B) (rect a (sSup B))) ∧
    ∀ f : E, IsLUB (range (fun x => rect x (f x))) f

theorem prove_claim_64 : claim_64 := by
  refine ⟨fun A b => ⟨?_,?_⟩,fun a B => ⟨?_,?_⟩,rect_density⟩
  · rintro _ ⟨a,p,rfl⟩
    exact rect_le.mpr ((rect_le.mp le_rfl).trans ((rect (sSup A) b).anti (le_sSup p)))
  · intro f p
    rw [rect_le,(prove_claim_17 _).mp f.property]
    apply le_sInf
    rintro _ ⟨a,l,rfl⟩
    exact rect_le.mp (p (mem_image_of_mem (fun u => rect u b) l))
  · rintro _ ⟨b,p,rfl⟩
    exact rect_le.mpr ((le_sSup p).trans (rect_le.mp le_rfl))
  intro f p
  exact rect_le.mpr (sSup_le fun b l => rect_le.mp (p (mem_image_of_mem _ l)))

def claim_65 : Prop := ∀ (X : Type) [CompleteLattice X] (M : U → U → X), Bimorphism M →
    ∃! K : E → X, SupMap K ∧ ∀ a b, K (rect a b) = M a b

theorem prove_claim_65 : claim_65 := by
  intro X _ M h
  refine ⟨liftM M,⟨liftM_sup h,liftM_rect h⟩,fun K k => funext fun f => ?_⟩
  rw [k.1 _ _ (rect_density f)]
  refine le_antisymm (iSup_le fun g => iSup_le fun m => ?_) (iSup_le fun x => ?_)
  · obtain ⟨a,rfl⟩ := m
    rw [k.2]
    exact le_iSup (fun x => M x (f x)) a
  exact le_iSup₂_of_le _ (mem_range_self (f:=fun x => rect x (f x)) x) (k.2 _ _).ge

end Audit.A5460
