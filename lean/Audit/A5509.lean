import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509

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

def Increasing {X : Type} [LE X] (S : X → X → X) : Prop :=
  ∀ ⦃x y z w⦄, x ≤ z → y ≤ w → S x y ≤ S z w

def LC (T : Op) : Prop := ∀ x y, ContinuousWithinAt (fun r => T r y) (Iic x) x

theorem Cont.left {T : Op} (h : Cont T) : LC T := by
  intro x y
  exact (h.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousWithinAt

theorem down {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a < u, x < T a v := by
  have up : ⊥ < u := bot_lt_of_lt (h.trans_le (t.fst _ _))
  have := nhdsLT_neBot_of_exists_lt ⟨_, up⟩
  have hy := (continuousWithinAt_Iio_iff_Iic.mpr (c u v)).tendsto.eventually (eventually_gt_nhds h)
  exact (eventually_mem_nhdsWithin.and hy).exists

theorem down_both {T : Op} (t : Tri T) (c : LC T) {x u v : U} (h : x < T u v) :
    ∃ a b, a < u ∧ b < v ∧ x < T a b := by
  obtain ⟨a, au, xa⟩ := down t c h
  rw [t.comm] at xa
  obtain ⟨b, bv, xb⟩ := down t c xa
  exact ⟨a, b, au, bv, by rwa [t.comm]⟩

theorem lc_sup {T : Op} (t : Tri T) (c : LC T) {ι : Sort*} (p : ι → U) (v : U) :
    T (⨆ i, p i) v = ⨆ i, T (p i) v := by
  refine le_antisymm ?_ (iSup_le fun i => t.mono (le_iSup p i) le_rfl)
  by_contra! h
  obtain ⟨a, ha, xa⟩ := down t c h
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
  exact xa.not_ge (le_iSup_of_le i (t.mono hi.le le_rfl))

theorem lc_sup' {S : Op} (s : Tri S) (c : LC S) {ι : Sort*} (p : ι → U) (y : U) :
    S y (⨆ i, p i) = ⨆ i, S y (p i) := by
  rw [s.comm, lc_sup s c]
  exact iSup_congr fun _ => s.comm _ _

theorem min_tri : Tri (min : Op) := by
  refine ⟨⟨fun x => min_eq_left le_top, min_comm, min_le_min⟩, min_assoc⟩

theorem min_cont : Cont (min : Op) := continuous_fst.min continuous_snd

noncomputable def prodU : Op := fun x y => x * y

theorem prod_tri : Tri prodU := by
  refine ⟨⟨mul_one, mul_comm, ?_⟩, mul_assoc⟩
  intro x y u v h k
  exact mul_le_mul (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)
    y.property.1 u.property.1

theorem prod_cont : Cont prodU := by
  change Continuous (fun p : U × U => p.1 * p.2)
  exact continuous_fst.mul continuous_snd

noncomputable def luka : Op := fun x y => ⟨max 0 (x.val + y.val - 1), le_max_left _ _,
  max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩

theorem luka_val (x y : U) : (luka x y).val = max 0 (x.val + y.val - 1) := rfl

theorem luka_tri : Tri luka := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change max 0 (x.val + 1 - 1) = x.val
    rw [add_sub_cancel_right, max_eq_right x.property.1]
  · intro x y
    apply Subtype.ext
    rw [luka_val, luka_val, add_comm]
  · intro x y u v h k
    change (luka x y).val ≤ (luka u v).val
    rw [luka_val, luka_val]
    exact max_le_max le_rfl (sub_le_sub_right (add_le_add
      (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)) _)
  intro x y z
  apply Subtype.ext
  simp only [luka_val, max_def]
  split_ifs <;> linarith [x.property.2, z.property.2]

theorem luka_cont : Cont luka := by
  unfold Cont Function.uncurry luka
  exact Continuous.subtype_mk (by fun_prop) _

structure Law (T : Op) : Prop extends Tri T where
  lc : LC T

theorem Tri.law {T : Op} (t : Tri T) (c : Cont T) : Law T := ⟨t,c.left⟩

theorem min_law : Law min := min_tri.law min_cont

noncomputable def res (T : Op) (a b : U) := ⨆ x, ⨆ (_ : T a x ≤ b), x

theorem Law.mulres {T : Op} (t : Law T) (x y : U) : T x (res T x y) ≤ y := by
  rw [res,lc_sup' t.toTri t.lc]
  exact iSup_le fun a => by rw [lc_sup' t.toTri t.lc];exact iSup_le fun h => h

theorem Law.gc {T : Op} (t : Law T) {a b c : U} : a ≤ res T b c ↔ T b a ≤ c :=
  ⟨fun h => (t.mono le_rfl h).trans (t.mulres _ _),fun h => le_iSup₂_of_le a h le_rfl⟩

theorem Law.adj {T : Op} (t : Law T) {a b c : U} : a ≤ res T b c ↔ T a b ≤ c := by
  rw [t.gc,t.comm]

theorem Law.rtop {T : Op} (t : Law T) {a b : U} : res T a b = ⊤ ↔ a ≤ b := by
  rw [← top_le_iff,t.gc,t.one]

theorem Law.rt {T : Op} (t : Law T) (a : U) : res T ⊤ a = a := by
  exact le_antisymm (by rw [← t.unit (res T ⊤ a)];exact t.mulres _ _)
    (t.gc.mpr (t.unit _).le)

theorem Law.rs {T : Op} (t : Law T) (a : U) : res T a a = ⊤ := t.rtop.mpr le_rfl

theorem Law.rmono {T : Op} (t : Law T) {a b x y : U} (p : a ≤ b) (q : x ≤ y) :
    res T b x ≤ res T a y := t.gc.mpr ((t.mono p le_rfl).trans ((t.mulres _ _).trans q))

theorem Law.right {T : Op} (t : Law T) (a b : U) : b ≤ res T a b :=
  t.gc.mpr (t.snd _ _)

theorem Law.chain {T : Op} (t : Law T) (a b c : U) :
    T (res T a b) (res T b c) ≤ res T a c := by
  rw [t.gc,← t.assoc]
  exact (t.mono (t.mulres _ _) le_rfl).trans (t.mulres _ _)

theorem Law.cast {T : Op} (t : Law T) (a b c : U) :
    res T (T a b) c = res T a (res T b c) := by
  refine eq_of_forall_le_iff fun x => ?_
  rw [t.gc,t.gc,t.gc,t.comm a b,t.assoc]

theorem Law.switch {T : Op} (t : Law T) (a b c : U) :
    res T a (res T b c) = res T b (res T a c) := by
  rw [← t.cast,← t.cast,t.comm]

theorem Law.rSup {T : Op} (t : Law T) {I : Sort*} (f : I → U) (a : U) :
    res T (⨆ i, f i) a = ⨅ i, res T (f i) a := by
  refine eq_of_forall_le_iff fun x => ?_
  simp only [t.gc,lc_sup t.toTri t.lc,iSup_le_iff,le_iInf_iff]

theorem Law.rInf {T : Op} (t : Law T) {I : Sort*} (f : I → U) (a : U) :
    res T a (⨅ i, f i) = ⨅ i, res T a (f i) := by
  refine eq_of_forall_le_iff fun x => ?_
  simp only [t.gc,le_iInf_iff]

theorem Law.rUSC {T : Op} (t : Law T) : UpperSemicontinuous (Function.uncurry (res T)) := by
  intro p z k
  have v := not_le.mp (mt t.gc.mpr k.not_ge)
  obtain ⟨a,i,j⟩ := down t.toTri t.lc v
  have e := (continuous_fst.tendsto p).eventually (lt_mem_nhds i)
  have f := (continuous_snd.tendsto p).eventually (gt_mem_nhds j)
  filter_upwards [e,f] with q h l
  exact lt_of_not_ge fun m => l.not_ge ((t.mono h.le le_rfl).trans (t.gc.mp m))

def claim_1 : Prop := ∀ T : Op, Law T →
  (∀ x y, x ≤ y ↔ res T x y = ⊤) ∧
  (∀ x y z, T x y ≤ z ↔ x ≤ res T y z) ∧
  (∀ x y z, T (res T x y) (res T y z) ≤ res T x z) ∧
  (∀ y, res T ⊤ y = y) ∧ (∀ x y, T x (res T x y) ≤ y) ∧
  (∀ (I : Type) (x : I → U) y, res T (⨆ i, x i) y = ⨅ i, res T (x i) y) ∧
  (∀ (I : Type) (y : I → U) x, res T x (⨅ i, y i) = ⨅ i, res T x (y i))

theorem prove_claim_1 : claim_1 := fun _ t =>
  ⟨fun _ _ => t.rtop.symm,fun _ _ _ => t.adj.symm,t.chain,t.rt,t.mulres,
   fun _ => t.rSup,fun _ => t.rInf⟩

def claim_2 : Prop := ∀ T : Op, Law T → UpperSemicontinuous (Function.uncurry (res T))

theorem prove_claim_2 : claim_2 := fun _ t => t.rUSC

abbrev RelU (X : Type) := X → X → U

def revR {X : Type} (R : RelU X) : RelU X := fun x y => R y x

structure Enr {X : Type} (T : Op) (R : RelU X) : Prop where
  law : Law T
  self : ∀ x, R x x = ⊤
  comp : ∀ x y z, T (R x y) (R y z) ≤ R x z

def Sep {X : Type} (R : RelU X) := ∀ x y, R x y = ⊤ → R y x = ⊤ → x = y

theorem Enr.rev {X : Type} {T : Op} {R : RelU X} (e : Enr T R) : Enr T (revR R) :=
  ⟨e.law,e.self,fun x y z => (e.law.comm _ _).le.trans (e.comp z y x)⟩

theorem Sep.rev {X : Type} {R : RelU X} (e : Sep R) : Sep (revR R) :=
  fun x y h k => e x y k h

theorem Enr.ant {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {x y : X} (h : R x y = ⊤) (z : X) : R y z ≤ R x z := by
  have k := e.comp x y z
  rwa [h,e.law.unit] at k

theorem Enr.mon {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {x y : X} (h : R x y = ⊤) (z : X) : R z x ≤ R z y := e.rev.ant h z

theorem Enr.trans {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {x y z : X} (h : R x y = ⊤) (k : R y z = ⊤) : R x z = ⊤ :=
  top_unique (k.ge.trans (e.ant h z))

noncomputable def subV {X : Type} (T : Op) (f g : X → U) := ⨅ x, res T (f x) (g x)

theorem sub_ge {X : Type} {T : Op} (t : Law T) {f g : X → U} {a : U} :
    a ≤ subV T f g ↔ ∀ x, T a (f x) ≤ g x := by simp only [subV,le_iInf_iff,t.adj]

theorem sub_top {X : Type} {T : Op} (t : Law T) {f g : X → U} :
    subV T f g = ⊤ ↔ f ≤ g := by
  rw [← top_le_iff,sub_ge t]
  simp only [t.unit]
  rfl

theorem sub_enr {X : Type} {T : Op} (t : Law T) : Enr T (@subV X T) := by
  refine ⟨t,fun _ => (sub_top t).mpr le_rfl,fun f g h => le_iInf fun x => ?_⟩
  exact (t.mono (iInf_le _ x) (iInf_le _ x)).trans (t.chain _ _ _)

theorem res_enr {T : Op} (t : Law T) : Enr T (res T) := ⟨t,t.rs,t.chain⟩

def Wt {X : Type} (T : Op) (R : RelU X) (f : X → U) :=
  ∀ x y, T (f y) (R x y) ≤ f x

def Colim {X : Type} (T : Op) (R : RelU X) (f : X → U) (z : X) :=
  ∀ y, R z y = subV T f (fun x => R x y)

def CoAll {X : Type} (T : Op) (R : RelU X) :=
  ∀ f, Wt T R f → ∃ z, Colim T R f z

def Tns {X : Type} (T : Op) (R : RelU X) (a : U) (x w : X) :=
  ∀ y, R w y = res T a (R x y)

def Tensors {X : Type} (T : Op) (R : RelU X) :=
  ∀ a x, ∃ w, Tns T R a x w

noncomputable def coneV {X : Type} (R : RelU X) (S : Set X) (x : X) :=
  ⨆ y : S, R x y.val

def Conical {X : Type} (T : Op) (R : RelU X) :=
  ∀ S : Set X, ∃ z, Colim T R (coneV R S) z

def JoinR {X : Type} (R : RelU X) (S : Set X) (z : X) :=
  ∀ y, R z y = ⨅ x : S, R x.val y

def Join0 {X : Type} (R : RelU X) (S : Set X) (z : X) :=
  ∀ y, R z y = ⊤ ↔ ∀ x ∈ S, R x y = ⊤

def OrderAll {X : Type} (R : RelU X) := ∀ S : Set X, ∃ z, Join0 R S z

theorem Wt.of_fun {X : Type} {T : Op} {R : RelU X} (e : Enr T R) (y : X) :
    Wt T R (fun x => R x y) :=
  fun x z => (e.law.comm _ _).le.trans (e.comp x z y)

theorem Wt.sup {X I : Type} {T : Op} {R : RelU X} (t : Law T) {f : I → X → U}
    (h : ∀ i, Wt T R (f i)) : Wt T R (fun x => ⨆ i, f i x) := by
  intro x y
  rw [lc_sup t.toTri t.lc]
  exact iSup_le fun i => le_iSup_of_le i (h i x y)

theorem Wt.inf {X I : Type} {T : Op} {R : RelU X} (t : Law T) {f : I → X → U}
    (h : ∀ i, Wt T R (f i)) : Wt T R (fun x => ⨅ i, f i x) :=
  fun x y => le_iInf fun i => (t.mono (iInf_le _ i) le_rfl).trans (h i x y)

theorem Enr.cone {X : Type} {T : Op} {R : RelU X} (e : Enr T R) (S : Set X) :
    Wt T R (coneV R S) := Wt.sup (f:=fun i : S => fun x => R x i.val) e.law
      (fun _ => Wt.of_fun e _)

theorem sub_yoneda {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {f : X → U} (h : Wt T R f) (x : X) : subV T (fun y => R y x) f = f x := by
  refine le_antisymm ((iInf_le _ x).trans ?_) ((sub_ge e.law).mpr fun y => h y x)
  change res T (R x x) (f x) ≤ f x
  rw [e.self,e.law.rt]

theorem cone_sub {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {f : X → U} (h : Wt T R f) (S : Set X) :
    subV T (coneV R S) f = ⨅ x : S, f x.val := by
  unfold subV coneV
  simp only [e.law.rSup]
  rw [iInf_comm]
  exact iInf_congr fun x => sub_yoneda e h x.val

theorem cone_colim {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {S : Set X} {z : X} : Colim T R (coneV R S) z ↔ JoinR R S z := by
  unfold Colim JoinR
  exact forall_congr' fun y => by rw [cone_sub e (Wt.of_fun e y)]

theorem JoinR.base {X : Type} {R : RelU X} {S : Set X} {z : X}
    (j : JoinR R S z) : Join0 R S z := by
  intro y
  rw [j,← top_le_iff,le_iInf_iff]
  simp only [top_le_iff,Subtype.forall]

theorem Join0.up {X : Type} {T : Op} {R : RelU X} {S : Set X} {z : X}
    (j : Join0 R S z) (e : Enr T R) {x : X} (h : x ∈ S) : R x z = ⊤ :=
  (j z).mp (e.self z) x h

theorem Conical.ordinary {X : Type} {T : Op} {R : RelU X} (h : Conical T R)
    (e : Enr T R) : OrderAll R := by
  intro S
  obtain ⟨z,u⟩ := h S
  exact ⟨z,((cone_colim e).mp u).base⟩

theorem Colim.lower {X : Type} {T : Op} {R : RelU X} {f : X → U} {z : X}
    (h : Colim T R f z) (e : Enr T R) (x : X) : f x ≤ R x z :=
  (sub_top e.law).mp ((h z).symm.trans (e.self z)) x

theorem CoAll.conical {X : Type} {T : Op} {R : RelU X} (h : CoAll T R)
    (e : Enr T R) : Conical T R := fun S => h _ (e.cone S)

theorem CoAll.tensor {X : Type} {T : Op} {R : RelU X} (h : CoAll T R)
    (e : Enr T R) : Tensors T R := by
  intro a x
  let f := fun y => T a (R y x)
  have k : Wt T R f := by
    intro u v
    rw [show f v = T a (R v x) from rfl,e.law.assoc,e.law.comm (R v x)]
    exact e.law.mono le_rfl (e.comp _ _ _)
  obtain ⟨z,b⟩ := h f k
  refine ⟨z,fun y => ?_⟩
  rw [b,subV]
  simp only [f,e.law.cast]
  rw [← e.law.rInf]
  exact congrArg (res T a) (sub_yoneda e (Wt.of_fun e y) x)

theorem CoAll.dual {X : Type} {T : Op} {R : RelU X} (h : CoAll T R)
    (e : Enr T R) : CoAll T (revR R) := by
  intro f _
  let g := fun x => ⨅ y, res T (f y) (R x y)
  have k (x y) : T (g x) (f y) ≤ R x y := e.law.adj.mp (iInf_le _ y)
  have w : Wt T R g := by
    intro x y
    refine le_iInf fun z => e.law.adj.mpr ?_
    rw [e.law.comm (g y),e.law.assoc]
    exact (e.law.mono le_rfl (k y z)).trans (e.comp x y z)
  obtain ⟨z,b⟩ := h g w
  refine ⟨z,fun x => le_antisymm ?_ (b.lower e x)⟩
  have m (y : X) : f y ≤ R z y := by
    rw [b,sub_ge e.law]
    exact fun a => (e.law.comm _ _).le.trans (k _ _)
  exact le_iInf fun y => e.law.adj.mpr
    ((e.law.mono le_rfl (m y)).trans (e.comp x z y))

theorem Tensors.with_cones {X : Type} {T : Op} {R : RelU X} (h : Tensors T R)
    (e : Enr T R) (k : Conical T R) : CoAll T R := by
  intro f _
  choose u hu using (fun x => h (f x) x)
  obtain ⟨z,b⟩ := k (range u)
  refine ⟨z,fun y => ?_⟩
  rw [(cone_colim e).mp b]
  refine le_antisymm (le_iInf fun x => (iInf_le _ (⟨u x,mem_range_self x⟩ : range u)).trans ?_)
    (le_iInf fun x => ?_)
  · exact (hu x y).le
  rcases x with ⟨_,x,rfl⟩
  exact (iInf_le _ x).trans (hu x y).ge

theorem Join0.full {X : Type} {T : Op} {R : RelU X} {S : Set X} {z : X}
    (j : Join0 R S z) (e : Enr T R) (h : Tensors T (revR R)) : JoinR R S z := by
  intro y
  refine eq_of_forall_le_iff fun a => ?_
  obtain ⟨w,k⟩ := h a y
  have v (x : X) : a ≤ R x y ↔ R x w = ⊤ := by
    change a ≤ revR R y x ↔ revR R w x = ⊤
    rw [k,e.law.rtop]
  simp only [v,le_iInf_iff,Subtype.forall]
  exact j w

def claim_3 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
  (CoAll T R ↔ CoAll T (revR R)) ∧
  (CoAll T R ↔ Tensors T R ∧ Conical T R) ∧
  (CoAll T R ↔ Tensors T (revR R) ∧ Conical T (revR R)) ∧
  (CoAll T R ↔ OrderAll R ∧ Tensors T R ∧ Tensors T (revR R))

theorem prove_claim_3 : claim_3 := by
  intro X T R e
  have d : CoAll T R ↔ CoAll T (revR R) := ⟨fun h => h.dual e,fun h => h.dual e.rev⟩
  refine ⟨d,⟨fun h => ⟨h.tensor e,h.conical e⟩,fun h => h.1.with_cones e h.2⟩,
    d.trans ⟨fun h => ⟨h.tensor e.rev,h.conical e.rev⟩,fun h => h.1.with_cones e.rev h.2⟩,
    ⟨fun h => ⟨(h.conical e).ordinary e,h.tensor e,(d.mp h).tensor e.rev⟩,?_⟩⟩
  rintro ⟨o,v,k⟩
  apply v.with_cones e
  intro S
  obtain ⟨z,w⟩ := o S
  exact ⟨z,(cone_colim e).mpr (w.full e k)⟩

noncomputable def eventualInf {I : Type} [Preorder I] (f : I → U) :=
  ⨆ i, ⨅ j : Ici i, f j.val

def Fwd {X I : Type} [Preorder I] (R : RelU X) (u : I → X) :=
  eventualInf (fun j => ⨅ k : Ici j, R (u j) (u k.val)) = ⊤

noncomputable def netV {X I : Type} [Preorder I] (R : RelU X) (u : I → X) (x : X) :=
  eventualInf (fun i => R x (u i))

def YLim {X I : Type} [Preorder I] (R : RelU X) (u : I → X) (z : X) :=
  ∀ y, R z y = eventualInf (fun i => R (u i) y)

def ForwardIdeal {X : Type} (R : RelU X) (f : X → U) :=
  ∃ (I : Type) (_ : Preorder I), Nonempty I ∧ IsDirectedOrder I ∧
    ∃ u : I → X, Fwd R u ∧ f = netV R u

def YComplete {X : Type} (R : RelU X) :=
  ∀ (I : Type) [Preorder I] [Nonempty I] [IsDirectedOrder I] (u : I → X),
    Fwd R u → ∃ z, YLim R u z

theorem ForwardIdeal.wt {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (q : ForwardIdeal R f) (e : Enr T R) : Wt T R f := by
  obtain ⟨I,_,_,_,u,_,rfl⟩ := q
  exact Wt.sup (f:=fun i x => ⨅ j : Ici i, R x (u j.val)) e.law
    (fun i => Wt.inf (f:=fun j : Ici i => fun x => R x (u j.val)) e.law
      (fun _ => Wt.of_fun e _))

theorem Fwd.tail {X I : Type} [Preorder I] {R : RelU X} {u : I → X}
    (c : Fwd R u) {a : U} (p : a < ⊤) :
    ∃ i, ∀ j, i ≤ j → ∀ k, j ≤ k → a ≤ R (u j) (u k) := by
  have g : a < eventualInf (fun j => ⨅ k : Ici j, R (u j) (u k.val)) := p.trans_eq c.symm
  obtain ⟨i,k⟩ := lt_iSup_iff.mp g
  exact ⟨i,fun j h v w => k.le.trans
    ((iInf_le _ (⟨j,h⟩ : Ici i)).trans (iInf_le _ (⟨v,w⟩ : Ici j)))⟩

theorem Law.strip {T : Op} (t : Law T) {x y : U} (h : ∀ a < ⊤, T x a ≤ y) : x ≤ y := by
  by_contra! k
  obtain ⟨a,i,j⟩ := down t.toTri t.lc (k.trans_eq (t.unit x).symm)
  exact j.not_ge ((t.comm _ _).le.trans (h a i))

theorem fc_sub {X I : Type} [Preorder I] [IsDirectedOrder I] {T : Op} {R : RelU X}
    (e : Enr T R) {u : I → X} (c : Fwd R u) (y : X) :
    subV T (netV R u) (fun x => R x y) = eventualInf (fun j => R (u j) y) := by
  refine le_antisymm (e.law.strip fun a p => ?_) ((sub_ge e.law).mpr fun x => ?_)
  · obtain ⟨i,h⟩ := c.tail p
    refine le_iSup_of_le i (le_iInf fun j =>
      (e.law.mono le_rfl ?_).trans ((sub_ge e.law).mp le_rfl (u j.val)))
    exact le_iSup_of_le j.val (le_iInf fun k => h j.val j.property k.val k.property)
  unfold eventualInf
  rw [lc_sup e.law.toTri e.law.lc]
  refine iSup_le fun i => ?_
  unfold netV eventualInf
  rw [lc_sup' e.law.toTri e.law.lc]
  refine iSup_le fun j => ?_
  obtain ⟨k,p,q⟩ := exists_ge_ge i j
  rw [e.law.comm]
  exact (e.law.mono (iInf_le _ (⟨k,q⟩ : Ici j)) (iInf_le _ (⟨k,p⟩ : Ici i))).trans
    (e.comp x (u k) y)

def claim_4 : Prop := ∀ (X I : Type) [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (T : Op) (R : RelU X), Enr T R → ∀ u : I → X, Fwd R u →
    Wt T R (netV R u) ∧ ∀ z, YLim R u z ↔ Colim T R (netV R u) z

theorem prove_claim_4 : claim_4 := by
  intro X I _ _ _ T R e u h
  refine ⟨ForwardIdeal.wt ⟨I,inferInstance,inferInstance,inferInstance,u,h,rfl⟩ e,
    fun z => ?_⟩
  unfold YLim Colim
  exact forall_congr' fun y => by rw [fc_sub e h]

abbrev Curve := ℝ → U

def supp (u : Curve) := closure {x | ⊥ < u x}

def ConvMem (u : Curve) := ∀ (x y : ℝ) (a : U),
    min (u x) (u y) ≤ u (a.val*x+(1-a.val)*y)

structure Fuzzy (u : Curve) : Prop where
  norm : ∃ x, u x = ⊤
  conv : ConvMem u
  usc : UpperSemicontinuous u
  compact : IsCompact (supp u)

def FN := {u : Curve // Fuzzy u}

instance : CoeFun FN (fun _ => Curve) := ⟨Subtype.val⟩

noncomputable def faceL (u : Curve) (x : ℝ) := ⨆ y, ⨆ (_ : y ≤ x), u y

noncomputable def faceR (u : Curve) (x : ℝ) := ⨆ y, ⨆ (_ : x ≤ y), u y

def Cover (f g : Curve) := ∀ x, max (f x) (g x) = ⊤

structure Faces (f g : Curve) : Prop where
  left : Monotone f
  right : Antitone g
  uscl : UpperSemicontinuous f
  uscr : UpperSemicontinuous g
  zeroL : ∃ x, f x = ⊥
  zeroR : ∃ x, g x = ⊥
  full : Cover f g

theorem Fuzzy.between {u : Curve} (h : Fuzzy u) {x y z : ℝ} (a : x ≤ y) (b : y ≤ z) :
    min (u x) (u z) ≤ u y := by
  rcases eq_or_lt_of_le (a.trans b) with k|k
  · rw [show y=x from le_antisymm (b.trans k.ge) a]
    exact min_le_left _ _
  have d := sub_pos.mpr k
  let t : U := ⟨(z-y)/(z-x),div_nonneg (sub_nonneg.mpr b) d.le,
    (div_le_one d).mpr (by linarith)⟩
  have v : t.val*x+(1-t.val)*z=y := by
    change (z-y)/(z-x)*x+(1-(z-y)/(z-x))*z=y
    field_simp
    ring
  exact v ▸ h.conv x z t

theorem faceL_mono (u : Curve) : Monotone (faceL u) :=
  fun _ _ h => iSup_le fun y => iSup_le fun k => le_iSup₂_of_le y (k.trans h) le_rfl

theorem faceR_anti (u : Curve) : Antitone (faceR u) :=
  fun _ _ h => iSup_le fun y => iSup_le fun k => le_iSup₂_of_le y (h.trans k) le_rfl

theorem faceL_ge (u : Curve) (x : ℝ) : u x ≤ faceL u x :=
  le_iSup₂_of_le x le_rfl le_rfl

theorem faceR_ge (u : Curve) (x : ℝ) : u x ≤ faceR u x :=
  le_iSup₂_of_le x le_rfl le_rfl

theorem core_left {u : Curve} {c x} (v : u c = ⊤) (h : c ≤ x) : faceL u x = ⊤ :=
  top_unique (le_iSup₂_of_le c h v.ge)

theorem core_right {u : Curve} {c x} (v : u c = ⊤) (h : x ≤ c) : faceR u x = ⊤ :=
  top_unique (le_iSup₂_of_le c h v.ge)

theorem Fuzzy.left {u : Curve} (h : Fuzzy u) {c x} (v : u c = ⊤) (k : x ≤ c) :
    faceL u x = u x := by
  refine le_antisymm (iSup_le fun y => iSup_le fun l => ?_) (faceL_ge _ _)
  simpa only [v,min_eq_left le_top] using h.between l k

theorem Fuzzy.right {u : Curve} (h : Fuzzy u) {c x} (v : u c = ⊤) (k : c ≤ x) :
    faceR u x = u x := by
  refine le_antisymm (iSup_le fun y => iSup_le fun l => ?_) (faceR_ge _ _)
  simpa only [v,min_eq_right le_top] using h.between k l

theorem Fuzzy.split {u : Curve} (h : Fuzzy u) (x : ℝ) :
    u x = min (faceL u x) (faceR u x) := by
  obtain ⟨c,v⟩ := h.norm
  rcases le_total x c with k|k
  · rw [h.left v k,core_right v k,min_eq_left le_top]
  rw [h.right v k,core_left v k,min_eq_right le_top]

theorem Fuzzy.faces {u : Curve} (h : Fuzzy u) : Faces (faceL u) (faceR u) := by
  obtain ⟨c,v⟩ := h.norm
  refine ⟨faceL_mono _,faceR_anti _,?_,?_,?_,?_,?_⟩
  · intro x p k
    have l : x < c := lt_of_not_ge fun w => k.not_ge ((core_left v w).ge.trans' le_top)
    rw [h.left v l.le] at k
    filter_upwards [gt_mem_nhds l,h.usc x p k] with y m n
    rwa [h.left v m.le]
  · intro x p k
    have l : c < x := lt_of_not_ge fun w => k.not_ge ((core_right v w).ge.trans' le_top)
    rw [h.right v l.le] at k
    filter_upwards [lt_mem_nhds l,h.usc x p k] with y m n
    rwa [h.right v m.le]
  · obtain ⟨r,k⟩ := h.compact.bddBelow
    obtain ⟨x,i⟩ := exists_lt r
    exact ⟨x,bot_unique (iSup_le fun y => iSup_le fun l => le_of_not_gt fun p =>
      (lt_of_le_of_lt l i).not_ge (k (subset_closure p)))⟩
  · obtain ⟨r,k⟩ := h.compact.bddAbove
    obtain ⟨x,i⟩ := exists_gt r
    exact ⟨x,bot_unique (iSup_le fun y => iSup_le fun l => le_of_not_gt fun p =>
      (lt_of_lt_of_le i l).not_ge (k (subset_closure p)))⟩
  intro x
  exact max_eq_top.mpr ((le_total c x).imp (core_left v) (core_right v))

theorem Cover.right {f g : Curve} (h : Cover f g) {x} (p : f x < ⊤) : g x = ⊤ :=
  (max_eq_top.mp (h x)).resolve_left p.ne

theorem Cover.left {f g : Curve} (h : Cover f g) {x} (p : g x < ⊤) : f x = ⊤ :=
  (max_eq_top.mp (h x)).resolve_right p.ne

theorem Faces.core {f g : Curve} (h : Faces f g) : ∃ x, f x = ⊤ ∧ g x = ⊤ := by
  obtain ⟨s,p⟩ := h.zeroL
  obtain ⟨r,q⟩ := h.zeroR
  have a := h.full.left (q.trans_lt bot_lt_top)
  have b := h.full.right (p.trans_lt bot_lt_top)
  obtain ⟨x,_,i,j⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (h.uscl.isClosed_preimage ⊤) (h.uscr.isClosed_preimage ⊤)
    (fun y _ => (max_eq_top.mp (h.full y)).imp (fun w => w.ge) (fun w => w.ge))
    ⟨r,mem_univ _,a.ge⟩ ⟨s,mem_univ _,b.ge⟩
  exact ⟨x,top_unique i,top_unique j⟩

theorem Faces.number {f g : Curve} (h : Faces f g) : Fuzzy (fun x => min (f x) (g x)) := by
  obtain ⟨c,i,j⟩ := h.core
  refine ⟨⟨c,by simp [i,j]⟩,?_,h.uscl.inf h.uscr,?_⟩
  · intro x y a
    have p : min x y ≤ a.val*x+(1-a.val)*y := by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) a.property.1,
        mul_le_mul_of_nonneg_left (min_le_right x y) (sub_nonneg.mpr a.property.2)]
    have q : a.val*x+(1-a.val)*y ≤ max x y := by
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left x y) a.property.1,
        mul_le_mul_of_nonneg_left (le_max_right x y) (sub_nonneg.mpr a.property.2)]
    refine le_min (le_trans ?_ (h.left p)) (le_trans ?_ (h.right q))
    · rcases le_total x y with l|l
      · rw [min_eq_left l];exact min_le_of_left_le (min_le_left _ _)
      rw [min_eq_right l];exact min_le_of_right_le (min_le_left _ _)
    rcases le_total x y with l|l
    · rw [max_eq_right l];exact min_le_of_right_le (min_le_right _ _)
    rw [max_eq_left l];exact min_le_of_left_le (min_le_right _ _)
  obtain ⟨r,a⟩ := h.zeroL
  obtain ⟨s,b⟩ := h.zeroR
  refine (isCompact_Icc (a:=r) (b:=s)).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x k => ?_) isClosed_Icc)
  change ⊥ < min (f x) (g x) at k
  obtain ⟨p,q⟩ := lt_min_iff.mp k
  exact ⟨le_of_not_gt fun l => p.not_ge ((h.left l.le).trans_eq a),
    le_of_not_gt fun l => q.not_ge ((h.right l.le).trans_eq b)⟩

theorem Faces.back {f g : Curve} (h : Faces f g) :
    faceL (fun x => min (f x) (g x)) = f ∧ faceR (fun x => min (f x) (g x)) = g := by
  obtain ⟨c,a,b⟩ := h.core
  let u := fun x => min (f x) (g x)
  have k : u c = ⊤ := by simp [u,a,b]
  constructor
  · funext x
    rcases le_total x c with e|e
    · rw [h.number.left k e,min_eq_left ((le_top.trans b.ge).trans (h.right e))]
    exact (core_left k e).trans (top_unique (a.ge.trans (h.left e))).symm
  funext x
  rcases le_total c x with e|e
  · rw [h.number.right k e,min_eq_right ((le_top.trans a.ge).trans (h.left e))]
  exact (core_right k e).trans (top_unique (b.ge.trans (h.right e))).symm

theorem Fuzzy.inj {u v : Curve} (h : Fuzzy u) (k : Fuzzy v)
    (a : faceL u = faceL v) (b : faceR u = faceR v) : u = v := by
  funext x
  rw [h.split x,k.split x,a,b]

def claim_5 : Prop := (∀ u, Fuzzy u → Faces (faceL u) (faceR u)) ∧
  ∀ f g, Faces f g → ∃! u, Fuzzy u ∧ faceL u = f ∧ faceR u = g

theorem prove_claim_5 : claim_5 := by
  refine ⟨fun _ h => h.faces,fun f g h =>
    ⟨_,⟨h.number,h.back⟩,fun u k => ?_⟩⟩
  exact k.1.inj h.number (k.2.1.trans h.back.1.symm) (k.2.2.trans h.back.2.symm)

def Disc (u : Curve) := {x | ¬ ContinuousAt u x}

theorem Fuzzy.disc {u : Curve} (h : Fuzzy u) : (Disc u).Countable := by
  have k := (h.faces.left.countable_not_continuousAt).union
    h.faces.right.countable_not_continuousAt
  refine k.mono fun x p => ?_
  by_contra q
  have a : ContinuousAt (faceL u) x := by_contra fun i => q (Or.inl i)
  have b : ContinuousAt (faceR u) x := by_contra fun i => q (Or.inr i)
  exact p ((show u = fun y => min (faceL u y) (faceR u y) from funext h.split) ▸ a.min b)

theorem Fuzzy.face_cont {u : Curve} (h : Fuzzy u) {x : ℝ} (k : ContinuousAt u x) :
    ContinuousAt (faceL u) x ∧ ContinuousAt (faceR u) x := by
  obtain ⟨c,v⟩ := h.norm
  have max_cont (f : Curve) (e : f x = ⊤) (i : u x = ⊤) (m : u ≤ f) :
      ContinuousAt f x := by
    change Tendsto f _ _
    rw [e]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds m (fun _ => le_top)
    exact i ▸ k.tendsto
  rcases lt_trichotomy x c with p|p|p
  · refine ⟨k.congr ?_,(continuousAt_const (y:=⊤)).congr ?_⟩
    · filter_upwards [gt_mem_nhds p] with y q
      exact (h.left v q.le).symm
    filter_upwards [gt_mem_nhds p] with y q
    exact (core_right v q.le).symm
  · subst x
    exact ⟨max_cont _ (core_left v le_rfl) v (faceL_ge _),
      max_cont _ (core_right v le_rfl) v (faceR_ge _)⟩
  refine ⟨(continuousAt_const (y:=⊤)).congr ?_,k.congr ?_⟩
  · filter_upwards [lt_mem_nhds p] with y q
    exact (core_left v q.le).symm
  filter_upwards [lt_mem_nhds p] with y q
  exact (h.right v q.le).symm

noncomputable def orderV (T : Op) (u v : Curve) :=
  ⨅ x, min (res T (faceL v x) (faceL u x)) (res T (faceR u x) (faceR v x))

noncomputable def Pnum (T : Op) (u v : FN) := orderV T u v

theorem formV (T : Op) (u v : Curve) :
    orderV T u v = min (subV T (faceL v) (faceL u)) (subV T (faceR u) (faceR v)) := by
  refine eq_of_forall_le_iff fun a => ?_
  simp only [orderV,subV,le_iInf_iff,le_min_iff,forall_and]

theorem subV_pair {X Y Z : Type} {T : Op} (t : Law T)
    {R : RelU Y} {S : RelU Z} (r : Enr T R) (s : Enr T S) (a : X → Y) (b : X → Z) :
    Enr T (fun x y => min (R (a x) (a y)) (S (b x) (b y))) := by
  refine ⟨t,fun x => by rw [r.self,s.self,min_self],fun x y z => ?_⟩
  exact le_min ((t.mono (min_le_left _ _) (min_le_left _ _)).trans (r.comp _ _ _))
    ((t.mono (min_le_right _ _) (min_le_right _ _)).trans (s.comp _ _ _))

theorem Pnum_enr {T : Op} (t : Law T) : Enr T (Pnum T) := by
  have k : Pnum T = fun u v : FN => min (revR (subV T) (faceL u) (faceL v))
      (subV T (faceR u) (faceR v)) := funext fun _ => funext fun _ => formV _ _ _
  rw [k]
  exact subV_pair t (sub_enr t).rev (sub_enr t) _ _

theorem orderV_top {T : Op} (t : Law T) {u v : Curve} :
    orderV T u v = ⊤ ↔ faceL v ≤ faceL u ∧ faceR u ≤ faceR v := by
  rw [formV,min_eq_top,sub_top t,sub_top t]

theorem Pnum_sep {T : Op} (t : Law T) : Sep (Pnum T) := by
  intro u v p q
  obtain ⟨a,b⟩ := (orderV_top t).mp p
  obtain ⟨c,d⟩ := (orderV_top t).mp q
  exact Subtype.ext (u.property.inj v.property (le_antisymm c a) (le_antisymm b d))

def Segment := {p : U × U // p.1 < p.2}

theorem avoid (p : Segment) (u : U) :
    ∃ q : Segment, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧ u ∉ Icc q.val.1 q.val.2 := by
  obtain ⟨a,h,k⟩ := exists_between p.property
  rcases lt_or_ge u a with ua|au
  · exact ⟨⟨(a,p.val.2),k⟩,h.le,le_rfl,fun q => ua.not_ge q.1⟩
  obtain ⟨b,l,m⟩ := exists_between h
  exact ⟨⟨(p.val.1,b),l⟩,le_rfl,m.le.trans k.le,fun q => (m.trans_le au).not_ge q.2⟩

theorem unit_uncount : ¬ Countable U := by
  intro h
  obtain ⟨u,hu⟩ := exists_surjective_nat U
  choose f hf using avoid
  let p : ℕ → Segment := Nat.rec ⟨(⊥,⊤),bot_lt_top⟩ (fun n q => f q (u n))
  have left : Monotone (fun n => (p n).val.1) :=
    monotone_nat_of_le_succ fun n => (hf (p n) (u n)).1
  have right : Antitone (fun n => (p n).val.2) :=
    antitone_nat_of_succ_le fun n => (hf (p n) (u n)).2.1
  let x := ⨆ n, (p n).val.1
  have mem : ∀ i, x ∈ Icc (p i).val.1 (p i).val.2 := by
    intro i
    refine ⟨le_iSup (fun n => (p n).val.1) i, iSup_le fun j => ?_⟩
    rcases le_total i j with k|k
    · exact (p j).property.le.trans (right k)
    · exact (left k).trans (p i).property.le
  obtain ⟨n,hn⟩ := hu x
  have e : u n ∉ Icc (p (n+1)).val.1 (p (n+1)).val.2 := (hf _ _).2.2
  exact e (hn.symm ▸ mem (n+1))

theorem escape {D : Set ℝ} (h : D.Countable) {a b : ℝ} (p : a < b) :
    ∃ x ∈ Ioo a b, x ∉ D := by
  obtain ⟨s,i,j⟩ := exists_between p
  obtain ⟨r,k,w⟩ := exists_between j
  let f (x : U) := s+(r-s)*x.val
  have m (x : U) : f x ∈ Ioo a b :=
    ⟨i.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr k.le) x.property.1)),
      (show f x ≤ r by
        unfold f;linarith [mul_le_of_le_one_right (sub_nonneg.mpr k.le) x.property.2]).trans_lt w⟩
  by_contra! g
  let u : U → D := fun x => ⟨f x,g _ (m x)⟩
  have inj : Function.Injective u := by
    intro x y e
    have v : f x = f y := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr k).ne' (add_left_cancel v))
  have := h.to_subtype
  exact unit_uncount inj.countable

theorem ordered_check {D : Set ℝ} (d : D.Countable) {f g : Curve}
    (m : Monotone f ∨ Antitone f) (c : UpperSemicontinuous g) (k : ∀ y ∉ D, f y ≤ g y) :
    f ≤ g := by
  intro x
  by_contra! p
  obtain ⟨a,b,⟨i,j⟩,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp (c x _ p)
  rcases m with m|m
  · obtain ⟨y,⟨u,v⟩,h⟩ := escape d j
    exact (show g y < f x from r ⟨i.trans u,v⟩).not_ge ((m u.le).trans (k _ h))
  obtain ⟨y,⟨u,v⟩,h⟩ := escape d i
  exact (show g y < f x from r ⟨u,v.trans j⟩).not_ge ((m v.le).trans (k _ h))

noncomputable def skipV (T : Op) (u v : Curve) (D : Set ℝ) :=
  ⨅ x : ↥(Dᶜ), min (res T (faceL v x.val) (faceL u x.val))
    (res T (faceR u x.val) (faceR v x.val))

theorem skip_eq {T : Op} (t : Law T) {u v : Curve} (a : Fuzzy u) (b : Fuzzy v)
    {D : Set ℝ} (d : D.Countable) : skipV T u v D = orderV T u v := by
  refine le_antisymm ?_ (le_iInf fun x => iInf_le _ x.val)
  let q := skipV T u v D
  have i (x) (k : x ∉ D) :
      q ≤ min (res T (faceL v x) (faceL u x)) (res T (faceR u x) (faceR v x)) :=
    iInf_le _ (⟨x,k⟩ : ↥(Dᶜ))
  rw [formV]
  refine le_min ((sub_ge t).mpr ?_) ((sub_ge t).mpr ?_)
  · exact ordered_check d (f:=fun x => T q (faceL v x))
      (Or.inl fun _ _ p => t.mono le_rfl (faceL_mono v p)) a.faces.uscl
      (fun x k => t.adj.mp ((i x k).trans (min_le_left _ _)))
  exact ordered_check d (f:=fun x => T q (faceR u x))
    (Or.inr fun _ _ p => t.mono le_rfl (faceR_anti u p)) b.faces.uscr
    (fun x k => t.adj.mp ((i x k).trans (min_le_right _ _)))

abbrev Radius := {r : ℝ // 0 < r}

theorem radius_lt (M : Radius) : -M.val < M.val := neg_lt_self M.property

noncomputable def reflect (g : Curve) : Curve := fun x => g (-x)

theorem reflect_twice (g : Curve) : reflect (reflect g) = g := by
  funext x;simp [reflect]

def TailR (M : Radius) (g : Curve) :=
  (∀ x, x ≤ -M.val → g x = ⊤) ∧ ∀ x, M.val < x → g x = ⊥

structure Wing (M : Radius) where
  val : Curve
  anti : Antitone val
  usc : UpperSemicontinuous val
  tail : TailR M val

instance {M : Radius} : CoeFun (Wing M) (fun _ => Curve) := ⟨Wing.val⟩

theorem Wing.ext {M : Radius} {f g : Wing M} (e : f.val = g.val) : f = g := by
  cases f;cases g;congr

instance {M : Radius} : PartialOrder (Wing M) :=
  PartialOrder.lift Wing.val (fun _ _ => Wing.ext)

theorem Wing.hi {M : Radius} (g : Wing M) {x} (h : x ≤ -M.val) : g x = ⊤ :=
  g.tail.1 _ h

theorem Wing.lo {M : Radius} (g : Wing M) {x} (h : M.val < x) : g x = ⊥ :=
  g.tail.2 _ h

theorem Wing.monoL {M : Radius} (g : Wing M) : Monotone (reflect g) :=
  fun _ _ p => g.anti (neg_le_neg p)

theorem Wing.uscL {M : Radius} (g : Wing M) : UpperSemicontinuous (reflect g) :=
  g.usc.comp continuous_neg

noncomputable def regular (g : Curve) (x : ℝ) := ⨅ y, ⨅ (_ : y < x), g y

theorem le_reg {g : Curve} (m : Antitone g) : g ≤ regular g :=
  fun _ => le_iInf fun _ => le_iInf fun k => m k.le

theorem reg_lt {g : Curve} {x y : ℝ} (p : y < x) : regular g x ≤ g y :=
  iInf₂_le y p

theorem reg_usc (g : Curve) : UpperSemicontinuous (regular g) := by
  intro x a k
  obtain ⟨y,l⟩ := iInf_lt_iff.mp k
  obtain ⟨h,i⟩ := iInf_lt_iff.mp l
  filter_upwards [lt_mem_nhds h] with z p
  exact (reg_lt p).trans_lt i

theorem reg_anti (g : Curve) : Antitone (regular g) :=
  fun _ _ p => le_iInf fun _ => le_iInf fun k => reg_lt (k.trans_le p)

theorem reg_fixed {g : Curve} (m : Antitone g) (c : UpperSemicontinuous g) : regular g = g := by
  refine le_antisymm (fun x => le_of_forall_gt_imp_ge_of_dense fun a p => ?_) (le_reg m)
  obtain ⟨l,r,⟨i,j⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (c x a p)
  obtain ⟨y,u,v⟩ := exists_between i
  exact (reg_lt v).trans (le_of_lt (show g y < a from k ⟨u,v.trans j⟩))

theorem reg_limit {g : Curve} (m : Antitone g) (x : ℝ) :
    Tendsto g (𝓝[<] x) (𝓝 (regular g x)) := by
  refine tendsto_order.mpr ⟨fun a h => ?_,fun b h => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y p
    exact h.trans_le (reg_lt (mem_Iio.mp p))
  obtain ⟨y,k⟩ := iInf_lt_iff.mp h
  obtain ⟨l,w⟩ := iInf_lt_iff.mp k
  filter_upwards [Ioo_mem_nhdsLT l] with z i
  exact (m i.1.le).trans_lt w

theorem reg_tail {M : Radius} {g : Curve} (h : TailR M g) : TailR M (regular g) := by
  constructor
  · intro x p
    exact top_unique (le_iInf fun y => le_iInf fun k => (h.1 _ (k.le.trans p)).ge)
  intro x p
  obtain ⟨y,i,j⟩ := exists_between p
  exact bot_unique ((reg_lt j).trans_eq (h.2 _ i))

noncomputable def sealedWing {M : Radius} {g : Curve} (h : TailR M g) : Wing M :=
  ⟨regular g,reg_anti g,reg_usc g,reg_tail h⟩

theorem Cont.inf_nonempty {T : Op} (c : Cont T) (t : Tri T) {I : Type} [Nonempty I]
    (a : U) (f : I → U) : T a (⨅ i, f i) = ⨅ i, T a (f i) := by
  refine le_antisymm (le_iInf fun i => t.mono le_rfl (iInf_le _ i)) ?_
  rcases eq_or_lt_of_le (le_top : (⨅ i, f i) ≤ ⊤) with e|e
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact iInf_le_of_le i (t.mono le_rfl (le_top.trans e.ge))
  have := nhdsGT_neBot_of_exists_gt ⟨_,e⟩
  have m : Continuous (T a) := c.comp (continuous_const.prodMk continuous_id)
  apply ge_of_tendsto ((m.tendsto _).mono_left (nhdsWithin_le_nhds (s:=Ioi (⨅ i, f i))))
  filter_upwards [self_mem_nhdsWithin] with y k
  obtain ⟨i,p⟩ := iInf_lt_iff.mp (mem_Ioi.mp k)
  exact iInf_le_of_le i (t.mono le_rfl p.le)

theorem seal_sub {T : Op} (t : Law T) (c : Cont T)
    {f g : Curve} (m : Antitone f) (v : UpperSemicontinuous g) :
    subV T (regular f) g = subV T f g := by
  refine le_antisymm (le_iInf fun x =>
    (iInf_le _ x).trans (t.rmono (le_reg m x) le_rfl)) ((sub_ge t).mpr fun x => ?_)
  let a := subV T f g
  have k : ∀ y, T a (f y) ≤ g y := (sub_ge t).mp le_rfl
  refine le_of_forall_gt_imp_ge_of_dense fun z p => ?_
  obtain ⟨l,r,⟨i,j⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v x z p)
  have u : Continuous (T a) := c.comp (continuous_const.prodMk continuous_id)
  apply le_of_tendsto ((u.tendsto _).comp (reg_limit m x))
  filter_upwards [Ioo_mem_nhdsLT i] with y q
  exact (k _).trans (le_of_lt (show g y < z from w ⟨q.1,q.2.trans j⟩))

noncomputable def subBox (M : Radius) (T : Op) (f g : Curve) :=
  ⨅ x : Icc (-M.val) M.val, res T (f x.val) (g x.val)

theorem tail_sub {M : Radius} {T : Op} (t : Law T)
    {f g : Curve} (p : TailR M f) (q : TailR M g) : subBox M T f g = subV T f g := by
  refine le_antisymm (le_iInf fun x => ?_) (le_iInf fun x => iInf_le _ x.val)
  rcases le_or_gt (-M.val) x with h|h
  · rcases le_or_gt x M.val with k|k
    · exact iInf_le _ (⟨x,h,k⟩ : Icc _ _)
    rw [p.2 _ k,q.2 _ k,t.rs];exact le_top
  rw [p.1 _ h.le,q.1 _ h.le,t.rs];exact le_top

theorem rev_box_check {M : Radius} {T : Op} {f g : Curve} :
    subBox M T (reflect f) (reflect g) = subBox M T f g := by
  have aux (a b : Curve) : subBox M T (reflect a) (reflect b) ≤ subBox M T a b := by
    refine le_iInf fun x => ?_
    let y : Icc (-M.val) M.val := ⟨-x.val,neg_le_neg x.property.2,neg_le.mp x.property.1⟩
    refine iInf_le_of_le y ?_
    simp [reflect,y]
  exact le_antisymm (aux f g) (by simpa only [reflect_twice] using aux (reflect f) (reflect g))

noncomputable def ledge (r : ℝ) (p : U) (x : ℝ) := if x ≤ r then p else ⊥

theorem ledge_anti (r : ℝ) (p : U) : Antitone (ledge r p) := by
  intro x y h
  unfold ledge
  split
  · rename_i i
    rw [ite_eq_left (h.trans i)]
  exact bot_le

theorem ledge_usc (r : ℝ) (p : U) : UpperSemicontinuous (ledge r p) := by
  intro x a h
  rcases le_or_gt x r with k|k
  · rw [ledge,ite_eq_left k] at h
    filter_upwards with y
    exact (show ledge r p y ≤ p by unfold ledge;split;exact le_rfl;exact bot_le).trans_lt h
  filter_upwards [lt_mem_nhds k] with y q
  rw [ledge,ite_eq_right q.not_ge];exact bot_le.trans_lt h

noncomputable def peg (M : Radius) (r : ℝ) (p : U) : Wing M := by
  let g := fun x => max (ledge (-M.val) ⊤ x) (ledge (min r M.val) p x)
  refine ⟨g,fun _ _ h => max_le_max (ledge_anti _ _ h) (ledge_anti _ _ h),
    (ledge_usc _ _).sup (ledge_usc _ _),?_,?_⟩
  · intro x k
    simp [g,ledge,k]
  intro x k
  simp [g,ledge,((radius_lt M).trans k).not_ge,k.not_ge]

theorem peg_val {M : Radius} {r x : ℝ} (p : U) (h : -M.val < x) :
    peg M r p x = if x ≤ min r M.val then p else ⊥ := by
  change max (ledge (-M.val) ⊤ x) (ledge (min r M.val) p x) = _
  simp [ledge,h.not_ge]

theorem peg_le {M : Radius} {r : ℝ} (h : r ≤ M.val) {p : U} {g : Wing M} :
    peg M r p ≤ g ↔ p ≤ g r := by
  constructor
  · intro k
    rcases le_or_gt r (-M.val) with j|j
    · rw [g.hi j];exact le_top
    have z : peg M r p r ≤ g r := k r
    rwa [peg_val _ j,min_eq_left h,ite_eq_left le_rfl] at z
  intro k x
  change peg M r p x ≤ g x
  rcases le_or_gt x (-M.val) with i|i
  · rw [g.hi i];exact le_top
  rw [peg_val _ i,min_eq_left h]
  split
  · exact k.trans (g.anti ‹x ≤ r›)
  exact bot_le

theorem peg_support {M : Radius} {x r : ℝ} {p : U} (i : r < x) (j : -M.val < x) :
    peg M r p x = ⊥ := by
  rw [peg_val _ j,ite_eq_right ((min_le_left r M.val).trans_lt i).not_ge]

noncomputable def lowest (M : Radius) := peg M (-M.val) ⊥
noncomputable def highest (M : Radius) := peg M M.val ⊤

theorem lowest_le {M : Radius} (f : Wing M) : lowest M ≤ f :=
  (peg_le (radius_lt M).le).mpr bot_le

theorem highest_at {M : Radius} {x : ℝ} (k : x ≤ M.val) : highest M x = ⊤ := by
  rcases le_or_gt x (-M.val) with i|i
  · exact (highest M).hi i
  unfold highest
  rw [peg_val _ i,min_self,ite_eq_left k]

theorem le_highest {M : Radius} (f : Wing M) : f ≤ highest M := by
  intro x
  change f x ≤ highest M x
  rcases le_or_gt x M.val with h|h
  · rw [highest_at h];exact le_top
  rw [f.lo h];exact bot_le

noncomputable def wInf {I : Type} {M : Radius} (f : I → Wing M) : Wing M := by
  refine ⟨fun x => min (highest M x) (⨅ i, f i x),
    fun _ _ h => min_le_min ((highest M).anti h) (iInf_mono fun i => (f i).anti h),
    (highest M).usc.inf (upperSemicontinuous_iInf (fun i => (f i).usc)),?_,?_⟩
  · intro x p
    exact min_eq_top.mpr ⟨(highest M).hi p,top_unique (le_iInf fun i => ((f i).hi p).ge)⟩
  intro x p
  exact bot_unique ((min_le_left _ _).trans_eq ((highest M).lo p))

noncomputable def wRaw {I : Type} {M : Radius} (f : I → Wing M) (x : ℝ) :=
  max (lowest M x) (⨆ i, f i x)

theorem wRaw_anti {I : Type} {M : Radius} (f : I → Wing M) : Antitone (wRaw f) :=
  fun _ _ k => max_le_max ((lowest M).anti k) (iSup_mono fun i => (f i).anti k)

theorem wRaw_tail {I : Type} {M : Radius} (f : I → Wing M) : TailR M (wRaw f) := by
  refine ⟨fun x p => max_eq_top.mpr (Or.inl ((lowest M).hi p)),fun x p => ?_⟩
  exact bot_unique (max_le ((lowest M).lo p).le (iSup_le fun i => ((f i).lo p).le))

noncomputable def wSup {I : Type} {M : Radius} (f : I → Wing M) : Wing M :=
  sealedWing (wRaw_tail f)

theorem wRaw_le {I : Type} {M : Radius} (f : I → Wing M) (x : ℝ) :
    wRaw f x ≤ wSup f x := le_reg (wRaw_anti f) x

theorem wSup_cut {I : Type} {M : Radius} (f : I → Wing M) {x y : ℝ} (p : y < x) :
    wSup f x ≤ wRaw f y := reg_lt p

theorem wSup_of {I : Type} {M : Radius} (f : I → Wing M) (i : I) : f i ≤ wSup f :=
  fun x => ((le_iSup (fun j => f j x) i).trans (le_max_right _ _)).trans (wRaw_le f x)

theorem wSup_le {I : Type} {M : Radius} {f : I → Wing M} {g : Wing M}
    (k : ∀ i, f i ≤ g) : wSup f ≤ g := by
  intro x
  change regular (wRaw f) x ≤ g x
  conv_rhs => rw [← reg_fixed g.anti g.usc]
  exact iInf_mono fun y => iInf_mono fun _ =>
    max_le (lowest_le g y) (iSup_le fun i => k i y)

theorem wInf_of {I : Type} {M : Radius} (f : I → Wing M) (i : I) : wInf f ≤ f i :=
  fun _ => (min_le_right _ _).trans (iInf_le _ i)

theorem le_wInf {I : Type} {M : Radius} {f : I → Wing M} {g : Wing M}
    (k : ∀ i, g ≤ f i) : g ≤ wInf f :=
  fun x => le_min (le_highest g x) (le_iInf fun i => k i x)

theorem wRaw_eq {I : Type} [Nonempty I] {M : Radius} (f : I → Wing M) (x : ℝ) :
    wRaw f x = ⨆ i, f i x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact max_eq_right ((lowest_le (f i) x).trans (le_iSup (fun j => f j x) i))

theorem wInf_eq {I : Type} [Nonempty I] {M : Radius} (f : I → Wing M) (x : ℝ) :
    wInf f x = ⨅ i, f i x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact min_eq_right ((iInf_le _ i).trans (le_highest (f i) x))

noncomputable def WR {M : Radius} (T : Op) (f g : Wing M) := subV T f g

theorem WR_enr {M : Radius} {T : Op} (t : Law T) : Enr T (@WR M T) :=
  ⟨t,fun _ => (sub_enr t).self _,fun _ _ _ => (sub_enr t).comp _ _ _⟩

theorem WR_top {M : Radius} {T : Op} (t : Law T) {f g : Wing M} :
    WR T f g = ⊤ ↔ f ≤ g := sub_top t

theorem WR_sep {M : Radius} {T : Op} (t : Law T) : Sep (@WR M T) :=
  fun _ _ a b => le_antisymm ((WR_top t).mp a) ((WR_top t).mp b)

theorem WR_sup {M : Radius} {I : Type} {T : Op} (t : Law T) (c : Cont T)
    (f : I → Wing M) (g : Wing M) :
    WR T (wSup f) g = ⨅ i, WR T (f i) g := by
  refine le_antisymm (le_iInf fun i => (WR_enr t).ant ((WR_top t).mpr (wSup_of f i)) g) ?_
  change _ ≤ subV T (regular (wRaw f)) g
  rw [seal_sub t c (wRaw_anti f) g.usc,sub_ge t]
  intro x
  let a := ⨅ i, WR T (f i) g
  unfold wRaw
  rw [(show T a (max (lowest M x) (⨆ i, f i x)) =
      max (T a (lowest M x)) (T a (⨆ i, f i x)) from
      (show Monotone (T a) from fun _ _ h => t.mono le_rfl h).map_max),
    lc_sup' t.toTri t.lc]
  refine max_le ((t.snd _ _).trans (lowest_le g x)) (iSup_le fun i => ?_)
  exact (sub_ge t).mp (show a ≤ subV T (f i) g from iInf_le _ i) x

theorem WR_inf {M : Radius} {I : Type} {T : Op} (t : Law T)
    (f : I → Wing M) (g : Wing M) :
    WR T g (wInf f) = ⨅ i, WR T g (f i) := by
  refine le_antisymm (le_iInf fun i => (WR_enr t).mon ((WR_top t).mpr (wInf_of f i)) g) ?_
  refine (sub_ge t).mpr fun x => le_min ((t.snd _ _).trans (le_highest g x))
    (le_iInf fun i => ?_)
  exact (sub_ge t).mp (show (⨅ j, WR T g (f j)) ≤ subV T g (f i) from iInf_le _ i) x

theorem cones_form {X : Type} {R : RelU X} {T : Op} (e : Enr T R)
    (j : ∀ (I : Type) (f : I → X), ∃ z, ∀ y, R z y = ⨅ i, R (f i) y) :
    Conical T R := by
  intro S
  obtain ⟨z,k⟩ := j S Subtype.val
  exact ⟨z,(cone_colim e).mpr k⟩

theorem WR_cone {M : Radius} {T : Op} (t : Law T) (c : Cont T) : Conical T (@WR M T) :=
  cones_form (WR_enr t) fun _ f => ⟨_,WR_sup t c f⟩

theorem WR_cocone {M : Radius} {T : Op} (t : Law T) : Conical T (revR (@WR M T)) :=
  cones_form (WR_enr t).rev fun _ f => ⟨_,WR_inf t f⟩

structure BN (M : Radius) where
  l : Wing M
  r : Wing M
  cover : Cover (reflect l) r

theorem BN.ext {M : Radius} {u v : BN M} (h : u.l = v.l) (k : u.r = v.r) : u = v := by
  cases u;cases v;congr

theorem BN.full {M : Radius} (u : BN M) (x : ℝ) : u.l (-x) = ⊤ ∨ u.r x = ⊤ :=
  max_eq_top.mp (u.cover x)

def flipB {M : Radius} (u : BN M) : BN M :=
  ⟨u.r,u.l,fun x => max_eq_top.mpr ((u.full (-x)).symm.imp_right (by simp))⟩

theorem flip_flip {M : Radius} (u : BN M) : flipB (flipB u) = u := rfl

noncomputable def BN.val {M : Radius} (u : BN M) := fun x : ℝ => min (u.l (-x)) (u.r x)

theorem BN.faces {M : Radius} (u : BN M) : Faces (reflect u.l) u.r :=
  ⟨u.l.monoL,u.r.anti,u.l.uscL,u.r.usc,
    ⟨-(M.val+1),by unfold reflect;rw [neg_neg];exact u.l.lo (by linarith)⟩,
    ⟨M.val+1,u.r.lo (by linarith)⟩,u.cover⟩

theorem BN.number {M : Radius} (u : BN M) : Fuzzy u.val := u.faces.number

theorem BN.left {M : Radius} (u : BN M) : faceL u.val = reflect u.l := u.faces.back.1

theorem BN.right {M : Radius} (u : BN M) : faceR u.val = u.r.val := u.faces.back.2

theorem BN.bounded {M : Radius} (u : BN M) : supp u.val ⊆ Icc (-M.val) M.val := by
  apply closure_minimal _ isClosed_Icc
  intro x p
  change ⊥ < min (u.l (-x)) (u.r x) at p
  obtain ⟨a,b⟩ := lt_min_iff.mp p
  exact ⟨le_of_not_gt fun h => a.ne' (u.l.lo (lt_neg.mp h)),
    le_of_not_gt fun h => b.ne' (u.r.lo h)⟩

theorem BN.unique {M : Radius} : Function.Injective (@BN.val M) := by
  intro u v h
  refine BN.ext (Wing.ext ?_) (Wing.ext ?_)
  · have k : reflect u.l = reflect v.l := by rw [← u.left,← v.left,h]
    simpa only [reflect_twice] using congrArg reflect k
  rw [← u.right,← v.right,h]

theorem FN_bounded {M : Radius} {u : Curve} (h : Fuzzy u)
    (k : supp u ⊆ Icc (-M.val) M.val) : ∃ v : BN M, v.val = u := by
  obtain ⟨a,b⟩ := h.norm
  have p := k (subset_closure (show a ∈ {x | ⊥ < u x} from bot_lt_top.trans_eq b.symm))
  let l := reflect (faceL u)
  have m : Antitone l := fun _ _ i => h.faces.left (neg_le_neg i)
  have e : TailR M l := by
    refine ⟨fun x i => core_left b (p.2.trans (le_neg.mp i)),fun x i => ?_⟩
    refine bot_unique (iSup_le fun y => iSup_le fun v => le_of_not_gt fun j => ?_)
    exact (neg_lt_neg i).not_ge ((k (subset_closure j)).1.trans v)
  have f : TailR M (faceR u) := by
    refine ⟨fun x i => core_right b (i.trans p.1),fun x i => ?_⟩
    refine bot_unique (iSup_le fun y => iSup_le fun v => le_of_not_gt fun j => ?_)
    exact i.not_ge (v.trans (k (subset_closure j)).2)
  let x : Wing M := ⟨l,m,h.faces.uscl.comp continuous_neg,e⟩
  let y : Wing M := ⟨faceR u,h.faces.right,h.faces.uscr,f⟩
  have eq : reflect x = faceL u := reflect_twice (faceL u)
  let v : BN M := ⟨x,y,by rw [eq];exact h.faces.full⟩
  refine ⟨v,?_⟩
  funext z
  change min (reflect x z) (faceR u z) = u z
  rw [eq]
  exact (h.split _).symm

noncomputable def PB {M : Radius} (T : Op) (u v : BN M) :=
  min (WR T v.l u.l) (WR T u.r v.r)

theorem reflect_sub (T : Op) (f g : Curve) : subV T (reflect f) (reflect g) = subV T f g := by
  have k (a b : Curve) : subV T (reflect a) (reflect b) ≤ subV T a b :=
    le_iInf fun x => iInf_le_of_le (-x) (by simp [reflect])
  exact le_antisymm (k f g) (by simpa only [reflect_twice] using k (reflect f) (reflect g))

theorem PB_form {M : Radius} (T : Op) (u v : BN M) : PB T u v = orderV T u.val v.val := by
  rw [formV,v.left,u.left,u.right,v.right,reflect_sub];rfl

theorem PB_flip {M : Radius} (T : Op) (u v : BN M) :
    PB T (flipB u) (flipB v) = PB T v u := min_comm _ _

theorem PB_enr {M : Radius} {T : Op} (t : Law T) : Enr T (@PB M T) :=
  subV_pair t (WR_enr t).rev (WR_enr t) BN.l BN.r

theorem PB_top {M : Radius} {T : Op} (t : Law T) {u v : BN M} :
    PB T u v = ⊤ ↔ v.l ≤ u.l ∧ u.r ≤ v.r := by
  rw [PB,min_eq_top,WR_top t,WR_top t]

theorem PB_sep {M : Radius} {T : Op} (t : Law T) : Sep (@PB M T) := by
  intro u v p q
  obtain ⟨a,b⟩ := (PB_top t).mp p
  obtain ⟨i,j⟩ := (PB_top t).mp q
  exact BN.ext (le_antisymm i a) (le_antisymm b j)

noncomputable def bSup {M : Radius} {I : Type} (f : I → BN M) : BN M := by
  refine ⟨wInf (fun i => (f i).l),wSup (fun i => (f i).r),fun x => max_eq_top.mpr ?_⟩
  rcases le_or_gt x (-M.val) with k|k
  · exact Or.inr ((wSup _).hi k)
  by_cases h : ∀ i, (f i).l (-x) = ⊤
  · exact Or.inl (min_eq_top.mpr ⟨highest_at (neg_le.mp k.le),
      top_unique (le_iInf fun i => (h i).ge)⟩)
  push Not at h
  obtain ⟨i,j⟩ := h
  exact Or.inr (top_unique ((( (f i).full x).resolve_left j).ge.trans (wSup_of _ i x)))

noncomputable def bInf {M : Radius} {I : Type} (f : I → BN M) : BN M :=
  flipB (bSup (fun i => flipB (f i)))

theorem inf_min_eq {I : Type} (f g : I → U) :
    min (⨅ i, f i) (⨅ i, g i) = ⨅ i, min (f i) (g i) := by
  refine eq_of_forall_le_iff fun a => ?_
  simp only [le_iInf_iff,le_min_iff,forall_and]

theorem PB_sup {M : Radius} {I : Type} {T : Op} (t : Law T) (c : Cont T)
    (f : I → BN M) (g : BN M) :
    PB T (bSup f) g = ⨅ i, PB T (f i) g := by
  change min (WR T g.l (wInf (fun i => (f i).l)))
    (WR T (wSup (fun i => (f i).r)) g.r) = _
  rw [WR_inf t,WR_sup t c,inf_min_eq]
  rfl

theorem PB_inf {M : Radius} {I : Type} {T : Op} (t : Law T) (c : Cont T)
    (f : I → BN M) (g : BN M) :
    PB T g (bInf f) = ⨅ i, PB T g (f i) := by
  have h := PB_sup t c (fun i => flipB (f i)) (flipB g)
  simp only [PB_flip] at h
  rw [bInf,← PB_flip T _ g,flip_flip]
  exact h

theorem PB_co {M : Radius} {T : Op} (t : Law T) (c : Cont T) : Conical T (@PB M T) :=
  cones_form (PB_enr t) fun _ f => ⟨_,PB_sup t c f⟩

theorem PB_cone {M : Radius} {T : Op} (t : Law T) (c : Cont T) :
    Conical T (revR (@PB M T)) :=
  cones_form (PB_enr t).rev fun _ f => ⟨_,PB_inf t c f⟩

theorem Join0.equiv {X : Type} {R : RelU X} {T : Op} (e : Enr T R)
    {S : Set X} {a b : X} (h : Join0 R S a) (k : Join0 R S b) :
    R a b = ⊤ ∧ R b a = ⊤ :=
  ⟨(h _).mpr ((k _).mp (e.self _)),(k _).mpr ((h _).mp (e.self _))⟩

theorem Join0.unique {X : Type} {R : RelU X} {T : Op} (e : Enr T R) (s : Sep R)
    {S : Set X} {a b : X} (h : Join0 R S a) (k : Join0 R S b) : a = b :=
  s _ _ (Join0.equiv e h k).1 (Join0.equiv e h k).2

theorem PB_join {I : Type} {M : Radius} {T : Op} (t : Law T) (f : I → BN M) :
    Join0 (PB T) (range f) (bSup f) := by
  intro y
  rw [PB_top t]
  constructor
  · rintro ⟨a,b⟩ _ ⟨i,rfl⟩
    exact (PB_top t).mpr ⟨a.trans (wInf_of _ i),(wSup_of _ i).trans b⟩
  intro h
  exact ⟨le_wInf fun i => ((PB_top t).mp (h _ (mem_range_self i))).1,
    wSup_le fun i => ((PB_top t).mp (h _ (mem_range_self i))).2⟩

theorem PB_meet {I : Type} {M : Radius} {T : Op} (t : Law T) (f : I → BN M) :
    Join0 (revR (PB T)) (range f) (bInf f) := by
  intro y
  change PB T y (bInf f) = ⊤ ↔ ∀ x ∈ range f, PB T y x = ⊤
  rw [PB_top t]
  constructor
  · rintro ⟨a,b⟩ _ ⟨i,rfl⟩
    exact (PB_top t).mpr ⟨(wSup_of (fun i => (f i).l) i).trans a,
      b.trans (wInf_of (fun i => (f i).r) i)⟩
  intro h
  exact ⟨wSup_le fun i => ((PB_top t).mp (h _ (mem_range_self i))).1,
    le_wInf fun i => ((PB_top t).mp (h _ (mem_range_self i))).2⟩

theorem wSup_continuous_point {I : Type} [Nonempty I] {M : Radius} (f : I → Wing M)
    {x : ℝ} (h : ContinuousAt (wSup f) x) : wSup f x = ⨆ i, f i x := by
  rw [← wRaw_eq]
  refine le_antisymm ?_ (wRaw_le f x)
  apply le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s:=Ioi x)))
  filter_upwards [self_mem_nhdsWithin] with y p
  exact wSup_cut f (mem_Ioi.mp p)

theorem wSup_lim {I : Type} [Nonempty I] {M : Radius} (f : I → Wing M) (x : ℝ) :
    Tendsto (fun y => ⨆ i, f i y) (𝓝[<] x) (𝓝 (wSup f x)) := by
  have k := reg_limit (wRaw_anti f) x
  exact k.congr (wRaw_eq f)

def BranchEq {I : Type} {M : Radius} (f : I → BN M) (s m : BN M) :=
  (Disc s.val).Countable ∧ (Disc m.val).Countable ∧
  ∀ x ∈ Icc (-M.val) M.val,
    s.l (-x) = ⨅ i, (f i).l (-x) ∧ m.r x = ⨅ i, (f i).r x ∧
    (ContinuousAt s.val x → s.r x = ⨆ i, (f i).r x) ∧
    (¬ ContinuousAt s.val x → Tendsto (fun y => ⨆ i, (f i).r y) (𝓝[<] x) (𝓝 (s.r x))) ∧
    (ContinuousAt m.val x → m.l (-x) = ⨆ i, (f i).l (-x)) ∧
    (¬ ContinuousAt m.val x →
      Tendsto (fun y => ⨆ i, (f i).l (-y)) (𝓝[>] x) (𝓝 (m.l (-x))))

theorem b_formula {I : Type} [Nonempty I] {M : Radius} (f : I → BN M) :
    BranchEq f (bSup f) (bInf f) := by
  refine ⟨(bSup f).number.disc,(bInf f).number.disc,fun x _ =>
    ⟨wInf_eq (fun i => (f i).l) _,wInf_eq (fun i => (f i).r) _,fun c => ?_,
      fun _ => wSup_lim (fun i => (f i).r) x,fun c => ?_,fun _ => ?_⟩⟩
  · have k := ((bSup f).number.face_cont c).2
    rw [BN.right] at k
    exact wSup_continuous_point (fun i => (f i).r) k
  · have k := ((bInf f).number.face_cont c).1
    rw [BN.left] at k
    have v : ContinuousAt (reflect (reflect (bInf f).l)) (-x) := by
      have m : ContinuousAt (reflect (bInf f).l) (- -x) := by rwa [neg_neg]
      exact m.comp continuous_neg.continuousAt
    rw [reflect_twice] at v
    exact wSup_continuous_point (fun i => (f i).l) v
  have u : Tendsto (fun y : ℝ => -y) (𝓝[>] x) (𝓝[<] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y p
    exact neg_lt_neg (mem_Ioi.mp p)
  exact (wSup_lim (fun i => (f i).l) (-x)).comp u

theorem join_family {X I : Type} {R : RelU X} {z : X} {f : I → X} :
    JoinR R (range f) z ↔ ∀ y, R z y = ⨅ i, R (f i) y := by
  have k (y) : (⨅ x : range f, R x.val y) = ⨅ i, R (f i) y :=
    le_antisymm (le_iInf fun i => iInf_le _ (⟨f i,mem_range_self i⟩ : range f))
      (le_iInf fun x => by rcases x with ⟨_,i,rfl⟩;exact iInf_le _ i)
  unfold JoinR
  simp only [k]

theorem cone_family {X I : Type} (R : RelU X) (f : I → X) (x : X) :
    coneV R (range f) x = ⨆ i, R x (f i) :=
  le_antisymm (iSup_le fun y => by rcases y with ⟨_,i,rfl⟩;exact le_iSup (fun i => R x (f i)) i)
    (iSup_le fun i => le_iSup_of_le (⟨f i,mem_range_self i⟩ : range f) le_rfl)

theorem Conical.family {X I : Type} {T : Op} {R : RelU X}
    (h : Conical T R) (e : Enr T R) (f : I → X) :
    ∃ z, ∀ y, R z y = ⨅ i, R (f i) y := by
  obtain ⟨z,k⟩ := h (range f)
  exact ⟨z,join_family.mp ((cone_colim e).mp k)⟩

def DirectedR {X : Type} (R : RelU X) (S : Set X) :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, R x z = ⊤ ∧ R y z = ⊤

def LowerR {X : Type} (R : RelU X) (S : Set X) :=
  ∀ x y, R x y = ⊤ → y ∈ S → x ∈ S

def IdealR {X : Type} (R : RelU X) (S : Set X) := DirectedR R S ∧ LowerR R S

def OneSet {X : Type} (f : X → U) := {x | f x = ⊤}

theorem cone_mem {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {S : Set X} {x : X} (p : x ∈ S) : coneV R S x = ⊤ :=
  top_unique (le_iSup_of_le (⟨x,p⟩ : S) (e.self x).ge)

theorem cone_iff {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {S : Set X} {f : X → U} (h : Wt T R f) :
    coneV R S ≤ f ↔ S ⊆ OneSet f := by
  refine ⟨fun p x k => top_unique ((cone_mem e k).ge.trans (p x)),fun p x => ?_⟩
  refine iSup_le fun y => ?_
  have i := h x y.val
  rwa [show f y.val = ⊤ from p y.property,e.law.unit] at i

theorem cone_directed {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {S : Set X} (h : DirectedR R S) : ForwardIdeal R (coneV R S) := by
  let ord : Preorder S := {
    le := fun x y => R x.val y.val = ⊤
    le_refl := fun x => e.self x.val
    le_trans := fun _ _ _ => e.trans }
  have ne : Nonempty S := h.1.to_subtype
  have dir : IsDirectedOrder S := by
    constructor
    intro x y
    obtain ⟨z,k,a,b⟩ := h.2 _ x.property _ y.property
    exact ⟨⟨z,k⟩,a,b⟩
  let u : S → X := Subtype.val
  refine ⟨S,ord,ne,dir,u,?_,?_⟩
  · obtain ⟨i⟩ := ne
    exact top_unique (le_iSup_of_le i (le_iInf fun j => le_iInf fun k =>
      (show R (u j.val) (u k.val) = ⊤ from k.property).ge))
  funext x
  exact le_antisymm (iSup_le fun i => le_iSup_of_le i
    (le_iInf fun j => e.mon j.property x))
    (iSup_le fun i => le_iSup_of_le i (iInf_le_of_le (⟨i,e.self i.val⟩ : Ici i) le_rfl))

theorem ForwardIdeal.rep {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (q : ForwardIdeal R f) (e : Enr T R) (b : Conical T (revR R)) :
    ∃ S, DirectedR R S ∧ f = coneV R S := by
  obtain ⟨I,_,ne,dir,u,_,rfl⟩ := q
  choose m k using fun i : I => b.family e.rev (fun j : Ici i => u j.val)
  have w (i : I) (x : X) : R x (m i) = ⨅ j : Ici i, R x (u j.val) := k _ _
  have l (i j : I) (p : i ≤ j) : R (m i) (m j) = ⊤ := by
    refine top_unique ?_
    rw [w]
    have v := e.self (m i)
    rw [w i] at v
    exact le_iInf fun a => v.ge.trans (iInf_le _ (⟨a.val,p.trans a.property⟩ : Ici i))
  refine ⟨range m,⟨range_nonempty _,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,r,s⟩ := exists_ge_ge i j
    exact ⟨m k,mem_range_self k,l _ _ r,l _ _ s⟩
  funext x
  rw [cone_family]
  exact iSup_congr fun i => (w i x).symm

theorem both_yoneda {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) : YComplete R := by
  intro I _ _ _ u h
  have f : ForwardIdeal R (netV R u) :=
    ⟨I,inferInstance,inferInstance,inferInstance,u,h,rfl⟩
  obtain ⟨S,_,k⟩ := f.rep e m
  obtain ⟨z,v⟩ := j S
  exact ⟨z,((prove_claim_4 _ _ _ _ e _ h).2 z).mpr (by rwa [k])⟩

noncomputable def bBot (M : Radius) : BN M :=
  ⟨highest M,lowest M,fun x => max_eq_top.mpr (by
    rcases le_or_gt x (-M.val) with h|h
    · exact Or.inr ((lowest _).hi h)
    exact Or.inl (highest_at (neg_le.mp h.le)))⟩

noncomputable def bTop (M : Radius) := flipB (bBot M)

theorem PB_bot {M : Radius} {T : Op} (t : Law T) (u : BN M) : PB T (bBot M) u = ⊤ :=
  (PB_top t).mpr ⟨le_highest _,lowest_le _⟩

theorem PB_top_obj {M : Radius} {T : Op} (t : Law T) (u : BN M) : PB T u (bTop M) = ⊤ :=
  (PB_top t).mpr ⟨lowest_le _,le_highest _⟩

noncomputable def dotF (a : ℝ) : FN := by
  let f : Curve := reflect (ledge (-a) ⊤)
  let g := ledge a ⊤
  have h : Faces f g := by
    refine ⟨fun _ _ p => ledge_anti _ _ (neg_le_neg p),ledge_anti _ _,
      (ledge_usc _ _).comp continuous_neg,ledge_usc _ _,
      ⟨a-1,?_⟩,⟨a+1,?_⟩,fun x => ?_⟩
    · simp [f,reflect,ledge]
    · simp [g,ledge]
    rcases le_total x a with p|p
    · simp [g,ledge,p]
    simp [f,reflect,ledge,p]
  exact ⟨_,h.number⟩

theorem dot_eq (a x : ℝ) : dotF a x = if x = a then ⊤ else ⊥ := by
  change min (ledge (-a) ⊤ (-x)) (ledge a ⊤ x) = _
  unfold ledge
  rcases lt_trichotomy x a with h|h|h
  · simp [h.le,h.ne,h.not_ge]
  · simp [h]
  simp [h.le,h.ne',h.not_ge]

theorem dotCore (x : ℝ) : dotF x x = ⊤ := by rw [dot_eq,ite_eq_left rfl]

theorem no_min {T : Op} (t : Law T) (u : FN) : ¬ ∀ v, Pnum T u v = ⊤ := by
  intro h
  obtain ⟨x,k⟩ := u.property.faces.zeroL
  have q := ((orderV_top t).mp (h (dotF x))).1 x
  rw [core_left (dotCore x) le_rfl,k] at q
  exact top_ne_bot (le_antisymm q bot_le)

theorem no_max {T : Op} (t : Law T) (u : FN) : ¬ ∀ v, Pnum T v u = ⊤ := by
  intro h
  obtain ⟨x,k⟩ := u.property.faces.zeroR
  have q := ((orderV_top t).mp (h (dotF x))).2 x
  rw [core_right (dotCore x) le_rfl,k] at q
  exact top_ne_bot (le_antisymm q bot_le)

def FinCone {X : Type} (T : Op) (R : RelU X) :=
  ∀ S : Set X, S.Finite → ∃ z, Colim T R (coneV R S) z

theorem noFinCone {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (h : ∀ x, ¬ ∀ y, R x y = ⊤) : ¬ FinCone T R := by
  intro g
  obtain ⟨z,k⟩ := g ∅ finite_empty
  exact h z fun y => (((cone_colim e).mp k).base y).mpr fun _ h => h.elim

theorem noTns {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (x : X) (h : ∀ a, ¬ ∀ b, R a b = ⊤) : ¬ Tensors T R := by
  intro g
  obtain ⟨z,k⟩ := g ⊥ x
  exact h z fun y => (k y).trans (e.law.rtop.mpr bot_le)

noncomputable def upB (M : Radius) (p : U) : BN M :=
  ⟨peg M M.val p,highest M,fun x => max_eq_top.mpr (by
    rcases le_or_gt x M.val with k|k
    · exact Or.inr (highest_at k)
    exact Or.inl ((peg _ _ _).hi (neg_le_neg k.le)))⟩

noncomputable def lowB (M : Radius) (p : U) := flipB (upB M p)

theorem peg_zero (M : Radius) (p : U) : peg M M.val p 0 = p := by
  rw [peg_val _ (neg_lt_zero.mpr M.property),min_self,ite_eq_left M.property.le]

theorem WR_min_check {M : Radius} {T : Op} (t : Law T) (p : U) :
    WR T (highest M) (peg M M.val p) = p := by
  refine le_antisymm ((iInf_le _ 0).trans ?_) ((sub_ge t).mpr fun x => ?_)
  · change res T (highest M 0) (peg M M.val p 0) ≤ p
    rw [highest_at M.property.le,peg_zero,t.rt]
  rcases le_or_gt x (-M.val) with k|k
  · rw [Wing.hi (peg M M.val p) k];exact le_top
  rcases le_or_gt x M.val with a|a
  · rw [peg_val _ k,min_self,ite_eq_left a];exact t.fst _ _
  rw [Wing.lo (highest M) a,t.zero'];exact bot_le

theorem PB_mid {M : Radius} {T : Op} (t : Law T) (p : U) :
    PB T (upB M p) (lowB M p) = p := by
  change min (WR T (highest M) (peg M M.val p)) (WR T (highest M) (peg M M.val p)) = _
  rw [WR_min_check t,min_self]

theorem tns_bound {M : Radius} {T : Op} (t : Law T) {r p : U} (k : p < r)
    {w : BN M} (h : Tns T (PB T) r (upB M p) w) : res T r p = p := by
  have v : r ≤ PB T (upB M p) w := t.rtop.mp ((h w).symm.trans ((PB_enr t).self w))
  have left : T r (w.l 0) ≤ (upB M p).l 0 :=
    (sub_ge t).mp (v.trans (min_le_left _ _)) 0
  have j : w.l 0 ≠ ⊤ := by
    intro e
    change T r (w.l 0) ≤ peg M M.val p 0 at left
    rw [e,t.one,peg_zero] at left
    exact k.not_ge left
  have b : w.r 0 = ⊤ := (w.full 0).resolve_left (by rwa [neg_zero])
  refine le_antisymm ?_ (t.right _ _)
  have c : PB T w (lowB M p) ≤ res T (w.r 0) (peg M M.val p 0) :=
    (min_le_right _ _).trans (iInf_le _ 0)
  rwa [h,PB_mid t,b,peg_zero,t.rt] at c

theorem flip_tensor {M : Radius} {T : Op} (h : Tensors T (revR (@PB M T))) :
    Tensors T (@PB M T) := by
  intro r u
  obtain ⟨w,k⟩ := h r (flipB u)
  refine ⟨flipB w,fun y => ?_⟩
  have a : PB T (flipB y) w = res T r (PB T (flipB y) (flipB u)) := k _
  rw [PB_flip] at a
  rw [← PB_flip T y (flipB w),flip_flip];exact a

theorem tensor_min {M : Radius} {T : Op} (t : Law T) (h : Tensors T (@PB M T)) :
    T = min := by
  have d (x : U) : x ≤ T x x := by
    refine le_of_forall_lt_imp_le_of_dense fun p k => le_of_not_gt fun l => ?_
    obtain ⟨w,v⟩ := h x (upB M p)
    exact k.not_ge ((t.gc.mpr l.le).trans_eq (tns_bound t k v))
  funext a b
  exact le_antisymm (le_min (t.fst _ _) (t.snd _ _))
    ((d _).trans (t.mono (min_le_left _ _) (min_le_right _ _)))

def DivisibleZero (T : Op) :=
  ∃ r : U, ⊥ < r ∧ r < ⊤ ∧ ⊥ < res T r ⊥

theorem min_res {x y : U} : res min x y = if x ≤ y then ⊤ else y := by
  split
  · exact min_law.rtop.mpr ‹x ≤ y›
  exact le_antisymm ((min_le_iff.mp (min_law.mulres x y)).resolve_left ‹¬ x ≤ y›)
    (min_law.right _ _)

def Prior {M : Radius} (f : Wing M) (r : U) (x : ℝ) :=
  ∀ y, y < x → f (-y) < r

noncomputable def raiseL {M : Radius} (f : Wing M) {r : U} (p : ⊥ < r) : Wing M := by
  refine ⟨fun x => res min r (f x),fun _ _ h => min_law.rmono le_rfl (f.anti h),
    ?_,?_,?_⟩
  · intro x a h
    change res min r (f x) < a at h
    rw [min_res] at h
    split at h
    · exact (not_top_lt h).elim
    rename_i k
    filter_upwards [f.usc x r (lt_of_not_ge k),f.usc x a h] with y m n
    change res min r (f y) < a
    rw [min_res,ite_eq_right m.not_ge];exact n
  · intro x h
    change res min r (f x) = ⊤
    rw [f.hi h];exact min_law.rtop.mpr le_top
  intro x k
  change res min r (f x) = ⊥
  rw [f.lo k,min_res,ite_eq_right p.not_ge]

theorem Prior.imp {M : Radius} {f : Wing M} {r : U} {x y} (p : Prior f r x)
    (h : y ≤ x) : Prior f r y := fun z k => p z (k.trans_le h)

theorem Prior.before {M : Radius} (f : Wing M) {r : U} (p : ⊥ < r) {x}
    (k : x ≤ -M.val) : Prior f r x := by
  intro y a
  rw [f.lo (lt_neg.mp (a.trans_le k))]
  exact p

theorem Prior.right {M : Radius} {u : BN M} {r : U} {x} (p : Prior u.l r x) :
    u.r x = ⊤ := by
  rw [← reg_fixed u.r.anti u.r.usc]
  exact top_unique (le_iInf fun y => le_iInf fun k =>
    ((u.full y).resolve_left ((p y k).trans_le le_top).ne).ge)

noncomputable def raiseR {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) : Wing M := by
  classical
  let f (x : ℝ) := if Prior u.l r x then ⊤ else min r (u.r x)
  refine ⟨f,?_,?_,fun x k => ite_eq_left (Prior.before u.l p k),fun x k => ?_⟩
  · intro x y h
    unfold f
    split
    · rename_i i;rw [ite_eq_left (i.imp h)]
    split
    · exact le_top
    exact min_le_min le_rfl (u.r.anti h)
  · intro x a h
    unfold f at h
    have k : ¬ Prior u.l r x := fun i => by rw [ite_eq_left i] at h;exact not_top_lt h
    rw [ite_eq_right k] at h
    unfold Prior at k
    push Not at k
    obtain ⟨y,i,j⟩ := k
    have d : UpperSemicontinuous (fun z => min r (u.r z)) :=
      upperSemicontinuous_const.inf u.r.usc
    filter_upwards [lt_mem_nhds i,d x a h] with z v w
    change f z < a
    unfold f
    rw [ite_eq_right (show ¬ Prior u.l r z from fun q => (q y v).not_ge j)]
    exact w
  have n : ¬ Prior u.l r x := fun q => not_top_lt (by
    simpa only [u.l.hi le_rfl] using q M.val k)
  unfold f
  rw [ite_eq_right n,u.r.lo k,min_eq_right bot_le]

noncomputable def lowered {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) : BN M := by
  refine ⟨raiseL u.l p,raiseR u p,fun x => max_eq_top.mpr ?_⟩
  by_cases k : r ≤ u.l (-x)
  · exact Or.inl (min_law.rtop.mpr k)
  have q : Prior u.l r x := fun y h =>
    (u.l.anti (neg_le_neg h.le)).trans_lt (lt_of_not_ge k)
  classical
  right
  change (if Prior u.l r x then (⊤:U) else min r (u.r x)) = ⊤
  rw [ite_eq_left q]

theorem lowered_l {M : Radius} {u : BN M} {r : U} (p : ⊥ < r) (x) :
    (lowered u p).l x = res min r (u.l x) := rfl

theorem lowered_r {M : Radius} {u : BN M} {r : U} (p : ⊥ < r) (x) :
    (lowered u p).r x = @ite U (Prior u.l r x) (Classical.propDecidable _) ⊤ (min r (u.r x)) := rfl

theorem PB_ge {M : Radius} {T : Op} (t : Law T) {u v : BN M} {a : U} :
    a ≤ PB T u v ↔ (∀ x, T a (v.l x) ≤ u.l x) ∧ (∀ x, T a (u.r x) ≤ v.r x) := by
  rw [PB,le_min_iff,WR,WR,sub_ge t,sub_ge t]

theorem lowered_tensor {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) :
    Tns min (PB min) r u (lowered u p) := by
  intro v
  refine eq_of_forall_le_iff fun a => ?_
  rw [PB_ge min_law,min_law.gc,PB_ge min_law]
  constructor
  · rintro ⟨l,k⟩
    constructor
    · intro x
      have i := l x
      rw [lowered_l,min_law.gc,← min_assoc] at i
      exact i
    intro x
    have e := k x
    rw [lowered_r] at e
    rw [min_comm r a,min_assoc]
    refine (min_le_min le_rfl ?_).trans e
    split
    · exact le_top
    exact le_rfl
  rintro ⟨l,k⟩
  constructor
  · intro x
    rw [lowered_l,min_law.gc,← min_assoc]
    exact l x
  intro x
  rw [lowered_r]
  by_cases i : Prior u.l r x
  · have e : u.r x = ⊤ := Prior.right i
    rw [ite_eq_left i]
    rcases le_total a r with b|b
    · have q := k x
      rw [min_eq_right b,e] at q;exact q
    have w : Prior v.l r x := by
      intro y j
      have z := l (-y)
      rw [min_eq_left b] at z
      exact lt_of_not_ge fun m => (i y j).not_ge ((min_eq_left m).ge.trans z)
    rw [show v.r x = ⊤ from Prior.right w];exact le_top
  rw [ite_eq_right i,← min_assoc,min_comm a r]
  exact k x

theorem min_tensor (M : Radius) : Tensors min (@PB M min) := by
  intro r u
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ r) with p|p
  · subst r
    exact ⟨bBot M,fun y => (PB_bot min_law _).trans (min_law.rtop.mpr bot_le).symm⟩
  exact ⟨_,lowered_tensor u p⟩

theorem min_cotensor (M : Radius) : Tensors min (revR (@PB M min)) := by
  intro r u
  obtain ⟨v,k⟩ := min_tensor M r (flipB u)
  refine ⟨flipB v,fun y => ?_⟩
  change PB min y (flipB v) = res min r (PB min y u)
  have q := k (flipB y)
  rw [PB_flip] at q
  rw [← PB_flip min (flipB v) y,flip_flip];exact q

def claim_6 : Prop := ∀ (M : Radius) (T : Op), Law T →
  ∀ (I : Type) (f : I → BN M) (s m : BN M),
    Colim T (PB T) (coneV (PB T) (range f)) s →
    Colim T (revR (PB T)) (coneV (revR (PB T)) (range f)) m → BranchEq f s m

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  let M : Radius := ⟨1,one_pos⟩
  let f : Empty → BN M := Empty.elim
  let s := bSup f
  let m := bInf f
  have c : Colim min (PB min) (coneV (PB min) (range f)) s := by
    apply (cone_colim (PB_enr min_law)).mpr
    intro y
    rw [show s=bSup f from rfl,PB_sup min_law min_cont]
    have w : range f = ∅ := Set.range_eq_empty f
    rw [w]
    simp
  have d : Colim min (revR (PB min)) (coneV (revR (PB min)) (range f)) m := by
    apply (cone_colim (PB_enr min_law).rev).mpr
    intro y
    change PB min y (bInf f) = _
    rw [PB_inf min_law min_cont,Set.range_eq_empty f]
    simp
  obtain ⟨_,_,k⟩ := h _ _ min_law Empty f s m c d
  obtain ⟨_,_,a,b,_⟩ := k (-M.val) ⟨le_rfl,(radius_lt _).le⟩
  have p := s.r.hi (le_refl (-M.val))
  have u (y : ℝ) : (⨆ i : Empty, (f i).r y) = ⊥ := bot_unique (iSup_le fun i => i.elim)
  by_cases i : ContinuousAt s.val (-M.val)
  · have w := a i
    rw [p,u] at w
    exact top_ne_bot w
  have v := b i
  simp only [u,p] at v
  exact top_ne_bot (tendsto_nhds_unique v tendsto_const_nhds)

def claim_7 : Prop := ∀ T : Op, Law T → Enr T (Pnum T) ∧ Sep (Pnum T)

theorem prove_claim_7 : claim_7 := fun _ t => ⟨Pnum_enr t,Pnum_sep t⟩

def claim_8 : Prop := ∀ T : Op, Law T → ∀ u v : Curve, Fuzzy u → Fuzzy v →
  (Disc u ∪ Disc v).Countable ∧ skipV T u v (Disc u ∪ Disc v) = orderV T u v

theorem prove_claim_8 : claim_8 := fun _ t _ _ a b =>
  ⟨a.disc.union b.disc,skip_eq t a b (a.disc.union b.disc)⟩

def claim_9 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
  ∀ f : Curve, Antitone f → TailR M f → ∀ g : Wing M,
    subBox M T f g = subBox M T (regular f) g ∧
    subBox M T (reflect f) (reflect g) = subBox M T (reflect (regular f)) (reflect g)

theorem prove_claim_9 : claim_9 := by
  intro M T p c f m k g
  have t := p.law c
  have e : subBox M T f g = subBox M T (regular f) g := by
    rw [tail_sub t k g.tail,tail_sub t (reg_tail k) g.tail,seal_sub t c m g.usc]
  exact ⟨e,by rw [rev_box_check,rev_box_check,e]⟩

def claim_10 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
   Conical T (@PB M T) ∧ Conical T (revR (@PB M T))

theorem prove_claim_10 : claim_10 := fun _ _ s c =>
  ⟨PB_co (s.law c) c,PB_cone (s.law c) c⟩

def claim_11 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → YComplete (@PB M T)

theorem prove_claim_11 : claim_11 := by
  intro M T s c
  have t := s.law c
  exact both_yoneda (PB_enr t) (PB_co t c) (PB_cone t c)

def claim_12 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    Sep (@PB M T) ∧ OrderAll (@PB M T) ∧ OrderAll (revR (@PB M T))

theorem prove_claim_12 : claim_12 := by
  intro M T s c
  have t := s.law c
  exact ⟨PB_sep t,(PB_co t c).ordinary (PB_enr t),(PB_cone t c).ordinary (PB_enr t).rev⟩

def claim_13 : Prop := ∀ T : Op, Law T →
    ¬ FinCone T (Pnum T) ∧ ¬ FinCone T (revR (Pnum T)) ∧
    ¬ Tensors T (Pnum T) ∧ ¬ Tensors T (revR (Pnum T))

theorem prove_claim_13 : claim_13 := fun _ t =>
  ⟨noFinCone (Pnum_enr t) (no_min t),noFinCone (Pnum_enr t).rev (no_max t),
    noTns (Pnum_enr t) (dotF 0) (no_min t),noTns (Pnum_enr t).rev (dotF 0) (no_max t)⟩

def claim_14 : Prop := ∀ T : Op, Law T → ¬ CoAll T (revR (Pnum T))

theorem prove_claim_14 : claim_14 :=
  fun _ t h => (prove_claim_13 _ t).2.2.2 (h.tensor (Pnum_enr t).rev)

def claim_15 : Prop := ∀ (M : Radius) (T : Op), Law T → DivisibleZero T →
    ¬ Tensors T (@PB M T) ∧ ¬ Tensors T (revR (@PB M T))

theorem prove_claim_15 : claim_15 := by
  rintro M T t ⟨r,p,_,a⟩
  have n : ¬ Tensors T (@PB M T) := by
    intro h
    obtain ⟨w,k⟩ := h r (upB M ⊥)
    exact a.ne' (tns_bound t p k)
  exact ⟨n,fun h => n (flip_tensor h)⟩

def claim_16 : Prop := ∀ (M : Radius) (T : Op), Law T → DivisibleZero T →
    ¬ CoAll T (revR (@PB M T))

theorem prove_claim_16 : claim_16 := fun _ _ t d h =>
  (prove_claim_15 _ _ t d).2 (h.tensor (PB_enr t).rev)

def claim_17 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    (CoAll T (revR (@PB M T)) ↔ CoAll T (@PB M T)) ∧
    (CoAll T (@PB M T) ↔ Tensors T (@PB M T)) ∧
    (Tensors T (@PB M T) ↔ Tensors T (revR (@PB M T))) ∧
    (Tensors T (revR (@PB M T)) ↔ T = min)

theorem prove_claim_17 : claim_17 := by
  intro M T s c
  have t := s.law c
  have e := PB_enr (M:=M) t
  refine ⟨(prove_claim_3 _ _ _ e).1.symm,
    ⟨fun h => h.tensor e,fun h => h.with_cones e (PB_co t c)⟩,
    ⟨fun h => ?_,flip_tensor⟩,⟨fun h => tensor_min t (flip_tensor h),?_⟩⟩
  · rw [tensor_min t h];exact min_cotensor M
  intro k
  rw [k];exact min_cotensor M

theorem Colim.equiv {X : Type} {T : Op} {R : RelU X} {f : X → U} {a b : X}
    (h : Colim T R f a) (k : Colim T R f b) (e : Enr T R) : R a b = ⊤ ∧ R b a = ⊤ :=
  ⟨(h b).trans ((k b).symm.trans (e.self b)),(k a).trans ((h a).symm.trans (e.self a))⟩

theorem Colim.move {X : Type} {T : Op} {R : RelU X} {f : X → U} {a b : X}
    (h : Colim T R f a) (e : Enr T R) (p : R a b = ⊤) (q : R b a = ⊤) :
    Colim T R f b :=
  fun y => (le_antisymm (e.ant p y) (e.ant q y)).trans (h y)

theorem Colim.hom {X : Type} {T : Op} {R : RelU X} {f g : X → U} {a b : X}
    (h : Colim T R f a) (k : Colim T R g b) (e : Enr T R) :
    subV T f g ≤ R a b := by
  rw [h]
  exact iInf_mono fun x => e.law.rmono le_rfl (k.lower e x)

theorem Wt.anti {X : Type} {T : Op} {R : RelU X} {f : X → U} (h : Wt T R f)
    (e : Enr T R) {x y} (k : R x y = ⊤) : f y ≤ f x := by
  have i := h x y
  rwa [k,e.law.one] at i

theorem representable {X : Type} {T : Op} {R : RelU X} (e : Enr T R) (x : X) :
    ForwardIdeal R (fun y => R y x) ∧ Colim T R (fun y => R y x) x := by
  refine ⟨?_,fun y => (sub_yoneda e (Wt.of_fun e y) x).symm⟩
  have k : DirectedR R {x} := by
    refine ⟨singleton_nonempty x,?_⟩
    rintro _ rfl _ rfl
    exact ⟨_,rfl,e.self _,e.self _⟩
  have i : (fun y => R y x) = coneV R {x} := by
    funext y
    exact le_antisymm (le_iSup_of_le (⟨x,rfl⟩ : ↥({x} : Set X)) le_rfl)
      (iSup_le fun z => by rcases z with ⟨_,rfl⟩;exact le_rfl)
  rw [i]
  exact cone_directed e k

theorem ForwardIdeal.has {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (h : ForwardIdeal R f) (e : Enr T R) (m : YComplete R) : ∃ z, Colim T R f z := by
  obtain ⟨I,_,_,_,u,c,rfl⟩ := h
  obtain ⟨z,b⟩ := m I u c
  exact ⟨z,((prove_claim_4 X I T R e u c).2 _).mp b⟩

noncomputable def belowV {X : Type} (T : Op) (R : RelU X) (x y : X) :=
  ⨅ f : X → U, ⨅ (_ : ForwardIdeal R f), ⨅ z, ⨅ (_ : Colim T R f z), res T (R x z) (f y)

def IAdj {X : Type} (T : Op) (R : RelU X) (x : X) (b : X → U) :=
  ForwardIdeal R b ∧ ∀ f, ForwardIdeal R f → ∀ z, Colim T R f z → subV T b f = R x z

def EContinuous {X : Type} (T : Op) (R : RelU X) := ∀ x, ∃ b, IAdj T R x b

def EDomain {X : Type} (T : Op) (R : RelU X) := YComplete R ∧ EContinuous T R

theorem below_bound {X : Type} {T : Op} {R : RelU X} {f : X → U} {z : X}
    (a : ForwardIdeal R f) (c : Colim T R f z) (x y : X) :
    belowV T R x y ≤ res T (R x z) (f y) :=
  iInf₂_le_of_le f a (iInf₂_le_of_le z c le_rfl)

theorem below_one {X : Type} {T : Op} {R : RelU X} (e : Enr T R) {x y : X} :
    belowV T R x y = ⊤ ↔ ∀ f, ForwardIdeal R f → ∀ z, Colim T R f z → R x z ≤ f y := by
  simp only [belowV,← top_le_iff,le_iInf_iff]
  simp only [top_le_iff,e.law.rtop]

theorem IAdj.out {X : Type} {T : Op} {R : RelU X} {x : X} {b : X → U}
    (a : IAdj T R x b) (e : Enr T R) : Colim T R b x := by
  intro y
  exact (a.2 _ (representable e y).1 _ (representable e y).2).symm

theorem IAdj.exact {X : Type} {T : Op} {R : RelU X} {x : X} {b : X → U}
    (a : IAdj T R x b) (e : Enr T R) : belowV T R x = b := by
  funext y
  refine le_antisymm ((below_bound a.1 (a.out e) x y).trans ?_) (le_iInf fun f =>
    le_iInf fun h => le_iInf fun z => le_iInf fun c => e.law.gc.mpr ?_)
  · rw [e.self,e.law.rt]
  rw [← a.2 f h z c]
  exact (sub_ge e.law).mp le_rfl y

theorem below_adjoint {X : Type} {T : Op} {R : RelU X} {x : X} (e : Enr T R)
    (f : ForwardIdeal R (belowV T R x)) (k : Colim T R (belowV T R x) x) :
    IAdj T R x (belowV T R x) := by
  refine ⟨f,fun g a z c => le_antisymm (k.hom c e) ((sub_ge e.law).mpr fun y => ?_)⟩
  exact e.law.gc.mp (below_bound a c x y)

def claim_18 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    (EContinuous T R ↔ ∀ x, ForwardIdeal R (belowV T R x) ∧ Colim T R (belowV T R x) x) ∧
    ∀ x b, IAdj T R x b → b = belowV T R x

theorem prove_claim_18 : claim_18 := by
  intro X T R e
  refine ⟨⟨fun h x => ?_,fun h x => ⟨_,below_adjoint e (h x).1 (h x).2⟩⟩,
    fun _ _ k => (k.exact e).symm⟩
  obtain ⟨b,a⟩ := h x
  rw [a.exact e]
  exact ⟨a.1,a.out e⟩

theorem ForwardIdeal.fin {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (h : ForwardIdeal R f) (e : Enr T R) {A : Set X} (u : A.Finite) {a : X}
    (k : JoinR R A a) : f a = ⨅ x : A, f x.val := by
  refine le_antisymm (le_iInf fun x => (h.wt e).anti e (k.base.up e x.property)) ?_
  obtain ⟨I,_,ne,dir,v,_,rfl⟩ := h
  refine le_of_forall_lt_imp_le_of_dense fun b p => ?_
  have q (x : A) : ∃ i, b < (⨅ j : Ici i, R x.val (v j.val)) :=
    lt_iSup_iff.mp (p.trans_le (iInf_le _ x))
  choose w r using q
  have := u.fintype
  obtain ⟨i,l⟩ := (finite_range w).exists_le
  refine le_iSup_of_le i (le_iInf fun j => ?_)
  change b ≤ R a (v j.val)
  rw [k]
  exact le_iInf fun x => (r x).le.trans (iInf_le _
    (⟨j.val,(l _ (mem_range_self x)).trans j.property⟩ : Ici (w x)))

theorem ForwardIdeal.oneideal {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (h : ForwardIdeal R f) (e : Enr T R) (j : Conical T R) (m : Conical T (revR R)) :
    IdealR R (OneSet f) := by
  refine ⟨⟨?_,?_⟩,fun x y p q => top_unique ((show f y = ⊤ from q).ge.trans
    ((h.wt e).anti e p))⟩
  · obtain ⟨S,i,w⟩ := h.rep e m
    obtain ⟨x,b⟩ := i.1
    exact ⟨x,w ▸ cone_mem e b⟩
  intro x hx y hy
  obtain ⟨a,k⟩ := j {x,y}
  have r := (cone_colim e).mp k
  refine ⟨a,?_,r.base.up e (by simp),r.base.up e (by simp)⟩
  change f a = ⊤
  rw [h.fin e (by simp : ({x,y} : Set X).Finite) r]
  refine top_unique (le_iInf fun z => ?_)
  rcases z with ⟨z,p⟩
  simp only [mem_insert_iff,mem_singleton_iff] at p
  rcases p with rfl|rfl
  · exact (show f z = ⊤ from hx).ge
  exact (show f z = ⊤ from hy).ge

theorem ForwardIdeal.core {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (h : ForwardIdeal R f) (e : Enr T R) (m : Conical T (revR R)) : f = coneV R (OneSet f) := by
  refine le_antisymm ?_ ((cone_iff e (h.wt e)).mpr (Subset.rfl))
  obtain ⟨S,_,w⟩ := h.rep e m
  have s : S ⊆ OneSet f := fun _ k => (congrFun w _).trans (cone_mem e k)
  intro x
  rw [congrFun w x]
  exact iSup_le fun y => le_iSup_of_le (⟨y.val,s y.property⟩ : OneSet f) le_rfl

theorem ForwardIdeal.join {X : Type} {T : Op} {R : RelU X} {f : X → U}
    (h : ForwardIdeal R f) (e : Enr T R) (m : Conical T (revR R))
    {z : X} (c : Colim T R f z) : JoinR R (OneSet f) z := by
  have r := h.core e m
  exact (cone_colim e).mp (by rwa [← r])

def Below0 {X : Type} (R : RelU X) (y x : X) := ∀ S : Set X, DirectedR R S →
    ∀ z, Join0 R S z → R x z = ⊤ → ∃ d ∈ S, R y d = ⊤

def Appr {X : Type} (R : RelU X) (x : X) := {y | Below0 R y x}

def BaseContinuous {X : Type} (R : RelU X) :=
  ∀ x, DirectedR R (Appr R x) ∧ Join0 R (Appr R x) x

def BaseDomain {X : Type} (R : RelU X) := OrderAll R ∧ BaseContinuous R

noncomputable def dMap {X : Type} (R : RelU X) (x : X) := coneV R (Appr R x)

theorem Below0.le {X : Type} {T : Op} {R : RelU X} (e : Enr T R) {y x : X}
    (h : Below0 R y x) : R y x = ⊤ := by
  have k : DirectedR R {x} := by
    refine ⟨singleton_nonempty x,?_⟩
    rintro _ rfl _ rfl
    exact ⟨_,rfl,e.self _,e.self _⟩
  have i : Join0 R {x} x := by intro z;simp
  obtain ⟨v,p,q⟩ := h _ k x i (e.self _)
  rwa [mem_singleton_iff.mp p] at q

theorem Below0.smaller {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    {a b x : X} (p : R a b = ⊤) (q : Below0 R b x) : Below0 R a x := by
  intro S d z j h
  obtain ⟨w,k,i⟩ := q S d z j h
  exact ⟨w,k,e.trans p i⟩

theorem Below0.to_one {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) {f : X → U} (a : ForwardIdeal R f)
    {z : X} (b : Colim T R f z) {x y : X} (p : R x z = ⊤) (q : Below0 R y x) :
    f y = ⊤ := by
  have k := a.oneideal e j m
  obtain ⟨w,h,v⟩ := q _ k.1 z (a.join e m b).base p
  exact k.2 y w v h

theorem Conical.enhance {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (h : Conical T R) {A : Set X} {z : X} (k : Join0 R A z) : JoinR R A z := by
  obtain ⟨w,p⟩ := h A
  have u := (cone_colim e).mp p
  have v := Join0.equiv e k u.base
  exact fun y => (le_antisymm (e.ant v.2 y) (e.ant v.1 y)).trans (u y)

theorem BaseContinuous.d {X : Type} {T : Op} {R : RelU X} (h : BaseContinuous R)
    (e : Enr T R) (j : Conical T R) (x : X) :
    ForwardIdeal R (dMap R x) ∧ Colim T R (dMap R x) x :=
  ⟨cone_directed e (h x).1,(cone_colim e).mpr (j.enhance e (h x).2)⟩

theorem below_minimal {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) {f : X → U} (a : ForwardIdeal R f)
    {z : X} (b : Colim T R f z) : dMap R z ≤ f :=
  (cone_iff e (a.wt e)).mpr fun _ k => Below0.to_one e j m a b (e.self z) k

def EF {X Y : Type} (R : RelU X) (S : RelU Y) (f : X → Y) :=
  ∀ x y, R x y ≤ S (f x) (f y)

def DFunctor {X : Type} (T : Op) (R : RelU X) :=
  (∀ x, ForwardIdeal R (dMap R x)) ∧ EF R (subV T) (dMap R)

def BelowFormula {X : Type} (T : Op) (R : RelU X) :=
  ∀ x f, ForwardIdeal R f → ∀ z, Colim T R f z → R x z = ⨅ y : Appr R x, f y.val

theorem d_eq {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) (b : BaseContinuous R)
    {x : X} {f : X → U} (k : IAdj T R x f) : dMap R x = f :=
  le_antisymm (below_minimal e j m k.1 (k.out e)) ((sub_top e.law).mp
    ((k.2 _ (b.d e j x).1 x (b.d e j x).2).trans (e.self x)))

theorem domain_formula {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) (b : BaseContinuous R)
    (h : EDomain T R) : BelowFormula T R := by
  intro x f k z c
  obtain ⟨g,w⟩ := h.2 x
  rw [← w.2 f k z c,← d_eq e j m b w]
  exact cone_sub e (k.wt e) _

theorem formula_functor {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (b : BaseContinuous R) (h : BelowFormula T R) : DFunctor T R := by
  refine ⟨fun x => (b.d e j x).1,fun x y => ?_⟩
  have k := b.d e j y
  exact ((h x _ k.1 _ k.2).trans (cone_sub e (k.1.wt e) _).symm).le

theorem functor_domain {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) (b : BaseContinuous R)
    (h : DFunctor T R) : EDomain T R := by
  refine ⟨both_yoneda e j m,fun x => ⟨dMap R x,h.1 x,fun f k z c => ?_⟩⟩
  exact le_antisymm ((b.d e j x).2.hom c e) ((h.2 x z).trans
    (iInf_mono fun i => e.law.rmono le_rfl (below_minimal e j m k c i)))

theorem domain_of_below {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) (b : BaseContinuous R)
    (h : ∀ x y, Below0 R y x → belowV T R x y = ⊤) : EDomain T R := by
  refine ⟨both_yoneda e j m,fun x => ⟨dMap R x,(b.d e j x).1,fun f k z c => ?_⟩⟩
  refine le_antisymm ((b.d e j x).2.hom c e) ?_
  rw [dMap,cone_sub e (k.wt e)]
  exact le_iInf fun y => (below_one e).mp (h _ _ y.property) _ k _ c

theorem domain_below {X : Type} {T : Op} {R : RelU X} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) (b : BaseContinuous R)
    (h : EDomain T R) (x : X) : belowV T R x = dMap R x := by
  obtain ⟨f,k⟩ := h.2 x
  exact (k.exact e).trans (d_eq e j m b k).symm

def UnitCounit {X Y : Type} (R : RelU X) (S : RelU Y) (f : X → Y) (g : Y → X) :=
  (∀ x, R x (g (f x)) = ⊤) ∧ ∀ y, S (f (g y)) y = ⊤

def FinJoins {X : Type} (R : RelU X) (B : Set X) : Set X :=
  {z | ∃ S : Set X, S.Finite ∧ S ⊆ B ∧ Join0 R S z}

def BasisR {X : Type} (R : RelU X) (B : Set X) (x : X) :=
  B ⊆ Appr R x ∧ Join0 R B x

open Classical in
noncomputable def basisI {X : Type} (R : RelU X) (B : Set X) (x : X) : X → U :=
  if ∀ y, R x y = ⊤ then fun y => R y x else coneV R (FinJoins R B)

theorem DirectedR.fin {X : Type} {R : RelU X} {T : Op} (e : Enr T R)
    {D : Set X} (h : DirectedR R D) {S : Set X} (s : S.Finite)
    (k : ∀ y ∈ S, ∃ z ∈ D, R y z = ⊤) :
    ∃ z ∈ D, ∀ y ∈ S, R y z = ⊤ := by
  induction S, s using Set.Finite.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := h.1
    exact ⟨z,hz,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨z,hz,p⟩ := ih (fun y hy => k y (mem_insert_of_mem _ hy))
    obtain ⟨w,hw,v⟩ := k a (mem_insert _ _)
    obtain ⟨u,hu,zu,wu⟩ := h.2 _ hz _ hw
    refine ⟨u,hu,?_⟩
    rintro y (rfl|m)
    · exact e.trans v wu
    exact e.trans (p y m) zu

theorem fj_single {X : Type} {R : RelU X} {B : Set X} : B ⊆ FinJoins R B :=
  fun x h => ⟨{x},finite_singleton x,singleton_subset_iff.mpr h,by intro y;simp⟩

theorem fj_dir {X : Type} {R : RelU X} {T : Op} (e : Enr T R) (o : OrderAll R)
    (B : Set X) : DirectedR R (FinJoins R B) := by
  obtain ⟨x,p⟩ := o ∅
  refine ⟨⟨x,∅,finite_empty,empty_subset _,p⟩,?_⟩
  rintro y ⟨S,h,i,j⟩ z ⟨A,k,l,m⟩
  obtain ⟨b,n⟩ := o (S ∪ A)
  exact ⟨b,⟨S ∪ A,h.union k,union_subset i l,n⟩,
    (j b).mpr fun _ a => n.up e (Or.inl a),(m b).mpr fun _ a => n.up e (Or.inr a)⟩

theorem fj_join {X : Type} {R : RelU X} {B : Set X} {x : X}
    (k : Join0 R B x) : Join0 R (FinJoins R B) x := by
  intro y
  refine ⟨fun a _ v => ?_,fun a => (k _).mpr (fun _ b => a _ (fj_single b))⟩
  obtain ⟨S,_,i,j⟩ := v
  exact (j _).mpr fun _ b => (k _).mp a _ (i b)

theorem fj_appr {X : Type} {R : RelU X} {T : Op} (e : Enr T R)
    (x : X) : FinJoins R (Appr R x) ⊆ Appr R x := by
  rintro a ⟨S,h,i,j⟩ D k z u p
  obtain ⟨v,hv,w⟩ := k.fin e h fun _ m => i m D k z u p
  exact ⟨v,hv,(j _).mpr w⟩

theorem basis_base {X : Type} {R : RelU X} {T : Op} (e : Enr T R) (o : OrderAll R)
    {B : X → Set X} (k : ∀ x, BasisR R (B x) x) : BaseDomain R := by
  refine ⟨o,fun x => ⟨?_,fun y => ⟨fun h _ b => e.trans (Below0.le e b) h,fun h =>
    ((k x).2 y).mpr fun _ b => h _ ((k x).1 b)⟩⟩⟩
  rw [show Appr R x = FinJoins R (Appr R x) from
    Subset.antisymm fj_single (fj_appr e x)]; exact fj_dir e o _

theorem basis_ideal {X : Type} {R : RelU X} {T : Op} (e : Enr T R) (j : Conical T R)
    {B : Set X} {x : X} (k : Join0 R B x) :
    ForwardIdeal R (basisI R B x) ∧ Colim T R (basisI R B x) x := by
  unfold basisI
  split
  · exact representable e x
  exact ⟨cone_directed e (fj_dir e (j.ordinary e) B),
    (cone_colim e).mpr (j.enhance e (fj_join k))⟩

theorem finite_deep : ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Conical T R → ∀ (x : X) (S : Set X), S.Finite → (∀ y ∈ S, belowV T R x y = ⊤) →
      ∀ z, Join0 R S z → belowV T R x z = ⊤ := by
  intro X T R e j x S h a z u
  apply (below_one e).mpr
  intro f k y c
  rw [k.fin e h (j.enhance e u)]
  exact le_iInf fun b => (below_one e).mp (a _ b.property) f k y c

theorem basis_adj {X : Type} {R : RelU X} {T : Op} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R)) {B : Set X} {x : X} (k : Join0 R B x)
    (a : ∀ b ∈ B, belowV T R x b = ⊤) : IAdj T R x (basisI R B x) := by
  obtain ⟨w,l⟩ := basis_ideal e j k
  refine ⟨w,fun f h z c => le_antisymm (l.hom c e) ?_⟩
  unfold basisI
  split
  · rename_i p
    rw [sub_yoneda e (h.wt e)]
    obtain ⟨u,hu⟩ := (h.oneideal e j m).1.1
    exact le_top.trans ((show f u = ⊤ from hu).ge.trans ((h.wt e).anti e (p u)))
  rw [cone_sub e (h.wt e)]
  refine le_iInf fun b => ?_
  obtain ⟨S,s,i,d⟩ := b.property
  exact (below_one e).mp (finite_deep X T R e j x S s (fun _ v => a _ (i v))
    b.val d) f h z c

theorem basis_domain {X : Type} {R : RelU X} {T : Op} (e : Enr T R)
    (j : Conical T R) (m : Conical T (revR R))
    {B : X → Set X} (k : ∀ x, Join0 R (B x) x)
    (a : ∀ x, ∀ b ∈ B x, belowV T R x b = ⊤) :
    EDomain T R ∧ ∀ x, belowV T R x = basisI R (B x) x :=
  ⟨⟨both_yoneda e j m,fun x => ⟨_,basis_adj e j m (k x) (a x)⟩⟩,
    fun x => (basis_adj e j m (k x) (a x)).exact e⟩

def SCond (T : Op) := ∀ p : U, ⊥ < p → ContinuousOn (res T p) (Iio p)

def Slip (T : Op) := ∀ x y a : U, ⊥ < y → y < x → a < res T x y → T a x < y

theorem s_slip {T : Op} (t : Law T) (s : SCond T) : Slip T := by
  intro x y a h q k
  have := nhdsLT_neBot_of_exists_lt ⟨_,h⟩
  have v := (s x (h.trans q)).continuousAt (gt_mem_nhds q)
  obtain ⟨u,w,i⟩ := (eventually_mem_nhdsWithin.and
    ((v.mono_left (nhdsWithin_le_nhds (s:=Iio y))).eventually (lt_mem_nhds k))).exists
  exact (t.adj.mp i.le).trans_lt w

theorem slip_s {T : Op} (t : Law T) (s : Slip T) : SCond T := by
  intro x _ y h
  apply ContinuousAt.continuousWithinAt
  apply tendsto_order.mpr
  refine ⟨fun a k => ?_,fun a k => ?_⟩
  · obtain ⟨b,i,j⟩ := exists_between k
    rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ y) with rfl|p
    · exact Eventually.of_forall fun u => k.trans_le (t.rmono le_rfl bot_le)
    filter_upwards [lt_mem_nhds (s x y b p h j)] with u w
    exact i.trans_le (t.adj.mpr w.le)
  exact (continuous_const.prodMk continuous_id : Continuous (fun u : U => (x,u))).continuousAt
    |>.eventually (t.rUSC (x,y) a k)

theorem slip_sup {I : Type} [Nonempty I] {T : Op} (t : Law T) (s : Slip T)
    {a b p x : U} {v : I → U} (j : b < a) (k : p < x)
    (h : T a x ≤ ⨆ i, v i) : ∃ i, T b p ≤ v i := by
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ ⨆ i, v i) with z|z
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i,(t.mono j.le k.le).trans <| h.trans (z.ge.trans bot_le)⟩
  have q : T b p < ⨆ i, v i := by
    rcases lt_or_ge (⨆ i, v i) x with w|w
    · exact (t.mono le_rfl k.le).trans_lt (s _ _ _ z w (j.trans_le (t.adj.mpr h)))
    exact (t.snd _ _).trans_lt (k.trans_le w)
  obtain ⟨i,r⟩ := lt_iSup_iff.mp q
  exact ⟨i,r.le⟩

theorem below_probe {X : Type} {R : RelU X} {T : Op} (e : Enr T R) (m : Conical T (revR R))
    {x y : X} (p : ∀ S : Set X, DirectedR R S → ∀ z, Join0 R S z →
      ∀ b < R x z, ∃ w ∈ S, b ≤ R y w) : belowV T R x y = ⊤ := by
  apply (below_one e).mpr
  intro f k z c
  obtain ⟨S,d,rfl⟩ := k.rep e m
  refine le_of_forall_lt_imp_le_of_dense fun b h => ?_
  obtain ⟨w,i,j⟩ := p S d z ((cone_colim e).mp c).base b h
  exact le_iSup_of_le (⟨w,i⟩ : S) j

theorem join_same {X : Type} {R : RelU X} {T : Op} (e : Enr T R) (s : Sep R)
    {S : Set X} {z w : X} (j : Join0 R S z)
    (a : ∀ y, R w y = ⨅ x : S, R x.val y) : z = w := j.unique e s (JoinR.base a)

theorem wr_sup_cut {M : Radius} {T : Op} (t : Law T) (c : Cont T)
    {S : Set (Wing M)} {z} (j : Join0 (WR T) S z) :
    z = wSup (fun i : S => i.val) :=
  join_same (WR_enr t) (WR_sep t) j (WR_sup t c _)

theorem wr_inf_cut {M : Radius} {T : Op} (t : Law T)
    {S : Set (Wing M)} {z} (j : Join0 (revR (WR T)) S z) :
    z = wInf (fun i : S => i.val) :=
  join_same (WR_enr t).rev (WR_sep t).rev j (WR_inf t _)

theorem peg_wr {M : Radius} {T : Op} (t : Law T) {r : ℝ} {p a : U} {f : Wing M}
    (u : T a p ≤ f r) : a ≤ WR T (peg M r p) f := by
  refine (sub_ge t).mpr fun x => ?_
  rcases le_or_gt x (-M.val) with l|l
  · rw [f.hi l];exact le_top
  rw [peg_val _ l]
  split
  · exact u.trans (f.anti (le_min_iff.mp ‹x ≤ min r M.val›).1)
  rw [t.zero'];exact bot_le

theorem from_right {M : Radius} {I : Type} [Nonempty I] {T : Op} (c : Cont T)
    {f : Wing M} {g : I → Wing M} {r : ℝ} (k : ContinuousAt f r)
    {a : U} (h : ∀ x, T a (f x) ≤ wSup g x) :
    T a (f r) ≤ ⨆ i, g i r := by
  have v : ContinuousAt (fun x => T a (f x)) r :=
    c.continuousAt.comp (continuousAt_const.prodMk_nhds k)
  apply le_of_tendsto (v.mono_left (nhdsWithin_le_nhds (s:=Ioi r)))
  filter_upwards [self_mem_nhdsWithin] with x p
  exact (h x).trans ((wSup_cut g (mem_Ioi.mp p)).trans_eq (wRaw_eq _ _))

theorem wr_below {M : Radius} {T : Op} (t : Law T) (c : Cont T)
    {f : Wing M} {r : ℝ} {p : U} (k : ContinuousAt f r) (h : p < f r) :
    Below0 (WR T) (peg M r p) f := by
  intro S d z j a
  have := d.1.to_subtype
  rw [wr_sup_cut t c j] at a
  have b := from_right c k (a:=⊤) (fun x => by
    rw [t.unit];exact (WR_top t).mp a x)
  rw [t.unit] at b
  obtain ⟨i,v⟩ := lt_iSup_iff.mp (h.trans_le b)
  exact ⟨i.val,i.property,top_unique (peg_wr t (by rw [t.unit];exact v.le))⟩

theorem wr_deep {M : Radius} {T : Op} (t : Law T) (c : Cont T) (s : SCond T)
    {f : Wing M} {r : ℝ} {p : U} (k : ContinuousAt f r) (h : p < f r) :
    belowV T (WR T) f (peg M r p) = ⊤ := by
  refine below_probe (WR_enr t) (WR_cocone t) fun S d z j b u => ?_
  have := d.1.to_subtype
  rw [wr_sup_cut t c j] at u
  obtain ⟨i,v⟩ := slip_sup t (s_slip t s) u h
    (from_right c k ((sub_ge t).mp le_rfl))
  exact ⟨i.val,i.property,peg_wr t v⟩

noncomputable def wmax {M : Radius} (f g : Wing M) : Wing M :=
  ⟨fun x => max (f x) (g x),fun _ _ k => max_le_max (f.anti k) (g.anti k),
    f.usc.sup g.usc,fun x h => by dsimp only; rw [f.hi h,max_eq_left le_top],
    fun x h => by dsimp only; rw [f.lo h,g.lo h,max_self]⟩

noncomputable def wmin {M : Radius} (f g : Wing M) : Wing M :=
  ⟨fun x => min (f x) (g x),fun _ _ k => min_le_min (f.anti k) (g.anti k),
    f.usc.inf g.usc,fun x h => by dsimp only; rw [f.hi h,g.hi h,min_self],
    fun x h => by dsimp only; rw [f.lo h,min_eq_left bot_le]⟩

noncomputable def hood (M : Radius) (r : ℝ) (p : U) :=
  wmax (peg M r ⊤) (peg M M.val p)

theorem hood_hi {M : Radius} {x r : ℝ} (p : U) (h : x ≤ r) (a : x ≤ M.val) :
    hood M r p x = ⊤ := by
  rcases le_or_gt x (-M.val) with k|k
  · exact Wing.hi _ k
  change max (peg M r ⊤ x) _ = _
  rw [peg_val _ k,ite_eq_left (le_min h a),max_eq_left le_top]

theorem hood_mid {M : Radius} {x r : ℝ} (p : U) (h : r < x) (k : -M.val < x) (a : x ≤ M.val) :
    hood M r p x = p := by
  change max (peg M r ⊤ x) (peg M M.val p x) = _
  rw [peg_support h k,peg_val _ k,min_self,ite_eq_left a,max_eq_right bot_le]

theorem wr_hood {M : Radius} {T : Op} (t : Law T) {r : ℝ} {p a : U} {f : Wing M}
    (u : T a (f r) ≤ p) : a ≤ WR T f (hood M r p) := by
  refine (sub_ge t).mpr fun x => ?_
  rcases le_or_gt x M.val with k|k
  case inr => rw [f.lo k,t.zero'];exact bot_le
  rcases le_or_gt x r with i|i
  · rw [hood_hi _ i k];exact le_top
  rcases le_or_gt x (-M.val) with w|w
  · rw [Wing.hi (hood M r p) w];exact le_top
  rw [hood_mid _ i w k]
  exact (t.mono le_rfl (f.anti i.le)).trans u

theorem wl_below {M : Radius} {T : Op} (t : Law T)
    {f : Wing M} {r : ℝ} {p : U} (h : f r < p) :
    Below0 (revR (WR T)) (hood M r p) f := by
  intro S d z j a
  have := d.1.to_subtype
  rw [wr_inf_cut t j] at a
  have v : wInf (fun i : S => i.val) r ≤ f r := (WR_top t).mp a r
  rw [wInf_eq] at v
  obtain ⟨i,k⟩ := iInf_lt_iff.mp (v.trans_lt h)
  exact ⟨i.val,i.property,top_unique (wr_hood t (by rw [t.unit];exact k.le))⟩

theorem wl_deep {M : Radius} {T : Op} (t : Law T) (c : Cont T)
    {f : Wing M} {r : ℝ} {p : U} (h : f r < p) :
    belowV T (revR (WR T)) f (hood M r p) = ⊤ := by
  refine below_probe (WR_enr t).rev (WR_cone t c) fun S d z j b u => ?_
  have := d.1.to_subtype
  rw [wr_inf_cut t j] at u
  have v : T b (wInf (fun i : S => i.val) r) ≤ f r := (sub_ge t).mp u.le r
  rw [wInf_eq,c.inf_nonempty t.toTri] at v
  obtain ⟨i,k⟩ := iInf_lt_iff.mp (v.trans_lt h)
  exact ⟨i.val,i.property,wr_hood t k.le⟩

def rightB {M : Radius} (f : Wing M) : Set (Wing M) := {g |
  ∃ (r : ℝ) (p : U), r ∈ Icc (-M.val) M.val ∧ ContinuousAt f r ∧ ⊥ < p ∧
    p < f r ∧ g = peg M r p}

def leftB {M : Radius} (f : Wing M) : Set (Wing M) := {g |
  ∃ (r : ℝ) (p : U), r ∈ Icc (-M.val) M.val ∧ ContinuousAt f r ∧ f r < p ∧
    p < ⊤ ∧ g = hood M r p}

theorem wing_gap {M : Radius} {f g : Wing M} {x : ℝ} (k : g x < f x) (D : Set ℝ)
    (h : D.Countable) :
    ∃ r ∈ Ioo (-M.val) x, r < M.val ∧ r ∉ D ∧ g r < f x := by
  have a : -M.val < x := lt_of_not_ge fun z => by rw [g.hi z] at k;exact not_top_lt k
  have b : x ≤ M.val := le_of_not_gt fun z => by rw [f.lo z] at k;exact not_lt_bot k
  obtain ⟨l,u,⟨i,j⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (g.usc x _ k)
  obtain ⟨r,⟨m,n⟩,d⟩ := escape h (max_lt a i)
  exact ⟨r,⟨(max_lt_iff.mp m).1,n⟩,n.trans_le b,d,w ⟨(max_lt_iff.mp m).2,n.trans j⟩⟩

theorem wr_basis {M : Radius} {T : Op} (t : Law T) (c : Cont T) (f : Wing M) :
    BasisR (WR T) (rightB f) f := by
  have a : rightB f ⊆ Appr (WR T) f := by
    rintro _ ⟨r,p,_,k,_,h,rfl⟩
    exact wr_below t c k h
  refine ⟨a,fun g => ⟨fun h _ b => (WR_enr t).trans (Below0.le (WR_enr t) (a b)) h,
    fun h => (WR_top t).mpr fun x => le_of_not_gt fun k => ?_⟩⟩
  obtain ⟨r,i,w,c,j⟩ := wing_gap k _ f.anti.countable_not_continuousAt
  obtain ⟨p,l,m⟩ := exists_between j
  have b : peg M r p ∈ rightB f := ⟨r,p,⟨i.1.le,w.le⟩,not_not.mp c,bot_lt_of_lt l,
    m.trans_le (f.anti i.2.le),rfl⟩
  exact l.not_ge ((peg_le w.le).mp ((WR_top t).mp (h _ b)))

theorem wl_basis {M : Radius} {T : Op} (t : Law T) (f : Wing M) :
    BasisR (revR (WR T)) (leftB f) f := by
  have a : leftB f ⊆ Appr (revR (WR T)) f := by
    rintro _ ⟨r,p,_,_,h,_,rfl⟩
    exact wl_below t h
  refine ⟨a,fun g => ⟨fun h _ b => (WR_enr t).rev.trans
    (Below0.le (WR_enr t).rev (a b)) h,fun h => (WR_top t).mpr fun x =>
      le_of_not_gt fun k => ?_⟩⟩
  obtain ⟨r,i,w,c,j⟩ := wing_gap k _ f.anti.countable_not_continuousAt
  obtain ⟨p,l,m⟩ := exists_between j
  have b : hood M r p ∈ leftB f :=
    ⟨r,p,⟨i.1.le,w.le⟩,not_not.mp c,l,lt_top_of_lt m,rfl⟩
  have u : g x ≤ hood M r p x := (WR_top t).mp (h _ b) x
  have q : x ≤ M.val := le_of_not_gt fun z => by rw [g.lo z] at k;exact not_lt_bot k
  rw [hood_mid _ i.2 (i.1.trans i.2) q] at u
  exact m.not_ge u

theorem BasisR.hit {X : Type} {T : Op} {R : RelU X} (e : Enr T R) {B : Set X} {x y : X}
    (k : BasisR R B x) {S : Set X} (d : DirectedR R S) (i : B ⊆ S)
    (u : ∀ w ∈ S, R w x = ⊤) (p : Below0 R y x) : ∃ w ∈ S, R y w = ⊤ :=
  p S d x (fun _ => ⟨fun h w a => e.trans (u w a) h,
    fun h => (k.2 _).mpr (fun w a => h w (i a))⟩) (e.self x)

theorem wr_necessary {M : Radius} {T : Op} (t : Law T) (c : Cont T)
    {f : Wing M} {r : ℝ} {p : U} (i : r ∈ Icc (-M.val) M.val) (j : ⊥ < p)
    (k : p < ⊤) (h : Below0 (WR T) (peg M r p) f) : p < f r := by
  rcases eq_or_lt_of_le i.1 with a|a
  · rw [f.hi a.ge];exact k
  have q := (peg_le i.2).mp ((WR_top t).mp (h.le (WR_enr t)))
  have b := j.trans_le q
  let S : Set (Wing M) := {g | g ≤ f ∧ g r < f r}
  have d : DirectedR (WR T) S := by
    refine ⟨⟨lowest M,lowest_le _,?_⟩,?_⟩
    · change peg M (-M.val) ⊥ r < f r
      rw [peg_support a a];exact b
    rintro u ⟨u₁,u₂⟩ v ⟨v₁,v₂⟩
    exact ⟨wmax u v,⟨fun x => max_le (u₁ x) (v₁ x),max_lt u₂ v₂⟩,
      (WR_top t).mpr fun _ => le_max_left _ _,(WR_top t).mpr fun _ => le_max_right _ _⟩
  have l := wr_basis t c f
  have z : rightB f ⊆ S := by
    intro g m
    refine ⟨(WR_top t).mp (Below0.le (WR_enr t) (l.1 m)),?_⟩
    obtain ⟨s,w,y,_,_,u,rfl⟩ := m
    rw [peg_val _ a,min_eq_left y.2]
    split
    · exact u.trans_le (f.anti ‹r ≤ s›)
    exact b
  obtain ⟨g,hg,pg⟩ := l.hit (WR_enr t) d z (fun _ v => (WR_top t).mpr v.1) h
  exact ((peg_le i.2).mp ((WR_top t).mp pg)).trans_lt hg.2

theorem wl_necessary {M : Radius} {T : Op} (t : Law T)
    {f : Wing M} {r : ℝ} {p : U} (i : r ∈ Icc (-M.val) M.val) (j : ⊥ < p)
    (k : p < ⊤) (v : ContinuousAt f r)
    (h : Below0 (revR (WR T)) (hood M r p) f) : f r < p := by
  by_contra! q
  have m : r < M.val := by
    by_contra! w
    have l : f r ≤ ⊥ := by
      apply le_of_tendsto (v.mono_left (nhdsWithin_le_nhds (s:=Ioi r)))
      filter_upwards [self_mem_nhdsWithin] with x a
      exact (f.lo (w.trans_lt (mem_Ioi.mp a))).le
    exact j.not_ge (q.trans l)
  let D : Set (Wing M) := {g | f ≤ g ∧ ∃ x, r < x ∧ x ≤ M.val ∧ p < g x}
  have d : DirectedR (revR (WR T)) D := by
    refine ⟨⟨highest M,le_highest _,M.val,m,le_rfl,by rw [highest_at le_rfl];exact k⟩,?_⟩
    rintro u ⟨u₁,x,a,b,l⟩ w ⟨w₁,y,e,_,n⟩
    exact ⟨wmin u w,⟨fun z => le_min (u₁ z) (w₁ z),min x y,lt_min a e,
      (min_le_left _ _).trans b,lt_min (l.trans_le (u.anti (min_le_left _ _)))
        (n.trans_le (w.anti (min_le_right _ _)))⟩,
      (WR_top t).mpr fun _ => min_le_left _ _,(WR_top t).mpr fun _ => min_le_right _ _⟩
  have l := wl_basis t f
  have z : leftB f ⊆ D := by
    intro g b
    refine ⟨(WR_top t).mp (Below0.le (WR_enr t).rev (l.1 b)),?_⟩
    obtain ⟨s,w,a,_,u,_,rfl⟩ := b
    rcases le_or_gt s r with e|e
    · refine ⟨M.val,m,le_rfl,?_⟩
      rw [hood_mid _ (e.trans_lt m) (radius_lt _) le_rfl]
      exact (q.trans (f.anti e)).trans_lt u
    exact ⟨s,e,a.2,by rw [hood_hi _ le_rfl a.2];exact k⟩
  obtain ⟨g,⟨_,x,a,b,u⟩,o⟩ := l.hit (WR_enr t).rev d z (fun _ y => (WR_top t).mpr y.1) h
  have w : g x ≤ hood M r p x := (WR_top t).mp o x
  rw [hood_mid _ a (i.1.trans_lt a) b] at w
  exact u.not_ge w

def StructureR {X : Type} (T : Op) (R : RelU X) :=
  Enr T R ∧ Sep R ∧ Conical T R ∧ Conical T (revR R)

theorem mirror_cont {f : Curve} {r : ℝ} : ContinuousAt (reflect f) r ↔ ContinuousAt f (-r) := by
  constructor
  · intro h
    have j : ContinuousAt (reflect f) (-(-r)) := by simpa only [neg_neg] using h
    rw [← reflect_twice f]
    exact j.comp continuousAt_id.neg
  exact fun h => h.comp continuousAt_id.neg

theorem mirror_le {f g : Curve} : reflect f ≤ reflect g ↔ f ≤ g := by
  refine ⟨fun h x => ?_,fun h x => h (-x)⟩
  simpa only [reflect,neg_neg] using h (-x)

theorem mirror_box {M : Radius} {r : ℝ} (i : r ∈ Icc (-M.val) M.val) :
    -r ∈ Icc (-M.val) M.val := ⟨neg_le_neg i.2,neg_le.mp i.1⟩

theorem left_domain {M : Radius} {T : Op} (t : Law T) (c : Cont T) :
    EDomain T (revR (@WR M T)) ∧ ∀ f : Wing M,
      belowV T (revR (WR T)) f = basisI (revR (WR T)) (leftB f) f := by
  refine basis_domain (WR_enr t).rev (WR_cocone t) (WR_cone t c)
    (fun f => (wl_basis t f).2) ?_
  rintro _ _ ⟨_,_,_,_,h,_,rfl⟩
  exact wl_deep t c h

noncomputable def startB {M : Radius} (g : Wing M) : BN M :=
  ⟨highest M,g,fun x => max_eq_top.mpr (by
    rcases le_or_gt x (-M.val) with h|h
    · exact Or.inr (g.hi h)
    exact Or.inl (highest_at (neg_le.mp h.le)))⟩

noncomputable def twoB (M : Radius) (s : ℝ) (q : U) (r : ℝ) (p : U) (h : -M.val ≤ s) : BN M :=
  ⟨hood M s q,wmax (peg M (-s) ⊤) (peg M r p),fun x => max_eq_top.mpr (by
    rcases le_or_gt x (-M.val) with k|k
    · exact Or.inr (Wing.hi _ k)
    rcases le_or_gt x (-s) with i|i
    · right
      change max (peg M (-s) ⊤ x) _ = ⊤
      rw [peg_val _ k,ite_eq_left (le_min i (i.trans (neg_le.mp h))),max_eq_left le_top]
    exact Or.inl (hood_hi _ (neg_le.mp i.le) (neg_le.mp k.le)))⟩

def GoodL {M : Radius} (u : BN M) (s : ℝ) (q : U) :=
  s ∈ Icc (-M.val) M.val ∧ ContinuousAt u.l s ∧ u.l s < q ∧ q < ⊤

def GoodR {M : Radius} (u : BN M) (r : ℝ) (p : U) :=
  r ∈ Icc (-M.val) M.val ∧ ContinuousAt u.r r ∧ ⊥ < p ∧ p < u.r r

def rawBasis {M : Radius} (tight : Prop) (u : BN M) : Set (BN M) := {w |
  (u.l = highest M ∧ ∃ r p, r ∈ Icc (-M.val) M.val ∧ (tight → ContinuousAt u.r r) ∧
    ⊥ < p ∧ p < u.r r ∧ w = startB (peg M r p)) ∨
  (u.l ≠ highest M ∧ ∃ s q r p, ∃ i : GoodL u s q, GoodR u r p ∧ -s < r ∧
    w = twoB M s q r p i.1.1)}

theorem low_inside {M : Radius} {u : BN M} {s : ℝ} {q : U} (h : GoodL u s q) :
    ∃ x, -s < x ∧ x ≤ M.val ∧ u.r x = ⊤ := by
  obtain ⟨a,b,_,_,w⟩ := wing_gap (g:=u.l) (f:=highest M) (x:=s)
    (by rw [highest_at h.1.2];exact h.2.2.1.trans h.2.2.2) ∅ countable_empty
  rw [highest_at h.1.2] at w
  refine ⟨-a,neg_lt_neg b.2,neg_le.mp b.1.le,(u.full _).resolve_left ?_⟩
  rw [neg_neg];exact w.ne

theorem findR {M : Radius} {u : BN M} {s : ℝ} {q : U} (h : GoodL u s q) :
    ∃ r p, GoodR u r p ∧ -s < r := by
  obtain ⟨x,i,j,k⟩ := low_inside h
  obtain ⟨r,⟨a,b⟩,c⟩ := escape u.r.anti.countable_not_continuousAt i
  obtain ⟨p,l,m⟩ := exists_between (bot_lt_top : (⊥ : U) < ⊤)
  exact ⟨r,p,⟨⟨(neg_le_neg h.1.2).trans a.le,b.le.trans j⟩,not_not.mp c,l,
    m.trans_le (k.ge.trans (u.r.anti b.le))⟩,a⟩

theorem findL {M : Radius} {u : BN M} (h : u.l ≠ highest M) :
    ∃ s q, GoodL u s q := by
  have v : ¬ highest M ≤ u.l := fun p => h (le_antisymm (le_highest _) p)
  change ¬ ∀ x, highest M x ≤ u.l x at v
  push Not at v
  obtain ⟨x,k⟩ := v
  obtain ⟨r,i,w,c,j⟩ := wing_gap k _ u.l.anti.countable_not_continuousAt
  obtain ⟨p,l,m⟩ := exists_between j
  exact ⟨r,p,⟨i.1.le,w.le⟩,not_not.mp c,l,lt_top_of_lt m⟩

theorem two_mem {M : Radius} {u : BN M} {s r : ℝ} {q p : U} {a : Prop}
    (h : u.l ≠ highest M) (i : GoodL u s q) (k : GoodR u r p) (j : -s < r) :
    twoB M s q r p i.1.1 ∈ rawBasis a u := Or.inr ⟨h,s,q,r,p,i,k,j,rfl⟩

theorem raw_upper {M : Radius} {T : Op} (t : Law T) {u w : BN M} {a : Prop}
    (h : w ∈ rawBasis a u) : PB T w u = ⊤ := by
  rcases h with ⟨_,r,p,i,_,_,j,rfl⟩|⟨_,s,q,r,p,i,k,_,rfl⟩
  · exact (PB_top t).mpr ⟨le_highest _,(peg_le i.2).mpr j.le⟩
  obtain ⟨x,d,_,m⟩ := low_inside i
  have g : peg M (-s) ⊤ ≤ u.r := (peg_le (neg_le.mp i.1.1)).mpr
    (m.ge.trans (u.r.anti d.le))
  have f : peg M r p ≤ u.r := (peg_le k.1.2).mpr k.2.2.2.le
  exact (PB_top t).mpr ⟨(WR_top t).mp (top_unique (wr_hood t (by
    rw [t.unit];exact i.2.2.1.le))),fun y => max_le (g y) (f y)⟩

theorem raw_join {M : Radius} {T : Op} (t : Law T) (a : Prop) (u : BN M) :
    Join0 (PB T) (rawBasis a u) u := by
  intro v
  refine ⟨fun h _ k => (PB_enr t).trans (raw_upper t k) h,fun h => (PB_top t).mpr ⟨?_,?_⟩⟩
  · by_cases e : u.l = highest M
    · rw [e];exact le_highest _
    intro x
    refine le_of_not_gt fun k => ?_
    obtain ⟨s,i,w,c,j⟩ := wing_gap k _ u.l.anti.countable_not_continuousAt
    obtain ⟨q,l,m⟩ := exists_between j
    have b : GoodL u s q := ⟨⟨i.1.le,w.le⟩,not_not.mp c,l,lt_top_of_lt m⟩
    obtain ⟨r,p,o,d⟩ := findR b
    have z : v.l x ≤ hood M s q x := ((PB_top t).mp (h _ (two_mem e b o d))).1 x
    have y : x ≤ M.val := le_of_not_gt fun n => by rw [v.l.lo n] at k;exact not_lt_bot k
    rw [hood_mid _ i.2 (i.1.trans i.2) y] at z
    exact m.not_ge z
  intro x
  refine le_of_not_gt fun k => ?_
  obtain ⟨r,i,w,c,j⟩ := wing_gap k _ u.r.anti.countable_not_continuousAt
  obtain ⟨p,l,m⟩ := exists_between j
  have b : GoodR u r p :=
    ⟨⟨i.1.le,w.le⟩,not_not.mp c,bot_lt_of_lt l,m.trans_le (u.r.anti i.2.le)⟩
  by_cases e : u.l = highest M
  · have z : startB (peg M r p) ∈ rawBasis a u :=
      Or.inl ⟨e,r,p,b.1,fun _ => b.2.1,b.2.2.1,b.2.2.2,rfl⟩
    exact l.not_ge ((peg_le w.le).mp ((PB_top t).mp (h _ z)).2)
  obtain ⟨s,q,d⟩ := findL e
  rcases lt_or_ge (-s) r with o|o
  · have z := ((PB_top t).mp (h _ (two_mem e d b o))).2
    exact l.not_ge ((peg_le w.le).mp (fun x => (le_max_right _ _).trans (z x)))
  obtain ⟨r',p',b',o'⟩ := findR d
  have z := ((PB_top t).mp (h _ (two_mem e d b' o'))).2
  have y : peg M (-s) ⊤ r ≤ v.r r := (le_max_left _ _).trans (z r)
  rw [peg_val _ i.1,ite_eq_left (le_min o w.le)] at y
  exact l.not_ge (le_top.trans y)

theorem max_wr {M : Radius} {T : Op} (t : Law T) {a : U} {f g v : Wing M}
    (i : a ≤ WR T f v) (j : a ≤ WR T g v) : a ≤ WR T (wmax f g) v := by
  refine (sub_ge t).mpr fun x => ?_
  change T a (max (f x) (g x)) ≤ _
  rw [(show Monotone (T a) from fun _ _ k => t.mono le_rfl k).map_max]
  exact max_le ((sub_ge t).mp i x) ((sub_ge t).mp j x)

theorem raw_hit {M : Radius} {T : Op} (t : Law T) (c : Cont T)
    {a b : U} (k : (SCond T ∧ b < a) ∨ (a = ⊤ ∧ b = ⊤))
    {u w : BN M} (h : w ∈ rawBasis True u) {S : Set (BN M)} (d : DirectedR (PB T) S)
    {z} (j : Join0 (PB T) S z) (g : a ≤ PB T u z) :
    ∃ v ∈ S, b ≤ PB T w v := by
  have := d.1.to_subtype
  have z_eq : z = bSup (fun i : S => i.val) :=
    join_same (PB_enr t) (PB_sep t) j (PB_sup t c _)
  rw [z_eq] at g
  have L : a ≤ WR T (wInf (fun i : S => i.val.l)) u.l := g.trans (min_le_left _ _)
  have R : a ≤ WR T u.r (wSup (fun i : S => i.val.r)) := g.trans (min_le_right _ _)
  have ba : b ≤ a := k.elim (fun v => v.2.le) fun v => v.2.trans_le v.1.ge
  have rr {r : ℝ} {p : U} (v : GoodR u r p) : ∃ i : S, b ≤ WR T (peg M r p) i.val.r := by
    have x := from_right c v.2.1 ((sub_ge t).mp R)
    rcases k with ⟨s,ab⟩|⟨rfl,rfl⟩
    · obtain ⟨i,m⟩ := slip_sup t (s_slip t s) ab v.2.2.2 x
      exact ⟨i,peg_wr t m⟩
    rw [t.unit] at x
    obtain ⟨i,m⟩ := lt_iSup_iff.mp (v.2.2.2.trans_le x)
    exact ⟨i,peg_wr t (by rw [t.unit];exact m.le)⟩
  rcases h with ⟨_,r,p,i,f,l,m,rfl⟩|⟨_,s,q,r,p,i,f,_,rfl⟩
  · obtain ⟨o,y⟩ := rr (r:=r) (p:=p) ⟨i,f trivial,l,m⟩
    exact ⟨o.val,o.property,le_min (le_top.trans ((WR_top t).mpr (le_highest _)).ge) y⟩
  have ql := ((sub_ge t).mp L s).trans_lt i.2.2.1
  rw [wInf_eq,c.inf_nonempty t.toTri] at ql
  obtain ⟨l,hl⟩ := iInf_lt_iff.mp ql
  have al : b ≤ WR T l.val.l (hood M s q) := ba.trans (wr_hood t hl.le)
  obtain ⟨o,ho⟩ := rr f
  obtain ⟨x,m,_,v⟩ := low_inside i
  have e := ((sub_ge t).mp R x).trans ((wSup_cut _ m).trans_eq (wRaw_eq _ _))
  rw [v,t.one] at e
  have ae : ∃ i : S, b ≤ WR T (peg M (-s) ⊤) i.val.r := by
    rcases k with ⟨_,ab⟩|⟨rfl,rfl⟩
    · obtain ⟨i,y⟩ := lt_iSup_iff.mp (ab.trans_le e)
      exact ⟨i,peg_wr t (by rw [t.one];exact y.le)⟩
    rw [t.unit] at hl
    have y := (l.val.full (-s)).resolve_left (by rw [neg_neg];exact (hl.trans i.2.2.2).ne)
    exact ⟨l,peg_wr t (by rw [t.one,y])⟩
  obtain ⟨n,an⟩ := ae
  obtain ⟨v,hv,vl,vo⟩ := d.2 _ l.property _ o.property
  obtain ⟨w,hw,wv,wn⟩ := d.2 _ hv _ n.property
  have e₁ := (PB_top t).mp ((PB_enr t).trans vl wv)
  have e₂ := (PB_top t).mp ((PB_enr t).trans vo wv)
  have e₃ := (PB_top t).mp wn
  exact ⟨w,hw,le_min (al.trans ((WR_enr t).ant ((WR_top t).mpr e₁.1) _))
    (max_wr t (an.trans ((WR_enr t).mon ((WR_top t).mpr e₃.2) _))
      (ho.trans ((WR_enr t).mon ((WR_top t).mpr e₂.2) _)))⟩

theorem pb_basis {M : Radius} {T : Op} (t : Law T) (c : Cont T) (u : BN M) :
    BasisR (PB T) (rawBasis True u) u := by
  refine ⟨fun _ h D d z j k => ?_,raw_join t _ _⟩
  obtain ⟨w,i,v⟩ := raw_hit t c (Or.inr ⟨rfl,rfl⟩) h d j k.ge
  exact ⟨w,i,top_unique v⟩

theorem pb_deep {M : Radius} {T : Op} (t : Law T) (c : Cont T) (s : SCond T)
    {u w : BN M} (h : w ∈ rawBasis True u) : belowV T (PB T) u w = ⊤ :=
  below_probe (PB_enr t) (PB_cone t c)
    fun _ d _ j _ v => raw_hit t c (Or.inl ⟨s,v⟩) h d j le_rfl

theorem pb_domain {M : Radius} {T : Op} (t : Law T) (c : Cont T) (s : SCond T) :
    EDomain T (@PB M T) ∧ ∀ u : BN M, belowV T (PB T) u = basisI (PB T) (rawBasis True u) u :=
  basis_domain (PB_enr t) (PB_co t c) (PB_cone t c) (raw_join t True)
    fun _ _ h => pb_deep t c s h

def FJpos {X : Type} (R : RelU X) (B : Set X) : Set X :=
  {z | ∃ S : Set X, S.Nonempty ∧ S.Finite ∧ S ⊆ B ∧ Join0 R S z}

open Classical in
noncomputable def putI {X : Type} (R : RelU X) (B : Set X) (x : X) : X → U :=
  if ∀ y, R x y = ⊤ then fun y => R y x else coneV R (FJpos R B)

theorem put_eq {X : Type} {T : Op} {R : RelU X} (e : Enr T R) {B : Set X} {x : X}
    (j : Join0 R B x) : putI R B x = basisI R B x := by
  unfold putI basisI
  split
  · rfl
  rename_i q
  have b : B.Nonempty := by
    by_contra! k
    exact q fun y => (j y).mpr (by simp [k])
  funext y
  refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun z => ?_)
  · obtain ⟨S,_,a,i,m⟩ := z.property
    exact le_iSup_of_le (⟨z.val,S,a,i,m⟩ : FinJoins R B) le_rfl
  obtain ⟨S,a,i,m⟩ := z.property
  rcases S.eq_empty_or_nonempty with rfl|v
  · obtain ⟨w,h⟩ := b
    exact le_iSup_of_le (⟨w,{w},singleton_nonempty _,finite_singleton _,singleton_subset_iff.mpr h,
      by intro u;simp⟩ : FJpos R B) (e.mon ((m w).mpr (by simp)) y)
  exact le_iSup_of_le (⟨z.val,S,v,a,i,m⟩ : FJpos R B) le_rfl

def full_domain (a : Prop) := ∀ (M : Radius) (T : Op), Tri T → Cont T → SCond T →
    EDomain T (@PB M T) ∧ ∀ u : BN M, belowV T (PB T) u = putI (PB T) (rawBasis a u) u

theorem corrected_full : full_domain True := by
  intro M T b c s
  have t := b.law c
  refine ⟨(pb_domain t c s).1,fun u => ?_⟩
  rw [put_eq (PB_enr t) (raw_join t True u)]
  exact (pb_domain t c s).2 u

theorem min_s : SCond min := by
  refine slip_s min_law fun x y a _ h k => ?_
  rw [min_res,ite_eq_right h.not_ge] at k
  exact (min_le_left _ _).trans_lt k

theorem wing_end {M : Radius} {g : Wing M} (c : ContinuousAt g M.val) : g M.val = ⊥ := by
  apply bot_unique
  apply le_of_tendsto (c.mono_left (nhdsWithin_le_nhds (s:=Ioi M.val)))
  filter_upwards [self_mem_nhdsWithin] with y h
  exact (g.lo h).le

theorem endpoint_gap (M : Radius) (p : U) (h : ⊥ < p) (k : p < ⊤) :
    let u := startB (highest M)
    let w := startB (peg M M.val p)
    w ∈ rawBasis False u ∧ ¬ Below0 (PB min) w u ∧
    belowV min (PB min) u w = ⊥ ∧ putI (PB min) (rawBasis False u) u w = ⊤ := by
  intro u w
  have e := @PB_enr M _ min_law
  have a : w ∈ rawBasis False u :=
    Or.inl ⟨rfl,M.val,p,⟨(radius_lt M).le,le_rfl⟩,False.elim,h,
      k.trans_eq (highest_at le_rfl).symm,rfl⟩
  have wp : w.r M.val = p := by
    change peg M M.val p M.val = p
    rw [peg_val _ (radius_lt M),min_self,ite_eq_left le_rfl]
  let D : Set (BN M) := {z | z.l = highest M ∧ z.r M.val = ⊥}
  have v : DirectedR (PB min) D := by
    refine ⟨⟨bBot M,rfl,peg_support (radius_lt M) (radius_lt M)⟩,?_⟩
    rintro x ⟨xl,xr⟩ y ⟨yl,yr⟩
    refine ⟨startB (wmax x.r y.r),⟨rfl,?_⟩,(PB_top min_law).mpr
      ⟨xl.ge,fun _ => le_max_left _ _⟩,(PB_top min_law).mpr ⟨yl.ge,fun _ => le_max_right _ _⟩⟩
    exact max_eq_bot.mpr ⟨xr,yr⟩
  have z : rawBasis True u ⊆ D := by
    rintro _ (⟨_,r,q,i,c,_,m,rfl⟩|⟨l,_⟩)
    · have rlt : r < M.val := lt_of_le_of_ne i.2 (by
        rintro rfl
        exact not_lt_bot ((wing_end (c trivial)) ▸ m))
      exact ⟨rfl,peg_support rlt (radius_lt M)⟩
    exact (l rfl).elim
  have j : Join0 (PB min) D u := by
    refine fun x => ⟨fun b y d => e.trans ((PB_top min_law).mpr
      ⟨d.1.ge,le_highest _⟩) b,fun b => (raw_join min_law True u x).mpr fun y l => b y (z l)⟩
  have m (b : BN M) (d : b ∈ D) : PB min w b = ⊥ := by
    refine bot_unique ((min_le_right _ _).trans (iInf_le_of_le M.val ?_))
    change res min (w.r M.val) (b.r M.val) ≤ ⊥
    rw [wp,d.2,min_res,ite_eq_right h.not_ge]
  have no : ¬ Below0 (PB min) w u := by
    intro o
    obtain ⟨b,d,l⟩ := o D v u j (e.self u)
    exact bot_ne_top ((m b d).symm.trans l)
  refine ⟨a,no,bot_unique ?_,?_⟩
  · have q := below_bound (cone_directed e v)
      ((cone_colim e).mpr ((PB_co min_law min_cont).enhance e j)) u w
    rw [e.self,min_law.rt] at q
    exact q.trans (iSup_le fun i => (m i.val i.property).le)
  rw [put_eq e (raw_join min_law False u)]
  unfold basisI
  split
  · exact raw_upper min_law a
  exact cone_mem e (fj_single a)

theorem divide {T : Op} (t : Tri T) (c : Cont T) {x y : U} (p : y ≤ x) :
    ∃ a, T x a = y := by
  have k : Continuous (T x) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,_,e⟩ := intermediate_value_Icc (bot_le : (⊥ : U) ≤ ⊤) k.continuousOn
    (show y ∈ Icc (T x ⊥) (T x ⊤) by rw [t.zero',t.one]; exact ⟨bot_le,p⟩)
  exact ⟨a,e⟩

theorem idem_mul {T : Op} (t : Tri T) (c : Cont T) {e x : U} (k : T e e = e) :
    T e x = min e x := by
  rcases le_total x e with h|h
  · obtain ⟨a,rfl⟩ := divide t c h
    rw [← t.assoc,k,min_eq_right h]
  exact (le_antisymm (t.fst _ _) (k.ge.trans (t.mono le_rfl h))).trans (min_eq_left h).symm

noncomputable def fixAt (T : Op) (x : U) := sInf {e | T e x = x}

theorem fix_mul {T : Op} (t : Tri T) (c : Cont T) (x : U) : T (fixAt T x) x = x :=
  IsClosed.sInf_mem (s:={e | T e x = x}) ⟨⊤,t.unit x⟩
    (isClosed_eq (c.comp (continuous_id.prodMk continuous_const)) continuous_const)

theorem fix_le {T : Op} {x a : U} (k : T a x = x) : fixAt T x ≤ a :=
  sInf_le (s:={e | T e x = x}) k

theorem fix_idem {T : Op} (t : Tri T) (c : Cont T) (x : U) :
    T (fixAt T x) (fixAt T x) = fixAt T x :=
  le_antisymm (t.fst _ _) (fix_le (by rw [t.assoc,fix_mul t c,fix_mul t c]))

theorem slide {T : Op} (t : Tri T) (c : Cont T) {a b x : U}
    (k : T a x < x) (h : b < a) : ∃ p < x, T b x ≤ T a p := by
  have i : a < fixAt T x := lt_of_not_ge fun j =>
    k.not_ge ((fix_mul t c x).ge.trans (t.mono j le_rfl))
  have q : b < T (fixAt T x) a := by rw [idem_mul t c (fix_idem t c _),min_eq_right i.le];exact h
  obtain ⟨z,v,w⟩ := down t c.left q
  have u : T z x < x := lt_of_le_of_ne (t.snd _ _) fun l => v.not_ge (fix_le l)
  exact ⟨T z x,u,by rw [← t.assoc,t.comm a z];exact t.mono w.le le_rfl⟩

def OffDiag (T : Op) := ∀ p : U × U, p.1 ≠ p.2 → ContinuousAt (Function.uncurry (res T)) p

theorem s_joint {T : Op} (t : Law T) (c : Cont T) (s : SCond T) : OffDiag T := by
  rintro ⟨x,y⟩ h
  apply tendsto_order.mpr
  refine ⟨fun b u => ?_,fun b u => t.rUSC _ _ u⟩
  change b < res T x y at u
  rcases lt_or_gt_of_ne h with i|i
  · filter_upwards [isOpen_lt continuous_fst continuous_snd |>.mem_nhds i] with p k
    change b < res T p.1 p.2
    rw [t.rtop.mpr k.le]
    exact lt_top_of_lt u
  obtain ⟨a,w,v⟩ := exists_between u
  have m : T a x < x := (t.adj.mp v.le).trans_lt i
  obtain ⟨z,d,l⟩ := down t.toTri t.lc
    (show b < T (fixAt T x) a by
      have g := lt_of_not_ge fun j =>
        m.not_ge ((fix_mul t.toTri c x).ge.trans (t.mono j le_rfl))
      rw [idem_mul t.toTri c (fix_idem t.toTri c _),min_eq_right g.le];exact w)
  have g : T z x < x := lt_of_le_of_ne (t.snd _ _) fun j => d.not_ge (fix_le j)
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ y) with j|j
  · have vt : Continuous (fun p : U × U => T z p.1) :=
      c.comp (continuous_const.prodMk continuous_fst)
    filter_upwards [(vt.tendsto (x,y)).eventually (gt_mem_nhds g)] with p e
    refine l.trans_le (t.adj.mpr ?_)
    rw [t.comm z a,t.assoc]
    exact (t.mono le_rfl e.le).trans ((t.adj.mp v.le).trans (j.ge.trans bot_le))
  have q := s_slip t s x y a j i v
  have vt : Continuous (fun p : U × U => T a p.1) :=
    c.comp (continuous_const.prodMk continuous_fst)
  filter_upwards [(isOpen_lt vt continuous_snd).mem_nhds q] with p e
  exact w.trans_le (t.adj.mpr e.le)

theorem joint_s {T : Op} (h : OffDiag T) : SCond T := by
  intro x _ y j
  have k := h (x,y) (mem_Iio.mp j).ne'
  exact (k.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

def TestRight (T : Op) := ∀ (x y p : U), ⊥ < y → y < x → ⊥ < p → p < x →
    res T x y ≤ ⨆ z : Iio y, res T p z.val

theorem test_s {T : Op} (t : Law T) (c : Cont T) (h : TestRight T) : SCond T := by
  apply slip_s t
  intro x y b v w k
  obtain ⟨a,i,j⟩ := exists_between k
  obtain ⟨p,u,l⟩ := slide t.toTri c ((t.adj.mp j.le).trans_lt w) i
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ p) with rfl|m
  · rw [t.zero'] at l;exact l.trans_lt v
  obtain ⟨z,d⟩ := lt_iSup_iff.mp (j.trans_le (h x y p v w m u))
  exact l.trans_lt ((t.adj.mp d.le).trans_lt z.property)

theorem left_sup_u (x : U) : (⨆ a : Iio x, a.val) = x :=
  le_antisymm (iSup_le fun a => a.property.le) (le_of_forall_lt_imp_le_of_dense fun a p =>
    le_iSup_of_le (⟨a,p⟩ : Iio x) le_rfl)

theorem domain_test {X : Type} {T : Op} {R : RelU X} (e : Enr T R) (j : Conical T R)
    (m : Conical T (revR R)) (b : BaseContinuous R) (h : EDomain T R) (u v : U → X)
    (q : ∀ x y, R (u x) (u y) = res T x y) (r : ∀ x y, R (v x) (u y) ≤ res T x y)
    (w : ∀ x p, ⊥ < p → p < x → Below0 R (v p) (u x))
    (l : ∀ y, ⊥ < y → Join0 R (range fun z : Iio y => u z.val) (u y)) : TestRight T := by
  intro x y p ky _ kp a
  have d : DirectedR R (range fun z : Iio y => u z.val) := by
    refine ⟨⟨u ⊥,⟨⟨⊥,ky⟩,rfl⟩⟩,?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨t,rfl⟩
    exact ⟨u (max z.val t.val),⟨⟨_,max_lt (mem_Iio.mp z.property) (mem_Iio.mp t.property)⟩,rfl⟩,
      (q _ _).trans (e.law.rtop.mpr (le_max_left _ _)),
      (q _ _).trans (e.law.rtop.mpr (le_max_right _ _))⟩
  have a₁ : belowV T R (u x) (v p) = ⊤ := by
    rw [domain_below e j m b h]
    exact cone_mem e (w x p kp a)
  have s := (below_one e).mp a₁ _ (cone_directed e d) (u y)
    ((cone_colim e).mpr (j.enhance e (l _ ky)))
  rw [q,cone_family] at s
  exact s.trans (iSup_mono fun i => r p i.val)

theorem res_cone {T : Op} (t : Law T) : Conical T (res T) :=
  cones_form (res_enr t) fun _ f => ⟨_,t.rSup f⟩

theorem res_meet {T : Op} (t : Law T) : Conical T (revR (res T)) :=
  cones_form (res_enr t).rev fun _ f => ⟨_,t.rInf f⟩

theorem res_sep {T : Op} (t : Law T) : Sep (res T) :=
  fun _ _ h k => le_antisymm (t.rtop.mp h) (t.rtop.mp k)

theorem res_approx {T : Op} (t : Law T) (x : U) : BasisR (res T) (Iio x) x := by
  constructor
  · intro u h S _ z j p
    have v := join_same (res_enr t) (res_sep t) j (t.rSup fun i : S => i.val)
    have w := (mem_Iio.mp h).trans_le ((t.rtop.mp p).trans_eq v)
    obtain ⟨i,k⟩ := lt_iSup_iff.mp w
    exact ⟨_,i.property,t.rtop.mpr k.le⟩
  intro y
  simp only [t.rtop]
  exact ⟨fun q _ k => (mem_Iio.mp k).le.trans q,fun q =>
    le_of_forall_lt_imp_le_of_dense fun a h => q a h⟩

theorem res_domain {T : Op} (t : Law T) (s : SCond T) : EDomain T (res T) := by
  refine (basis_domain (res_enr t) (res_cone t) (res_meet t)
    (B:=fun x => Iio x) (fun x => (res_approx t x).2) ?_).1
  intro x p k
  refine below_probe (res_enr t) (res_meet t) fun S d z j b h => ?_
  have := d.1.to_subtype
  have v := join_same (res_enr t) (res_sep t) j (t.rSup fun i : S => i.val)
  obtain ⟨i,u⟩ := slip_sup t (s_slip t s) h (mem_Iio.mp k)
    ((t.comm _ _).le.trans ((t.mulres x z).trans_eq v))
  exact ⟨i.val,i.property,t.adj.mpr u⟩

noncomputable def flatB (M : Radius) (x : U) := startB (peg M M.val x)

noncomputable def halfB (M : Radius) (x : U) := startB (peg M 0 x)

theorem right_eval {M : Radius} {T : Op} (u v : BN M) (r : ℝ) :
    PB T u v ≤ res T (u.r r) (v.r r) := (min_le_right _ _).trans (iInf_le _ r)

theorem start_eq {M : Radius} {T : Op} (t : Law T) (f g : Wing M) :
    PB T (startB f) (startB g) = WR T f g := by
  change min (WR T (highest M) (highest M)) _ = _
  rw [(WR_enr t).self,min_eq_right le_top];rfl

theorem flat_eq {T : Op} (t : Law T) (M : Radius) (x y : U) :
    PB T (flatB M x) (flatB M y) = res T x y := by
  refine le_antisymm ((right_eval _ _ 0).trans_eq ?_) ?_
  · change res T (peg M M.val x 0) (peg M M.val y 0) = _
    rw [peg_zero,peg_zero]
  rw [flatB,flatB,start_eq t]
  apply peg_wr t
  rw [peg_val _ (radius_lt M),min_self,ite_eq_left le_rfl]
  exact t.adj.mp le_rfl

theorem half_le {T : Op} (M : Radius) (x y : U) :
    PB T (halfB M x) (flatB M y) ≤ res T x y := by
  refine (right_eval _ _ 0).trans_eq ?_
  change res T (peg M 0 x 0) (peg M M.val y 0) = _
  rw [peg_zero,peg_val _ (neg_lt_zero.mpr M.property),min_eq_left M.property.le,ite_eq_left le_rfl]

theorem flat_at {M : Radius} (x : U) : ContinuousAt (flatB M x).r 0 := by
  apply (continuousAt_const (y:=x)).congr
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr M.property) M.property] with y k
  change x = peg M M.val x y
  rw [peg_val _ k.1,min_self,ite_eq_left k.2.le]

theorem half_below {M : Radius} {T : Op} (t : Law T) (c : Cont T)
    (x p : U) (i : ⊥ < p) (j : p < x) : Below0 (PB T) (halfB M p) (flatB M x) :=
  (pb_basis t c _).1 (Or.inl ⟨rfl,0,p,⟨(neg_lt_zero.mpr M.property).le,M.property.le⟩,
    fun _ => flat_at x,i,j.trans_eq (peg_zero M x).symm,rfl⟩)

theorem flat_join {M : Radius} {T : Op} (t : Law T) (y : U) (_v : ⊥ < y) :
    Join0 (PB T) (range fun z : Iio y => flatB M z.val) (flatB M y) := by
  intro u
  constructor
  · rintro k _ ⟨z,rfl⟩
    exact (PB_enr t).trans ((flat_eq t M z.val y).trans (t.rtop.mpr z.property.le)) k
  intro k
  refine (PB_top t).mpr ⟨le_highest _,(peg_le le_rfl).mpr ?_⟩
  refine le_of_forall_lt_imp_le_of_dense fun p h => ?_
  exact (peg_le (M:=M) le_rfl).mp ((PB_top t).mp
    (k _ (mem_range_self (f:=fun z : Iio y => flatB M z.val) ⟨p,h⟩))).2

def IdemT (T : Op) (x : U) := T x x = x

noncomputable def floorT (T : Op) (x : U) := sSup {a | IdemT T a ∧ a ≤ x}

theorem floor_spec {T : Op} (t : Tri T) (c : Cont T) (x : U) :
    IdemT T (floorT T x) ∧ floorT T x ≤ x := by
  have q : IsClosed {a | IdemT T a} := isClosed_eq
    (c.comp (continuous_id.prodMk continuous_id)) continuous_id
  exact IsClosed.sSup_mem (s:={a | IdemT T a ∧ a ≤ x}) ⟨⊥,t.zero _,bot_le⟩
    (q.inter isClosed_Iic)

theorem le_floor {T : Op} {a x : U} (k : IdemT T a) (j : a ≤ x) : a ≤ floorT T x :=
  le_sSup (s:={e | IdemT T e ∧ e ≤ x}) ⟨k,j⟩

theorem le_fix {T : Op} (t : Tri T) (c : Cont T) (x : U) : x ≤ fixAt T x :=
  (fix_mul t c x).ge.trans (t.fst _ _)

theorem fix_id {T : Op} (t : Tri T) (c : Cont T) {x y : U}
    (i : IdemT T y) (h : x ≤ y) : fixAt T x ≤ y :=
  fix_le ((idem_mul t c i).trans (min_eq_right h))

structure Block (T : Op) (a b : U) : Prop where
  left : IdemT T a
  right : IdemT T b
  lt : a < b
  gap : ∀ z, a < z → z < b → ¬ IdemT T z

structure Rigid (T : Op) (a b : U) : Prop extends Block T a b where
  nz : ∀ x y, a < x → a < y → a < T x y

theorem non_id {T : Op} (t : Tri T) (c : Cont T) {x : U} (h : ¬ IdemT T x) :
    floorT T x < x ∧ x < fixAt T x := by
  obtain ⟨k,w⟩ := floor_spec t c x
  refine ⟨lt_of_le_of_ne w (fun z => h (z ▸ k)),
    lt_of_le_of_ne (le_fix t c x) fun z => h ?_⟩
  rw [z];exact fix_idem t c _

theorem non_block {T : Op} (t : Tri T) (c : Cont T) {x : U} (h : ¬ IdemT T x) :
    Block T (floorT T x) (fixAt T x) := by
  obtain ⟨i,j⟩ := non_id t c h
  refine ⟨(floor_spec t c x).1,fix_idem t c _,i.trans j,fun y k w u => ?_⟩
  rcases le_total y x with v|v
  · exact k.not_ge (le_floor u v)
  exact w.not_ge (fix_id t c u v)

theorem block_strict {T : Op} (t : Law T) (_c : Cont T) (s : SCond T)
    {a b : U} (h : Block T a b) (k : ⊥ < a) : Rigid T a b := by
  refine ⟨h,fun x y i j => lt_of_not_ge fun m => ?_⟩
  obtain ⟨u,l,n⟩ := exists_between i
  have q := s_slip t s y a u k j (n.trans_le (t.adj.mpr m))
  exact q.not_ge (h.left.ge.trans (t.mono l.le j.le))

def ProductOn (T : Op) (a b : U) :=
  ∃ f : U → U, StrictMono f ∧ range f = Icc a b ∧ ∀ x y, T (f x) (f y) = f (prodU x y)

def ProductBlocks (T : Op) := ∀ x : U, ¬ IdemT T x → ⊥ < floorT T x →
  ProductOn T (floorT T x) (fixAt T x)

theorem prod_above {x y : U} (i : ⊥ < x) (j : ⊥ < y) : ⊥ < prodU x y :=
  mul_pos (show 0 < x.val from i) (show 0 < y.val from j)

theorem prod_block : Rigid prodU ⊥ ⊤ := by
  refine ⟨⟨prod_tri.zero _,prod_tri.one _,bot_lt_top,fun z p q e => ?_⟩,
    fun _ _ i j => prod_above i j⟩
  have k : z.val * z.val = z.val := congrArg Subtype.val e
  exact (mul_lt_of_lt_one_right (show 0 < z.val from p) (show z.val < 1 from q)).ne k

theorem product_nz {T : Op} {a b : U} (h : ProductOn T a b) (j : a < b)
    {x y : U} (u : x ∈ Ioc a b) (v : y ∈ Ioc a b) : a < T x y := by
  obtain ⟨f,k,w,t⟩ := h
  have l : a ≤ f ⊥ := (show f ⊥ ∈ Icc a b by rw [← w];exact mem_range_self _).1
  have e : f ⊥ ≤ a := by
    obtain ⟨r,rfl⟩ := show a ∈ range f by rw [w];exact ⟨le_rfl,j.le⟩
    exact k.monotone bot_le
  obtain ⟨p,rfl⟩ := show x ∈ range f by rw [w];exact ⟨u.1.le,u.2⟩
  obtain ⟨q,rfl⟩ := show y ∈ range f by rw [w];exact ⟨v.1.le,v.2⟩
  rw [t]
  exact l.trans_lt (k (prod_above (k.lt_iff_lt.mp (e.trans_lt u.1))
    (k.lt_iff_lt.mp (e.trans_lt v.1))))

theorem products_s {T : Op} (t : Law T) (c : Cont T) (g : ProductBlocks T) : SCond T := by
  apply slip_s t
  intro x y a v w k
  let r := res T x y
  have l : T r x ≤ y := t.adj.mp le_rfl
  by_contra! m
  have i : T a x = y := le_antisymm ((t.mono k.le le_rfl).trans l) m
  have n : T r x = y := le_antisymm l (m.trans (t.mono k.le le_rfl))
  have j : y < r := (m.trans (t.fst _ _)).trans_lt k
  obtain ⟨d,e⟩ := divide t.toTri c k.le
  have p : T d y = y := by
    conv_lhs => rw [← n,← t.assoc,t.comm d r,e]
    exact i
  have u : fixAt T y < r := by
    by_contra! z
    have q : r ≤ T r d := by
      rw [t.comm]
      refine le_trans ?_ (t.mono (fix_le p) le_rfl)
      rw [idem_mul t.toTri c (fix_idem t.toTri c _),min_eq_right z]
    exact k.not_ge (q.trans_eq e)
  have b : fixAt T y < x := by
    by_contra! z
    have q : x ≤ T r x := by
      refine le_trans ?_ (t.mono u.le le_rfl)
      rw [idem_mul t.toTri c (fix_idem t.toTri c _),min_eq_right z]
    exact w.not_ge (q.trans l)
  have z : fixAt T y = y :=
    le_antisymm ((fix_idem t.toTri c y).ge.trans ((t.mono u.le b.le).trans l))
      (le_fix t.toTri c y)
  have iy : IdemT T y := (congrArg (fun a => IdemT T a) z).mp (fix_idem t.toTri c y)
  have f : floorT T x = y := by
    have o := floor_spec t.toTri c x
    have q : min (floorT T x) r ≤ y := by
      rw [← idem_mul t.toTri c o.1]
      exact (t.mono o.2 le_rfl).trans (t.mulres _ _)
    exact le_antisymm ((min_le_iff.mp q).resolve_right j.not_ge) (le_floor iy w.le)
  have ix : ¬ IdemT T x := fun h =>
    w.not_ge ((le_floor h le_rfl).trans_eq f)
  have rx : r < fixAt T x := lt_of_not_ge fun h =>
    w.not_ge ((fix_mul t.toTri c x).ge.trans ((t.mono h le_rfl).trans l))
  have o := g x ix (v.trans_eq f.symm)
  rw [f] at o
  exact (product_nz o (j.trans rx) (x:=r) (y:=x) ⟨j,rx.le⟩ ⟨w,le_fix t.toTri c x⟩).not_ge l

theorem Block.decrease {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {x z : U} (m : a < x) (i : z < b) : T z x < x := by
  refine lt_of_le_of_ne (t.snd _ _) fun q => ?_
  exact h.gap _ (m.trans_le (le_fix t c x)) ((fix_le q).trans_lt i) (fix_idem t c _)

theorem Block.root {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {x : U} (k : x ∈ Ioo a b) : ∃ y ∈ Ioo a b, T y y = x := by
  have q : Continuous (fun y => T y y) := c.comp (continuous_id.prodMk continuous_id)
  obtain ⟨y,v,u⟩ := intermediate_value_Icc h.lt.le q.continuousOn
    (show x ∈ Icc (T a a) (T b b) from ⟨h.left.le.trans k.1.le,k.2.le.trans h.right.ge⟩)
  exact ⟨y,⟨k.1.trans_le (u.ge.trans (t.fst _ _)),lt_of_le_of_ne v.2 (by
    rintro rfl;exact k.2.ne (u.symm.trans h.right))⟩,u⟩

theorem Block.roots {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    (x : U) (i : a < x) (j : x < b) :
    ∃ f : ℕ → U, f 0 = x ∧ (∀ i, f i ∈ Ioo a b) ∧ (∀ i, T (f (i+1)) (f (i+1)) = f i) ∧
      (⨆ i, f i) = b := by
  choose g d using (show ∀ x : Ioo a b, ∃ y : Ioo a b, T y.val y.val = x.val by
    intro x
    obtain ⟨y,i,j⟩ := h.root t c x.property
    exact ⟨⟨y,i⟩,j⟩)
  let v : ℕ → Ioo a b := Nat.rec ⟨x,i,j⟩ fun _ y => g y
  let f n := (v n).val
  have r (n : ℕ) : T (f (n+1)) (f (n+1)) = f n := d (v n)
  refine ⟨f,rfl,fun n => (v n).property,r,?_⟩
  let y := ⨆ n, f n
  have w : y ≤ b := iSup_le fun n => (v n).property.2.le
  have m : a < y := i.trans_le (le_iSup f 0)
  refine lt_or_eq_of_le w |>.resolve_left fun k => h.gap _ m k
    (le_antisymm (t.fst _ _) (iSup_le fun n => ?_))
  exact (r n).ge.trans (t.mono (le_iSup f (n+1)) (le_iSup f (n+1)))

noncomputable def iterT (T : Op) (b z : U) : ℕ → U
  | 0 => b
  | n + 1 => T z (iterT T b z n)

theorem iterT_bound {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T)
    {z : U} (k : a < z) (n : ℕ) : iterT T b z n ∈ Ioc a b := by
  induction n with
  | zero => exact ⟨h.lt,le_rfl⟩
  | succ n s => exact ⟨h.nz _ _ k s.1,(t.snd _ _).trans s.2⟩

theorem iterT_box {T : Op} {a b : U} (h : Block T a b) (t : Tri T)
    {z : U} (k : a < z) (n : ℕ) : iterT T b z n ∈ Icc a b := by
  induction n with
  | zero => exact ⟨h.lt.le,le_rfl⟩
  | succ n s => exact ⟨h.left.ge.trans (t.mono k.le s.1),(t.snd _ _).trans s.2⟩

theorem iterT_add {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : a < z) (n m : ℕ) :
    iterT T b z (n+m) = T (iterT T b z n) (iterT T b z m) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,iterT,idem_mul t c h.right,min_eq_right (iterT_box h t k _).2]
  | succ n s => rw [Nat.succ_add,iterT,iterT,t.assoc,s]

theorem iterT_twice {T : Op} (t : Tri T) {z w b : U} (r : T w w = z) (k : ℕ) :
    iterT T b z k = iterT T b w (k*2) := by
  induction k with
  | zero => rfl
  | succ n v =>
    rw [Nat.succ_mul]
    change T z (iterT T b z n) = T w (T w (iterT T b w (n*2)))
    rw [← t.assoc,r,v]

theorem iterT_anti {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) : StrictAnti (iterT T b z) :=
  strictAnti_nat_of_succ_lt fun n => h.toBlock.decrease t c (iterT_bound h t k.1 n).1 k.2

theorem iterT_limit {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) : (⨅ n, iterT T b z n) = a := by
  let y := ⨅ n, iterT T b z n
  refine le_antisymm (le_of_not_gt fun e => (h.decrease t c e k.2).not_ge ?_)
    (le_iInf fun i => (iterT_box h t k.1 i).1)
  rw [c.inf_nonempty t]
  exact le_iInf fun i => iInf_le (iterT T b z) (i+1)

abbrev PairN := ℕ × ℕ

def sumN (i j : PairN) : PairN := (i.1 + j.1, i.2 * 2^j.1 + j.2 * 2^i.1)

def beforeN (i j : PairN) : Prop := j.2 * 2^i.1 ≤ i.2 * 2^j.1

structure Scale (T : Op) (a b : U) (f : PairN → U) (rel : PairN → PairN → Prop) : Prop where
  mem : ∀ i, f i ∈ Icc a b
  order : ∀ i j, f i ≤ f j ↔ rel i j
  add : ∀ i j, T (f i) (f j) = f (sumN i j)
  dense : ∀ x y : U, a ≤ x → x < y → y ≤ b → ∃ i, x < f i ∧ f i < y

theorem make_scale {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ∃ f : PairN → U, Scale T a b f beforeN := by
  obtain ⟨x,i,j⟩ := exists_between h.lt
  obtain ⟨g,_,m,q,e⟩ := h.toBlock.roots t c x i j
  let f : PairN → U := fun i => iterT T b (g i.1) i.2
  have d (n k r : ℕ) : iterT T b (g n) k = iterT T b (g (n+r)) (k*2^r) := by
    induction r with
    | zero => rw [pow_zero,mul_one,Nat.add_zero]
    | succ r v =>
      rw [v,pow_succ,← mul_assoc,← Nat.add_assoc]
      exact iterT_twice t (q _) _
  refine ⟨f,fun i => iterT_box h.toBlock t (m _).1 _,?_,?_,?_⟩
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change iterT T b (g n) k ≤ iterT T b (g r) w ↔ _
    rw [d n k r,d r w n,Nat.add_comm r n,(iterT_anti h t c (m _)).le_iff_ge]
    rfl
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change T (iterT T b (g n) k) (iterT T b (g r) w) = _
    rw [d n k r,d r w n,Nat.add_comm r n,← iterT_add h.toBlock t c (m _).1]
    rfl
  intro x y l v w
  have p : x < T (⨆ n, g n) y := by
    rw [e,idem_mul t c h.right,min_eq_right w];exact v
  rw [lc_sup t c.left] at p
  obtain ⟨n,k⟩ := lt_iSup_iff.mp p
  obtain ⟨u,i⟩ := iInf_lt_iff.mp ((iterT_limit h.toBlock t c (m n)).trans_lt (l.trans_lt v))
  have j : ∃ r, iterT T b (g n) r < y := ⟨u,i⟩
  have r := Nat.find_spec j
  obtain ⟨o,s⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find j ≠ 0 from by
    intro z;rw [z] at r;exact w.not_gt r)
  have a' := le_of_not_gt (Nat.find_min j (show o < Nat.find j by rw [s];exact Nat.lt_succ_self _))
  rw [s] at r
  exact ⟨(n,o+1),k.trans_le (t.mono le_rfl a'),r⟩

noncomputable def extendS (c : U) (f g : PairN → U) (x : U) : U :=
  max c (⨆ i, ⨆ _ : f i ≤ x, g i)

theorem extend_mono {c : U} {f g : PairN → U} : Monotone (extendS c f g) := by
  intro x y w
  exact max_le_max le_rfl (iSup_mono fun i => iSup_le fun p =>
    le_iSup_of_le (p.trans w) le_rfl)

theorem extend_mem {S : Op} {c d : U} {f g : PairN → U} {rel : PairN → PairN → Prop} (q : Scale S c d g rel)
    (x : U) : extendS c f g x ∈ Icc c d :=
  ⟨le_max_left _ _,max_le ((q.mem (0,0)).1.trans (q.mem _).2)
    (iSup_le fun i => iSup_le fun _ => (q.mem i).2)⟩

theorem extend_grid {T S : Op} {a b c d : U} {f g : PairN → U}
    {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) (i : PairN) :
    extendS c f g (f i) = g i :=
  le_antisymm (max_le (q.mem i).1 (iSup_le fun j => iSup_le fun h =>
    (q.order j i).mpr ((p.order j i).mp h)))
    (le_max_of_le_right (le_iSup₂_of_le i le_rfl le_rfl))

theorem extend_lt {T S : Op} {a b c d : U} {f g : PairN → U}
    {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) {x y : U} (k : a ≤ x) (h : x < y) (l : y ≤ b) :
    extendS c f g x < extendS c f g y := by
  obtain ⟨i,u,v⟩ := p.dense _ _ k h l
  obtain ⟨j,w,z⟩ := p.dense _ _ (p.mem i).1 v l
  refine lt_of_le_of_lt (extend_mono u.le) (lt_of_lt_of_le ?_ (extend_mono z.le))
  rw [extend_grid p q,extend_grid p q]
  exact lt_of_not_ge fun t => w.not_ge ((p.order j i).mpr ((q.order j i).mp t))

theorem extend_inv {T S : Op} {a b c d : U} {f g : PairN → U}
    {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) {x : U} (k : x ∈ Icc a b) :
    extendS a g f (extendS c f g x) = x := by
  have m : Monotone (fun x => extendS a g f (extendS c f g x)) := extend_mono.comp extend_mono
  have v (i) : extendS a g f (extendS c f g (f i)) = f i := by
    rw [extend_grid p q,extend_grid q p]
  have w := extend_mem (f:=g) p (extendS c f g x)
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨i,l,n⟩ := p.dense _ _ k.1 h w.2
    exact n.not_ge ((m l.le).trans_eq (v i))
  obtain ⟨i,l,n⟩ := p.dense _ _ w.1 h k.2
  exact l.not_ge ((v i).ge.trans (m n.le))

theorem extend_mul_le {T S : Op} {a b c d : U} {f g : PairN → U}
    (t : Tri T) (s : Law S) {rel : PairN → PairN → Prop} (p : Scale T a b f rel) (q : Scale S c d g rel) (x y : U) :
    S (extendS c f g x) (extendS c f g y) ≤ extendS c f g (T x y) := by
  let l := extendS c f g (T x y)
  have k : c ≤ l := le_max_left _ _
  unfold extendS
  rw [(show Monotone (fun v => S v (max c _)) from
    fun _ _ h => s.mono h le_rfl).map_max]
  refine max_le ((s.fst _ _).trans k) ?_
  rw [lc_sup s.toTri s.lc]
  refine iSup_le fun i => ?_
  rw [lc_sup s.toTri s.lc]
  refine iSup_le fun h => ?_
  rw [(show Monotone (S (g i)) from fun _ _ v => s.mono le_rfl v).map_max]
  refine max_le ((s.snd _ _).trans k) ?_
  rw [lc_sup' s.toTri s.lc]
  refine iSup_le fun j => ?_
  rw [lc_sup' s.toTri s.lc]
  refine iSup_le fun m => ?_
  rw [q.add,← extend_grid p q]
  exact extend_mono ((p.add _ _).ge.trans (t.mono h m))

theorem product_rep {T : Op} {a b : U} (h : Rigid T a b) (t : Tri T) (c : Cont T) :
    ProductOn T a b := by
  obtain ⟨f,p⟩ := make_scale prod_block prod_tri prod_cont
  obtain ⟨g,q⟩ := make_scale h t c
  refine ⟨extendS a f g,fun _ _ k => extend_lt p q bot_le k le_top,?_,fun x y =>
    le_antisymm (extend_mul_le prod_tri (t.law c) p q x y) ?_⟩
  · refine Set.Subset.antisymm ?_ fun x k => ⟨_,extend_inv q p k⟩
    rintro _ ⟨x,rfl⟩
    exact extend_mem q x
  have w := extend_mul_le t (prod_tri.law prod_cont) q p (extendS a f g x) (extendS a f g y)
  rw [extend_inv p q (show x ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩),
    extend_inv p q (show y ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩)] at w
  have k : T (extendS a f g x) (extendS a f g y) ∈ Icc a b :=
    ⟨h.left.ge.trans (t.mono (extend_mem q x).1 (extend_mem q y).1),
      (t.fst _ _).trans (extend_mem q x).2⟩
  exact (extend_mono w).trans_eq (extend_inv q p k)

theorem s_products {T : Op} (t : Law T) (c : Cont T) (s : SCond T) : ProductBlocks T :=
  fun _ k j => product_rep (block_strict t c s (non_block t.toTri c k) j) t.toTri c

def claim_19 : Prop := ∀ T : Op, Tri T → Cont T →
    (ProductBlocks T ↔ OffDiag T) ∧ (OffDiag T ↔ SCond T)

theorem prove_claim_19 : claim_19 := by
  intro T a c
  have t := a.law c
  exact ⟨⟨fun k => s_joint t c (products_s t c k),fun k => s_products t c (joint_s k)⟩,
    ⟨joint_s,s_joint t c⟩⟩

def claim_20 : Prop := ∀ T : Op, Tri T → Cont T → (EContinuous T (res T) ↔ SCond T)

theorem prove_claim_20 : claim_20 := by
  intro T a c
  have t := a.law c
  have e := res_enr t
  have j := res_cone t
  have m := res_meet t
  have b := (basis_base e (j.ordinary e) (res_approx t)).2
  refine ⟨fun h => test_s t c (domain_test e j m b ⟨both_yoneda e j m,h⟩ id id
    (fun _ _ => rfl) (fun _ _ => le_rfl) (fun x _ _ k => (res_approx t x).1 k) ?_),
    fun h => (res_domain t h).2⟩
  intro y _
  apply JoinR.base
  apply join_family.mpr
  intro z
  rw [← t.rSup]
  exact congrArg (fun a => res T a z) (left_sup_u _).symm

def claim_21 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → StructureR T (@WR M T)

theorem prove_claim_21 : claim_21 := by
  intro M T a c
  have t := a.law c
  exact ⟨WR_enr t,WR_sep t,WR_cone t c,WR_cocone t⟩

def claim_22 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    BaseDomain (@WR M T) ∧ (∀ f g : Wing M, WR T f g = ⊤ ↔ f ≤ g) ∧
    ∀ (f : Wing M) (p : U) (r : ℝ), ⊥ < p → p < ⊤ → r ∈ Icc (-M.val) M.val →
      ContinuousAt f r → (Below0 (WR T) (peg M r p) f ↔ p < f r)

theorem prove_claim_22 : claim_22 := by
  intro M T a c
  have t := a.law c
  exact ⟨basis_base (WR_enr t) ((WR_cone t c).ordinary (WR_enr t)) (wr_basis t c),
    fun _ _ => WR_top t,fun _ _ _ j k i v => ⟨wr_necessary t c i j k,wr_below t c v⟩⟩

def claim_23 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → SCond T →
    ∀ (f : Wing M) (r : ℝ) (p : U), ContinuousAt f r → p < f r →
      belowV T (WR T) f (peg M r p) = ⊤

theorem prove_claim_23 : claim_23 := fun _ _ a c s _ _ _ => wr_deep (a.law c) c s

def claim_24 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Conical T R → ∀ (x : X) (S : Set X), S.Finite → (∀ y ∈ S, belowV T R x y = ⊤) →
      ∀ z, Join0 R S z → belowV T R x z = ⊤

theorem prove_claim_24 : claim_24 := finite_deep

def claim_25 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → ∀ f : Wing M,
    ForwardIdeal (WR T) (basisI (WR T) (rightB f) f) ∧ Colim T (WR T) (basisI (WR T) (rightB f) f) f

theorem prove_claim_25 : claim_25 :=
  fun _ _ a c f => basis_ideal (WR_enr (a.law c)) (WR_cone (a.law c) c) (wr_basis (a.law c) c f).2

def claim_26 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → SCond T →
    EDomain T (@WR M T) ∧ ∀ f : Wing M, belowV T (WR T) f = basisI (WR T) (rightB f) f

theorem prove_claim_26 : claim_26 := by
  intro M T a c s
  have t := a.law c
  refine basis_domain (WR_enr t) (WR_cone t c) (WR_cocone t)
    (fun f => (wr_basis t c f).2) ?_
  rintro _ _ ⟨_,_,_,k,_,u,rfl⟩
  exact wr_deep t c s k u

def claim_27 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    StructureR T (revR (@WR M T)) ∧ ∀ (f g : Wing M),
      revR (WR T) f g = subV T (reflect g) (reflect f)

theorem prove_claim_27 : claim_27 := by
  intro M T a c
  have t := a.law c
  exact ⟨⟨(WR_enr t).rev,(WR_sep t).rev,WR_cocone t,WR_cone t c⟩,
    fun g f => (reflect_sub T f g).symm⟩

def claim_28 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    BaseDomain (revR (@WR M T)) ∧
    (∀ f g : Wing M, revR (WR T) f g = ⊤ ↔ reflect g ≤ reflect f) ∧
    ∀ (f : Wing M) (p : U) (r : ℝ), ⊥ < p → p < ⊤ → r ∈ Icc (-M.val) M.val →
      ContinuousAt (reflect f) r →
      (Below0 (revR (WR T)) (hood M (-r) p) f ↔ reflect f r < p)

theorem prove_claim_28 : claim_28 := by
  intro M T a c
  have t := a.law c
  exact ⟨basis_base (WR_enr t).rev ((WR_cocone t).ordinary (WR_enr t).rev) (wl_basis t),
    fun _ _ => (WR_top t).trans mirror_le.symm,
    fun _ _ _ j k i v => ⟨wl_necessary t (mirror_box i) j k (mirror_cont.mp v),wl_below t⟩⟩

def claim_29 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → SCond T →
    ∀ (f : Wing M) (r : ℝ) (p : U), ContinuousAt (reflect f) r → reflect f r < p →
      belowV T (revR (WR T)) f (hood M (-r) p) = ⊤

theorem prove_claim_29 : claim_29 :=
  fun _ _ a c _ _ _ _ _ => wl_deep (a.law c) c

def claim_30 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → ∀ f : Wing M,
    ForwardIdeal (revR (WR T)) (basisI (revR (WR T)) (leftB f) f) ∧
    Colim T (revR (WR T)) (basisI (revR (WR T)) (leftB f) f) f

theorem prove_claim_30 : claim_30 := fun _ _ a c f =>
  basis_ideal (WR_enr (a.law c)).rev (WR_cocone (a.law c)) (wl_basis (a.law c) f).2

def claim_31 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → SCond T →
    EDomain T (revR (@WR M T)) ∧ ∀ f : Wing M,
      belowV T (revR (WR T)) f = basisI (revR (WR T)) (leftB f) f

theorem prove_claim_31 : claim_31 := fun _ _ a c _ => left_domain (a.law c) c

def claim_32 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    BaseDomain (@PB M T) ∧ ∀ u v : BN M,
    PB T u v = ⊤ ↔ reflect v.l ≤ reflect u.l ∧ u.r ≤ v.r

theorem prove_claim_32 : claim_32 := by
  intro M T a c
  have t := a.law c
  exact ⟨basis_base (PB_enr t) ((PB_co t c).ordinary (PB_enr t)) (pb_basis t c),
    fun _ _ => (PB_top t).trans (and_congr_left' mirror_le.symm)⟩

def claim_33 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T → ∀ u : BN M, ∀ a : Prop,
    ForwardIdeal (PB T) (putI (PB T) (rawBasis a u) u) ∧ Colim T (PB T) (putI (PB T) (rawBasis a u) u) u

theorem prove_claim_33 : claim_33 := by
  intro M T b c u a
  have t := b.law c
  rw [put_eq (PB_enr t) (raw_join t a u)]
  exact basis_ideal (PB_enr t) (PB_co t c) (raw_join t a u)

def claim_34 : Prop := full_domain False

theorem refute_claim_34 : ¬ claim_34 := by
  intro b
  let M : Radius := ⟨1,zero_lt_one⟩
  obtain ⟨p,h,k⟩ := exists_between (bot_lt_top : (⊥ : U) < ⊤)
  obtain ⟨_,_,i,j⟩ := endpoint_gap M p h k
  exact bot_ne_top (i.symm.trans ((congrFun ((b M min min_tri min_cont min_s).2 _) _).trans j))

def claim_35 : Prop := ∀ (T : Op) (X Y : Type) (R : RelU X) (S : RelU Y),
    Enr T R → Enr T S → ∀ (f : X → Y) (g : Y → X),
    ((EF R S f ∧ EF S R g ∧ UnitCounit R S f g) ↔
      (EF R S f ∧ EF S R g ∧ ∀ x y, S (f x) y = ⊤ ↔ R x (g y) = ⊤)) ∧
    ((EF R S f ∧ EF S R g ∧ UnitCounit R S f g) ↔ ∀ x y, S (f x) y = R x (g y))

theorem prove_claim_35 : claim_35 := by
  intro T X Y R S r s f g
  have eq (h : EF R S f ∧ EF S R g ∧ UnitCounit R S f g) (x y) :
      S (f x) y = R x (g y) :=
    le_antisymm ((h.2.1 _ _).trans (r.ant (h.2.2.1 x) _))
      ((h.1 _ _).trans (s.mon (h.2.2.2 y) _))
  refine ⟨⟨fun h => ⟨h.1,h.2.1,fun x y => by rw [eq h]⟩,fun h =>
    ⟨h.1,h.2.1,fun x => (h.2.2 x _).mp (s.self _),fun y => (h.2.2 _ y).mpr (r.self _)⟩⟩,
    ⟨eq,fun h => ?_⟩⟩
  have a (x) := (h x (f x)).symm.trans (s.self _)
  have b (y) := (h (g y) y).trans (r.self _)
  refine ⟨fun x y => ?_,fun x y => ?_,a,b⟩
  · rw [h];exact r.mon (a y) x
  rw [← h];exact s.ant (b x) y

def claim_36 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Conical T R → Conical T (revR R) →
    (∀ S, IdealR R S → ForwardIdeal R (coneV R S)) ∧
    (∀ f, ForwardIdeal R f → IdealR R (OneSet f)) ∧
    ∀ S, IdealR R S → ∀ f, ForwardIdeal R f →
      (subV T (coneV R S) f = ⊤ ↔ S ⊆ OneSet f)

theorem prove_claim_36 : claim_36 := fun _ _ _ e j m =>
  ⟨fun _ h => cone_directed e h.1,fun _ h => h.oneideal e j m,fun _ _ _ h =>
    (sub_top e.law).trans (cone_iff e (h.wt e))⟩

def claim_37 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R → Sep R →
  Conical T R → Conical T (revR R) → ∀ f, Wt T R f →
    (ForwardIdeal R f ↔ ∃ S, IdealR R S ∧ f = coneV R S) ∧
    (ForwardIdeal R f → ∃ z, Colim T R f z ∧ Join0 R (OneSet f) z)

theorem prove_claim_37 : claim_37 := by
  intro X T R e _ j m f _
  refine ⟨⟨fun h => ⟨_,h.oneideal e j m,h.core e m⟩,?_⟩,fun h => ?_⟩
  · rintro ⟨S,k,rfl⟩;exact cone_directed e k.1
  obtain ⟨z,c⟩ := h.has e (both_yoneda e j m)
  exact ⟨z,c,(h.join e m c).base⟩

def claim_38 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R → Sep R →
    Conical T R → Conical T (revR R) → BaseDomain R →
    (EDomain T R ↔ BelowFormula T R) ∧ (BelowFormula T R ↔ DFunctor T R)

theorem prove_claim_38 : claim_38 := by
  intro X T R e _ j m b
  have u := domain_formula e j m b.2
  have v := formula_functor e j b.2
  have w := functor_domain e j m b.2
  exact ⟨⟨u,w ∘ v⟩,⟨v,u ∘ w⟩⟩

def claim_39 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    (EDomain T (@PB M T) ↔ SCond T)

theorem prove_claim_39 : claim_39 := by
  intro M T a c
  have t := a.law c
  exact ⟨fun h => test_s t c (domain_test (PB_enr t) (PB_co t c) (PB_cone t c)
    (prove_claim_32 M T a c).1.2 h (flatB M) (halfB M) (flat_eq t M) (half_le M)
    (half_below t c) (flat_join t)),fun h => (pb_domain t c h).1⟩

def claim_40 : Prop := ∀ (T : Op), Law T →
    ∃! R : Op, ∀ x y z, T x y ≤ z ↔ y ≤ R x z

theorem prove_claim_40 : claim_40 := by
  intro T t
  exact ⟨res T,fun _ _ _ => t.gc.symm,fun R h => funext fun x => funext fun z =>
    eq_of_forall_le_iff fun y => (h x y z).symm.trans t.gc.symm⟩

def claim_41 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Enr T (revR R) ∧ (∀ x, R x x = ⊤) ∧
    (∀ x y z, R x y = ⊤ → R y z = ⊤ → R x z = ⊤) ∧
    (Sep R ↔ ∀ x y, R x y = ⊤ → R y x = ⊤ → x = y)

theorem prove_claim_41 : claim_41 :=
  fun _ _ _ e => ⟨e.rev,e.self,fun _ _ _ => e.trans,Iff.rfl⟩

def claim_42 : Prop := ∀ T : Op, Law T → Enr T (res T) ∧ Sep (res T) ∧
    Enr T (revR (res T)) ∧ Sep (revR (res T)) ∧
    ∀ X : Type, Enr T (@subV X T) ∧ Sep (@subV X T)

theorem prove_claim_42 : claim_42 := fun _ t =>
  ⟨res_enr t,res_sep t,(res_enr t).rev,(res_sep t).rev,
    fun _ => ⟨sub_enr t,fun _ _ h k => le_antisymm ((sub_top t).mp h) ((sub_top t).mp k)⟩⟩

def Weighted {X : Type} (T : Op) (R : RelU X) := {f : X → U // Wt T R f}

noncomputable def homW {X : Type} (T : Op) (R : RelU X) (f g : Weighted T R) :=
  subV T f.val g.val

theorem win_enr {X : Type} {T : Op} {R : RelU X} (t : Law T) : Enr T (homW T R) :=
  ⟨t,fun f => (sub_enr t).self f.val,fun f g h => (sub_enr t).comp f.val g.val h.val⟩

def claim_43 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Enr T (homW T R) ∧ Enr T (revR (homW T (revR R)))

theorem prove_claim_43 : claim_43 := fun _ _ _ e => ⟨win_enr e.law,(win_enr e.law).rev⟩

def claim_44 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R → ∀ f x y,
    (Colim T R f x → Colim T R f y → R x y = ⊤ ∧ R y x = ⊤) ∧
    (Colim T (revR R) f x → Colim T (revR R) f y → R x y = ⊤ ∧ R y x = ⊤)

theorem prove_claim_44 : claim_44 :=
  fun _ _ _ e _ _ _ => ⟨fun h k => h.equiv k e,fun h k => k.equiv h e.rev⟩

theorem weighted_rep {X : Type} {T : Op} {R : RelU X} (e : Enr T R) (a : U) (x : X) :
    Wt T R (fun y => T a (R y x)) ∧
    ∀ z, Tns T R a x z ↔ Colim T R (fun y => T a (R y x)) z := by
  refine ⟨fun u v => ?_,fun z => forall_congr' fun y => ?_⟩
  · change T (T a (R v x)) (R u v) ≤ _
    rw [e.law.assoc,e.law.comm (R v x)]
    exact e.law.mono le_rfl (e.comp _ _ _)
  simp only [subV,e.law.cast]
  rw [← e.law.rInf]
  exact iff_of_eq (congrArg (fun b => R z y = res T a b) (sub_yoneda e (Wt.of_fun e y) x).symm)

def claim_45 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R → ∀ a x,
    (Wt T R (fun y => T a (R y x)) ∧
      ∀ z, Tns T R a x z ↔ Colim T R (fun y => T a (R y x)) z) ∧
    (Wt T (revR R) (fun y => T a (R x y)) ∧
      ∀ z, Tns T (revR R) a x z ↔ Colim T (revR R) (fun y => T a (R x y)) z)

theorem prove_claim_45 : claim_45 :=
  fun _ _ _ e a x => ⟨weighted_rep e a x,weighted_rep e.rev a x⟩

def claim_46 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    (YComplete R ↔ ∀ f, ForwardIdeal R f → ∃ x, Colim T R f x) ∧
    ∀ (I : Type) [Preorder I] [Nonempty I] [IsDirectedOrder I] (u : I → X) x y,
      YLim R u x → YLim R u y → (R x y = ⊤ ∧ R y x = ⊤) ∧ (Sep R → x = y)

theorem prove_claim_46 : claim_46 := by
  intro X T R e
  refine ⟨⟨fun h _ k => k.has e h,?_⟩,?_⟩
  · intro h I _ _ _ u k
    obtain ⟨z,l⟩ := h _ (show ForwardIdeal R (netV R u) from
      ⟨I,inferInstance,inferInstance,inferInstance,u,k,rfl⟩)
    exact ⟨z,((prove_claim_4 X I T R e u k).2 z).mpr l⟩
  intro I _ _ _ u x y h k
  have l := (h y).trans ((k y).symm.trans (e.self y))
  have m := (k x).trans ((h x).symm.trans (e.self x))
  exact ⟨⟨l,m⟩,fun s => s x y l m⟩

def claim_47 : Prop := ∀ M : Radius,
    (∀ u : BN M, Fuzzy u.val ∧ supp u.val ⊆ Icc (-M.val) M.val ∧
      faceL u.val = reflect u.l ∧ faceR u.val = u.r.val) ∧
    (∀ u, Fuzzy u → supp u ⊆ Icc (-M.val) M.val → ∃! v : BN M, v.val = u) ∧
    ∀ T : Op, ∀ u v : BN M, PB T u v = orderV T u.val v.val

theorem prove_claim_47 : claim_47 := by
  refine fun _ => ⟨fun u => ⟨u.number,u.bounded,u.left,u.right⟩,fun _ h k => ?_,PB_form⟩
  obtain ⟨v,i⟩ := FN_bounded h k
  exact ⟨v,i,fun _ j => BN.unique (j.trans i.symm)⟩

def claim_48 : Prop := ∀ (M : Radius) (T : Op), Law T →
    ∀ (I : Type) [Nonempty I] (f : I → BN M) (s m : BN M),
    Colim T (PB T) (coneV (PB T) (range f)) s →
    Colim T (revR (PB T)) (coneV (revR (PB T)) (range f)) m → BranchEq f s m

theorem prove_claim_48 : claim_48 := by
  intro M T t I _ f s m j k
  have e := PB_enr (M:=M) t
  have a := (((cone_colim e).mp j).base).unique e (PB_sep t) (PB_join t f)
  have b := (((cone_colim e.rev).mp k).base).unique e.rev (PB_sep t).rev (PB_meet t f)
  rw [a,b];exact b_formula f

def claim_49 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    ∀ (I : Type) (f : I → BN M),
    Colim T (PB T) (coneV (PB T) (range f)) (bSup f) ∧
    Colim T (revR (PB T)) (coneV (revR (PB T)) (range f)) (bInf f) ∧
    Join0 (PB T) (range f) (bSup f) ∧ Join0 (revR (PB T)) (range f) (bInf f)

theorem prove_claim_49 : claim_49 := by
  intro M T a c I f
  have t := a.law c
  have e := PB_enr (M:=M) t
  exact ⟨(cone_colim e).mpr (join_family.mpr (PB_sup t c f)),
    (cone_colim e.rev).mpr (join_family.mpr (PB_inf t c f)),PB_join t f,PB_meet t f⟩

noncomputable def tailInfB {M : Radius} {I : Type} [Preorder I] (f : I → BN M) (i : I) :=
  bInf (fun j : Ici i => f j.val)

def claim_50 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    ∀ (I : Type) [Preorder I] [Nonempty I] [IsDirectedOrder I] (f : I → BN M), Fwd (PB T) f →
    (∀ x i, PB T x (tailInfB f i) = ⨅ j : Ici i, PB T x (f j.val)) ∧
    (∀ i j, i ≤ j → PB T (tailInfB f i) (tailInfB f j) = ⊤) ∧
    netV (PB T) f = coneV (PB T) (range (tailInfB f)) ∧
    Colim T (PB T) (netV (PB T) f) (bSup (tailInfB f)) ∧ YLim (PB T) f (bSup (tailInfB f))

theorem prove_claim_50 : claim_50 := by
  intro M T a c I _ _ _ f h
  have t := a.law c
  have e := PB_enr (M:=M) t
  have p (x i) : PB T x (tailInfB f i) = ⨅ j : Ici i, PB T x (f j.val) :=
    PB_inf t c _ _
  have q : netV (PB T) f = coneV (PB T) (range (tailInfB f)) := by
    funext x
    rw [cone_family]
    exact iSup_congr fun i => (p x i).symm
  have r := (prove_claim_49 M T a c I (tailInfB f)).1
  rw [← q] at r
  refine ⟨p,fun i j v => ?_,q,r,((prove_claim_4 _ _ _ _ e f h).2 _).mpr r⟩
  rw [p]
  have z := e.self (tailInfB f i)
  rw [p (tailInfB f i) i] at z
  exact top_unique (le_iInf fun k => z.ge.trans (iInf_le _
    (⟨k.val,v.trans k.property⟩ : Ici i)))

def claim_51 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    ∀ u : BN M, rawBasis True u ⊆ Appr (PB T) u ∧ Join0 (PB T) (rawBasis True u) u ∧
      Join0 (PB T) (rawBasis False u) u

theorem prove_claim_51 : claim_51 := fun _ _ a c u =>
  ⟨(pb_basis (a.law c) c u).1,raw_join (a.law c) True u,raw_join (a.law c) False u⟩

def claim_52 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    ∀ u : BN M, rawBasis False u ⊆ Appr (PB T) u

theorem refute_claim_52 : ¬ claim_52 := by
  intro v
  let M : Radius := ⟨1,zero_lt_one⟩
  obtain ⟨p,h,k⟩ := exists_between (bot_lt_top : (⊥ : U) < ⊤)
  obtain ⟨a,b,_⟩ := endpoint_gap M p h k
  exact b (v M min min_tri min_cont _ a)

def claim_53 : Prop := full_domain True

theorem prove_claim_53 : claim_53 := corrected_full

noncomputable def cutF (u : Curve) (a : U) : Set ℝ :=
  if a = ⊥ then supp u else {x | a ≤ u x}

noncomputable def cutL (u : Curve) (a : U) := sInf (cutF u a)
noncomputable def cutR (u : Curve) (a : U) := sSup (cutF u a)

theorem cut_pos (u : Curve) {a : U} (p : ⊥ < a) : cutF u a = {x | a ≤ u x} :=
  ite_eq_right p.ne'

theorem cut_zero (u : Curve) : cutF u ⊥ = supp u := ite_eq_left rfl

theorem cut_sub (u : Curve) (a : U) : cutF u a ⊆ supp u := by
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|h
  · exact (cut_zero u).subset
  rw [cut_pos _ h]
  exact fun _ k => subset_closure (h.trans_le k)

theorem Fuzzy.cut_nonempty {u : Curve} (h : Fuzzy u) (a : U) : (cutF u a).Nonempty := by
  obtain ⟨x,k⟩ := h.norm
  refine ⟨x,?_⟩
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|p
  · rw [cut_zero];exact subset_closure (bot_lt_top.trans_eq k.symm)
  rw [cut_pos _ p]
  exact le_top.trans k.ge

theorem Fuzzy.cut_cpt {u : Curve} (h : Fuzzy u) (a : U) : IsCompact (cutF u a) := by
  refine h.compact.of_isClosed_subset ?_ (cut_sub u a)
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|p
  · rw [cut_zero];exact isClosed_closure
  rw [cut_pos _ p];exact h.usc.isClosed_preimage _

theorem Fuzzy.cut_low {u : Curve} (h : Fuzzy u) (a : U) : cutL u a ∈ cutF u a :=
  (h.cut_cpt a).sInf_mem (h.cut_nonempty a)

theorem Fuzzy.cut_high {u : Curve} (h : Fuzzy u) (a : U) : cutR u a ∈ cutF u a :=
  (h.cut_cpt a).sSup_mem (h.cut_nonempty a)

theorem Fuzzy.box {u : Curve} (h : Fuzzy u) {a : U} {x : ℝ} (k : x ∈ cutF u a) :
    cutL u a ≤ x ∧ x ≤ cutR u a :=
  ⟨csInf_le (h.cut_cpt a).bddBelow k,le_csSup (h.cut_cpt a).bddAbove k⟩

theorem Fuzzy.span {u : Curve} (h : Fuzzy u) (a : U) : cutL u a ≤ cutR u a :=
  (h.box (h.cut_low a)).2

theorem Fuzzy.fill {u : Curve} (h : Fuzzy u) {x y z : ℝ}
    (i : x ∈ supp u) (j : z ∈ supp u) (l : x < y) (r : y < z) : ⊥ < u y := by
  obtain ⟨w,a,b⟩ := mem_closure_iff.mp i _ isOpen_Iio l
  obtain ⟨v,m,n⟩ := mem_closure_iff.mp j _ isOpen_Ioi r
  exact (lt_min b n).trans_le (h.between (mem_Iio.mp a).le (mem_Ioi.mp m).le)

theorem Fuzzy.cut_Icc {u : Curve} (h : Fuzzy u) (a : U) :
    cutF u a = Icc (cutL u a) (cutR u a) := by
  refine Subset.antisymm (fun _ k => h.box k) ?_
  rintro y ⟨l,r⟩
  have i := h.cut_low a
  have j := h.cut_high a
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|p
  · rw [cut_zero] at i j ⊢
    rcases eq_or_lt_of_le l with e|w
    · exact e ▸ i
    rcases eq_or_lt_of_le r with e|v
    · exact e.symm ▸ j
    exact subset_closure (h.fill i j w v)
  rw [cut_pos _ p] at i j ⊢
  exact (le_min i j).trans (h.between l r)

theorem Fuzzy.levelL {u : Curve} (h : Fuzzy u) {a : U} (p : ⊥ < a) {x : ℝ} :
    a ≤ faceL u x ↔ cutL u a ≤ x := by
  obtain ⟨c,v⟩ := h.norm
  constructor
  · intro k
    rcases le_total x c with i|i
    · rw [h.left v i] at k
      exact (h.box (a:=a) (x:=x) (by rw [cut_pos _ p];exact k)).1
    exact (h.box (a:=a) (x:=c) (by rw [cut_pos _ p];exact le_top.trans v.ge)).1.trans i
  intro k
  have w := h.cut_low a
  rw [cut_pos _ p] at w
  exact (show a ≤ u (cutL u a) from w).trans ((faceL_ge _ _).trans (faceL_mono u k))

theorem Fuzzy.levelR {u : Curve} (h : Fuzzy u) {a : U} (p : ⊥ < a) {x : ℝ} :
    a ≤ faceR u x ↔ x ≤ cutR u a := by
  obtain ⟨c,v⟩ := h.norm
  constructor
  · intro k
    rcases le_total c x with i|i
    · rw [h.right v i] at k
      exact (h.box (a:=a) (x:=x) (by rw [cut_pos _ p];exact k)).2
    exact i.trans (h.box (a:=a) (x:=c) (by rw [cut_pos _ p];exact le_top.trans v.ge)).2
  intro k
  have w := h.cut_high a
  rw [cut_pos _ p] at w
  exact (show a ≤ u (cutR u a) from w).trans ((faceR_ge _ _).trans (faceR_anti u k))

def claim_54 : Prop := ∀ u, Fuzzy u → ∀ a, (cutF u a).Nonempty ∧ IsCompact (cutF u a) ∧
    cutF u a = Icc (cutL u a) (cutR u a)

theorem prove_claim_54 : claim_54 :=
  fun _ h a => ⟨h.cut_nonempty a,h.cut_cpt a,h.cut_Icc a⟩

def claim_55 : Prop := ∀ u, Fuzzy u → ∀ x,
    faceL u x = (if x < cutL u ⊥ then ⊥ else if x ≤ cutL u ⊤ then u x else ⊤) ∧
    faceR u x = (if x < cutL u ⊤ then ⊤ else if x ≤ cutR u ⊥ then u x else ⊥)

theorem prove_claim_55 : claim_55 := by
  intro u h x
  have c : u (cutL u ⊤) = ⊤ := by
    have v := h.cut_low ⊤
    rw [cut_pos _ bot_lt_top] at v
    exact top_unique v
  constructor
  · split
    · rename_i k
      exact bot_unique (iSup_le fun y => iSup_le fun m => le_of_not_gt fun p => k.not_ge
        ((h.box (a:=⊥) (x:=y) (by rw [cut_zero];exact subset_closure p)).1.trans m))
    split
    · exact h.left c (by assumption)
    exact core_left c (le_of_not_ge (by assumption))
  split
  · exact core_right c (le_of_lt (by assumption))
  rename_i k
  split
  · exact h.right c (le_of_not_gt k)
  rename_i v
  exact bot_unique (iSup_le fun y => iSup_le fun m => le_of_not_gt fun p => v
    (m.trans (h.box (a:=⊥) (x:=y) (by rw [cut_zero];exact subset_closure p)).2))

def CutLE (u v : Curve) := ∀ a, cutL u a ≤ cutL v a ∧ cutR u a ≤ cutR v a

theorem crisp_cuts {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) :
    (faceL v ≤ faceL u ∧ faceR u ≤ faceR v) ↔ CutLE u v := by
  constructor
  · rintro ⟨l,r⟩ a
    rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|p
    · have q (x : ℝ) (i : ⊥ < v x) : cutL u ⊥ ≤ x := by
        have m := (h.levelL i).mp ((faceL_ge _ _).trans (l x))
        exact (h.box (a:=⊥) (by rw [cut_zero];exact cut_sub _ _ (h.cut_low _))).1.trans m
      have w (x : ℝ) (i : ⊥ < u x) : x ≤ cutR v ⊥ := by
        have m := (k.levelR i).mp ((faceR_ge _ _).trans (r x))
        exact m.trans (k.box (a:=⊥) (by rw [cut_zero];exact cut_sub _ _ (k.cut_high _))).2
      have f : supp v ⊆ Ici (cutL u ⊥) := closure_minimal (fun x i => q x i) isClosed_Ici
      have g : supp u ⊆ Iic (cutR v ⊥) := closure_minimal (fun x i => w x i) isClosed_Iic
      exact ⟨f (by rw [← cut_zero];exact k.cut_low _),g (by rw [← cut_zero];exact h.cut_high _)⟩
    exact ⟨(h.levelL p).mp (((k.levelL p).mpr le_rfl).trans (l _)),
      (k.levelR p).mp (((h.levelR p).mpr le_rfl).trans (r _))⟩
  intro q
  constructor
  · intro x
    rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ faceL v x) with e|e
    · exact e.ge.trans bot_le
    exact (h.levelL e).mpr ((q _).1.trans ((k.levelL e).mp le_rfl))
  intro x
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ faceR u x) with e|e
  · exact e.ge.trans bot_le
  exact (k.levelR e).mpr (((h.levelR e).mp le_rfl).trans (q _).2)

def claim_56 : Prop := ∀ T : Op, Law T → ∀ u v, Fuzzy u → Fuzzy v →
    (orderV T u v = ⊤ ↔ faceL v ≤ faceL u ∧ faceR u ≤ faceR v) ∧
    (orderV T u v = ⊤ ↔ CutLE u v)

theorem prove_claim_56 : claim_56 :=
  fun _ t _ _ h k => ⟨orderV_top t,(orderV_top t).trans (crisp_cuts h k)⟩

open scoped Pointwise

noncomputable def zAdd (u v : Curve) (z : ℝ) := ⨆ x, min (u x) (v (z-x))

theorem zAdd_attain {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) (z : ℝ) :
    ∃ x, zAdd u v z = min (u x) (v (z-x)) := by
  have i := h.cut_nonempty ⊥
  rw [cut_zero] at i
  have m : UpperSemicontinuous (fun x => min (u x) (v (z-x))) :=
    h.usc.inf (k.usc.comp (continuous_const.sub continuous_id))
  obtain ⟨x,_,w⟩ := UpperSemicontinuousOn.exists_isMaxOn i h.compact
    (m.upperSemicontinuousOn _)
  refine ⟨x,le_antisymm (iSup_le fun y => ?_) (le_iSup (fun a => min (u a) (v (z-a))) x)⟩
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ u y) with e|e
  · exact (min_le_left _ _).trans (e.ge.trans bot_le)
  exact w (subset_closure e)

theorem zAdd_lower (u v : Curve) (x y : ℝ) :
    min (u x) (v y) ≤ zAdd u v (x+y) :=
  le_iSup_of_le x (by rw [add_sub_cancel_left])

theorem zAdd_supp {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) :
    supp (zAdd u v) = supp u + supp v := by
  let f (p : ℝ × ℝ) := p.1+p.2
  have cf : Continuous f := continuous_fst.add continuous_snd
  let A := {x | ⊥ < u x}
  let B := {x | ⊥ < v x}
  have q : {z | ⊥ < zAdd u v z} = f '' (A ×ˢ B) := by
    ext z
    constructor
    · intro i
      obtain ⟨x,j⟩ := lt_iSup_iff.mp (show ⊥ < zAdd u v z from i)
      exact ⟨(x,z-x),lt_min_iff.mp j,add_sub_cancel _ _⟩
    rintro ⟨⟨x,y⟩,⟨a,b⟩,rfl⟩
    exact (lt_min a b).trans_le (zAdd_lower u v x y)
  have l : f '' closure (A ×ˢ B) = supp u + supp v := by
    rw [closure_prod_eq]
    exact Set.image_prod (· + ·)
  unfold supp at *
  rw [q]
  refine Subset.antisymm (closure_minimal ?_ (h.compact.add k.compact).isClosed)
    (l ▸ image_closure_subset_closure_image cf)
  rw [← l]
  exact image_mono subset_closure

theorem cut_zAdd {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) (a : U) :
    cutF (zAdd u v) a = cutF u a + cutF v a := by
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|p
  · rw [cut_zero,cut_zero,cut_zero];exact zAdd_supp h k
  rw [cut_pos _ p,cut_pos _ p,cut_pos _ p]
  ext z
  rw [Set.mem_add]
  constructor
  · intro i
    obtain ⟨x,w⟩ := zAdd_attain h k z
    have b := le_min_iff.mp ((show a ≤ zAdd u v z from i).trans_eq w)
    exact ⟨x,b.1,z-x,b.2,by ring⟩
  rintro ⟨x,i,y,j,rfl⟩
  exact (le_min i j).trans (zAdd_lower u v x y)

theorem cut_zAdd_Icc {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) (a : U) :
    cutF (zAdd u v) a = Icc (cutL u a+cutL v a) (cutR u a+cutR v a) := by
  rw [cut_zAdd h k,h.cut_Icc,k.cut_Icc,Icc_add_Icc (h.span _) (k.span _)]

theorem zAdd_fuzzy {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) : Fuzzy (zAdd u v) := by
  obtain ⟨x,a⟩ := h.norm
  obtain ⟨y,b⟩ := k.norm
  refine ⟨⟨x+y,top_unique ((min_eq_top.mpr ⟨a,b⟩).ge.trans (zAdd_lower u v x y))⟩,
    ?_,upperSemicontinuous_iff_isClosed_preimage.mpr ?_,?_⟩
  · intro z w p
    let q := min (zAdd u v z) (zAdd u v w)
    rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ q) with e|e
    · exact e.ge.trans bot_le
    have f := cut_zAdd_Icc h k q
    rw [cut_pos _ e] at f
    obtain ⟨i,j⟩ := show z ∈ Icc (cutL u q+cutL v q) (cutR u q+cutR v q) by rw [← f];exact min_le_left (zAdd u v z) (zAdd u v w)
    obtain ⟨l,m⟩ := show w ∈ Icc (cutL u q+cutL v q) (cutR u q+cutR v q) by rw [← f];exact min_le_right (zAdd u v z) (zAdd u v w)
    change p.val*z+(1-p.val)*w ∈ {r | q ≤ zAdd u v r}
    rw [f]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left i p.property.1,
        mul_le_mul_of_nonneg_left l (sub_nonneg.mpr p.property.2)]
    nlinarith [mul_le_mul_of_nonneg_left j p.property.1,
      mul_le_mul_of_nonneg_left m (sub_nonneg.mpr p.property.2)]
  · intro p
    rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ p) with rfl|e
    · simp
    change IsClosed {r | p ≤ zAdd u v r}
    rw [← cut_pos _ e,cut_zAdd_Icc h k]
    exact isClosed_Icc
  rw [zAdd_supp h k];exact h.compact.add k.compact

theorem zAdd_ends {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) (a : U) :
    cutL (zAdd u v) a = cutL u a + cutL v a ∧ cutR (zAdd u v) a = cutR u a + cutR v a :=
  (Icc_eq_Icc_iff ((zAdd_fuzzy h k).span a)).mp
    (((zAdd_fuzzy h k).cut_Icc a).symm.trans (cut_zAdd_Icc h k a))

def claim_57 : Prop := ∀ u v, Fuzzy u → Fuzzy v → Fuzzy (zAdd u v) ∧
    ∀ a : U, cutF (zAdd u v) a = cutF u a + cutF v a

theorem prove_claim_57 : claim_57 := fun _ _ h k => ⟨zAdd_fuzzy h k,cut_zAdd h k⟩

noncomputable def zScale (r : ℝ) (u : Curve) (x : ℝ) := u (x/r)

theorem scale_num {r : ℝ} (p : 0 < r) {u : Curve} (h : Fuzzy u) : Fuzzy (zScale r u) := by
  obtain ⟨x,v⟩ := h.norm
  have k : IsCompact ((fun t => t*r) '' supp u) :=
    h.compact.image (continuous_id.mul continuous_const)
  refine ⟨⟨x*r,by rw [zScale,mul_div_cancel_right₀ _ p.ne',v]⟩,?_,
    h.usc.comp (continuous_id.div_const _),k.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ k.isClosed)⟩
  · intro y z t
    unfold zScale
    rw [show (t.val*y+(1-t.val)*z)/r = t.val*(y/r)+(1-t.val)*(z/r) by ring]
    exact h.conv _ _ _
  intro z b
  exact ⟨z/r,subset_closure (show ⊥ < u (z/r) from b),div_mul_cancel₀ _ p.ne'⟩

theorem scale_faces {r : ℝ} (p : 0 < r) (u : Curve) (x : ℝ) :
    faceL (zScale r u) x = faceL u (x/r) ∧ faceR (zScale r u) x = faceR u (x/r) := by
  constructor
  · refine le_antisymm (iSup_le fun y => iSup_le fun i => le_iSup₂_of_le (y/r)
      ((div_le_div_iff_of_pos_right p).mpr i) le_rfl) (iSup_le fun y => iSup_le fun i =>
        le_iSup₂_of_le (y*r) ((le_div_iff₀ p).mp i) ?_)
    rw [zScale,mul_div_cancel_right₀ _ p.ne']
  refine le_antisymm (iSup_le fun y => iSup_le fun i => le_iSup₂_of_le (y/r)
    ((div_le_div_iff_of_pos_right p).mpr i) le_rfl) (iSup_le fun y => iSup_le fun i =>
      le_iSup₂_of_le (y*r) ((div_le_iff₀ p).mp i) ?_)
  rw [zScale,mul_div_cancel_right₀ _ p.ne']

theorem scale_order {r : ℝ} (p : 0 < r) (T : Op) (u v : Curve) :
    orderV T (zScale r u) (zScale r v) = orderV T u v := by
  refine le_antisymm (le_iInf fun x => iInf_le_of_le (x*r) ?_)
    (le_iInf fun x => iInf_le_of_le (x/r) ?_) <;>
    simp only [(scale_faces p u _).1,(scale_faces p u _).2,
      (scale_faces p v _).1,(scale_faces p v _).2,mul_div_cancel_right₀ _ p.ne',le_refl]

theorem Fuzzy.left_hit {u : Curve} (h : Fuzzy u) (x : ℝ) :
    ∃ y ≤ x, u y = faceL u x := by
  obtain ⟨c,w⟩ := h.norm
  rcases le_total x c with a|a
  · exact ⟨x,le_rfl,(h.left w a).symm⟩
  exact ⟨c,a,w.trans (core_left w a).symm⟩

theorem Fuzzy.right_hit {u : Curve} (h : Fuzzy u) (x : ℝ) :
    ∃ y ≥ x, u y = faceR u x := by
  obtain ⟨c,w⟩ := h.norm
  rcases le_total c x with a|a
  · exact ⟨x,le_rfl,(h.right w a).symm⟩
  exact ⟨c,a,w.trans (core_right w a).symm⟩

theorem order_tests {T : Op} (t : Law T) {u v : Curve} (h : Fuzzy u) (k : Fuzzy v) {a : U} :
    a ≤ orderV T u v ↔
    (∀ x, T a (v x) ≤ faceL u x) ∧ (∀ x, T a (u x) ≤ faceR v x) := by
  rw [formV,le_min_iff,sub_ge t,sub_ge t]
  refine ⟨fun g => ⟨fun x => (t.mono le_rfl (faceL_ge v x)).trans (g.1 x),
    fun x => (t.mono le_rfl (faceR_ge u x)).trans (g.2 x)⟩,fun g => ⟨fun x => ?_,fun x => ?_⟩⟩
  · obtain ⟨y,i,j⟩ := k.left_hit x
    rw [← j];exact (g.1 y).trans (faceL_mono u i)
  obtain ⟨y,i,j⟩ := h.right_hit x
  rw [← j];exact (g.2 y).trans (faceR_anti v i)

theorem addition_order {T : Op} (t : Law T) {u v w : Curve}
    (h : Fuzzy u) (k : Fuzzy v) (l : Fuzzy w) :
    orderV T u v ≤ orderV T (zAdd u w) (zAdd v w) := by
  have q := (order_tests t h k).mp le_rfl
  refine (order_tests t (zAdd_fuzzy h l) (zAdd_fuzzy k l)).mpr ⟨fun x => ?_,fun x => ?_⟩
  · obtain ⟨y,e⟩ := zAdd_attain k l x
    obtain ⟨z,i,j⟩ := h.left_hit y
    rw [e]
    have u₁ := (t.mono (le_refl (orderV T u v)) (min_le_left (v y) (w (x-y)))).trans
      ((q.1 y).trans_eq j.symm)
    exact le_iSup₂_of_le (z+(x-y)) (show z+(x-y) ≤ x by linarith)
      ((le_min u₁ ((t.snd _ _).trans (min_le_right _ _))).trans (zAdd_lower u w _ _))
  obtain ⟨y,e⟩ := zAdd_attain h l x
  obtain ⟨z,i,j⟩ := k.right_hit y
  rw [e]
  have v₁ := (t.mono (le_refl (orderV T u v)) (min_le_left (u y) (w (x-y)))).trans
    ((q.2 y).trans_eq j.symm)
  exact le_iSup₂_of_le (z+(x-y)) (show x ≤ z+(x-y) by linarith)
    ((le_min v₁ ((t.snd _ _).trans (min_le_right _ _))).trans (zAdd_lower v w _ _))

def claim_58 : Prop := ∀ T : Op, Law T → ∀ u v w, Fuzzy u → Fuzzy v → Fuzzy w →
    orderV T u v = ⊤ → orderV T (zAdd u w) (zAdd v w) = ⊤ ∧
    ∀ r : ℝ, 0 < r → Fuzzy (zScale r u) ∧ Fuzzy (zScale r v) ∧
      orderV T (zScale r u) (zScale r v) = ⊤

theorem prove_claim_58 : claim_58 := fun T t u v _ h k l a =>
  ⟨top_unique (a.ge.trans (addition_order t h k l)),fun _ p =>
    ⟨scale_num p h,scale_num p k,(scale_order p T u v).trans a⟩⟩

def claim_59 : Prop := ∀ T : Op, Law T → ∀ u v w, Fuzzy u → Fuzzy v → Fuzzy w →
    orderV T u v ≤ orderV T (zAdd u w) (zAdd v w) ∧
    ∀ r : ℝ, 0 < r → orderV T (zScale r u) (zScale r v) = orderV T u v

theorem prove_claim_59 : claim_59 :=
  fun T t u v _ h k l => ⟨addition_order t h k l,fun _ p => scale_order p T u v⟩

theorem interval_faces {a b : ℝ} (h : a ≤ b) :
    Faces (reflect (ledge (-a) ⊤)) (ledge b ⊤) := by
  refine ⟨fun _ _ p => ledge_anti _ _ (neg_le_neg p),ledge_anti _ _,
    (ledge_usc _ _).comp continuous_neg,ledge_usc _ _,⟨a-1,?_⟩,⟨b+1,?_⟩,fun x => ?_⟩
  · simp [reflect,ledge]
  · simp [ledge]
  rcases le_total x b with p|p
  · simp [ledge,p]
  simp [reflect,ledge,h.trans p]

noncomputable def boxF (a b : ℝ) (h : a ≤ b) : FN := ⟨_,(interval_faces h).number⟩

theorem box_left {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    faceL (boxF a b h) x = if a ≤ x then ⊤ else ⊥ := by
  rw [boxF,show (⟨_,(interval_faces h).number⟩ : FN).val =
    (fun x => min (reflect (ledge (-a) ⊤) x) (ledge b ⊤ x)) from rfl,(interval_faces h).back.1]
  simp [reflect,ledge]

theorem box_right {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    faceR (boxF a b h) x = if x ≤ b then ⊤ else ⊥ :=
  congrFun (interval_faces h).back.2 x

theorem box_val {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    boxF a b h x = if x ∈ Icc a b then ⊤ else ⊥ := by
  rw [(boxF a b h).property.split,box_left,box_right]
  simp only [mem_Icc]
  split_ifs <;> simp_all

theorem box_order {T : Op} (t : Law T) {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) :
    Pnum T (boxF a b h) (boxF c d k) = if a ≤ c ∧ b ≤ d then ⊤ else ⊥ := by
  unfold Pnum
  split
  · rename_i p
    refine (orderV_top t).mpr ⟨fun x => ?_,fun x => ?_⟩
    · rw [box_left,box_left]
      split
      · rw [ite_eq_left (p.1.trans (by assumption))]
      exact bot_le
    rw [box_right,box_right]
    split
    · rw [ite_eq_left (le_trans (by assumption) p.2)]
    exact bot_le
  rename_i p
  refine bot_unique ?_
  rcases le_or_gt a c with i|i
  · have j := (not_and.mp p i)
    refine iInf_le_of_le b ((min_le_right _ _).trans ?_)
    rw [box_right,box_right,ite_eq_left le_rfl,ite_eq_right j,t.rt]
  refine iInf_le_of_le c ((min_le_left _ _).trans ?_)
  rw [box_left,box_left,ite_eq_left le_rfl,ite_eq_right i.not_ge,t.rt]

def claim_60 : Prop := ∀ T : Op, Law T →
    (∀ a x, dotF a x = if x = a then ⊤ else ⊥) ∧
    Function.Injective dotF ∧ ∀ a b, Pnum T (dotF a) (dotF b) = if a ≤ b then ⊤ else ⊥

theorem prove_claim_60 : claim_60 := by
  intro T t
  have k (a b) : Pnum T (dotF a) (dotF b) = if a ≤ b then ⊤ else ⊥ := by
    have m := box_order (a:=a) (c:=b) t le_rfl le_rfl
    simp only [and_self] at m
    exact m
  refine ⟨dot_eq,fun a b e => ?_,k⟩
  have q := dotCore a
  rw [e,dot_eq] at q
  exact by_contra fun p => bot_ne_top (by rwa [ite_eq_right p] at q)

def claim_61 : Prop := ∀ T : Op, Law T →
    (∀ a b h x, boxF a b h x = if x ∈ Icc a b then ⊤ else ⊥) ∧
    ∀ a b c d h k, Pnum T (boxF a b h) (boxF c d k) = if a ≤ c ∧ b ≤ d then ⊤ else ⊥

theorem prove_claim_61 : claim_61 := fun _ t =>
  ⟨fun _ _ h => box_val h,fun _ _ _ _ => box_order t⟩

theorem no_zero {T : Op} (t : Law T) {x : U} (k : ⊥ < x)
    (nz : ∀ r s, ⊥ < r → ⊥ < s → ⊥ < T r s) : res T x ⊥ = ⊥ :=
  bot_unique (le_of_not_gt fun h => (nz _ _ k h).not_ge (t.mulres _ _))

theorem order_edge {T : Op} (t : Law T)
    (nz : ∀ r s, ⊥ < r → ⊥ < s → ⊥ < T r s)
    {u v : Curve} {x : ℝ} (k : (⊥ < faceL v x ∧ faceL u x = ⊥) ∨
      (⊥ < faceR u x ∧ faceR v x = ⊥)) : orderV T u v = ⊥ := by
  refine bot_unique (iInf_le_of_le x ?_)
  rcases k with ⟨i,j⟩|⟨i,j⟩
  · rw [j,no_zero t i nz];exact min_le_left _ _
  rw [j,no_zero t i nz];exact min_le_right _ _

def claim_62 : Prop := ∀ u v, Fuzzy u → Fuzzy v → (∃ x, (⊥ < faceL v x ∧ faceL u x = ⊥) ∨
    (⊥ < faceR u x ∧ faceR v x = ⊥)) → orderV min u v = ⊥ ∧ orderV prodU u v = ⊥

theorem prove_claim_62 : claim_62 := by
  rintro _ _ _ _ ⟨_,k⟩
  exact ⟨order_edge min_law (fun _ _ => lt_min) k,
    order_edge (prod_tri.law prod_cont) (fun _ _ => prod_above) k⟩

def claim_63 : Prop := ∀ u v : FN, (¬ supp u.val ⊆ supp v.val ∨ ¬ supp v.val ⊆ supp u.val) →
    Pnum min u v = ⊥ ∧ Pnum prodU u v = ⊥

theorem refute_claim_63 : ¬ claim_63 := by
  intro h
  have e : ¬ supp (dotF 0) ⊆ supp (dotF 1) := by
    have d : supp (dotF 1) ⊆ {1} := by
      refine closure_minimal (fun x a => ?_) isClosed_singleton
      change ⊥ < dotF 1 x at a
      rw [dot_eq] at a
      split at a
      · exact ‹x = 1›
      exact (lt_irrefl _ a).elim
    exact fun q => zero_ne_one (show (0:ℝ) = 1 from d (q
      (subset_closure (bot_lt_top.trans_eq (dotCore 0).symm))))
  have a := (h _ _ (Or.inl e)).1
  rw [(prove_claim_60 _ min_law).2.2,ite_eq_left zero_le_one] at a
  exact top_ne_bot a

noncomputable def shelf (p : U) : FN := by
  let f : Curve := fun x => max (ledge 0 ⊤ (-x)) (ledge 1 p (-x))
  let g := ledge 0 ⊤
  have e : Faces f g := by
    refine ⟨fun _ _ h => max_le_max (ledge_anti _ _ (neg_le_neg h))
      (ledge_anti _ _ (neg_le_neg h)),ledge_anti _ _,
      ((ledge_usc _ _).comp continuous_neg).sup ((ledge_usc _ _).comp continuous_neg),
      ledge_usc _ _,⟨-2,?_⟩,⟨1,?_⟩,fun x => ?_⟩
    · norm_num [f,ledge]
    · norm_num [g,ledge]
    rcases le_total x 0 with k|k
    · simp [g,ledge,k]
    simp [f,ledge,k]
  exact ⟨_,e.number⟩

theorem shelf_val (p : U) (x : ℝ) :
    shelf p x = if x = 0 then ⊤ else if x ∈ Ico (-1:ℝ) 0 then p else ⊥ := by
  change min (max (ledge 0 ⊤ (-x)) (ledge 1 p (-x))) (ledge 0 ⊤ x) = _
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [ledge,h.le,h.ne,h,h.not_ge,neg_le]
  · simp [ledge]
  simp [ledge,h.not_ge,h.ne',h.not_gt]

noncomputable def qtr : U := ⟨1/4,by norm_num,by norm_num⟩
noncomputable def midU : U := ⟨1/2,by norm_num,by norm_num⟩
noncomputable def threeQ : U := ⟨3/4,by norm_num,by norm_num⟩

theorem shelf_off {x : ℝ} (p : U) (i : x ≠ 0) : shelf p x ≤ p := by
  rw [shelf_val,ite_eq_right i]
  split
  · exact le_rfl
  exact bot_le

theorem shelf0 (p : U) : shelf p 0 = ⊤ := by rw [shelf_val,ite_eq_left rfl]

theorem dot_shelf (p : U) : (dotF 0).val ≤ (shelf p).val := by
  intro x
  rw [dot_eq]
  split
  · subst x;exact (shelf0 p).ge
  exact bot_le

theorem first_half : Pnum luka (dotF 0) (shelf midU) = midU := by
  have t := luka_tri.law luka_cont
  have a : luka midU midU = ⊥ := by
    apply Subtype.ext;norm_num [luka_val,midU]
  refine le_antisymm ?_ ((order_tests t (dotF 0).property (shelf midU).property).mpr
    ⟨fun x => ?_,fun x => (t.snd _ _).trans ((dot_shelf _ x).trans (faceR_ge _ _))⟩)
  · have w := ((order_tests t (dotF 0).property (shelf midU).property).mp le_rfl).1 (-1)
    rw [(dotF 0).property.left (dotCore _) (by norm_num),dot_eq,shelf_val] at w
    norm_num [mem_Ico] at w
    have tight (q : U) (m : luka q midU ≤ ⊥) : q ≤ midU := by
      change max 0 (q.val+1/2-1) ≤ (0:ℝ) at m
      change q.val ≤ (1:ℝ)/2
      linarith [(max_le_iff.mp m).2]
    exact tight _ w.le
  rcases eq_or_ne x 0 with rfl|k
  · rw [core_left (dotCore _) le_rfl];exact le_top
  exact (t.mono le_rfl (shelf_off _ k)).trans (a.le.trans bot_le)

theorem rise_add : threeQ ≤ orderV luka (zAdd (dotF 0) (shelf qtr))
    (zAdd (shelf midU) (shelf qtr)) := by
  have t := luka_tri.law luka_cont
  have a : luka threeQ qtr = ⊥ := by apply Subtype.ext;norm_num [luka_val,threeQ,qtr]
  have b : luka threeQ midU = qtr := by apply Subtype.ext;norm_num [luka_val,threeQ,midU,qtr]
  refine (order_tests t (zAdd_fuzzy (dotF 0).property (shelf qtr).property)
    (zAdd_fuzzy (shelf midU).property (shelf qtr).property)).mpr ⟨fun x => ?_,fun x =>
      (t.snd _ _).trans ((iSup_mono (fun y => min_le_min (dot_shelf midU y) le_rfl)).trans
        (faceR_ge _ _))⟩
  obtain ⟨y,z⟩ := zAdd_attain (shelf midU).property (shelf qtr).property x
  rw [z]
  by_cases v : x-y = 0
  case neg =>
    exact (t.mono le_rfl ((min_le_right _ _).trans (shelf_off _ v))).trans (a.le.trans bot_le)
  have ixy : x = y := sub_eq_zero.mp v
  subst x
  rw [sub_self,shelf0,min_eq_left le_top,shelf_val]
  split
  · subst y
    have l := zAdd_lower (dotF 0) (shelf qtr) 0 0
    rw [dotCore,shelf0,min_self,zero_add] at l
    exact le_top.trans (l.trans (faceL_ge _ _))
  split
  · rename_i i
    rw [b]
    have l := zAdd_lower (dotF 0) (shelf qtr) 0 y
    rw [dotCore,min_eq_right le_top,zero_add,shelf_val,ite_eq_right i.2.ne,ite_eq_left i] at l
    exact l.trans (faceL_ge _ _)
  rw [t.zero'];exact bot_le

def claim_64 : Prop := ∃ (T : Op) (u v w : FN), Tri T ∧ Cont T ∧
    ⊥ < Pnum T u v ∧ Pnum T u v < ⊤ ∧ Pnum T u v < orderV T (zAdd u w) (zAdd v w)

theorem prove_claim_64 : claim_64 := by
  refine ⟨luka,dotF 0,shelf midU,shelf qtr,luka_tri,luka_cont,?_⟩
  rw [first_half]
  exact ⟨show (0:ℝ) < 1/2 by norm_num,show (1:ℝ)/2 < 1 by norm_num,
    (show midU < threeQ from show (1:ℝ)/2 < 3/4 by norm_num).trans_le rise_add⟩

theorem lc_of_down {T : Op} (t : Tri T)
    (d : ∀ {x u v : U}, x < T u v → ∃ a < u, x < T a v) : LC T := by
  intro u v
  refine tendsto_order.mpr ⟨fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨a, au, xa⟩ := d h
    filter_upwards [Ioc_mem_nhdsLE au] with z hz
    exact xa.trans_le (t.mono hz.1.le le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (t.mono hz le_rfl).trans_lt h

noncomputable def negU (x : U) : U :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

noncomputable def nilmin (x y : U) : U :=
  if 1 < x.val + y.val then min x y else ⊥

theorem nm_hi {x y : U} (h : 1 < x.val + y.val) : nilmin x y = min x y := ite_eq_left h

theorem nm_lo {x y : U} (h : x.val + y.val ≤ 1) : nilmin x y = ⊥ := ite_eq_right (not_lt.mpr h)

theorem nm_comm (x y : U) : nilmin x y = nilmin y x := by
  simp only [nilmin, add_comm x.val, min_comm x]

theorem nm_three (x y z : U) :
    nilmin (nilmin x y) z = if 1 < x.val+y.val ∧ 1 < x.val+z.val ∧ 1 < y.val+z.val
      then min (min x y) z else ⊥ := by
  by_cases h : 1 < x.val+y.val
  · rw [nm_hi h]
    rcases le_total x y with q | q
    · rw [min_eq_left q]
      have k : 1 < x.val+z.val → 1 < y.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show x.val ≤ y.val from q) _)
      by_cases l : 1 < x.val + z.val
      · simp [nilmin, h, l, k l]
      · simp [nilmin, h, l]
    · rw [min_eq_right q]
      have k : 1 < y.val+z.val → 1 < x.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show y.val ≤ x.val from q) _)
      by_cases l : 1 < y.val + z.val
      · simp [nilmin, h, l, k l]
      · simp [nilmin, h, l]
  · rw [nm_lo (le_of_not_gt h), nm_lo (show (0:ℝ) + z.val ≤ 1 by simpa using z.property.2)]
    simp [h]

theorem nm_tri : Tri nilmin := by
  refine ⟨⟨?_, nm_comm, ?_⟩, ?_⟩
  · intro x
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with p | p
    · rw [← p]; exact nm_lo (by change (0:ℝ)+1 ≤ 1; norm_num)
    · have xp : 0 < x.val := p
      rw [nm_hi (show 1 < x.val + (⊤ : U).val by change 1 < x.val + 1; linarith), min_eq_left le_top]
  · intro x y z w h k
    by_cases p : 1 < x.val+y.val
    · have q := p.trans_le (add_le_add (show x.val ≤ z.val from h) (show y.val ≤ w.val from k))
      rw [nm_hi p, nm_hi q]; exact min_le_min h k
    · rw [nm_lo (le_of_not_gt p)]; exact bot_le
  · intro x y z
    rw [nm_comm x (nilmin y z), nm_three, nm_three, min_assoc, min_comm x (min y z),
      add_comm y.val x.val, add_comm z.val x.val]
    exact if_congr (by tauto) rfl rfl

theorem nm_lc : LC nilmin := by
  apply lc_of_down nm_tri
  intro x u v h
  by_cases k : 1 < u.val + v.val
  · have n : negU v < u := show 1 - v.val < u.val by linarith
    rw [nm_hi k, lt_min_iff] at h
    obtain ⟨a, p, au⟩ := exists_between (max_lt h.1 n)
    obtain ⟨xa,na⟩ := max_lt_iff.mp p
    have k' : 1-v.val < a.val := na
    exact ⟨a,au,by rw [nm_hi (show 1 < a.val+v.val by linarith)]; exact lt_min xa h.2⟩
  · rw [nm_lo (le_of_not_gt k)] at h
    exact (not_lt_bot h).elim
theorem nm_law : Law nilmin := ⟨nm_tri,nm_lc⟩

theorem nm_res (x y : U) : res nilmin x y = if x ≤ y then ⊤ else max (negU x) y := by
  split
  · exact nm_law.rtop.mpr (by assumption)
  rename_i h
  refine eq_of_forall_le_iff fun a => ?_
  rw [nm_law.gc,le_max_iff]
  have q : a ≤ negU x ↔ x.val + a.val ≤ 1 := by
    change a.val ≤ 1 - x.val ↔ _
    constructor <;> intro k <;> linarith
  rw [q]
  by_cases k : 1 < x.val+a.val
  · rw [nm_hi k,min_le_iff];simp [h,k.not_ge]
  rw [nm_lo (le_of_not_gt k)]
  exact iff_of_true bot_le (Or.inl (le_of_not_gt k))

theorem prod_res (x y : U) :
    (res prodU x y).val = if x ≤ y then 1 else y.val/x.val := by
  have t := prod_tri.law prod_cont
  split
  · rw [t.rtop.mpr (by assumption)];rfl
  rename_i q
  have p : y.val < x.val := lt_of_not_ge (show ¬ x.val ≤ y.val from q)
  have i := y.property.1.trans_lt p
  let z : U := ⟨y.val / x.val,div_nonneg y.property.1 i.le,(div_le_one i).mpr p.le⟩
  refine le_antisymm ((le_div_iff₀ i).mpr ?_) (show z ≤ res prodU x y from t.adj.mpr ?_)
  · exact (show prodU (res prodU x y) x ≤ y from t.adj.mp le_rfl)
  exact (show y.val / x.val * x.val ≤ y.val from (div_mul_cancel₀ _ i.ne').le)

theorem luka_res (x y : U) : (res luka x y).val = min 1 (1-x.val+y.val) := by
  have t := luka_tri.law luka_cont
  have q := (res luka x y).property
  have k : max 0 (x.val+(res luka x y).val-1) ≤ y.val := t.mulres x y
  have a : 0 ≤ 1-x.val+y.val := add_nonneg (sub_nonneg.mpr x.property.2) y.property.1
  let z : U := ⟨min 1 (1-x.val+y.val),le_min zero_le_one a,min_le_left _ _⟩
  refine le_antisymm (le_min q.2 (by linarith [(max_le_iff.mp k).2]))
    (show z ≤ res luka x y from t.gc.mpr ?_)
  change max 0 (x.val+min 1 (1-x.val+y.val)-1) ≤ y.val
  exact max_le y.property.1 (by linarith [min_le_right (1:ℝ) (1-x.val+y.val)])

def claim_65 : Prop := Law min ∧ Law prodU ∧ Law luka ∧ Law nilmin ∧ ∀ x y : U,
    (res min x y = if x ≤ y then ⊤ else y) ∧
    ((res prodU x y).val = if x ≤ y then 1 else y.val/x.val) ∧
    ((res luka x y).val = min 1 (1-x.val+y.val)) ∧
    (res nilmin x y = if x ≤ y then ⊤ else max (negU x) y)

theorem prove_claim_65 : claim_65 := ⟨min_law,prod_tri.law prod_cont,luka_tri.law luka_cont,nm_law,
  fun x y => ⟨min_res,prod_res x y,luka_res x y,nm_res x y⟩⟩

noncomputable def clipU (x : ℝ) : U :=
  ⟨max 0 (min 1 x),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_val (x : ℝ) : (clipU x).val = max 0 (min 1 x) := rfl

theorem clip_mono : Monotone clipU := fun _ _ i =>
  (show max 0 (min (1:ℝ) _) ≤ max 0 (min 1 _) from max_le_max le_rfl (min_le_min le_rfl i))

theorem clip_cont : Continuous clipU := by
  unfold clipU
  exact Continuous.subtype_mk (by fun_prop) _

theorem clip_up {x : ℝ} (h : 1 ≤ x) : clipU x = ⊤ := by
  apply Subtype.ext
  rw [clip_val,min_eq_left h,max_eq_right zero_le_one];rfl

theorem clip_down {x : ℝ} (h : x ≤ 0) : clipU x = ⊥ := by
  apply Subtype.ext
  rw [clip_val,max_eq_left ((min_le_right _ _).trans h)];rfl

theorem clip_mid {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : (clipU x).val = x := by
  rw [clip_val,min_eq_right b,max_eq_right a]

noncomputable def Uleft (x : ℝ) := clipU x
noncomputable def Uright (x : ℝ) := clipU ((3-x)/2)
noncomputable def Vleft (x : ℝ) := clipU ((x+1)/3)
noncomputable def Vright (x : ℝ) := clipU (5-2*x)

theorem triangleU : Faces Uleft Uright := by
  refine ⟨clip_mono,fun x y h => clip_mono (by linarith),clip_cont.upperSemicontinuous,
    (clip_cont.comp (show Continuous (fun x : ℝ => (3-x)/2) by fun_prop)).upperSemicontinuous,
    ⟨0,clip_down le_rfl⟩,⟨3,clip_down (by norm_num)⟩,fun x => max_eq_top.mpr ?_⟩
  rcases le_total 1 x with h|h
  · exact Or.inl (clip_up h)
  exact Or.inr (clip_up (by linarith))

theorem triangleV : Faces Vleft Vright := by
  refine ⟨fun x y h => clip_mono (by linarith),fun x y h => clip_mono (by linarith),
    (clip_cont.comp (show Continuous (fun x : ℝ => (x+1)/3) by fun_prop)).upperSemicontinuous,
    (clip_cont.comp (show Continuous (fun x : ℝ => 5-2*x) by fun_prop)).upperSemicontinuous,
    ⟨-1,clip_down (by norm_num)⟩,⟨5/2,clip_down (by norm_num)⟩,fun x => max_eq_top.mpr ?_⟩
  rcases le_total 2 x with h|h
  · exact Or.inl (clip_up (by linarith))
  exact Or.inr (clip_up (by linarith))

noncomputable def paperU : FN := ⟨_,triangleU.number⟩
noncomputable def paperV : FN := ⟨_,triangleV.number⟩

theorem paper_eval (T : Op) :
    Pnum T paperU paperV = min (subV T Vleft Uleft) (subV T Uright Vright) := by
  change orderV T (fun x => min (Uleft x) (Uright x)) (fun x => min (Vleft x) (Vright x)) = _
  rw [formV,triangleU.back.1,triangleU.back.2,triangleV.back.1,triangleV.back.2]

theorem paper_upper (T : Op) (x : ℝ) : Pnum T paperU paperV ≤ res T (Vleft x) (Uleft x) := by
  rw [paper_eval];exact (min_le_left _ _).trans (iInf_le _ x)

theorem paper_zero : (Vleft 0).val = 1/3 ∧ Uleft 0 = ⊥ := by
  exact ⟨by norm_num [Vleft,clip_val],clip_down le_rfl⟩

def claim_66 : Prop := Pnum min paperU paperV = ⊥ ∧ Pnum prodU paperU paperV = ⊥ ∧
    (Vleft 0).val = 1/3 ∧ Uleft 0 = ⊥

theorem prove_claim_66 : claim_66 := by
  have q : ⊥ < Vleft 0 := show 0 < (Vleft 0).val by rw [paper_zero.1];norm_num
  refine ⟨bot_unique ((paper_upper _ 0).trans_eq ?_),
    bot_unique ((paper_upper _ 0).trans_eq ?_),paper_zero⟩
  · rw [paper_zero.2,no_zero min_law q (fun _ _ => lt_min)]
  rw [paper_zero.2,no_zero (prod_tri.law prod_cont) q (fun _ _ => prod_above)]

theorem clip_le_val (x : ℝ) : (clipU x).val ≤ max 0 x :=
  max_le_max le_rfl (min_le_right _ _)

theorem val_le_clip (x : ℝ) : min 1 x ≤ (clipU x).val := le_max_right _ _

theorem triangle_gapL (x : ℝ) : (Vleft x).val ≤ (Uleft x).val + 1/3 := by
  have q := (Uleft x).property.1
  rcases le_or_gt x 1 with k|k
  · have v : x ≤ (Uleft x).val := (min_eq_right k).ge.trans (val_le_clip x)
    exact (clip_le_val _).trans (max_le (by linarith) (by linarith))
  have g : Uleft x = ⊤ := clip_up k.le
  rw [g]
  exact (Vleft x).property.2.trans (show (1:ℝ) ≤ 1+1/3 by norm_num)

theorem triangle_gapR (x : ℝ) : (Uright x).val ≤ (Vright x).val + 1/4 := by
  have q := (Vright x).property.1
  rcases le_or_gt x 2 with k|k
  · have g : Vright x = ⊤ := clip_up (by linarith)
    rw [g]
    exact (Uright x).property.2.trans (show (1:ℝ) ≤ 1+1/4 by norm_num)
  have v : 5-2*x ≤ (Vright x).val :=
    (min_eq_right (show 5-2*x ≤ 1 by linarith)).ge.trans (val_le_clip _)
  exact (clip_le_val _).trans (max_le (by linarith) (by linarith))

noncomputable def twoThird : U := ⟨2/3,by norm_num,by norm_num⟩

def claim_67 : Prop := (Pnum luka paperU paperV).val = 2/3 ∧
    Pnum luka paperU paperV = res luka (Vleft 0) (Uleft 0)

theorem prove_claim_67 : claim_67 := by
  have t := luka_tri.law luka_cont
  have e : res luka (Vleft 0) (Uleft 0) = twoThird := by
    apply Subtype.ext
    rw [luka_res,paper_zero.1,paper_zero.2]
    norm_num [twoThird]
  have a : twoThird ≤ Pnum luka paperU paperV := by
    rw [paper_eval,le_min_iff,sub_ge t,sub_ge t]
    constructor
    · intro x
      change max 0 (2/3 + (Vleft x).val - 1) ≤ (Uleft x).val
      exact max_le (Uleft x).property.1 (by linarith [triangle_gapL x])
    intro x
    change max 0 (2/3 + (Uright x).val - 1) ≤ (Vright x).val
    exact max_le (Vright x).property.1 (by linarith [triangle_gapR x])
  have k := le_antisymm (paper_upper luka 0) (e.le.trans a)
  exact ⟨congrArg Subtype.val (k.trans e),k⟩

theorem nm_lower : midU ≤ Pnum nilmin paperU paperV := by
  rw [paper_eval,le_min_iff,sub_ge nm_law,sub_ge nm_law]
  constructor
  · intro x
    by_cases k : 1 < midU.val + (Vleft x).val
    · rw [nm_hi k]
      have q : (1:ℝ)/2 < x := by
        change 1 < 1/2 + (clipU ((x+1)/3)).val at k
        have i := clip_le_val ((x+1)/3)
        rw [max_def] at i
        split at i <;> linarith
      exact (min_le_left _ _).trans ((le_min (show (1:ℝ)/2 ≤ 1 by norm_num) q.le).trans
        (val_le_clip x))
    rw [nm_lo (le_of_not_gt k)];exact bot_le
  intro x
  by_cases k : 1 < midU.val + (Uright x).val
  · have q : x < 2 := by
      change 1 < 1/2 + (clipU ((3-x)/2)).val at k
      have i := clip_le_val ((3-x)/2)
      rw [max_def] at i
      split at i <;> linarith
    rw [show Vright x = ⊤ from clip_up (by linarith)];exact le_top
  rw [nm_lo (le_of_not_gt k)];exact bot_le

theorem nm_limit : Tendsto (fun x => res nilmin (Vleft x) (Uleft x))
    (𝓝[<] ((1:ℝ)/2)) (𝓝 midU) := by
  have c : Continuous (fun x => negU (Vleft x)) := by
    have q : Continuous Vleft := clip_cont.comp (show Continuous (fun x : ℝ => (x+1)/3) by fun_prop)
    unfold negU
    exact Continuous.subtype_mk (continuous_const.sub q.subtype_val) _
  have v : negU (Vleft (1/2)) = midU := by
    apply Subtype.ext
    norm_num [negU,Vleft,clip_val,midU]
  have w := ((c.tendsto (1/2)).mono_left (nhdsWithin_le_nhds (s:=Iio (1/2))))
  rw [v] at w
  refine w.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1/2 by norm_num)] with x k
  have j : (Vleft x).val = (x+1)/3 := clip_mid (by linarith [k.1]) (by linarith [k.2])
  have i : (Uleft x).val = x := clip_mid k.1.le (by linarith [k.2])
  have q : Uleft x < Vleft x :=
    show (Uleft x).val < (Vleft x).val by rw [i,j];linarith [k.2]
  have l : Uleft x ≤ negU (Vleft x) :=
    show (Uleft x).val ≤ 1 - (Vleft x).val by rw [i,j];linarith [k.2]
  rw [nm_res,ite_eq_right q.not_ge,max_eq_left l]

def claim_68 : Prop := (Pnum nilmin paperU paperV).val = 1/2 ∧
    Tendsto (fun x => res nilmin (Vleft x) (Uleft x))
      (𝓝[<] ((1:ℝ)/2)) (𝓝 (Pnum nilmin paperU paperV))

theorem prove_claim_68 : claim_68 := by
  have p : Pnum nilmin paperU paperV = midU :=
    le_antisymm (ge_of_tendsto nm_limit (Eventually.of_forall (paper_upper nilmin))) nm_lower
  rw [claim_68,p]
  exact ⟨rfl,nm_limit⟩

noncomputable def startExp (m : ℝ) (n : ℕ) := m-((n:ℝ)+1)

noncomputable def leftExp (m : ℝ) (n : ℕ) (x : ℝ) :=
  min (ledge (-(startExp m n)) ⊤ (-x)) (clipU (Real.exp (x-m)))

theorem leftExp_val (m : ℝ) (n : ℕ) (x : ℝ) :
    leftExp m n x = if startExp m n ≤ x then clipU (Real.exp (x-m)) else ⊥ := by
  simp only [leftExp,ledge,neg_le_neg_iff]
  split
  · exact min_eq_right le_top
  exact min_eq_left bot_le

theorem exp_faces (m : ℝ) (n : ℕ) : Faces (leftExp m n) (ledge m ⊤) := by
  refine ⟨fun _ _ h => min_le_min (ledge_anti _ _ (neg_le_neg h))
      (clip_mono (Real.exp_le_exp.mpr (sub_le_sub_right h _))),
    ledge_anti _ _,((ledge_usc _ _).comp continuous_neg).inf
      ((clip_cont.comp (Real.continuous_exp.comp (continuous_id.sub continuous_const))).upperSemicontinuous),
    ledge_usc _ _,⟨startExp m n-1,?_⟩,⟨m+1,?_⟩,fun x => max_eq_top.mpr ?_⟩
  · simp [leftExp_val]
  · simp [ledge]
  rcases le_total x m with i|i
  · exact Or.inr (ite_eq_left i)
  left
  have q : startExp m n ≤ x := by unfold startExp;linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [leftExp_val,ite_eq_left q]
  exact clip_up (Real.one_le_exp_iff.mpr (sub_nonneg.mpr i))

noncomputable def expF (m : ℝ) (n : ℕ) : FN := ⟨_,(exp_faces m n).number⟩

theorem exp_eval (m : ℝ) (n : ℕ) (x : ℝ) :
    (expF m n x).val = if x ∈ Icc (startExp m n) m then Real.exp (x-m) else 0 := by
  change (min (leftExp m n x) (ledge m ⊤ x)).val = _
  simp only [leftExp_val,ledge,mem_Icc]
  by_cases i : startExp m n ≤ x
  · by_cases k : x ≤ m
    · rw [ite_eq_left i,ite_eq_left k,ite_eq_left (And.intro i k),min_eq_left le_top,
        clip_mid (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr k))]
    rw [ite_eq_right k,min_eq_right bot_le,ite_eq_right (fun h => k h.2)]
    rfl
  rw [ite_eq_right i,min_eq_left bot_le,ite_eq_right (fun h => i h.1)]
  rfl

def OneSided (m : ℝ) := {u : FN // supp u.val ⊆ Iic m}

noncomputable def pSide (T : Op) (m : ℝ) (u v : OneSided m) := Pnum T u.val v.val

noncomputable def expNet (m : ℝ) (n : ℕ) : OneSided m := by
  refine ⟨expF m n,closure_minimal ?_ isClosed_Iic⟩
  intro x p
  change 0 < (expF m n x).val at p
  rw [exp_eval] at p
  split at p
  · exact (show x ∈ Icc _ _ from by assumption).2
  exact (lt_irrefl _ p).elim

theorem exp_order (m : ℝ) (i j : ℕ) :
    pSide luka m (expNet m i) (expNet m j) = subV luka (leftExp m j) (leftExp m i) := by
  have e (k) : faceL (expF m k) = leftExp m k ∧ faceR (expF m k) = ledge m ⊤ :=
    (exp_faces m k).back
  change orderV luka (expF m i) (expF m j) = _
  rw [formV,(e _).1,(e _).1,(e _).2,(e _).2,(sub_enr (luka_tri.law luka_cont)).self,
    min_eq_left le_top]

theorem exp_reverse (m : ℝ) {i j : ℕ} (h : i ≤ j) :
    pSide luka m (expNet m j) (expNet m i) = ⊤ := by
  rw [exp_order,sub_top (luka_tri.law luka_cont)]
  intro x
  rw [leftExp_val,leftExp_val]
  split
  · rename_i p
    have k : startExp m j ≤ x := by
      unfold startExp at *
      linarith [show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast h]
    rw [ite_eq_left k]
  exact bot_le

theorem exp_forward (m : ℝ) : Fwd (pSide luka m) (expNet m) := by
  have c : Tendsto (fun i : ℕ => Real.exp (-(i:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine top_unique (le_of_forall_lt_imp_le_of_dense fun a p => ?_)
  obtain ⟨n,k⟩ := eventually_atTop.mp
    (c.eventually (gt_mem_nhds (sub_pos.mpr (show a.val < 1 from p))))
  refine le_iSup_of_le n (le_iInf fun i => le_iInf fun j => ?_)
  change a ≤ pSide luka m (expNet m i.val) (expNet m j.val)
  rw [exp_order,sub_ge (luka_tri.law luka_cont)]
  intro x
  rw [leftExp_val,leftExp_val]
  by_cases h : startExp m i.val ≤ x
  · rw [ite_eq_left h]
    split
    · exact luka_tri.snd _ _
    rw [luka_tri.zero'];exact bot_le
  rw [ite_eq_right h]
  split
  · have u : x-m ≤ -(i.val:ℝ) := by unfold startExp at h;linarith
    have z := (Real.exp_le_exp.mpr u).trans_lt (k i.val i.property)
    change max 0 (a.val+(clipU (Real.exp (x-m))).val-1) ≤ (0:ℝ)
    have l : (clipU (Real.exp (x-m))).val ≤ Real.exp (x-m) :=
      (clip_le_val _).trans_eq (max_eq_right (Real.exp_pos _).le)
    exact max_le le_rfl (by linarith)
  rw [luka_tri.zero']

theorem exp_no_lim (m : ℝ) (z : OneSided m) : ¬ YLim (pSide luka m) (expNet m) z := by
  intro h
  have t := luka_tri.law luka_cont
  obtain ⟨x,i⟩ := z.val.property.faces.zeroL
  obtain ⟨n,l⟩ := exists_nat_gt (m-x)
  have v : startExp m n ≤ x := by unfold startExp;linarith
  have q : pSide luka m z (expNet m n) = ⊤ := by
    rw [h]
    exact top_unique (le_iSup_of_le n (le_iInf fun j => (exp_reverse m j.property).ge))
  have p : leftExp m n x ≤ faceL z.val x := by
    have w := ((orderV_top t).mp q).1 x
    change faceL (expF m n) x ≤ _ at w
    rwa [show faceL (expF m n) = leftExp m n from (exp_faces m n).back.1] at w
  rw [i,leftExp_val,ite_eq_left v] at p
  have r : 0 < (clipU (Real.exp (x-m))).val :=
    (lt_min zero_lt_one (Real.exp_pos _)).trans_le (val_le_clip _)
  exact r.not_ge p

def claim_69 : Prop := (∀ (n : ℕ) (x : ℝ), (expF 0 n x).val =
    if x ∈ Icc (-((n:ℝ)+1)) (0:ℝ) then Real.exp x else 0) ∧
    Fwd (pSide luka 0) (expNet 0) ∧ (∀ z, ¬ YLim (pSide luka 0) (expNet 0) z) ∧
    ∀ m : ℝ, ¬ YComplete (pSide luka m)

theorem prove_claim_69 : claim_69 := by
  refine ⟨fun n x => ?_,exp_forward _,exp_no_lim _,fun m h => ?_⟩
  · simpa only [startExp,zero_sub,sub_zero] using exp_eval 0 n x
  obtain ⟨z,k⟩ := h ℕ (expNet m) (exp_forward m)
  exact exp_no_lim m z k

theorem prior_cut {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) (x : ℝ) :
    Prior u.l r x ↔ x ≤ cutL u.val r := by
  have l (y : ℝ) : r ≤ u.l (-y) ↔ cutL u.val r ≤ y := by
    have w := u.number.levelL p (x:=y)
    rw [u.left] at w
    exact w
  exact ⟨fun k => le_of_not_gt fun h => (k _ h).not_ge ((l _).mpr le_rfl),
    fun k y h => lt_of_not_ge fun g => h.not_ge (k.trans ((l y).mp g))⟩

theorem prior_flip_cut {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) (x : ℝ) :
    Prior (flipB u).l r (-x) ↔ cutR u.val r ≤ x := by
  have l (y : ℝ) : r ≤ u.r y ↔ y ≤ cutR u.val r := by
    have w := u.number.levelR p (x:=y)
    rw [u.right] at w;exact w
  constructor
  · intro k
    refine le_of_not_gt fun h => ?_
    have v : u.r (- -cutR u.val r) < r := k _ (neg_lt_neg h)
    rw [neg_neg] at v
    exact v.not_ge ((l _).mpr le_rfl)
  intro k y h
  exact lt_of_not_ge fun g => (neg_lt_neg h).not_ge (((l _).mp g).trans
    (k.trans (neg_neg x).ge))

def LowerFormula (r : U) (u w : Curve) := ∀ x,
    faceL w x = res min r (faceL u x) ∧
    faceR w x = if x ≤ cutL u r then ⊤ else min r (faceR u x)

def UpperFormula (r : U) (u w : Curve) := ∀ x,
    (faceL w x = if x < cutR u r then min r (faceL u x) else ⊤) ∧
    faceR w x = res min r (faceR u x)

noncomputable def lifted {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) : BN M :=
  flipB (lowered (flipB u) p)

theorem lowered_formula {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) :
    LowerFormula r u.val (lowered u p).val := by
  intro x
  rw [BN.left,BN.left,BN.right,BN.right]
  refine ⟨rfl,?_⟩
  classical
  rw [lowered_r];exact if_congr (prior_cut u p x) rfl rfl

theorem lifted_formula {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) :
    UpperFormula r u.val (lifted u p).val := by
  intro x
  rw [BN.left,BN.left,BN.right,BN.right]
  refine ⟨?_,rfl⟩
  change (lowered (flipB u) p).r (-x) = _
  rw [lowered_r]
  by_cases k : cutR u.val r ≤ x
  · rw [ite_eq_left ((prior_flip_cut u p x).mpr k),ite_eq_right k.not_gt]
  rw [ite_eq_right (mt (prior_flip_cut u p x).mp k),ite_eq_left (lt_of_not_ge k)]
  rfl

theorem lifted_tensor {M : Radius} (u : BN M) {r : U} (p : ⊥ < r) :
    Tns min (revR (PB min)) r u (lifted u p) := by
  intro y
  have k := lowered_tensor (flipB u) p (flipB y)
  change PB min y (lifted u p) = res min r (PB min y u)
  rw [PB_flip] at k
  rw [← PB_flip min (lifted u p) y,lifted,flip_flip]
  exact k

def claim_70 : Prop := ∀ (M : Radius) (r : U), ⊥ < r → r < ⊤ → ∀ u : BN M,
    (∃ w : BN M, LowerFormula r u.val w.val ∧ Tns min (PB min) r u w) ∧
    (∃ w : BN M, UpperFormula r u.val w.val ∧ Tns min (revR (PB min)) r u w)

theorem prove_claim_70 : claim_70 := fun _ _ p _ u =>
  ⟨⟨_,lowered_formula u p,lowered_tensor u p⟩,⟨_,lifted_formula u p,lifted_tensor u p⟩⟩

theorem paired_box (u v : FN) : ∃ (M : Radius) (f g : BN M), f.val = u.val ∧ g.val = v.val := by
  have k := u.property.compact.union v.property.compact
  obtain ⟨a,i⟩ := k.bddBelow
  obtain ⟨b,j⟩ := k.bddAbove
  let M : Radius := ⟨|a|+|b|+1,by linarith [abs_nonneg a,abs_nonneg b]⟩
  have h : supp u.val ∪ supp v.val ⊆ Icc (-M.val) M.val := by
    intro x m
    change -(|a|+|b|+1) ≤ x ∧ x ≤ |a|+|b|+1
    constructor
    · linarith [neg_le_abs a,abs_nonneg b,show a ≤ x from i m]
    linarith [le_abs_self b,abs_nonneg a,show x ≤ b from j m]
  obtain ⟨f,r⟩ := FN_bounded u.property (subset_union_left.trans h)
  obtain ⟨g,s⟩ := FN_bounded v.property (subset_union_right.trans h)
  exact ⟨M,f,g,r,s⟩

theorem lower_unique {r : U} {u f g : Curve} (a : Fuzzy f) (b : Fuzzy g)
    (k : LowerFormula r u f) (l : LowerFormula r u g) : f = g :=
  a.inj b (funext fun x => (k x).1.trans (l x).1.symm) (funext fun x => (k x).2.trans (l x).2.symm)

theorem upper_unique {r : U} {u f g : Curve} (a : Fuzzy f) (b : Fuzzy g)
    (k : UpperFormula r u f) (l : UpperFormula r u g) : f = g :=
  a.inj b (funext fun x => (k x).1.trans (l x).1.symm) (funext fun x => (k x).2.trans (l x).2.symm)

theorem unrestricted_min (r : U) (p : ⊥ < r) (u : FN) :
    (∃ w : FN, LowerFormula r u w ∧ Tns min (Pnum min) r u w) ∧
    (∃ w : FN, UpperFormula r u w ∧ Tns min (revR (Pnum min)) r u w) := by
  obtain ⟨M,f,_,e,_⟩ := paired_box u u
  let w : FN := ⟨_,(lowered f p).number⟩
  let z : FN := ⟨_,(lifted f p).number⟩
  have a : LowerFormula r u w := by rw [← e];exact lowered_formula f p
  have b : UpperFormula r u z := by rw [← e];exact lifted_formula f p
  refine ⟨⟨w,a,fun v => ?_⟩,⟨z,b,fun v => ?_⟩⟩
  · obtain ⟨N,h,g,i,j⟩ := paired_box u v
    have q := lowered_tensor h p g
    rw [PB_form,PB_form,j,i] at q
    have l := lowered_formula h p
    rw [i] at l
    rw [lower_unique (lowered h p).number w.property l a] at q
    exact q
  obtain ⟨N,h,g,i,j⟩ := paired_box u v
  have q : PB min g (lifted h p) = res min r (PB min g h) := lifted_tensor h p g
  rw [PB_form,PB_form,j,i] at q
  have l := lifted_formula h p
  rw [i] at l
  rw [upper_unique (lifted h p).number z.property l b] at q
  exact q

def NoProper {X : Type} (T : Op) (R : RelU X) :=
  ∀ r, ⊥ < r → r < ⊤ → ∀ u w, Tns T R r u w → w = u

def claim_71 : Prop := ∀ T : Op, Tri T → Cont T → NoProper T (Pnum T) ∧ NoProper T (revR (Pnum T))

theorem refute_claim_71 : ¬ claim_71 := by
  intro h
  let M : Radius := ⟨1,zero_lt_one⟩
  let v := flatB M midU
  let u : FN := ⟨v.val,v.number⟩
  have p : ⊥ < qtr := show (0:ℝ) < 1/4 by norm_num
  have k : qtr < ⊤ := show (1:ℝ)/4 < 1 by norm_num
  obtain ⟨w,l,m⟩ := (unrestricted_min qtr p u).2
  have q := (h min min_tri min_cont).2 qtr p k u w m
  have z : faceR u 0 = midU := (congrFun v.right 0).trans (peg_zero M midU)
  have y := (l 0).2
  rw [q,z,min_law.rtop.mpr (show qtr ≤ midU from show (1:ℝ)/4 ≤ 1/2 by norm_num)] at y
  exact (show midU < ⊤ from show (1:ℝ)/2 < 1 by norm_num).ne y

def claim_72 : Prop := ∀ r : U, ⊥ < r → ∀ u : FN,
    (∃ w : FN, LowerFormula r u w ∧ Tns min (Pnum min) r u w) ∧
    (∃ w : FN, UpperFormula r u w ∧ Tns min (revR (Pnum min)) r u w)

theorem prove_claim_72 : claim_72 := unrestricted_min

def CrispAt {X : Type} (R : RelU X) (a : U) :=
  (∀ x, a ≤ R x x) ∧ (∀ x y z, a ≤ R x y → a ≤ R y z → a ≤ R x z) ∧
    ∀ x y, a ≤ R x y → a ≤ R y x → x = y

def TransAt {X : Type} (R : RelU X) (a : U) :=
  ∀ x y z, a ≤ R x y → a ≤ R y z → a ≤ R x z

noncomputable def testF (x : U) : FN :=
  let v := flatB (⟨1,zero_lt_one⟩ : Radius) x
  ⟨_,v.number⟩

theorem testF_eq {T : Op} (t : Law T) (x y : U) :
    Pnum T (testF x) (testF y) = res T x y :=
  (PB_form T (flatB (⟨1,zero_lt_one⟩ : Radius) x) (flatB _ y)).symm.trans (flat_eq t _ _ _)

theorem testF_inj : Function.Injective testF := by
  intro x y h
  have q := testF_eq min_law ⊤ x
  rw [h,testF_eq min_law,min_law.rt,min_law.rt] at q
  exact q.symm

theorem crisp_threshold {T : Op} (t : Law T) (a : U) :
    CrispAt (Pnum T) a ↔ a = ⊤ := by
  constructor
  · intro h
    apply testF_inj
    apply h.2.2
    · rw [testF_eq t,t.rtop.mpr le_top];exact le_top
    rw [testF_eq t,t.rt]
  rintro rfl
  have e := Pnum_enr t
  exact ⟨fun x => (e.self x).ge,
    fun _ _ _ i j => (e.trans (top_unique i) (top_unique j)).ge,
    fun _ _ i j => Pnum_sep t _ _ (top_unique i) (top_unique j)⟩

theorem trans_iff_idem {T : Op} (t : Law T) (a : U) :
    TransAt (Pnum T) a ↔ IdemT T a := by
  constructor
  · intro h
    have v := h (testF ⊤) (testF a) (testF (T a a))
    simp only [testF_eq t,t.rt] at v
    exact le_antisymm (t.fst _ _) (v le_rfl (t.gc.mpr le_rfl))
  exact fun h x y z i j => h.ge.trans ((t.mono i j).trans ((Pnum_enr t).comp x y z))

def claim_73 : Prop := ∀ T : Op, Law T → ∀ a, ⊥ < a → CrispAt (Pnum T) a

theorem refute_claim_73 : ¬ claim_73 :=
  fun h => (show midU < ⊤ from show (1:ℝ)/2 < 1 by norm_num).ne
    ((crisp_threshold min_law midU).mp (h _ min_law _ (show (0:ℝ) < 1/2 by norm_num)))

def claim_74 : Prop := ∀ T : Op, Law T → ∀ a,
    (CrispAt (Pnum T) a ↔ a = ⊤) ∧ (TransAt (Pnum T) a ↔ IdemT T a)

theorem prove_claim_74 : claim_74 := fun _ t a => ⟨crisp_threshold t a,trans_iff_idem t a⟩

def StrictPref {X : Type} (R : RelU X) (x y : X) := R y x < R x y

def AcyclicPref {X : Type} (R : RelU X) := ∀ x, ¬ Relation.TransGen (StrictPref R) x x

theorem min_strict {X : Type} {R : RelU X} (e : Enr min R) {x y z : X}
    (h : StrictPref R x y) (k : StrictPref R y z) : StrictPref R x z := by
  have p := e.comp x y z
  refine lt_of_not_ge fun q => ?_
  rcases le_total (R x y) (R y z) with i|i
  · apply h.not_ge
    exact (le_min i ((min_eq_left i).ge.trans (p.trans q))).trans (e.comp y z x)
  apply k.not_ge
  exact (le_min ((min_eq_right i).ge.trans (p.trans q)) i).trans (e.comp z x y)

def claim_75 : Prop := ∀ (X : Type) (R : RelU X), Enr min R → AcyclicPref R

theorem prove_claim_75 : claim_75 := by
  intro X R e x h
  have q {y z : X} (p : Relation.TransGen (StrictPref R) y z) : StrictPref R y z := by
    induction p with
    | single k => exact k
    | tail _ k ih => exact min_strict e ih k
  exact (lt_irrefl (R x x)) (q h)

def Falls (T : Op) (a b : U) := Block T a b ∧ ∃ x ∈ Ioo a b, T x x = a

theorem falls_of_not_rigid {T : Op} {a b : U} (h : Block T a b) (t : Tri T)
    (k : ¬ Rigid T a b) : Falls T a b := by
  have m : ¬ ∀ x y, a < x → a < y → a < T x y := fun p => k ⟨h,p⟩
  push Not at m
  obtain ⟨x,y,i,j,q⟩ := m
  have w := lt_min i j
  have o := (t.mono (min_le_left x y) (min_le_right x y)).trans q
  have v : min x y < b := lt_of_not_ge fun r =>
    h.lt.not_ge (h.right.ge.trans ((t.mono r r).trans o))
  exact ⟨h,_,⟨w,v⟩,le_antisymm o (h.left.ge.trans (t.mono w.le w.le))⟩

theorem Block.strict {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {x y z : U} (p : a < T x y) (i : x < z) (j : z ≤ b) : T x y < T z y := by
  obtain ⟨d,q⟩ := divide t c i.le
  have k : d < b := lt_of_not_ge fun g => i.not_ge (by
    rw [← q,t.comm];exact ((idem_mul t c h.right).trans (min_eq_right j)).ge.trans (t.mono g le_rfl))
  have m := h.decrease t c (p.trans_le (t.mono i.le le_rfl)) k
  rwa [← t.assoc,t.comm d z,q] at m

theorem zero_root {T : Op} {a b : U} (h : Falls T a b) (t : Tri T) (c : Cont T) :
    ∃ z ∈ Ioo a b, T z z = a ∧ ∀ y, z < y → y ≤ b → a < T z y := by
  obtain ⟨l,x,p,e⟩ := h
  let S := {y | T y y = a}
  have u : IsClosed S := isClosed_eq (c.comp (continuous_id.prodMk continuous_id)) continuous_const
  let z := sSup S
  have i : a < z := p.1.trans_le (le_sSup (s:=S) e)
  have j : T z z = a := u.sSup_mem ⟨x,e⟩
  have k : z < b := lt_of_not_ge fun q =>
    l.lt.not_ge (l.right.ge.trans ((t.mono q q).trans_eq j))
  refine ⟨z,⟨i,k⟩,j,fun y w g => lt_of_not_ge fun o => ?_⟩
  obtain ⟨d,m⟩ := divide t c w.le
  have dl : a < d := i.trans_le (m.ge.trans (t.snd _ _))
  have dr : d < b := lt_of_not_ge fun q => w.not_ge (by
    have v : T b y = y := (idem_mul t c l.right).trans (min_eq_right g)
    exact v.ge.trans ((t.mono q le_rfl).trans_eq ((t.comm d y).trans m)))
  obtain ⟨r,hr,eq⟩ := l.root t c ⟨dl,dr⟩
  have rd : d < r := by
    have f := l.decrease t c hr.1 hr.2
    rwa [eq] at f
  have v : z < T r y :=
    ((t.comm d y).trans m).symm.trans_lt (l.strict t c
      (by rw [t.comm d y,m];exact i) rd hr.2.le)
  have z' : T (T r y) (T r y) = a := by
    rw [t.comm r y,t.assoc,← t.assoc r y r,t.comm r y,t.assoc y r r,eq,m]
    rw [t.comm]
    exact le_antisymm o (l.left.ge.trans (t.mono i.le (i.trans w).le))
  exact v.not_ge (le_sSup (s:=S) z')

theorem iter_anti {T : Op} (t : Tri T) {z b : U} : Antitone (iterT T b z) :=
  antitone_nat_of_succ_le fun _ => t.snd _ _

theorem iter_low {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) {n m : ℕ} (i : n < m) (q : a < iterT T b z n) :
    iterT T b z m < iterT T b z n :=
  (iter_anti t (Nat.succ_le_iff.mpr i)).trans_lt (h.decrease t c q k.2)

theorem iter_pos_limit {T : Op} {a b : U} (h : Block T a b) (t : Tri T) (c : Cont T)
    {z : U} (k : z ∈ Ioo a b) {N : ℕ} {u : U} (l : a < u)
    (w : iterT T b z N = u) (v : T u u = a) (d : ∀ y, u < y → y ≤ b → a < T u y)
    (n : ℕ) : a < iterT T b z n ↔ n < N * 2 := by
  have r (m : ℕ) (p : m < N) : u < iterT T b z m := by
    have i := l.trans_le (w.ge.trans (iter_anti t p.le))
    exact w.symm.trans_lt (iter_low h t c k p i)
  constructor
  · intro e
    refine lt_of_not_ge fun g => e.not_ge ((iter_anti t g).trans_eq ?_)
    rw [mul_two,iterT_add h t c k.1,w,v]
  intro e
  rcases lt_or_ge n N with i|i
  · exact l.trans (r _ i)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le i
  rw [iterT_add h t c k.1,w]
  exact d _ (r m (by omega)) (iterT_box h t k.1 _).2

def beforeCut (i j : PairN) : Prop :=
  beforeN i j ∨ 2^(i.1+j.1)*2 ≤ i.2*2^j.1

theorem trunc_scale {T : Op} {a b : U} (v₀ : Falls T a b) (t : Tri T) (c : Cont T) :
    ∃ f : PairN → U, Scale T a b f beforeCut := by
  have h := v₀.1
  obtain ⟨x,⟨i,j⟩,xz,xm⟩ := zero_root v₀ t c
  obtain ⟨g,g0,m,q,e⟩ := h.roots t c x i j
  let f : PairN → U := fun i => iterT T b (g i.1) i.2
  have d (n k r : ℕ) : iterT T b (g n) k = iterT T b (g (n+r)) (k*2^r) := by
    induction r with
    | zero => rw [pow_zero,mul_one,Nat.add_zero]
    | succ r v =>
      rw [v,pow_succ,← mul_assoc,← Nat.add_assoc]
      exact iterT_twice t (q _) _
  have cut (n : ℕ) : iterT T b (g n) (2^n) = x := by
    have z := d 0 1 n
    rw [Nat.zero_add,one_mul,g0] at z
    rw [← z]
    change T x b = x
    rw [t.comm,idem_mul t c h.right,min_eq_right j.le]
  refine ⟨f,fun i => iterT_box h t (m _).1 _,?_,?_,?_⟩
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change iterT T b (g n) k ≤ iterT T b (g r) w ↔ _
    rw [d n k r,d r w n,Nat.add_comm r n]
    change _ ↔ w * 2^n ≤ k * 2^r ∨ 2^(n+r)*2 ≤ k * 2^r
    have o := iter_pos_limit h t c (m (n+r)) i (cut (n+r)) xz xm
    constructor
    · intro l
      rcases le_or_gt (w*2^n) (k*2^r) with s|s
      · exact Or.inl s
      exact Or.inr (le_of_not_gt fun m' =>
        (iter_low h t c (m (n+r)) s ((o _).mpr m')).not_ge l)
    rintro (s|s)
    · exact iter_anti t s
    exact (le_of_not_gt (mt (o _).mp s.not_gt)).trans (iterT_box h t (m _).1 _).1
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change T (iterT T b (g n) k) (iterT T b (g r) w) = _
    rw [d n k r,d r w n,Nat.add_comm r n,← iterT_add h t c (m _).1]
    rfl
  intro x y l v w
  have p : x < T (⨆ n, g n) y := by
    rw [e,idem_mul t c h.right,min_eq_right w];exact v
  rw [lc_sup t c.left] at p
  obtain ⟨n,k⟩ := lt_iSup_iff.mp p
  obtain ⟨u,i⟩ := iInf_lt_iff.mp ((iterT_limit h t c (m n)).trans_lt (l.trans_lt v))
  have j : ∃ r, iterT T b (g n) r < y := ⟨u,i⟩
  have r := Nat.find_spec j
  obtain ⟨o,s⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find j ≠ 0 from by
    intro z;rw [z] at r;exact w.not_gt r)
  have a' := le_of_not_gt (Nat.find_min j (show o < Nat.find j by rw [s];exact Nat.lt_succ_self _))
  rw [s] at r
  exact ⟨(n,o+1),k.trans_le (t.mono le_rfl a'),r⟩

def LukaOn (T : Op) (a b : U) :=
  ∃ f : U → U, StrictMono f ∧ range f = Icc a b ∧ ∀ x y, T (f x) (f y) = f (luka x y)

theorem luka_falls : Falls luka ⊥ ⊤ := by
  refine ⟨⟨luka_tri.zero _,luka_tri.one _,bot_lt_top,fun x k j e => ?_⟩,midU,
    ⟨show (0:ℝ) < 1/2 by norm_num,show (1:ℝ)/2 < 1 by norm_num⟩,?_⟩
  · have a : max 0 (x.val+x.val-1) = x.val := congrArg Subtype.val e
    exact (max_lt (show 0 < x.val from k)
      (show x.val+x.val-1 < x.val by linarith [show x.val < 1 from j])).ne a
  apply Subtype.ext
  norm_num [luka_val,midU]

theorem luka_rep {T : Op} {a b : U} (h : Falls T a b) (t : Tri T) (c : Cont T) :
    LukaOn T a b := by
  obtain ⟨f,p⟩ := trunc_scale luka_falls luka_tri luka_cont
  obtain ⟨g,q⟩ := trunc_scale h t c
  refine ⟨extendS a f g,fun _ _ k => extend_lt p q bot_le k le_top,?_,fun x y =>
    le_antisymm (extend_mul_le luka_tri (t.law c) p q x y) ?_⟩
  · refine Set.Subset.antisymm ?_ fun x k => ⟨_,extend_inv q p k⟩
    rintro _ ⟨x,rfl⟩
    exact extend_mem q x
  have w := extend_mul_le t (luka_tri.law luka_cont) q p (extendS a f g x) (extendS a f g y)
  rw [extend_inv p q (show x ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩),
    extend_inv p q (show y ∈ Icc (⊥ : U) ⊤ from ⟨bot_le,le_top⟩)] at w
  have k : T (extendS a f g x) (extendS a f g y) ∈ Icc a b :=
    ⟨h.1.left.ge.trans (t.mono (extend_mem q x).1 (extend_mem q y).1),
      (t.fst _ _).trans (extend_mem q x).2⟩
  exact (extend_mono w).trans_eq (extend_inv q p k)

theorem noS_block {T : Op} (t : Law T) (c : Cont T) (k : ¬ SCond T) :
    ∃ a b, ⊥ < a ∧ a < b ∧ Block T a b ∧ LukaOn T a b := by
  have w := mt (products_s t c) k
  unfold ProductBlocks at w
  push Not at w
  obtain ⟨x,h,i,j⟩ := w
  have o := non_block t.toTri c h
  have p : ¬ Rigid T (floorT T x) (fixAt T x) := fun v => j (product_rep v t.toTri c)
  exact ⟨_,_,i,o.lt,o,luka_rep (falls_of_not_rigid o t.toTri p) t.toTri c⟩

def claim_76 : Prop := ∀ T : Op, Tri T → Cont T → ¬ SCond T →
    ∃ a b, ⊥ < a ∧ a < b ∧ IdemT T a ∧ IdemT T b ∧ LukaOn T a b

theorem prove_claim_76 : claim_76 := by
  intro T a c k
  obtain ⟨l,r,p,q,i,s⟩ := noS_block (a.law c) c k
  exact ⟨l,r,p,q,i.left,i.right,s⟩

theorem luka_boost {T : Op} (t : Law T) {a b x : U} (h : LukaOn T a b)
    (i : x ∈ Ioo a b) : a < res T x a := by
  obtain ⟨f,k,w,v⟩ := h
  have z : f ⊥ = a := by
    have l : a ≤ f ⊥ := (show f ⊥ ∈ Icc a b by rw [← w];exact mem_range_self _).1
    obtain ⟨r,rfl⟩ := show a ∈ range f by rw [w];exact ⟨le_rfl,(i.1.trans i.2).le⟩
    exact le_antisymm (k.monotone bot_le) l
  obtain ⟨p,rfl⟩ := show x ∈ range f by rw [w];exact ⟨i.1.le,i.2.le⟩
  have u : p < ⊤ := lt_of_le_of_ne le_top (by
    rintro rfl
    obtain ⟨r,e⟩ := show b ∈ range f by rw [w];exact ⟨(i.1.trans i.2).le,le_rfl⟩
    exact i.2.not_ge (e.ge.trans (k.monotone le_top)))
  have n : ⊥ < negU p := show 0 < 1-p.val by exact sub_pos.mpr u
  have q : luka p (negU p) = ⊥ := by
    apply Subtype.ext
    change max 0 (p.val+(1-p.val)-1) = (0:ℝ)
    rw [show p.val+(1-p.val)-1=0 by ring,max_self]
  exact (z.symm.trans_lt (k n)).trans_le (t.gc.mpr (by rw [v,q,z]))

theorem idem_below_res {T : Op} (t : Law T) (c : Cont T) {p x y : U}
    (k : IdemT T p) (i : p ≤ x) (j : y < p) : res T x y = y := by
  have z : T p (res T x y) ≤ y := (t.mono i le_rfl).trans (t.mulres x y)
  rw [idem_mul t.toTri c k] at z
  exact le_antisymm ((min_le_iff.mp z).resolve_left j.not_ge) (t.right x y)

theorem flat_mid {M : Radius} (x : U) {r : ℝ} (j : r ∈ Ioo (-M.val) M.val) :
    (flatB M x).r r = x ∧ ContinuousAt (flatB M x).r r := by
  have k (y : ℝ) (i : y ∈ Ioo (-M.val) M.val) : (flatB M x).r y = x := by
    change peg M M.val x y = _
    rw [peg_val _ i.1,min_self,ite_eq_left i.2.le]
  exact ⟨k r j,(continuousAt_const (y:=x)).congr
    (by filter_upwards [Ioo_mem_nhds j.1 j.2] with y a;exact (k y a).symm)⟩

theorem flat_dir {M : Radius} {T : Op} (t : Law T) {p : U} (h : ⊥ < p) :
    DirectedR (PB T) (range fun z : Iio p => flatB M z.val) := by
  refine ⟨⟨flatB M ⊥,⟨⟨⊥,h⟩,rfl⟩⟩,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨flatB M (max x.val y.val),
    ⟨⟨_,max_lt (mem_Iio.mp x.property) (mem_Iio.mp y.property)⟩,rfl⟩,
    (flat_eq t M _ _).trans (t.rtop.mpr (le_max_left _ _)),
    (flat_eq t M _ _).trans (t.rtop.mpr (le_max_right _ _))⟩

theorem under_flat {M : Radius} {T : Op} (t : Law T) {p : U} (h : ⊥ < p) {w : BN M}
    (b : Below0 (PB T) w (flatB M p)) {r : ℝ} (j : r ∈ Ioo (-M.val) M.val) :
    w.r r < p := by
  obtain ⟨_,⟨z,rfl⟩,k⟩ := b _ (flat_dir t h) _ (flat_join t p h) ((PB_enr t).self _)
  exact (((PB_top t).mp k).2 r).trans_lt ((flat_mid z.val j).1.trans_lt z.property)

def claim_77 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    ∀ p q x, ⊥ < p → IdemT T p → LukaOn T p q → x ∈ Ioo p q →
      PB T (flatB M x) (flatB M p) = res T x p ∧ p < res T x p ∧
      ∀ (r : ℝ) (a : U), r ∈ Ioo (-M.val) M.val → p < a → a < x →
        let h := startB (peg M r a)
        Below0 (PB T) h (flatB M x) ∧ dMap (PB T) (flatB M x) h = ⊤ ∧
        (∀ w, Below0 (PB T) w (flatB M p) → w.r r < p ∧ PB T h w < p) ∧
        dMap (PB T) (flatB M p) h ≤ p ∧ ¬ DFunctor T (@PB M T)

theorem prove_claim_77 : claim_77 := by
  intro M T u c p q x j m b g
  have t := u.law c
  have v := luka_boost t b g
  refine ⟨flat_eq t _ _ _,v,fun r a l i k => ?_⟩
  intro h
  have e := PB_enr (M:=M) t
  obtain ⟨o,w⟩ := flat_mid x l
  have s : Below0 (PB T) h (flatB M x) :=
    (pb_basis t c _).1 (Or.inl ⟨rfl,r,a,⟨l.1.le,l.2.le⟩,fun _ => w,j.trans i,k.trans_eq o.symm,rfl⟩)
  have d : dMap (PB T) (flatB M x) h = ⊤ := cone_mem e s
  have y : h.r r = a := by
    change peg M r a r = a
    rw [peg_val _ l.1,min_eq_left l.2.le,ite_eq_left le_rfl]
  have a₁ (z) (k' : Below0 (PB T) z (flatB M p)) : z.r r < p ∧ PB T h z < p := by
    have b' := under_flat t j k' l
    have c' := right_eval (T:=T) h z r
    rw [y,idem_below_res t c m i.le b'] at c'
    exact ⟨b',c'.trans_lt b'⟩
  have a₂ : dMap (PB T) (flatB M p) h ≤ p := iSup_le fun z => (a₁ _ z.property).2.le
  refine ⟨s,d,a₁,a₂,fun k' => ?_⟩
  have a₃ := (k'.2 (flatB M x) (flatB M p)).trans (iInf_le _ h)
  rw [flat_eq t,d,t.rt] at a₃
  exact v.not_ge (a₃.trans a₂)

def claim_78 : Prop := ∀ T : Op, Law T → ∀ a : U,
    IsClosed {z : U × U | a ≤ res T z.1 z.2}

theorem prove_claim_78 : claim_78 :=
  fun _ t a => t.rUSC.isClosed_preimage a

def claim_79 : Prop := ∀ (M : Radius) (T : Op), Law T → ∀ f g : Wing M,
    WR T f g = subBox M T f g ∧ revR (WR T) f g = subBox M T (reflect g) (reflect f)

theorem prove_claim_79 : claim_79 :=
  fun _ _ t f g => ⟨(tail_sub t f.tail g.tail).symm,
    (tail_sub t g.tail f.tail).symm.trans rev_box_check.symm⟩

def claim_80 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Conical T R → Conical T (revR R) → ∀ f, ForwardIdeal R f →
      IdealR R (OneSet f) ∧ coneV R (OneSet f) = f ∧
      ∀ z, Colim T R f z → JoinR R (OneSet f) z

theorem prove_claim_80 : claim_80 := fun _ _ _ e j m _ k =>
  ⟨k.oneideal e j m,(k.core e m).symm,fun _ c => k.join e m c⟩

def claim_81 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    Conical T R → ∀ f, ForwardIdeal R f → ∀ S, Set.Finite S → ∀ z,
      Join0 R S z → f z = ⨅ x : S, f x.val

theorem prove_claim_81 : claim_81 :=
  fun _ _ _ e j _ k _ h _ p => k.fin e h (j.enhance e p)

def claim_82 : Prop := ∀ (T : Op), Tri T → Cont T → ∀ x,
    IsGreatest {p | IdemT T p ∧ p ≤ x} (floorT T x) ∧
    IsLeast {p | IdemT T p ∧ x ≤ p} (fixAt T x)

theorem prove_claim_82 : claim_82 :=
  fun _ t c x => ⟨⟨floor_spec t c x,fun _ h => le_floor h.1 h.2⟩,
    ⟨⟨fix_idem t c x,le_fix t c x⟩,fun _ h => fix_id t c h.1 h.2⟩⟩

theorem left_edge {M : Radius} (u : BN M) :
    cutL u.val ⊤ = -M.val ↔ u.l = highest M := by
  have h := u.number.levelL bot_lt_top (x:=-M.val)
  rw [u.left] at h
  change ⊤ ≤ u.l (- -M.val) ↔ _ at h
  rw [neg_neg] at h
  have i := cut_sub u.val ⊤ (u.number.cut_low ⊤)
  refine ⟨fun p => le_antisymm (le_highest _) (fun x => ?_),fun p =>
    le_antisymm (h.mp (by rw [p,highest_at le_rfl])) (u.bounded i).1⟩
  rcases le_or_gt x M.val with k|k
  · exact le_top.trans ((h.mpr p.le).trans (u.l.anti k))
  change highest M x ≤ _
  rw [(highest M).lo k];exact bot_le

def claim_83 : Prop := ∀ (M : Radius) (u : BN M),
    -M.val ≤ cutL u.val ⊤ ∧ (cutL u.val ⊤ = -M.val ↔ u.l = highest M) ∧
    ∀ (s : ℝ) (q : U), GoodL u s q → -s < cutL u.val ⊤ ∧
      ∃ x, -s < x ∧ u.r x = ⊤

theorem prove_claim_83 : claim_83 := by
  intro M u
  refine ⟨(u.bounded (cut_sub u.val ⊤ (u.number.cut_low ⊤))).1,left_edge _,fun s q h =>
    ⟨lt_of_not_ge fun k => ?_,?_⟩⟩
  · have l := (u.number.levelL bot_lt_top).mpr k
    rw [u.left,reflect,neg_neg] at l
    exact (h.2.2.1.trans h.2.2.2).not_ge l
  obtain ⟨x,i,_,j⟩ := low_inside h
  exact ⟨x,i,j⟩

def claim_84 : Prop := ∀ (M : Radius) (T : Op), Tri T → Cont T →
    ∀ f : Wing M, basisI (WR T) (rightB f) f = putI (WR T) (rightB f) f ∧
    basisI (revR (WR T)) (leftB f) f = putI (revR (WR T)) (leftB f) f

theorem prove_claim_84 : claim_84 := by
  intro M T a c f
  have t := a.law c
  exact ⟨(put_eq (WR_enr t) (wr_basis t c f).2).symm,
    (put_eq (WR_enr t).rev (wl_basis t f).2).symm⟩

def claim_85 : Prop := ∀ (X : Type) (T : Op) (R : RelU X), Enr T R →
    ∀ x, Colim T (revR R) (coneV (revR R) univ) x ↔ ∀ y, R x y = ⊤

theorem prove_claim_85 : claim_85 := by
  intro X T R e x
  rw [cone_colim e.rev]
  refine ⟨fun h y => h.base.up e.rev (mem_univ y),fun h y => ?_⟩
  refine le_antisymm (le_iInf fun z => e.mon (h z.val) y) ?_
  exact iInf_le _ (⟨x,mem_univ _⟩ : ↥(univ : Set X))

def claim_86 : Prop := ∀ T : Op, Law T → ∀ u v, Fuzzy u → Fuzzy v →
    ∀ D : Set ℝ, D.Countable → (∀ x y, x < y → ∃ z ∈ Ioo x y, z ∉ D) ∧
      skipV T u v D = orderV T u v

theorem prove_claim_86 : claim_86 :=
  fun _ t _ _ h k _ d => ⟨fun _ _ => escape d,skip_eq t h k d⟩

def claim_87 : Prop := ∀ (M : Radius) (T : Op), Law T → ∀ (u w : BN M) (r : U),
    Tns T (PB T) r u w → PB T w u = ⊤ ∧ r ≤ PB T u w ∧ ∀ x,
      u.l (-x) ≤ w.l (-x) ∧ w.l (-x) ≤ res T r (u.l (-x)) ∧
      T r (u.r x) ≤ w.r x ∧ w.r x ≤ u.r x

theorem prove_claim_87 : claim_87 := by
  intro M T t u w r k
  have a : PB T w u = ⊤ := (k u).trans (t.rtop.mpr (le_top.trans ((PB_enr t).self u).ge))
  have b := t.rtop.mp ((k w).symm.trans ((PB_enr t).self w))
  have c := (PB_top t).mp a
  have d := (PB_ge t).mp b
  exact ⟨a,b,fun x => ⟨c.1 _,t.gc.mpr (d.1 _),d.2 _,c.2 _⟩⟩

def claim_88 : Prop := ∀ (M : Radius) (T : Op), Law T → Tensors T (@PB M T) →
    (∀ r p, p < r → res T r p = p ∧ ∀ z, p < z → p < T r z) ∧ ∀ x, T x x = x

theorem prove_claim_88 : claim_88 := by
  intro M T t h
  have g (r p : U) (k : p < r) : res T r p = p := by
    obtain ⟨w,j⟩ := h r (upB M p)
    exact tns_bound t k j
  refine ⟨fun r p k => ⟨g _ _ k,fun z a => lt_of_not_ge fun i =>
    a.not_ge ((t.gc.mpr i).trans_eq (g r p k))⟩,fun x => ?_⟩
  rw [tensor_min t h,min_self]

def claim_89 : Prop := ∀ (T : Op), Law T →
    (∀ u, ¬ ∀ v, Pnum T u v = ⊤) ∧ (∀ u, ¬ ∀ v, Pnum T v u = ⊤) ∧
    ∀ u v, ¬ Tns T (Pnum T) ⊥ u v ∧ ¬ Tns T (revR (Pnum T)) ⊥ u v

theorem prove_claim_89 : claim_89 := fun _ t =>
  ⟨no_min t,no_max t,fun _ v =>
    ⟨fun h => no_min t v (fun y => (h y).trans (t.rtop.mpr bot_le)),
      fun h => no_max t v (fun y => (h y).trans (t.rtop.mpr bot_le))⟩⟩

theorem sup_reg {I : Type} [Nonempty I] {M : Radius} (f : I → Wing M) :
    (wSup f).val = regular (fun x => ⨆ i, f i x) := by
  change regular (wRaw f) = _
  exact congrArg regular (funext (wRaw_eq f))

def claim_90 : Prop := ∀ (M : Radius) (I : Type) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] (T : Op), Tri T → Cont T → ∀ f : I → BN M, Fwd (PB T) f →
    let u := bSup (tailInfB f)
    YLim (PB T) f u ∧
    (∀ x, u.l (-x) = ⨅ i, regular (fun y => ⨆ j : Ici i, (f j.val).l y) (-x)) ∧
    u.r.val = regular (fun x => ⨆ i, ⨅ j : Ici i, (f j.val).r x)

theorem prove_claim_90 : claim_90 := by
  intro M I _ _ _ T a c f k u
  refine ⟨(prove_claim_50 M T a c I f k).2.2.2.2,fun x => ?_,?_⟩
  · change wInf (fun i => (tailInfB f i).l) (-x) = _
    rw [wInf_eq]
    exact iInf_congr fun i => congrFun (sup_reg (fun j : Ici i => (f j.val).l)) _
  change (wSup (fun i => (tailInfB f i).r)).val = _
  rw [sup_reg]
  exact congrArg regular (funext fun x => iSup_congr fun i =>
    wInf_eq (fun j : Ici i => (f j.val).r) x)

end Audit.A5509
