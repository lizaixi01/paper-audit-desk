import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487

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

def LeftC (T : Op) : Prop := ∀ x y : U, ⊥ < x → ⊥ < y →
    T x y = ⨆ u, ⨆ (_ : u < x), ⨆ v, ⨆ (_ : v < y), T u v

def RightC (T : Op) : Prop := ∀ x y : U, x < ⊤ → y < ⊤ →
    T x y = ⨅ u, ⨅ (_ : x < u), ⨅ v, ⨅ (_ : y < v), T u v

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

abbrev OpL := ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞

def ContL (L : OpL) := Continuous (Function.uncurry L)

structure Cl (L : OpL) : Prop where
  surj : Function.Surjective (Function.uncurry L)
  mono : Increasing L
  cont : ∀ p, p ≠ (0,⊤) → p ≠ (⊤,0) → ContinuousAt (Function.uncurry L) p

def NoDiv {X : Type} [LE X] [OrderTop X] (S : X → X → X) :=
  ∀ x y, S x y = ⊤ → x = ⊤ ∨ y = ⊤

def LS (L : OpL) :=
  ∀ a b x y, a < x → b < y → L a b < L x y

noncomputable def Q (F : Ddf) (a : U) := sInf {x | a < F x}

noncomputable def afterD (F : Ddf) (x : ℝ≥0∞) := ⨅ y, ⨅ (_ : x < y), F y

theorem Q_lt {F : Ddf} {a : U} {x : ℝ≥0∞} :
    Q F a < x ↔ ∃ y < x, a < F y := by
  rw [Q,sInf_lt_iff]
  exact ⟨fun ⟨y,l,m⟩ => ⟨y,m,l⟩,fun ⟨y,m,l⟩ => ⟨y,l,m⟩⟩

theorem Q_mono (F : Ddf) : Monotone (Q F) := by
  intro a b h
  exact sInf_le_sInf fun _ p => h.trans_lt p

theorem Q_top (F : Ddf) : Q F ⊤ = ⊤ := by simp [Q]

theorem before_Q {F : Ddf} {a : U} {x : ℝ≥0∞} (p : x < Q F a) : F x ≤ a :=
  le_of_not_gt fun k => p.not_ge (sInf_le (show x ∈ {t | a < F t} from k))

theorem after_Q {F : Ddf} {a : U} {x : ℝ≥0∞} (p : Q F a < x) : a < F x := by
  obtain ⟨y,m,l⟩ := Q_lt.mp p
  exact l.trans_le (F.mono m.le)

theorem adj {F : Ddf} {a : U} {x : ℝ≥0∞} : leftD F x ≤ a ↔ x ≤ Q F a := by
  rw [← not_lt,← not_lt (a:=Q F a),Q_lt]
  simp only [leftD,lt_iSup_iff,exists_prop]

theorem adj_fin {F : Ddf} {a : U} {x : ℝ≥0∞} (h : x ≠ ⊤) :
    F x ≤ a ↔ x ≤ Q F a := by rw [← F.left h,adj]

theorem Q_cut {F : Ddf} {a : U} {x : ℝ≥0∞} (h : x ≠ ⊤) :
    Q F a < x ↔ a < F x := by rw [← not_le,← adj_fin h,not_le]

def claim_1 : Prop := ∀ (F : Ddf) a,
    Q F a = sSup {x | F x ≤ a} ∧ ∀ x, leftD F x ≤ a ↔ x ≤ Q F a

theorem prove_claim_1 : claim_1 := by
  intro F a
  refine ⟨le_antisymm ?_ (sSup_le fun x h => ?_),fun _ => adj⟩
  · exact le_of_forall_lt_imp_le_of_dense fun x p => le_sSup (before_Q p)
  apply adj.mp
  exact iSup_le fun _ => iSup_le fun p => (F.mono p.le).trans h

theorem ddf_of_left {F : ℝ≥0∞ → U} (m : Monotone F) (i : F ⊤ = ⊤)
    (h : ∀ x, x ≠ ⊤ → F x = ⨆ y, ⨆ (_ : y < x), F y) : DCond F := by
  refine ⟨m,by rw [h 0 (by simp)];simp,i,fun x _ p => ?_⟩
  apply continuousWithinAt_Iio_iff_Iic.mp
  refine tendsto_order.mpr ⟨fun a l => ?_,fun a l => ?_⟩
  · rw [h x p.ne] at l
    obtain ⟨b,l⟩ := lt_iSup_iff.mp l
    obtain ⟨k,l⟩ := lt_iSup_iff.mp l
    filter_upwards [Ioo_mem_nhdsLT k] with t ht
    exact l.trans_le (m ht.1.le)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (m (mem_Iio.mp ht).le).trans_lt l

noncomputable def dSup (A : Set Ddf) (x : ℝ≥0∞) : U :=
  if x = ⊤ then ⊤ else ⨆ F ∈ A, F x

theorem dSup_mono (A : Set Ddf) : Monotone (dSup A) := by
  intro x y p
  by_cases h : y = ⊤
  · simp [dSup,h]
  rw [dSup,dSup,ite_eq_right h,ite_eq_right (ne_top_of_le_ne_top h p)]
  exact iSup_mono fun F => iSup_mono fun _ => F.mono p

theorem dSup_valid (A : Set Ddf) : DCond (dSup A) := by
  refine ddf_of_left (dSup_mono A) (by simp [dSup]) fun x h => ?_
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun l => dSup_mono A l.le)
  rw [dSup,ite_eq_right h]
  refine iSup_le fun F => iSup_le fun k => ?_
  rw [← F.left h]
  refine iSup_le fun y => iSup_le fun p => le_iSup₂_of_le y p ?_
  rw [dSup,ite_eq_right (p.trans_le le_top).ne]
  exact le_iSup₂_of_le F k le_rfl

noncomputable instance : SupSet Ddf := ⟨fun A => ⟨dSup A,dSup_valid A⟩⟩

theorem dSup_lub (A : Set Ddf) : IsLUB A (sSup A) := by
  constructor
  · intro F h x
    change F x ≤ dSup A x
    rw [dSup]
    split
    · exact le_top
    exact le_iSup₂_of_le F h le_rfl
  intro F h x
  change dSup A x ≤ F x
  rw [dSup]
  split
  · rw [‹x = ⊤›,F.inf]
  exact iSup_le fun G => iSup_le fun k => h k x

noncomputable instance : CompleteLattice Ddf := completeLatticeOfSup Ddf dSup_lub

theorem sSup_val (A : Set Ddf) {x : ℝ≥0∞} (h : x ≠ ⊤) :
    sSup A x = ⨆ F ∈ A, F x := ite_eq_right h

theorem iSup_val {I : Type} (v : I → Ddf) {x : ℝ≥0∞} (h : x ≠ ⊤) :
    (⨆ i, v i) x = ⨆ i, v i x := by
  rw [iSup,sSup_val _ h]
  exact iSup_range

noncomputable def rawStep (r : ℝ≥0∞) (a : U) (x : ℝ≥0∞) :=
  if x = ⊤ then ⊤ else if r < x then a else ⊥

theorem step_cond (r : ℝ≥0∞) (a : U) : DCond (rawStep r a) := by
  have m : Monotone (rawStep r a) := by
    intro x y l
    by_cases k : y = ⊤
    · simp [k,rawStep]
    rw [rawStep,rawStep,ite_eq_right k,ite_eq_right (ne_top_of_le_ne_top k l)]
    split
    · rw [ite_eq_left (‹r < x›.trans_le l)]
    exact bot_le
  refine ddf_of_left m (by simp [rawStep]) fun x p =>
    le_antisymm ?_ (iSup_le fun _ => iSup_le fun l => m l.le)
  by_cases h : r < x
  · obtain ⟨y,l,k⟩ := exists_between h
    refine le_iSup₂_of_le y k ?_
    simp [rawStep,p,(k.trans_le le_top).ne,l,h]
  simp [rawStep,h,p]

noncomputable def eps (r : ℝ≥0∞) (a : U) : Ddf := ⟨rawStep r a,step_cond r a⟩

theorem eps_val (r : ℝ≥0∞) (a : U) {x : ℝ≥0∞} (p : x ≠ ⊤) :
    eps r a x = if r < x then a else ⊥ := ite_eq_right p

theorem eps_low {r x : ℝ≥0∞} (a : U) (p : x ≠ ⊤) (q : x ≤ r) :
    eps r a x = ⊥ := by rw [eps_val _ _ p,ite_eq_right q.not_gt]

theorem eps_high {r x : ℝ≥0∞} (a : U) (p : x ≠ ⊤) (q : r < x) :
    eps r a x = a := by rw [eps_val _ _ p,ite_eq_left q]

theorem eps_top : eps 0 ⊤ = ⊤ := by
  apply top_unique
  intro x
  change (⊤:Ddf) x ≤ eps 0 ⊤ x
  by_cases k : x = ⊤
  · rw [k,(eps _ _).inf];exact le_top
  rcases eq_or_lt_of_le (show 0 ≤ x from bot_le) with e|l
  · rw [← e,Ddf.zero];exact bot_le
  rw [eps_high _ k l];exact le_top

theorem eps_inf (a : U) : eps ⊤ a = ⊥ := by
  apply bot_unique
  intro x
  change eps ⊤ a x ≤ (⊥:Ddf) x
  by_cases k : x = ⊤
  · rw [k,(⊥:Ddf).inf];exact le_top
  rw [eps_low _ k le_top];exact bot_le

theorem eps_bot (r : ℝ≥0∞) : eps r ⊥ = ⊥ := by
  rw [← eps_inf ⊥]
  refine ddf_ext fun x => ?_
  by_cases k : x = ⊤
  · rw [k,Ddf.inf,Ddf.inf]
  simp [eps_val _ _ k]

theorem eps_le {r : ℝ≥0∞} {a : U} {F : Ddf} :
    eps r a ≤ F ↔ ∀ x, r < x → a ≤ F x := by
  constructor
  · intro h x p
    by_cases k : x = ⊤
    · rw [k,F.inf];exact le_top
    exact (eps_high a k p).ge.trans (h x)
  intro h x
  change eps r a x ≤ F x
  by_cases k : x = ⊤
  · rw [k,F.inf];exact le_top
  rw [eps_val _ _ k]
  split
  · exact h _ ‹r < x›
  exact bot_le

def ClosedStrict (F : Ddf) := ∀ a b : ℝ≥0∞, a ≤ b →
    (ContinuousOn F (Icc a b) ↔ StrictMonoOn (Q F) (Icc (F a) (F b)))

def OpenStrict (F : Ddf) := ∀ a b : ℝ≥0∞, a < b →
    (ContinuousOn F (Ioo a b) ↔ StrictMonoOn (Q F) (Ioo (afterD F a) (leftD F b)))

def CloseInv (F : Ddf) := ∀ a b : ℝ≥0∞, a ≤ b →
    (StrictMonoOn F (Icc a b) ↔ ContinuousOn (Q F) (Icc (F a) (F b)))

def claim_2 : Prop := ∀ F : Ddf, ClosedStrict F ∧ OpenStrict F ∧ CloseInv F

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let f := eps 1 ⊤
  have u : f 0 = ⊥ := f.zero
  have v : f 1 = ⊥ := eps_low _ (by simp) le_rfl
  have k : ContinuousOn (Q f) (Icc (f 0) (f 1)) := by
    rw [u,v,Icc_self]
    exact continuousOn_singleton _ _
  have z := (h f).2.2 0 1 zero_le_one |>.mpr k
  exact (z (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one).ne
    (u.trans v.symm)

theorem step_at (F : Ddf) (r : ℝ≥0∞) : eps r (F r) ≤ F :=
  eps_le.mpr fun _ h => F.mono h.le

theorem step_Q (F : Ddf) (a : U) : eps (Q F a) a ≤ F :=
  eps_le.mpr fun _ h => (after_Q h).le

theorem repr_r (F : Ddf) : F = ⨆ r, eps r (F r) := by
  refine le_antisymm ?_ (iSup_le (step_at F))
  intro x
  change F x ≤ (⨆ r, eps r (F r)) x
  by_cases p : x = ⊤
  · rw [p,Ddf.inf,Ddf.inf]
  rw [iSup_val _ p,← F.left p]
  exact iSup_le fun y => iSup_le fun t => le_iSup_of_le y (eps_high _ p t).ge

theorem repr_a (F : Ddf) : F = ⨆ a, eps (Q F a) a := by
  refine le_antisymm ?_ (iSup_le (step_Q F))
  intro x
  change F x ≤ (⨆ a, eps (Q F a) a) x
  by_cases p : x = ⊤
  · rw [p,Ddf.inf,Ddf.inf]
  rw [iSup_val _ p]
  exact le_of_forall_lt_imp_le_of_dense fun a k =>
    le_iSup_of_le a (eps_high a p ((Q_cut p).mpr k)).ge

theorem Q_anti {F G : Ddf} (p : F ≤ G) (a : U) : Q G a ≤ Q F a :=
  sInf_le_sInf fun x k => lt_of_lt_of_le k (p x)

theorem Q_iSup {I : Type} (g : I → Ddf) (a : U) :
    Q (⨆ i, g i) a = ⨅ i, Q (g i) a := by
  refine le_antisymm (le_iInf fun i => Q_anti (le_iSup g i) a)
    (le_of_forall_lt_imp_le_of_dense fun x h => ?_)
  have p : x ≠ ⊤ := (h.trans_le le_top).ne
  apply (adj_fin p).mp
  rw [iSup_val g p]
  exact iSup_le fun i => before_Q (h.trans_le (iInf_le _ i))

def claim_3 : Prop := ∀ F : Ddf,
    (F = ⨆ r, eps r (F r)) ∧ (F = ⨆ a, eps (Q F a) a) ∧
    (Q F = ⨅ r, Q (eps r (F r))) ∧ (Q F = ⨅ a, Q (eps (Q F a) a))

theorem prove_claim_3 : claim_3 := by
  intro F
  have e {I : Type} (v : I → Ddf) (h : F = ⨆ i, v i) : Q F = ⨅ i, Q (v i) := by
    funext a
    rw [h,Q_iSup,iInf_apply]
  exact ⟨repr_r F,repr_a F,e _ (repr_r F),e _ (repr_a F)⟩

def RC (L : OpL) := ∀ x y, x < ⊤ → y < ⊤ →
  L x y = ⨅ a, ⨅ (_ : x < a), ⨅ b, ⨅ (_ : y < b), L a b

def LCS (L : OpL) := ∀ a b x y, a < x → b < y → L x y < ⊤ → L a b < L x y

def CL (L : OpL) := ∀ x y z, L x y = L x z → x = ⊤ ∨ y = z

theorem Conorm.lo {L : OpL} (h : Conorm L) (x : ℝ≥0∞) : L 0 x = x := h.unit x

theorem Conorm.ro {L : OpL} (h : Conorm L) (x : ℝ≥0∞) : L x 0 = x := h.one x

def TGood (T : Op) := Tri T ∧ LeftC T

def LGood (L : OpL) := Conorm L ∧ RC L

theorem TGood.t {T : Op} (h : TGood T) : Tri T := h.1

theorem TGood.left {T : Op} (h : TGood T) : LeftC T := h.2

theorem LGood.s {L : OpL} (h : LGood L) : Conorm L := h.1

theorem LGood.right {L : OpL} (h : LGood L) : RC L := h.2

theorem lift_lower {L : OpL} (l : LGood L) {r s x : ℝ≥0∞} (h : L r s < x) :
    ∃ u > r, ∃ v > s, L u v < x := by
  have k := h.trans_le le_top
  rw [l.right _ _ ((l.s.fst _ _).trans_lt k) ((l.s.snd _ _).trans_lt k)] at h
  simpa only [iInf_lt_iff,exists_prop] using h

theorem shrink_high {T : Op} (t : TGood T) {a b z : U} (h : z < T a b) :
    ∃ p < a, ∃ q < b, z < T p q := by
  have k := bot_le.trans_lt h
  rw [t.left _ _ (k.trans_le (t.t.fst _ _)) (k.trans_le (t.t.snd _ _))] at h
  simpa only [lt_iSup_iff,exists_prop] using h

theorem TGood.sups {T : Op} (t : TGood T) {I J : Type} (f : I → U) (g : J → U) :
    T (⨆ i, f i) (⨆ j, g j) = ⨆ i, ⨆ j, T (f i) (g j) := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun z l => ?_)
    (iSup_le fun i => iSup_le fun j => t.t.mono (le_iSup f i) (le_iSup g j))
  obtain ⟨p,a,q,b,k⟩ := shrink_high t l
  obtain ⟨i,u⟩ := lt_iSup_iff.mp a
  obtain ⟨j,v⟩ := lt_iSup_iff.mp b
  exact le_iSup₂_of_le i j (k.le.trans (t.t.mono u.le v.le))

noncomputable def ten (L : OpL) (T : Op) (F G : Ddf) : Ddf :=
  ⨆ r, ⨆ s, eps (L r s) (T (F r) (G s))

noncomputable def strictSup (L : OpL) (T : Op) (F G : Ddf) (x : ℝ≥0∞) :=
  ⨆ r, ⨆ s, ⨆ (_ : L r s < x), T (F r) (G s)

theorem ten_le {L : OpL} {T : Op} {F G H : Ddf} :
    ten L T F G ≤ H ↔ ∀ r s, eps (L r s) (T (F r) (G s)) ≤ H := by
  simp only [ten,iSup_le_iff]

theorem ten_bound {L : OpL} {T : Op} {F G : Ddf} {x : ℝ≥0∞} (k : x ≠ ⊤) {a : U} :
    ten L T F G x ≤ a ↔ ∀ r s, L r s < x → T (F r) (G s) ≤ a := by
  rw [ten,iSup_val _ k]
  simp only [iSup_val _ k,eps_val _ _ k,iSup_le_iff]
  constructor
  · intro h r s p
    simpa only [ite_eq_left p] using h r s
  intro h r s
  split
  · exact h _ _ ‹L r s < x›
  exact bot_le

theorem ten_term {L : OpL} {T : Op} {F G : Ddf} {x r s : ℝ≥0∞} (p : L r s < x) :
    T (F r) (G s) ≤ ten L T F G x :=
  eps_le.mp (ten_le.mp le_rfl r s) x p

theorem ten_gt {L : OpL} {T : Op} {F G : Ddf} {x : ℝ≥0∞} (k : x ≠ ⊤) {a : U} :
    a < ten L T F G x ↔ ∃ r s, L r s < x ∧ a < T (F r) (G s) := by
  rw [← not_le,ten_bound k]
  push Not
  rfl

theorem ten_finite (L : OpL) (T : Op) (F G : Ddf) {x : ℝ≥0∞} (k : x ≠ ⊤) :
    ten L T F G x = strictSup L T F G x := by
  exact le_antisymm ((ten_bound k).mpr fun r s p =>
    le_iSup_of_le r (le_iSup₂_of_le s p le_rfl))
    (iSup_le fun r => iSup_le fun s => iSup_le fun p => ten_term p)

theorem ten_step {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (r s : ℝ≥0∞) (a b : U) :
    ten L T (eps r a) (eps s b) = eps (L r s) (T a b) := by
  refine ddf_ext fun x => ?_
  by_cases k : x = ⊤
  · rw [k,Ddf.inf,Ddf.inf]
  have h := lt_top_iff_ne_top.mpr k
  rw [eps_val _ _ k]
  refine le_antisymm ((ten_bound k).mpr fun u v e => ?_) ?_
  · have m := ((l.s.fst _ _).trans_lt e).trans h
    have n := ((l.s.snd _ _).trans_lt e).trans h
    rcases le_or_gt u r with p|p
    · rw [eps_low _ m.ne p,t.t.zero];exact bot_le
    rcases le_or_gt v s with q|q
    · rw [eps_low _ n.ne q,t.t.zero'];exact bot_le
    rw [eps_high _ m.ne p,eps_high _ n.ne q,ite_eq_left ((l.s.mono p.le q.le).trans_lt e)]
  split
  · obtain ⟨u,p,v,q,e⟩ := lift_lower l ‹L r s < x›
    have m := ((l.s.fst _ _).trans_lt e).trans h
    have n := ((l.s.snd _ _).trans_lt e).trans h
    have w := ten_term (F:=eps r a) (G:=eps s b) (T:=T) e
    rwa [eps_high _ m.ne p,eps_high _ n.ne q] at w
  exact bot_le

theorem ten_comm {T : Op} {L : OpL} (t : Tri T) (l : Conorm L) (F G : Ddf) :
    ten L T F G = ten L T G F := by
  suffices ∀ A B, ten L T A B ≤ ten L T B A from le_antisymm (this _ _) (this _ _)
  intro A B
  refine ten_le.mpr fun r s => ?_
  rw [t.comm,l.comm]
  exact ten_le.mp le_rfl _ _

theorem ten_mono {T : Op} {L : OpL} (t : Tri T) {F G H K : Ddf} (p : F ≤ H) (q : G ≤ K) :
    ten L T F G ≤ ten L T H K := ten_le.mpr fun r s => eps_le.mpr fun _ e =>
  (t.mono (p r) (q s)).trans (ten_term e)

theorem ten_sup_left {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    {I : Type} (f : I → Ddf) (G : Ddf) :
    ten L T (⨆ i, f i) G = ⨆ i, ten L T (f i) G := by
  refine le_antisymm (ten_le.mpr fun r s => eps_le.mpr fun x e => ?_)
    (iSup_le fun i => ten_mono t.t (le_iSup _ i) le_rfl)
  rw [iSup_val _ ((l.s.fst _ _).trans_lt e |>.trans_le le_top).ne]
  refine le_of_forall_lt_imp_le_of_dense fun z h => ?_
  obtain ⟨p,k,q,m,w⟩ := shrink_high t h
  obtain ⟨i,hi⟩ := lt_iSup_iff.mp k
  exact w.le.trans ((t.t.mono hi.le m.le).trans
    ((ten_term (F:=f i) (G:=G) e).trans ((le_iSup (fun i => ten L T (f i) G) i) x)))

theorem ten_sup_right {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    {I : Type} (F : Ddf) (g : I → Ddf) :
    ten L T F (⨆ i, g i) = ⨆ i, ten L T F (g i) := by
  rw [ten_comm t.t l.s,ten_sup_left t l]
  exact iSup_congr fun i => ten_comm t.t l.s _ _

theorem ten_algebra {T : Op} {L : OpL} (t : TGood T) (l : LGood L) :
    Tri (ten L T) := by
  refine ⟨⟨fun F => ?_,ten_comm t.t l.s,fun a b => ten_mono t.t a b⟩,fun F G H => ?_⟩
  · rw [← eps_top]
    conv_lhs => rw [repr_r F]
    rw [ten_sup_left t l]
    simp only [ten_step t l,l.s.ro,t.t.one]
    exact (repr_r F).symm
  rw [repr_r F,repr_r G,repr_r H]
  simp only [ten_sup_left t l,ten_sup_right t l,ten_step t l,l.s.assoc,t.t.assoc]

def Pres {X Y : Type} [CompleteLattice X] [CompleteLattice Y] (f : X → Y) :=
  ∀ (I : Type) (g : I → X), f (⨆ i, g i) = ⨆ i, f (g i)

def Bi {X Y Z : Type} [CompleteLattice X] [CompleteLattice Y] [CompleteLattice Z]
    (B : X → Y → Z) :=
  (∀ y, Pres (fun x => B x y)) ∧ ∀ x, Pres (B x)

def Generates (L : OpL) (T : Op) (W : Ddf → Ddf → Ddf) :=
  Bi W ∧ ∀ r s a b, W (eps r a) (eps s b) = eps (L r s) (T a b)

theorem ten_generates {T : Op} {L : OpL} (t : TGood T) (l : LGood L) :
    Generates L T (ten L T) :=
  ⟨⟨fun G _ f => ten_sup_left t l f G,fun F _ g => ten_sup_right t l F g⟩,ten_step t l⟩

theorem gen_eq {T : Op} {L : OpL} {W : Ddf → Ddf → Ddf} (g : Generates L T W) :
    W = ten L T := by
  funext F G
  conv_lhs => rw [repr_r F,repr_r G]
  exact (g.1.1 _ _ (fun r => eps r (F r))).trans (iSup_congr fun r =>
    (g.1.2 _ _ (fun s => eps s (G s))).trans (iSup_congr fun s => g.2 _ _ _ _))

noncomputable def tau (L : OpL) (T : Op) (F G : Ddf) (x : ℝ≥0∞) :=
  ⨆ r, ⨆ s, ⨆ (_ : L r s = x), T (F r) (G s)

noncomputable def tauC (L : OpL) (T : Op) (F G : Ddf) (x : ℝ≥0∞) :=
  ⨆ r, ⨆ s, ⨆ (_ : L r s ≤ x), T (F r) (G s)

def Triangle (L : OpL) (T : Op) :=
  ∃ W : Ddf → Ddf → Ddf, Tri W ∧ ∀ F G, (W F G).val = tau L T F G

def TauExact (L : OpL) (T : Op) := ∀ F G, tau L T F G = (ten L T F G).val
def TauCExact (L : OpL) (T : Op) := ∀ F G, tauC L T F G = (ten L T F G).val
def TauCClosed (L : OpL) (T : Op) := ∀ F G, DCond (tauC L T F G)

theorem tau_bound {L : OpL} {T : Op} {F G : Ddf} {x : ℝ≥0∞} {a : U} :
    tau L T F G x ≤ a ↔ ∀ r s, L r s = x → T (F r) (G s) ≤ a := by
  simp only [tau,iSup_le_iff]

theorem tauC_bound {L : OpL} {T : Op} {F G : Ddf} {x : ℝ≥0∞} {a : U} :
    tauC L T F G x ≤ a ↔ ∀ r s, L r s ≤ x → T (F r) (G s) ≤ a := by
  simp only [tauC,iSup_le_iff]

theorem tau_term {L : OpL} {T : Op} {F G : Ddf} {x r s : ℝ≥0∞} (p : L r s = x) :
    T (F r) (G s) ≤ tau L T F G x := tau_bound.mp le_rfl r s p

theorem tauC_term {L : OpL} {T : Op} {F G : Ddf} {x r s : ℝ≥0∞} (p : L r s ≤ x) :
    T (F r) (G s) ≤ tauC L T F G x := tauC_bound.mp le_rfl r s p

theorem tau_eq {T : Op} {L : OpL} (t : Ct T) (s : Conorm L) (c : ContL L)
    (F G : Ddf) : tauC L T F G = tau L T F G := by
  funext x
  refine le_antisymm (tauC_bound.mpr fun r u k => ?_)
    (tau_bound.mpr fun r u k => tauC_term k.le)
  have v : Continuous (L r) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,h,e⟩ := intermediate_value_Icc (le_top : u ≤ ⊤) v.continuousOn
    (show x ∈ Icc (L r u) (L r ⊤) by rw [s.last];exact ⟨k,le_top⟩)
  exact (t.mono le_rfl (G.mono h.1)).trans (tau_term e)

theorem lcs_exact {T : Op} {L : OpL} (t : TGood T) (l : LGood L) (v : LCS L) :
    TauCExact L T := by
  intro F G
  funext x
  by_cases k : x = ⊤
  · subst x
    rw [Ddf.inf]
    exact top_unique ((show T (F ⊤) (G ⊤) = ⊤ by rw [F.inf,G.inf,t.t.one]).ge.trans
      (tauC_term le_top))
  refine le_antisymm (tauC_bound.mpr fun r s h => ?_)
    ((ten_bound k).mpr fun _ _ h => tauC_term h.le)
  have b := h.trans_lt (lt_top_iff_ne_top.mpr k)
  refine le_of_forall_lt_imp_le_of_dense fun z m => ?_
  obtain ⟨a,i,o,j,e⟩ := shrink_high t m
  obtain ⟨u,w,q⟩ := Q_lt.mp ((Q_cut ((l.s.fst _ _).trans_lt b).ne).mpr i)
  obtain ⟨d,f,g⟩ := Q_lt.mp ((Q_cut ((l.s.snd _ _).trans_lt b).ne).mpr j)
  exact e.le.trans ((t.t.mono q.le g.le).trans (ten_term ((v _ _ _ _ w f b).trans_le h)))

theorem closed_lcs {T : Op} {L : OpL} (t : Tri T) (l : Conorm L) (h : TauCClosed L T) :
    LCS L := by
  intro a b x y p q m
  let F := eps a ⊤
  let G := eps b ⊤
  let H : Ddf := ⟨tauC L T F G,h F G⟩
  have i := (l.fst x y).trans_lt m
  have j := (l.snd x y).trans_lt m
  have v : H (L x y) = ⊤ := top_unique ((show T (F x) (G y) = ⊤ by
      rw [show F x = ⊤ from eps_high _ i.ne p,show G y = ⊤ from eps_high _ j.ne q,t.one]).ge.trans
    (tauC_term (L:=L) le_rfl))
  have z : ⊥ < H (L x y) := v ▸ bot_lt_top
  rw [← H.left m.ne] at z
  obtain ⟨w,z⟩ := lt_iSup_iff.mp z
  obtain ⟨k,z⟩ := lt_iSup_iff.mp z
  change ⊥ < tauC L T F G w at z
  rw [← not_le,tauC_bound] at z
  push Not at z
  obtain ⟨u,o,e,f⟩ := z
  have pu : a < u := lt_of_not_ge fun g =>
    f.not_ge ((t.fst _ _).trans_eq (eps_low _ ((l.fst _ _).trans (e.trans k.le) |>.trans_lt m).ne g))
  have po : b < o := lt_of_not_ge fun g =>
    f.not_ge ((t.snd _ _).trans_eq (eps_low _ ((l.snd _ _).trans (e.trans k.le) |>.trans_lt m).ne g))
  exact (l.mono pu.le po.le).trans_lt (e.trans_lt k)

theorem continuous_rc {L : OpL} (c : ContL L) (s : Conorm L) : RC L := by
  intro x y p q
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,p⟩
  have : (𝓝[>] y).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,q⟩
  refine le_antisymm (le_iInf fun _ => le_iInf fun l => le_iInf fun _ => le_iInf fun k =>
    s.mono l.le k.le) ?_
  have f : Continuous (fun u => L u y) := c.comp (continuous_id.prodMk continuous_const)
  apply ge_of_tendsto (f.tendsto x |>.mono_left (nhdsWithin_le_nhds (s:=Ioi x)))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have g : Continuous (L a) := c.comp (continuous_const.prodMk continuous_id)
  apply ge_of_tendsto (g.tendsto y |>.mono_left (nhdsWithin_le_nhds (s:=Ioi y)))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact iInf₂_le_of_le a (mem_Ioi.mp ha) (iInf₂_le_of_le b (mem_Ioi.mp hb) le_rfl)

theorem cl_cont {L : OpL} (l : Cl L) (u : TwoSided L 0) : ContL L := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have f (x y) : x ≤ L x y := (u x).2.ge.trans (l.mono le_rfl bot_le)
  have g (x y) : y ≤ L x y := (u y).1.ge.trans (l.mono bot_le le_rfl)
  by_cases h : p = (0,⊤)
  · subst p
    change Tendsto (Function.uncurry L) (𝓝 (0,⊤)) (𝓝 (L 0 ⊤))
    rw [(u ⊤).1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (continuous_snd.tendsto _)
      tendsto_const_nhds (fun x => g x.1 x.2) (fun _ => le_top)
  by_cases k : p = (⊤,0)
  · subst p
    change Tendsto (Function.uncurry L) (𝓝 (⊤,0)) (𝓝 (L ⊤ 0))
    rw [(u ⊤).2]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (continuous_fst.tendsto _)
      tendsto_const_nhds (fun x => f x.1 x.2) (fun _ => le_top)
  exact l.cont p h k

theorem tau_tr {L : OpL} {T : Op} (t : TGood T) (s : Conorm L) (c : ContL L)
    (h : LCS L) : Triangle L T := by
  have l : LGood L := ⟨s,continuous_rc c s⟩
  exact ⟨ten L T,ten_algebra t l,fun F G =>
    (lcs_exact t l h F G).symm.trans (tau_eq t.t.ct s c F G)⟩

def claim_4 : Prop := ∀ (T : Op) (L : OpL), TGood T → Cl L →
    (∀ x y, L x y = L y x) → (∀ x y z, L (L x y) z = L x (L y z)) →
    LS L → TwoSided L 0 → Triangle L T

theorem prove_claim_4 : claim_4 := fun _ _ t l k a h e =>
  tau_tr t ⟨l.mono,e,k,a⟩ (cl_cont l e) (fun _ _ _ _ p q _ => h _ _ _ _ p q)

def claim_5 : Prop := ∀ (T : Op) (L : OpL), TGood T → Conorm L → ContL L → LS L → Triangle L T

theorem prove_claim_5 : claim_5 := fun _ _ t s c h =>
  tau_tr t s c (fun _ _ _ _ p q _ => h _ _ _ _ p q)

def claim_6 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    Generates L T (ten L T) ∧ (∀ W, Generates L T W → W = ten L T) ∧
    ∀ (F G : Ddf) x, ten L T F G x = if x = ⊤ then ⊤ else strictSup L T F G x

theorem prove_claim_6 : claim_6 := by
  intro T L t l
  refine ⟨ten_generates t l,fun _ => gen_eq,fun F G x => ?_⟩
  split
  · rw [‹x = ⊤›,Ddf.inf]
  exact ten_finite _ _ _ _ ‹x ≠ ⊤›

theorem Q_le_of_lt {F : Ddf} {a : U} {x : ℝ≥0∞} (h : a < F x) : Q F a ≤ x :=
  sInf_le (show x ∈ {y | a < F y} from h)

theorem Q_eps_gt (r : ℝ≥0∞) {a b : U} (h : b < a) : Q (eps r a) b = r := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x k => ?_) ?_
  · exact Q_le_of_lt (h.trans_le (eps_le.mp le_rfl x k))
  rw [← adj]
  exact iSup_le fun y => iSup_le fun l =>
    (eps_low a (l.trans_le le_top).ne l.le).le.trans bot_le

theorem Q_eps_le (r : ℝ≥0∞) {a b : U} (h : a ≤ b) : Q (eps r a) b = ⊤ := by
  apply top_unique
  rw [← adj]
  refine iSup_le fun y => iSup_le fun l => ?_
  rw [eps_val _ _ l.ne]
  split
  · exact h
  exact bot_le

noncomputable def qcost (L : OpL) (u v : U → ℝ≥0∞) (p : U × U) := L (u p.1) (v p.2)

noncomputable def qlevel (L : OpL) (T : Op) (u v : U → ℝ≥0∞) (y : U) :=
  ⨅ a, ⨅ b, ⨅ (_ : y < T a b), L (u a) (v b)

theorem qlevel_ge {L : OpL} {T : Op} {u v : U → ℝ≥0∞} {x : ℝ≥0∞} {y : U} :
    x ≤ qlevel L T u v y ↔ ∀ a b, y < T a b → x ≤ L (u a) (v b) := by
  simp only [qlevel,le_iInf_iff]

theorem qlevel_term {L : OpL} {T : Op} {u v : U → ℝ≥0∞} {a b y : U} (k : y < T a b) :
    qlevel L T u v y ≤ L (u a) (v b) := qlevel_ge.mp le_rfl _ _ k

def claim_7 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    ∀ (F G : Ddf) y, Q (ten L T F G) y = qlevel L T (Q F) (Q G) y

theorem prove_claim_7 : claim_7 := by
  intro T L t l F G y
  refine le_antisymm (qlevel_ge.mpr fun a b h => ?_) ?_
  · have w := Q_anti (ten_mono (L:=L) t.t (step_Q F a) (step_Q G b)) y
    rwa [ten_step t l,Q_eps_gt _ h] at w
  rw [ten,Q_iSup]
  refine le_iInf fun r => ?_
  rw [Q_iSup]
  refine le_iInf fun s => ?_
  rcases le_or_gt (T (F r) (G s)) y with h|h
  · rw [Q_eps_le _ h];exact le_top
  rw [Q_eps_gt _ h]
  obtain ⟨a,p,b,q,m⟩ := shrink_high t h
  exact (qlevel_term m).trans (l.s.mono (Q_le_of_lt p) (Q_le_of_lt q))

def claim_8 : Prop := ∀ (T : Op) (L : OpL), TGood T → Conorm L → ContL L →
    ∀ F G, tauC L T F G = tau L T F G

theorem prove_claim_8 : claim_8 := fun _ _ t s c => tau_eq t.t.ct s c

def claim_9 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    (TauCExact L T ↔ TauCClosed L T) ∧ (TauCClosed L T ↔ LCS L)

theorem prove_claim_9 : claim_9 := by
  intro T L t l
  have k : TauCExact L T → TauCClosed L T := fun e F G => by
    rw [e F G];exact (ten L T F G).property
  have m := closed_lcs t.t l.s
  exact ⟨⟨k,fun h => lcs_exact t l (m h)⟩,⟨m,fun p => k (lcs_exact t l p)⟩⟩

def claim_10 : Prop := ∀ (T : Op) (L : OpL), TGood T → Conorm L → ContL L →
    (Triangle L T ↔ TauExact L T) ∧ (TauExact L T ↔ LCS L)

theorem prove_claim_10 : claim_10 := by
  intro T L t s c
  have l : LGood L := ⟨s,continuous_rc c s⟩
  have a : Triangle L T → LCS L := by
    rintro ⟨W,_,w⟩
    refine closed_lcs t.t s fun F G => ?_
    rw [tau_eq t.t.ct s c,← w F G];exact (W F G).property
  have b : LCS L → TauExact L T := fun h F G =>
    (tau_eq t.t.ct s c F G).symm.trans (lcs_exact t l h F G)
  have d : TauExact L T → Triangle L T := fun e =>
    ⟨ten L T,ten_algebra t l,fun F G => (e F G).symm⟩
  exact ⟨⟨b ∘ a,d⟩,⟨a ∘ d,b⟩⟩

def ND (F : Ddf) := leftD F ⊤ = ⊤
def PosCont (F : Ddf) := ∀ x, 0 < x → ContinuousAt F x
def AllCont (F : Ddf) := Continuous F
def Strong (F : Ddf) := Continuous F ∧ StrictMono F

def ClosedPair (W : Ddf → Ddf → Ddf) (P R S : Ddf → Prop) :=
  ∀ F G, P F → R G → S (W F G)

def SubSemi (W : Ddf → Ddf → Ddf) (P : Ddf → Prop) :=
  Tri W ∧ (∃ F, P F) ∧ ClosedPair W P P P

def SubMon (W : Ddf → Ddf → Ddf) (P : Ddf → Prop) :=
  SubSemi W P ∧ P ⊤

def Ideal (W : Ddf → Ddf → Ddf) (P R : Ddf → Prop) :=
  SubMon W P ∧ SubSemi W R ∧ (∀ F, R F → P F) ∧ ClosedPair W P R R ∧ ClosedPair W R P R

theorem ND_iff (F : Ddf) : ND F ↔ ∀ a < ⊤, Q F a < ⊤ := by
  constructor
  · intro h a p
    apply lt_of_not_ge
    rw [← adj,h]
    exact p.not_ge
  intro h
  refine top_unique (le_of_forall_lt_imp_le_of_dense fun a p => ?_)
  exact le_of_not_gt fun k => (h _ p).not_ge (adj.mp k.le)

theorem eps_ND {r : ℝ≥0∞} (p : r ≠ ⊤) : ND (eps r ⊤) := by
  refine (ND_iff _).mpr fun a k => ?_
  rw [Q_eps_gt _ k]
  exact lt_top_iff_ne_top.mpr p

theorem nd_top : ND ⊤ := eps_top ▸ eps_ND (by simp)

theorem nd_closed {T : Op} {L : OpL} (t : TGood T) (l : LGood L) (n : NoDiv L) :
    ClosedPair (ten L T) ND ND ND := by
  intro F G p q
  refine (ND_iff _).mpr fun y k => ?_
  rw [prove_claim_7 T L t l F G y]
  obtain ⟨a,i,b,j,w⟩ := shrink_high t (show y < T ⊤ ⊤ by rwa [t.t.one])
  exact (qlevel_term w).trans_lt (lt_top_iff_ne_top.mpr fun e =>
    (n _ _ e).elim ((ND_iff _).mp p a i).ne ((ND_iff _).mp q b j).ne)

def claim_11 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    (ClosedPair (ten L T) ND ND ND ↔ NoDiv L) ∧ (NoDiv L → SubMon (ten L T) ND)

theorem prove_claim_11 : claim_11 := by
  intro T L t l
  refine ⟨⟨fun h x y e => ?_,nd_closed t l⟩,
    fun n => ⟨⟨ten_algebra t l,⟨_,nd_top⟩,nd_closed t l n⟩,nd_top⟩⟩
  by_contra! p
  have k := (ND_iff _).mp (h _ _ (eps_ND p.1) (eps_ND p.2)) _ bot_lt_top
  rw [ten_step t l,t.t.one,e,Q_eps_gt _ bot_lt_top] at k
  exact lt_irrefl _ k

theorem LS_nodiv {L : OpL} (h : LS L) : NoDiv L := by
  intro a b e
  by_contra! k
  exact (h a b ⊤ ⊤ (lt_top_iff_ne_top.mpr k.1) (lt_top_iff_ne_top.mpr k.2)).not_ge
    (le_top.trans_eq e.symm)

theorem LS_iff {L : OpL} : LS L ↔ LCS L ∧ NoDiv L := by
  refine ⟨fun h => ⟨fun _ _ _ _ a b _ => h _ _ _ _ a b,LS_nodiv h⟩,fun ⟨c,n⟩ a b x y p q => ?_⟩
  rcases eq_or_lt_of_le (le_top : L x y ≤ ⊤) with l|l
  · rw [l];exact lt_top_iff_ne_top.mpr fun e =>
      (n a b e).elim (lt_top_of_lt p).ne (lt_top_of_lt q).ne
  exact c a b x y p q l

theorem CL_strict {L : OpL} (s : Conorm L) (h : CL L) {a b x : ℝ≥0∞}
    (i : x ≠ ⊤) (k : a < b) : L x a < L x b :=
  lt_of_le_of_ne (s.mono le_rfl k.le) fun e => (h x a b e).elim i k.ne

theorem CL_ls {L : OpL} (s : Conorm L) (h : CL L) : LS L := fun _ _ _ _ p q =>
  (CL_strict s h (lt_top_of_lt p).ne q).trans_le (s.mono p.le le_rfl)

noncomputable def embedU (a : U) := ENNReal.ofReal a.val

theorem embed_ne (a : U) : embedU a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem embed_le (a : U) : embedU a ≤ 1 :=
  (ENNReal.ofReal_le_ofReal a.property.2).trans_eq ENNReal.ofReal_one

theorem embed_zero : embedU ⊥ = 0 := by simp [embedU]

theorem embed_one : embedU ⊤ = 1 := by simp [embedU]

theorem embed_pos {a : U} (k : ⊥ < a) : 0 < embedU a := ENNReal.ofReal_pos.mpr k

theorem embed_cont : Continuous embedU := ENNReal.continuous_ofReal.comp continuous_subtype_val

noncomputable def clip (x : ℝ≥0∞) : U := ⟨(min x 1).toReal,ENNReal.toReal_nonneg,by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right x 1)⟩

theorem clip_emb (a : U) : clip (embedU a) = a := by
  apply Subtype.ext
  change (min (embedU a) 1).toReal = a.val
  rw [min_eq_left (embed_le a),embedU,ENNReal.toReal_ofReal a.property.1]

theorem clip_mono : Monotone clip := fun _ y l =>
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right y 1))
    (min_le_min l le_rfl)

theorem clip_cont : Continuous clip := by
  apply Continuous.subtype_mk
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have c : Continuous (fun u : ℝ≥0∞ => min u 1) := continuous_id.min continuous_const
  have k : min x 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  exact (ENNReal.continuousAt_toReal k).comp (f:=fun u => min u 1) (c.continuousAt (x:=x))

theorem clip_z : clip 0 = ⊥ := by rw [← embed_zero,clip_emb]

theorem clip_o : clip 1 = ⊤ := by rw [← embed_one,clip_emb]

theorem clip_inf : clip ⊤ = ⊤ := top_unique (clip_o.ge.trans (clip_mono le_top))

noncomputable def lineR (r d x : ℝ≥0∞) := clip (d*(x-r))

theorem line_cont (r : ℝ≥0∞) {d : ℝ≥0∞} (h : d ≠ ⊤) : Continuous (lineR r d) :=
  clip_cont.comp ((ENNReal.continuous_const_mul h).comp (ENNReal.continuous_sub_right r))

theorem line_mono (r d : ℝ≥0∞) : Monotone (lineR r d) :=
  fun _ _ h => clip_mono (mul_le_mul_of_nonneg_left (tsub_le_tsub_right h r) (show 0 ≤ d from bot_le))

noncomputable def lineD {r d : ℝ≥0∞} (i : r ≠ ⊤) (p : 0 < d) (q : d ≠ ⊤) : Ddf :=
  ⟨lineR r d,line_mono _ _,by simp [lineR,clip_z],
    by simp [lineR,ENNReal.top_sub i,ENNReal.mul_top p.ne',clip_inf],
    fun _ _ _ => (line_cont r q).continuousWithinAt⟩

theorem line_all {r d : ℝ≥0∞} (i : r ≠ ⊤) (p : 0 < d) (q : d ≠ ⊤) :
    AllCont (lineD i p q) := line_cont r q

noncomputable def baseD : Ddf := lineD (r:=0) (d:=1) (by simp) zero_lt_one ENNReal.one_ne_top

theorem base_val (x : ℝ≥0∞) : baseD x = clip x := by
  change lineR 0 1 x = _
  simp [lineR]

theorem base_cont : AllCont baseD := line_all _ _ _

noncomputable def headUp (a : U) (F : Ddf) (x : ℝ≥0∞) :=
  if x = 0 then ⊥ else max a (F x)

theorem head_good (a : U) (F : Ddf) (c : AllCont F) : DCond (headUp a F) := by
  refine ⟨?_,by simp [headUp],by simp [headUp,F.inf],fun x p _ => ?_⟩
  · intro x y k
    by_cases l : x = 0
    · simp [headUp,l]
    have v := (pos_iff_ne_zero.mpr l).trans_le k
    rw [headUp,headUp,ite_eq_right l,ite_eq_right v.ne']
    exact max_le_max le_rfl (F.mono k)
  have h : Continuous (fun y => max a (F y)) := continuous_const.max c
  apply ContinuousAt.continuousWithinAt
  refine h.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds p] with y hy
  exact ite_eq_right hy.ne'

noncomputable def headD (a : U) (F : Ddf) (c : AllCont F) : Ddf :=
  ⟨headUp a F,head_good a F c⟩

theorem head_pos (a : U) (F : Ddf) (c : AllCont F) : PosCont (headD a F c) := by
  intro x p
  have h : Continuous (fun y => max a (F y)) := continuous_const.max c
  refine h.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds p] with y hy
  exact ite_eq_right hy.ne'

noncomputable def testD {a : U} (p : ⊥ < a) : Ddf :=
  headD a (lineD (r:=0) (by simp) (embed_pos p) (embed_ne a)) (line_all _ _ _)

theorem test_pos {a : U} (p : ⊥ < a) : PosCont (testD p) := head_pos _ _ _

theorem test_val {a : U} (p : ⊥ < a) {x : ℝ≥0∞} (i : 0 < x) :
    testD p x = max a (clip (embedU a*x)) := by
  change (if x = 0 then ⊥ else max a (lineR 0 (embedU a) x)) = _
  simp [i.ne',lineR]

theorem test_flat {a : U} (p : ⊥ < a) {x : ℝ≥0∞} (i : 0 < x) (j : x ≤ 1) :
    testD p x = a := by
  rw [test_val p i,max_eq_left ((clip_mono (mul_le_of_le_one_right bot_le j)).trans_eq (clip_emb a))]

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

def cut_criterion : Prop := ∀ T : Op, Ct T → (Cont T ↔ LeftC T ∧ RightC T)

theorem prove_cut_criterion : cut_criterion := by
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

theorem test_eval {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    {a : U} (p : ⊥ < a) (x : U) :
    ten L T (testD p) baseD (embedU x) = T a x := by
  refine le_antisymm ((ten_bound (embed_ne x)).mpr fun r s h => ?_) ?_
  · have i := (l.s.fst _ _).trans_lt h
    have k := (l.s.snd _ _).trans_lt h
    have z : testD p r ≤ a := by
      rcases eq_or_lt_of_le (show 0 ≤ r from bot_le) with e|e
      · rw [← e,Ddf.zero];exact bot_le
      exact (test_flat p e (i.le.trans (embed_le x))).le
    rw [base_val]
    exact t.t.mono z ((clip_mono k.le).trans_eq (clip_emb x))
  refine le_of_forall_lt_imp_le_of_dense fun y k => ?_
  obtain ⟨b,i,d,j,m⟩ := shrink_high t k
  have v : d < baseD (embedU x) := by rwa [base_val,clip_emb]
  obtain ⟨s,h,u⟩ := Q_lt.mp ((Q_cut (embed_ne x)).mpr v)
  obtain ⟨r,e,w,g,f⟩ := lift_lower l (show L 0 s < embedU x by rwa [l.s.lo])
  have a₁ := (l.s.fst _ _).trans_lt f
  have a₂ : b ≤ testD p r := by rw [test_flat p e (a₁.le.trans (embed_le x))];exact i.le
  exact m.le.trans ((t.t.mono a₂ (u.le.trans (baseD.mono g.le))).trans (ten_term f))

theorem section_cont {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (h : ClosedPair (ten L T) PosCont AllCont PosCont) (a : U) : Continuous (T a) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with z|p
  · rw [← z,show T ⊥ = fun _ => ⊥ from funext t.t.zero]
    exact continuous_const
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with k|k
  · rw [← k]
    change Tendsto (T a) (𝓝 ⊥) (𝓝 (T a ⊥))
    rw [t.t.zero']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_id
      (fun _ => bot_le) (fun y => t.t.snd _ y)
  have e : T a = (ten L T (testD p) baseD).val ∘ embedU := funext fun z => (test_eval t l p z).symm
  rw [e]
  exact (h _ _ (test_pos p) base_cont _ (embed_pos k)).comp embed_cont.continuousAt

theorem section_right {T : Op} (t : Tri T) (v : ∀ a, Continuous (T a)) : RightC T := by
  intro x y p q
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,p⟩
  have : (𝓝[>] y).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,q⟩
  refine le_antisymm (le_iInf fun _ => le_iInf fun a => le_iInf fun _ => le_iInf fun b =>
    t.mono a.le b.le) ?_
  have f : Continuous (fun u => T u y) := by
    rw [show (fun u => T u y) = T y from funext (fun _ => t.comm _ _)];exact v _
  apply ge_of_tendsto (f.tendsto x |>.mono_left (nhdsWithin_le_nhds (s:=Ioi x)))
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply ge_of_tendsto ((v a).tendsto y |>.mono_left (nhdsWithin_le_nhds (s:=Ioi y)))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact iInf₂_le_of_le a (mem_Ioi.mp ha) (iInf₂_le_of_le b (mem_Ioi.mp hb) le_rfl)

def claim_12 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    ClosedPair (ten L T) PosCont AllCont PosCont → Cont T

theorem prove_claim_12 : claim_12 := fun _ _ t l h =>
  (prove_cut_criterion _ t.t.ct).mpr ⟨t.left,section_right t.t (section_cont t l h)⟩

theorem pos_nd {F : Ddf} (h : PosCont F) : ND F := by
  have : (𝓝[<] (⊤:ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,bot_lt_top⟩
  apply top_unique
  rw [← F.inf]
  apply le_of_tendsto ((h _ bot_lt_top).mono_left (nhdsWithin_le_nhds (s:=Iio ⊤)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact le_iSup₂_of_le x (mem_Iio.mp hx) le_rfl

theorem all_pos {F : Ddf} (h : AllCont F) : PosCont F := fun _ _ => h.continuousAt

theorem eps_no_pos {r : ℝ≥0∞} (p : 0 < r) : ¬ PosCont (eps r ⊤) := by
  intro h
  by_cases k : r = ⊤
  · subst r
    have v := (ND_iff _).mp (pos_nd h) _ bot_lt_top
    rw [Q_eps_gt _ bot_lt_top] at v
    exact lt_irrefl _ v
  have : (𝓝[>] r).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤,lt_top_iff_ne_top.mpr k⟩
  have b : Tendsto (eps r ⊤) (𝓝[>] r) (𝓝 ⊤) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (lt_top_iff_ne_top.mpr k))] with y hy j
    exact (eps_high _ j.ne (mem_Ioi.mp hy)).symm
  have w := tendsto_nhds_unique ((h _ p).mono_left nhdsWithin_le_nhds) b
  exact bot_ne_top ((eps_low _ k le_rfl).symm.trans w)

theorem rising {a b : ℝ≥0∞} (p : a < b) :
    ∃ F : Ddf, AllCont F ∧ eps b ⊤ ≤ F ∧ F ≤ eps a ⊤ := by
  obtain ⟨u,l,m⟩ := exists_between p
  have k := (p.trans_le le_top).ne
  have i := ENNReal.sub_ne_top (b:=a) (m.trans_le le_top).ne
  have j := (tsub_pos_of_lt l).ne'
  let d := (u-a)⁻¹
  have o : 0 < d := ENNReal.inv_pos.mpr i
  have f : d ≠ ⊤ := ENNReal.inv_ne_top.mpr j
  let F := lineD k o f
  have e : F u = ⊤ := by
    change clip ((u-a)⁻¹ * (u-a)) = ⊤
    rw [ENNReal.inv_mul_cancel j i,clip_o]
  refine ⟨F,line_all _ _ _,eps_le.mpr (fun x h => e.ge.trans (F.mono (m.trans h).le)),?_⟩
  intro x
  change F x ≤ eps a ⊤ x
  by_cases v : x = ⊤
  · rw [v,Ddf.inf];exact le_top
  rw [eps_val _ _ v]
  split
  · exact le_top
  change lineR a d x ≤ ⊥
  rw [lineR,tsub_eq_zero_of_le (le_of_not_gt ‹¬ a < x›),mul_zero,clip_z]

theorem trapped {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    {r s a b : ℝ≥0∞} (z : L r s = L a b)
    {F G : Ddf} (i : eps a ⊤ ≤ F) (j : F ≤ eps r ⊤) (k : eps b ⊤ ≤ G) (m : G ≤ eps s ⊤) :
    ten L T F G = eps (L r s) ⊤ := by
  have u := ten_mono (L:=L) t.t i k
  have v := ten_mono (L:=L) t.t j m
  rw [ten_step t l,t.t.one,← z] at u
  rw [ten_step t l,t.t.one] at v
  exact le_antisymm v u

def claim_13 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    ClosedPair (ten L T) AllCont AllCont PosCont → LS L

theorem prove_claim_13 : claim_13 := by
  intro T L t l h r s a b p q
  refine lt_of_le_of_ne (l.s.mono p.le q.le) fun e => ?_
  obtain ⟨F,f,i,j⟩ := rising p
  obtain ⟨G,g,k,m⟩ := rising q
  have v := h F G f g
  rw [trapped t l e i j k m] at v
  exact eps_no_pos (((bot_le.trans_lt p).trans_le (l.s.fst _ _)).trans_eq e.symm) v

theorem need_cancel {L : OpL} {T : Op} (t : TGood T) (l : LGood L)
    (h : ClosedPair (ten L T) ND AllCont AllCont) : CL L := by
  have e (x y z : ℝ≥0∞) (k : x ≠ ⊤) (p : y < z) (q : L x y = L x z) : False := by
    obtain ⟨G,g,i,j⟩ := rising p
    have a := h _ _ (eps_ND k) g
    rw [trapped t l q le_rfl le_rfl i j] at a
    exact eps_no_pos (((bot_le.trans_lt p).trans_le (l.s.snd _ _)).trans_eq q.symm) (all_pos a)
  intro x y z u
  by_cases k : x = ⊤
  · exact Or.inl k
  right
  exact le_antisymm (le_of_not_gt fun p => e x z y k p u.symm)
    (le_of_not_gt fun p => e x y z k p u)

theorem min_tri : Tri (min : Op) := by
  refine ⟨⟨fun x => min_eq_left le_top, min_comm, min_le_min⟩, min_assoc⟩

theorem min_cont : Cont (min : Op) := continuous_fst.min continuous_snd

noncomputable def halfU : U := ⟨1/2,by norm_num,by norm_num⟩

theorem half_posU : ⊥ < halfU := by change (0:ℝ) < 1/2; norm_num

theorem max_conorm : Conorm (max : OpL) :=
  ⟨fun _ _ _ _ => max_le_max,fun _ => ⟨max_eq_right bot_le,max_eq_left bot_le⟩,max_comm,max_assoc⟩

theorem max_cont : ContL max := continuous_fst.max continuous_snd

theorem max_good : LGood max := ⟨max_conorm,continuous_rc max_cont max_conorm⟩
theorem min_good : TGood min := ⟨min_tri,cont_left min_tri.ct.mono min_cont⟩

theorem Q_base_zero : Q baseD ⊥ = 0 := by
  refine bot_unique (le_of_forall_gt_imp_ge_of_dense fun x h => Q_le_of_lt ?_)
  rw [base_val]
  exact ENNReal.toReal_pos (lt_min h zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right x 1))

theorem Q_base_pos {p : U} (h : ⊥ < p) : 0 < Q baseD p := by
  refine (embed_pos h).trans_le ((adj_fin (embed_ne p)).mp ?_)
  rw [base_val,clip_emb]

noncomputable def Nabla := range Q

noncomputable def printedK (L : OpL) (u v : U → ℝ≥0∞) (y : U) :=
  ⨅ a, ⨅ b, ⨅ (_ : L (embedU a) (embedU b) = embedU y), L (u a) (v b)

def claim_14 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → LGood L →
    ∀ u ∈ Nabla, ∀ v ∈ Nabla, ∀ z y, z < y →
      ∃ a b, z < T a b ∧ L (u a) (v b) ≤ printedK L u v y

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  let v := Q (eps 0 ⊤)
  have j : halfU < ⊤ := by change (1:ℝ)/2 < 1;norm_num
  have i : max (embedU ⊥) (embedU halfU) = embedU halfU := by
    rw [embed_zero];exact max_eq_right bot_le
  have w : printedK max (Q baseD) v halfU ≤ 0 := by
    refine iInf_le_of_le ⊥ (iInf₂_le_of_le halfU i ?_)
    unfold v
    rw [Q_base_zero,Q_eps_gt _ j,max_self]
  obtain ⟨a,b,k,l⟩ := h min max min_tri min_cont max_good _ ⟨baseD,rfl⟩
    v ⟨eps 0 ⊤,rfl⟩ _ _ half_posU
  exact (Q_base_pos (k.trans_le (min_le_left a b))).not_ge ((le_max_left _ _).trans (l.trans w))

noncomputable def exactK (L : OpL) (T : Op) (u v : U → ℝ≥0∞) (y : U) :=
  ⨅ a, ⨅ b, ⨅ (_ : T a b = y), L (u a) (v b)

theorem compact_level {T : Op} (t : Tri T) (c : Cont T) {z y : U} (h : z < y)
    {W : U → U → ℝ≥0∞} (m : ∀ ⦃a b p q⦄, a ≤ p → b ≤ q → W a b ≤ W p q) :
    ∃ a b, z < T a b ∧ T a b ≤ y ∧ ∀ p q, y ≤ T p q → W a b ≤ W p q := by
  let K := {p : U × U | y ≤ T p.1 p.2}
  have k : IsCompact K := (isClosed_le (continuous_const (y:=y)) c).isCompact
  let I := {p : U × U // z < T p.1 p.2}
  let R : I → Set (U × U) := fun a => Ioi a.val.1 ×ˢ Ioi a.val.2
  have u : K ⊆ ⋃ a, R a := by
    intro p hp
    obtain ⟨a,l,b,r,e⟩ := shrink_high (T:=T) ⟨t,cont_left t.ct.mono c⟩ (h.trans_le hp)
    exact mem_iUnion.mpr ⟨⟨(a,b),e⟩,l,r⟩
  obtain ⟨B,hB⟩ := k.elim_finite_subcover R (fun _ => isOpen_Ioi.prod isOpen_Ioi) u
  have w : (⊤,⊤) ∈ K := by change y ≤ T ⊤ ⊤;rw [t.one];exact le_top
  obtain ⟨d,e,_⟩ := mem_iUnion₂.mp (hB w)
  obtain ⟨r,_,f⟩ := B.exists_min_image (fun i => W i.val.1 i.val.2) ⟨d,e⟩
  have best (p q : U) (l : y ≤ T p q) : W r.val.1 r.val.2 ≤ W p q := by
    obtain ⟨j,a,b⟩ := mem_iUnion₂.mp (hB (show (p,q) ∈ K from l))
    exact (f _ a).trans (m (mem_Ioi.mp b.1).le (mem_Ioi.mp b.2).le)
  rcases le_or_gt (T r.val.1 r.val.2) y with l|l
  · exact ⟨_,_,r.property,l,best⟩
  have v : Continuous (fun i => T i r.val.2) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (bot_le : ⊥ ≤ r.val.1) v.continuousOn
    (show y ∈ Icc (T ⊥ r.val.2) (T r.val.1 r.val.2) by rw [t.zero];exact ⟨bot_le,l.le⟩)
  exact ⟨a,r.val.2,h.trans_eq eq.symm,eq.le,fun p q k' =>
    (m ha.2 le_rfl).trans (best p q k')⟩

theorem corrected_level {T : Op} {L : OpL} (t : Tri T) (c : Cont T) (s : Conorm L)
    {u v : U → ℝ≥0∞} (m : Monotone u) (n : Monotone v) {z y : U} (h : z < y) :
    ∃ a b, z < T a b ∧ T a b ≤ y ∧ L (u a) (v b) ≤ exactK L T u v y ∧
      L (u a) (v b) ≤ qlevel L T u v y := by
  obtain ⟨a,b,p,q,g⟩ := compact_level t c h (W:=fun x y => L (u x) (v y))
    (fun _ _ _ _ l r => s.mono (m l) (n r))
  exact ⟨a,b,p,q,le_iInf fun x => le_iInf fun y => le_iInf fun e => g x y e.ge,qlevel_ge.mpr fun x y k => g x y k.le⟩

theorem Q_witness {T : Op} {L : OpL} (t : TGood T) (c : Cont T) (l : LGood L)
    (F G : Ddf) {z y : U} (h : z < y) :
    ∃ a b, z < T a b ∧ L (Q F a) (Q G b) ≤ Q (ten L T F G) y := by
  obtain ⟨a,b,i,_,_,j⟩ := corrected_level t.t c l.s (Q_mono F) (Q_mono G) h
  rw [prove_claim_7 T L t l]
  exact ⟨a,b,i,j⟩

def Qpos (F : Ddf) := ∀ a b, a < b → Q F a < Q F b ∨ Q F b = 0

theorem no_gap {F : Ddf} {x : ℝ≥0∞} (c : ContinuousAt F x) {a : U} (p : F x < a) :
    x < Q F a := by
  have k : x ≠ ⊤ := by intro h;rw [h,F.inf] at p;exact not_top_lt p
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,lt_top_iff_ne_top.mpr k⟩
  obtain ⟨y,i,j⟩ := ((eventually_mem_nhdsWithin (s:=Ioi x) (a:=x)).and
    ((c.eventually (gt_mem_nhds p)).filter_mono nhdsWithin_le_nhds)).exists
  have w : y ≠ ⊤ := by intro h;rw [h,F.inf] at j;exact not_top_lt j
  exact (mem_Ioi.mp i).trans_le ((adj_fin w).mp j.le)

theorem Q_finite_value (F : Ddf) {a : U} (p : Q F a ≠ ⊤) : F (Q F a) ≤ a :=
  (adj_fin p).mpr le_rfl

theorem pos_qpos {F : Ddf} (h : PosCont F) : Qpos F := by
  intro a b l
  rcases eq_or_lt_of_le (show 0 ≤ Q F b from bot_le) with k|k
  · exact Or.inr k.symm
  left
  have w := (ND_iff _).mp (pos_nd h) a (lt_top_of_lt l)
  rcases eq_or_lt_of_le (Q_mono F l.le) with e|e
  · have u := no_gap (h _ (k.trans_eq e.symm)) ((Q_finite_value F w.ne).trans_lt l)
    exact u
  exact e

theorem all_strictQ {F : Ddf} (h : AllCont F) : StrictMono (Q F) := by
  intro a b l
  have p := (ND_iff _).mp (pos_nd (all_pos h)) a (lt_top_of_lt l)
  exact no_gap h.continuousAt ((Q_finite_value _ p.ne).trans_lt l)

theorem Q_cont_at {F : Ddf} (d : ND F) {x : ℝ≥0∞}
    (h : ∀ b, F x < b → x < Q F b) : ContinuousAt F x := by
  have k : leftD F x = F x := by
    by_cases e : x = ⊤
    · rw [e,F.inf];exact d
    exact F.left e
  refine tendsto_order.mpr ⟨fun a p => ?_,fun a p => ?_⟩
  · rw [← k] at p
    obtain ⟨r,p⟩ := lt_iSup_iff.mp p
    obtain ⟨l,m⟩ := lt_iSup_iff.mp p
    filter_upwards [lt_mem_nhds l] with y hy
    exact m.trans_le (F.mono hy.le)
  obtain ⟨b,l,m⟩ := exists_between p
  filter_upwards [gt_mem_nhds (h _ l)] with y hy
  exact (before_Q hy).trans_lt m

theorem qpos_nd {F : Ddf} (k : Qpos F) : ND F := by
  refine (ND_iff _).mpr fun a p => ?_
  have h := k a ⊤ p
  rw [Q_top] at h
  exact h.resolve_right ENNReal.top_ne_zero

theorem qpos_pos {F : Ddf} (k : Qpos F) : PosCont F := by
  intro x p
  refine Q_cont_at (qpos_nd k) fun b l => ?_
  have m : x ≠ ⊤ := by intro h;rw [h,F.inf] at l;exact not_top_lt l
  have a : x ≤ Q F (F x) := (adj_fin m).mp le_rfl
  have z := k _ _ l
  exact a.trans_lt (z.resolve_right (p.trans_le (a.trans (Q_mono F l.le))).ne')

theorem strictQ_all {F : Ddf} (h : StrictMono (Q F)) : AllCont F := by
  refine continuous_iff_continuousAt.mpr fun x => Q_cont_at
    (qpos_nd (fun _ _ k => Or.inl (h k))) fun b l => ?_
  have m : x ≠ ⊤ := by intro e;rw [e,F.inf] at l;exact not_top_lt l
  exact ((adj_fin m).mp le_rfl).trans_lt (h l)

theorem before_two {T : Op} {L : OpL} (t : TGood T) (l : LGood L) {F G : Ddf}
    {z p q : U} (h : z < T p q) :
    Q (ten L T F G) z ≤ L (Q F p) (Q G q) := by
  rw [prove_claim_7 T L t l]
  exact qlevel_term h

theorem zero_Q {L : OpL} {T : Op} (t : TGood T) (l : LGood L) {F G : Ddf}
    {z p q : U} (h : z < T p q) (i : Q F p = 0) (j : Q G q = 0) :
    Q (ten L T F G) z = 0 := by
  have v := before_two (F:=F) (G:=G) t l h
  rw [i,j,l.s.lo] at v
  exact bot_unique v

theorem pos_closed {T : Op} {L : OpL} (t : TGood T) (l : LGood L) (c : Cont T) (s : LS L) :
    ClosedPair (ten L T) PosCont PosCont PosCont := by
  intro F G f g
  apply qpos_pos
  intro z y h
  by_cases eq : Q (ten L T F G) y = 0
  · exact Or.inr eq
  left
  obtain ⟨w,i,j⟩ := exists_between h
  by_cases m : Q (ten L T F G) w = 0
  · exact ((Q_mono _ i.le).trans_eq m).trans_lt (pos_iff_ne_zero.mpr eq)
  obtain ⟨p,q,k,v⟩ := Q_witness t c l F G j
  obtain ⟨a,u,b,r,d⟩ := shrink_high t k
  refine (before_two t l (i.trans d)).trans_lt (lt_of_lt_of_le ?_ v)
  rcases pos_qpos f _ _ u with x|x
  · rcases pos_qpos g _ _ r with o|o
    · exact s _ _ _ _ x o
    have e := bot_unique ((Q_mono G r.le).trans_eq o)
    rw [o,e,l.s.ro,l.s.one]
    exact x
  rcases pos_qpos g _ _ r with o|o
  · have e := bot_unique ((Q_mono F u.le).trans_eq x)
    rw [x,e,l.s.lo,l.s.unit]
    exact o
  exact (m (zero_Q t l k x o)).elim

theorem pos_top : PosCont ⊤ := by
  rw [← eps_top]
  intro x h
  refine (continuousAt_const (y:=(⊤:U))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with u hu
  exact top_unique (eps_le.mp le_rfl _ hu)

theorem top_not_all : ¬ AllCont ⊤ := by
  intro h
  have k := all_strictQ h half_posU
  rw [← eps_top,Q_eps_gt _ bot_lt_top,Q_eps_gt _ (show halfU < ⊤ by
    change (1:ℝ)/2 < 1;norm_num)] at k
  exact lt_irrefl _ k

def claim_15 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    (ClosedPair (ten L T) PosCont PosCont PosCont ↔ Cont T ∧ LS L) ∧
    (Cont T ∧ LS L → SubMon (ten L T) PosCont)

theorem prove_claim_15 : claim_15 := by
  intro T L t l
  refine ⟨⟨fun h => ?_,fun k => pos_closed t l k.1 k.2⟩,fun k =>
    ⟨⟨ten_algebra t l,⟨_,pos_top⟩,pos_closed t l k.1 k.2⟩,pos_top⟩⟩
  exact ⟨prove_claim_12 T L t l (fun _ _ f g => h _ _ f (all_pos g)),
    prove_claim_13 T L t l (fun _ _ f g => h _ _ (all_pos f) (all_pos g))⟩

theorem all_of_pos_le {F G : Ddf} (f : PosCont F) (g : AllCont G) (h : F ≤ G) : AllCont F := by
  apply strictQ_all
  intro a b k
  have p : 0 < Q F b := ((bot_le.trans_lt (all_strictQ g k)).trans_le (Q_anti h b))
  exact (pos_qpos f _ _ k).resolve_right p.ne'

theorem all_closed {T : Op} {L : OpL} (t : TGood T) (l : LGood L) (c : Cont T) (s : LS L) :
    ClosedPair (ten L T) AllCont AllCont AllCont := fun _ _ f g =>
  all_of_pos_le (pos_closed t l c s _ _ (all_pos f) (all_pos g)) f ((ten_algebra t l).fst _ _)

def claim_16 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → LGood L →
    (ClosedPair (ten L T) AllCont AllCont AllCont ↔ LS L) ∧
    (LS L → SubSemi (ten L T) AllCont ∧ ¬ SubMon (ten L T) AllCont ∧ ¬ AllCont (eps 0 ⊤))

theorem prove_claim_16 : claim_16 := by
  intro T L t c l
  have k : TGood T := ⟨t,cont_left t.ct.mono c⟩
  refine ⟨⟨fun h => prove_claim_13 T L k l (fun _ _ f g => all_pos (h _ _ f g)),
    all_closed k l c⟩,fun v =>
    ⟨⟨ten_algebra k l,⟨_,base_cont⟩,all_closed k l c v⟩,fun h => top_not_all h.2,?_⟩⟩
  rw [eps_top];exact top_not_all

theorem max_product {T : Op} (t : TGood T) (F G : Ddf) (x : ℝ≥0∞) :
    ten max T F G x = T (F x) (G x) := by
  by_cases h : x = ⊤
  · rw [h,Ddf.inf,Ddf.inf,Ddf.inf,t.t.one]
  refine le_antisymm ((ten_bound h).mpr fun u v k =>
    t.t.mono (F.mono ((max_lt_iff.mp k).1.le)) (G.mono ((max_lt_iff.mp k).2.le)))
    (le_of_forall_lt_imp_le_of_dense fun a k => ?_)
  obtain ⟨p,i,q,j,w⟩ := shrink_high t k
  obtain ⟨u,hu,l⟩ := Q_lt.mp ((Q_cut h).mpr i)
  obtain ⟨v,hv,m⟩ := Q_lt.mp ((Q_cut h).mpr j)
  exact w.le.trans ((t.t.mono l.le m.le).trans (ten_term (max_lt hu hv)))

def TSprint (T : Op) := ∀ x y a b, x < y → a < b → T x y < T a b

def claim_17 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → Conorm L → ContL L →
    (ClosedPair (ten L T) Strong Strong Strong ↔ LS L ∧ TSprint T) ∧
    (LS L ∧ TSprint T → SubSemi (ten L T) Strong)

theorem strong_max_min : ClosedPair (ten max min) Strong Strong Strong := by
  intro F G f g
  have k : (ten max min F G).val = fun x => min (F x) (G x) := funext (max_product min_good _ _)
  unfold Strong
  rw [k]
  exact ⟨f.1.min g.1,fun x y p => lt_min ((min_le_left _ _).trans_lt (f.2 p))
    ((min_le_right _ _).trans_lt (g.2 p))⟩

theorem ts_false (T : Op) : ¬ TSprint T := fun k =>
  lt_irrefl _ (k _ _ _ _ bot_lt_top bot_lt_top)

theorem refute_claim_17 : ¬ claim_17 := fun h => ts_false min
  (((h min max min_tri min_cont max_conorm max_cont).1.mp strong_max_min).2)

theorem cancel_closed {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (c : Cont T) (s : CL L) : ClosedPair (ten L T) ND AllCont AllCont := by
  intro F G f g
  apply strictQ_all
  intro z y h
  obtain ⟨p,q,k,v⟩ := Q_witness t c l F G h
  obtain ⟨a,u,b,r,d⟩ := shrink_high t k
  have h₁ := ((ND_iff _).mp f _ (lt_top_of_lt u)).ne
  exact (before_two t l d).trans_lt ((CL_strict l.s s h₁ (all_strictQ g r)).trans_le
    ((l.s.mono (Q_mono F u.le) le_rfl).trans v))

def claim_18 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    (ClosedPair (ten L T) ND AllCont AllCont ↔ Cont T ∧ CL L) ∧
    (Cont T ∧ CL L → Ideal (ten L T) ND AllCont)

theorem prove_claim_18 : claim_18 := by
  intro T L t l
  refine ⟨⟨fun h => ?_,fun k => cancel_closed t l k.1 k.2⟩,fun k => ?_⟩
  · exact ⟨prove_claim_12 T L t l (fun _ _ f g => all_pos (h _ _ (pos_nd f) g)),need_cancel t l h⟩
  have v := CL_ls l.s k.2
  have p := cancel_closed t l k.1 k.2
  refine ⟨(prove_claim_11 T L t l).2 (LS_nodiv v),
    (prove_claim_16 T L t.t k.1 l).2 v |>.1,fun _ g => pos_nd (all_pos g),p,
    fun F G f g => ?_⟩
  rw [ten_comm t.t l.s]
  exact p _ _ g f

noncomputable def sumL (x y : ℝ≥0∞) := x+y

theorem sum_s : Conorm sumL :=
  ⟨fun _ _ _ _ => add_le_add,fun x => ⟨zero_add x,add_zero x⟩,add_comm,add_assoc⟩

theorem sum_c : ContL sumL := continuous_fst.add continuous_snd

theorem sum_good : LGood sumL := ⟨sum_s,continuous_rc sum_c sum_s⟩

theorem sum_cancel : CL sumL := by
  intro x y z h
  by_cases e : x = ⊤
  · exact Or.inl e
  exact Or.inr ((ENNReal.add_right_inj e).mp h)

theorem Q_right_pt {F : Ddf} {a : U} {x : ℝ≥0∞} (h : Q F a < x) :
    ∃ b > a, Q F b < x := by
  obtain ⟨r,i,j⟩ := Q_lt.mp h
  obtain ⟨b,p,q⟩ := exists_between j
  exact ⟨b,p,(Q_le_of_lt q).trans_lt i⟩

theorem Q_right (F : Ddf) (a : U) : Q F a = ⨅ b, ⨅ (_ : a < b), Q F b := by
  refine le_antisymm (le_iInf fun _ => le_iInf fun h => Q_mono F h.le)
    (le_of_forall_gt_imp_ge_of_dense fun x h => ?_)
  obtain ⟨b,k,v⟩ := Q_right_pt h
  exact iInf₂_le_of_le b k v.le

theorem Q_approx {L : OpL} (l : LGood L) {F G : Ddf} {a b : U} {r : ℝ≥0∞}
    (h : L (Q F a) (Q G b) < r) :
    ∃ u > a, ∃ v > b, L (Q F u) (Q G v) < r := by
  obtain ⟨x,p,y,q,k⟩ := lift_lower l h
  obtain ⟨u,i,j⟩ := Q_right_pt p
  obtain ⟨v,d,e⟩ := Q_right_pt q
  exact ⟨u,i,v,d,(l.s.mono j.le e.le).trans_lt k⟩

theorem Q_budget {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (F G : Ddf) {a b z : U} (h : ∀ u > a, ∀ v > b, z < T u v) :
    Q (ten L T F G) z ≤ L (Q F a) (Q G b) := by
  refine le_of_forall_gt_imp_ge_of_dense fun x k => ?_
  obtain ⟨u,i,v,j,e⟩ := Q_approx l k
  exact (before_two t l (h u i v j)).trans e.le

theorem min_dual {L : OpL} (l : LGood L) (F G : Ddf) (a : U) :
    Q (ten L min F G) a = L (Q F a) (Q G a) := by
  refine le_antisymm (Q_budget min_good l F G (fun _ i _ j => lt_min i j)) ?_
  rw [prove_claim_7 _ _ min_good l]
  exact qlevel_ge.mpr fun p q h =>
    l.s.mono (Q_mono F (lt_min_iff.mp h).1.le) (Q_mono G (lt_min_iff.mp h).2.le)

theorem Q_lt_between {F : Ddf} {x y : ℝ≥0∞} {p q : U}
    (i : p < F x) (j : F x < F y) (k : F y ≤ q) : Q F p < Q F q := by
  have h : x < y := lt_of_not_ge fun r => j.not_ge (F.mono r)
  exact (Q_le_of_lt i).trans_lt (h.trans_le (le_of_not_gt fun u => k.not_gt (after_Q u)))

theorem interval_Q {F : Ddf} {a b : ℝ≥0∞} (p : a ≤ b) (h : ContinuousOn F (Icc a b)) :
    StrictMonoOn (Q F) (Icc (F a) (F b)) := by
  intro x hx y hy k
  obtain ⟨s,i,j⟩ := exists_between k
  obtain ⟨t,l,m⟩ := exists_between j
  obtain ⟨u,_,e⟩ := intermediate_value_Icc p h
    (show s ∈ Icc (F a) (F b) from ⟨hx.1.trans i.le,j.le.trans hy.2⟩)
  obtain ⟨v,_,f⟩ := intermediate_value_Icc p h
    (show t ∈ Icc (F a) (F b) from ⟨hx.1.trans (i.trans l).le,m.le.trans hy.2⟩)
  exact Q_lt_between (i.trans_eq e.symm) ((e.trans_lt l).trans_eq f.symm) (f.le.trans m.le)

theorem left_cont_local (F : Ddf) {x : ℝ≥0∞} (p : x ≠ ⊤) {a : U} (h : a < F x) :
    ∀ᶠ y in 𝓝 x, a < F y := by
  filter_upwards [lt_mem_nhds ((Q_cut p).mpr h)] with y hy
  exact after_Q hy

theorem Q_interval {F : Ddf} {a b : ℝ≥0∞} (h : StrictMonoOn (Q F) (Icc (F a) (F b))) :
    ContinuousOn F (Icc a b) := by
  intro x hx
  refine tendsto_order.mpr ⟨fun z k => ?_,fun z k => ?_⟩
  · by_cases u : x = ⊤
    · rcases lt_or_ge z (F a) with l|l
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact l.trans_le (F.mono hy.1)
      have w : Q F z < x := by
        refine (h ⟨l,k.le.trans (F.mono hx.2)⟩ ⟨F.mono hx.1,F.mono hx.2⟩ k).trans_le ?_
        rw [u];exact le_top
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds w)] with y hy
      exact after_Q hy
    exact (left_cont_local F u k).filter_mono nhdsWithin_le_nhds
  rcases lt_or_ge (F b) z with l|l
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (F.mono hy.2).trans_lt l
  obtain ⟨w,i,j⟩ := exists_between k
  have q := h (show F x ∈ Icc (F a) (F b) from ⟨F.mono hx.1,F.mono hx.2⟩)
    ⟨(F.mono hx.1).trans i.le,j.le.trans l⟩ i
  have w' : x < Q F w := (le_of_not_gt fun p => lt_irrefl _ (after_Q p)).trans_lt q
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds w')] with y hy
  exact (before_Q hy).trans_lt j

theorem interval_open_Q {F : Ddf} {a b : ℝ≥0∞} (h : ContinuousOn F (Ioo a b)) :
    StrictMonoOn (Q F) (Ioo (afterD F a) (leftD F b)) := by
  intro p hp q hq k
  obtain ⟨u,i⟩ := iInf_lt_iff.mp hp.1
  obtain ⟨j,l⟩ := iInf_lt_iff.mp i
  obtain ⟨v,m⟩ := lt_iSup_iff.mp hq.2
  obtain ⟨n,o⟩ := lt_iSup_iff.mp m
  have e : u ≤ v := le_of_not_gt fun r => (l.trans (k.trans o)).not_ge (F.mono r.le)
  have c : ContinuousOn F (Icc u v) := h.mono fun _ w =>
    ⟨j.trans_le w.1,w.2.trans_lt n⟩
  exact interval_Q e c ⟨l.le,(k.trans o).le⟩ ⟨(l.trans k).le,o.le⟩ k

theorem Q_interval_open {F : Ddf} {a b : ℝ≥0∞}
    (h : StrictMonoOn (Q F) (Ioo (afterD F a) (leftD F b))) :
    ContinuousOn F (Ioo a b) := by
  intro x hx
  have f : x ≠ ⊤ := (hx.2.trans_le le_top).ne
  refine tendsto_order.mpr ⟨fun _ k => (left_cont_local F f k).filter_mono nhdsWithin_le_nhds,
    fun z k => ?_⟩
  rcases lt_or_ge (leftD F b) z with l|l
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact lt_of_le_of_lt (le_iSup₂_of_le u hu.2 le_rfl) l
  obtain ⟨p,i,j⟩ := exists_between k
  obtain ⟨q,m,n⟩ := exists_between j
  have e : afterD F a < p := (iInf₂_le_of_le x hx.1 le_rfl).trans_lt i
  have r := h ⟨e,j.trans_le l⟩ ⟨e.trans m,n.trans_le l⟩ m
  have t := ((adj_fin f).mp i.le).trans_lt r
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds t)] with u hu
  exact (before_Q hu).trans_lt n

def claim_19 : Prop := ∀ F : Ddf, ClosedStrict F ∧ OpenStrict F

theorem prove_claim_19 : claim_19 := fun _ =>
  ⟨fun _ _ p => ⟨interval_Q p,Q_interval⟩,fun _ _ _ => ⟨interval_open_Q,Q_interval_open⟩⟩

theorem base_strict : StrictMonoOn baseD (Icc 0 1) := by
  intro x hx y hy p
  rw [base_val,base_val]
  change (min x 1).toReal < (min y 1).toReal
  rw [min_eq_left hx.2,min_eq_left hy.2]
  exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx.2)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hy.2)).mpr p

theorem Q_base_val {a : U} (p : a < ⊤) : Q baseD a = embedU a := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x k => ?_)
    ((adj_fin (embed_ne a)).mp (by rw [base_val,clip_emb]))
  rcases lt_or_ge x 1 with l|l
  · have v : baseD (embedU a) < baseD x := base_strict ⟨bot_le,embed_le _⟩ ⟨bot_le,l.le⟩ k
    rw [base_val,clip_emb] at v
    exact Q_le_of_lt v
  exact (Q_le_of_lt (F:=baseD) (x:=1) (by rwa [base_val,clip_o])).trans l

theorem Q_base_discont : ¬ ContinuousOn (Q baseD) (Icc (baseD 0) (baseD 1)) := by
  intro h
  rw [baseD.zero,base_val,clip_o,Icc_bot_top] at h
  have v := continuousOn_univ.mp h
  have : (𝓝[<] (⊤:U)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,bot_lt_top⟩
  have w : Q baseD ⊤ ≤ 1 := by
    apply le_of_tendsto ((v.tendsto ⊤).mono_left (nhdsWithin_le_nhds (s:=Iio ⊤)))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Q_base_val (mem_Iio.mp hy)];exact embed_le _
  rw [Q_top] at w
  exact ENNReal.one_ne_top (top_unique w)

def claim_20 : Prop :=
    (StrictMonoOn baseD (Icc 0 1) ∧ baseD 0 < baseD 1 ∧
      ¬ ContinuousOn (Q baseD) (Icc (baseD 0) (baseD 1))) ∧
    (∃ F : Ddf, ContinuousOn (Q F) (Icc (F 0) (F 1)) ∧ ¬ StrictMonoOn F (Icc 0 1))

theorem prove_claim_20 : claim_20 := by
  refine ⟨⟨base_strict,base_strict (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one,Q_base_discont⟩,eps 1 ⊤,?_,?_⟩
  · rw [Ddf.zero,eps_low _ (by simp) le_rfl,Icc_self]
    exact continuousOn_singleton _ _
  intro k
  have v := k (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  rw [Ddf.zero,eps_low _ (by simp) le_rfl] at v
  exact lt_irrefl _ v

def claim_21 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → LGood L →
    ∀ u ∈ Nabla, ∀ v ∈ Nabla, ∀ z y, z < y →
      ∃ a b, z < T a b ∧ T a b ≤ y ∧ L (u a) (v b) ≤ exactK L T u v y

theorem prove_claim_21 : claim_21 := by
  rintro T L t c l _ ⟨F,rfl⟩ _ ⟨G,rfl⟩ z y h
  obtain ⟨a,b,i,j,k,_⟩ := corrected_level t c l.s (Q_mono F) (Q_mono G) h
  exact ⟨a,b,i,j,k⟩

noncomputable def phi : ℝ≥0∞ ≃o U := ENNReal.orderIsoUnitIntervalBirational

noncomputable def basisD : Ddf :=
  ⟨phi,phi.monotone,phi.map_bot,phi.map_top,fun _ _ _ => phi.continuous.continuousWithinAt⟩

theorem basis_strong : Strong basisD := ⟨phi.continuous,phi.strictMono⟩

noncomputable def blendU (d u v : U) : U :=
  ⟨(1-d.val)*u.val+d.val*v.val,add_nonneg
    (mul_nonneg (sub_nonneg.mpr d.property.2) u.property.1)
    (mul_nonneg d.property.1 v.property.1),by
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr d.property.2) u.property.2,
        mul_le_of_le_one_right d.property.1 v.property.2]⟩

theorem blend_cont {X : Type} [TopologicalSpace X] {g f : X → U} (c : Continuous f)
    (h : Continuous g) (d : U) : Continuous (fun x => blendU d (f x) (g x)) :=
  Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp c)).add
    (continuous_const.mul (continuous_subtype_val.comp h))) _

theorem blend_strict (F : Ddf) {d : U} (p : ⊥ < d) :
    StrictMono (fun x => blendU d (F x) (phi x)) := by
  intro x y h
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show (F x).val ≤ (F y).val from F.mono h.le)
      (sub_nonneg.mpr d.property.2))
    (mul_lt_mul_of_pos_left (show (phi x).val < (phi y).val from phi.strictMono h)
      (show 0 < d.val from p))

theorem blend_same (d x : U) : blendU d x x = x := by
  apply Subtype.ext
  change (1-d.val)*x.val+d.val*x.val=x.val
  ring

noncomputable def blend {F : Ddf} (h : AllCont F) {d : U} (p : ⊥ < d) : Ddf :=
  ⟨fun x => blendU d (F x) (phi x),(blend_strict F p).monotone,
    by simp only [F.zero,show phi 0 = ⊥ from phi.map_bot,blend_same],
    by simp only [F.inf,phi.map_top,blend_same],fun _ _ _ =>
      (blend_cont h phi.continuous d).continuousWithinAt⟩

theorem blend_good {F : Ddf} (h : AllCont F) {d : U} (p : ⊥ < d) :
    Strong (blend h p) := ⟨blend_cont h phi.continuous d,blend_strict _ p⟩

theorem blend_dist {F : Ddf} (h : AllCont F) {d : U} (p : ⊥ < d) (x : ℝ≥0∞) :
    (F x).val - d.val ≤ (blend h p x).val ∧ (blend h p x).val ≤ (F x).val + d.val := by
  change (F x).val - d.val ≤ (1-d.val)*(F x).val+d.val*(phi x).val ∧
    (1-d.val)*(F x).val+d.val*(phi x).val ≤ (F x).val+d.val
  constructor <;> linarith [mul_le_of_le_one_right d.property.1 (F x).property.2,
    mul_le_of_le_one_right d.property.1 (phi x).property.2,
    mul_nonneg d.property.1 (F x).property.1,mul_nonneg d.property.1 (phi x).property.1]

theorem choose_weight {r : ℝ} (k : 0 < r) : ∃ d : U, ⊥ < d ∧ d.val < r := by
  obtain ⟨d,i,j⟩ := exists_between (lt_min k zero_lt_one)
  exact ⟨⟨d,i.le,(lt_min_iff.mp j).2.le⟩,i,(lt_min_iff.mp j).1⟩

theorem strong_rising {r u : ℝ≥0∞} (p : r < u) {a b : U} (q : ⊥ < a) (k : b < ⊤) :
    ∃ F : Ddf, Strong F ∧ F r < a ∧ b < F u := by
  obtain ⟨s,i,j⟩ := exists_between p
  obtain ⟨F,h,m,n⟩ := rising i
  have l : F r = ⊥ := bot_unique ((n r).trans_eq (eps_low _ (lt_top_of_lt i).ne le_rfl))
  have e : F u = ⊤ := top_unique (eps_le.mp m u j)
  obtain ⟨d,w,v⟩ := choose_weight (lt_min (show 0 < a.val from q) (sub_pos.mpr
    (show b.val < 1 from k)))
  obtain ⟨f,g⟩ := lt_min_iff.mp v
  refine ⟨blend h w,blend_good h w,?_,?_⟩
  · have z := (blend_dist h w r).2
    rw [l] at z
    change (blend h w r).val < a.val
    linarith [show (⊥:U).val = 0 from rfl]
  have z := (blend_dist h w u).1
  rw [e] at z
  change b.val < (blend h w u).val
  linarith [show (⊤:U).val = 1 from rfl]

def TS (T : Op) := ∀ x y a b, x < a → y < b → T x y < T a b

theorem strong_needs_ls {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (h : ClosedPair (ten L T) Strong Strong Strong) : LS L := by
  intro r s u v p q
  refine lt_of_le_of_ne (l.s.mono p.le q.le) fun e => ?_
  obtain ⟨a,i,b,j,k⟩ := shrink_high t (show halfU < T ⊤ ⊤ by
    rw [t.t.one];change (1:ℝ)/2 < 1;norm_num)
  obtain ⟨F,f,m,n⟩ := strong_rising p half_posU i
  obtain ⟨G,g,o,w⟩ := strong_rising q half_posU j
  let H := ten L T F G
  have z : Q H halfU ≤ L r s := by
    unfold H
    rw [e,prove_claim_7 T L t l]
    exact (qlevel_term k).trans (l.s.mono (Q_le_of_lt n) (Q_le_of_lt w))
  have d : L r s ≤ Q H (max (F r) (G s)) := by
    rw [← adj]
    refine iSup_le fun y => iSup_le fun k => (ten_bound (lt_top_of_lt k).ne).mpr
      fun a b k' => ?_
    rcases le_or_gt a r with y'|y'
    · exact le_max_of_le_left ((t.t.fst _ _).trans (F.mono y'))
    have l' : b ≤ s := le_of_not_gt fun v' => (k'.trans k).not_ge (l.s.mono y'.le v'.le)
    exact le_max_of_le_right ((t.t.snd _ _).trans (G.mono l'))
  exact (all_strictQ (h F G f g).1 (max_lt m o)).not_ge (z.trans d)

theorem strong_band {a b : U} (p : a < b) {w : ℝ≥0∞} (k : w ≠ ⊤) (l : 1 ≤ w) :
    ∃ F : Ddf, Strong F ∧ a < F 1 ∧ F w < b := by
  obtain ⟨c,i,j⟩ := exists_between p
  let V := lineD k zero_lt_one ENNReal.one_ne_top
  have h := line_all k zero_lt_one ENNReal.one_ne_top
  let v := fun x => max (min c (baseD x)) (V x)
  have t : Continuous v := (continuous_const.min base_cont).max h
  have m : Monotone v :=
    fun _ _ e => max_le_max (min_le_min le_rfl (baseD.mono e)) (V.mono e)
  let G : Ddf := ⟨v,m,by simp [v,baseD.zero,V.zero],by simp [v,V.inf],
    fun _ _ _ => t.continuousWithinAt⟩
  have val (x) (e : 1 ≤ x) (r : x ≤ w) : G x = c := by
    have z : V x = ⊥ := by change lineR _ _ _ = _;rw [lineR,tsub_eq_zero_of_le r,mul_zero,clip_z]
    have f : baseD x = ⊤ := top_unique
      ((show baseD 1 = ⊤ by rw [base_val,clip_o]).ge.trans (baseD.mono e))
    change max (min c (baseD x)) (V x) = c
    simp [f,z]
  obtain ⟨d,u,bnd⟩ := choose_weight (lt_min
    (sub_pos.mpr (show a.val < c.val from i)) (sub_pos.mpr (show c.val < b.val from j)))
  have cc : AllCont G := t
  refine ⟨blend cc u,blend_good cc u,?_,?_⟩
  · have z := (blend_dist cc u 1).1
    rw [val _ le_rfl l] at z
    change a.val < (blend cc u 1).val
    linarith [(lt_min_iff.mp bnd).1]
  have z := (blend_dist cc u w).2
  rw [val _ l le_rfl] at z
  change (blend cc u w).val < b.val
  linarith [(lt_min_iff.mp bnd).2]

theorem strong_needs_ts {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (h : ClosedPair (ten L T) Strong Strong Strong) : TS T := by
  intro a b u v p q
  have k := LS_nodiv (strong_needs_ls t l h)
  have m : L 1 1 < ⊤ := lt_top_iff_ne_top.mpr fun z =>
    (k 1 1 z).elim ENNReal.one_ne_top ENNReal.one_ne_top
  obtain ⟨w,i,j⟩ := exists_between m
  obtain ⟨r,e,d⟩ := exists_between i
  have bnd := (l.s.fst 1 1).trans i.le
  obtain ⟨F,f,x,z⟩ := strong_band p j.ne bnd
  obtain ⟨G,g,y,o⟩ := strong_band q j.ne bnd
  refine ((t.t.mono x.le y.le).trans (ten_term e)).trans_lt
    (((h _ _ f g).2 d).trans_le ((ten_bound j.ne).mpr fun c a' k' => ?_))
  exact t.t.mono ((F.mono ((l.s.fst _ _).trans k'.le)).trans z.le)
    ((G.mono ((l.s.snd _ _).trans k'.le)).trans o.le)

theorem strong_out {T : Op} {L : OpL} (t : Tri T) (c : Cont T) (s : Conorm L)
    (l : ContL L) (k : LS L) (m : TS T) : ClosedPair (ten L T) Strong Strong Strong := by
  intro F G f g
  have tv : TGood T := ⟨t,cont_left t.ct.mono c⟩
  have lv : LGood L := ⟨s,continuous_rc l s⟩
  refine ⟨all_closed tv lv c k _ _ f.1 g.1,fun x y p => ?_⟩
  let A := {a : ℝ≥0∞ × ℝ≥0∞ | L a.1 a.2 ≤ x}
  have ca : IsCompact A := (isClosed_le l (continuous_const (y:=x))).isCompact
  have ne : A.Nonempty := ⟨(0,0),(s.lo 0).le.trans bot_le⟩
  have co : Continuous (fun a : ℝ≥0∞ × ℝ≥0∞ => T (F a.1) (G a.2)) :=
    c.comp ((f.1.comp continuous_fst).prodMk (g.1.comp continuous_snd))
  obtain ⟨a,w,b⟩ := ca.exists_isMaxOn ne co.continuousOn
  obtain ⟨u,i,v,j,e⟩ := lift_lower lv (lt_of_le_of_lt w p)
  have r : ten L T F G x ≤ T (F a.1) (G a.2) :=
    (ten_bound (lt_top_of_lt p).ne).mpr fun u v h => b (show (u,v) ∈ A from h.le)
  exact (r.trans_lt (m _ _ _ _ (f.2 i) (g.2 j))).trans_le (ten_term e)

def claim_22 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → Conorm L → ContL L →
    (ClosedPair (ten L T) Strong Strong Strong ↔ LS L ∧ TS T) ∧
    (LS L ∧ TS T → SubSemi (ten L T) Strong)

theorem prove_claim_22 : claim_22 := by
  intro T L t c s l
  have tv : TGood T := ⟨t,cont_left t.ct.mono c⟩
  have lv : LGood L := ⟨s,continuous_rc l s⟩
  exact ⟨⟨fun h => ⟨strong_needs_ls tv lv h,strong_needs_ts tv lv h⟩,
    fun k => strong_out t c s l k.1 k.2⟩,
    fun k => ⟨ten_algebra tv lv,⟨_,basis_strong⟩,strong_out t c s l k.1 k.2⟩⟩

noncomputable def front {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) (x : X) := ⨆ y, ⨆ (_ : y < x), f y

noncomputable def rear {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) (x : X) := ⨅ y, ⨅ (_ : x < y), f y

def InfMap {X Y : Type} [CompleteLattice X] [CompleteLattice Y] (f : X → Y) :=
  ∀ (I : Type) (g : I → X), f (⨅ i, g i) = ⨅ i, f (g i)

theorem front_mono {X Y : Type} [LinearOrder X] [CompleteLinearOrder Y] (f : X → Y) :
    Monotone (front f) := fun _ _ l =>
  iSup_le fun y => iSup_le fun k => le_iSup₂_of_le y (k.trans_le l) le_rfl

theorem Pres.mon {X Y : Type} [CompleteLattice X] [CompleteLattice Y]
    {f : X → Y} (h : Pres f) : Monotone f := by
  intro x y l
  let g := fun i : Bool => if i then x else y
  have k : (⨆ i, g i) = y := by
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le false le_rfl)
    cases i
    · exact le_rfl
    exact l
  have m := h Bool g
  rw [k] at m
  rw [m];exact le_iSup_of_le true le_rfl

theorem front_fix {X Y : Type} [CompleteLinearOrder X] [DenselyOrdered X]
    [CompleteLinearOrder Y] {f : X → Y} (h : Pres f) : front f = f := by
  funext x
  have k : (⨆ y : Iio x, y.val) = x := by
    refine le_antisymm (iSup_le fun y => y.property.le)
      (le_of_forall_lt_imp_le_of_dense fun y l => ?_)
    exact le_iSup_of_le ⟨y,l⟩ le_rfl
  have q := h (Iio x) Subtype.val
  rw [k] at q
  exact le_antisymm (iSup_le fun _ => iSup_le fun l => h.mon l.le)
    (q.le.trans (iSup_le fun y => le_iSup₂_of_le y.val y.property le_rfl))

theorem front_pres {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y]
    (f : X → Y) : Pres (front f) := by
  intro I g
  refine le_antisymm (iSup_le fun y => iSup_le fun l => ?_)
    (iSup_le fun i => front_mono f (le_iSup g i))
  obtain ⟨i,h⟩ := lt_iSup_iff.mp l
  exact le_iSup_of_le i (le_iSup₂_of_le y h le_rfl)

theorem rear_pres {X Y : Type} [CompleteLinearOrder X] [CompleteLinearOrder Y] (f : X → Y) :
    InfMap (rear f) := front_pres (X:=Xᵒᵈ) (Y:=Yᵒᵈ) f

theorem rear_fix {X Y : Type} [CompleteLinearOrder X] [DenselyOrdered X] [CompleteLinearOrder Y]
    {f : X → Y} (h : InfMap f) : rear f = f := front_fix (X:=Xᵒᵈ) (Y:=Yᵒᵈ) h

def claim_23 : Prop := ∀ (X Y : Type) [CompleteLinearOrder X] [DenselyOrdered X]
    [CompleteLinearOrder Y] (f : X → Y), Monotone f →
      IsGreatest {g | Pres g ∧ g ≤ f} (front f) ∧ IsLeast {g | InfMap g ∧ f ≤ g} (rear f) ∧
      (f = front f ↔ Pres f) ∧ (f = rear f ↔ InfMap f)

theorem prove_claim_23 : claim_23 := by
  intro X Y _ _ _ f m
  refine ⟨⟨⟨front_pres f,fun x => iSup_le fun _ => iSup_le fun h => m h.le⟩,?_⟩,
    ⟨⟨rear_pres f,fun x => le_iInf fun _ => le_iInf fun h => m h.le⟩,?_⟩,
    ⟨fun h => h.symm ▸ front_pres f,fun h => (front_fix h).symm⟩,
    ⟨fun h => h.symm ▸ rear_pres f,fun h => (rear_fix h).symm⟩⟩
  · intro g h x
    rw [← front_fix h.1]
    exact iSup_mono fun i => iSup_mono fun _ => h.2 i
  intro g h x
  rw [← rear_fix h.1]
  exact iInf_mono fun i => iInf_mono fun _ => h.2 i

def claim_24 : Prop := ∀ (X Y : Type) [CompleteLinearOrder X] [DenselyOrdered X]
    [CompleteLinearOrder Y] (f g : X → Y),
      (front f ≤ g ↔ f ≤ rear g) ∧ (Pres f → front (rear f) = f) ∧
      (InfMap g → rear (front g) = g)

theorem prove_claim_24 : claim_24 := by
  intro X Y _ _ _ f g
  refine ⟨⟨fun h x => le_iInf fun y => le_iInf fun k => (le_iSup₂_of_le x k le_rfl).trans (h y),
    fun h x => iSup_le fun y => iSup_le fun k => (h y).trans (iInf₂_le_of_le x k le_rfl)⟩,?_,?_⟩
  · intro h
    funext x
    refine le_antisymm (iSup_le fun _ => iSup_le fun k => iInf₂_le_of_le x k le_rfl) ?_
    have w := congrFun (front_fix h) x
    exact w.ge.trans (iSup_mono fun a => iSup_mono fun _ =>
      le_iInf fun _ => le_iInf fun k => h.mon k.le)
  intro h
  funext x
  have m : Monotone g := fun _ _ l =>
    Pres.mon (X:=Xᵒᵈ) (Y:=Yᵒᵈ) (f:=g) h l
  have w := congrFun (rear_fix h) x
  refine le_antisymm (le_trans ?_ w.le)
    (le_iInf fun _ => le_iInf fun k => le_iSup₂_of_le x k le_rfl)
  exact iInf_mono fun a => iInf_mono fun _ => iSup_le fun _ => iSup_le fun l => m l.le

noncomputable def adjust (g : ℝ≥0∞ → U) (x : ℝ≥0∞) := if x = ⊤ then ⊤ else g x

theorem front_adjust (g : ℝ≥0∞ → U) : front (adjust g) = front g := by
  funext x
  exact iSup_congr fun y => iSup_congr fun k => ite_eq_right (k.trans_le le_top).ne

theorem adjust_good {g : ℝ≥0∞ → U} (h : Pres g) : DCond (adjust g) := by
  refine ddf_of_left ?_ (by simp [adjust]) fun x p => ?_
  · intro x y l
    by_cases k : y = ⊤
    · simp [adjust,k]
    rw [adjust,adjust,ite_eq_right k,ite_eq_right (ne_top_of_le_ne_top k l)]
    exact h.mon l
  change adjust g x = front (adjust g) x
  rw [front_adjust,front_fix h,adjust,ite_eq_right p]

def claim_25 : Prop :=
    (∀ F : Ddf, Pres (leftD F) ∧ adjust (leftD F) = F.val ∧
      (∀ x, x ≠ ⊤ → leftD F x = F x)) ∧
    ∀ g : ℝ≥0∞ → U, Pres g → DCond (adjust g) ∧ front (adjust g) = g

theorem prove_claim_25 : claim_25 := by
  refine ⟨fun F => ⟨front_pres F,funext fun x => ?_,fun _ h => F.left h⟩,
    fun g h => ⟨adjust_good h,(front_adjust g).trans (front_fix h)⟩⟩
  by_cases k : x = ⊤
  · rw [k,F.inf];simp [adjust]
  rw [adjust,ite_eq_right k,F.left k]

theorem leftD_le {F G : Ddf} : leftD F ≤ leftD G ↔ F ≤ G := by
  refine ⟨fun p x => ?_,fun p x => iSup_mono fun i => iSup_mono fun _ => p i⟩
  change F x ≤ G x
  by_cases h : x = ⊤
  · rw [h,F.inf,G.inf]
  rw [← F.left h,← G.left h];exact p x

theorem Q_le {F G : Ddf} : Q G ≤ Q F ↔ F ≤ G := by
  refine ⟨fun k x => ?_,Q_anti⟩
  change F x ≤ G x
  by_cases h : x = ⊤
  · rw [h,G.inf];exact le_top
  exact (adj_fin h).mpr (((adj_fin h).mp le_rfl).trans (k _))

def claim_26 : Prop := (∀ F G : Ddf, (F ≤ G ↔ leftD F ≤ leftD G) ∧ (leftD F ≤ leftD G ↔ Q G ≤ Q F)) ∧
    Function.Injective Q ∧ (∀ F : Ddf, InfMap (Q F))

theorem prove_claim_26 : claim_26 := by
  refine ⟨fun _ _ => ⟨leftD_le.symm,leftD_le.trans Q_le.symm⟩,
    fun _ _ h => le_antisymm (Q_le.mp h.ge) (Q_le.mp h.le),fun F I v => ?_⟩
  refine le_antisymm (le_iInf fun i => Q_mono F (iInf_le v i)) (adj.mp ?_)
  exact le_iInf fun i => adj.mpr (iInf_le _ i)

def claim_27 : Prop := ∀ (r : ℝ≥0∞) (a : U),
    (∀ x, leftD (eps r a) x = if r < x then a else ⊥) ∧
    (∀ b, Q (eps r a) b = if a ≤ b then ⊤ else r) ∧
    ((r = ⊤ ∨ a = ⊥) → eps r a = ⊥)

theorem prove_claim_27 : claim_27 := by
  intro r a
  refine ⟨fun x => ?_,fun b => ?_,fun h => ?_⟩
  · split
    · obtain ⟨y,p,q⟩ := exists_between ‹r < x›
      refine le_antisymm (iSup_le fun u => iSup_le fun k => ?_)
        (le_iSup₂_of_le y q (eps_high a (lt_top_of_lt q).ne p).ge)
      rw [eps_val _ _ (lt_top_of_lt k).ne];split <;> simp
    exact bot_unique (iSup_le fun _ => iSup_le fun k =>
      (eps_low _ (lt_top_of_lt k).ne (k.le.trans (le_of_not_gt ‹¬r < x›))).le)
  · split
    · exact Q_eps_le _ ‹a ≤ b›
    exact Q_eps_gt _ (lt_of_not_ge ‹¬ a ≤ b›)
  rcases h with rfl|rfl
  · exact eps_inf _
  exact eps_bot _

def claim_28 : Prop := eps 0 ⊤ = ⊤ ∧ eps ⊤ ⊥ = ⊥ ∧
    ∀ (I : Type) [Nonempty I] (v : I → Ddf) x, (⨆ i, v i) x = ⨆ i, v i x

theorem prove_claim_28 : claim_28 := by
  refine ⟨eps_top,eps_inf _,fun I _ v x => ?_⟩
  by_cases k : x = ⊤
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    rw [k,Ddf.inf]
    exact top_unique (le_iSup_of_le i (v i).inf.ge) |>.symm
  exact iSup_val _ k

def claim_29 : Prop := (∀ (F : Ddf) x, x ≠ ⊤ →
    F x = sInf {a | x ≤ Q F a} ∧ F x = sSup {a | Q F a < x}) ∧
    ∀ (I : Type) (v : I → Ddf), Q (⨆ i, v i) = ⨅ i, Q (v i)

theorem prove_claim_29 : claim_29 := by
  refine ⟨fun F x p => ⟨le_antisymm (le_sInf fun _ h => (adj_fin p).mpr h)
    (sInf_le ((adj_fin p).mp le_rfl)),le_antisymm
    (le_of_forall_lt_imp_le_of_dense fun a k => le_sSup ((Q_cut p).mpr k))
    (sSup_le fun _ h => (after_Q h).le)⟩,fun I v => funext fun a => ?_⟩
  rw [Q_iSup,iInf_apply]

abbrev OD := (ℝ≥0∞)ᵒᵈ

theorem eps_time {I : Type} (r : I → ℝ≥0∞) (a : U) :
    eps (⨅ i, r i) a = ⨆ i, eps (r i) a := by
  refine le_antisymm (eps_le.mpr fun x k => ?_)
    (iSup_le fun i => eps_le.mpr fun x h => eps_le.mp le_rfl x
      ((iInf_le _ i).trans_lt h))
  obtain ⟨i,h⟩ := iInf_lt_iff.mp k
  exact eps_le.mp (le_iSup (fun i => eps (r i) a) i) _ h

theorem eps_height {I : Type} (r : ℝ≥0∞) (g : I → U) :
    eps r (⨆ i, g i) = ⨆ i, eps r (g i) := by
  refine le_antisymm (eps_le.mpr fun x k => iSup_le fun i =>
    eps_le.mp (le_iSup (fun i => eps r (g i)) i) x k) ?_
  exact iSup_le fun i => eps_le.mpr fun x k =>
    (le_iSup _ i).trans (eps_le.mp le_rfl x k)

def claim_30 : Prop := @Bi OD U Ddf _ _ _ eps

theorem prove_claim_30 : claim_30 :=
  ⟨fun a _ r => eps_time r a,fun r _ f => eps_height r f⟩

theorem Pres.z {X Y : Type} [CompleteLattice X] [CompleteLattice Y] {f : X → Y}
    (h : Pres f) : f ⊥ = ⊥ := by simpa using h Empty (fun _ => ⊥)

noncomputable def extendM {X : Type} [CompleteLattice X] (M : OD → U → X) (F : Ddf) :=
  ⨆ r : ℝ≥0∞, M r (F r)

theorem extend_pres {X : Type} [CompleteLattice X] {M : OD → U → X} (m : Bi M) :
    Pres (extendM M) := by
  intro I f
  have z (r : ℝ≥0∞) : M r ((⨆ i, f i) r) = ⨆ i, M r (f i r) := by
    by_cases h : r = ⊤
    · have e (a : U) : M (⊤:ℝ≥0∞) a = ⊥ := (m.1 a).z
      simp [h,e]
    rw [iSup_val f h]
    exact m.2 r _ _
  unfold extendM
  simp only [z]
  exact iSup_comm

theorem extend_step {X : Type} [CompleteLattice X] {M : OD → U → X} (m : Bi M)
    (r : ℝ≥0∞) (a : U) : extendM M (eps r a) = M r a := by
  refine le_antisymm (iSup_le fun x => ?_) ?_
  · by_cases k : x = ⊤
    · subst x
      exact (show M (⊤:ℝ≥0∞) (eps r a ⊤) = ⊥ from (m.1 _).z).le.trans bot_le
    rcases le_or_gt x r with h|h
    · rw [eps_low _ k h];exact (m.2 x).z.le.trans bot_le
    rw [eps_high _ k h];exact (m.1 a).mon h.le
  have u : (⨅ y : Ioi r, y.val) = r := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y l => ?_)
      (le_iInf fun y => y.property.le)
    exact iInf_le_of_le ⟨y,l⟩ le_rfl
  have e := m.1 a (Ioi r) (fun y => OrderDual.toDual y.val)
  have v : (⨆ y : Ioi r, OrderDual.toDual y.val) = OrderDual.toDual r := by
    exact u
  rw [v] at e
  refine e.le.trans ?_
  exact iSup_le fun y => le_iSup_of_le y.val
    ((m.2 y.val).mon (eps_le.mp le_rfl y.val y.property))

def claim_31 : Prop := ∀ (X : Type) [CompleteLattice X] (M : OD → U → X), Bi M →
    Pres (extendM M) ∧ (∀ r a, extendM M (eps r a) = M r a) ∧
    ∀ W : Ddf → X, Pres W → (∀ r a, W (eps r a) = M r a) → W = extendM M

theorem prove_claim_31 : claim_31 := by
  intro X _ M h
  refine ⟨extend_pres h,extend_step h,fun W w k => funext fun F => ?_⟩
  conv_lhs => rw [repr_r F]
  exact (w _ _).trans (iSup_congr fun i => k _ _)

def claim_32 : Prop := ∀ L : OpL, Cl L → (∀ x y, L x y = L y x) →
    (∀ x y z, L (L x y) z = L x (L y z)) →
    (TwoSided L 0 ↔ Conorm L ∧ ContL L)

theorem prove_claim_32 : claim_32 := fun _ l h k =>
  ⟨fun e => ⟨⟨l.mono,e,h,k⟩,cl_cont l e⟩,fun q => q.1.iden⟩

def claim_33 : Prop := ∀ L : OpL, Conorm L → (CL L → LS L) ∧ (LS L ↔ LCS L ∧ NoDiv L)

theorem prove_claim_33 : claim_33 := fun _ s => ⟨CL_ls s,LS_iff⟩

def claim_34 : Prop := ∀ (L : OpL) (T : Op), LGood L → TGood T →
    Bi (ten L T) ∧ Tri (ten L T) ∧ (∀ r s a b, ten L T (eps r a) (eps s b) = eps (L r s) (T a b)) ∧
    (∀ F G, ten L T F G = ⨆ r, ⨆ s, ten L T (eps r (F r)) (eps s (G s)))

theorem prove_claim_34 : claim_34 := fun _ _ l t =>
  ⟨(ten_generates t l).1,ten_algebra t l,ten_step t l,
    fun _ _ => iSup_congr fun _ => iSup_congr fun _ => (ten_step t l _ _ _ _).symm⟩

def Low {X : Type} [CompleteLinearOrder X] (t : X → X → X) :=
  ∀ x y, ⊥ < x → ⊥ < y → t x y = ⨆ a, ⨆ (_ : a < x), ⨆ b, ⨆ (_ : b < y), t a b

theorem low_shrink {X : Type} [CompleteLinearOrder X] {t : X → X → X}
    (p : PreT t) (l : Low t) {x y z} (h : z < t x y) :
    ∃ a < x, ∃ b < y, z < t a b := by
  have k := bot_le.trans_lt h
  rw [l x y (k.trans_le (p.fst _ _)) (k.trans_le (p.snd _ _))] at h
  simpa only [lt_iSup_iff,exists_prop] using h

theorem low_bi {X : Type} [CompleteLinearOrder X] [DenselyOrdered X]
    {t : X → X → X} (p : PreT t) : Low t ↔ Bi t := by
  constructor
  · intro l
    have one (y : X) : Pres (fun x => t x y) := by
      intro I f
      refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun z h => ?_)
        (iSup_le fun i => p.mono (le_iSup f i) le_rfl)
      obtain ⟨a,r,b,k,w⟩ := low_shrink p l h
      obtain ⟨i,e⟩ := lt_iSup_iff.mp r
      exact le_iSup_of_le i (w.le.trans (p.mono e.le k.le))
    exact ⟨one,fun x I f => (p.comm _ _).trans
      ((one x I f).trans (iSup_congr fun i => p.comm _ _))⟩
  intro b x y _ _
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun l =>
    iSup_le fun _ => iSup_le fun k => p.mono l.le k.le)
  refine (congrFun (front_fix (b.1 y)) x).ge.trans (iSup_le fun a =>
    iSup_le fun l => le_iSup₂_of_le a l ?_)
  exact (congrFun (front_fix (b.2 a)) y).ge

theorem low_topol {X : Type} [CompleteLinearOrder X] [DenselyOrdered X]
    [TopologicalSpace X] [OrderTopology X] {t : X → X → X} (p : PreT t) :
    Low t ↔ ∀ z : X × X, ContinuousWithinAt (Function.uncurry t) (Iic z) z := by
  constructor
  · intro l z
    apply tendsto_order.mpr
    constructor
    · intro a h
      obtain ⟨u,b,v,c,e⟩ := low_shrink p l h
      have j := (continuous_fst.tendsto z).eventually (lt_mem_nhds b)
      have k := (continuous_snd.tendsto z).eventually (lt_mem_nhds c)
      filter_upwards [j.filter_mono nhdsWithin_le_nhds,k.filter_mono nhdsWithin_le_nhds]
        with w m n
      exact e.trans_le (p.mono m.le n.le)
    intro a h
    filter_upwards [self_mem_nhdsWithin] with w k
    exact (p.mono k.1 k.2).trans_lt h
  intro c x y a b
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,a⟩
  have : (𝓝[<] y).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,b⟩
  have : (𝓝[Iio x ×ˢ Iio y] (x,y)).NeBot := by rw [nhdsWithin_prod_eq];infer_instance
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun l =>
    iSup_le fun _ => iSup_le fun k => p.mono l.le k.le)
  have g := (c (x,y)).mono (show Iio x ×ˢ Iio y ⊆ Iic (x,y) from
    fun _ k => ⟨le_of_lt k.1,le_of_lt k.2⟩)
  apply le_of_tendsto g.tendsto
  filter_upwards [self_mem_nhdsWithin] with w h
  exact le_iSup₂_of_le w.1 (mem_Iio.mp h.1)
    (le_iSup₂_of_le w.2 (mem_Iio.mp h.2) le_rfl)

theorem dual_pre {L : OpL} (l : Conorm L) : PreT (X:=OD) L :=
  ⟨l.one,l.comm,fun a b => l.mono a b⟩

def claim_35 : Prop := (∀ T : Op, Tri T → (LeftC T ↔ Bi T)) ∧
  ∀ L : OpL, Conorm L → (RC L ↔ Bi (X:=OD) (Y:=OD) (Z:=OD) L)

theorem prove_claim_35 : claim_35 :=
  ⟨fun _ h => low_bi h.toPreT,fun _ l => low_bi (dual_pre l)⟩

def claim_36 : Prop :=
  (∀ T : Op, Tri T → (LeftC T ↔ ∀ p, ContinuousWithinAt (Function.uncurry T) (Iic p) p)) ∧
  ∀ L : OpL, Conorm L → (RC L ↔ ∀ p, ContinuousWithinAt (Function.uncurry L) (Ici p) p)

theorem prove_claim_36 : claim_36 :=
  ⟨fun _ h => low_topol h.toPreT,fun _ l => low_topol (dual_pre l)⟩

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

noncomputable def logL (T : Op) (x y : ℝ≥0∞) : ℝ≥0∞ := nLog (T (eInv x) (eInv y))

theorem log_cancel (T : Op) (x y : ℝ≥0∞) : eInv (logL T x y) = T (eInv x) (eInv y) :=
  exp_log_u _

theorem log_back (T : Op) (x y : U) : logL T (nLog x) (nLog y) = nLog (T x y) := by
  simp only [logL,exp_log_u]

theorem conorm_log {T : Op} (t : Tri T) : Conorm (logL T) := by
  refine ⟨fun _ _ _ _ h k => log_le.mpr (t.mono (eAnti h) (eAnti k)),
    fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
  · change logL T 0 x = x ∧ logL T x 0 = x
    simp only [logL,eZero,t.unit,t.one,log_exp_d,and_self]
  · rw [logL,logL,t.comm]
  · simp only [logL, exp_log_u, t.assoc]

theorem log_cont (T : Op) : ContL (logL T) ↔ Cont T := by
  constructor
  · intro h
    have k : Continuous (fun p : U × U => eInv (logL T (nLog p.1) (nLog p.2))) :=
      eCont.comp (h.comp ((logCont.comp continuous_fst).prodMk (logCont.comp continuous_snd)))
    simp only [log_back,exp_log_u] at k
    exact k
  exact fun h => logCont.comp (h.comp
    ((eCont.comp continuous_fst).prodMk (eCont.comp continuous_snd)))

theorem log_rc {T : Op} (t : Tri T) : RC (logL T) ↔ LeftC T := by
  rw [(prove_claim_36.2 _ (conorm_log t)), (prove_claim_36.1 _ t)]
  constructor
  · intro h p
    have m : MapsTo (fun u : U × U => (nLog u.1,nLog u.2)) (Iic p)
        (Ici (nLog p.1,nLog p.2)) := fun _ k => ⟨log_le.mpr k.1,log_le.mpr k.2⟩
    have v : ContinuousWithinAt (fun u : U × U => eInv (logL T (nLog u.1) (nLog u.2)))
        (Iic p) p :=
      eCont.continuousAt.comp_continuousWithinAt
        ((h _).comp (((logCont.comp continuous_fst).prodMk
          (logCont.comp continuous_snd)).continuousWithinAt) m)
    simp only [log_back,exp_log_u] at v
    exact v
  intro h p
  have m : MapsTo (fun u : ℝ≥0∞ × ℝ≥0∞ => (eInv u.1,eInv u.2)) (Ici p)
      (Iic (eInv p.1,eInv p.2)) := fun _ k => ⟨eAnti k.1,eAnti k.2⟩
  exact logCont.continuousAt.comp_continuousWithinAt
    ((h _).comp (((eCont.comp continuous_fst).prodMk
      (eCont.comp continuous_snd)).continuousWithinAt) m)

def CancelT (T : Op) := ∀ a b c, T a b = T a c → a = ⊥ ∨ b = c

def PosPair (T : Op) := ∀ x a y b, x < a → y < b → ⊥ < T x y → T x y < T a b

def NonzeroT (T : Op) := ∀ a b, ⊥ < a → ⊥ < b → ⊥ < T a b

theorem log_cl (T : Op) : CL (logL T) ↔ CancelT T := by
  constructor
  · intro h a b c k
    rcases h (nLog a) (nLog b) (nLog c) (by rw [log_back,log_back,k]) with l|l
    · left;simpa only [exp_log_u,eInf] using congrArg eInv l
    right;simpa only [exp_log_u] using congrArg eInv l
  intro h a b c k
  rcases h (eInv a) (eInv b) (eInv c) (by rw [← log_cancel T a b,← log_cancel T a c,k]) with l|l
  · left;simpa only [log_exp_d,logZero] using congrArg nLog l
  right;simpa only [log_exp_d] using congrArg nLog l

theorem log_nz (T : Op) : NoDiv (logL T) ↔ NonzeroT T := by
  constructor
  · intro h a b p q
    apply bot_lt_iff_ne_bot.mpr
    intro k
    exact (h _ _ (show logL T (nLog a) (nLog b) = ⊤ by rw [log_back,k,logZero])).elim
      (logFin p) (logFin q)
  intro h a b k
  by_cases p : a = ⊤
  · exact Or.inl p
  right
  exact by_contra fun q => logFin (h _ _ (ePos p) (ePos q)) k

theorem log_lcs (T : Op) : PosPair T ↔ LCS (logL T) := by
  constructor
  · intro h r s u v p q k
    have xp : ⊥ < T (eInv u) (eInv v) := (ePos k.ne).trans_eq (log_cancel T u v)
    exact log_lt.mpr (h _ _ _ _ (eStrict p) (eStrict q) xp)
  intro h x a y b p q k
  have f : logL T (nLog x) (nLog y) < ⊤ := by
    rw [log_back]
    exact lt_top_iff_ne_top.mpr (logFin k)
  have e := h _ _ _ _ (log_lt.mpr p) (log_lt.mpr q) f
  simpa only [log_back,log_lt] using e

def claim_37 : Prop := Tri (min : Op) ∧ Tri prodU ∧ Tri luka ∧
    Cont (min : Op) ∧ Cont prodU ∧ Cont luka

theorem prove_claim_37 : claim_37 :=
  ⟨min_tri,prod_tri,luka_tri,min_cont,prod_cont,luka_cont⟩

def claim_38 : Prop := (∀ x, eInv (nLog x) = x) ∧ (∀ y, nLog (eInv y) = y) ∧
  StrictAnti eInv ∧ (∀ T : Op, Tri T → Conorm (logL T) ∧ (RC (logL T) ↔ LeftC T) ∧
    (ContL (logL T) ↔ Cont T) ∧ (CL (logL T) ↔ CancelT T) ∧
    (NoDiv (logL T) ↔ NonzeroT T) ∧ (LCS (logL T) ↔ PosPair T))

theorem prove_claim_38 : claim_38 :=
  ⟨exp_log_u,log_exp_d,eStrict,fun T h =>
    ⟨conorm_log h,log_rc h,log_cont T,log_cl T,log_nz T,(log_lcs T).symm⟩⟩

theorem e_add (x y : ℝ≥0∞) : eInv (x+y) = prodU (eInv x) (eInv y) := by
  by_cases a : x = ⊤
  · rw [a,top_add,eInf,prod_tri.zero]
  by_cases b : y = ⊤
  · rw [b,add_top,eInf,prod_tri.zero']
  rw [eInv,ite_eq_right (ENNReal.add_ne_top.mpr ⟨a,b⟩),eInv,ite_eq_right a,eInv,ite_eq_right b]
  apply Subtype.ext
  change Real.exp (-(x+y).toReal) = Real.exp (-x.toReal) * Real.exp (-y.toReal)
  rw [ENNReal.toReal_add a b,neg_add,Real.exp_add]

def claim_39 : Prop := logL min = max ∧ logL prodU = sumL

theorem prove_claim_39 : claim_39 := by
  constructor
  · funext x y
    rw [logL,← eAnti.map_max,log_exp_d]
  funext x y
  rw [logL,← e_add,log_exp_d]
  rfl

theorem max_ls : LS max := by
  intro a b x y p q
  exact max_lt (p.trans_le (le_max_left _ _)) (q.trans_le (le_max_right _ _))

theorem max_noCL : ¬ CL max := by
  intro h
  exact (h 1 0 1 (by simp)).elim ENNReal.one_ne_top zero_ne_one

theorem luka_lcs : LCS (logL luka) := by
  apply (log_lcs _).mp
  intro x a y b p q k
  change x.val < a.val at p
  change y.val < b.val at q
  change (0:ℝ) < (luka x y).val at k
  change (luka x y).val < (luka a b).val
  rw [luka_val] at k
  rw [luka_val,luka_val,max_eq_right ((lt_max_iff.mp k).resolve_left (lt_irrefl _)).le]
  exact (show x.val + y.val - 1 < a.val + b.val - 1 by linarith).trans_le (le_max_right _ _)

theorem luka_div : ¬ NoDiv (logL luka) := by
  intro k
  have z := (log_nz _).mp k _ _ half_posU half_posU
  change (0:ℝ) < max 0 (1/2+1/2-1) at z
  norm_num at z

def claim_40 : Prop := Conorm (logL luka) ∧ LCS (logL luka) ∧ ¬ LS (logL luka) ∧
    ¬ NoDiv (logL luka) ∧ Conorm (logL min) ∧ LS (logL min) ∧ ¬ CL (logL min) ∧
    Conorm sumL ∧ CL sumL

theorem prove_claim_40 : claim_40 := by
  unfold claim_40
  rw [prove_claim_39.1]
  exact ⟨conorm_log luka_tri,luka_lcs,fun h => luka_div (LS_nodiv h),luka_div,
    max_conorm,max_ls,max_noCL,sum_s,sum_cancel⟩

noncomputable def mixVal (x y : ℝ) :=
  max (2 * min x (1/2) * min y (1/2)) (x + y - 1)

theorem mix_comm (x y : ℝ) : mixVal x y = mixVal y x := by
  unfold mixVal
  congr 1 <;> ring

theorem mix_low {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (p : x ≤ 1/2) (q : y ≤ 1/2) :
    mixVal x y = 2*x*y := by
  rw [mixVal,min_eq_left p,min_eq_left q,max_eq_left]
  exact (show x+y-1 ≤ 0 by linarith).trans (by positivity)

theorem mix_top {x y : ℝ} (p : 1/2 ≤ x) (q : 1/2 ≤ y) :
    mixVal x y = max (x+y-1) (1/2) := by
  rw [mixVal,min_eq_right p,min_eq_right q,max_comm]
  norm_num

theorem mix_cross {x y : ℝ} (p : x ≤ 1/2) (q : 1/2 ≤ y) (b : y ≤ 1) :
    mixVal x y = x := by
  rw [mixVal,min_eq_left p,min_eq_right q,max_eq_left] <;> linarith

theorem mix_mono {x y u v : ℝ} (ay : 0 ≤ y) (au : 0 ≤ u) (p : x ≤ u) (q : y ≤ v) :
    mixVal x y ≤ mixVal u v :=
  max_le_max (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_min p le_rfl) (by norm_num))
    (min_le_min q le_rfl) (le_min ay (by norm_num))
    (mul_nonneg (by norm_num) (le_min au (by norm_num))))
    (sub_le_sub_right (add_le_add p q) _)

theorem mix_id {x : ℝ} (_p : x ≤ 1) : mixVal x 1 = x := by
  rcases le_total x (1/2) with l|l
  · exact mix_cross l (by norm_num) le_rfl
  rw [mix_top l (by norm_num),add_sub_cancel_right,max_eq_left l]

theorem mix_bound {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (p : x ≤ 1) (q : y ≤ 1) :
    mixVal x y ∈ Icc (0:ℝ) 1 := by
  refine ⟨(mul_nonneg (mul_nonneg (by norm_num) (le_min a (by norm_num)))
    (le_min b (by norm_num))).trans (le_max_left _ _),?_⟩
  exact (mix_mono b a le_rfl q).trans ((mix_id p).le.trans p)

noncomputable def mix : Op := fun x y => ⟨mixVal x.val y.val,
  mix_bound x.property.1 y.property.1 x.property.2 y.property.2⟩

theorem mix_eq (x y : U) : (mix x y).val = mixVal x.val y.val := rfl

theorem mix_pre : PreT mix := by
  exact ⟨fun x => Subtype.ext (mix_id x.property.2),
    fun x y => Subtype.ext (mix_comm _ _), fun {x y u v} p q =>
      mix_mono y.property.1 u.property.1 p q⟩

theorem mix_cont : Cont mix := by
  unfold Cont Function.uncurry mix mixVal
  exact Continuous.subtype_mk (by fun_prop) _

theorem mix_left {x y : U} (p : x.val ≤ 1/2) : (mix x y).val ≤ 1/2 :=
  le_trans (show (mix x y).val ≤ x.val from mix_pre.fst _ _) p

theorem mix_right {x y : U} (p : y.val ≤ 1/2) : (mix x y).val ≤ 1/2 :=
  le_trans (show (mix x y).val ≤ y.val from mix_pre.snd _ _) p

theorem mix_upper {x y : U} (p : 1/2 ≤ x.val) (q : 1/2 ≤ y.val) : 1/2 ≤ (mix x y).val :=
  by rw [mix_eq,mix_top p q];exact le_max_right _ _

theorem mix_a {x y : U} (p : x.val ≤ 1/2) (q : y.val ≤ 1/2) :
    (mix x y).val = 2*x.val*y.val := mix_low x.property.1 y.property.1 p q

theorem mix_b {x y : U} (p : x.val ≤ 1/2) (q : 1/2 ≤ y.val) :
    mix x y = x := Subtype.ext (mix_cross p q y.property.2)

theorem mix_c {x y : U} (p : 1/2 ≤ x.val) (q : y.val ≤ 1/2) :
    mix x y = y := (mix_pre.comm _ _).trans (mix_b q p)

theorem mix_tri : Tri mix := by
  refine ⟨mix_pre,fun x y z => ?_⟩
  rcases le_total x.val (1/2) with a|a <;>
    rcases le_total y.val (1/2) with b|b <;>
      rcases le_total z.val (1/2) with c|c
  · apply Subtype.ext
    rw [mix_a (mix_left a) c, mix_a a (mix_left b),mix_a a b,mix_a b c]
    ring
  · rw [mix_b (mix_left a) c,mix_b b c]
  · rw [mix_b a b,mix_c b c]
  · rw [mix_b a b,mix_b a c,mix_b a (mix_upper b c)]
  · rw [mix_c a b,mix_c a (mix_left b)]
  · rw [mix_c a b,mix_b b c,mix_c a b]
  · rw [mix_c (mix_upper a b) c,mix_c b c,mix_c a c]
  apply Subtype.ext
  rw [mix_eq,mix_top (mix_upper a b) c,mix_eq x (mix y z),mix_top a (mix_upper b c),mix_eq,mix_eq,
    mix_top a b,mix_top b c]
  simp only [max_def]
  split_ifs <;> linarith [x.property.2,z.property.2]

theorem mix_nz : NonzeroT mix := by
  intro x y a b
  change (0:ℝ) < x.val at a
  change (0:ℝ) < y.val at b
  change (0:ℝ) < mixVal x.val y.val
  exact (mul_pos (mul_pos (by norm_num) (lt_min a (by norm_num)))
    (lt_min b (by norm_num))).trans_le (le_max_left _ _)

theorem mix_flat : ¬ PosPair mix := by
  intro h
  let q : U := ⟨3/5,by norm_num,by norm_num⟩
  have p : halfU < q := by change (1:ℝ)/2 < 3/5;norm_num
  have k := h _ _ _ _ p p (mix_nz _ _ half_posU half_posU)
  change mixVal (1/2) (1/2) < mixVal (3/5) (3/5) at k
  norm_num [mixVal] at k

def claim_41 : Prop :=
  (∀ x y : U, (mix x y).val =
    if x.val ≤ 1/2 ∧ y.val ≤ 1/2 then 2*x.val*y.val
    else if 1/2 ≤ x.val ∧ 1/2 ≤ y.val then max (x.val+y.val-1) (1/2)
    else min x.val y.val) ∧
  Tri mix ∧ Cont mix ∧ Conorm (logL mix) ∧ ContL (logL mix) ∧
    NoDiv (logL mix) ∧ ¬ LCS (logL mix)

theorem prove_claim_41 : claim_41 := by
  refine ⟨fun x y => ?_,mix_tri,mix_cont,conorm_log mix_tri,(log_cont _).mpr mix_cont,
    (log_nz _).mpr mix_nz,fun l => mix_flat ((log_lcs _).mpr l)⟩
  split
  · rename_i h;exact mix_a h.1 h.2
  split
  · rename_i h;exact mix_top h.1 h.2
  rcases le_total x.val (1/2) with a|a <;> rcases le_total y.val (1/2) with b|b
  · exact False.elim (by tauto)
  · rw [mix_b a b,min_eq_left (a.trans b)]
  · rw [mix_c a b,min_eq_right (b.trans a)]
  exact False.elim (by tauto)

structure Cell where
  n : ℕ
  p : ℝ
  pos : 0 < p
  bd : p ≤ 1

noncomputable def joinCell (a b : Cell) : Cell :=
  ⟨a.n+b.n,a.p*b.p,mul_pos a.pos b.pos,
    (mul_le_of_le_one_left b.pos.le a.bd).trans b.bd⟩

noncomputable def scl (m : ℕ) : ℝ := (1/2)^m

theorem scl_pos (m : ℕ) : 0 < scl m := by unfold scl;positivity

theorem scl_anti : Antitone scl :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem scl_le (m : ℕ) : scl m ≤ 1 := (scl_anti (Nat.zero_le m)).trans (by simp [scl])

theorem scl_succ (m : ℕ) : scl (m+1) = scl m * (1/2) := pow_succ _ _

theorem scl_inv (m : ℕ) : scl m * 2^m = 1 := by
  rw [scl,← mul_pow]; norm_num

noncomputable def place (a : Cell) : U :=
  ⟨scl a.n*((a.p+1)/2),
    mul_nonneg (scl_pos _).le (by linarith [a.pos]),
    (mul_le_of_le_one_right (scl_pos _).le (by linarith [a.bd])).trans (scl_le _)⟩

theorem place_val (a : Cell) : (place a).val = scl a.n*((a.p+1)/2) := rfl

theorem place_lo (a : Cell) : scl (a.n+1) < (place a).val := by
  rw [scl_succ,place_val]
  exact mul_lt_mul_of_pos_left (by linarith [a.pos]) (scl_pos _)

theorem place_hi (a : Cell) : (place a).val ≤ scl a.n := by
  rw [place_val]
  exact mul_le_of_le_one_right (scl_pos _).le (by linarith [a.bd])

theorem place_pos (a : Cell) : ⊥ < place a :=
  show (0:ℝ) < (place a).val from (scl_pos _).trans (place_lo a)

theorem place_sep {a b : Cell} (e : b.n < a.n) : place a < place b :=
  show (place a).val < (place b).val from
    ((place_hi a).trans (scl_anti e)).trans_lt (place_lo b)

theorem place_same {a b : Cell} (e : a.n = b.n) (f : a.p < b.p) : place a < place b := by
  change (place a).val < (place b).val
  rw [place_val,place_val,e]
  exact mul_lt_mul_of_pos_left (by linarith) (scl_pos _)

theorem eq_cell {a b : Cell} (e : a.n = b.n) (f : a.p = b.p) : a = b := by
  cases a;cases b;congr

theorem place_inj : Function.Injective place := by
  intro a b k
  rcases lt_trichotomy a.n b.n with l|l|l
  · exact False.elim ((place_sep l).ne' k)
  · rcases lt_trichotomy a.p b.p with p|p|p
    · exact False.elim ((place_same l p).ne k)
    · exact eq_cell l p
    exact False.elim ((place_same l.symm p).ne' k)
  exact False.elim ((place_sep l).ne k)

theorem represent_at {x : U} {m : ℕ} (p : scl (m+1) < x.val) (q : x.val ≤ scl m) :
    ∃ a : Cell, a.n = m ∧ x = place a := by
  rw [scl_succ] at p
  have d := scl_pos m
  let a : Cell := ⟨m,2*x.val/scl m-1, by
    rw [sub_pos,lt_div_iff₀ d];linarith, by
    rw [sub_le_iff_le_add,div_le_iff₀ d];linarith⟩
  refine ⟨a,rfl,Subtype.ext ?_⟩
  rw [place_val]
  change x.val = scl m * ((2*x.val/scl m-1+1)/2)
  field_simp
  ring

theorem represent {x : U} (h : ⊥ < x) : ∃ a : Cell, x = place a := by
  obtain ⟨m,p,q⟩ := exists_nat_pow_near_of_lt_one (show 0 < x.val from h)
    x.property.2 (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  obtain ⟨a,_,e⟩ := represent_at p q
  exact ⟨a,e⟩

noncomputable def pickCell (x : U) (h : ⊥ < x) := Classical.choose (represent h)

noncomputable def dyad : Op := fun x y =>
  if p : ⊥ < x then if q : ⊥ < y then place (joinCell (pickCell x p) (pickCell y q))
    else ⊥ else ⊥

theorem dyad_z (x : U) : dyad ⊥ x = ⊥ := by simp [dyad]

theorem dyad_z' (x : U) : dyad x ⊥ = ⊥ := by simp [dyad]

theorem pick_place (a : Cell) (h : ⊥ < place a) : pickCell _ h = a :=
  place_inj (Classical.choose_spec (represent h)).symm

theorem dyad_place (a b : Cell) :
    dyad (place a) (place b) = place (joinCell a b) := by
  rw [dyad,dite_eq_left (place_pos a),dite_eq_left (place_pos b),pick_place,pick_place]

noncomputable def unitCell : Cell := ⟨0,1,one_pos,le_rfl⟩

theorem place_one : place unitCell = ⊤ := by
  apply Subtype.ext
  change scl 0 * (((1:ℝ)+1)/2) = 1
  norm_num [scl]

theorem dyad_one (x : U) : dyad x ⊤ = x := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · rw [← h,dyad_z]
  obtain ⟨a,rfl⟩ := represent h
  rw [← place_one,dyad_place]
  exact congrArg place (eq_cell (Nat.add_zero _) (mul_one _))

theorem dyad_comm (x y : U) : dyad x y = dyad y x := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · rw [← h,dyad_z,dyad_z']
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with k|k
  · rw [← k,dyad_z,dyad_z']
  obtain ⟨a,rfl⟩ := represent h
  obtain ⟨b,rfl⟩ := represent k
  rw [dyad_place,dyad_place]
  exact congrArg place (eq_cell (Nat.add_comm _ _) (mul_comm _ _))

theorem dyad_assoc (x y z : U) : dyad (dyad x y) z = dyad x (dyad y z) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · rw [← h,dyad_z,dyad_z,dyad_z]
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with k|k
  · rw [← k,dyad_z,dyad_z',dyad_z]
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ z) with l|l
  · rw [← l,dyad_z',dyad_z',dyad_z']
  obtain ⟨a,rfl⟩ := represent h
  obtain ⟨b,rfl⟩ := represent k
  obtain ⟨c,rfl⟩ := represent l
  simp only [dyad_place]
  exact congrArg place (eq_cell (Nat.add_assoc _ _ _) (mul_assoc _ _ _))

theorem dyad_strict {x : U} (k : ⊥ < x) : StrictMono (dyad x) := by
  obtain ⟨a,rfl⟩ := represent k
  intro y z p
  obtain ⟨c,rfl⟩ := represent (bot_le.trans_lt p)
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with h|h
  · rw [← h,dyad_z',dyad_place];exact place_pos _
  obtain ⟨b,rfl⟩ := represent h
  rw [dyad_place,dyad_place]
  rcases lt_trichotomy b.n c.n with n|n|n
  · exact False.elim (p.not_ge (place_sep n).le)
  · have v : b.p < c.p := by
      rcases lt_trichotomy b.p c.p with i|i|i
      · exact i
      · exact False.elim (p.ne (congrArg place (eq_cell n i)))
      exact False.elim (p.not_ge (place_same n.symm i).le)
    exact place_same (congrArg (a.n + ·) n) (mul_lt_mul_of_pos_left v a.pos)
  exact place_sep (Nat.add_lt_add_left n a.n)

theorem dyad_mono (x : U) : Monotone (dyad x) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · intro a b _
    rw [← h,dyad_z,dyad_z]
  exact (dyad_strict h).monotone

theorem dyad_tri : Tri dyad := by
  refine ⟨⟨dyad_one,dyad_comm,?_⟩,dyad_assoc⟩
  intro x y a b p q
  exact (dyad_mono x q).trans (by rw [dyad_comm x,dyad_comm a];exact dyad_mono b p)

theorem dyad_cl : CancelT dyad := by
  intro x y z e
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · exact Or.inl h.symm
  exact Or.inr ((dyad_strict h).injective e)

theorem dyad_front (x : U) : front (dyad x) = dyad x := by
  funext y
  refine le_antisymm (iSup_le fun _ => iSup_le fun k => dyad_mono x k.le) ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · rw [← h,dyad_z];exact bot_le
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with k|k
  · rw [← k,dyad_z'];exact bot_le
  obtain ⟨a,rfl⟩ := represent h
  obtain ⟨b,rfl⟩ := represent k
  let f (p : ℝ) := scl (a.n+b.n) * ((a.p*p+1)/2)
  have c : Continuous f := by unfold f;fun_prop
  rw [dyad_place]
  change f b.p ≤ (front (dyad (place a)) (place b)).val
  apply le_of_tendsto (c.tendsto b.p |>.mono_left (nhdsWithin_le_nhds (s:=Iio b.p)))
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds b.pos).filter_mono nhdsWithin_le_nhds]
    with p hp u
  let d : Cell := ⟨b.n,p,u,le_trans (le_of_lt hp) b.bd⟩
  have q : place d < place b := place_same rfl hp
  change place (joinCell a d) ≤ front (dyad (place a)) (place b)
  rw [← dyad_place]
  exact le_iSup₂_of_le _ q le_rfl

theorem dyad_left : LeftC dyad := by
  apply (low_bi dyad_tri.toPreT).mpr
  have k (x : U) : Pres (dyad x) := (dyad_front x) ▸ front_pres (dyad x)
  refine ⟨fun y => ?_,k⟩
  have e : (fun x => dyad x y) = dyad y := funext fun x => dyad_comm _ _
  rw [e];exact k y

noncomputable def dQuarter : U := ⟨3/4,by norm_num,by norm_num⟩

theorem dyad_jump : dyad halfU dQuarter < halfU := by
  let a : Cell := ⟨1,1,by norm_num,le_rfl⟩
  let b : Cell := ⟨0,1/2,by norm_num,by norm_num⟩
  have h : halfU = place a := by
    apply Subtype.ext;norm_num [halfU,place_val,scl,a]
  have k : dQuarter = place b := by
    apply Subtype.ext;norm_num [dQuarter,place_val,scl,b]
  rw [h,k,dyad_place]
  exact place_same rfl (show (1:ℝ)*(1/2) < 1 by norm_num)

theorem dyad_big {x y : U} (p : halfU < x) (q : halfU < y) : halfU < dyad x y := by
  obtain ⟨a,h,rfl⟩ := represent_at (x:=x) (m:=0) (by
    simpa only [scl,Nat.zero_add,pow_one] using (show (1:ℝ)/2 < x.val from p))
    (by simpa only [scl,pow_zero] using x.property.2)
  obtain ⟨b,k,rfl⟩ := represent_at (x:=y) (m:=0) (by
    simpa only [scl,Nat.zero_add,pow_one] using (show (1:ℝ)/2 < y.val from q))
    (by simpa only [scl,pow_zero] using y.property.2)
  rw [dyad_place]
  change (1:ℝ)/2 < (place (joinCell a b)).val
  have e : (joinCell a b).n = 0 := by change a.n+b.n=0;rw [h,k]
  have w := place_lo (joinCell a b)
  rw [e] at w
  simpa only [scl,Nat.zero_add,pow_one] using w

theorem dyad_not_cont : ¬ Cont dyad := by
  intro c
  have e : halfU < dQuarter := by change (1:ℝ)/2 < 3/4;norm_num
  have h : dQuarter < ⊤ := by change (3:ℝ)/4 < 1;norm_num
  apply dyad_jump.not_ge
  rw [cont_right dyad_tri.ct.mono c _ _ (e.trans h) h]
  exact le_iInf fun _ => le_iInf fun p => le_iInf fun _ => le_iInf fun q =>
    (dyad_big p (e.trans q)).le

noncomputable def halfTransfer (x : ℝ) := 2*x-1

noncomputable def onHalf (p q : ℝ) := 2*(p*q)-(p+q)+1

def claim_42 : Prop := BijOn halfTransfer (Icc (1/2) 1) (Icc 0 1) ∧
  ∀ p ∈ Icc (1/2) (1:ℝ), ∀ q ∈ Icc (1/2) (1:ℝ), onHalf p q ∈ Icc (1/2) 1 ∧
    halfTransfer (onHalf p q) = halfTransfer p * halfTransfer q

theorem prove_claim_42 : claim_42 := by
  have m : MapsTo halfTransfer (Icc (1/2) 1) (Icc 0 1) := by
    rintro x ⟨a,b⟩
    unfold halfTransfer
    constructor <;> linarith
  refine ⟨⟨m,?_,?_⟩,?_⟩
  · intro a _ b _ e;unfold halfTransfer at e;linarith
  · rintro y ⟨a,b⟩
    refine ⟨(y+1)/2,⟨by linarith,by linarith⟩,?_⟩
    unfold halfTransfer;ring
  intro p a q b
  have k : halfTransfer (onHalf p q) = halfTransfer p * halfTransfer q := by
    unfold halfTransfer onHalf;ring
  have u := m a
  have v := m b
  have l := mul_nonneg u.1 v.1
  have r := (mul_le_of_le_one_left v.1 u.2).trans v.2
  rw [← k] at l r
  unfold halfTransfer at l r
  exact ⟨⟨by linarith,by linarith⟩,k⟩

theorem place_scale (a : Cell) : 2^a.n * (place a).val = (a.p+1)/2 := by
  rw [place_val,← mul_assoc,mul_comm ((2:ℝ)^a.n),scl_inv,one_mul]

theorem dyad_eq (a b : Cell) :
    (dyad (place a) (place b)).val =
      onHalf (2^a.n * (place a).val) (2^b.n * (place b).val) / 2^(a.n+b.n) := by
  rw [place_scale,place_scale,dyad_place,eq_div_iff (by positivity),mul_comm]
  rw [show a.n+b.n = (joinCell a b).n by rfl,place_scale]
  change (a.p*b.p+1)/2 = onHalf _ _
  unfold onHalf;ring

def claim_43 : Prop :=
  (∀ x : U, ⊥ < x → ∃ m : ℕ, x.val ∈ Ioc (1/2^(m+1)) (1/2^m)) ∧
  (∀ (m n : ℕ) (x y : U), x.val ∈ Ioc (1/2^(m+1)) (1/2^m) →
    y.val ∈ Ioc (1/2^(n+1)) (1/2^n) →
    (dyad x y).val = onHalf (2^m*x.val) (2^n*y.val) / 2^(m+n)) ∧
  Tri dyad ∧ LeftC dyad ∧ ¬ Cont dyad ∧ CancelT dyad ∧
  Conorm (logL dyad) ∧ RC (logL dyad) ∧ ¬ ContL (logL dyad) ∧ CL (logL dyad)

theorem prove_claim_43 : claim_43 := by
  have u (m : ℕ) : (1:ℝ)/2^m = scl m := by rw [scl,div_pow,one_pow]
  refine ⟨?_,?_,dyad_tri,dyad_left,dyad_not_cont,dyad_cl,conorm_log dyad_tri,
    (log_rc dyad_tri).mpr dyad_left,mt (log_cont _).mp dyad_not_cont,
    (log_cl _).mpr dyad_cl⟩
  · intro x p
    obtain ⟨a,rfl⟩ := represent p
    exact ⟨a.n,by rw [u,u];exact ⟨place_lo a,place_hi a⟩⟩
  intro m n x y a b
  rw [u,u] at a b
  obtain ⟨p,rfl,rfl⟩ := represent_at a.1 a.2
  obtain ⟨q,rfl,rfl⟩ := represent_at b.1 b.2
  exact dyad_eq p q

def claim_44 : Prop := ∃ (S : Op) (L : OpL), Tri S ∧ Cont S ∧ Cl L ∧ Conorm L ∧ ContL L ∧
  ∃ F G, ¬ DCond (tau L S F G)

theorem prove_claim_44 : claim_44 := by
  have t := conorm_log mix_tri
  have c := (log_cont _).mpr mix_cont
  have k : Cl (logL mix) :=
    ⟨fun x => ⟨(0,x),t.lo _⟩,t.mono,fun _ _ _ => c.continuousAt⟩
  refine ⟨min,logL mix,min_tri,min_cont,k,t,c,?_⟩
  by_contra! h
  apply mix_flat
  apply (log_lcs _).mpr
  apply (prove_claim_9 _ _ min_good ⟨t,continuous_rc c t⟩).2.mp
  intro F G
  rw [prove_claim_8 _ _ min_good t c]
  exact h F G

theorem left_at_inf (L : OpL) (T : Op) (F G : Ddf) :
    leftD (ten L T F G) ⊤ = strictSup L T F G ⊤ := by
  refine le_antisymm (iSup_le fun x => iSup_le fun k => (ten_bound k.ne).mpr
    fun r s p => le_iSup_of_le r (le_iSup₂_of_le s (p.trans k) le_rfl)) ?_
  refine iSup_le fun r => iSup_le fun s => iSup_le fun k => ?_
  obtain ⟨a,p,q⟩ := exists_between k
  exact le_iSup₂_of_le a q (ten_term p)

theorem ten_small {L : OpL} {T : Op} (t : TGood T) (l : LGood L) (F G : Ddf) :
    ten L T F G ≤ F ∧ ten L T F G ≤ G :=
  ⟨(ten_algebra t l).fst _ _,(ten_algebra t l).snd _ _⟩

theorem leftD_mono {F G : Ddf} (h : F ≤ G) (x : ℝ≥0∞) :
    leftD F x ≤ leftD G x :=
  iSup_le fun y => iSup_le fun p => le_iSup₂_of_le y p (h y)

def claim_45 : Prop := ∀ (L : OpL) (T : Op), LGood L → TGood T → ∀ F G,
  (¬ ND F ∨ ¬ ND G) → ten L T F G ⊤ = ⊤ ∧
    leftD (ten L T F G) ⊤ = strictSup L T F G ⊤ ∧ strictSup L T F G ⊤ < ⊤

theorem prove_claim_45 : claim_45 := by
  intro L T l t F G h
  refine ⟨Ddf.inf _,left_at_inf _ _ _ _,?_⟩
  rw [← left_at_inf]
  rcases h with h|h
  · exact (leftD_mono (ten_small t l F G).1 _).trans_lt (lt_top_iff_ne_top.mpr h)
  exact (leftD_mono (ten_small t l F G).2 _).trans_lt (lt_top_iff_ne_top.mpr h)

def claim_46 : Prop := ∀ (L : OpL) (T : Op), LGood L → TGood T → ∀ F G,
  (∀ x, ten (logL min) T F G x = T (F x) (G x)) ∧
  (∀ y, Q (ten L min F G) y = L (Q F y) (Q G y))

theorem prove_claim_46 : claim_46 := by
  intro L T l t F G
  rw [prove_claim_39.1]
  exact ⟨max_product t F G,min_dual l F G⟩

def claim_47 : Prop := (∀ F, Strong F → AllCont F) ∧ (∀ F, AllCont F → PosCont F) ∧
  (∀ F, PosCont F → ND F) ∧ (∃ F, AllCont F ∧ ¬ Strong F) ∧
  (∃ F, PosCont F ∧ ¬ AllCont F) ∧ (∃ F, ND F ∧ ¬ PosCont F) ∧ (∃ F, ¬ ND F)

theorem prove_claim_47 : claim_47 := by
  refine ⟨fun _ k => k.1,fun _ k => all_pos k,fun _ k => pos_nd k,
    ⟨baseD,base_cont,?_⟩,⟨⊤,pos_top,top_not_all⟩,
    ⟨eps 1 ⊤,eps_ND ENNReal.one_ne_top,eps_no_pos one_pos⟩,⟨eps ⊤ ⊤,?_⟩⟩
  · intro k
    have g := k.2 ENNReal.one_lt_top
    rw [base_val,clip_o,Ddf.inf] at g
    exact lt_irrefl _ g
  intro k
  have g := (ND_iff _).mp k _ bot_lt_top
  rw [Q_eps_gt _ bot_lt_top] at g
  exact lt_irrefl _ g

theorem strong_join {F G : Ddf} (f : Strong F) (g : Strong G) :
    ∃ H : Ddf, Strong H ∧ ∀ x, H x = max (F x) (G x) := by
  have c : Continuous (fun x => max (F x) (G x)) := f.1.max g.1
  have m : StrictMono (fun x => max (F x) (G x)) := by
    intro x y k
    exact max_lt ((f.2 k).trans_le (le_max_left _ _)) ((g.2 k).trans_le (le_max_right _ _))
  exact ⟨⟨_,m.monotone,by simp [F.zero,G.zero],by simp [F.inf,G.inf],
    fun _ _ _ => c.continuousWithinAt⟩,⟨c,m⟩,fun _ => rfl⟩

theorem strong_shape {r u s : ℝ≥0∞} (p : 0 < r) (q : u < s) :
    ∃ F : Ddf, Strong F ∧ luka (F u) (F u) < luka (F r) (F s) := by
  obtain ⟨G,g,a,_⟩ := strong_rising q half_posU (show (⊥:U) < ⊤ from bot_lt_top)
  have b : 0 < (G r).val := show ⊥ < G r from (G.zero.symm.trans_lt (g.2 p))
  let v : U := ⟨1-(G r).val,sub_nonneg.mpr (G r).property.2,by linarith⟩
  have k : v < ⊤ := show (1:ℝ)-(G r).val < 1 by linarith
  obtain ⟨H,h,d,e⟩ := strong_rising q half_posU k
  obtain ⟨F,f,w⟩ := strong_join g h
  have i : F u < halfU := by rw [w];exact max_lt a d
  have j : G r ≤ F r := by rw [w];exact le_max_left _ _
  have l : v < F s := by rw [w];exact e.trans_le (le_max_right _ _)
  refine ⟨F,f,?_⟩
  change (F u).val < 1/2 at i
  change (G r).val ≤ (F r).val at j
  change 1-(G r).val < (F s).val at l
  change (luka (F u) (F u)).val < (luka (F r) (F s)).val
  rw [luka_val,luka_val,max_eq_left (by linarith)]
  exact lt_max_iff.mpr (Or.inr (by linarith))

def claim_48 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
  ∀ r s : ℝ≥0∞, 0 < r → r < ⊤ → 0 < s → s < ⊤ → L r s = ⊤ →
  ∀ F : Ddf, ND F → StrictMono F → ∀ x < ⊤,
    ten L T F F x ≤ T (F (max r s)) (F (max r s))

theorem refute_claim_48 : ¬ claim_48 := by
  intro e
  let u := nLog halfU
  have a : 0 < u := by
    rw [← logOne]
    exact log_lt.mpr (by change (1:ℝ)/2 < 1;norm_num)
  have b : u < ⊤ := lt_top_iff_ne_top.mpr (logFin half_posU)
  have l : LGood (logL luka) :=
    ⟨conorm_log luka_tri,continuous_rc ((log_cont _).mpr luka_cont) (conorm_log luka_tri)⟩
  have t : TGood luka := ⟨luka_tri,cont_left luka_tri.ct.mono luka_cont⟩
  have d : logL luka u u = ⊤ := by
    rw [show u = nLog halfU from rfl,log_back]
    have z : luka halfU halfU = ⊥ := by
      apply Subtype.ext
      change max 0 ((1:ℝ)/2+1/2-1) = 0
      norm_num
    rw [z,logZero]
  obtain ⟨s,i,j⟩ := exists_between b
  obtain ⟨r,p,v,q,k⟩ := lift_lower l (show logL luka 0 s < ⊤ by rwa [l.s.lo])
  obtain ⟨x,h,m⟩ := exists_between k
  obtain ⟨F,f,w⟩ := strong_shape p (i.trans q)
  have z := e _ _ t l u u a b a b d F (pos_nd (all_pos f.1)) f.2 x m
  rw [max_self] at z
  exact w.not_ge ((ten_term h).trans z)

def claim_49 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
  ∀ r s : ℝ≥0∞, r < ⊤ → s < ⊤ → L r s = ⊤ →
  ∀ F : Ddf, StrictMono F →
    leftD (ten L T F F) ⊤ ≤ F (max r s) ∧ F (max r s) < ⊤

theorem prove_claim_49 : claim_49 := by
  intro T L t l r s a b d F f
  refine ⟨?_,(f (max_lt a b)).trans_eq F.inf⟩
  rw [left_at_inf]
  refine iSup_le fun p => iSup_le fun q => iSup_le fun h => ?_
  by_cases k : p ≤ r
  · exact (t.t.fst _ _).trans (F.mono (k.trans (le_max_left _ _)))
  have m : q ≤ s := le_of_not_gt fun j =>
    h.not_ge (d.ge.trans (l.s.mono (le_of_not_ge k) j.le))
  exact (t.t.snd _ _).trans (F.mono (m.trans (le_max_right _ _)))

def claim_50 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
  ∀ (a : U) (p : ⊥ < a), PosCont (testD p) ∧ AllCont baseD ∧
    (∀ x, 0 < x → x ≤ 1 → testD p x = a) ∧
    (∀ x, 1 < x → testD p x = clip (embedU a * x)) ∧
    (∀ x : U, baseD (embedU x) = x ∧ ten L T (testD p) baseD (embedU x) = T a x) ∧
    (∀ s x : ℝ≥0∞, s < x → ∃ r ∈ Ioo 0 x, s ≤ L r s ∧ L r s < x)

theorem prove_claim_50 : claim_50 := by
  intro T L t l a p
  refine ⟨test_pos p,base_cont,fun _ i j => test_flat p i j,fun x i => ?_,
    fun x => ⟨(base_val _).trans (clip_emb x),test_eval t l p x⟩,fun s x k => ?_⟩
  · rw [test_val p (one_pos.trans i),max_eq_right]
    exact (clip_emb a).ge.trans (clip_mono (le_mul_of_one_le_right bot_le i.le))
  obtain ⟨r,e,v,j,g⟩ := lift_lower l (show L 0 s < x by rwa [l.s.lo])
  have h := (l.s.mono le_rfl j.le).trans_lt g
  exact ⟨r,⟨e,(l.s.fst _ _).trans_lt h⟩,l.s.snd _ _,h⟩

def claim_51 : Prop := ∀ a : U, ∃ F : Ddf, PosCont F ∧
  (∀ x, 0 < x → x ≤ 1 → F x = a) ∧
  (∀ x, 1 < x → x < ⊤ → F x = clip (embedU a*x))

theorem refute_claim_51 : ¬ claim_51 := by
  intro h
  obtain ⟨F,c,i,j⟩ := h ⊥
  have k := pos_nd c
  apply (bot_ne_top : (⊥:U) ≠ ⊤)
  refine Eq.trans (b:=leftD F ⊤) (bot_unique (iSup_le fun x => iSup_le fun v => ?_)).symm k
  rcases eq_or_lt_of_le (show 0 ≤ x from bot_le) with e|e
  · rw [← e,F.zero]
  rcases le_or_gt x 1 with p|p
  · rw [i _ e p]
  rw [j _ p v,embed_zero,zero_mul,clip_z]

def claim_52 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
    (¬ LS L → ∃ F G : Ddf, AllCont F ∧ AllCont G ∧
      ∃ x : ℝ≥0∞, 0 < x ∧ ten L T F G = eps x ⊤ ∧ ¬ PosCont (ten L T F G))

theorem prove_claim_52 : claim_52 := by
  intro T L t l k
  unfold LS at k
  push Not at k
  obtain ⟨r,s,a,b,i,j,v⟩ := k
  have e := le_antisymm (l.s.mono i.le j.le) v
  have p : 0 < L r s := (bot_le.trans_lt i).trans_le ((l.s.fst _ b).trans v)
  obtain ⟨F,f,m,n⟩ := rising i
  obtain ⟨G,g,u,w⟩ := rising j
  have z := trapped t l e m n u w
  exact ⟨F,G,f,g,_,p,z,by rw [z];exact eps_no_pos p⟩

theorem exactK_le {T : Op} {L : OpL} {u v : U → ℝ≥0∞} {p q a}
    (k : T p q = a) : exactK L T u v a ≤ L (u p) (v q) :=
  iInf_le_of_le p (iInf₂_le_of_le q k le_rfl)

theorem eq_level_lower {T : Op} (t : Tri T) (c : Cont T) {p q z} (k : z ≤ T p q) :
    ∃ y ≤ q, T p y = z := by
  have v : Continuous (T p) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,⟨_,h⟩,e⟩ := intermediate_value_Icc (bot_le : ⊥ ≤ q) v.continuousOn
    (show z ∈ Icc (T p ⊥) (T p q) from ⟨by rw [t.zero'];exact bot_le,k⟩)
  exact ⟨a,h,e⟩

theorem k_bound {L : OpL} {T : Op} (t : Tri T) (c : Cont T) (s : Conorm L)
    {u v : U → ℝ≥0∞} (m : Monotone v) {p q z} (h : z ≤ T p q) :
    exactK L T u v z ≤ L (u p) (v q) := by
  obtain ⟨b,k,e⟩ := eq_level_lower t c h
  exact (exactK_le e).trans (s.mono le_rfl (m k))

theorem k_le_Q {L : OpL} {T : Op} (t : TGood T) (l : LGood L) (c : Cont T)
    (F G : Ddf) (a) : exactK L T (Q F) (Q G) a ≤ Q (ten L T F G) a := by
  rw [prove_claim_7 _ _ t l]
  exact qlevel_ge.mpr fun _ _ h => k_bound t.t c l.s (Q_mono G) h.le

theorem Q_le_k {L : OpL} {T : Op} (t : TGood T) (l : LGood L) (F G : Ddf)
    {a b} (p : a < b) : Q (ten L T F G) a ≤ exactK L T (Q F) (Q G) b :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun h => before_two t l (p.trans_eq h.symm)

theorem qlevel_rear (L : OpL) (T : Op) (u v : U → ℝ≥0∞) :
    qlevel L T u v = rear (exactK L T u v) := by
  funext a
  exact le_antisymm
    (le_iInf fun _ => le_iInf fun k => le_iInf fun _ => le_iInf fun _ =>
      le_iInf fun e => qlevel_term (k.trans_eq e.symm))
    (qlevel_ge.mpr fun p q k => iInf₂_le_of_le _ k (exactK_le rfl))

def claim_53 : Prop := ∀ (T : Op) (L : OpL), TGood T → Cont T → LGood L → ∀ F G,
    Monotone (exactK L T (Q F) (Q G)) ∧
    Q (ten L T F G) = rear (exactK L T (Q F) (Q G)) ∧
    (∀ a b, a < b → exactK L T (Q F) (Q G) a ≤ Q (ten L T F G) a ∧
      Q (ten L T F G) a ≤ exactK L T (Q F) (Q G) b)

theorem prove_claim_53 : claim_53 := by
  intro T L t c l F G
  exact ⟨fun _ _ h => le_iInf fun _ => le_iInf fun _ => le_iInf fun e =>
    k_bound t.t c l.s (Q_mono G) (h.trans_eq e.symm),
    (funext (prove_claim_7 _ _ t l F G)).trans (qlevel_rear _ _ _ _),
    fun a _ k => ⟨k_le_Q t l c F G a,Q_le_k t l F G k⟩⟩

theorem strict_interleave {f g : U → ℝ≥0∞} (p : ∀ a, f a ≤ g a)
    (q : ∀ a b, a < b → g a ≤ f b) {I : Set U} (h : OrdConnected I) :
    StrictMonoOn f I ↔ StrictMonoOn g I := by
  constructor
  · intro k a m b n e
    obtain ⟨u,i,j⟩ := exists_between e
    exact (q _ _ i).trans_lt ((k (h.out m n ⟨i.le,j.le⟩) n j).trans_le (p _))
  intro k a m b n e
  obtain ⟨u,i,j⟩ := exists_between e
  exact (p _).trans_lt ((k m (h.out m n ⟨i.le,j.le⟩) i).trans_le (q _ _ j))

def claim_54 : Prop := ∀ (T : Op) (L : OpL), TGood T → Cont T → LGood L → ∀ F G,
    ∀ I : Set U, OrdConnected I →
    (StrictMonoOn (exactK L T (Q F) (Q G)) I ↔ StrictMonoOn (Q (ten L T F G)) I)

theorem prove_claim_54 : claim_54 := fun _ _ t c l F G _ h =>
  strict_interleave (k_le_Q t l c F G) (fun _ _ k => Q_le_k t l F G k) h

theorem after_lim (F : Ddf) (x : ℝ≥0∞) : Tendsto F (𝓝[>] x) (𝓝 (afterD F x)) := by
  refine tendsto_order.mpr ⟨fun a p => ?_,fun b k => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y h
    exact p.trans_le (iInf₂_le y (mem_Ioi.mp h))
  obtain ⟨y,k⟩ := iInf_lt_iff.mp k
  obtain ⟨i,j⟩ := iInf_lt_iff.mp k
  filter_upwards [Ioo_mem_nhdsGT i] with z l
  exact (F.mono l.2.le).trans_lt j

theorem ten_diag {L : OpL} {T : Op} (t : TGood T) (l : LGood L)
    (F G : Ddf) (x) : ten L T F G x ≤ T (F x) (G x) := by
  by_cases h : x = ⊤
  · rw [h,F.inf,G.inf,t.t.one];exact le_top
  exact (ten_bound h).mpr fun r s k =>
    t.t.mono (F.mono ((l.s.fst _ _).trans k.le)) (G.mono ((l.s.snd _ _).trans k.le))

def claim_55 : Prop := ∀ (T : Op) (L : OpL), TGood T → Cont T → LGood L → ∀ F G,
    afterD (ten L T F G) 0 = T (afterD F 0) (afterD G 0)

theorem prove_claim_55 : claim_55 := by
  intro T L t c l F G
  have : (𝓝[>] (0:ℝ≥0∞)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,one_pos⟩
  refine le_antisymm (le_of_tendsto_of_tendsto (after_lim _ _)
    ((c.tendsto _).comp ((after_lim F 0).prodMk_nhds (after_lim G 0)))
    (Eventually.of_forall (ten_diag t l F G))) ?_
  have v (H : Ddf) : eps 0 (afterD H 0) ≤ H :=
    eps_le.mpr fun x k => iInf₂_le x k
  have m := ten_mono (L:=L) t.t (v F) (v G)
  rw [ten_step t l,l.s.lo] at m
  exact le_iInf fun x => le_iInf fun k => eps_le.mp m _ k

theorem q_above_after {F : Ddf} {a : U} (p : afterD F 0 < a) : 0 < Q F a := by
  obtain ⟨x,h⟩ := iInf_lt_iff.mp p
  obtain ⟨i,j⟩ := iInf_lt_iff.mp h
  have k : x ≠ ⊤ := by intro w;rw [w,F.inf] at j;exact not_top_lt j
  exact i.trans_le ((adj_fin k).mp j.le)

def claim_56 : Prop := ∀ (T : Op) (L : OpL), TGood T → Cont T → LGood L → LS L →
  ∀ F G, PosCont F → PosCont G →
   StrictMonoOn (exactK L T (Q F) (Q G)) (Ioo (afterD (ten L T F G) 0) ⊤) ∧
   StrictMonoOn (Q (ten L T F G)) (Ioo (afterD (ten L T F G) 0) ⊤)

theorem prove_claim_56 : claim_56 := by
  intro T L t c l s F G f g
  have k : StrictMonoOn (Q (ten L T F G)) (Ioo (afterD (ten L T F G) 0) ⊤) :=
    fun _ _ _ b h => (pos_qpos (pos_closed t l c s _ _ f g) _ _ h).resolve_right
      (q_above_after b.1).ne'
  exact ⟨(prove_claim_54 _ _ t c l _ _ _ ordConnected_Ioo).mpr k,k⟩

def claim_57 : Prop := ∀ (T : Op) (L : OpL), TGood T → Cont T → LGood L → CL L →
    ∀ F G, ND F → AllCont G →
    StrictMono (exactK L T (Q F) (Q G)) ∧ StrictMono (Q (ten L T F G))

theorem prove_claim_57 : claim_57 := by
  intro T L t c l s F G f g
  have k := all_strictQ (cancel_closed t l c s _ _ f g)
  exact ⟨strictMonoOn_univ.mp ((prove_claim_54 _ _ t c l F G univ ordConnected_univ).mpr
    (strictMonoOn_univ.mpr k)),k⟩

def claim_58 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → LGood L →
    ∀ u ∈ Nabla, ∀ v ∈ Nabla, ∀ y : U, ⊥ < y → ∀ n : ℕ, 0 < n →
      ∃ p q, T p q = y ∧ L (u p) (v q) < exactK L T u v y + 1/n

theorem refute_claim_58 : ¬ claim_58 := by
  intro h
  obtain ⟨p,q,i,k⟩ := h _ _ min_tri min_cont max_good _ ⟨baseD,rfl⟩ _ ⟨baseD,rfl⟩
    _ bot_lt_top 1 Nat.one_pos
  have w : p = ⊤ := top_unique (i.ge.trans (min_le_left _ _))
  rw [w,Q_top,max_eq_left le_top] at k
  exact not_top_lt k

def claim_59 : Prop := ∀ (T : Op) (L : OpL) (u v : U → ℝ≥0∞) (y : U),
    exactK L T u v y < ⊤ → ∀ n : ℕ, 0 < n →
    ∃ p q, T p q = y ∧ L (u p) (v q) < exactK L T u v y + 1/n

theorem prove_claim_59 : claim_59 := by
  intro T L u v y h n _
  have j := ENNReal.lt_add_right h.ne (show (1:ℝ≥0∞)/n ≠ 0 by simp)
  have k := iInf_lt_iff.mp j
  obtain ⟨p,k⟩ := k
  obtain ⟨q,k⟩ := iInf_lt_iff.mp k
  obtain ⟨a,b⟩ := iInf_lt_iff.mp k
  exact ⟨p,q,a,b⟩

def RisePos (F : Ddf) := ∀ x y, x < y → ⊥ < F x → F x < F y

def PureRise (F : Ddf) := StrictMono F

def ContInv (F : Ddf) := Continuous (Q F)

theorem inv_rise {F : Ddf} (h : ContInv F) : RisePos F := by
  intro x y k p
  obtain ⟨z,a,b⟩ := exists_between k
  have w : y ≤ Q F (F y) := le_of_not_gt fun j => (lt_irrefl _) (after_Q j)
  have u : z < Q F (F y) := b.trans_le w
  have i := p.trans_le (F.mono k.le)
  have : (𝓝[<] (F y)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,i⟩
  have d : ∀ᶠ v in 𝓝[<] (F y), v < F y := self_mem_nhdsWithin
  obtain ⟨v,r,s⟩ := (d.and
    (((h.tendsto _).eventually (lt_mem_nhds u)).filter_mono nhdsWithin_le_nhds)).exists
  exact (before_Q (a.trans s)).trans_lt r

theorem rise_inv {F : Ddf} (h : RisePos F) : ContInv F := by
  apply continuous_iff_continuousAt.mpr
  intro y
  refine tendsto_order.mpr ⟨fun x k => ?_,fun x k => ?_⟩
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with e|e
    · exact Eventually.of_forall fun a => k.trans_le (Q_mono F (e.ge.trans bot_le))
    obtain ⟨v,i,j⟩ := exists_between k
    obtain ⟨w,l,m⟩ := exists_between j
    have b : F v < y := by
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ F v) with q|q
      · exact q.symm.trans_lt e
      exact (h v w l q).trans_le (before_Q m)
    filter_upwards [lt_mem_nhds b] with a r
    exact i.trans_le ((adj_fin (lt_top_of_lt j).ne).mp r.le)
  obtain ⟨v,i,j⟩ := Q_right_pt k
  filter_upwards [gt_mem_nhds i] with a r
  exact (Q_mono F r.le).trans_lt j

def claim_60 : Prop := ∀ F, (ContInv F ↔ RisePos F) ∧
  (PureRise F ↔ ContInv F ∧ Q F ⊥ = 0)

theorem prove_claim_60 : claim_60 := by
  intro F
  refine ⟨⟨inv_rise,rise_inv⟩,fun h => ⟨rise_inv fun _ _ p _ => h p,?_⟩,?_⟩
  · apply bot_unique
    exact le_of_forall_gt_imp_ge_of_dense fun x k =>
      Q_le_of_lt (F.zero.symm.trans_lt (h k))
  rintro ⟨h,k⟩ x y p
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ F x) with e|e
  · exact e.symm.trans_lt (after_Q (k.trans_lt (bot_le.trans_lt p)))
  exact inv_rise h x y p e

theorem compact_below {L : OpL} {T : Op} (t : TGood T) (s : Conorm L) (c : ContL L)
    (F G : Ddf) {x y} (p : x < y) :
    ∃ a b, L a b < y ∧ ten L T F G x ≤ T (F a) (G b) := by
  have l : LGood L := ⟨s,continuous_rc c s⟩
  let A := {a : ℝ≥0∞ × ℝ≥0∞ | L a.1 a.2 ≤ x}
  have ca : IsCompact A := (isClosed_le c (continuous_const (y:=x))).isCompact
  let I := {a : ℝ≥0∞ × ℝ≥0∞ // L a.1 a.2 < y}
  let R : I → Set (ℝ≥0∞ × ℝ≥0∞) := fun a => Iio a.val.1 ×ˢ Iio a.val.2
  have sub : A ⊆ ⋃ i, R i := by
    intro a k
    obtain ⟨u,i,v,j,e⟩ := lift_lower l (lt_of_le_of_lt k p)
    exact mem_iUnion.mpr ⟨⟨(u,v),e⟩,i,j⟩
  obtain ⟨B,hB⟩ := ca.elim_finite_subcover R (fun _ => isOpen_Iio.prod isOpen_Iio) sub
  have w : (0,0) ∈ A := (s.lo 0).le.trans bot_le
  obtain ⟨d,e,_⟩ := mem_iUnion₂.mp (hB w)
  obtain ⟨r,_,f⟩ := B.exists_max_image (fun i => T (F i.val.1) (G i.val.2)) ⟨d,e⟩
  refine ⟨_,_,r.property,(ten_bound (lt_top_of_lt p).ne).mpr fun u v k => ?_⟩
  obtain ⟨i,h,m⟩ := mem_iUnion₂.mp (hB (show (u,v) ∈ A from k.le))
  exact (t.t.mono (F.mono (mem_Iio.mp m.1).le) (G.mono (mem_Iio.mp m.2).le)).trans (f _ h)

theorem pure_closed {L : OpL} {T : Op} (t : TGood T) (s : Conorm L) (c : ContL L)
    (m : TS T) : ClosedPair (ten L T) PureRise PureRise PureRise := by
  intro F G f g x y p
  obtain ⟨a,b,k,h⟩ := compact_below t s c F G p
  obtain ⟨u,i,v,j,e⟩ := lift_lower (L:=L) ⟨s,continuous_rc c s⟩ k
  exact (h.trans_lt (m _ _ _ _ (f i) (g j))).trans_le (ten_term e)

theorem inverse_closed {L : OpL} {T : Op} (t : TGood T) (s : Conorm L) (c : ContL L)
    (m : PosPair T) : ClosedPair (ten L T) ContInv ContInv ContInv := by
  intro F G f g
  apply rise_inv
  intro x y p q
  obtain ⟨a,b,k,h⟩ := compact_below t s c F G p
  obtain ⟨u,i,v,j,e⟩ := lift_lower (L:=L) ⟨s,continuous_rc c s⟩ k
  have r := q.trans_le h
  have i' := inv_rise f _ _ i (r.trans_le (t.t.fst _ _))
  have j' := inv_rise g _ _ j (r.trans_le (t.t.snd _ _))
  exact (h.trans_lt (m _ _ _ _ i' j' r)).trans_le (ten_term e)

theorem band_any {a b : U} (p : a < b) {r w : ℝ≥0∞} (p0 : 0 < r) (k : w ≠ ⊤) (l : r ≤ w) :
    ∃ F : Ddf, Strong F ∧ a < F r ∧ F w < b := by
  obtain ⟨c,i,j⟩ := exists_between p
  obtain ⟨v0,ix,iy⟩ := exists_between p0
  obtain ⟨D,u0,hd,_⟩ := rising ix
  let V := lineD k zero_lt_one ENNReal.one_ne_top
  have h := line_all k zero_lt_one ENNReal.one_ne_top
  let v := fun x => max (min c (D x)) (V x)
  have t : Continuous v := (continuous_const.min u0).max h
  have m : Monotone v :=
    fun _ _ e => max_le_max (min_le_min le_rfl (D.mono e)) (V.mono e)
  let G : Ddf := ⟨v,m,by simp [v,D.zero,V.zero],by simp [v,V.inf],
    fun _ _ _ => t.continuousWithinAt⟩
  have val (x) (e : r ≤ x) (r : x ≤ w) : G x = c := by
    have z : V x = ⊥ := by change lineR _ _ _ = _;rw [lineR,tsub_eq_zero_of_le r,mul_zero,clip_z]
    have f : D x = ⊤ := top_unique
      (eps_le.mp hd _ (iy.trans_le e))
    change max (min c (D x)) (V x) = c
    simp [f,z]
  obtain ⟨d,u,bnd⟩ := choose_weight (lt_min
    (sub_pos.mpr (show a.val < c.val from i)) (sub_pos.mpr (show c.val < b.val from j)))
  have cc : AllCont G := t
  refine ⟨blend cc u,blend_good cc u,?_,?_⟩
  · have z := (blend_dist cc u r).1
    rw [val _ le_rfl l] at z
    change a.val < (blend cc u r).val
    linarith [(lt_min_iff.mp bnd).1]
  have z := (blend_dist cc u w).2
  rw [val _ l le_rfl] at z
  change (blend cc u w).val < b.val
  linarith [(lt_min_iff.mp bnd).2]

theorem band_test {T : Op} {L : OpL} (t : TGood T) (l : LGood L) {a b u v : U}
    (p : a < u) (q : b < v) :
    ∃ F G : Ddf, Strong F ∧ Strong G ∧ ∃ x y, x < y ∧
      T a b ≤ ten L T F G x ∧ ten L T F G y ≤ T u v := by
  obtain ⟨r,i,s,j,k⟩ := lift_lower l (show L 0 0 < ⊤ by rw [l.s.lo];exact bot_lt_top)
  obtain ⟨w,e,d⟩ := exists_between k
  obtain ⟨x,h,m⟩ := exists_between e
  obtain ⟨F,f,x1,x2⟩ := band_any p i d.ne ((l.s.fst _ _).trans e.le)
  obtain ⟨G,g,y1,y2⟩ := band_any q j d.ne ((l.s.snd _ _).trans e.le)
  refine ⟨F,G,f,g,x,w,m,(t.t.mono x1.le y1.le).trans (ten_term h),
    (ten_bound d.ne).mpr fun r' s' z => ?_⟩
  exact t.t.mono ((F.mono ((l.s.fst _ _).trans z.le)).trans x2.le)
    ((G.mono ((l.s.snd _ _).trans z.le)).trans y2.le)

theorem pure_needs_ts {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (h : ClosedPair (ten L T) PureRise PureRise PureRise) : TS T := by
  intro a b u v p q
  obtain ⟨F,G,f,g,x,y,k,w,z⟩ := band_test t l p q
  exact w.trans_lt ((h _ _ f.2 g.2 k).trans_le z)

theorem inverse_needs_pp {T : Op} {L : OpL} (t : TGood T) (l : LGood L)
    (h : ClosedPair (ten L T) ContInv ContInv ContInv) : PosPair T := by
  intro a u b v p q r
  obtain ⟨F,G,f,g,x,y,k,w,z⟩ := band_test t l p q
  have hi := h F G ((prove_claim_60 F).2.mp f.2).1 ((prove_claim_60 G).2.mp g.2).1
  exact w.trans_lt ((inv_rise hi x y k (r.trans_le w)).trans_le z)

def claim_61 : Prop := ∀ (T : Op) (L : OpL), TGood T → Conorm L → ContL L →
    (ClosedPair (ten L T) PureRise PureRise PureRise ↔ TS T) ∧
    (ClosedPair (ten L T) ContInv ContInv ContInv ↔ PosPair T)

theorem prove_claim_61 : claim_61 := by
  intro T L t s c
  have l : LGood L := ⟨s,continuous_rc c s⟩
  exact ⟨⟨pure_needs_ts t l,pure_closed t s c⟩,⟨inverse_needs_pp t l,inverse_closed t s c⟩⟩

def claim_62 : Prop := ∀ (T : Op) (L : OpL), Tri T → Cont T → Conorm L → ContL L →
    (ClosedPair (ten L T) ContInv ContInv ContInv ↔
      ClosedPair (ten L T) PureRise PureRise PureRise)

theorem refute_claim_62 : ¬ claim_62 := by
  intro h
  have t : TGood luka := ⟨luka_tri,cont_left luka_tri.ct.mono luka_cont⟩
  have k := h _ _ luka_tri luka_cont max_conorm max_cont
  have r := pure_needs_ts t max_good (k.mp
    (inverse_closed t max_conorm max_cont ((log_lcs _).mpr luka_lcs)))
  have z := r _ _ _ _ half_posU half_posU
  rw [luka_tri.zero] at z
  change (0:ℝ) < max 0 (1/2+1/2-1) at z
  norm_num at z

def IntroLS (L : OpL) := ∀ x y x' y', x < y → x' < y' → L x y < L x' y'

def claim_63 : Prop := (∀ L, ¬ IntroLS L) ∧ LS sumL ∧ LS max

theorem prove_claim_63 : claim_63 :=
  ⟨fun _ h => (lt_irrefl _) (h 0 1 0 1 one_pos one_pos),CL_ls sum_s sum_cancel,max_ls⟩

def claim_64 : Prop := ∀ T : Op, TGood T → TauExact sumL T ∧ Triangle sumL T

theorem prove_claim_64 : claim_64 := by
  intro T t
  have h := prove_claim_10 T sumL t sum_s sum_c
  have w := h.2.mpr (LS_iff.mp (CL_ls sum_s sum_cancel)).1
  exact ⟨w,h.1.mpr w⟩

theorem nd_above {F G : Ddf} (f : ND F) (h : F ≤ G) : ND G :=
  top_unique (f.ge.trans (leftD_mono h _))

def claim_65 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
  (∀ F G, AllCont (ten L T F G) → ND F ∧ ND G) ∧
  ∀ p < ⊤, ∀ G, (∀ x < ⊤, ten L T (eps 0 p) G x ≤ p) ∧
    leftD (ten L T (eps 0 p) G) ⊤ ≤ p ∧ ¬ ContinuousAt (ten L T (eps 0 p) G) ⊤

theorem prove_claim_65 : claim_65 := by
  intro T L t l
  constructor
  · intro F G a
    have k := pos_nd (all_pos a)
    exact ⟨nd_above k (ten_small t l F G).1,nd_above k (ten_small t l F G).2⟩
  intro p h G
  let H := ten L T (eps 0 p) G
  have v (x : ℝ≥0∞) (k : x < ⊤) : H x ≤ p := by
    refine ((ten_small t l (eps 0 p) G).1 x).trans ?_
    change eps 0 p x ≤ p
    rw [eps_val _ _ k.ne]
    split
    · exact le_rfl
    exact bot_le
  have e : leftD H ⊤ ≤ p := iSup_le fun _ => iSup_le fun j => v _ j
  refine ⟨v,e,?_⟩
  intro c
  have : (𝓝[<] (⊤:ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,bot_lt_top⟩
  apply h.not_ge
  rw [← H.inf]
  apply le_of_tendsto (c.mono_left (nhdsWithin_le_nhds (s:=Iio ⊤)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact v _ hx

def claim_66 : Prop := ∀ T : Op, Tri T → Cont T → ∀ F G : Ddf,
    AllCont F ∨ AllCont G → Continuous (tau sumL T F G)

theorem refute_claim_66 : ¬ claim_66 := by
  intro h
  have v := h _ min_tri min_cont (eps 0 ⊥) baseD (Or.inr base_cont)
  rw [(prove_claim_64 _ min_good).1] at v
  exact (prove_claim_65 _ _ min_good sum_good).2 _ bot_lt_top baseD |>.2.2
    (v.continuousAt)

def claim_67 : Prop :=
   (∀ F G : Ddf, F ≤ G → ten max min F G = F) ∧
   (∃ F G : Ddf, ND F ∧ ¬ AllCont F ∧ AllCont G ∧ F ≤ G ∧
     ten max min F G = F ∧ ¬ AllCont (ten max min F G)) ∧
   Conorm (max : OpL) ∧ ContL max ∧ LS max ∧ ¬ CL max ∧
     ¬ Ideal (ten max min) ND AllCont

theorem prove_claim_67 : claim_67 := by
  have d (F G : Ddf) (k : F ≤ G) : ten max min F G = F :=
    ddf_ext fun x => (max_product min_good F G x).trans (min_eq_left (k x))
  have n := eps_ND ENNReal.one_ne_top
  have v : ¬ AllCont (eps 1 ⊤) := fun h => eps_no_pos one_pos (all_pos h)
  have u : eps 1 ⊤ ≤ baseD :=
    eps_le.mpr fun x h => (show baseD 1 = ⊤ by rw [base_val,clip_o]).ge.trans (baseD.mono h.le)
  have e := d _ _ u
  have z : ¬ AllCont (ten max min (eps 1 ⊤) baseD) := by rwa [e]
  exact ⟨d,⟨_,_,n,v,base_cont,u,e,z⟩,max_conorm,max_cont,max_ls,max_noCL,
    fun i => z (i.2.2.2.1 _ _ n base_cont)⟩

def claim_68 : Prop := ∀ (T : Op) (L : OpL), TGood T → LGood L →
  (SubMon (ten L T) ND ↔ NoDiv L) ∧
  (SubMon (ten L T) PosCont ↔ Cont T ∧ LS L) ∧
  (Cont T → (SubSemi (ten L T) AllCont ↔ LS L)) ∧
  (Cont T → ContL L → (SubSemi (ten L T) Strong ↔ LS L ∧ TS T)) ∧
  (Ideal (ten L T) ND AllCont ↔ Cont T ∧ CL L)

theorem prove_claim_68 : claim_68 := by
  intro T L t l
  have a := prove_claim_11 T L t l
  have b := prove_claim_15 T L t l
  have d := prove_claim_18 T L t l
  refine ⟨⟨fun h => a.1.mp h.1.2.2,a.2⟩,⟨fun h => b.1.mp h.1.2.2,b.2⟩,fun c => ?_,
    fun c k => ?_,⟨fun h => d.1.mp h.2.2.2.1,d.2⟩⟩
  · have z := prove_claim_16 T L t.t c l
    exact ⟨fun h => z.1.mp h.2.2,fun h => (z.2 h).1⟩
  have z := prove_claim_22 T L t.t c l.s k
  exact ⟨fun h => z.1.mp h.2.2,z.2⟩

def Universal {A B X : Type} [CompleteLattice A] [CompleteLattice B] [CompleteLattice X]
    (m : A → B → X) := Bi m ∧
  ∀ (Y : Type) [CompleteLattice Y] (g : A → B → Y), Bi g →
    ∃! e : X → Y, Pres e ∧ ∀ a b, e (m a b) = g a b

theorem Pres.comp {X Y Z : Type} [CompleteLattice X] [CompleteLattice Y] [CompleteLattice Z]
    {f : Y → Z} {g : X → Y} (h : Pres f) (k : Pres g) : Pres (f ∘ g) := by
  intro I u
  rw [Function.comp_apply,k,h]
  rfl

theorem universal_id {A B X Y : Type} [CompleteLattice A] [CompleteLattice B]
    [CompleteLattice X] [CompleteLattice Y] {m : A → B → X} {n : A → B → Y}
    (h : Universal m) {f : X → Y} {g : Y → X}
    (p : Pres f ∧ ∀ a b, f (m a b) = n a b) (q : Pres g ∧ ∀ a b, g (n a b) = m a b) :
    Function.LeftInverse g f := by
  have u := h.2 X m h.1
  have e : g ∘ f = id := u.unique
    ⟨q.1.comp p.1,fun a b => by rw [Function.comp_apply,p.2,q.2]⟩
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact fun x => congrFun e x

def claim_69 : Prop :=
  (@Universal OD U Ddf _ _ _ eps) ∧
  ∀ (A B X Y : Type) [CompleteLattice A] [CompleteLattice B]
    [CompleteLattice X] [CompleteLattice Y] (m : A → B → X) (n : A → B → Y),
    Universal m → Universal n → ∃ e : X ≃o Y, ∀ a b, e (m a b) = n a b

theorem prove_claim_69 : claim_69 := by
  constructor
  · refine ⟨prove_claim_30,fun X _ M h => ?_⟩
    obtain ⟨a,b,c⟩ := prove_claim_31 X M h
    exact ⟨_,⟨a,b⟩,fun w k => c w k.1 k.2⟩
  intro A B X Y _ _ _ _ m n p q
  obtain ⟨f,h,_⟩ := p.2 Y n q.1
  obtain ⟨g,k,_⟩ := q.2 X m p.1
  have u := universal_id p h k
  have v := universal_id q k h
  refine ⟨⟨⟨f,g,u,v⟩,?_⟩,h.2⟩
  exact ⟨fun e => (u _).ge.trans ((k.1.mon e).trans (u _).le),fun e => h.1.mon e⟩

abbrev SupRep := {g : ℝ≥0∞ → U // Pres g}

abbrev InfRep := {g : ℝ≥0∞ → U // InfMap g}

noncomputable def dist_sup_iso : Ddf ≃o SupRep :=
  ⟨⟨fun F => ⟨leftD F,(prove_claim_25.1 F).1⟩,
    fun g => ⟨adjust g.val,(prove_claim_25.2 g.val g.property).1⟩,
    fun F => Subtype.ext (prove_claim_25.1 F).2.1,
    fun g => Subtype.ext (prove_claim_25.2 g.val g.property).2⟩,leftD_le⟩

noncomputable def sup_inf_iso : SupRep ≃o InfRep := by
  refine ⟨⟨fun g => ⟨rear g.val,rear_pres _⟩,fun g => ⟨front g.val,front_pres _⟩,
    fun g => Subtype.ext ((prove_claim_24 _ _ g.val g.val).2.1 g.property),
    fun g => Subtype.ext ((prove_claim_24 _ _ g.val g.val).2.2 g.property)⟩,?_⟩
  intro a b
  change rear a.val ≤ rear b.val ↔ a.val ≤ b.val
  rw [← (prove_claim_24 _ _ (rear a.val) b.val).1,
    (prove_claim_24 _ _ a.val a.val).2.1 a.property]

def claim_70 : Prop := Nonempty (Ddf ≃o SupRep) ∧ Nonempty (Ddf ≃o InfRep) ∧
   Nonempty (SupRep ≃o InfRep)

theorem prove_claim_70 : claim_70 :=
  ⟨⟨dist_sup_iso⟩,⟨dist_sup_iso.trans sup_inf_iso⟩,⟨sup_inf_iso⟩⟩

def claim_71 : Prop := ∀ (X Y : Type) [CompleteLinearOrder X] [CompleteLinearOrder Y] (f : X → Y),
    (Pres f → f ⊥ = ⊥) ∧ (InfMap f → f ⊤ = ⊤)

theorem prove_claim_71 : claim_71 :=
  fun X Y _ _ _ => ⟨Pres.z,Pres.z (X:=Xᵒᵈ) (Y:=Yᵒᵈ)⟩

def claim_72 : Prop := ∀ (T : Op) (L : OpL), Tri T → Conorm L → ∀ F G,
    tauC L T F G 0 = ⊥ ∧ tauC L T F G ⊤ = ⊤ ∧
    ∀ x, (⨆ z, ⨆ (_ : z < x), tauC L T F G z) = strictSup L T F G x

theorem prove_claim_72 : claim_72 := by
  intro T L t l F G
  refine ⟨bot_unique (tauC_bound.mpr fun r s k => ?_),top_unique ?_,fun x => ?_⟩
  · have v : r = 0 := bot_unique ((l.fst _ _).trans k)
    rw [v,F.zero,t.zero]
  · have h := tauC_term (L:=L) (T:=T) (F:=F) (G:=G) (r:=⊤) (s:=⊤) le_top
    rwa [F.inf,G.inf,t.one] at h
  refine le_antisymm (iSup_le fun z => iSup_le fun h => tauC_bound.mpr
    fun a b k => le_iSup_of_le a (le_iSup₂_of_le b (k.trans_lt h) le_rfl)) ?_
  exact iSup_le fun a => iSup_le fun b => iSup_le fun k =>
    le_iSup₂_of_le _ k (tauC_term le_rfl)

def claim_73 : Prop := ∀ (T : Op) (L : OpL), Tri T → Conorm L →
    ∀ r s u v : ℝ≥0∞, r < u → s < v → L r s = L u v → L u v < ⊤ →
    let D := tauC L T (eps r ⊤) (eps s ⊤)
    0 < L r s ∧ D (L r s) = ⊤ ∧ (∀ z < L r s, D z = ⊥) ∧ ¬ DCond D

theorem prove_claim_73 : claim_73 := by
  intro T L t l r s u v a b e k D
  have m := (l.fst u v).trans_lt k
  have n := (l.snd u v).trans_lt k
  have p : D (L r s) = ⊤ := by
    apply top_unique
    have z := tauC_term (T:=T) (F:=eps r ⊤) (G:=eps s ⊤) e.ge
    rwa [eps_high _ m.ne a,eps_high _ n.ne b,t.one] at z
  have h (z) (i : z < L r s) : D z = ⊥ := by
    refine bot_unique (tauC_bound.mpr fun x y g => ?_)
    have d := (g.trans_lt i).trans_eq e
    by_cases j : x ≤ r
    · exact (t.fst _ _).trans_eq (eps_low _ ((l.fst _ _).trans_lt (d.trans k)).ne j)
    have q : y ≤ s := le_of_not_gt fun w =>
      (g.trans_lt i).not_ge (l.mono (le_of_not_ge j) w.le)
    exact (t.snd _ _).trans_eq (eps_low _ ((l.snd _ _).trans_lt (d.trans k)).ne q)
  refine ⟨(bot_le.trans_lt a).trans_le ((l.fst _ _).trans e.ge),p,h,fun d => ?_⟩
  let K : Ddf := ⟨D,d⟩
  have z : K (L r s) = ⊥ := (K.left (e.trans_lt k).ne).symm.trans
    (bot_unique (iSup_le fun x => iSup_le fun i => (h x i).le))
  exact bot_ne_top (z.symm.trans p)

def claim_74 : Prop := ∀ T : Op, Tri T → Cont T → ∀ F G : Ddf,
    (AllCont F ∨ AllCont G) → (Continuous (tau sumL T F G) ↔ ND F ∧ ND G)

theorem prove_claim_74 : claim_74 := by
  intro T t c F G h
  have k : TGood T := ⟨t,cont_left t.ct.mono c⟩
  rw [(prove_claim_64 _ k).1]
  refine ⟨(prove_claim_65 _ _ k sum_good).1 F G,fun p => ?_⟩
  have z := cancel_closed k sum_good c sum_cancel
  rcases h with a|a
  · rw [ten_comm t sum_s]
    exact z _ _ p.2 a
  exact z _ _ p.1 a

end Audit.A5487
