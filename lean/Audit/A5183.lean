import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183

abbrev Pt := ↥unitInterval
abbrev Op (L : Type) := L → L → L
abbrev Bin := Op Pt

structure Laws {L : Type} [Preorder L] (U : Op L) : Prop where
  comm : ∀ x y, U x y = U y x
  assoc : ∀ x y z, U (U x y) z = U x (U y z)
  inc : ∀ x, Monotone (U x)

structure Two {L : Type} [Preorder L] (U : Op L) (e a f : L) : Prop extends Laws U where
  ea : e ≤ a
  af : a ≤ f
  lower : ∀ x, x ≤ a → U e x = x
  upper : ∀ x, a ≤ x → U f x = x

def Single {L : Type} [Preorder L] (U : Op L) (e : L) : Prop := Laws U ∧ ∀ x, U e x = x

def Moves {L : Type} (U : Op L) (T : L → L) : Prop :=
  ∀ x y, U (T x) y = U x (T y)

def migrative (U V : Bin) (t : Pt) : Prop := Moves U (V t)

def GlobalRow {L : Type} (U : Op L) (T : L → L) (k : L) : Prop :=
  ∀ x, U k x = T x

def SplitRows {L : Type} [Preorder L] (U : Op L) (T : L → L) (e a f : L) : Prop :=
  (∀ x, x ≤ a → T x = U (T e) x) ∧ ∀ x, a ≤ x → T x = U (T f) x

def LeftCompat {L : Type} [Preorder L] (U : Op L) (T : L → L) (a f : L) : Prop :=
  ∀ x, x ≤ a → U (T f) x = U a x

def RightCompat {L : Type} [Preorder L] (U : Op L) (T : L → L) (e a : L) : Prop :=
  ∀ x, a ≤ x → U (T e) x = U a x

variable {X : Type} [LinearOrder X] {U V : Op X} {e a f : X} {T : X → X}

theorem Laws.incL (h : Laws U) {x y : X} (u : x ≤ y) (z : X) : U x z ≤ U y z := by
  rw [h.comm x z, h.comm y z]
  exact h.inc _ u

theorem Laws.exchange (h : Laws U) (x y z : X) : U (U x y) z = U (U x z) y := by
  rw [h.assoc, h.assoc, h.comm y z]

theorem Laws.rotate (h : Laws U) (x y z : X) : U (U x y) z = U y (U x z) := by
  rw [h.comm x y, h.assoc]

theorem Two.lowR (h : Two U e a f) {x : X} (hx : x ≤ a) : U x e = x :=
  (h.comm _ _).trans (h.lower _ hx)

theorem Two.highR (h : Two U e a f) {x : X} (hx : a ≤ x) : U x f = x :=
  (h.comm _ _).trans (h.upper _ hx)

theorem Two.fixed (h : Two U e a f) {x : X} (hx : e ≤ x) (hy : x ≤ f) : U a x = a :=
  le_antisymm ((h.inc a hy).trans_eq (h.highR le_rfl))
    ((h.lowR le_rfl).symm.trans_le (h.inc a hx))

theorem Two.fixedR (h : Two U e a f) {x : X} (hx : e ≤ x) (hy : x ≤ f) : U x a = a :=
  (h.comm _ _).trans (h.fixed hx hy)

theorem Two.corners (h : Two U e a f) : U e f = a :=
  le_antisymm ((h.incL h.ea f).trans_eq (h.highR le_rfl))
    ((h.lower a le_rfl).symm.trans_le (h.inc e h.af))

theorem Two.boundF (h : Two U e a f) {x : X} (hx : x ≤ a) : U x f = U x a := by
  calc
    _ = U (U x e) f := by rw [h.lowR hx]
    _ = U x a := by rw [h.assoc, h.corners]

theorem Two.boundE (h : Two U e a f) {x : X} (hx : a ≤ x) : U e x = U a x := by
  calc
    _ = U e (U f x) := by rw [h.upper _ hx]
    _ = U a x := by rw [← h.assoc, h.corners]

theorem Two.flatF (h : Two U e a f) {x y : X} (hx : x ≤ a)
    (hy : a ≤ y) (hy' : y ≤ f) : U x y = U x a :=
  le_antisymm ((h.inc x hy').trans_eq (h.boundF hx)) (h.inc x hy)

theorem Two.flatE (h : Two U e a f) {x y : X} (hx : e ≤ x)
    (hx' : x ≤ a) (hy : a ≤ y) : U x y = U a y :=
  le_antisymm (h.incL hx' _) ((h.boundE hy).symm.trans_le (h.incL hx _))

theorem Two.cross (h : Two U e a f) {x y : X} (hx : x ≤ a) (hy : a ≤ y) :
    U x y < e ∨ U x y = a ∨ f < U x y := by
  have hz : U (U x y) a = U x y := by
    rw [h.exchange, ← h.boundF hx, h.assoc, h.upper _ hy]
  rcases lt_or_ge (U x y) e with k | k
  · exact .inl k
  rcases le_or_gt (U x y) f with v | v
  · exact .inr (.inl (hz.symm.trans (h.fixedR k v)))
  · exact .inr (.inr v)

theorem Two.leftRange (h : Two U e a f) {x y : X} (hx : x ≤ e)
    (hy : e ≤ y) (hy' : y ≤ f) : min x y ≤ U x y ∧ U x y ≤ a := by
  rw [min_eq_left (hx.trans hy)]
  exact ⟨(h.lowR (hx.trans h.ea)).symm.trans_le (h.inc _ hy),
    ((h.incL hx _).trans (h.inc _ hy')).trans_eq h.corners⟩

theorem Two.rightRange (h : Two U e a f) {x y : X} (hx : f ≤ x)
    (hy : e ≤ y) (hy' : y ≤ f) : a ≤ U x y ∧ U x y ≤ max x y := by
  rw [max_eq_left (hy'.trans hx), h.comm]
  exact ⟨h.corners.symm.trans_le ((h.incL hy _).trans (h.inc _ hx)),
    (h.incL hy' _).trans_eq (h.upper _ (h.af.trans hx))⟩

theorem lowerRow (h : Two U e a f) (m : Moves U T) {x : X} (hx : T x ≤ a) :
    T x = U x (T e) := (h.lowR hx).symm.trans (m x e)

theorem upperRow (h : Two U e a f) (m : Moves U T) {x : X} (hx : a ≤ T x) :
    T x = U x (T f) := (h.highR hx).symm.trans (m x f)

def claim_1 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g → migrative U V t →
    (∀ x, V t x ≤ a → V t x = U x (V t e)) ∧ (∀ x, a ≤ V t x → V t x = U x (V t f))

theorem prove_claim_1 : claim_1 :=
  fun _ _ _ _ _ _ _ _ _ h _ m ↦ ⟨fun _ ↦ lowerRow h m, fun _ ↦ upperRow h m⟩

def claim_2 : Prop :=
  ∀ (U : Bin) (e a f : Pt), Two U e a f →
    (∀ x y, x ≤ a → a ≤ y → y ≤ f → U x y = U x a) ∧
    (∀ x y, a ≤ x → x ≤ f → y ≤ a → U x y = U a y) ∧
    (∀ x y, a ≤ x → e ≤ y → y ≤ a → U x y = U x a) ∧
    (∀ x y, e ≤ x → x ≤ a → a ≤ y → U x y = U a y) ∧
    (∀ x y, (x ≤ e ∧ e ≤ y ∧ y ≤ f) ∨ (e ≤ x ∧ x ≤ f ∧ y ≤ e) →
      min x y ≤ U x y ∧ U x y ≤ a) ∧
    (∀ x y, (e ≤ x ∧ x ≤ f ∧ f ≤ y) ∨ (f ≤ x ∧ e ≤ y ∧ y ≤ f) →
      a ≤ U x y ∧ U x y ≤ max x y) ∧
    (∀ x y, (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) → U x y < e ∨ U x y = a ∨ f < U x y)

theorem prove_claim_2 : claim_2 := by
  intro U e a f h
  refine ⟨fun _ _ ↦ h.flatF, ?_, ?_, fun _ _ ↦ h.flatE, ?_, ?_, ?_⟩
  · intro x y hx hz hy
    rw [h.comm x y, h.flatF hy hx hz, h.comm y a]
  · intro x y hx hy hz
    rw [h.comm x y, h.flatE hy hz hx, h.comm a x]
  · rintro x y (⟨u,v,w⟩ | ⟨u,v,w⟩)
    · exact h.leftRange u v w
    · rw [min_comm, h.comm]
      exact h.leftRange w u v
  · rintro x y (⟨u,v,w⟩ | ⟨u,v,w⟩)
    · rw [max_comm, h.comm]
      exact h.rightRange w u v
    · exact h.rightRange u v w
  · rintro x y (⟨u,v⟩ | ⟨u,v⟩)
    · exact h.cross u v
    · rw [h.comm]
      exact h.cross v u

theorem move_of_row (h : Laws U) {p : X} (k : GlobalRow U T p) : Moves U T := by
  intro x y
  rw [← k x, ← k y, h.rotate p x y]

theorem globalAt (h : Single U e) : Moves U T ↔ GlobalRow U T (T e) := by
  refine ⟨?_, move_of_row h.1⟩
  intro m x
  exact (m e x).trans (h.2 _)

theorem moveHigh (h : Two U e a f) (ht : Monotone T) (u : a ≤ T e) :
    Moves U T ↔ GlobalRow U T (T f) := by
  refine ⟨?_, move_of_row h.toLaws⟩
  intro m x
  have idf : U e (T f) = T e := (m e f).symm.trans (h.highR u)
  rcases le_total a (T x) with k | k
  · exact (h.comm _ _).trans (upperRow h m k).symm
  rcases le_total x e with g | g
  · rw [h.comm (T f) x]
    exact (show U x (T f) = U x (T e) from by
      calc
        _ = U (U x e) (T f) := by rw [h.lowR (g.trans h.ea)]
        _ = U x (T e) := by rw [h.assoc,idf]).trans (lowerRow h m k).symm
  · exact (h.comm _ _).trans (upperRow h m (u.trans (ht g))).symm

theorem moveLow (h : Two U e a f) (ht : Monotone T) (u : T f ≤ a) :
    Moves U T ↔ GlobalRow U T (T e) := by
  refine ⟨?_, move_of_row h.toLaws⟩
  intro m x
  have ide : U (T e) f = T f := (m e f).trans (h.lower _ u)
  rcases le_total (T x) a with k | k
  · exact (h.comm _ _).trans (lowerRow h m k).symm
  rcases le_total f x with g | g
  · calc
      U (T e) x = U (T e) (U f x) := by rw [h.upper x (h.af.trans g)]
      _ = U (T f) x := by rw [← h.assoc,ide]
      _ = T x := (h.comm _ _).trans (upperRow h m k).symm
  · exact (h.comm _ _).trans (lowerRow h m ((ht g).trans u)).symm

theorem Two.crossFixed (h : Two U e a f) {x y : X} (hx : x ≤ a) (hy : a ≤ y) :
    U a (U x y) = U x y := by
  rw [h.comm, h.exchange, ← h.boundF hx, h.assoc, h.upper _ hy]

theorem splitSufficient (h : Two U e a f) (s : SplitRows U T e a f) : Moves U T := by
  have glue : U (T e) a = U (T f) a :=
    (s.1 a le_rfl).symm.trans (s.2 a le_rfl)
  have mixed (x y : X) (hx : x ≤ a) (hy : a ≤ y) : U (T x) y = U x (T y) := by
    rw [s.1 x hx, s.2 y hy, h.assoc, ← h.rotate (T f) x y, h.assoc]
    calc
      _ = U (U (T e) a) (U x y) := by rw [h.assoc,h.crossFixed hx hy]
      _ = U (T f) (U x y) := by rw [glue,h.assoc,h.crossFixed hx hy]
  intro x y
  rcases le_total x a with hx | hx <;> rcases le_total y a with hy | hy
  · rw [s.1 x hx,s.1 y hy,h.rotate]
  · exact mixed x y hx hy
  · rw [h.comm (T x) y, h.comm x (T y)]
    exact (mixed y x hy hx).symm
  · rw [s.2 x hx,s.2 y hy,h.rotate]

theorem lowCutBound (h : Two U e a f) (m : Moves U T) (k : e ≤ T e) (l : T e ≤ a) :
    a ≤ T a := by
  rcases le_or_gt (T a) a with z | z
  · exact ((lowerRow h m z).trans (h.fixed k (l.trans h.af))).ge
  · exact z.le

theorem highCutBound (h : Two U e a f) (m : Moves U T) (k : a ≤ T f) (l : T f ≤ f) :
    T a ≤ a := by
  rcases le_or_gt a (T a) with z | z
  · exact ((upperRow h m z).trans (h.fixed (h.ea.trans k) l)).le
  · exact z.le

theorem moveLink (h : Two U e a f) (m : Moves U T) (l : T e ≤ a) (r : a ≤ T f) :
    U (T e) f = a ∧ U e (T f) = a := by
  have u := (h.incL l f).trans_eq (h.highR le_rfl)
  have v := (h.lower a le_rfl).symm.trans_le (h.inc e r)
  exact ⟨le_antisymm u ((m e f).trans_ge v), le_antisymm ((m e f).symm.trans_le u) v⟩

theorem moveFix (h : Two U e a f) (m : Moves U T) (l : T e ≤ a) (r : a ≤ T f) :
    T a = a := by
  have lk := moveLink h m l r
  rcases le_total (T a) a with u | u
  · rw [lowerRow h m u, h.comm, ← h.boundF l, lk.1]
  · rw [upperRow h m u, ← h.boundE r, lk.2]

theorem moveSplit (h : Two U e a f) (ht : Monotone T) (m : Moves U T)
    (l : T e ≤ a) (r : a ≤ T f) : SplitRows U T e a f := by
  have k := moveFix h m l r
  constructor
  · intro x hx
    exact (lowerRow h m ((ht hx).trans_eq k)).trans (h.comm _ _)
  · intro x hx
    exact (upperRow h m (k.symm.trans_le (ht hx))).trans (h.comm _ _)

theorem moveLeft (h : Two U e a f) (m : Moves U T) (l : T e ≤ a) (r : a ≤ T f) :
    LeftCompat U T a f := by
  have k := (moveLink h m l r).2
  intro x hx
  calc
    U (T f) x = U (T f) (U e x) := by rw [h.lower _ hx]
    _ = U a x := by rw [← h.assoc, h.comm (T f) e, k]

theorem moveRight (h : Two U e a f) (m : Moves U T) (l : T e ≤ a) (r : a ≤ T f) :
    RightCompat U T e a := by
  have k := (moveLink h m l r).1
  intro x hx
  calc
    U (T e) x = U (T e) (U f x) := by rw [h.upper _ hx]
    _ = U a x := by rw [← h.assoc, k]

theorem midL (h : Two U e a f) (ht : Monotone T) (p : e ≤ T e) (q : T e ≤ a) :
    Moves U T ↔ SplitRows U T e a f ∧ LeftCompat U T a f := by
  refine ⟨?_, fun z ↦ splitSufficient h z.1⟩
  intro m
  have k := (lowCutBound h m p q).trans (ht h.af)
  exact ⟨moveSplit h ht m q k,moveLeft h m q k⟩

theorem midR (h : Two U e a f) (ht : Monotone T) (p : a ≤ T f) (q : T f ≤ f) :
    Moves U T ↔ SplitRows U T e a f ∧ RightCompat U T e a := by
  refine ⟨?_, fun z ↦ splitSufficient h z.1⟩
  intro m
  have k := (ht h.ea).trans (highCutBound h m p q)
  exact ⟨moveSplit h ht m k p,moveRight h m k p⟩

def switchAt (c x y : X) : X := if x ≤ c ∧ y ≤ c then min x y else max x y

theorem switchLaws (c : X) : Laws (switchAt c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [switchAt, and_comm, min_comm x y, max_comm x y]
  · intro x y z
    by_cases hx : x ≤ c <;> by_cases hy : y ≤ c <;> by_cases hz : z ≤ c
    · simp [switchAt, hx, hy, hz, min_assoc]
    · simp [switchAt, hx, hy, hz, max_eq_right (hy.trans (le_of_not_ge hz)),
        max_eq_right (hx.trans (le_of_not_ge hz)),
        max_eq_right ((min_le_left x y).trans (hx.trans (le_of_not_ge hz)))]
    · simp [switchAt, hx, hy, hz, max_eq_right (hx.trans (le_of_not_ge hy)),
        max_eq_left (hz.trans (le_of_not_ge hy))]
    · simp [switchAt, hx, hy, hz, max_assoc]
    · simp [switchAt, hx, hy, hz, max_eq_left (hy.trans (le_of_not_ge hx)),
        max_eq_left (hz.trans (le_of_not_ge hx)),
        max_eq_left ((min_le_left y z).trans (hy.trans (le_of_not_ge hx)))]
    · simp [switchAt, hx, hy, hz, max_assoc]
    · simp [switchAt, hx, hy, hz, max_assoc]
    · simp [switchAt, hx, hy, hz, max_assoc]
  · intro z x y h
    unfold switchAt
    split <;> split
    · exact min_le_min le_rfl h
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · rename_i h1 h2
      exact (h1 ⟨h2.1, h.trans h2.2⟩).elim
    · exact max_le_max le_rfl h

theorem switchId (c x : X) : switchAt c c x = x := by
  rcases le_or_gt x c with h | h
  · simp [switchAt, h]
  · simp [switchAt, h.not_ge, h.le]

theorem switchTwo [BoundedOrder X] (c : X) : Two (switchAt c) c ⊤ ⊤ := by
  refine ⟨switchLaws c, le_top, le_rfl, fun x _ ↦ switchId c x, ?_⟩
  intro x hx
  rw [top_le_iff.mp hx]
  simp [switchAt]

def coSwitch (c x y : X) : X :=
  OrderDual.ofDual (switchAt (OrderDual.toDual c) (OrderDual.toDual x) (OrderDual.toDual y))

theorem coSwitchTwo [BoundedOrder X] (c : X) : Two (coSwitch c) ⊥ ⊥ c := by
  have h := switchTwo (OrderDual.toDual c)
  have law : Laws (coSwitch c) := by
    refine ⟨fun x y ↦ h.comm _ _, fun x y z ↦ h.assoc _ _ _, ?_⟩
    intro x y z hyz
    exact h.inc (OrderDual.toDual x) (show OrderDual.toDual z ≤ OrderDual.toDual y from hyz)
  exact ⟨law,le_rfl,bot_le,fun x hx ↦ h.upper (OrderDual.toDual x) hx,
    fun x hx ↦ h.lower (OrderDual.toDual x) hx⟩

theorem coSwitchTop {x : X} [BoundedOrder X] (h : ⊥ < x) :
    coSwitch x ⊤ ⊥ = ⊥ ∧ coSwitch x ⊤ x = ⊤ := by
  have k : ¬ OrderDual.toDual (⊥ : X) ≤ OrderDual.toDual x := h.not_ge
  have t : OrderDual.toDual (⊤ : X) ≤ OrderDual.toDual x := le_top
  unfold coSwitch switchAt
  rw [ite_eq_right (fun h' ↦ k h'.2), max_eq_right (show OrderDual.toDual (⊤ : X) ≤
    OrderDual.toDual ⊥ from bot_le), ite_eq_left ⟨t,le_rfl⟩, min_eq_left t]
  exact ⟨rfl,rfl⟩

theorem switchBot {x : X} [BoundedOrder X] (h : x < ⊤) :
    switchAt x ⊥ ⊤ = ⊤ ∧ switchAt x ⊥ x = ⊥ := by simp [switchAt, h.not_ge]

def claim_3 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    (V t e ≤ e → V t f ≤ f) ∧ (f ≤ V t f → e ≤ V t e)

theorem failsLowImp :
    ∃ (U V : Bin) (e a f d b g t : Pt), Two U e a f ∧ Two V d b g ∧ V t e ≤ e ∧ f < V t f := by
  obtain ⟨c, lc, rc⟩ := exists_between (bot_lt_top : (⊥ : Pt) < ⊤)
  have h := coSwitchTwo c
  exact ⟨_,_,_,_,_,_,_,_,⊤,h,h,(coSwitchTop lc).1.le,rc.trans_eq (coSwitchTop lc).2.symm⟩

theorem failsHighImp :
    ∃ (U V : Bin) (e a f d b g t : Pt), Two U e a f ∧ Two V d b g ∧ f ≤ V t f ∧ V t e < e := by
  obtain ⟨c, lc, rc⟩ := exists_between (bot_lt_top : (⊥ : Pt) < ⊤)
  have h := switchTwo c
  exact ⟨_,_,_,_,_,_,_,_,⊥,h,h,(switchBot rc).1.ge,(switchBot rc).2.trans_lt lc⟩

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  obtain ⟨U,V,e,a,f,d,b,g,t,hu,hv,k,r⟩ := failsLowImp
  exact r.not_ge ((h U V e a f d b g t hu hv).1 k)

def claim_4 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g → migrative U V t →
    (V t e ∈ Set.Icc e a → a ≤ V t a) ∧ (V t f ∈ Set.Icc a f → V t a ≤ a)

theorem prove_claim_4 : claim_4 :=
  fun _ _ _ _ _ _ _ _ _ h _ m ↦ ⟨fun k ↦ lowCutBound h m k.1 k.2,
    fun k ↦ highCutBound h m k.1 k.2⟩

def claim_5 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    (a ≤ V t e → (migrative U V t ↔ GlobalRow U (V t) (V t f))) ∧
    (V t f ≤ a → (migrative U V t ↔ GlobalRow U (V t) (V t e)))

theorem prove_claim_5 : claim_5 :=
  fun _ _ _ _ _ _ _ _ t h k ↦ ⟨moveHigh h (k.inc t), moveLow h (k.inc t)⟩

def claim_6 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    (V t e ∈ Set.Icc e a →
      (migrative U V t ↔ SplitRows U (V t) e a f ∧ LeftCompat U (V t) a f)) ∧
    (V t f ∈ Set.Icc a f →
      (migrative U V t ↔ SplitRows U (V t) e a f ∧ RightCompat U (V t) e a))

theorem prove_claim_6 : claim_6 :=
  fun _ _ _ _ _ _ _ _ t h k ↦ ⟨fun p ↦ midL h (k.inc t) p.1 p.2,
    fun p ↦ midR h (k.inc t) p.1 p.2⟩

theorem middleRight (h : Two U e a f) (ht : Monotone T) (l : T e ≤ a) (r : a ≤ T f) :
    Moves U T ↔ SplitRows U T e a f ∧ RightCompat U T e a :=
  ⟨fun m ↦ ⟨moveSplit h ht m l r,moveRight h m l r⟩,fun k ↦ splitSufficient h k.1⟩

theorem middleLeft (h : Two U e a f) (ht : Monotone T) (l : T e ≤ a) (r : a ≤ T f) :
    Moves U T ↔ SplitRows U T e a f ∧ LeftCompat U T a f :=
  ⟨fun m ↦ ⟨moveSplit h ht m l r,moveLeft h m l r⟩,fun k ↦ splitSufficient h k.1⟩

def byLower (U V : Bin) (e a f t : Pt) : Prop :=
  (V t e ≤ e → V t f ≤ a → (migrative U V t ↔ GlobalRow U (V t) (V t e))) ∧
  (V t e ≤ e → a ≤ V t f →
    (migrative U V t ↔ SplitRows U (V t) e a f ∧ RightCompat U (V t) e a)) ∧
  (V t e ∈ Set.Icc e a →
    (migrative U V t ↔ SplitRows U (V t) e a f ∧ LeftCompat U (V t) a f)) ∧
  (a ≤ V t e → (migrative U V t ↔ GlobalRow U (V t) (V t f)))

def byUpper (U V : Bin) (e a f t : Pt) : Prop :=
  (V t f ≤ a → (migrative U V t ↔ GlobalRow U (V t) (V t e))) ∧
  (V t f ∈ Set.Icc a f →
    (migrative U V t ↔ SplitRows U (V t) e a f ∧ RightCompat U (V t) e a)) ∧
  (f ≤ V t f → V t e ≤ a →
    (migrative U V t ↔ SplitRows U (V t) e a f ∧ LeftCompat U (V t) a f)) ∧
  (f ≤ V t f → a ≤ V t e → (migrative U V t ↔ GlobalRow U (V t) (V t f)))

def claim_7 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g → byLower U V e a f t

theorem prove_claim_7 : claim_7 := by
  intro U V e a f d b g t h k
  exact ⟨fun _ ↦ moveLow h (k.inc t), fun u ↦ middleRight h (k.inc t) (u.trans h.ea),
    fun z ↦ midL h (k.inc t) z.1 z.2, moveHigh h (k.inc t)⟩

def claim_8 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g → byUpper U V e a f t

theorem prove_claim_8 : claim_8 := by
  intro U V e a f d b g t h k
  exact ⟨moveLow h (k.inc t), fun z ↦ midR h (k.inc t) z.1 z.2,
    fun p q ↦ middleLeft h (k.inc t) q (h.af.trans p), fun _ ↦ moveHigh h (k.inc t)⟩

def isNorm (U : Bin) : Prop := Single U ⊤
def isConorm (U : Bin) : Prop := Single U ⊥
def isNull (U : Bin) (a : Pt) : Prop := Two U ⊥ a ⊤
def isUniNull (U : Bin) (e a : Pt) : Prop := Two U e a ⊤
def isNullUni (U : Bin) (a f : Pt) : Prop := Two U ⊥ a f

theorem firstBottom [BoundedOrder X] (h : Two U ⊥ a f) (ht : Monotone T) (k : T ⊥ ≤ a) :
    Moves U T ↔ SplitRows U T ⊥ a f :=
  ⟨fun m ↦ ((midL h ht bot_le k).mp m).1, splitSufficient h⟩

theorem secondTop [BoundedOrder X] (h : Two U e a ⊤) (ht : Monotone T) (k : a ≤ T ⊤) :
    Moves U T ↔ SplitRows U T e a ⊤ :=
  ⟨fun m ↦ ((midR h ht k le_top).mp m).1, splitSufficient h⟩

theorem normBelow {W : Bin} (h : isNorm W) (t x : Pt) : W t x ≤ x :=
  (h.1.incL le_top x).trans_eq (h.2 x)

theorem conormAbove {W : Bin} (h : isConorm W) (t x : Pt) : x ≤ W t x :=
  (h.2 x).symm.trans_le (h.1.incL bot_le x)

def claim_9 : Prop :=
  ∀ (W T S U N F G : Bin) (e a f u n v k l w t : Pt),
    Two W e a f → isNorm T → isConorm S → Single U u → isNull N n →
    isUniNull F v k → isNullUni G l w →
    (migrative T W t ↔ GlobalRow T (W t) (W t ⊤)) ∧
    ((T t f ≤ a → (migrative W T t ↔ GlobalRow W (T t) (T t e))) ∧
     (a ≤ T t f → (migrative W T t ↔ SplitRows W (T t) e a f ∧ RightCompat W (T t) e a))) ∧
    (migrative S W t ↔ GlobalRow S (W t) (W t ⊥)) ∧
    ((S t e ≤ a → (migrative W S t ↔ SplitRows W (S t) e a f ∧ LeftCompat W (S t) a f)) ∧
     (a ≤ S t e → (migrative W S t ↔ GlobalRow W (S t) (S t f)))) ∧
    (migrative U W t ↔ GlobalRow U (W t) (W t u)) ∧
    ((W t ⊥ ≤ n → (migrative N W t ↔ SplitRows N (W t) ⊥ n ⊤)) ∧
     (n ≤ W t ⊥ → (migrative N W t ↔ GlobalRow N (W t) (W t ⊤)))) ∧
    ((W t ⊤ ≤ k → (migrative F W t ↔ GlobalRow F (W t) (W t v))) ∧
     (k ≤ W t ⊤ → (migrative F W t ↔ SplitRows F (W t) v k ⊤))) ∧
    ((W t ⊥ ≤ l → (migrative G W t ↔ SplitRows G (W t) ⊥ l w)) ∧
     (l ≤ W t ⊥ → (migrative G W t ↔ GlobalRow G (W t) (W t w))))

theorem prove_claim_9 : claim_9 := by
  intro W T S U N F G e a f u n v k l w t hw ht hs hu hn hF hG
  exact ⟨globalAt ht,
    ⟨moveLow hw (ht.1.inc t), middleRight hw (ht.1.inc t) ((normBelow ht t e).trans hw.ea)⟩,
    globalAt hs,
    ⟨fun p ↦ middleLeft hw (hs.1.inc t) p (hw.af.trans (conormAbove hs t f)),
      moveHigh hw (hs.1.inc t)⟩,
    globalAt hu,
    ⟨firstBottom hn (hw.inc t), moveHigh hn (hw.inc t)⟩,
    ⟨moveLow hF (hw.inc t), secondTop hF (hw.inc t)⟩,
    ⟨firstBottom hG (hw.inc t), moveHigh hG (hw.inc t)⟩⟩

def capped (e a x y : X) : X :=
  if x < a then (if y < a then switchAt e x y else a)
  else if y < a then a else min x y

def extendHigh (U : Op X) (f x y : X) : X :=
  if x ≤ f ∧ y ≤ f then U x y else max x y

def printed (e a f x y : X) : X :=
  if (x ≤ e ∧ y ≤ e) ∨ ((a ≤ x ∧ x ≤ f) ∧ a ≤ y ∧ y ≤ f) then min x y
  else if (x ≤ a ∧ a ≤ y ∧ y ≤ f) ∨ ((a ≤ x ∧ x ≤ f) ∧ y ≤ a) then a
  else max x y

theorem switchBelow {x y v : X} (e : X) (hx : x < v) (hy : y < v) : switchAt e x y < v := by
  unfold switchAt
  split
  · exact (min_le_left _ _).trans_lt hx
  · exact max_lt hx hy

theorem capLaws (e a : X) : Laws (capped e a) := by
  have low (x y : X) (h : x < a) (k : y < a) : capped e a x y = switchAt e x y := by
    simp [capped,h,k]
  have high (x y : X) (h : a ≤ x) (k : a ≤ y) : capped e a x y = min x y := by
    simp [capped,h.not_gt,k.not_gt]
  have mix (x y : X) (h : x < a) (k : a ≤ y) : capped e a x y = a := by
    simp [capped,h,k.not_gt]
  have rev (x y : X) (h : a ≤ x) (k : y < a) : capped e a x y = a := by
    simp [capped,h.not_gt,k]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rcases lt_or_ge x a with h | h <;> rcases lt_or_ge y a with k | k
    · rw [low _ _ h k, low _ _ k h, (switchLaws e).comm]
    · rw [mix _ _ h k, rev _ _ k h]
    · rw [rev _ _ h k, mix _ _ k h]
    · rw [high _ _ h k, high _ _ k h, min_comm]
  · intro x y z
    rcases lt_or_ge x a with h | h <;> rcases lt_or_ge y a with k | k <;>
      rcases lt_or_ge z a with p | p
    · rw [low _ _ h k, low _ _ k p, low _ _ (switchBelow e h k) p, low _ _ h (switchBelow e k p),
        (switchLaws e).assoc]
    · rw [low _ _ h k, mix _ _ k p, mix _ _ (switchBelow e h k) p, mix _ _ h le_rfl]
    · rw [mix _ _ h k, rev _ _ k p, rev _ _ le_rfl p, mix _ _ h le_rfl]
    · rw [mix _ _ h k, high _ _ k p, high _ _ le_rfl p, min_eq_left p, mix _ _ h (le_min k p)]
    · rw [rev _ _ h k, low _ _ k p, rev _ _ le_rfl p, rev _ _ h (switchBelow e k p)]
    · rw [rev _ _ h k, mix _ _ k p, high _ _ le_rfl p, high _ _ h le_rfl, min_eq_left p, min_eq_right h]
    · rw [high _ _ h k, rev _ _ k p, rev _ _ (le_min h k) p, high _ _ h le_rfl, min_eq_right h]
    · rw [high _ _ h k, high _ _ k p, high _ _ (le_min h k) p, high _ _ h (le_min k p), min_assoc]
  · intro z x y hxy
    rcases lt_or_ge x a with h | h <;> rcases lt_or_ge y a with k | k <;>
      rcases lt_or_ge z a with p | p
    · rw [low _ _ p h, low _ _ p k]; exact (switchLaws e).inc _ hxy
    · rw [rev _ _ p h, rev _ _ p k]
    · rw [low _ _ p h, mix _ _ p k]; exact (switchBelow e p h).le
    · rw [rev _ _ p h, high _ _ p k]; exact le_min p k
    · exact (k.not_ge (h.trans hxy)).elim
    · exact (k.not_ge (h.trans hxy)).elim
    · rw [mix _ _ p h, mix _ _ p k]
    · rw [high _ _ p h, high _ _ p k]; exact min_le_min le_rfl hxy

theorem extending (h : Laws U) (top : ∀ x y, x ≤ f → y ≤ f → U x y ≤ f) :
    Laws (extendHigh U f) := by
  have low (x y : X) (hx : x ≤ f) (hy : y ≤ f) : extendHigh U f x y = U x y := by
    simp [extendHigh,hx,hy]
  have high (x y : X) (hx : f < x) (hy : f < y) : extendHigh U f x y = max x y := by
    simp [extendHigh,hx.not_ge,hy.not_ge]
  have mix (x y : X) (hx : x ≤ f) (hy : f < y) : extendHigh U f x y = y := by
    simp [extendHigh,hy.not_ge,hx.trans hy.le]
  have rev (x y : X) (hx : f < x) (hy : y ≤ f) : extendHigh U f x y = x := by
    simp [extendHigh,hx.not_ge,hy.trans hx.le]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [extendHigh, and_comm, max_comm x y, h.comm x y]
  · intro x y z
    rcases le_or_gt x f with u | u <;> rcases le_or_gt y f with k | k <;>
      rcases le_or_gt z f with p | p
    · rw [low _ _ u k, low _ _ k p, low _ _ (top _ _ u k) p, low _ _ u (top _ _ k p), h.assoc]
    · rw [low _ _ u k, mix _ _ k p, mix _ _ (top _ _ u k) p, mix _ _ u p]
    · rw [mix _ _ u k, rev _ _ k p, mix _ _ u k]
    · rw [mix _ _ u k, high _ _ k p, mix _ _ u (lt_max_of_lt_left k)]
    · rw [rev _ _ u k, low _ _ k p, rev _ _ u p, rev _ _ u (top _ _ k p)]
    · rw [rev _ _ u k, mix _ _ k p]
    · rw [high _ _ u k, rev _ _ k p, rev _ _ (lt_max_of_lt_left u) p, high _ _ u k]
    · rw [high _ _ u k, high _ _ k p, high _ _ (lt_max_of_lt_left u) p,
        high _ _ u (lt_max_of_lt_left k), max_assoc]
  · intro z x y hxy
    rcases le_or_gt x f with u | u <;> rcases le_or_gt y f with k | k <;>
      rcases le_or_gt z f with p | p
    · rw [low _ _ p u, low _ _ p k]; exact h.inc _ hxy
    · rw [rev _ _ p u, rev _ _ p k]
    · rw [low _ _ p u, mix _ _ p k]; exact (top _ _ p u).trans k.le
    · rw [rev _ _ p u, high _ _ p k]; exact le_max_left _ _
    · exact (u.not_ge (hxy.trans k)).elim
    · exact (u.not_ge (hxy.trans k)).elim
    · rw [mix _ _ p u, mix _ _ p k]; exact hxy
    · rw [high _ _ p u, high _ _ p k]; exact max_le_max le_rfl hxy

theorem printedStrict (l : e < a) (r : a ≤ f) : Two (printed e a f) e a f := by
  have k : printed e a f = extendHigh (capped e a) f := by
    funext x y
    unfold printed extendHigh capped switchAt
    grind
  refine ⟨?_,l.le,r,?_,?_⟩
  · rw [k]
    apply extending (capLaws e a)
    intro x y hx hy
    unfold capped switchAt
    grind
  · intro x hx
    unfold printed
    grind
  · intro x hx
    unfold printed
    grind

theorem printedExact [BoundedOrder X] (l : e ≤ a) (r : a ≤ f) :
    Two (printed e a f) e a f ↔ e < a ∨ a = ⊥ ∨ a = f := by
  constructor
  · intro h
    rcases l.eq_or_lt with rfl | k
    · right
      rcases eq_or_lt_of_le (bot_le (a := e)) with k | k
      · exact .inl k.symm
      rcases r.eq_or_lt with q | q
      · exact .inr q
      have w := h.assoc ⊥ f e
      unfold printed at w
      grind
    · exact .inl k
  · rintro (k | rfl | rfl)
    · exact printedStrict k r
    · obtain rfl := le_bot_iff.mp l
      have g : printed (⊥ : X) ⊥ f = switchAt f := by
        funext x y
        unfold printed switchAt
        grind
      rw [g]
      refine ⟨switchLaws _,le_rfl,bot_le,?_,fun x _ ↦ switchId f x⟩
      intro x hx
      rw [le_bot_iff.mp hx]
      simp [switchAt]
    · rcases l.eq_or_lt with rfl | p
      · have g : printed e e e = switchAt e := by
          funext x y
          unfold printed switchAt
          grind
        rw [g]
        exact ⟨switchLaws e,le_rfl,le_rfl,fun _ _ ↦ switchId _ _,fun _ _ ↦ switchId _ _⟩
      · exact printedStrict p le_rfl

noncomputable def fifth : Pt := ⟨1/5, by constructor <;> norm_num⟩
noncomputable def threeT : Pt := ⟨3/10, by constructor <;> norm_num⟩
noncomputable def halfU : Pt := ⟨1/2, by constructor <;> norm_num⟩
noncomputable def threeF : Pt := ⟨3/5, by constructor <;> norm_num⟩
noncomputable def sevenT : Pt := ⟨7/10, by constructor <;> norm_num⟩
noncomputable def fourF : Pt := ⟨4/5, by constructor <;> norm_num⟩

theorem digits :
    ⊥ < fifth ∧ fifth < threeT ∧ threeT < halfU ∧ halfU < threeF ∧
    threeF < sevenT ∧ sevenT < fourF ∧ fourF < ⊤ := by
  change (0 : ℝ) < 1/5 ∧ (1 : ℝ)/5 < 3/10 ∧ (3 : ℝ)/10 < 1/2 ∧ (1 : ℝ)/2 < 3/5 ∧
    (3 : ℝ)/5 < 7/10 ∧ (7 : ℝ)/10 < 4/5 ∧ (4 : ℝ)/5 < 1
  norm_num

noncomputable def firstEx : Bin := printed fifth threeF fourF
noncomputable def secondEx : Bin := printed threeT halfU sevenT

theorem exLaws : Two firstEx fifth threeF fourF ∧ Two secondEx threeT halfU sevenT := by
  obtain ⟨_,u,v,w,x,y,_⟩ := digits
  exact ⟨printedStrict (u.trans (v.trans w)) (x.trans y).le, printedStrict v (w.trans x).le⟩

theorem lowSingle [BoundedOrder X] (h : Two U e ⊤ f) : Single U e :=
  ⟨h.toLaws,fun x ↦ h.lower x le_top⟩

theorem highSingle [BoundedOrder X] (h : Two U e ⊥ f) : Single U f :=
  ⟨h.toLaws,fun x ↦ h.upper x bot_le⟩

theorem atTop [BoundedOrder X] (h : Two U ⊤ a f) : Single U ⊤ := by
  obtain rfl := top_le_iff.mp h.ea
  exact lowSingle h

theorem atBot [BoundedOrder X] (h : Two U e a ⊥) : Single U ⊥ := by
  obtain rfl := le_bot_iff.mp h.af
  exact highSingle h

theorem bothSingle (hu : Single U e) (hv : Single V e) (t : X) :
    Moves U (V t) ↔ ∀ x, V t x = U t x := by
  rw [globalAt hu]
  unfold GlobalRow
  rw [hv.1.comm t e, hv.2 t]
  exact forall_congr' fun _ ↦ eq_comm

def claim_10 : Prop :=
  ∀ (U V : Bin) (f b g t : Pt), Two U ⊤ ⊤ f → Two V ⊤ b g →
    isNorm U ∧ isNorm V ∧ (migrative U V t ↔ ∀ x, V t x = U t x)

theorem prove_claim_10 : claim_10 := by
  intro U V f b g t h k
  exact ⟨atTop h,atTop k,bothSingle (atTop h) (atTop k) t⟩

def claim_11 : Prop :=
  ∀ (U V : Bin) (e d b t : Pt), Two U e ⊥ ⊥ → Two V d b ⊥ →
    isConorm U ∧ isConorm V ∧ (migrative U V t ↔ ∀ x, V t x = U t x)

theorem prove_claim_11 : claim_11 := by
  intro U V e d b t h k
  exact ⟨atBot h,atBot k,bothSingle (atBot h) (atBot k) t⟩

def claim_12 : Prop :=
  ∀ (U V : Bin) (e f b g t : Pt), Two U e ⊤ f → Two V ⊤ b g →
    Single U e ∧ isNorm V ∧ (migrative U V t ↔ GlobalRow U (V t) (V t e)) ∧
    (U ⊥ ⊤ = ⊥ → (∀ x, U ⊤ x = ⊤ ∨ U ⊤ x = x) → migrative U V t → t < ⊤ →
      t = V t ⊤ ∧ V t ⊤ = U (V t ⊤) e ∧ U (V t ⊤) e = U ⊤ (V t e) ∧ U ⊤ (V t e) = V t e)

theorem prove_claim_12 : claim_12 := by
  intro U V e f b g t h k
  have hu := lowSingle h
  have hv := atTop k
  refine ⟨hu,hv,globalAt hu,?_⟩
  intro _ q m ht
  have p := (k.comm t ⊤).trans (hv.2 t)
  have r := (h.comm (V t ⊤) e).trans (hu.2 _)
  refine ⟨p.symm,r.symm,m ⊤ e,?_⟩
  rcases q (V t e) with z | z
  · exact (ht.ne (p.symm.trans (r.symm.trans ((m ⊤ e).trans z)))).elim
  · exact z

def claim_13 : Prop :=
  ∀ (U V : Bin) (e f d b t : Pt), Two U e ⊥ f → Two V d b ⊥ →
    Single U f ∧ isConorm V ∧ (migrative U V t ↔ GlobalRow U (V t) (V t f))

theorem prove_claim_13 : claim_13 :=
  fun _ _ _ _ _ _ _ h k ↦ ⟨highSingle h,atBot k,globalAt (highSingle h)⟩

def claim_14 : Prop :=
  ∀ (U V : Bin) (e f d g t : Pt), Two U e ⊤ f → Two V d ⊤ g →
    Single U e ∧ Single V d ∧ V t ⊤ ≤ ⊤ ∧ (migrative U V t ↔ GlobalRow U (V t) (V t e))

theorem prove_claim_14 : claim_14 :=
  fun _ _ _ _ _ _ _ h k ↦ ⟨lowSingle h,lowSingle k,le_top,globalAt (lowSingle h)⟩

theorem nullAbsorb {W : Bin} {v : Pt} (h : isNull W v) (x : Pt) : W v x = v :=
  h.fixed bot_le le_top

theorem nullMixed {W : Bin} {v x y : Pt} (h : isNull W v) (l : x ≤ v) (r : v ≤ y) :
    W x y = v := (h.flatE bot_le l r).trans (nullAbsorb h y)

theorem nullLower {W : Bin} {v : Pt} (h : isNull W v) (x : Pt) : W x ⊥ = min x v := by
  rcases le_total x v with k | k
  · rw [h.lowR k, min_eq_left k]
  · rw [h.comm x ⊥, nullMixed h bot_le k, min_eq_right k]

theorem nullUpper {W : Bin} {v : Pt} (h : isNull W v) (x : Pt) : W x ⊤ = max x v := by
  rcases le_total x v with k | k
  · rw [nullMixed h k le_top, max_eq_right k]
  · rw [h.highR k, max_eq_left k]

theorem nullFix {W : Bin} {v : Pt} {A : Pt → Pt} (h : isNull W v) (m : Moves W A) :
    A v = v := by
  rcases le_total (A v) v with k | k
  · exact (lowerRow h m k).trans (nullAbsorb h _)
  · exact (upperRow h m k).trans (nullAbsorb h _)

def claim_15 : Prop :=
  ∀ (U V : Bin) (a b : Pt), Two U ⊥ a ⊤ → Two V ⊥ b ⊤ →
    isNull U a ∧ isNull V b ∧ (∀ x, U a x = a) ∧ (∀ x, V b x = b)

theorem prove_claim_15 : claim_15 := fun _ _ _ _ h k ↦ ⟨h,k,nullAbsorb h,nullAbsorb k⟩

def claim_16 : Prop :=
  ∀ (U V : Bin) (a t : Pt), isNull U a → isNull V a →
    (t ≤ a → V t ⊥ ≤ a ∧
      (∀ x, U (V t ⊤) x = U a x ∧ U a x = a ∧ a = U t x) ∧ U t ⊥ = t) ∧
    (a < t → V t ⊥ = a ∧ U t ⊤ = t)

theorem nullRestricted {U V : Bin} {a t : Pt} (h : isNull U a) (k : isNull V a) :
    (t ≤ a → V t ⊥ ≤ a ∧
      (∀ x, a ≤ x → U (V t ⊤) x = U a x ∧ U a x = a ∧ a = U t x) ∧ U t ⊥ = t) ∧
    (a < t → V t ⊥ = a ∧ U t ⊤ = t) := by
  constructor
  · intro ht
    refine ⟨(k.lowR ht).trans_le ht, ?_, h.lowR ht⟩
    intro x hx
    rw [nullMixed k ht le_top, nullAbsorb h, nullMixed h ht hx]
    exact ⟨rfl,rfl,rfl⟩
  · intro ht
    rw [nullLower k, min_eq_right ht.le, h.highR ht.le]
    exact ⟨rfl,rfl⟩

theorem minLaws : Laws (fun x y : X ↦ min x y) :=
  ⟨min_comm,min_assoc,fun _ _ _ h ↦ min_le_min le_rfl h⟩

theorem maxLaws : Laws (fun x y : X ↦ max x y) :=
  ⟨max_comm,max_assoc,fun _ _ _ h ↦ max_le_max le_rfl h⟩

theorem maxNull : isNull (fun x y ↦ max x y) ⊤ :=
  ⟨maxLaws, le_top,le_rfl,fun _ _ ↦ max_eq_right bot_le,fun _ hx ↦ max_eq_right hx⟩

theorem minNull : isNull (fun x y ↦ min x y) ⊥ :=
  ⟨minLaws,le_rfl,bot_le,fun _ hx ↦ min_eq_right hx,fun _ _ ↦ min_eq_right le_top⟩

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  have k := ((h _ _ _ ⊥ maxNull maxNull).1 bot_le).2.1 ⊥
  exact top_ne_bot (k.2.2.trans (max_self _))

def claim_17 : Prop :=
  ∀ (U V : Bin) (a b t : Pt), isNull U a → isNull V b → migrative U V t →
    (b < a → a ≤ t) ∧ (a < b → t ≤ a)

theorem prove_claim_17 : claim_17 := by
  intro U V a b t h k m
  have p := nullFix h m
  constructor
  · intro d
    have w := k.inc t (le_top (a := a))
    rw [p, nullUpper k] at w
    exact (le_max_iff.mp w).resolve_right d.not_ge
  · intro d
    have w := k.inc t (bot_le (a := a))
    rw [p, nullLower k] at w
    exact (min_le_iff.mp w).resolve_right d.not_ge

def claim_18 : Prop :=
  ∀ (U V : Bin) (a g t : Pt), Two U ⊥ a ⊤ → Two V ⊤ ⊤ g →
    isNull U a ∧ isNorm V ∧ V t ⊤ = t ∧ V t ⊥ = ⊥ ∧
    (t ≤ a → (migrative U V t ↔ ∀ x, V t x = U ⊥ x)) ∧
    (a < t → (∀ y, a ≤ y → U (V t ⊥) y = a ∧ a = U a y) ∧
      (migrative U V t ↔ (∀ x, x ≤ a → V t x = x) ∧ ∀ x, a ≤ x → V t x = U t x)) ∧
    (t = a → (migrative U V t ↔ ∀ x, V t x = min x a))

theorem prove_claim_18 : claim_18 := by
  intro U V a g t h k
  have r : isNorm V := atTop k
  have p := k.lowR (le_top (a := t))
  have q := le_bot_iff.mp (normBelow r t ⊥)
  have c : t ≤ a → (migrative U V t ↔ ∀ x, V t x = U ⊥ x) := by
    intro w
    have d := moveLow h (k.inc t) (p.trans_le w)
    rw [q] at d
    exact d.trans (forall_congr' fun _ ↦ eq_comm)
  refine ⟨h,r,p,q,c,?_,?_⟩
  · intro _
    refine ⟨fun y hy ↦ ⟨nullMixed h (q.trans_le bot_le) hy,(nullAbsorb h y).symm⟩,?_⟩
    have d := firstBottom h (k.inc t) (q.trans_le bot_le)
    unfold SplitRows at d
    rw [q,p] at d
    refine d.trans (and_congr_left' ?_)
    exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [h.lower x hx]
  · intro w
    refine (c w.le).trans (forall_congr' fun x ↦ ?_)
    rw [h.comm ⊥,nullLower h]

def claim_19 : Prop :=
  ∀ (U V : Bin) (a d b t : Pt), Two U ⊥ a ⊤ → Two V d b ⊥ →
    isNull U a ∧ isConorm V ∧ V t ⊥ = t ∧ V t ⊤ = ⊤ ∧
    (t < a → (∀ y, y ≤ a → U (V t ⊤) y = a ∧ a = U a y) ∧
      (migrative U V t ↔ (∀ x, x ≤ a → V t x = U t x) ∧ ∀ x, a ≤ x → V t x = x)) ∧
    (a ≤ t → (migrative U V t ↔ ∀ x, V t x = U ⊤ x)) ∧
    (t = a → (migrative U V t ↔ ∀ x, V t x = max x a))

theorem prove_claim_19 : claim_19 := by
  intro U V a d b t h k
  have r : isConorm V := atBot k
  have p := (k.comm t ⊥).trans (r.2 t)
  have q := top_le_iff.mp (conormAbove r t ⊤)
  have c : a ≤ t → (migrative U V t ↔ ∀ x, V t x = U ⊤ x) := by
    intro w
    have l := moveHigh h (k.inc t) (w.trans_eq p.symm)
    rw [q] at l
    exact l.trans (forall_congr' fun _ ↦ eq_comm)
  refine ⟨h,r,p,q,?_,c,?_⟩
  · intro _
    refine ⟨fun y hy ↦ ⟨(h.comm _ _).trans (nullMixed h hy (le_top.trans_eq q.symm)),
      (nullAbsorb h y).symm⟩,?_⟩
    have l := secondTop h (k.inc t) (le_top.trans_eq q.symm)
    unfold SplitRows at l
    rw [p,q] at l
    refine l.trans (and_congr_right' ?_)
    exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [h.upper x hx]
  · intro w
    refine (c w.ge).trans (forall_congr' fun x ↦ ?_)
    rw [h.comm ⊤,nullUpper h]

def upperChain (U V : Bin) (e a t x : Pt) : Prop :=
  U (V t e) x = U (V t e) a ∧ U (V t e) a = U (V t ⊤) a ∧
  U (V t ⊤) a = a ∧ a = U a x

def lowerChain (U V : Bin) (a f t x : Pt) : Prop :=
  U (V t f) x = U (V t f) a ∧ U (V t f) a = U (V t ⊥) a ∧
  U (V t ⊥) a = a ∧ a = U a x

def claim_20 : Prop :=
  ∀ (U V : Bin) (e a d b t : Pt), Two U e a ⊤ → Two V d b ⊤ →
    isUniNull U e a ∧ isUniNull V d b ∧ (a < V t ⊤ → ∀ x, a ≤ x → upperChain U V e a t x)

theorem pCross {x y : X} (l : e < a) (p : x ≤ a) (q : a ≤ y) (r : y ≤ f) :
    printed e a f x y = a := by unfold printed; grind

theorem pCrossR {x y : X} (l : e < a) (p : a ≤ x) (q : x ≤ f) (r : y ≤ a) :
    printed e a f x y = a := by unfold printed; grind

theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  obtain ⟨_,q,r,s,u,_,_⟩ := digits
  have d := q.trans r
  have v := r.trans (s.trans u)
  have h₁ := printedStrict d le_top
  have h₂ := printedStrict v le_top
  have l := ((h _ _ _ _ _ _ ⊤ h₁ h₂).2.2
    (lt_of_lt_of_eq (s.trans (u.trans_le le_top)) (h₂.upper _ le_top).symm) ⊤ le_top).1
  rw [pCrossR v le_top le_top (q.trans v).le,h₁.highR (s.trans u).le,
    h₁.fixedR (q.trans v).le le_top] at l
  exact (s.trans u).ne' l

theorem upperChainIfMoving {U V : Bin} {e a d b g t : Pt} (h : Two U e a ⊤) (k : Two V d b g)
    (m : migrative U V t) (v : a ≤ V t ⊤) : ∀ x, a ≤ x → upperChain U V e a t x := by
  intro x hx
  have p := ((midR h (k.inc t) v le_top).mp m).2
  unfold upperChain
  rw [p x hx,p a le_rfl,h.fixedR (h.ea.trans v) le_top,h.fixed h.ea le_top,h.fixed (h.ea.trans hx) le_top]
  exact ⟨rfl,rfl,rfl,rfl⟩

def claim_21 : Prop :=
  ∀ (U V : Bin) (a f b g t : Pt), Two U ⊥ a f → Two V ⊥ b g →
    isNullUni U a f ∧ isNullUni V b g ∧ (V t ⊥ < a → ∀ x, x ≤ a → lowerChain U V a f t x)

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  obtain ⟨p,q,r,s,u,v,_⟩ := digits
  have d := p.trans (q.trans r)
  have h₁ := printedStrict (d.trans s) (u.trans v).le
  have h₂ := printedStrict d le_top
  have l := ((h _ _ _ _ _ _ ⊥ h₁ h₂).2.2
    (lt_of_eq_of_lt (h₂.lower _ bot_le) (d.trans s)) ⊥ bot_le).1
  rw [pCross d bot_le (s.trans (u.trans v)).le le_top,h₁.lowR s.le,
    h₁.fixedR bot_le (s.trans (u.trans v)).le] at l
  exact s.ne l

theorem lowerChainIfMoving {U V : Bin} {a f d b g t : Pt} (h : Two U ⊥ a f) (k : Two V d b g)
    (m : migrative U V t) (v : V t ⊥ ≤ a) : ∀ x, x ≤ a → lowerChain U V a f t x := by
  intro x hx
  have p := ((midL h (k.inc t) bot_le v).mp m).2
  unfold lowerChain
  rw [p x hx,p a le_rfl,h.fixedR bot_le (v.trans h.af),h.fixed bot_le h.af,h.fixed bot_le (hx.trans h.af)]
  exact ⟨rfl,rfl,rfl,rfl⟩

def claim_22 : Prop :=
  ∀ (U V : Bin) (e a f d g t : Pt), Two U e a f → Two V d a g →
    (t ≤ d → V t e ≤ V d e ∧ V d e = e ∧ e ≤ a) ∧
    (g ≤ t → V g f ≤ V t f ∧ V g f = f ∧ a ≤ f) ∧
    (d ≤ t → t ≤ g → (∀ x, a ≤ x → U a x = U (V t e) x) ∧
      ∀ x, x ≤ a → U a x = U (V t f) x)

theorem prove_claim_22 : claim_22 := by
  intro U V e a f d g t h k
  refine ⟨fun p ↦ ⟨k.incL p e,k.lower e h.ea,h.ea⟩,
    fun p ↦ ⟨k.incL p f,k.upper f h.af,h.af⟩,?_⟩
  intro p q
  have u := (k.lower e h.ea).symm.trans_le (k.incL p e)
  have v := (k.inc t h.ea).trans_eq (k.fixedR p q)
  have w := (k.fixedR p q).symm.trans_le (k.inc t h.af)
  have z := (k.incL q f).trans_eq (k.upper f h.af)
  refine ⟨fun _ hx ↦ (h.flatE u v hx).symm,?_⟩
  intro x hx
  rw [h.comm a x,h.comm (V t f) x,h.flatF hx w z]

def claim_23 : Prop :=
  ∀ (U V : Bin) (e a f b g t : Pt), Two U e a f → Two V e b g →
    t ≤ e → V t e = t

theorem prove_claim_23 : claim_23 := fun _ _ _ _ _ _ _ _ _ k p ↦ k.lowR (p.trans k.ea)

def claim_24 : Prop :=
  ∀ (U V : Bin) (e a f d b t : Pt), Two U e a f → Two V d b f →
    f ≤ t → V t f = t

theorem prove_claim_24 : claim_24 := fun _ _ _ _ _ _ _ _ _ k p ↦ k.highR (k.af.trans p)

def claim_25 : Prop :=
  ∀ (e a f d b g : Pt), e ≤ a → a ≤ f → d ≤ b → b ≤ g →
    Two (printed e a f) e a f ∧ Two (printed d b g) d b g

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  obtain ⟨p,q,r,s,u,_,_⟩ := digits
  have z := (h fifth fifth threeT threeT halfU sevenT le_rfl q.le r.le (s.trans u).le).1
  exact ((printedExact le_rfl q.le).mp z).elim (lt_irrefl _) (fun v ↦ v.elim p.ne' q.ne)

def claim_26 : Prop :=
  Two firstEx fifth threeF fourF ∧ Two secondEx threeT halfU sevenT

theorem prove_claim_26 : claim_26 := exLaws

theorem pBeyond {x y : X} (l : e ≤ a) (r : a ≤ f) (p : f < x) :
    printed e a f x y = max x y := by unfold printed; grind

theorem pBeyondR {x y : X} (l : e ≤ a) (r : a ≤ f) (p : f < y) :
    printed e a f x y = max x y := by unfold printed; grind

theorem pBefore {x y : X} (p : x ≤ e) (q : y ≤ e) :
    printed e a f x y = min x y := by unfold printed; grind

theorem pInside {x y : X} (p : a ≤ x) (q : x ≤ f) (r : a ≤ y) (s : y ≤ f) :
    printed e a f x y = min x y := by unfold printed; grind

theorem pMiddle {x y : X} (p : e < x) (q : x ≤ a) (r : y ≤ a) :
    printed e a f x y = max x y := by unfold printed; grind

theorem exMu {t : Pt} (ht : t ≤ fourF) : secondEx t fourF = fourF :=
  (pBeyondR exLaws.2.ea exLaws.2.af digits.2.2.2.2.2.1).trans (max_eq_right ht)

theorem exNo {t x : Pt} (ht : t ≤ fourF) (hx : threeF ≤ x) (u : secondEx t x ≠ x) :
    ¬ migrative firstEx secondEx t := by
  intro m
  have p := exMu ht
  have k := ((midR exLaws.1 (exLaws.2.inc t) (exLaws.1.af.trans_eq p.symm) p.le).mp m).1.2 x hx
  rw [p,exLaws.1.upper x hx] at k
  exact u k

theorem exSmall {t : Pt} (ht : t ≤ halfU) :
    secondEx t fourF = fourF ∧ secondEx t threeF = halfU ∧ halfU ≠ threeF ∧
    threeF = firstEx (secondEx t fourF) threeF ∧ ¬ migrative firstEx secondEx t := by
  obtain ⟨_,_,r,s,u,v,_⟩ := digits
  have q := ht.trans (s.trans (u.trans v)).le
  have p : secondEx t threeF = halfU := pCross r ht s.le u.le
  refine ⟨exMu q,p,s.ne,?_,exNo q le_rfl (p.trans_ne s.ne)⟩
  rw [exMu q,exLaws.1.upper _ le_rfl]

def claim_27 : Prop :=
  ∀ t, t ≤ threeT → secondEx t fifth ≤ fifth ∧ secondEx t fourF = fourF ∧
    secondEx t threeF = halfU ∧ halfU ≠ threeF ∧ threeF = firstEx (secondEx t fourF) threeF ∧
    ¬ migrative firstEx secondEx t

theorem prove_claim_27 : claim_27 := by
  intro t ht
  obtain ⟨_,q,r,_⟩ := digits
  exact ⟨(pBefore ht q.le).trans_le (min_le_right _ _),exSmall (ht.trans r.le)⟩

def claim_28 : Prop :=
  ∀ t, threeT < t → t ≤ halfU → secondEx t fifth = t ∧ fifth ≤ t ∧ t ≤ threeF ∧
    secondEx t fourF = fourF ∧ secondEx t threeF = halfU ∧ halfU ≠ threeF ∧
    threeF = firstEx (secondEx t fourF) threeF ∧ ¬ migrative firstEx secondEx t

theorem prove_claim_28 : claim_28 := by
  intro t ht ht'
  obtain ⟨_,q,r,s,_⟩ := digits
  exact ⟨(pMiddle ht ht' (q.trans r).le).trans (max_eq_left (q.trans ht).le),
    (q.trans ht).le,ht'.trans s.le,exSmall ht'⟩

def claim_29 : Prop :=
  ∀ t, halfU < t → t < sevenT → secondEx t fifth = halfU ∧ secondEx t fourF = fourF ∧
    secondEx t sevenT = t ∧ t ≠ sevenT ∧ sevenT = firstEx (secondEx t fourF) sevenT ∧
    ¬ migrative firstEx secondEx t

theorem prove_claim_29 : claim_29 := by
  intro t ht ht'
  obtain ⟨_,q,r,_,u,v,_⟩ := digits
  have p := exLaws.2.highR ht.le
  have w := (ht'.trans v).le
  refine ⟨pCrossR r ht.le ht'.le (q.trans r).le,exMu w,p,ht'.ne,?_,exNo w u.le (p.trans_ne ht'.ne)⟩
  rw [exMu w,exLaws.1.upper _ u.le]

def claim_30 : Prop :=
  ∀ t, t = sevenT → secondEx t fifth = halfU ∧ secondEx t fourF = fourF ∧
    (∀ x, x ≤ halfU → secondEx t x = halfU ∧ halfU = firstEx (secondEx t fifth) x) ∧
    (∀ x, halfU ≤ x → x ≤ threeF → secondEx t x = x ∧ x = firstEx (secondEx t fifth) x) ∧
    (∀ x, threeF ≤ x → secondEx t x = x ∧ x = firstEx (secondEx t fourF) x) ∧
    migrative firstEx secondEx t

theorem prove_claim_30 : claim_30 := by
  rintro t rfl
  obtain ⟨_,q,r,s,u,v,_⟩ := digits
  have p : secondEx sevenT fifth = halfU := pCrossR r (s.trans u).le le_rfl (q.trans r).le
  have w := exMu v.le
  have l : ∀ x, x ≤ halfU →
      secondEx sevenT x = halfU ∧ halfU = firstEx (secondEx sevenT fifth) x := by
    intro x hx
    rw [p]
    exact ⟨pCrossR r (s.trans u).le le_rfl hx,
      ((pMiddle (q.trans r) s.le (hx.trans s.le)).trans (max_eq_left hx)).symm⟩
  have c : ∀ x, halfU ≤ x → x ≤ threeF →
      secondEx sevenT x = x ∧ x = firstEx (secondEx sevenT fifth) x := by
    intro x hx hx'
    rw [p]
    exact ⟨exLaws.2.upper _ hx,((pMiddle (q.trans r) s.le hx').trans (max_eq_right hx)).symm⟩
  have g : ∀ x, threeF ≤ x →
      secondEx sevenT x = x ∧ x = firstEx (secondEx sevenT fourF) x := by
    intro x hx
    rw [w]
    exact ⟨exLaws.2.upper _ (s.le.trans hx),(exLaws.1.upper _ hx).symm⟩
  refine ⟨p,w,l,c,g,splitSufficient exLaws.1 ⟨?_,fun x hx ↦ (g x hx).1.trans (g x hx).2⟩⟩
  intro x hx
  rcases le_total x halfU with k | k
  · exact (l x k).1.trans (l x k).2
  · exact (c x k hx).1.trans (c x k hx).2

theorem exLarge {t : Pt} (ht : sevenT < t) (x : Pt) :
    secondEx t x = max t x := pBeyond exLaws.2.ea exLaws.2.af ht

def claim_31 : Prop :=
  ∀ t, sevenT < t → t ≤ fourF → secondEx t fifth = t ∧ threeF ≤ t ∧ secondEx t fourF = fourF ∧
    secondEx t sevenT = t ∧ t ≠ sevenT ∧ sevenT = firstEx (secondEx t fourF) sevenT ∧
    ¬ migrative firstEx secondEx t

theorem prove_claim_31 : claim_31 := by
  intro t ht ht'
  obtain ⟨_,_,_,_,u,_⟩ := digits
  have p := (exLarge ht sevenT).trans (max_eq_left ht.le)
  have a := (u.trans ht).le
  refine ⟨(exLarge ht fifth).trans (max_eq_left (exLaws.1.ea.trans a)),a,
    exMu ht',p,ht.ne',?_,exNo ht' u.le (p.trans_ne ht.ne')⟩
  rw [exMu ht',exLaws.1.upper _ u.le]

def claim_32 : Prop :=
  ∀ t, fourF < t → secondEx t fifth = t ∧ threeF ≤ t ∧ secondEx t fourF = t ∧
    (∀ x, secondEx t x = max t x ∧ max t x = firstEx (secondEx t fourF) x) ∧
    migrative firstEx secondEx t

theorem prove_claim_32 : claim_32 := by
  intro t ht
  obtain ⟨_,_,_,_,_,v,_⟩ := digits
  have h := exLarge (v.trans ht)
  have a := exLaws.1.af.trans ht.le
  have p := (h fourF).trans (max_eq_left ht.le)
  have w : ∀ x, max t x = firstEx (secondEx t fourF) x := by
    intro x
    rw [p]
    exact (pBeyond exLaws.1.ea exLaws.1.af ht).symm
  exact ⟨(h fifth).trans (max_eq_left (exLaws.1.ea.trans a)),a,p,fun x ↦ ⟨h x,w x⟩,
    move_of_row exLaws.1.toLaws (fun x ↦ ((h x).trans (w x)).symm)⟩

def claim_33 : Prop :=
  ∀ t, migrative firstEx secondEx t ↔ t = sevenT ∨ fourF < t

theorem prove_claim_33 : claim_33 := by
  intro t
  constructor
  · intro m
    by_cases ht : t = sevenT
    · exact .inl ht
    right
    by_contra! h
    obtain ⟨_,_,_,_,u,_,_⟩ := digits
    rcases le_total t halfU with k | k
    · exact (exSmall k).2.2.2.2 m
    have p := exLaws.2.highR k
    exact exNo h u.le (p.trans_ne ht) m
  · rintro (rfl | h)
    · exact (prove_claim_30 _ rfl).2.2.2.2.2
    · exact (prove_claim_32 _ h).2.2.2.2

def rowClassification (U V : Bin) (e a f t : Pt) : Prop :=
  (V t f ≤ a ∧ GlobalRow U (V t) (V t e)) ∨
  (a ≤ V t e ∧ GlobalRow U (V t) (V t f)) ∨
  (V t e ≤ a ∧ a ≤ V t f ∧ SplitRows U (V t) e a f)

theorem classifyAll {U V : Bin} {e a f d b g t : Pt} (h : Two U e a f) (k : Two V d b g) :
    migrative U V t ↔ rowClassification U V e a f t := by
  constructor
  · intro m
    rcases le_total (V t f) a with p | p
    · exact .inl ⟨p,(moveLow h (k.inc t) p).mp m⟩
    rcases le_total a (V t e) with q | q
    · exact .inr (.inl ⟨q,(moveHigh h (k.inc t) q).mp m⟩)
    exact .inr (.inr ⟨q,p,moveSplit h (k.inc t) m q p⟩)
  · rintro (⟨_,w⟩ | ⟨_,w⟩ | ⟨_,_,w⟩)
    · exact move_of_row h.toLaws w
    · exact move_of_row h.toLaws w
    · exact splitSufficient h w

def claim_34 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    (migrative U V t ↔ rowClassification U V e a f t) ∧
    (e ≠ d → a ≠ b → f ≠ g → (migrative U V t ↔ rowClassification U V e a f t))

theorem prove_claim_34 : claim_34 := fun _ _ _ _ _ _ _ _ _ h k ↦
  ⟨classifyAll h k,fun _ _ _ ↦ classifyAll h k⟩

theorem switchDiag (c x : X) : switchAt c x x = x := by simp [switchAt]

theorem coSwitchDiag (c x : X) : coSwitch c x x = x :=
  switchDiag (OrderDual.toDual c) (OrderDual.toDual x)

def claim_35 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    e ≤ b → V t e ≤ e → t ≤ d

theorem refute_claim_35 : ¬ claim_35 := by
  intro h
  exact digits.1.not_ge (h _ _ _ _ _ _ _ _ fifth (switchTwo fifth) maxNull le_top (max_self _).le)

def claim_36 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    b < e → V t e ≤ e → t ≤ g

theorem refute_claim_36 : ¬ claim_36 := by
  intro h
  exact digits.1.not_ge (h _ _ _ _ _ _ _ _ fifth (switchTwo fifth) (coSwitchTwo ⊥)
    digits.1 (coSwitchDiag _ _).le)

def claim_37 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    b ≤ f → f ≤ V t f → g ≤ t

theorem refute_claim_37 : ¬ claim_37 := by
  intro h
  have p := digits.2.2.2.2.2.2
  exact p.not_ge (h _ _ _ _ _ _ _ _ fourF (coSwitchTwo fourF) minNull bot_le (min_self _).ge)

def claim_38 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    b ≤ f → f ≤ V t f → g ≤ t → b ≤ e → V t e ≤ V g e ∧ V g e = e

theorem refute_claim_38 : ¬ claim_38 := by
  intro h
  have p := digits.2.2.2.2.2.2
  have q := coSwitchTwo (⊥ : Pt)
  have z := (h _ _ _ _ _ _ _ _ ⊤ (switchTwo fourF) q bot_le (coSwitchDiag _ _).ge bot_le bot_le).1
  have r : coSwitch ⊥ ⊤ fourF = ⊤ := by
    change (if (⊥ : Pt) ≤ ⊤ ∧ (⊥ : Pt) ≤ fourF then max ⊤ fourF else min ⊤ fourF) = ⊤
    simp
  rw [r,q.upper _ bot_le] at z
  exact p.not_ge z

def claim_39 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    f < b → f ≤ V t f → d ≤ t

theorem refute_claim_39 : ¬ claim_39 := by
  intro h
  have p := digits.2.2.2.2.2.2
  exact p.not_ge (h _ _ _ _ _ _ _ _ fourF (coSwitchTwo fourF) (switchTwo ⊤)
    p (switchDiag _ _).ge)

def claim_40 : Prop :=
  ∀ (U V : Bin) (a b t : Pt), isNull U a → isNull V b →
    (b < a → t < a → V t ⊥ < a ∧ V t ⊥ ≠ U (V t ⊥) ⊥) ∧
    (a < b → a < t → V t ⊥ = a)

theorem reverseSteps {U V : Bin} {a b t : Pt} (h : isNull U a) (k : isNull V b) :
    (b < a → t < a → V t ⊥ < a ∧ V t ⊥ = U (V t ⊥) ⊥) ∧
    (a < b → a < t → a < V t ⊥) := by
  rw [nullLower k]
  constructor
  · intro p _
    have q := lt_of_le_of_lt (min_le_right t b) p
    exact ⟨q,(h.lowR q.le).symm⟩
  · exact fun p q ↦ lt_min q p

theorem refute_claim_40 : ¬ claim_40 := by
  intro h
  exact ((h _ _ _ _ ⊥ maxNull minNull).1 bot_lt_top bot_lt_top).2
    (((reverseSteps (t := ⊥) maxNull minNull).1 bot_lt_top bot_lt_top).2)

def underCut (T : X → X) (e a : X) : Set X := {x | x < e ∧ T x ≤ a}
def overCut (T : X → X) (a f : X) : Set X := {x | f < x ∧ a ≤ T x}

theorem cutClosed {Y : Type} [CompleteLinearOrder Y] [DenselyOrdered Y]
    {A : Y → Y} {u b : Y} (h : Monotone A) (p : sSup (underCut A u b) ∈ underCut A u b) :
    (∀ x, x ≤ sSup (underCut A u b) → A x ≤ A (sSup (underCut A u b)) ∧
      A (sSup (underCut A u b)) ≤ b) ∧
      ∀ x, sSup (underCut A u b) < x → b < A x := by
  refine ⟨fun _ hx ↦ ⟨h hx,p.2⟩,?_⟩
  intro x hx
  obtain ⟨z,g,k⟩ := exists_between (lt_min p.1 hx)
  by_contra! l
  have q : z ∈ underCut A u b :=
    ⟨k.trans_le (min_le_left _ _),(h (k.le.trans (min_le_right _ _))).trans l⟩
  exact g.not_ge (le_sSup q)

def claim_41 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    migrative U V t → a ≤ V t e →
    let B := underCut (V t) e a
    let n := sSup B
    B.Nonempty → n ∈ B →
    (∀ x, x ≤ n → V t x ≤ V t n ∧ V t n ≤ a ∧ V t x = U (V t e) x ∧ U (V t f) x = U (V t e) x) ∧
    (∀ x, n < x → a < V t x ∧ V t x = U (V t f) x) ∧ GlobalRow U (V t) (V t f)

theorem prove_claim_41 : claim_41 := by
  intro U V e a f d b g t h k m u B n _ v
  have z := cutClosed (k.inc t) v
  have p := (moveHigh h (k.inc t) u).mp m
  refine ⟨?_,fun x hx ↦ ⟨z.2 x hx,(p x).symm⟩,p⟩
  intro x hx
  obtain ⟨q,r⟩ := z.1 x hx
  have l := (lowerRow h m (q.trans r)).trans (h.comm _ _)
  exact ⟨q,r,l,(p x).trans l⟩

def claim_42 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    migrative U V t → V t f ≤ a →
    let A := overCut (V t) a f
    let n := sInf A
    A.Nonempty → n ∈ A →
    (∀ x, n ≤ x → V t n ≤ V t x ∧ a ≤ V t n ∧ V t x = U (V t f) x ∧ U (V t e) x = U (V t f) x) ∧
    (∀ x, x < n → V t x < a ∧ V t x = U (V t e) x) ∧ GlobalRow U (V t) (V t e)

theorem prove_claim_42 : claim_42 := by
  intro U V e a f d b g t h k m u A n _ v
  have z := cutClosed (Y := OrderDual Pt) (u := OrderDual.toDual f)
    (b := OrderDual.toDual a) (A := fun x ↦ OrderDual.toDual (V t (OrderDual.ofDual x)))
    (fun _ _ q ↦ k.inc t q) v
  have p := (moveLow h (k.inc t) u).mp m
  refine ⟨?_,fun x hx ↦ ⟨z.2 x hx,(p x).symm⟩,p⟩
  intro x hx
  have q : V t n ≤ V t x := (z.1 x hx).1
  have r : a ≤ V t n := (z.1 x hx).2
  have l := (upperRow h m (r.trans q)).trans (h.comm _ _)
  exact ⟨q,r,l,(p x).trans l⟩

theorem cutOpen {Y : Type} [CompleteLinearOrder Y] {A : Y → Y} {u b : Y}
    (h : Monotone A) (p : b ≤ A u) (q : sSup (underCut A u b) ∉ underCut A u b) :
    (∀ x, x < sSup (underCut A u b) → A x ≤ b) ∧
    (∀ x, sSup (underCut A u b) ≤ x → b ≤ A x) ∧
    (sSup (underCut A u b) < u → b < A (sSup (underCut A u b))) := by
  have r : sSup (underCut A u b) < u → b < A (sSup (underCut A u b)) :=
    fun hu ↦ lt_of_not_ge fun k ↦ q ⟨hu,k⟩
  refine ⟨?_,?_,r⟩
  · intro x hx
    obtain ⟨z,hz,k⟩ := exists_lt_of_lt_csSup' hx
    exact (h k.le).trans hz.2
  · intro x hx
    rcases lt_or_ge (sSup (underCut A u b)) u with z | z
    · exact (r z).le.trans (h hx)
    · exact p.trans (h (z.trans hx))

theorem fullCut {Y : Type} [CompleteLinearOrder Y] [DenselyOrdered Y] [Nontrivial Y]
    (A : Y → Y) : sSup (underCut A ⊤ ⊤) = ⊤ := by
  by_contra h
  obtain ⟨x,hx,k⟩ := exists_between (lt_top_iff_ne_top.mpr h)
  exact hx.not_ge (le_sSup (s := underCut A ⊤ ⊤) ⟨k,le_top⟩)

theorem ownMove (h : Laws U) (t : X) : Moves U (U t) := fun x y ↦ h.rotate t x y

def claim_43 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    migrative U V t → a ≤ V t e →
    let B := underCut (V t) e a
    let n := sSup B
    B.Nonempty → n ∉ B → a < V t n ∧
    (∀ x, n ≤ x → V t n ≤ V t x ∧ a < V t n ∧ V t x = U (V t f) x) ∧
    (∀ x, x < n → V t x ≤ a ∧ V t x = U (V t e) x ∧ U (V t f) x = U (V t e) x)

theorem refute_claim_43 : ¬ claim_43 := by
  intro h
  have k := switchTwo (⊤ : Pt)
  have p := h _ _ _ _ _ _ _ _ ⊤ k k (ownMove k.toLaws _) (switchId _ _).ge
    ⟨⊥,bot_lt_top,le_top⟩
  have u : sSup (underCut (switchAt (⊤ : Pt) ⊤) ⊤ ⊤) ∉ underCut (switchAt ⊤ ⊤) ⊤ ⊤ := by
    rw [fullCut]
    exact fun z ↦ lt_irrefl _ z.1
  exact (p u).1.not_ge le_top

def claim_44 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    migrative U V t → V t f ≤ a →
    let A := overCut (V t) a f
    let n := sInf A
    A.Nonempty → n ∉ A → V t n < a ∧
    (∀ x, x ≤ n → V t x ≤ V t n ∧ V t n < a ∧ V t x = U (V t e) x) ∧
    (∀ x, n < x → a ≤ V t x ∧ V t x = U (V t f) x ∧ U (V t e) x = U (V t f) x)

theorem refute_claim_44 : ¬ claim_44 := by
  intro h
  have k := coSwitchTwo (⊥ : Pt)
  have p := h _ _ _ _ _ _ _ _ ⊥ k k (ownMove k.toLaws _) (coSwitchDiag _ _).le
    ⟨⊤,bot_lt_top,bot_le⟩
  have q : sInf (overCut (coSwitch (⊥ : Pt) ⊥) ⊥ ⊥) = ⊥ :=
    fullCut (Y := OrderDual Pt) (fun x ↦ OrderDual.toDual (coSwitch ⊥ ⊥ (OrderDual.ofDual x)))
  have u : sInf (overCut (coSwitch (⊥ : Pt) ⊥) ⊥ ⊥) ∉ overCut (coSwitch ⊥ ⊥) ⊥ ⊥ := by
    rw [q]
    exact fun z ↦ lt_irrefl _ z.1
  exact (p u).1.not_ge bot_le

def claim_45 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    migrative U V t → a ≤ V t e → ¬(underCut (V t) e a).Nonempty →
    ∀ x, V t ⊥ ≤ V t x ∧ a < V t ⊥ ∧ V t x = U (V t f) x

theorem refute_claim_45 : ¬ claim_45 := by
  intro h
  have k := coSwitchTwo (⊥ : Pt)
  have p := h _ _ _ _ _ _ _ _ ⊥ k k (ownMove k.toLaws _) bot_le
    (fun ⟨_,z⟩ ↦ z.1.not_ge bot_le) ⊥
  exact p.2.1.not_ge (coSwitchDiag _ _).le

def claim_46 : Prop :=
  ∀ (U V : Bin) (e a f d b g t : Pt), Two U e a f → Two V d b g →
    migrative U V t → V t f ≤ a → ¬(overCut (V t) a f).Nonempty →
    ∀ x, V t x ≤ V t ⊤ ∧ V t ⊤ < a ∧ V t x = U (V t e) x

theorem refute_claim_46 : ¬ claim_46 := by
  intro h
  have k := switchTwo (⊤ : Pt)
  have p := h _ _ _ _ _ _ _ _ ⊤ k k (ownMove k.toLaws _) le_top
    (fun ⟨_,z⟩ ↦ z.1.not_ge le_top) ⊤
  exact p.2.1.not_ge (switchDiag _ _).ge

def claim_47 : Prop :=
  ∀ (U V : Bin) (e a d b g t : Pt), Two U e a ⊤ → Two V d b g →
    a ≤ V t ⊤ → SplitRows U (V t) e a ⊤ → ∀ x, a ≤ x → upperChain U V e a t x

theorem prove_claim_47 : claim_47 :=
  fun _ _ _ _ _ _ _ _ h k v w ↦ upperChainIfMoving h k (splitSufficient h w) v

def claim_48 : Prop :=
  ∀ (U V : Bin) (a f d b g t : Pt), Two U ⊥ a f → Two V d b g →
    V t ⊥ ≤ a → SplitRows U (V t) ⊥ a f → ∀ x, x ≤ a → lowerChain U V a f t x

theorem prove_claim_48 : claim_48 :=
  fun _ _ _ _ _ _ _ _ h k v w ↦ lowerChainIfMoving h k (splitSufficient h w) v

def claim_49 : Prop :=
  ∀ (U V : Bin) (a d b g t : Pt), Two U ⊥ a ⊤ → Two V d b g →
    V t ⊥ ≤ a → SplitRows U (V t) ⊥ a ⊤ → ∀ x, x ≤ a → lowerChain U V a ⊤ t x

theorem prove_claim_49 : claim_49 :=
  fun U V a d b g t ↦ prove_claim_48 U V a ⊤ d b g t

theorem interiorFailure {p q r s u v w : X}
    (pq : p < q) (qr : q < r) (rs : r < s) (su : s < u) (uv : u < v) (vw : v < w) :
    Two (printed q s w) q s w ∧ Two (printed r u v) r u v ∧
    w ≤ printed r u v p w ∧ printed r u v p q < q := by
  have h := printedStrict (rs.trans su) uv.le
  have a := (pBeyondR (x := p) h.ea h.af vw).trans (max_eq_right
    (pq.trans (qr.trans (rs.trans (su.trans (uv.trans vw))))).le)
  have b := (pBefore (a := u) (f := v) (pq.trans qr).le qr.le).trans (min_eq_left pq.le)
  exact ⟨printedStrict (qr.trans rs) (su.trans (uv.trans vw)).le,h,a.ge,b.trans_lt pq⟩

def reflectOp (A : Op (OrderDual X)) : Op X :=
  fun x y ↦ OrderDual.ofDual (A (OrderDual.toDual x) (OrderDual.toDual y))

theorem reflectTwo {A : Op (OrderDual X)}
    (h : Two A (OrderDual.toDual f) (OrderDual.toDual a) (OrderDual.toDual e)) :
    Two (reflectOp A) e a f := by
  have k : Laws (reflectOp A) := by
    refine ⟨fun _ _ ↦ h.comm _ _,fun _ _ _ ↦ h.assoc _ _ _,?_⟩
    intro x y z hyz
    exact h.inc (OrderDual.toDual x) (show OrderDual.toDual z ≤ OrderDual.toDual y from hyz)
  exact ⟨k,h.af,h.ea,fun x hx ↦ h.upper (OrderDual.toDual x) hx,
    fun x hx ↦ h.lower (OrderDual.toDual x) hx⟩

theorem strictLowWitness :
    ∃ (U V : Bin) (t : Pt), fourF < t ∧ t < ⊤ ∧ Two U fifth threeF fourF ∧
      Two V threeT halfU sevenT ∧ V t fifth ≤ fifth ∧ fourF < V t fourF := by
  obtain ⟨_,q,r,s,u,v,w⟩ := digits
  obtain ⟨t,ht,ht'⟩ := exists_between w
  have k := interiorFailure (X := OrderDual Pt) (p := OrderDual.toDual t)
    (q := OrderDual.toDual fourF) (r := OrderDual.toDual sevenT)
    (s := OrderDual.toDual threeF) (u := OrderDual.toDual halfU)
    (v := OrderDual.toDual threeT) (w := OrderDual.toDual fifth)
    ht v u s r q
  exact ⟨_,_,t,ht,ht',reflectTwo k.1,reflectTwo k.2.1,k.2.2⟩

theorem strictHighWitness :
    ∃ (U V : Bin) (t : Pt), ⊥ < t ∧ t < fifth ∧ Two U fifth halfU fourF ∧
      Two V threeT threeF sevenT ∧ fourF ≤ V t fourF ∧ V t fifth < fifth := by
  obtain ⟨p,q,r,s,u,v,_⟩ := digits
  obtain ⟨t,ht,ht'⟩ := exists_between p
  have k := interiorFailure ht' q r s u v
  exact ⟨_,_,t,ht,ht',k⟩

end Audit.A5183
