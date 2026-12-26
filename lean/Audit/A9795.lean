import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9795

open Set
open scoped Classical

abbrev Bin (X : Type) := X → X → X

variable {X : Type} {A B C : Set X} {P Q : Bin X}

structure Semi (A : Set X) (P : Bin X) : Prop where
  mul : ∀ x ∈ A, ∀ y ∈ A, P x y ∈ A
  comm : ∀ x ∈ A, ∀ y ∈ A, P x y = P y x
  assoc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, P (P x y) z = P x (P y z)

structure Regular [PartialOrder X] (A : Set X) (P : Bin X) : Prop extends Semi A P where
  inc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, y ≤ z → P x y ≤ P x z

structure Neutral [PartialOrder X] (A : Set X) (e : X) (P : Bin X) : Prop extends Regular A P where
  mem : e ∈ A
  unit : ∀ x ∈ A, P e x = x

def Uni [PartialOrder X] (e : X) (P : Bin X) := Neutral univ e P

theorem Regular.incL [PartialOrder X] (p : Regular A P) {x y z : X} (i : x ∈ A) (j : y ∈ A)
    (k : z ∈ A) (h : x ≤ y) : P x z ≤ P y z := by
  rw [p.comm x i z k,p.comm y j z k]
  exact p.inc z k x i y j h

theorem Neutral.right [PartialOrder X] {e : X} (p : Neutral A e P) {x : X} (i : x ∈ A) :
    P x e = x := (p.comm x i e p.mem).trans (p.unit x i)

theorem Neutral.flip [PartialOrder X] {e : X} (p : Neutral A e P) :
    Neutral (X:=Xᵒᵈ) A e P :=
  ⟨⟨p.toSemi,fun x i y j z k l => p.inc x i z k y j l⟩,p.mem,p.unit⟩

theorem Neutral.restrict [PartialOrder X] {e : X} (p : Neutral A e P) (s : B ⊆ A)
    (i : e ∈ B) (c : ∀ x ∈ B, ∀ y ∈ B, P x y ∈ B) : Neutral B e P :=
  ⟨⟨⟨c,fun x a y b => p.comm x (s a) y (s b),
    fun x a y b z j => p.assoc x (s a) y (s b) z (s j)⟩,
    fun x a y b z j h => p.inc x (s a) y (s b) z (s j) h⟩,i,fun x a => p.unit x (s a)⟩

variable {L : Type} [Lattice L] {e x y z : L} {T S R U : Bin L}

def middle [BoundedOrder L] (e : L) := ⊥ < e ∧ e < ⊤

abbrev Low (e : L) := Iic e

abbrev High (e : L) := Ici e

theorem below (p : Neutral (Low e) e T) (i : x ≤ e) (j : y ≤ e) : T x y ≤ x :=
  (p.inc x i y j e le_rfl j).trans (p.right i).le

theorem aboveHigh (p : Neutral (High e) e S) (i : e ≤ x) (j : e ≤ y) : x ≤ S x y :=
  (p.right i).ge.trans (p.inc x i e le_rfl y j j)

variable {a b w : L} {H : Bin L}

def sideways {Z : Type} [PartialOrder Z] (e x : Z) := ¬ x ≤ e ∧ ¬ e ≤ x

structure Closing (c : L → L) : Prop where
  ext : ∀ x, x ≤ c x
  join : ∀ x y, c (x ⊔ y) = c x ⊔ c y
  idem : ∀ x, c (c x) = c x

abbrev Inside (d : L → L) := Closing (L:=Lᵒᵈ) d

variable {c d : L → L}

theorem Closing.mono (p : Closing c) : Monotone c := by
  intro x y l
  exact sup_eq_right.mp ((p.join _ _).symm.trans (congrArg c (sup_eq_right.mpr l)))

def bracket (P : Bin X) (x y z : X) :=
  P (P x y) z = P (P y z) x ∧ P (P x y) z = P (P z x) y

def alt (P : Bin X) (A B C : Set X) :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, bracket P x y z

theorem alt.swap (h : ∀ x y, P x y = P y x) (a : alt P A B C) : alt P B A C := by
  intro y j x i z k
  obtain ⟨m,n⟩ := a _ i _ j _ k
  unfold bracket
  rw [h y x,h x z,h z y]
  exact ⟨n,m⟩

theorem alt.cycle (a : alt P A B C) : alt P B C A := by
  intro y j z k x i
  obtain ⟨m,n⟩ := a _ i _ j _ k
  exact ⟨m.symm.trans n,m.symm⟩

theorem assoc_partition :
  ∀ (X : Type) (n : ℕ) (A : Fin n → Set X) (P : Bin X),
    (∀ x y, P x y = P y x) →
    (∀ i j k, i < j → j < k → alt P (A i) (A j) (A k)) →
    (∀ i j, i < j → alt P (A i) (A i) (A j)) →
    (∀ i j, i < j → alt P (A i) (A j) (A j)) →
    (∀ i, alt P (A i) (A i) (A i)) →
    ∀ x ∈ {t | ∃ i, t ∈ A i}, ∀ y ∈ {t | ∃ i, t ∈ A i}, ∀ z ∈ {t | ∃ i, t ∈ A i}, P (P x y) z = P x (P y z) := by
  intro X n A P s a b c d x u y v z w
  obtain ⟨i,h⟩ := u
  obtain ⟨j,l⟩ := v
  obtain ⟨k,r⟩ := w
  have g {i j k : Fin n} (p : i ≤ j) (q : j ≤ k) : alt P (A i) (A j) (A k) := by
    rcases p.eq_or_lt with e|m <;> rcases q.eq_or_lt with f|o
    · rw [e,f];exact d _
    · rw [e];exact b _ _ o
    · rw [f] at m ⊢;exact c _ _ m
    · exact a _ _ _ m o
  have t : alt P (A i) (A j) (A k) := by
    rcases le_total i j with p|p
    · rcases le_total j k with q|q
      · exact g p q
      rcases le_total i k with f|f
      · exact (g f q).cycle.swap s |>.cycle.cycle
      · exact (g f p).cycle
    rcases le_total i k with q|q
    · exact (g p q).swap s
    rcases le_total j k with f|f
    · exact (g f q).cycle.cycle
    · exact (g f p).cycle.swap s
  exact (t _ h _ l _ r).1.trans (s _ _)

def grouped (P : Bin X) (A B C : Set X) :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, P x (P y z) = P (P x y) z

theorem grouped.twiceLeft (s : ∀ x y, P x y = P y x) (h : grouped P A A B) :
    alt P A A B := by
  intro x i y j z k
  refine ⟨(h x i y j z k).symm.trans (s _ _),?_⟩
  rw [s x y,← h y j x i z k,s y (P x z),s x z]

theorem grouped.twiceRight (s : ∀ x y, P x y = P y x) (h : grouped P A B B) :
    alt P A B B := by
  intro x i y j z k
  refine ⟨(h x i y j z k).symm.trans (s _ _),?_⟩
  rw [← h x i y j z k,s y z,h x i z k y j,s x z]

theorem Closing.absorb (p : Closing c) (h : x ≤ y) : c (c x ⊓ y) = c x := by
  exact le_antisymm ((p.mono inf_le_left).trans (p.idem x).le) (p.mono (le_inf (p.ext _) h))

theorem highLeft (h : Neutral (High e) e S) (i : e ≤ x) (j : e ≤ y) : x ≤ S x y :=
  aboveHigh h i j

theorem highRight (h : Neutral (High e) e S) (i : e ≤ x) (j : e ≤ y) : y ≤ S x y :=
  (highLeft h j i).trans (h.comm y j x i).le

theorem closed_id : Closing (id : L → L) := ⟨fun _ => le_rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem join_neutral (e : L) : Neutral (High e) e (fun x y => x ⊔ y) :=
  ⟨⟨⟨fun _ i _ _ => le_sup_of_le_left i,fun _ _ _ _ => sup_comm _ _,
    fun _ _ _ _ _ _ => sup_assoc _ _ _⟩,fun _ _ _ _ _ _ l => sup_le_sup_left l _⟩,
    le_rfl,fun _ i => sup_eq_right.mpr i⟩

theorem meet_neutral (e : L) : Neutral (Low e) e (fun x y => x ⊓ y) :=
  (join_neutral (L:=Lᵒᵈ) e).flip

variable [BoundedOrder L]

abbrev StrictLo (e x : L) := ⊥ < x ∧ x < e

abbrev StrictHi (e x : L) := e < x ∧ x < ⊤

def avoids (e : L) (c d : L → L) : Prop :=
  (∀ x, StrictLo e x → ¬ e ≤ c x) ∧ ∀ x, sideways e x → ¬ e ≤ d x

def comparable (e : L) (c d : L → L) : Prop :=
  ∀ x, ¬ e ≤ x → c x ≤ d x

noncomputable def liftAt (e : L) (c d : L → L) (x : L) : L :=
  if x = ⊥ then ⊥ else (if x ≤ e then c x else d x) ⊓ (x ⊔ e)

noncomputable def act (e : L) (f : L → L) (t x : L) : L :=
  if t = e then x else f x

noncomputable def merge (e : L) (S : Bin L) (f : L → L) (x y : L) : L :=
  if e ≤ x then (if e ≤ y then S x y else act e f x y)
  else if e ≤ y then act e f y x else ⊥

noncomputable def con (e : L) (S : Bin L) (c d : L → L) : Bin L :=
  merge e S (liftAt e c d)

noncomputable def crown (P : Bin L) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then ⊤ else P x y

noncomputable def capCon (e : L) (S : Bin L) (c d : L → L) : Bin L :=
  crown (con e S c d)

structure Safe (e : L) (f : L → L) : Prop where
  zero : f ⊥ = ⊥
  out : ∀ {x}, ¬ e ≤ x → ¬ e ≤ f x
  lo : ∀ {x}, ¬ e ≤ x → x ≤ f x
  hi : ∀ {x}, ¬ e ≤ x → f x ≤ x ⊔ e
  mono : ∀ {x y}, ¬ e ≤ x → ¬ e ≤ y → x ≤ y → f x ≤ f y
  twice : ∀ {x}, ¬ e ≤ x → f (f x) = f x

theorem lift_bot : liftAt e c d ⊥ = ⊥ := by simp [liftAt]

theorem lift_lower (p : Closing c) (q : Closing d) : x ≤ liftAt e c d x := by
  unfold liftAt
  split
  · simp_all
  refine le_inf ?_ le_sup_left
  split
  · exact p.ext x
  · exact q.ext x

theorem lift_upper : liftAt e c d x ≤ x ⊔ e := by
  unfold liftAt
  split
  · exact bot_le
  · exact inf_le_right

theorem lift_sides (k : avoids e c d) (out : ¬ e ≤ x) : ¬ e ≤ liftAt e c d x := by
  intro t
  by_cases z : x = ⊥
  · subst x
    rw [lift_bot] at t
    exact out t
  by_cases j : x ≤ e
  · exact k.1 _ ⟨bot_lt_iff_ne_bot.mpr z,lt_of_le_not_ge j out⟩
      (show e ≤ c x from (by simpa [liftAt,z,j] using t))
  exact k.2 _ ⟨j,out⟩ (show e ≤ d x from (by simpa [liftAt,z,j] using t))

theorem lift_mono (p : Closing c) (q : Closing d) (r : comparable e c d)
    (out : ¬ e ≤ x) (l : x ≤ y) : liftAt e c d x ≤ liftAt e c d y := by
  by_cases b : x = ⊥
  · rw [b,lift_bot]; exact bot_le
  have i : y ≠ ⊥ := fun k => b (le_bot_iff.mp (l.trans k.le))
  simp only [liftAt,ite_eq_right b,ite_eq_right i]
  refine inf_le_inf ?_ (sup_le_sup_right l e)
  by_cases a : y ≤ e
  · rw [ite_eq_left a,ite_eq_left (l.trans a)]
    exact p.mono l
  rw [ite_eq_right a]
  split
  · exact (r x out).trans (q.mono l)
  exact q.mono l

theorem lift_twice (p : Closing c) (q : Closing d) :
    liftAt e c d (liftAt e c d x) = liftAt e c d x := by
  by_cases b : x = ⊥
  · simp [b,lift_bot]
  have i := lift_lower (e:=e) (x:=x) p q
  have j : liftAt e c d x ≠ ⊥ := fun k => b (le_bot_iff.mp (i.trans k.le))
  have u : liftAt e c d x ⊔ e = x ⊔ e :=
    le_antisymm (sup_le lift_upper le_sup_right) (sup_le_sup_right i _)
  conv => lhs; rw [liftAt, ite_eq_right j, u]
  by_cases l : x ≤ e
  · have h : liftAt e c d x ≤ e := lift_upper.trans (sup_le l le_rfl)
    rw [ite_eq_left h,liftAt,ite_eq_right b,ite_eq_left l,p.absorb le_sup_left]
  · have h : ¬ liftAt e c d x ≤ e := fun z => l (i.trans z)
    rw [ite_eq_right h,liftAt,ite_eq_right b,ite_eq_right l,q.absorb le_sup_left]

theorem lift_safe (p : Closing c) (q : Closing d) (r : comparable e c d)
    (k : avoids e c d) : Safe e (liftAt e c d) :=
  ⟨lift_bot,fun h => lift_sides k h,fun _ => lift_lower p q,fun _ => lift_upper,
    fun h _ l => lift_mono p q r h l,fun _ => lift_twice p q⟩

variable {f : L → L} {t u : L}

theorem act_out (q : Safe e f) (o : ¬ e ≤ x) : ¬ e ≤ act e f y x := by
  unfold act
  split
  · exact o
  · exact q.out o

theorem act_zero (q : Safe e f) : act e f t ⊥ = ⊥ := by
  simp [act,q.zero]

theorem act_upper (q : Safe e f) (o : ¬ e ≤ x) : act e f y x ≤ x ⊔ e := by
  unfold act
  split
  · exact le_sup_left
  · exact q.hi o

theorem act_lower (q : Safe e f) (o : ¬ e ≤ x) : x ≤ act e f y x := by
  unfold act
  split
  · exact le_rfl
  · exact q.lo o

theorem act_twice (h : Neutral (High e) e S) (q : Safe e f)
    (j : e ≤ t) (k : e ≤ u) (o : ¬ e ≤ x) :
    act e f (S t u) x = act e f t (act e f u x) := by
  by_cases b : t = e
  · subst t
    rw [h.unit u k]
    simp [act]
  have v : S t u ≠ e := fun l => b ((le_antisymm ((highLeft h j k).trans l.le) j))
  by_cases a : u = e
  · rw [a,h.right j]
    simp [act]
  simp [act,v,b,a,q.twice o]

theorem act_swap {Y : Type} {e x : Y} {f : Y → Y} (t u : Y) : act e f t (act e f u x) = act e f u (act e f t x) := by
  by_cases j : t = e <;> by_cases k : u = e <;> simp [act,j,k]

theorem merge_high (i : e ≤ x) (j : e ≤ y) : merge e S f x y = S x y := by
  simp [merge,i,j]

theorem merge_left (i : e ≤ x) (j : ¬ e ≤ y) : merge e S f x y = act e f x y := by
  simp [merge,i,j]

theorem merge_right (i : ¬ e ≤ x) (j : e ≤ y) : merge e S f x y = act e f y x := by
  simp [merge,i,j]

theorem merge_zero (i : ¬ e ≤ x) (j : ¬ e ≤ y) : merge e S f x y = ⊥ := by
  simp [merge,i,j]

theorem merge_sym (h : Neutral (High e) e S) (f : L → L) (x y : L) :
    merge e S f x y = merge e S f y x := by
  by_cases i : e ≤ x <;> by_cases j : e ≤ y <;> simp only [merge,i,j,ite_true,ite_false]
  exact h.comm x i y j

theorem merge_unit (h : Neutral (High e) e S) (f : L → L) (x : L) :
    merge e S f e x = x := by
  by_cases i : e ≤ x
  · rw [merge_high le_rfl i,h.unit x i]
  rw [merge_left le_rfl i]
  simp [act]

theorem merge_assoc (a : middle e) (h : Neutral (High e) e S) (q : Safe e f) (x y z : L) :
    merge e S f (merge e S f x y) z = merge e S f x (merge e S f y z) := by
  have b : ¬ e ≤ ⊥ := a.1.not_ge
  by_cases i : e ≤ x <;> by_cases j : e ≤ y <;> by_cases k : e ≤ z
  · rw [merge_high i j,merge_high j k,merge_high (h.mul x i y j) k,
      merge_high i (h.mul y j z k),h.assoc x i y j z k]
  · rw [merge_high i j,merge_left j k,merge_left (h.mul x i y j) k,
      merge_left i (act_out q k),act_twice h q i j k]
  · rw [merge_left i j,merge_right j k,merge_right (act_out q j) k,
      merge_left i (act_out q j),act_swap]
  · rw [merge_left i j,merge_zero j k,merge_zero (act_out q j) k,merge_left i b,act_zero q]
  · rw [merge_right i j,merge_high j k,merge_right (act_out q i) k,
      merge_right i (h.mul y j z k),act_twice h q j k i,act_swap]
  · rw [merge_right i j,merge_left j k,merge_zero (act_out q i) k,merge_zero i (act_out q k)]
  · rw [merge_zero i j,merge_right j k,merge_right b k,act_zero q,merge_zero i (act_out q j)]
  · rw [merge_zero i j,merge_zero j k,merge_zero b k,merge_zero i b]

theorem merge_inc (h : Neutral (High e) e S) (q : Safe e f) (x : L) (l : y ≤ z) :
    merge e S f x y ≤ merge e S f x z := by
  by_cases i : e ≤ x
  · by_cases j : e ≤ y
    · have k := j.trans l
      rw [merge_high i j,merge_high i k]
      exact h.inc x i y j z k l
    rw [merge_left i j]
    by_cases k : e ≤ z
    · rw [merge_high i k]
      exact (act_upper q j).trans ((sup_le l k).trans (highRight h i k))
    rw [merge_left i k]
    by_cases w : x = e
    · simpa [act,w] using l
    simpa [act,w] using q.mono j k l
  by_cases j : e ≤ y
  · have k := j.trans l
    rw [merge_right i j,merge_right i k]
    by_cases w : y = e
    · subst y
      simpa only [act,ite_true] using act_lower (y:=z) q i
    have v : z ≠ e := fun m => w (le_antisymm (l.trans m.le) j)
    simp [act,w,v]
  rw [merge_zero i j]
  exact bot_le

theorem merge_valid (a : middle e) (h : Neutral (High e) e S) (q : Safe e f) :
    Uni e (merge e S f) :=
  ⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => merge_sym h f x y,
    fun x _ y _ z _ => merge_assoc a h q x y z⟩,fun x _ _ _ _ _ l => merge_inc h q x l⟩,
    trivial,fun x _ => merge_unit h f x⟩

theorem cause (u : Uni e U) (z : x ≠ ⊥) (r : U x x = ⊥)
    (b : U ⊥ t = ⊥) : ¬ e ≤ U x t := by
  intro h
  have k : Neutral univ e U := u
  have a := k.assoc x trivial x trivial t trivial
  rw [r,b] at a
  have j := k.inc x trivial e trivial _ trivial h
  rw [k.right trivial,← a] at j
  exact z (le_bot_iff.mp j)

theorem avoids_of
    (h : ∀ x, ¬ e ≤ x → x ≠ ⊥ → ¬ e ≤ liftAt e c d x) : avoids e c d := by
  constructor
  · intro x k p
    have z : x ≠ ⊥ := k.1.ne'
    apply h x k.2.not_ge z
    rw [liftAt,ite_eq_right z,ite_eq_left k.2.le]
    exact le_inf p le_sup_right
  intro x k p
  have z : x ≠ ⊥ := fun j => k.1 (j.le.trans bot_le)
  apply h x k.2 z
  rw [liftAt,ite_eq_right z,ite_eq_right k.1]
  exact le_inf p le_sup_right

theorem con_mixed (o : ¬ e ≤ x) (i : e < y) : con e S c d x y = liftAt e c d x := by
  rw [con,merge_right o i.le,act,ite_eq_right i.ne']

theorem con_bot (w : ⊥ < e) (p : e ≤ t) : con e S c d ⊥ t = ⊥ := by
  rw [con,merge_right w.not_ge p]
  simp [act,lift_bot]

theorem con_criterion (a : middle e) (h : Neutral (High e) e S)
    (p : Closing c) (q : Closing d) (r : comparable e c d) :
    Uni e (con e S c d) ↔ avoids e c d := by
  constructor
  · intro u
    apply avoids_of
    intro x o z
    rw [← con_mixed (S:=S) o a.2]
    exact cause u z (merge_zero o o) (con_bot a.1 le_top)
  exact fun k => merge_valid a h (lift_safe p q r k)

theorem dualUni {Y : Type} [PartialOrder Y] {e : Y} {U : Bin Y} :
    Uni e U ↔ Uni (X:=Yᵒᵈ) e U :=
  ⟨fun h => h.flip,fun h => h.flip⟩

theorem centerDual (a : middle e) : middle (L:=Lᵒᵈ) e := ⟨a.2,a.1⟩

noncomputable abbrev normCon (e : L) (T : Bin L) (c d : L → L) : Bin L :=
  con (L:=Lᵒᵈ) e T c d

abbrev belowAvoid (e : L) (c d : L → L) :=
  (∀ x, sideways e x → ¬ d x ≤ e) ∧ ∀ x, StrictHi e x → ¬ c x ≤ e

theorem avoidDual : avoids (L:=Lᵒᵈ) e c d ↔ belowAvoid e c d := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun x i => q x i.symm,fun x i => p x i.symm⟩
  rintro ⟨p,q⟩
  exact ⟨fun x i => q x i.symm,fun x i => p x i.symm⟩

def minStar {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, e < x → y < e → U x y = y

def maxStar {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, x < e → e < y → U x y = y

def minZone {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, e < x → ¬ e ≤ y → U x y = y

def maxZone {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, x < e → ¬ y ≤ e → U x y = y

def minReverse {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, e < x → ¬ e ≤ y → U x y = x

def maxReverse {Y : Type} [PartialOrder Y] (e : Y) (U : Bin Y) :=
  Uni e U ∧ ∀ x y, x < e → ¬ y ≤ e → U x y = x

def minOne (e : L) (U : Bin L) :=
  Uni e U ∧ (∀ x y, StrictHi e x → ¬ e ≤ y → U x y = y) ∧
    ∀ y, ¬ e ≤ y → U ⊤ y = ⊤

def maxZero (e : L) (U : Bin L) :=
  Uni e U ∧ (∀ x y, StrictLo e x → ¬ y ≤ e → U x y = y) ∧
    ∀ y, ¬ y ≤ e → U ⊥ y = ⊥

def small {Y : Type} (D : Y → Prop) := ∃ u, ∀ y, D y → y = u

def anti {Y : Type} [PartialOrder Y] (D : Y → Prop) :=
  ∀ x y, D x → D y → x ≠ y → sideways x y

theorem small.anti {Y : Type} [PartialOrder Y] {D : Y → Prop} (s : small D) :
    anti D := by
  obtain ⟨u,h⟩ := s
  exact fun x y i j k => False.elim (k ((h x i).trans (h y j).symm))

theorem fixed_low (a : anti (StrictLo e)) (k : Safe e f) (h : x < e) : f x = x := by
  by_cases i : x = ⊥
  · rw [i,k.zero]
  have o := h.not_ge
  have m := k.lo o
  have j : StrictLo e x := ⟨bot_lt_iff_ne_bot.mpr i,h⟩
  have l : StrictLo e (f x) := ⟨j.1.trans_le m,lt_of_le_not_ge
    ((k.hi o).trans (sup_le h.le le_rfl)) (k.out o)⟩
  exact by_contra fun n => (a _ _ l j n).1 m

theorem fixed_side (a : anti (sideways e)) (k : Safe e f) (h : sideways e x) : f x = x := by
  have i := k.lo h.2
  have j : sideways e (f x) := ⟨fun l => h.1 (i.trans l),k.out h.2⟩
  exact by_contra fun n => (a _ _ j h n).1 i

theorem con_minStar (a : middle e) (h : Neutral (High e) e S)
    (p : Closing c) (q : Closing d) (r : comparable e c d)
    (u : Uni e (con e S c d)) (z : small (StrictLo e) ∨ anti (StrictLo e)) :
    minStar e (con e S c d) := by
  have k := lift_safe p q r ((con_criterion a h p q r).mp u)
  refine ⟨u,fun x y i j => ?_⟩
  rw [show con e S c d x y = con e S c d y x from merge_sym h _ _ _,
    con_mixed j.not_ge i]
  exact fixed_low (z.elim small.anti id) k j

def avoidsOne (e : L) (c : L → L) :=
  ∀ x, sideways e x ∨ StrictLo e x → ¬ e ≤ c x

theorem avoids_iff : avoids e c c ↔ avoidsOne e c := by
  exact ⟨fun h x q => q.elim (h.2 x) (h.1 x),
    fun h => ⟨fun x i => h x (.inr i),fun x i => h x (.inl i)⟩⟩

theorem star_flip {Z : Type} [PartialOrder Z] {e : Z} {U : Bin Z} :
    minStar (Y:=Zᵒᵈ) e U ↔ maxStar e U :=
  ⟨fun h => ⟨dualUni.mpr h.1,fun x y i j => h.2 x y i j⟩,
    fun h => ⟨dualUni.mp h.1,fun x y i j => h.2 x y i j⟩⟩

theorem lower_flip : anti (StrictHi e) → anti (Y:=Lᵒᵈ) (StrictLo (L:=Lᵒᵈ) e) :=
  fun h x y i j n => (h x y i.symm j.symm n).symm

theorem small_flip : small (StrictHi e) → small (Y:=Lᵒᵈ) (StrictLo (L:=Lᵒᵈ) e) := by
  rintro ⟨x,h⟩
  exact ⟨x,fun y i => h y i.symm⟩

def short (e : L) (S : Bin L) : Prop :=
  ∀ x y, StrictHi e x → StrictHi e y → S x y < ⊤

def long (e : L) (T : Bin L) : Prop :=
  ∀ x y, StrictLo e x → StrictLo e y → ⊥ < T x y

theorem con_short (a : middle e) (h : Neutral (High e) e S) (q : Safe e f) (v : short e S)
    (j : x < ⊤) (k : y < ⊤) : merge e S f x y < ⊤ := by
  have b {t : L} (i : ¬ e ≤ t) : t < ⊤ :=
    lt_top_iff_ne_top.mpr fun l => i (le_top.trans l.ge)
  by_cases l : e ≤ x
  · by_cases r : e ≤ y
    · rw [merge_high l r]
      rcases l.eq_or_lt with u|u
      · rw [← u,h.unit y r]
        exact k
      rcases r.eq_or_lt with w|w
      · rw [← w,h.right l]
        exact j
      exact v x y ⟨u,j⟩ ⟨w,k⟩
    rw [merge_left l r]
    exact b (act_out q r)
  by_cases r : e ≤ y
  · rw [merge_right l r]
    exact b (act_out q l)
  rw [merge_zero l r]
  exact a.1.trans a.2

theorem crown_valid (a : middle e) (u : Uni e U)
    (v : ∀ {x y}, x < ⊤ → y < ⊤ → U x y < ⊤) : Uni e (crown U) := by
  have p : Neutral univ e U := u
  refine ⟨⟨⟨fun _ _ _ _ => trivial,?_,?_⟩,?_⟩,trivial,?_⟩
  · intro x _ y _
    simp only [crown,p.comm x trivial y trivial,or_comm]
  · intro x _ y _ z _
    by_cases i : x = ⊤
    · simp [crown,i]
    by_cases j : y = ⊤
    · simp [crown,j]
    by_cases k : z = ⊤
    · simp [crown,k]
    have l := (v (lt_top_iff_ne_top.mpr i) (lt_top_iff_ne_top.mpr j)).ne
    have r := (v (lt_top_iff_ne_top.mpr j) (lt_top_iff_ne_top.mpr k)).ne
    simpa [crown,i,j,k,l,r] using p.assoc x trivial y trivial z trivial
  · intro x _ y _ z _ l
    by_cases i : x = ⊤
    · simp [crown,i]
    by_cases k : z = ⊤
    · simp [crown,k]
    have j : y ≠ ⊤ := (lt_of_le_of_lt l (lt_top_iff_ne_top.mpr k)).ne
    simpa [crown,i,j,k] using p.inc x trivial y trivial z trivial l
  intro x _
  by_cases i : x = ⊤
  · simp [crown,i]
  simp [crown,i,a.2.ne,p.unit x trivial]

theorem short_needed (a : middle e) (u : Uni e (capCon e S c d)) : short e S := by
  intro x y i j
  apply lt_top_iff_ne_top.mpr
  intro bad
  have p : Neutral univ e (capCon e S c d) := u
  have r := p.assoc ⊥ trivial x trivial y trivial
  have b := (a.1.trans a.2).ne
  have l (z : L) (k : StrictHi e z) : capCon e S c d ⊥ z = ⊥ := by
    simp [capCon,crown,b,k.2.ne,con_bot a.1 k.1.le]
  have h : capCon e S c d x y = ⊤ := by
    simp [capCon,crown,i.2.ne,j.2.ne,con,merge_high i.1.le j.1.le,bad]
  rw [l x i,l y j,h] at r
  exact b (r.trans (by simp [capCon,crown]))

theorem crown_needed (a : middle e) (u : Uni e (capCon e S c d))
    (w : ∃ t, StrictHi e t) : avoids e c d := by
  obtain ⟨t,i⟩ := w
  apply avoids_of
  intro x o z
  have j : x ≠ ⊤ := fun l => o (le_top.trans l.ge)
  have l : capCon e S c d x t = liftAt e c d x := by
    simp [capCon,crown,j,i.2.ne,con_mixed o i.1]
  rw [← l]
  exact cause u z
    (by simp [capCon,crown,j,con,merge_zero o o])
    (by simp [capCon,crown,(a.1.trans a.2).ne,i.2.ne,con_bot a.1 i.1.le])

def crownLaw (e : L) (S : Bin L) (U : Bin L) (K : Prop) :=
  (K → (Uni e U ↔ short e S)) ∧
    ((∃ t, StrictHi e t) → (Uni e U ↔ short e S ∧ K))

def floorLaw (e : L) (T : Bin L) (U : Bin L) (K : Prop) :=
  (K → (Uni e U ↔ long e T)) ∧
    ((∃ t, StrictLo e t) → (Uni e U ↔ long e T ∧ K))

theorem cap_criterion (a : middle e) (h : Neutral (High e) e S) (p : Closing c) (q : Closing d)
    (r : comparable e c d) : crownLaw e S (capCon e S c d) (avoids e c d) := by
  have l (k : avoids e c d) (i : short e S) : Uni e (capCon e S c d) :=
    crown_valid a ((con_criterion a h p q r).mpr k) (fun g j => con_short a h (lift_safe p q r k) i g j)
  exact ⟨fun k => ⟨short_needed a,l k⟩,fun w =>
    ⟨fun u => ⟨short_needed a u,crown_needed a u w⟩,fun i => l i.2 i.1⟩⟩

def thinBelow (e : L) :=
  (small (StrictLo e) ∧ small (sideways e)) ∨ (anti (StrictLo e) ∧ anti (sideways e))

def thinAbove (e : L) :=
  (small (StrictHi e) ∧ small (sideways e)) ∨ (anti (StrictHi e) ∧ anti (sideways e))

theorem thin_flip (i : thinAbove e) : thinBelow (L:=Lᵒᵈ) e := by
  rcases i with ⟨p,⟨x,h⟩⟩|⟨p,h⟩
  · exact .inl ⟨small_flip p,x,fun y j => h y j.symm⟩
  exact .inr ⟨lower_flip p,fun x y k j n => (h x y k.symm j.symm n).symm⟩

theorem cap_minOne (a : middle e) (p : Closing c) (q : Closing d)
    (r : comparable e c d) (u : Uni e (capCon e S c d)) (s : thinBelow e) :
    minOne e (capCon e S c d) := by
  refine ⟨u,?_,fun y _ => by simp [capCon,crown]⟩
  intro x y i j
  have t : y ≠ ⊤ := fun l => j (le_top.trans l.ge)
  have k := lift_safe p q r (crown_needed a u ⟨x,i⟩)
  have l : anti (StrictLo e) ∧ anti (sideways e) :=
    s.elim (fun m => ⟨m.1.anti,m.2.anti⟩) id
  rw [capCon,crown,ite_eq_right (not_or.mpr ⟨i.2.ne,t⟩),con,merge_left i.1.le j,act,
    ite_eq_right i.1.ne']
  by_cases b : y ≤ e
  · exact fixed_low l.1 k (lt_of_le_not_ge b j)
  exact fixed_side l.2 k ⟨b,j⟩

def diagonalHyp (e : L) : Prop :=
  (small (StrictLo e) ∧ small (sideways e)) ∨
    ((∀ x y, StrictLo e x → StrictLo e y → sideways x y) ∧
     (∀ x y, sideways e x → sideways e y → sideways x y))

theorem literal_implies_thin (p : diagonalHyp e) : thinBelow e := by
  rcases p with v|⟨v,w⟩
  · exact .inl v
  exact .inr ⟨fun x y hx hy _ => v x y hx hy,fun x y hx hy _ => w x y hx hy⟩

-- [REPAIR] SAFE_GENERALIZATION: the cited nonempty case treats the sets as antichains.
-- Include the literal all-pairs reading as well as pairwise incomparability of distinct elements.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d → Uni e (capCon e S c d) →
      (diagonalHyp e ∨ thinBelow e) → minOne e (capCon e S c d)

theorem prove_claim_1 : claim_1 := by
  intro L _ _ e a S _ c d p q r u s
  exact cap_minOne a p q r u (s.elim literal_implies_thin id)

/- Specializing the first closure to id as required immediately before
   Proposition 3.8 recovers the lower input in both mixed rectangles. -/
theorem mixed_rectangles (a : StrictLo e x) (b : StrictHi e y) :
    capCon e S id d x y = x ∧ capCon e S id d y x = x := by
  have t := (a.2.trans b.1).trans b.2
  have v : liftAt e id d x = x := by
    rw [liftAt,ite_eq_right a.1.ne',ite_eq_left a.2.le,id_eq,inf_eq_left.mpr le_sup_left]
  constructor
  · rw [capCon,crown,ite_eq_right (not_or.mpr ⟨t.ne,b.2.ne⟩),con,merge_right a.2.not_ge b.1.le,
       act,ite_eq_right b.1.ne',v]
  rw [capCon,crown,ite_eq_right (not_or.mpr ⟨b.2.ne,t.ne⟩),con,merge_left b.1.le a.2.not_ge,
    act,ite_eq_right b.1.ne',v]

-- [REPAIR] TYPO_FIX: L1461 repeats the upper interval. Use (e,1) × (0,e) for the transposed row,
-- as in the identity specialization L1451 of Theorem 3.3 (L1178-1179). Neither biconditional changes.
def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ d : L → L, Closing d →
      crownLaw e S (capCon e S id d) (∀ x, sideways e x → ¬ e ≤ d x)

theorem prove_claim_2 : claim_2 := by
  intro L _ _ e a S h d q
  have k := cap_criterion a h closed_id q (fun x _ => q.ext x)
  have w : avoids e id d ↔ (∀ x, sideways e x → ¬ e ≤ d x) :=
    ⟨fun p => p.2,fun p => ⟨fun _ t => t.2.not_ge,p⟩⟩
  exact (congrArg (crownLaw e S (capCon e S id d)) (propext w)) ▸ k

end Audit.A9795
