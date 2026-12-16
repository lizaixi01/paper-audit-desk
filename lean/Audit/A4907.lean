import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907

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

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (c : L → L), Closing c → Monotone c

theorem prove_claim_1 : claim_1 := by
  intro L _ _ c h
  exact h.mono

def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (d : L → L), Inside d → Monotone d

theorem prove_claim_2 : claim_2 := by
  intro L _ _ d h x y i
  exact Closing.mono (L:=Lᵒᵈ) h (a:=y) (b:=x) i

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

def claim_3 : Prop :=
  ∀ (X : Type) (n : ℕ) (A : Fin n → Set X) (P : Bin X),
    (∀ x y, P x y = P y x) →
    (grouped P ({t | ∃ i, t ∈ A i}) ({t | ∃ i, t ∈ A i}) ({t | ∃ i, t ∈ A i}) ↔
      (∀ i j k, i < j → j < k → alt P (A i) (A j) (A k)) ∧
      (∀ i j, i < j → grouped P (A i) (A i) (A j)) ∧
      (∀ i j, i < j → grouped P (A i) (A j) (A j)) ∧
      ∀ i, grouped P (A i) (A i) (A i))

theorem prove_claim_3 : claim_3 := by
  intro X n A P s
  constructor
  · intro h
    have f (i j k) : grouped P (A i) (A j) (A k) :=
      fun x l y u z w => h x (⟨i,l⟩) y (⟨j,u⟩) z (⟨k,w⟩)
    refine ⟨?_,fun i j _ => f i i j,fun i j _ => f i j j,fun i => f i i i⟩
    intro i j k _ _ x a y b z c
    refine ⟨(f i j k x a y b z c).symm.trans (s _ _),?_⟩
    rw [← f i j k x a y b z c,s y z,f i k j x a z c y b,s x z]
  rintro ⟨m,u,v,w⟩ x a y b z c
  exact (assoc_partition X n A P s m (fun i j h => (u i j h).twiceLeft s)
    (fun i j h => (v i j h).twiceRight s) (fun i => (w i).twiceLeft s) x a y b z c).symm

theorem Closing.absorb (p : Closing c) (h : x ≤ y) : c (c x ⊓ y) = c x := by
  exact le_antisymm ((p.mono inf_le_left).trans (p.idem x).le) (p.mono (le_inf (p.ext _) h))

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (c : L → L), Closing c →
    ∀ x y, x ≤ y → c (c x ⊓ y) = c x

theorem prove_claim_4 : claim_4 := by
  intro L _ _ c h x y k
  exact h.absorb k

def claim_5 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (d : L → L), Inside d →
    ∀ x y, y ≤ x → d (d x ⊔ y) = d x

theorem prove_claim_5 : claim_5 := by
  intro L _ _ d h x y k
  exact Closing.absorb (L:=Lᵒᵈ) h (x:=x) (y:=y) k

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

def claim_6 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d →
      (Uni e (con e S c d) ↔ avoids e c d)

theorem prove_claim_6 : claim_6 := by
  intro L _ _ e a S h c d p q r
  exact con_criterion a h p q r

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

def claim_7 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d → Uni e (con e S c d) →
      (small (StrictLo e) ∨ anti (StrictLo e)) → minStar e (con e S c d)

theorem prove_claim_7 : claim_7 := by
  intro L _ _ e a S h c d p q r u z
  exact con_minStar a h p q r u z

def avoidsOne (e : L) (c : L → L) :=
  ∀ x, sideways e x ∨ StrictLo e x → ¬ e ≤ c x

theorem avoids_iff : avoids e c c ↔ avoidsOne e c := by
  exact ⟨fun h x q => q.elim (h.2 x) (h.1 x),
    fun h => ⟨fun x i => h x (.inr i),fun x i => h x (.inl i)⟩⟩

def claim_8 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ c : L → L, Closing c →
      (Uni e (con e S c c) ↔ avoidsOne e c)

theorem prove_claim_8 : claim_8 := by
  intro L _ _ e a S h c p
  exact (con_criterion a h p p (fun _ _ => le_rfl)).trans avoids_iff

def claim_9 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      (Uni e (normCon e T c d) ↔ belowAvoid e c d)

theorem prove_claim_9 : claim_9 := by
  intro L _ _ e a T h c d p q r
  exact dualUni.trans ((con_criterion (centerDual a) h.flip p q r).trans avoidDual)

theorem star_flip {Z : Type} [PartialOrder Z] {e : Z} {U : Bin Z} :
    minStar (Y:=Zᵒᵈ) e U ↔ maxStar e U :=
  ⟨fun h => ⟨dualUni.mpr h.1,fun x y i j => h.2 x y i j⟩,
    fun h => ⟨dualUni.mp h.1,fun x y i j => h.2 x y i j⟩⟩

theorem lower_flip : anti (StrictHi e) → anti (Y:=Lᵒᵈ) (StrictLo (L:=Lᵒᵈ) e) :=
  fun h x y i j n => (h x y i.symm j.symm n).symm

theorem small_flip : small (StrictHi e) → small (Y:=Lᵒᵈ) (StrictLo (L:=Lᵒᵈ) e) := by
  rintro ⟨x,h⟩
  exact ⟨x,fun y i => h y i.symm⟩

def claim_10 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      Uni e (normCon e T c d) → (small (StrictHi e) ∨ anti (StrictHi e)) →
      maxStar e (normCon e T c d)

theorem prove_claim_10 : claim_10 := by
  intro L _ _ e a T h c d p q r u z
  exact star_flip.mp (con_minStar (centerDual a) h.flip p q r (dualUni.mp u)
    (z.imp small_flip lower_flip))

def claim_11 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T → ∀ c : L → L, Inside c →
      (Uni e (normCon e T c c) ↔ ∀ x, sideways e x ∨ StrictHi e x → ¬ c x ≤ e)

theorem prove_claim_11 : claim_11 := by
  intro L _ _ e a T h c p
  refine (prove_claim_9 L e a T h c c p p fun _ _ => le_rfl).trans ?_
  exact ⟨fun k x i => i.elim (k.1 x) (k.2 x),
    fun k => ⟨fun x i => k x (.inl i),fun x i => k x (.inr i)⟩⟩

def claim_12 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T → ∀ d : L → L, Inside d →
      (Uni e (normCon e T id d) ↔ ∀ x, sideways e x → ¬ d x ≤ e)

theorem prove_claim_12 : claim_12 := by
  intro L _ _ e a T h d q
  refine (prove_claim_9 L e a T h id d (closed_id (L:=Lᵒᵈ)) q (fun x _ => q.ext x)).trans ?_
  exact ⟨fun k => k.1,fun k => ⟨k,fun _ i => i.1.not_ge⟩⟩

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

def claim_13 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d →
      crownLaw e S (capCon e S c d) (avoids e c d)

theorem prove_claim_13 : claim_13 := by
  intro L _ _ e a S h c d p q r
  exact cap_criterion a h p q r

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

def claim_14 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d → Uni e (capCon e S c d) →
      thinBelow e → minOne e (capCon e S c d)

theorem prove_claim_14 : claim_14 := by
  intro L _ _ e a S _ c d p q r u s
  exact cap_minOne a p q r u s

def claim_15 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ c : L → L, Closing c →
      crownLaw e S (capCon e S c c) (avoidsOne e c)

theorem prove_claim_15 : claim_15 := by
  intro L _ _ e a S h c p
  simpa only [avoids_iff] using cap_criterion a h p p (fun _ _ => le_rfl)

noncomputable def printed38 (e : L) (S : Bin L) (d : L → L) (x y : L) : L :=
  if (e ≤ x ∧ x < ⊤) ∧ e ≤ y ∧ y < ⊤ then S x y
  else if ((x < e ∨ sideways e x) ∧ y = e) ∨ (StrictLo e x ∧ StrictHi e y) then x
  else if (x = e ∧ (y < e ∨ sideways e y)) ∨ (StrictHi e x ∧ StrictHi e y) then y
  else if sideways e x ∧ StrictHi e y then d x ⊓ (x ⊔ e)
  else if StrictHi e x ∧ sideways e y then d y ⊓ (y ⊔ e)
  else if x = ⊤ ∨ y = ⊤ then ⊤ else ⊥

abbrev Five := Fin 5

theorem five_center : middle (2 : Five) := by
  unfold middle
  decide

theorem five_only (x : Five) (i : StrictHi 2 x) : x = 3 := by
  have t : ∀ j : Fin 5, (2:Fin 5) < j → j < 4 → j = 3 := by decide
  exact t x i.1 i.2

theorem five_short : short (2 : Five) (fun x y => x ⊔ y) := by
  intro x y i j
  rw [five_only x i,five_only y j]
  decide

theorem five_overlap (x y : Five) (i : StrictHi 2 x) (j : StrictHi 2 y) :
    x ⊔ y = y := by rw [five_only x i,five_only y j,sup_idem]

theorem five_values :
    printed38 (2 : Five) (fun x y => x ⊔ y) id 1 3 = 1 ∧
    printed38 (2 : Five) (fun x y => x ⊔ y) id 3 1 = 0 := by
  have a : StrictLo (2:Five) 1 := by unfold StrictLo; decide
  have b : StrictHi (2:Five) 3 := by unfold StrictHi; decide
  have c : ¬ StrictHi (2:Five) 1 := fun i => a.2.not_ge i.1.le
  have d : ¬ StrictLo (2:Five) 3 := fun i => b.1.not_ge i.2.le
  have u : ¬ sideways (2:Five) 1 := fun i => i.1 a.2.le
  have v : ¬ sideways (2:Five) 3 := fun i => i.2 b.1.le
  have n : (1:Five) ≠ ⊤ := by decide
  simp [printed38,a,b,a.2.not_ge,c,d,u,v,b.2.ne,n,b.1.ne',a.2.ne]
  rfl

theorem five_fail :
    ¬Uni 2 (printed38 (2:Five) (fun x y => x ⊔ y) id) := by
  intro h
  have t : Neutral univ 2 (printed38 (2:Five) (fun x y => x ⊔ y) id) := h
  have q := t.comm 1 trivial 3 trivial
  rw [five_values.1,five_values.2] at q
  exact (by decide : (1:Five) ≠ 0) q

def claim_16 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ d : L → L, Closing d →
      crownLaw e S (printed38 e S d) (∀ x, sideways e x → ¬ e ≤ d x)

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  have a := h Five 2 five_center _ (join_neutral 2) id closed_id
  exact five_fail ((a.1 (fun _ i => i.2)).mpr five_short)

theorem five_fails_both :
    let S : Bin Five := fun x y => x ⊔ y
    let U := printed38 2 S id
    let K := ∀ x, sideways (2:Five) x → ¬ (2:Five) ≤ id x
    (∀ x y, StrictHi 2 x → StrictHi 2 y → S x y = y) ∧
    ¬ (K → (Uni 2 U ↔ short 2 S)) ∧
    ¬ ((∃ t, StrictHi (2:Five) t) → (Uni 2 U ↔ short 2 S ∧ K)) := by
  have k (x : Five) (i : sideways 2 x) : ¬(2:Five) ≤ id x := i.2
  have j : StrictHi (2:Five) 3 := by unfold StrictHi; decide
  exact ⟨five_overlap,fun h => five_fail ((h k).mpr five_short),
    fun h => five_fail ((h ⟨3,j⟩).mpr ⟨five_short,k⟩)⟩

noncomputable abbrev floorCon (e : L) (T : Bin L) (c d : L → L) : Bin L :=
  capCon (L:=Lᵒᵈ) e T c d

theorem crown_flip {K : Prop} : crownLaw (L:=Lᵒᵈ) e T U K ↔ floorLaw e T U K := by
  have v : short (L:=Lᵒᵈ) e T ↔ long e T :=
    ⟨fun h x y i j => h x y i.symm j.symm,fun h x y i j => h x y i.symm j.symm⟩
  have b : (∃ t, StrictHi (L:=Lᵒᵈ) e t) ↔ (∃ t, StrictLo e t) :=
    ⟨fun ⟨t,i⟩ => ⟨t,i.symm⟩,fun ⟨t,i⟩ => ⟨t,i.symm⟩⟩
  unfold crownLaw floorLaw
  rw [v,b,← dualUni (e:=e) (U:=U)]

def claim_17 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      floorLaw e T (floorCon e T c d) (belowAvoid e c d)

theorem prove_claim_17 : claim_17 := by
  intro L _ _ e a T h c d p q r
  rw [← avoidDual]
  exact crown_flip.mp (cap_criterion (centerDual a) h.flip p q r)

def claim_18 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      Uni e (floorCon e T c d) → thinAbove e → maxZero e (floorCon e T c d)

theorem prove_claim_18 : claim_18 := by
  intro L _ _ e a T _ c d p q r u s
  have m : Uni (X:=Lᵒᵈ) e (capCon (L:=Lᵒᵈ) e T c d) := dualUni.mp u
  obtain ⟨_,k,j⟩ := cap_minOne (L:=Lᵒᵈ) (centerDual a) p q r m (thin_flip s)
  exact ⟨u,fun x y i z => k x y i.symm z,j⟩

def claim_19 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T → ∀ c : L → L, Inside c →
      floorLaw e T (floorCon e T c c) (∀ x, sideways e x ∨ StrictHi e x → ¬ c x ≤ e)

theorem prove_claim_19 : claim_19 := by
  intro L _ _ e a T h c p
  have l : belowAvoid e c c ↔ (∀ x, sideways e x ∨ StrictHi e x → ¬ c x ≤ e) :=
    ⟨fun k x i => i.elim (k.1 x) (k.2 x),fun k => ⟨fun x i => k x (.inl i),fun x i => k x (.inr i)⟩⟩
  rw [← l]
  exact prove_claim_17 L e a T h c c p p fun _ _ => le_rfl

def claim_20 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T → ∀ d : L → L, Inside d →
      floorLaw e T (floorCon e T id d) (∀ x, sideways e x → ¬ d x ≤ e)

theorem prove_claim_20 : claim_20 := by
  intro L _ _ e a T h d q
  have l : belowAvoid e id d ↔ (∀ x, sideways e x → ¬ d x ≤ e) :=
    ⟨fun k => k.1,fun k => ⟨k,fun _ i => i.1.not_ge⟩⟩
  rw [← l]
  exact prove_claim_17 L e a T h id d (closed_id (L:=Lᵒᵈ)) q fun x _ => q.ext x


def claim_21 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e → ∀ U : Bin L,
    ((maxZone e U ∨ minReverse e U) → maxStar e U) ∧
    ((minZone e U ∨ maxReverse e U) → minStar e U)

theorem prove_claim_21 : claim_21 := by
  intro L _ _ e _ U
  constructor
  · rintro (⟨p,h⟩|⟨p,h⟩)
    · exact ⟨p,fun x y i j => h x y i j.not_ge⟩
    have v : Neutral univ e U := p
    exact ⟨p,fun x y i j => (v.comm x trivial y trivial).trans (h y x j i.not_ge)⟩
  rintro (⟨p,h⟩|⟨p,h⟩)
  · exact ⟨p,fun x y i j => h x y i j.not_ge⟩
  have v : Neutral univ e U := p
  exact ⟨p,fun x y i j => (v.comm x trivial y trivial).trans (h y x j i.not_ge)⟩

noncomputable def panel (e : L) (S : Bin L) (c d : L → L) (x y : L) : L :=
  if e < x ∧ e < y then S x y
  else if x = e ∧ y = e then e
  else if (x ≠ ⊥ ∧ x ≠ e) ∧ y = e then x
  else if x = e ∧ (y ≠ ⊥ ∧ y ≠ e) then y
  else if StrictLo e x ∧ e < y then c x ⊓ (x ⊔ e)
  else if e < x ∧ StrictLo e y then c y ⊓ (y ⊔ e)
  else if sideways e x ∧ e < y then d x ⊓ (x ⊔ e)
  else if e < x ∧ sideways e y then d y ⊓ (y ⊔ e)
  else ⊥

theorem panel_mixed (a : middle e) (h : e < x) (k : ¬ e ≤ y) :
    panel e S c d x y = liftAt e c d y ∧ panel e S c d y x = liftAt e c d y := by
  have l : ¬ e < y := fun i => k i.le
  have r : y ≠ e := fun i => k i.ge
  by_cases v : y = ⊥
  · subst y
    simp [panel,liftAt,StrictLo,sideways,a.1.not_ge,h.ne',h.le,l,r]
  by_cases t : y ≤ e
  · have i : StrictLo e y := ⟨bot_lt_iff_ne_bot.mpr v,lt_of_le_not_ge t k⟩
    simp [panel,liftAt,h,h.ne',l,i,r,v,t]
  have i : ¬ StrictLo e y := fun j => t j.2.le
  have m : sideways e y := ⟨t,k⟩
  simp [panel,liftAt,h,h.ne',l,i,m,r,v,t]

theorem panel_unit (e : L) (S : Bin L) (c d : L → L) (x : L) :
    panel e S c d x e = x ∧ panel e S c d e x = x := by
  by_cases b : x = ⊥
  · subst x
    by_cases i : e = ⊥
    · simp [panel,i]
    simp [panel,StrictLo,sideways,i,Ne.symm i]
  by_cases j : x = e
  · simp [panel,j]
  simp [panel,j,b]

theorem panel_eq (a : middle e) (h : Neutral (High e) e S) :
    con e S c d = panel e S c d := by
  funext x y
  by_cases i : e ≤ x
  · rcases i.eq_or_lt with rfl|u
    · exact (merge_unit h _ _).trans (panel_unit _ _ _ _ _).2.symm
    by_cases j : e ≤ y
    · rcases j.eq_or_lt with rfl|v
      · rw [con,merge_sym h,merge_unit h,(panel_unit _ _ _ _ _).1]
      rw [con,merge_high u.le v.le]
      simp [panel,u,v]
    rw [con,merge_left u.le j,act,ite_eq_right u.ne']
    exact (panel_mixed a u j).1.symm
  by_cases j : e ≤ y
  · rcases j.eq_or_lt with rfl|v
    · rw [con,merge_sym h,merge_unit h,(panel_unit _ _ _ _ _).1]
    rw [con,merge_right i v.le,act,ite_eq_right v.ne']
    exact (panel_mixed a v i).2.symm
  have l : ¬ e < x := fun k => i k.le
  have z : ¬ e < y := fun k => j k.le
  have k : x ≠ e := fun t => i t.ge
  have g : y ≠ e := fun t => j t.ge
  simp [con,merge_zero i j,panel,l,z,k,g]

def claim_22 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d → Uni e (con e S c d) →
      con e S c d = panel e S c d

theorem prove_claim_22 : claim_22 := by
  intro L _ _ e a S h c d _ _ _ _
  exact panel_eq a h

def claim_23 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      Uni e (normCon e T c d) → normCon e T c d = panel (L:=Lᵒᵈ) e T c d

theorem prove_claim_23 : claim_23 := by
  intro L _ _ e a T h c d _ _ _ _
  exact panel_eq (centerDual a) h.flip

noncomputable def old (e : L) (S : Bin L) (x y : L) : L :=
  if e ≤ x then (if e ≤ y then S x y else y)
  else if e ≤ y then x else ⊥

theorem old_eq (e : L) (S : Bin L) : con e S id id = old e S := by
  have f (x : L) : liftAt e id id x = x := by
    by_cases b : x = ⊥
    · simp [b,lift_bot]
    simp [liftAt,b]
  funext x y
  simp [con,merge,act,f,old]

theorem old_good (a : middle e) (h : Neutral (High e) e S) :
    Uni e (con e S id id) :=
  (prove_claim_8 L e a S h id closed_id).mpr
    (fun _ i => i.elim (fun j => j.2) (fun j => j.2.not_ge))

def claim_24 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
      (∀ x, sideways e x ∨ StrictLo e x → id x ⊓ (x ⊔ e) = x ∧ ¬ e ≤ id x) ∧
      Uni e (con e S id id) ∧ con e S id id = old e S

theorem prove_claim_24 : claim_24 := by
  intro L _ _ e a S h
  exact ⟨fun x i => ⟨inf_eq_left.mpr le_sup_left,i.elim (fun j => j.2) (fun j => j.2.not_ge)⟩,
    old_good a h,old_eq e S⟩

theorem con_id_first (h : x < e) : liftAt e id d x = x := by
  by_cases b : x = ⊥
  · simp [b,lift_bot]
  simp [liftAt,h.le,b]

theorem allowed_low (u : Uni e (con e S id d)) : minStar e (con e S id d) := by
  refine ⟨u,fun x y i j => ?_⟩
  rw [con,merge_left i.le j.not_ge,act,ite_eq_right i.ne',con_id_first j]

def claim_25 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ d : L → L, Closing d →
      (Uni e (con e S id d) ↔ ∀ x, sideways e x → ¬ e ≤ d x) ∧
      (Uni e (con e S id d) → minStar e (con e S id d))

theorem prove_claim_25 : claim_25 := by
  intro L _ _ e a S h d p
  refine ⟨(con_criterion a h closed_id p (fun x _ => p.ext x)).trans ?_,allowed_low⟩
  exact ⟨fun k => k.2,fun k => ⟨fun _ j => j.2.not_ge,k⟩⟩

def claim_26 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
      (∀ x, sideways e x ∨ StrictHi e x → id x ⊔ (x ⊓ e) = x ∧ ¬ id x ≤ e) ∧
      Uni e (normCon e T id id) ∧ normCon e T id id = old (L:=Lᵒᵈ) e T

theorem prove_claim_26 : claim_26 := by
  intro L _ _ e a T h
  obtain ⟨v,j,k⟩ := prove_claim_24 Lᵒᵈ e (centerDual a) T h.flip
  exact ⟨fun x i => v x (i.imp And.symm And.symm),dualUni.mpr j,k⟩

def claim_27 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T → ∀ d : L → L, Inside d →
      Uni e (normCon e T id d) → maxStar e (normCon e T id d)

theorem prove_claim_27 : claim_27 := by
  intro L _ _ e _ T _ d _ p
  exact star_flip.mp (allowed_low (L:=Lᵒᵈ) (e:=e) (S:=T) (d:=d) (dualUni.mp p))

def claim_28 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T → ∀ d : L → L, Inside d →
      Uni e (normCon e T id d) → ¬(maxZone e (normCon e T id d) ∨ minReverse e (normCon e T id d))

theorem old_zone (a : middle e) (h : Neutral (High e) e S) : minZone e (con e S id id) := by
  refine ⟨old_good a h,fun x y i j => ?_⟩
  rw [old_eq]
  simp [old,i.le,j]

theorem refute_claim_28 : ¬claim_28 := by
  intro h
  let T : Bin Five := fun x y => x ⊓ y
  have p := old_zone (centerDual five_center) (join_neutral (L:=Fiveᵒᵈ) (2:Five))
  have u : Uni 2 (normCon 2 T id id) := dualUni.mpr p.1
  apply h Five 2 five_center T (meet_neutral 2) id (closed_id (L:=Fiveᵒᵈ)) u
  exact .inl ⟨u,fun x y i j => p.2 x y i j⟩

def claim_29 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d →
      Uni e (capCon e S c d) → capCon e S c d = crown (panel e S c d)

theorem prove_claim_29 : claim_29 := by
  intro L _ _ e a S h c d _ _ _ _
  exact congrArg crown (panel_eq a h)

def claim_30 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (T : Bin L), Neutral (Low e) e T →
    ∀ c d : L → L, Inside c → Inside d → (∀ x, ¬ x ≤ e → d x ≤ c x) →
      Uni e (floorCon e T c d) → floorCon e T c d = crown (L:=Lᵒᵈ) (panel (L:=Lᵒᵈ) e T c d)

theorem prove_claim_30 : claim_30 := by
  intro L _ _ e a T h c d _ _ _ _
  exact congrArg (crown (L:=Lᵒᵈ)) (panel_eq (centerDual a) h.flip)

def claim_31 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S →
    ∀ c d : L → L, Closing c → Closing d → comparable e c d → Uni e (con e S c d) →
      (∀ x y, x < e → y < e → con e S c d x y = ⊥) ∧
      Neutral (Low e) e (con e S c d) ∧
      ∀ T : Bin L, Neutral (Low e) e T → ∀ x y, x ≤ e → y ≤ e → con e S c d x y ≤ T x y

theorem prove_claim_31 : claim_31 := by
  intro L _ _ e _ S _ c d _ _ _ u
  have a : Neutral univ e (con e S c d) := u
  refine ⟨fun _ _ i j => merge_zero i.not_ge j.not_ge,?_,?_⟩
  · apply a.restrict (subset_univ _) le_rfl
    intro x i y j
    exact (a.inc x trivial y trivial e trivial j).trans ((a.right trivial).le.trans i)
  intro T v x y i j
  rcases i.eq_or_lt with rfl|l
  · rw [a.unit y trivial,v.unit y j]
  rcases j.eq_or_lt with rfl|k
  · rw [a.right trivial,v.right i]
  rw [con,merge_zero l.not_ge k.not_ge]
  exact bot_le

structure Chart (n : ℕ) where
  base : Fin n
  peak : Fin n
  le : Fin n → Fin n → Bool
  j : Bin (Fin n)
  m : Bin (Fin n)
  single : ∀ x, le x x ∧ le base x ∧ le x peak
  pairs : ∀ x y, (le x y → le y x → x = y) ∧
    le x (j x y) ∧ le y (j x y) ∧ le (m x y) x ∧ le (m x y) y
  trans : ∀ x y z, le x y → le y z → le x z
  upper : ∀ x y z, le x z → le y z → le (j x y) z
  lower : ∀ x y z, le x y → le x z → le x (m y z)

variable {N : ℕ}

structure Dot (M : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {M : Chart N}

theorem dot_inj : Function.Injective (Dot.id (M:=M)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot M) where
  le x y := M.le x.id y.id
  le_refl x := (M.single _).1
  le_trans _ _ _ := M.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((M.pairs _ _).1 h g)
  sup x y := ⟨M.j x.id y.id⟩
  le_sup_left _ _ := (M.pairs _ _).2.1
  le_sup_right _ _ := (M.pairs _ _).2.2.1
  sup_le _ _ _ := M.upper _ _ _
  inf x y := ⟨M.m x.id y.id⟩
  inf_le_left _ _ := (M.pairs _ _).2.2.2.1
  inf_le_right _ _ := (M.pairs _ _).2.2.2.2
  le_inf _ _ _ := M.lower _ _ _

instance chartBounds : BoundedOrder (Dot M) where
  top := ⟨M.peak⟩
  bot := ⟨M.base⟩
  le_top _ := (M.single _).2.2
  bot_le _ := (M.single _).2.1


def op (M : Chart N) (p : Bin (Fin N)) (x y : Dot M) : Dot M := ⟨p x.id y.id⟩

def tr (M : Chart N) (p : Fin N → Fin N) (x : Dot M) : Dot M := ⟨p x.id⟩

theorem tr_closing {p : Fin N → Fin N}
    (a : ∀ i, M.le i (p i) ∧ p (p i) = p i)
    (b : ∀ i j, p (M.j i j) = M.j (p i) (p j)) :
    Closing (tr M p) := ⟨fun x => (a x.id).1,fun x y => dot_inj (b x.id y.id),fun x => dot_inj (a x.id).2⟩

theorem tr_avoids {p q : Fin N → Fin N} {i : Fin N}
    (l : ∀ j, j ≠ M.base → j ≠ i → M.le j i → ¬M.le i (p j))
    (s : ∀ j, ¬M.le j i → ¬M.le i j → ¬M.le i (q j)) :
    avoids (⟨i⟩ : Dot M) (tr M p) (tr M q) := by
  refine ⟨fun x h => ?_,fun x h => s x.id h.1 h.2⟩
  exact l x.id (fun v => h.1.ne' (dot_inj v)) (fun v => h.2.ne (dot_inj v)) h.2.le

def liftCode (M : Chart N) (i : Fin N) (p q : Fin N → Fin N) (x : Fin N) :=
  if x = M.base then M.base else M.m (if M.le x i then p x else q x) (M.j x i)

def conCode (M : Chart N) (i : Fin N) (p q : Fin N → Fin N) (x y : Fin N) :=
  if M.le i x then
    (if M.le i y then M.j x y else if x = i then y else liftCode M i p q y)
  else if M.le i y then (if y = i then x else liftCode M i p q x) else M.base

def capCode (M : Chart N) (i : Fin N) (p q : Fin N → Fin N) (x y : Fin N) :=
  if x = M.peak ∨ y = M.peak then M.peak else conCode M i p q x y

theorem tr_lift (i : Fin N) (p q : Fin N → Fin N) (x : Dot M) :
    (liftAt ⟨i⟩ (tr M p) (tr M q) x).id = liftCode M i p q x.id := by
  have b : x = ⊥ ↔ x.id = M.base := dot_inj.eq_iff.symm
  have l : x ≤ (⟨i⟩ : Dot M) ↔ M.le x.id i := Iff.rfl
  by_cases v : x = ⊥
  · simp [v,lift_bot,liftCode,show (⊥ : Dot M).id = M.base from rfl]
  by_cases j : x ≤ (⟨i⟩ : Dot M) <;> simp only [liftAt,liftCode,← b,← l,v,j,ite_false,ite_true] <;> rfl

theorem tr_con (i : Fin N) (p q : Fin N → Fin N) (x y : Dot M) :
    (con ⟨i⟩ (fun x y => x ⊔ y) (tr M p) (tr M q) x y).id =
      conCode M i p q x.id y.id := by
  have b (z : Dot M) : z = ⟨i⟩ ↔ z.id = i := dot_inj.eq_iff.symm
  have l (z : Dot M) : (⟨i⟩ : Dot M) ≤ z ↔ M.le i z.id := Iff.rfl
  simp only [con,merge,act,conCode,← b,← l,apply_ite Dot.id,tr_lift]
  rfl

theorem tr_cap (i : Fin N) (p q : Fin N → Fin N) (x y : Dot M) :
    (capCon ⟨i⟩ (fun x y => x ⊔ y) (tr M p) (tr M q) x y).id =
      capCode M i p q x.id y.id := by
  have b (z : Dot M) : z = ⊤ ↔ z.id = M.peak := dot_inj.eq_iff.symm
  simp only [capCon,crown,capCode,← b,apply_ite Dot.id,tr_con]
  rfl

/- Fig. 2, indices in table order: 0, a, b, e, m, k, s, n, j, 1. -/
def fig2 : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,782,780,776,1008,928,960,896,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,2,3,8,8,8,8,8,9],
    ![2,2,2,3,8,8,8,8,8,9],
    ![3,3,3,3,8,8,8,8,8,9],
    ![4,8,8,8,4,5,6,7,8,9],
    ![5,8,8,8,5,5,7,7,8,9],
    ![6,8,8,8,6,7,6,7,8,9],
    ![7,8,8,8,7,7,7,7,8,9],
    ![8,8,8,8,8,8,8,8,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,0,0,0,0,1,1],
    ![0,1,2,2,0,0,0,0,2,2],
    ![0,1,2,3,0,0,0,0,3,3],
    ![0,0,0,0,4,4,4,4,4,4],
    ![0,0,0,0,4,5,4,5,5,5],
    ![0,0,0,0,4,4,6,6,6,6],
    ![0,0,0,0,4,5,6,7,7,7],
    ![0,1,2,3,4,5,6,7,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D1 := Dot fig2
def left1 : Fin 10 → Fin 10 := ![0,2,2,3,5,5,7,7,8,9]
def right1 : Fin 10 → Fin 10 := ![5,8,8,8,5,5,7,7,8,9]
def tab1 : Bin (Fin 10) := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,2,2],
    ![0,0,0,2,0,0,0,0,2,2],
    ![0,1,2,3,4,5,6,7,8,9],
    ![0,0,0,4,0,0,0,0,5,5],
    ![0,0,0,5,0,0,0,0,5,5],
    ![0,0,0,6,0,0,0,0,7,7],
    ![0,0,0,7,0,0,0,0,7,7],
    ![0,2,2,8,5,5,7,7,8,9],
    ![0,2,2,9,5,5,7,7,9,9]]

def unit1 : D1 := ⟨3⟩
def table1 := op fig2 tab1
def first1 := tr fig2 left1
def second1 := tr fig2 right1

/- Fig. 3, indices in table order: 0, a, e, m, k, s, n, b, 1. -/
def fig3 : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,390,388,376,336,352,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,2,8,8,8,8,7,8],
    ![2,2,2,8,8,8,8,7,8],
    ![3,8,8,3,4,5,6,8,8],
    ![4,8,8,4,4,6,6,8,8],
    ![5,8,8,5,6,5,6,8,8],
    ![6,8,8,6,6,6,6,8,8],
    ![7,7,7,8,8,8,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,1,0,0,0,0,1,1],
    ![0,1,2,0,0,0,0,2,2],
    ![0,0,0,3,3,3,3,0,3],
    ![0,0,0,3,4,3,4,0,4],
    ![0,0,0,3,3,5,5,0,5],
    ![0,0,0,3,4,5,6,0,6],
    ![0,1,2,0,0,0,0,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D2 := Dot fig3
def left2 : Fin 9 → Fin 9 := ![0,1,2,3,4,5,6,7,8]
def right2 : Fin 9 → Fin 9 := ![4,8,8,4,4,6,6,8,8]
def tab2 : Bin (Fin 9) := ![![0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,0,0,1,1],
    ![0,1,2,3,4,5,6,7,8],
    ![0,0,3,0,0,0,0,4,4],
    ![0,0,4,0,0,0,0,4,4],
    ![0,0,5,0,0,0,0,6,6],
    ![0,0,6,0,0,0,0,6,6],
    ![0,1,7,4,4,6,6,7,8],
    ![0,1,8,4,4,6,6,8,8]]

def unit2 : D2 := ⟨2⟩
def table2 := op fig3 tab2
def first2 := tr fig3 left2
def second2 := tr fig3 right2

/- Fig. 6, indices in table order: 0, r, a, e, l, m, n, b, c, t, 1. -/
def fig6 : Chart 11 where
  base := 0
  peak := 10
  le x y := Nat.testBit (![2047,1934,1932,1544,1392,1376,1344,1408,1280,1536,1024] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10],
    ![1,1,2,3,8,8,8,7,8,9,10],
    ![2,2,2,3,8,8,8,7,8,9,10],
    ![3,3,3,3,10,10,10,10,10,9,10],
    ![4,8,8,10,4,5,6,8,8,10,10],
    ![5,8,8,10,5,5,6,8,8,10,10],
    ![6,8,8,10,6,6,6,8,8,10,10],
    ![7,7,7,10,8,8,8,7,8,10,10],
    ![8,8,8,10,8,8,8,8,8,10,10],
    ![9,9,9,9,10,10,10,10,10,9,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,0,0,0,1,1,1,1],
    ![0,1,2,2,0,0,0,2,2,2,2],
    ![0,1,2,3,0,0,0,2,2,3,3],
    ![0,0,0,0,4,4,4,0,4,0,4],
    ![0,0,0,0,4,5,5,0,5,0,5],
    ![0,0,0,0,4,5,6,0,6,0,6],
    ![0,1,2,2,0,0,0,7,7,2,7],
    ![0,1,2,2,4,5,6,7,8,2,8],
    ![0,1,2,3,0,0,0,2,2,9,9],
    ![0,1,2,3,4,5,6,7,8,9,10]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D3 := Dot fig6
def left3 : Fin 11 → Fin 11 := ![0,2,2,3,6,6,6,8,8,9,10]
def right3 : Fin 11 → Fin 11 := ![2,2,2,3,8,8,8,8,8,9,10]
def tab3 : Bin (Fin 11) := ![![0,0,0,0,0,0,0,0,0,0,10],
    ![0,0,0,1,0,0,0,0,0,2,10],
    ![0,0,0,2,0,0,0,0,0,2,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,0,0,4,0,0,0,0,0,8,10],
    ![0,0,0,5,0,0,0,0,0,8,10],
    ![0,0,0,6,0,0,0,0,0,8,10],
    ![0,0,0,7,0,0,0,0,0,8,10],
    ![0,0,0,8,0,0,0,0,0,8,10],
    ![0,2,2,9,8,8,8,8,8,9,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]

def unit3 : D3 := ⟨3⟩
def table3 := op fig6 tab3
def first3 := tr fig6 left3
def second3 := tr fig6 right3

def pairData (e : L) (c d : L → L) : Prop :=
  middle e ∧ Closing c ∧ Closing d ∧ (∀ x, c x ≤ d x) ∧ avoids e c d

theorem pairData.ordinary (a : pairData e c d) : Uni e (con e (fun x y => x ⊔ y) c d) :=
  (con_criterion a.1 (join_neutral _) a.2.1 a.2.2.1 (fun x _ => a.2.2.2.1 x)).mpr a.2.2.2.2

theorem pairData.capped (a : pairData e c d) (k : short e (fun x y => x ⊔ y)) :
    Uni e (capCon e (fun x y => x ⊔ y) c d) :=
  (((cap_criterion a.1 (join_neutral _) a.2.1 a.2.2.1
    (fun x _ => a.2.2.2.1 x)).1 a.2.2.2.2).mpr k)

theorem tr_pair {p q : Fin N → Fin N} {i : Fin N}
    (j : ¬ M.le i M.base) (k : ¬ M.le M.peak i)
    (a : ∀ x, M.le x (p x) ∧ p (p x) = p x)
    (b : ∀ x y, p (M.j x y) = M.j (p x) (p y))
    (u : ∀ x, M.le x (q x) ∧ q (q x) = q x)
    (v : ∀ x y, q (M.j x y) = M.j (q x) (q y))
    (w : ∀ x, M.le (p x) (q x))
    (l : ∀ t, t ≠ M.base → t ≠ i → M.le t i → ¬M.le i (p t))
    (s : ∀ t, ¬M.le t i → ¬M.le i t → ¬M.le i (q t)) :
    pairData (⟨i⟩ : Dot M) (tr M p) (tr M q) :=
  ⟨⟨lt_of_le_not_ge bot_le j,lt_of_le_not_ge le_top k⟩,
    tr_closing a b, tr_closing u v,fun x => w x.id,tr_avoids l s⟩

theorem tr_short {i : Fin N}
    (l : ∀ x y, M.le i x → x ≠ i → x ≠ M.peak →
      M.le i y → y ≠ i → y ≠ M.peak → M.j x y ≠ M.peak) :
    short (⟨i⟩ : Dot M) (fun x y => x ⊔ y) := by
  intro x y a b
  apply lt_top_iff_ne_top.mpr
  exact fun h => l x.id y.id a.1.le (fun u => a.1.ne' (dot_inj u)) (fun u => a.2.ne (dot_inj u))
    b.1.le (fun u => b.1.ne' (dot_inj u)) (fun u => b.2.ne (dot_inj u)) (congrArg Dot.id h)

theorem tr_standard {p q : Fin N → Fin N} {i : Fin N} {W : Bin (Fin N)}
    (k : ∀ x y, W x y = conCode M i p q x y) :
    op M W = con ⟨i⟩ (fun x y => x ⊔ y) (tr M p) (tr M q) := by
  funext x y
  exact dot_inj ((k x.id y.id).trans (tr_con i p q x y).symm)

theorem tr_crowned {p q : Fin N → Fin N} {i : Fin N} {W : Bin (Fin N)}
    (k : ∀ x y, W x y = capCode M i p q x y) :
    op M W = capCon ⟨i⟩ (fun x y => x ⊔ y) (tr M p) (tr M q) := by
  funext x y
  exact dot_inj ((k x.id y.id).trans (tr_cap i p q x y).symm)

def claim_32 : Prop :=
  pairData unit1 first1 second1 ∧
  Neutral (High unit1) unit1 (fun x y => x ⊔ y) ∧
  table1 = con unit1 (fun x y => x ⊔ y) first1 second1 ∧ Uni unit1 table1

theorem prove_claim_32 : claim_32 := by
  have p : pairData unit1 first1 second1 := by
    unfold unit1 first1 second1
    apply tr_pair <;> decide +kernel
  have h : table1 = con unit1 (fun x y => x ⊔ y) first1 second1 := by
    unfold unit1 first1 second1 table1
    apply tr_standard
    decide +kernel
  exact ⟨p,join_neutral _,h,h.symm ▸ p.ordinary⟩

instance chartDec (x y : Dot M) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (M.le x.id y.id = true))

theorem avoid_classes {x y : L} (k : StrictHi e x) (j : y < e) (z : U x y ≠ y) :
    ¬(minStar e U ∨ minOne e U) := by
  rintro (h|h)
  · exact z (h.2 _ _ k.1 j)
  exact z (h.2.1 _ _ k j.not_ge)

def claim_33 : Prop :=
  let a : D3 := ⟨2⟩
  let b : D3 := ⟨7⟩
  ∃ j : D3, a < unit3 ∧ unit3 < j ∧ table3 j a = b ∧ b ≠ a

theorem refute_claim_33 : ¬claim_33 := by
  rintro ⟨⟨j⟩,_,_,h,_⟩
  have q : ∀ i, tab3 i 2 ≠ 7 := by decide +kernel
  exact q j (congrArg Dot.id h)

def claim_34 : Prop :=
  let a : D1 := ⟨1⟩
  let b : D1 := ⟨2⟩
  let j : D1 := ⟨8⟩
  a < unit1 ∧ StrictHi unit1 j ∧ table1 j a = b ∧ b ≠ a ∧
    ¬(minStar unit1 table1 ∨ minOne unit1 table1)

theorem prove_claim_34 : claim_34 := by
  have a : (⟨1⟩:D1) < unit1 := lt_of_le_not_ge (by rfl) (by decide)
  have j : StrictHi unit1 (⟨8⟩:D1) :=
    ⟨lt_of_le_not_ge (by rfl) (by decide),lt_of_le_not_ge (by rfl) (by decide)⟩
  exact ⟨a,j,rfl,by decide,avoid_classes j a (by decide)⟩

def claim_35 : Prop :=
  let k : D2 := ⟨4⟩
  let cl : D2 → D2 := fun x => x ⊔ k
  middle unit2 ∧ Neutral (High unit2) unit2 (fun x y => x ⊔ y) ∧ Closing cl ∧
    (∀ x, sideways unit2 x → ¬ unit2 ≤ cl x) ∧
    table2 = con unit2 (fun x y => x ⊔ y) id cl ∧ Uni unit2 table2 ∧ minStar unit2 table2

theorem prove_claim_35 : claim_35 := by
  have p : pairData unit2 first2 second2 := by
    unfold unit2 first2 second2
    apply tr_pair <;> decide +kernel
  have h : table2 = con unit2 (fun x y => x ⊔ y) first2 second2 := by
    unfold unit2 first2 second2 table2
    apply tr_standard
    decide +kernel
  have a : first2 = id := by
    have j : ∀ i, left2 i = i := by decide +kernel
    exact funext fun x => dot_inj (j x.id)
  have b : second2 = fun x => x ⊔ (⟨4⟩:D2) := by
    have j : ∀ i, right2 i = fig3.j i 4 := by decide +kernel
    exact funext fun x => dot_inj (j x.id)
  have u : Uni unit2 table2 := h.symm ▸ p.ordinary
  rw [a,b] at p h
  exact ⟨p.1,join_neutral _,p.2.2.1,p.2.2.2.2.2,h,u,by rw [h]; exact allowed_low p.ordinary⟩

def claim_36 : Prop :=
  let a : D2 := ⟨1⟩
  let b : D2 := ⟨7⟩
  let s : D2 := ⟨5⟩
  let n : D2 := ⟨6⟩
  table2 b s = n ∧ n ≠ s ∧ table2 a s = ⊥ ∧ (⊥ : D2) ≠ a ∧
    ¬(minZone unit2 table2 ∨ maxReverse unit2 table2)

theorem prove_claim_36 : claim_36 := by
  refine ⟨rfl,by decide,rfl,by decide,?_⟩
  rintro (h|h)
  · have b : unit2 < (⟨7⟩ : D2) := lt_of_le_not_ge (by rfl) (by decide)
    exact (by decide : table2 ⟨7⟩ ⟨5⟩ ≠ ⟨5⟩) (h.2 _ _ b (by decide))
  have a : (⟨1⟩ : D2) < unit2 := lt_of_le_not_ge (by rfl) (by decide)
  exact (by decide : table2 ⟨1⟩ ⟨5⟩ ≠ ⟨1⟩) (h.2 _ _ a (by decide))

def claim_37 : Prop :=
  pairData unit3 first3 second3 ∧
  Neutral (High unit3) unit3 (fun x y => x ⊔ y) ∧ short unit3 (fun x y => x ⊔ y) ∧
  table3 = capCon unit3 (fun x y => x ⊔ y) first3 second3 ∧ Uni unit3 table3

theorem prove_claim_37 : claim_37 := by
  have p : pairData unit3 first3 second3 := by
    unfold unit3 first3 second3
    apply tr_pair <;> decide +kernel
  have s : short unit3 (fun x y => x ⊔ y) := by
    unfold unit3
    apply tr_short
    decide +kernel
  have h : table3 = capCon unit3 (fun x y => x ⊔ y) first3 second3 := by
    unfold unit3 first3 second3 table3
    apply tr_crowned
    decide +kernel
  exact ⟨p,join_neutral _,s,h,h.symm ▸ p.capped s⟩

def claim_38 : Prop :=
  let r : D3 := ⟨1⟩
  let a : D3 := ⟨2⟩
  let b : D3 := ⟨7⟩
  let c : D3 := ⟨8⟩
  let t : D3 := ⟨9⟩
  sideways unit3 b ∧ StrictHi unit3 t ∧ table3 t b = c ∧ c ≠ b ∧
    StrictLo unit3 r ∧ table3 r t = a ∧ a ≠ r ∧ ¬(minStar unit3 table3 ∨ minOne unit3 table3)

theorem prove_claim_38 : claim_38 := by
  have t : StrictHi unit3 (⟨9⟩:D3) :=
    ⟨lt_of_le_not_ge (by rfl) (by decide),lt_of_le_not_ge (by rfl) (by decide)⟩
  have r : StrictLo unit3 (⟨1⟩:D3) :=
    ⟨lt_of_le_not_ge (by rfl) (by decide),lt_of_le_not_ge (by rfl) (by decide)⟩
  exact ⟨⟨by decide,by decide⟩,t,rfl,by decide,r,rfl,by decide,avoid_classes t r.2 (by decide)⟩

noncomputable def methods (flag : Bool) (e : L) (S : Bin L) (c d : L → L) : Bin L :=
  if flag then capCon e S c d else con e S c d

noncomputable def dualMethods (flag : Bool) (e : L) (T : Bin L) (c d : L → L) : Bin L :=
  if flag then floorCon e T c d else normCon e T c d

def variety (flag : Bool) (e : L) (S : Bin L) (c d : L → L) : Prop :=
  pairData e c d ∧ Neutral (High e) e S ∧ c ≠ id ∧ d ≠ id ∧ c ≠ d ∧
    Uni e (methods flag e S c d) ∧ Uni e (methods flag e S id d) ∧
    ¬(minStar e (methods flag e S c d) ∨ minOne e (methods flag e S c d)) ∧
    ∃ x y, StrictLo e x ∧ StrictHi e y ∧
      methods flag e S c d x y ≠ methods flag e S id d x y ∧
      methods flag e S c d y x ≠ methods flag e S id d y x

theorem varied {flag : Bool} (p : pairData e c d) (h : Neutral (High e) e S)
    (j : c ≠ id) (l : d ≠ id) (r : c ≠ d) (q : Uni e (methods flag e S c d))
    (i : StrictLo e x) (k : StrictHi e y) (z : methods flag e S c d y x ≠ x) :
    variety flag e S c d := by
  have b : avoids e id d := ⟨fun _ u => u.2.not_ge,p.2.2.2.2.2⟩
  have w : comparable e id d := fun _ _ => p.2.2.1.ext _
  have v : Uni e (methods flag e S id d) := by
    cases flag
    · exact (con_criterion p.1 h closed_id p.2.2.1 w).mpr b
    · exact ((cap_criterion p.1 h closed_id p.2.2.1 w).1 b).mpr (short_needed p.1 q)
  have g : methods flag e S id d y x = x := by
    have t : con e S id d y x = x := by
      rw [con,merge_left k.1.le i.2.not_ge,act,ite_eq_right k.1.ne',con_id_first i.2]
    have m := (i.2.trans k.1).trans k.2
    cases flag <;> simp [methods,capCon,crown,m.ne,k.2.ne,t]
  have m : Neutral univ e (methods flag e S c d) := q
  have n : Neutral univ e (methods flag e S id d) := v
  refine ⟨p,h,j,l,r,q,v,avoid_classes k i.2 z,x,y,i,k,?_,?_⟩
  · rw [m.comm x trivial y trivial,n.comm x trivial y trivial,g]
    exact z
  rw [g]
  exact z

def claim_39 : Prop :=
  ∀ flag : Bool, ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L)
    (e : L) (S : Bin L) (c d : L → L), variety flag e S c d

theorem prove_claim_39 : claim_39 := by
  intro flag
  cases flag
  · refine ⟨D1,inferInstance,inferInstance,unit1,fun x y => x ⊔ y,first1,second1,?_⟩
    obtain ⟨a,b,g,q⟩ := prove_claim_32
    obtain ⟨i,k,u,v,_⟩ := prove_claim_34
    apply varied a b _ _ _ _ (x:=⟨1⟩) (y:=⟨8⟩) _ k
    · change con unit1 (fun x y => x ⊔ y) first1 second1 ⟨8⟩ ⟨1⟩ ≠ _
      rw [← g,u]
      exact v
    · exact fun w => (by decide : first1 ⟨1⟩ ≠ ⟨1⟩) (congrFun w ⟨1⟩)
    · exact fun w => (by decide : second1 ⟨0⟩ ≠ ⟨0⟩) (congrFun w ⟨0⟩)
    · exact fun w => (by decide : first1 ⟨0⟩ ≠ second1 ⟨0⟩) (congrFun w ⟨0⟩)
    · rw [g] at q; exact q
    · exact ⟨lt_of_le_not_ge bot_le (by decide),i⟩
  refine ⟨D3,inferInstance,inferInstance,unit3,fun x y => x ⊔ y,first3,second3,?_⟩
  obtain ⟨a,b,_,g,q⟩ := prove_claim_37
  obtain ⟨_,k,_,_,i,u,v,_⟩ := prove_claim_38
  apply varied a b _ _ _ _ i k
  · change capCon unit3 (fun x y => x ⊔ y) first3 second3 ⟨9⟩ ⟨1⟩ ≠ _
    have l : Neutral univ unit3 table3 := q
    rw [← g,l.comm _ trivial _ trivial,u]
    exact v
  · exact fun w => (by decide : first3 ⟨1⟩ ≠ ⟨1⟩) (congrFun w ⟨1⟩)
  · exact fun w => (by decide : second3 ⟨0⟩ ≠ ⟨0⟩) (congrFun w ⟨0⟩)
  · exact fun w => (by decide : first3 ⟨0⟩ ≠ second3 ⟨0⟩) (congrFun w ⟨0⟩)
  · rw [g] at q; exact q

def dualVariety (flag : Bool) (e : L) (T : Bin L) (c d : L → L) : Prop :=
  middle e ∧ Inside c ∧ Inside d ∧ (∀ x, d x ≤ c x) ∧ belowAvoid e c d ∧
    Neutral (Low e) e T ∧ c ≠ id ∧ d ≠ id ∧ c ≠ d ∧
    Uni e (dualMethods flag e T c d) ∧ Uni e (dualMethods flag e T id d) ∧
    ¬(maxStar e (dualMethods flag e T c d) ∨ maxZero e (dualMethods flag e T c d)) ∧
    ∃ x y, StrictHi e x ∧ StrictLo e y ∧
      dualMethods flag e T c d x y ≠ dualMethods flag e T id d x y ∧
      dualMethods flag e T c d y x ≠ dualMethods flag e T id d y x

theorem flip_variety {flag : Bool} (p : variety flag e S c d) :
    dualVariety (L:=Lᵒᵈ) flag e S c d := by
  obtain ⟨⟨a,b,j,l,w⟩,h,m,n,g,u,v,k,x,y,i,r,s,t⟩ := p
  refine ⟨centerDual a,b,j,l,?_,h.flip,m,n,g,dualUni.mp u,dualUni.mp v,?_,
    x,y,i.symm,r.symm,s,t⟩
  · exact ⟨fun x o => w.2 x o.symm,fun x o => w.1 x o.symm⟩
  rintro (⟨_,f⟩|⟨_,f,z⟩)
  · exact k (.inl ⟨u,fun x y y1 y2 => f x y y1 y2⟩)
  exact k (.inr ⟨u,fun x y y1 y2 => f x y y1.symm y2,z⟩)

def claim_40 : Prop :=
  ∀ flag : Bool, ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L)
    (e : L) (T : Bin L) (c d : L → L), dualVariety flag e T c d

theorem prove_claim_40 : claim_40 := by
  intro flag
  obtain ⟨L,lat,b,e,S,c,d,p⟩ := prove_claim_39 flag
  exact ⟨Lᵒᵈ,inferInstance,inferInstance,e,S,c,d,flip_variety p⟩

def claim_41 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ (S : Bin L), Neutral (High e) e S → ∀ d : L → L, Closing d →
      printed38 e S d = floorCon (L:=Lᵒᵈ) e S id d

theorem refute_claim_41 : ¬claim_41 := by
  intro h
  have u : Uni (2 : Five) (capCon 2 (fun x y => x ⊔ y) id id) := by
    have p := cap_criterion five_center (join_neutral _) closed_id closed_id (fun _ _ => le_rfl)
    exact (p.1 ⟨fun _ i => i.2.not_ge,fun _ i => i.2⟩).mpr five_short
  apply five_fail
  rw [h Five 2 five_center _ (join_neutral _) id closed_id]
  exact u

theorem overlapping_guards :
    let S : Bin Five := fun x y => x ⊔ y
    middle (1:Five) ∧ Neutral (High (1:Five)) (1:Five) S ∧ short 1 S ∧
      ∃ x y : Five, StrictHi 1 x ∧ StrictHi 1 y ∧ S x y ≠ y := by
  refine ⟨by unfold middle; decide,join_neutral _,?_,3,2,by unfold StrictHi; decide,
    by unfold StrictHi; decide,by decide⟩
  intro x y i j
  exact max_lt i.2 j.2

end Audit.A4907
