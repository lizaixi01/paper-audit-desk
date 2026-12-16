import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800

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

structure Rising [PartialOrder X] (A : Set X) (P : Bin X) : Prop extends Regular A P where
  above : ∀ x ∈ A, ∀ y ∈ A, x ≤ P x y

def Falling [PartialOrder X] (A : Set X) (P : Bin X) :=
  Rising (X:=Xᵒᵈ) A P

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

theorem Rising.aboveR [PartialOrder X] (p : Rising A P) {x y : X} (i : x ∈ A) (j : y ∈ A) :
    y ≤ P x y := (p.above _ j _ i).trans (p.comm _ j _ i).le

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

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (Uni ⊤ (fun x y : L => x ⊓ y) ∧ ∀ T : Bin L, Uni ⊤ T → ∀ x y, T x y ≤ x ⊓ y) ∧
    (Uni ⊥ (fun x y : L => x ⊔ y) ∧ ∀ S : Bin L, Uni ⊥ S → ∀ x y, x ⊔ y ≤ S x y)

theorem meet_best (L : Type) [Lattice L] [BoundedOrder L] :
    Uni ⊤ (fun x y : L => x ⊓ y) ∧ ∀ T : Bin L, Uni ⊤ T → ∀ x y, T x y ≤ x ⊓ y := by
  refine ⟨⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => inf_comm x y,
    fun x _ y _ z _ => inf_assoc x y z⟩,fun x _ _ _ _ _ h => inf_le_inf_left x h⟩,
    trivial,fun x _ => top_inf_eq x⟩,?_⟩
  intro T h x y
  have p : Neutral univ ⊤ T := h
  exact le_inf ((p.inc x trivial y trivial ⊤ trivial le_top).trans (p.right trivial).le)
    ((p.toRegular.incL trivial trivial trivial le_top).trans (p.unit y trivial).le)

theorem prove_claim_1 : claim_1 := fun L _ _ => ⟨meet_best L,by
  have a := meet_best Lᵒᵈ
  exact ⟨a.1.flip,fun T h => a.2 T (Neutral.flip (X:=L) h)⟩⟩

def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e → ∀ U : Bin L, Uni e U →
    Neutral (Low e) e U ∧ Neutral (High e) e U

theorem prove_claim_2 : claim_2 := by
  intro L _ _ e _ U h
  have p : Neutral univ e U := h
  exact ⟨p.restrict (subset_univ _) le_rfl (fun x a y b =>
    (p.toRegular.incL trivial trivial trivial a).trans ((p.unit y trivial).le.trans b)),
    p.restrict (subset_univ _) le_rfl (fun x a y b =>
      le_trans b ((p.unit y trivial).ge.trans (p.toRegular.incL trivial trivial trivial a)))⟩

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

def claim_3 : Prop :=
  ∀ (X : Type) [Nonempty X] (n : ℕ) (A : Fin n → Set X) (P : Bin X),
    (∀ x y, P x y = P y x) →
    (∀ i j k, i < j → j < k → alt P (A i) (A j) (A k)) →
    (∀ i j, i < j → alt P (A i) (A i) (A j)) →
    (∀ i j, i < j → alt P (A i) (A j) (A j)) →
    (∀ i, alt P (A i) (A i) (A i)) →
    ∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, ∀ z ∈ ⋃ i, A i, P (P x y) z = P x (P y z)

theorem prove_claim_3 : claim_3 := by
  intro X _ n A P s a b c d x u y v z w
  obtain ⟨i,h⟩ := mem_iUnion.mp u
  obtain ⟨j,l⟩ := mem_iUnion.mp v
  obtain ⟨k,r⟩ := mem_iUnion.mp w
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

def sideways (e x : L) := ¬ x ≤ e ∧ ¬ e ≤ x
def separated [OrderTop L] (e : L) :=
  ∀ x, sideways e x → ∀ y, e ≤ y → y < ⊤ → ¬ x ≤ y ∧ ¬ y ≤ x

def underAll (e : L) := ∀ x, sideways e x → ∀ y, y < e → y < x

def pass [OrderTop L] (e : L) (x : L) := sideways e x ∨ x = ⊤

theorem separated.close [OrderTop L] (h : separated e) (a : sideways e x) (b : x ≤ y) :
    pass e y := by
  by_cases m : y = ⊤
  · exact .inr m
  exact .inl ⟨fun i => a.1 (b.trans i),fun i => (h x a y i (lt_top_iff_ne_top.mpr m)).1 b⟩

theorem separated.rise [OrderTop L] (h : separated e) (r : Rising (univ : Set L) R)
    (a : sideways e x) (y : L) : pass e (R x y) :=
  h.close a (r.above _ trivial _ trivial)

theorem joinRising (L : Type) [Lattice L] :
    Rising univ (fun x y : L => x ⊔ y) :=
  ⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => sup_comm x y,
    fun x _ y _ z _ => sup_assoc x y z⟩,fun x _ _ _ _ _ l => sup_le_sup_left l x⟩,
    fun _ _ _ _ => le_sup_left⟩

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    (separated e → ∀ z t, sideways e z → sideways e t → pass e (z ⊔ t)) ∧
    (separated (L:=Lᵒᵈ) e → ∀ z t, sideways e z → sideways e t →
      sideways e (z ⊓ t) ∨ z ⊓ t = ⊥)

theorem prove_claim_4 : claim_4 := by
  intro L _ _ e _
  refine ⟨fun h _ _ a _ => h.close a le_sup_left,?_⟩
  intro h z t a _
  rcases separated.close (L:=Lᵒᵈ) h (x:=z) (y:=z ⊔ t) ⟨a.2,a.1⟩ le_sup_left with b|b
  · exact .inl ⟨b.2,b.1⟩
  · exact .inr b

def claim_5 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    (separated e → ∀ R : Bin L, Rising univ R →
      ∀ x y, sideways e x → sideways e y → pass e (R x y)) ∧
    (separated (L:=Lᵒᵈ) e → ∀ F : Bin L, Falling univ F →
      ∀ x y, sideways e x → sideways e y → sideways e (F x y) ∨ F x y = ⊥)

theorem prove_claim_5 : claim_5 := by
  intro L _ _ e _
  refine ⟨fun h _ t _ _ a _ => h.rise t a _,?_⟩
  intro h F r x y a _
  rcases separated.rise (L:=Lᵒᵈ) h (R:=F) r (x:=x) ⟨a.2,a.1⟩ y with d|d
  · exact .inl ⟨d.2,d.1⟩
  · exact .inr d

noncomputable def prefer (A : Set X) (P Q : Bin X) (x y : X) : X :=
  if x ∈ A then if y ∈ A then P x y else x else if y ∈ A then y else Q x y

theorem Semi.glue {D : Set X} (A : Set X) (a : Semi (D ∩ A) P) (b : Semi (D \ A) Q) :
    Semi D (prefer A P Q) := by
  constructor
  · intro x i y j
    unfold prefer
    split
    · next m =>
      split
      · next n => exact (a.mul _ ⟨i,m⟩ _ ⟨j,n⟩).1
      · exact i
    · next m =>
      split
      · exact j
      · next n => exact (b.mul _ ⟨i,m⟩ _ ⟨j,n⟩).1
  · intro x i y j
    by_cases m : x ∈ A <;> by_cases n : y ∈ A
    · simpa [prefer,m,n] using a.comm _ ⟨i,m⟩ _ ⟨j,n⟩
    · simp [prefer,m,n]
    · simp [prefer,m,n]
    · simpa [prefer,m,n] using b.comm _ ⟨i,m⟩ _ ⟨j,n⟩
  · intro x i y j z k
    by_cases m : x ∈ A <;> by_cases n : y ∈ A <;> by_cases o : z ∈ A
    · simp only [prefer,m,n,o,(a.mul x ⟨i,m⟩ y ⟨j,n⟩).2,(a.mul y ⟨j,n⟩ z ⟨k,o⟩).2,
        ↓reduceIte,a.assoc _ ⟨i,m⟩ _ ⟨j,n⟩ _ ⟨k,o⟩]
    · simp [prefer,m,n,o,(a.mul x ⟨i,m⟩ y ⟨j,n⟩).2]
    · simp [prefer,m,n,o]
    · simp [prefer,m,n,o,(b.mul y ⟨j,n⟩ z ⟨k,o⟩).2]
    · simp [prefer,m,n,o,(a.mul y ⟨j,n⟩ z ⟨k,o⟩).2]
    · simp [prefer,m,n,o]
    · simp [prefer,m,n,o,(b.mul x ⟨i,m⟩ y ⟨j,n⟩).2]
    · simp only [prefer,m,n,o,(b.mul x ⟨i,m⟩ y ⟨j,n⟩).2,(b.mul y ⟨j,n⟩ z ⟨k,o⟩).2,
        ↓reduceIte,b.assoc _ ⟨i,m⟩ _ ⟨j,n⟩ _ ⟨k,o⟩]

theorem Semi.sub (p : Semi A P) (e : B ⊆ A)
    (c : ∀ x ∈ B, ∀ y ∈ B, P x y ∈ B) : Semi B P :=
  ⟨c,fun _ i _ j => p.comm _ (e i) _ (e j),
    fun _ i _ j _ k => p.assoc _ (e i) _ (e j) _ (e k)⟩

theorem Semi.single {u : X} (h : A ⊆ {u}) (g : P u u = u) : Semi A P := by
  have d (v : X) (i : v ∈ A) : v = u := h i
  refine ⟨?_,?_,?_⟩
  · intro x i y j
    rw [d x i,d y j,g,← d x i]
    exact i
  · intro x i y j
    rw [d x i,d y j]
  · intro x i y j z k
    rw [d x i,d y j,d z k,g]

abbrev Outer (e : L) := {x | ¬ x ≤ e}

noncomputable def block (e : L) (T R : Bin L) :=
  prefer (Iio e) T (prefer (Outer e) R (fun _ _ => e))

theorem block_semi (t : Neutral (Low e) e T) (r : Rising (Outer e) R) :
    Semi univ (block e T R) := by
  apply Semi.glue
  · refine t.toSemi.sub ?_ ?_
    · exact fun _ a => a.2.le
    exact fun _ a _ b => ⟨trivial,(below t a.2.le b.2.le).trans_lt a.2⟩
  apply Semi.glue
  · refine r.toSemi.sub ?_ ?_
    · exact fun _ a => a.2
    intro x a y b
    have d := r.mul _ a.2 _ b.2
    exact ⟨⟨trivial,fun h => d h.le⟩,d⟩
  · apply Semi.single (u:=e) _ rfl
    intro x a
    have j : x ≤ e := not_not.mp a.2
    exact (j.eq_or_lt.resolve_right a.1.2)

theorem block_lower (t : Neutral (Low e) e T) (u : x ≤ e) (v : y ≤ e) :
    block e T R x y = T x y := by
  rcases u.eq_or_lt with h|h
  · subst x
    rw [t.unit y v]
    rcases v.eq_or_lt with i|i
    · subst y;simp [block,prefer,Outer]
    · simp [block,prefer,i]
  rcases v.eq_or_lt with j|j
  · subst y
    simp [block,prefer,h,t.right u]
  simp [block,prefer,h,j]

theorem block_cross (i : x < e) (j : ¬ y ≤ e) : block e T R x y = x := by
  simp [block,prefer,i,show ¬ y < e from fun r => j r.le]

theorem block_unit (t : Neutral (Low e) e T) (x : L) : block e T R e x = x := by
  by_cases j : x ≤ e
  · rw [block_lower t le_rfl j,t.unit x j]
  simp [block,prefer,Outer,j,show ¬ x < e from fun r => j r.le]

theorem block_outer (i : ¬ x ≤ e) (j : ¬ y ≤ e) : block e T R x y = R x y := by
  simp [block,prefer,Outer,i,j,show ¬ x < e from fun r => i r.le,
    show ¬ y < e from fun r => j r.le]

theorem underAll.cmp (h : underAll e) (i : x < e) (j : ¬ y ≤ e) : x < y := by
  by_cases a : e ≤ y
  · exact i.trans_le a
  · exact h _ ⟨j,a⟩ _ i

theorem block_good (t : Neutral (Low e) e T) (r : Rising (Outer e) R) (h : underAll e) :
    Uni e (block e T R) := by
  have b := block_semi t r
  have s (x y : L) := b.comm x trivial y trivial
  refine ⟨⟨b,?_⟩,trivial,fun x _ => block_unit t x⟩
  intro x _ y _ z _ l
  by_cases a : x ≤ e
  · rcases a.eq_or_lt with i|i
    · subst x;rw [block_unit t,block_unit t];exact l
    by_cases c : z ≤ e
    · rw [block_lower t a (l.trans c),block_lower t a c]
      exact t.inc _ a _ (l.trans c) _ c l
    rw [block_cross i c]
    by_cases d : y ≤ e
    · rw [block_lower t a d]
      exact below t a d
    rw [block_cross i d]
  by_cases c : y ≤ e
  · rcases c.eq_or_lt with g|g
    · subst y
      rw [s,block_unit t]
      by_cases v : z ≤ e
      · rw [le_antisymm v l,s,block_unit t]
      rw [block_outer a v]
      exact r.above x a z v
    rw [s,block_cross g a]
    by_cases d : z ≤ e
    · rcases d.eq_or_lt with m|m
      · rw [m,s,block_unit t];exact (h.cmp g a).le
      rw [s,block_cross m a]
      exact l
    rw [block_outer a d]
    exact (h.cmp g a).le.trans (r.above x a z d)
  have d : ¬ z ≤ e := fun j => c (l.trans j)
  rw [block_outer a c,block_outer a d]
  exact r.inc _ a _ c _ d l

theorem block_needs (t : Neutral (Low e) e T) (p : Uni e (block e T R)) : underAll e := by
  intro x i y l
  have a : Neutral univ e (block e T R) := p
  have h := a.toRegular.incL (x:=y) (y:=e) (z:=x) trivial trivial trivial l.le
  rw [block_cross l i.1,block_unit t] at h
  exact lt_iff_le_not_ge.mpr ⟨h,fun j => i.1 (j.trans l.le)⟩

def claim_6 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T R : Bin L, Neutral (Low e) e T → Rising (Outer e) R →
      (Uni e (block e T R) ↔ ∀ x, sideways e x → ∀ y, ⊥ < y → y < e → y < x)

theorem directional [OrderBot L] (t : Neutral (Low e) e T) (r : Rising (Outer e) R) :
    Uni e (block e T R) ↔ ∀ x, sideways e x → ∀ y, ⊥ < y → y < e → y < x := by
  refine ⟨fun p x a y _ i => block_needs t p x a y i,fun h => block_good t r ?_⟩
  intro x a y i
  rcases eq_or_ne y ⊥ with b|b
  · rw [b]
    exact lt_iff_le_not_ge.mpr ⟨bot_le,fun k => a.1 (k.trans bot_le)⟩
  exact h _ a y (bot_lt_iff_ne_bot.mpr b) i

theorem prove_claim_6 : claim_6 := fun _ _ _ _ _ _ _ t r => directional t r

def claim_7 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S F : Bin L, Neutral (High e) e S → Falling {x | ¬e ≤ x} F →
      (Uni e (block (L:=Lᵒᵈ) e S F) ↔ ∀ x, sideways e x → ∀ y, e < y → y < ⊤ → x < y)

theorem prove_claim_7 : claim_7 := by
  intro L _ _ e _ S F s f
  have b := directional (L:=Lᵒᵈ) (e:=e) (T:=S) (R:=F) s.flip f
  refine ⟨fun u x a y i j => b.mp (Neutral.flip (X:=L) u) x ⟨a.2,a.1⟩ y j i,?_⟩
  intro h
  exact Neutral.flip (X:=Lᵒᵈ) (b.mpr (fun x a y i j => h x ⟨a.2,a.1⟩ y j i))

noncomputable def metBlock (e : L) (T R : Bin L) (x y : L) :=
  if x ≤ e ∧ y ≤ e then T x y
  else if x < e ∨ y < e then x ⊓ y
  else if x = e then y else if y = e then x else R x y

theorem met_lower (a : x ≤ e) (b : y ≤ e) : metBlock e T R x y = T x y :=
  ite_eq_left ⟨a,b⟩

theorem met_cross (a : x < e) (b : ¬ y ≤ e) : metBlock e T R x y = x ⊓ y := by
  simp [metBlock,a,b]

theorem met_outer (a : ¬ x ≤ e) (b : ¬ y ≤ e) : metBlock e T R x y = R x y := by
  simp [metBlock,a,show ¬ x < e from fun v => a v.le,show ¬ y < e from fun v => b v.le,
    show x ≠ e from fun v => a v.le,show y ≠ e from fun v => b v.le]

theorem met_eq (h : underAll e) (t : Neutral (Low e) e T) :
    metBlock e T R = block e T R := by
  funext x y
  by_cases a : x ≤ e
  · by_cases b : y ≤ e
    · rw [met_lower a b,block_lower t a b]
    rcases a.eq_or_lt with i|i
    · subst x
      rw [block_unit t]
      simp [metBlock,b,show ¬y < e from fun v => b v.le]
    rw [met_cross i b,block_cross i b,inf_eq_left.mpr (h.cmp i b).le]
  by_cases b : y ≤ e
  · rcases b.eq_or_lt with i|i
    · subst y
      simp [metBlock,a,block,prefer,Outer,show ¬x < e from fun v => a v.le,
        show x ≠ e from fun v => a v.le]
    simp [metBlock,a,i,block,prefer,show ¬x < e from fun v => a v.le,
      inf_eq_right.mpr (h.cmp i a).le]
  rw [met_outer a b,block_outer a b]

theorem need_meet [OrderTop L] (m : e < ⊤) (r : Rising (Outer e) R)
    (u : Uni e (metBlock e T R)) : underAll e := by
  intro x a y i
  have p : Neutral univ e (metBlock e T R) := u
  have l : R x ⊤ = ⊤ := top_unique (r.aboveR a.1 m.not_ge)
  have d := p.assoc y trivial x trivial ⊤ trivial
  rw [met_cross i a.1,met_outer a.1 m.not_ge,l,met_cross i m.not_ge,
    met_cross (inf_le_left.trans_lt i) m.not_ge,inf_top_eq,inf_top_eq] at d
  exact lt_iff_le_not_ge.mpr ⟨inf_eq_left.mp d,fun j => a.1 (j.trans i.le)⟩

theorem met_criterion [OrderTop L] (m : e < ⊤) (t : Neutral (Low e) e T)
    (r : Rising (Outer e) R) : Uni e (metBlock e T R) ↔ underAll e := by
  refine ⟨need_meet m r,fun h => ?_⟩
  rw [met_eq h t]
  exact block_good t r h

theorem Rising.outer (r : Rising univ R) (e : L) : Rising (Outer e) R := by
  refine ⟨⟨r.toSemi.sub (subset_univ _) ?_,
    fun x _ y _ z _ h => r.inc x trivial y trivial z trivial h⟩,
    fun x _ y _ => r.above x trivial y trivial⟩
  exact fun x i y _ h => i ((r.above x trivial y trivial).trans h)

theorem dualUni {P : Bin L} : Uni e P ↔ Uni (X:=Lᵒᵈ) e P :=
  ⟨fun h => Neutral.flip (X:=L) h,fun h => Neutral.flip (X:=Lᵒᵈ) h⟩

def claim_8 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T : Bin L, Neutral (Low e) e T →
    (Uni e (metBlock e T (fun x y => x ⊔ y)) ↔ ∀ x, sideways e x → ∀ y, y < e → y < x)

theorem prove_claim_8 : claim_8 :=
  fun L _ _ e m _ t => met_criterion m.2 t ((joinRising L).outer e)

def claim_9 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S : Bin L, Neutral (High e) e S →
    (Uni e (metBlock (L:=Lᵒᵈ) e S (fun x y => x ⊔ y)) ↔
      ∀ x, sideways e x → ∀ y, e < y → x < y)

theorem prove_claim_9 : claim_9 := by
  intro L _ _ e m S s
  refine (dualUni (L:=L) (e:=e) (P:=metBlock (L:=Lᵒᵈ) e S (fun x y => x ⊔ y))).trans ?_
  have a := met_criterion (L:=Lᵒᵈ) (e:=e) (T:=S) m.1 s.flip ((joinRising Lᵒᵈ).outer e)
  exact a.trans ⟨fun h x i y l => h x ⟨i.2,i.1⟩ y l,fun h x i y l => h x ⟨i.2,i.1⟩ y l⟩

noncomputable def peak [OrderTop L] (e : L) (R : Bin L) (x y : L) :=
  if sideways e x ∧ sideways e y then R x y else ⊤

theorem peak_left [OrderTop L] (h : ¬sideways e x) : peak e R x y = ⊤ :=
  ite_eq_right (fun a => h a.1)

theorem peak_right [OrderTop L] (h : ¬sideways e y) : peak e R x y = ⊤ :=
  ite_eq_right (fun a => h a.2)

theorem peak_pass [OrderTop L] (r : Rising univ R) (a : pass e x) (b : pass e y) :
    peak e R x y = R x y := by
  rcases a with i|i
  · rcases b with j|j
    · exact ite_eq_left ⟨i,j⟩
    · subst y
      rw [peak_right (by exact fun h => h.2 le_top)]
      exact (top_unique (r.aboveR trivial trivial)).symm
  · subst x
    rw [peak_left (by exact fun h => h.2 le_top)]
    exact (top_unique (r.above _ trivial _ trivial)).symm

theorem peak_regular [OrderTop L] (h : separated e) (r : Rising univ R) :
    Rising (Outer e) (peak e R) := by
  have s (x y : L) : x ≤ peak e R x y := by
    unfold peak
    split
    · exact r.above _ trivial _ trivial
    exact le_top
  have f (x y : L) : peak e R x y = peak e R y x := by
    unfold peak
    simp only [and_comm,r.comm x trivial y trivial]
  have t (x y : L) : pass e (peak e R x y) := by
    unfold peak
    split
    · next k => exact h.rise r k.1 y
    · exact .inr rfl
  have o : ¬sideways e ⊤ := fun a => a.2 le_top
  refine ⟨⟨⟨fun x i y _ k => i ((s x y).trans k),fun x _ y _ => f x y,?_⟩,?_⟩,
    fun x _ y _ => s x y⟩
  · intro x _ y _ z _
    by_cases a : sideways e x
    · by_cases c : sideways e z
      · by_cases b : sideways e y
        · rw [peak_pass r (t x y) (.inl c),peak_pass r (.inl a) (t y z),
            peak_pass r (.inl a) (.inl b),peak_pass r (.inl b) (.inl c)]
          exact r.assoc x trivial y trivial z trivial
        rw [peak_right b,peak_left b,peak_left o,peak_right o]
      rw [peak_right c,peak_right c,peak_right o]
    rw [peak_left a,peak_left a,peak_left o]
  · intro x _ y j z _ l
    unfold peak
    split
    · split
      · exact r.inc _ trivial _ trivial _ trivial l
      exact le_top
    · next w =>
      split
      · next q => exact (w ⟨q.1,j,fun g => q.2.2 (g.trans l)⟩).elim
      exact le_rfl

noncomputable def fifth [OrderTop L] (e : L) (T R : Bin L) :=
  metBlock e T (peak e R)

def claim_10 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T R : Bin L, Neutral (Low e) e T → Rising univ R → separated e →
      (Uni e (fifth e T R) ↔ ∀ x, sideways e x → ∀ y, y < e → y < x)

theorem prove_claim_10 : claim_10 :=
  fun _ _ _ _ m _ _ t r h => met_criterion m.2 t (peak_regular h r)

def claim_11 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S F : Bin L, Neutral (High e) e S → Falling univ F → separated (L:=Lᵒᵈ) e →
      (Uni e (fifth (L:=Lᵒᵈ) e S F) ↔ ∀ x, sideways e x → ∀ y, e < y → x < y)

theorem prove_claim_11 : claim_11 := by
  intro L _ _ e m S F s f h
  have a := prove_claim_10 Lᵒᵈ e ⟨m.2,m.1⟩ S F s.flip f h
  exact (dualUni (L:=L) (e:=e) (P:=fifth (L:=Lᵒᵈ) e S F)).trans
    (a.trans ⟨fun k x i y l => k x ⟨i.2,i.1⟩ y l,fun k x i y l => k x ⟨i.2,i.1⟩ y l⟩)

theorem met_compare (f : ∀ x y, R x y ≤ S x y) :
    metBlock e T R ≤ metBlock e T S := by
  intro x y
  unfold metBlock
  split
  · exact le_rfl
  split
  · exact le_rfl
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact f x y

theorem joint_compare [OrderTop L] (h : underAll e) (t : Neutral (Low e) e T)
    (r : Rising univ R) :
    block e T R ≤ fifth e T R ∧ metBlock e T (fun x y => x ⊔ y) ≤ fifth e T R := by
  have f : ∀ x y, R x y ≤ peak e R x y := by
    intro x y
    unfold peak
    split
    · exact le_rfl
    exact le_top
  rw [←met_eq h t]
  exact ⟨met_compare f,met_compare (fun x y =>
    (sup_le (r.above x trivial y trivial) (r.aboveR trivial trivial)).trans (f x y))⟩

def claim_12 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e → separated e → underAll e →
    ∀ T R : Bin L, Neutral (Low e) e T → Rising univ R →
      block e T R ≤ fifth e T R ∧ metBlock e T (fun x y => x ⊔ y) ≤ fifth e T R

theorem prove_claim_12 : claim_12 := fun _ _ _ _ _ _ h _ _ t r => joint_compare h t r

def claim_13 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    separated (L:=Lᵒᵈ) e → underAll (L:=Lᵒᵈ) e →
    ∀ S F : Bin L, Neutral (High e) e S → Falling univ F →
      (@LE.le (Bin L) _ (fifth (L:=Lᵒᵈ) e S F) (block (L:=Lᵒᵈ) e S F)) ∧
      @LE.le (Bin L) _ (fifth (L:=Lᵒᵈ) e S F) (metBlock (L:=Lᵒᵈ) e S (fun x y => x ⊔ y))

theorem prove_claim_13 : claim_13 := by
  intro L _ _ e _ _ h S F s f
  have k := joint_compare (L:=Lᵒᵈ) (e:=e) (T:=S) (R:=F) h s.flip f
  exact ⟨fun x y => k.1 x y,fun x y => k.2 x y⟩

def staysBelow [OrderTop L] (e : L) (S : Bin L) :=
  ∀ x y, e ≤ x → x < ⊤ → e ≤ y → y < ⊤ → S x y < ⊤

def staysAbove [OrderBot L] (e : L) (T : Bin L) :=
  ∀ x y, ⊥ < x → x ≤ e → ⊥ < y → y ≤ e → ⊥ < T x y

def belowTop [OrderTop L] (R : Bin L) := ∀ x y, x < ⊤ → y < ⊤ → R x y < ⊤

noncomputable def raised (e : L) (R : Bin L) :=
  prefer (Ioi e) R (fun _ _ => e)

theorem raised_unit (x : L) (a : e ≤ x) : raised e R e x = x := by
  rcases a.eq_or_lt with h|h
  · subst x;simp [raised,prefer]
  simp [raised,prefer,h]

theorem raised_high (r : Rising univ R) (e : L) : Neutral (High e) e (raised e R) := by
  have f : Semi (High e) (raised e R) := by
    apply Semi.glue
    · refine r.toSemi.sub (subset_univ _) ?_
      intro x i y _
      have j : e < R x y := lt_of_lt_of_le i.2 (r.above x trivial y trivial)
      exact ⟨j.le,j⟩
    · refine Semi.single (u:=e) ?_ rfl
      intro x i
      exact ((show e ≤ x from i.1).eq_or_lt.resolve_right i.2).symm
  refine ⟨⟨f,?_⟩,le_rfl,raised_unit⟩
  intro x i y j z k l
  rcases (show e ≤ x from i).eq_or_lt with a|a
  · subst x;rw [raised_unit _ j,raised_unit _ k];exact l
  rcases (show e ≤ y from j).eq_or_lt with b|b
  · subst y
    rw [f.comm _ i _ le_rfl,raised_unit _ i]
    rcases (show e ≤ z from k).eq_or_lt with d|d
    · subst z;rw [f.comm _ i _ le_rfl,raised_unit _ i]
    simpa [raised,prefer,a,d] using r.above x trivial z trivial
  simpa [raised,prefer,a,b,b.trans_le l] using r.inc x trivial y trivial z trivial l

theorem raised_stays [OrderTop L] (r : belowTop R) (e : L) : staysBelow e (raised e R) := by
  intro x y i a j b
  unfold raised prefer
  split
  · split
    · exact r _ _ a b
    exact a
  split
  · exact b
  exact i.trans_lt a

noncomputable def lowerFirst (e : L) (T S : Bin L) := prefer (Iio e) T S

theorem lowerFirst_lo (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (a : x ≤ e) (b : y ≤ e) : lowerFirst e T S x y = T x y := by
  rcases a.eq_or_lt with i|i
  · subst x
    rw [t.unit _ b]
    rcases b.eq_or_lt with j|j
    · subst y;simp [lowerFirst,prefer,s.unit _ s.mem]
    simp [lowerFirst,prefer,j]
  rcases b.eq_or_lt with j|j
  · subst y;simp [lowerFirst,prefer,i,t.right a]
  simp [lowerFirst,prefer,i,j]

theorem lowerFirst_hi (a : e ≤ x) (b : e ≤ y) : lowerFirst e T S x y = S x y := by
  simp [lowerFirst,prefer,not_lt_of_ge a,not_lt_of_ge b]

theorem lowerFirst_lt (a : x < e) (b : e ≤ y) : lowerFirst e T S x y = x := by
  simp [lowerFirst,prefer,a,not_lt_of_ge b]

theorem lowerFirst_gt (a : e ≤ x) (b : y < e) : lowerFirst e T S x y = y := by
  simp [lowerFirst,prefer,b,not_lt_of_ge a]

theorem either_notSide (n : ¬sideways e x) : x < e ∨ e ≤ x := by
  by_cases l : e ≤ x
  · exact .inr l
  · exact .inl (lt_iff_le_not_ge.mpr ⟨by_contra fun p => n ⟨p,l⟩,l⟩)

theorem lowerFirst_inc (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (a : ¬sideways e x) (b : ¬sideways e y) (c : ¬sideways e z) (l : y ≤ z) :
    lowerFirst e T S x y ≤ lowerFirst e T S x z := by
  rcases either_notSide a with i|i
  · rcases either_notSide c with j|j
    · rw [lowerFirst_lo t s i.le (l.trans j.le),lowerFirst_lo t s i.le j.le]
      exact t.inc _ i.le _ (l.trans j.le) _ j.le l
    rw [lowerFirst_lt i j]
    rcases either_notSide b with u|u
    · rw [lowerFirst_lo t s i.le u.le]
      exact below t i.le u.le
    rw [lowerFirst_lt i u]
  rcases either_notSide b with j|j
  · rw [lowerFirst_gt i j]
    rcases either_notSide c with k|k
    · rw [lowerFirst_gt i k];exact l
    rw [lowerFirst_hi i k]
    exact j.le.trans (s.mul _ i _ k)
  rw [lowerFirst_hi i j,lowerFirst_hi i (j.trans l)]
  exact s.inc _ i _ j _ (j.trans l) l

variable [BoundedOrder L] {D : Set L}

theorem pass.up (h : separated e) (a : pass e x) (l : x ≤ y) : pass e y := by
  rcases a with i|i
  · exact h.close i l
  · exact .inr (top_unique (i.ge.trans l))

theorem no_low_pass (m : e < ⊤) (a : x ≤ e) : ¬pass e x := by
  rintro (i|i)
  · exact i.1 a
  · exact m.not_ge (i.ge.trans a)

theorem no_high_pass (a : e ≤ x) (b : x < ⊤) : ¬pass e x := by
  rintro (i|i)
  · exact i.2 a
  · exact b.ne i

theorem pass.notFull (p : ¬pass e x) : x < ⊤ :=
  lt_top_iff_ne_top.mpr (fun h => p (.inr h))

theorem pass.side (p : ¬pass e x) : ¬sideways e x := fun i => p (.inl i)

noncomputable def stage (e : L) (T S R : Bin L) :=
  prefer {x | pass e x} R (lowerFirst e T S)

theorem stage_basic (m : e < ⊤) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) (h : separated e) (k : staysBelow e S) (d : e ∈ D) (u : IsUpperSet D)
    (l : ∀ x ∈ D, ∀ y ∈ D, x < e → y < e → T x y ∈ D) :
    Semi D (stage e T S R) := by
  apply Semi.glue
  · refine r.toSemi.sub (subset_univ _) ?_
    exact fun x i y _ => ⟨u (r.above x trivial y trivial) i.1,
      pass.up h i.2 (r.above x trivial y trivial)⟩
  apply Semi.glue
  · refine t.toSemi.sub ?_ ?_
    · exact fun _ a => a.2.le
    intro x i y j
    have b := (below t i.2.le j.2.le).trans_lt i.2
    exact ⟨⟨l x i.1.1 y j.1.1 i.2 j.2,no_low_pass m b.le⟩,b⟩
  have f : (D \ {x | pass e x}) \ Iio e ⊆ High e :=
    fun _ i => (either_notSide (pass.side i.1.2)).resolve_left i.2
  refine s.toSemi.sub f ?_
  intro x i y j
  have a := s.mul x (f i) y (f j)
  have b := k x y (f i) (pass.notFull i.1.2) (f j) (pass.notFull j.1.2)
  exact ⟨⟨u a d,no_high_pass a b⟩,not_lt_of_ge a⟩

theorem stage_unit (m : e < ⊤) (s : Neutral (High e) e S) (x : L) :
    stage e T S R e x = x := by
  by_cases a : pass e x
  · simp [stage,prefer,no_low_pass m (show e ≤ e from le_rfl),a]
  have j : stage e T S R e x = lowerFirst e T S e x := by
    simp [stage,prefer,no_low_pass m (show e ≤ e from le_rfl),a]
  rw [j]
  rcases either_notSide (pass.side a) with i|i
  · exact lowerFirst_gt le_rfl i
  rw [lowerFirst_hi le_rfl i,s.unit x i]

theorem stage_inc (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) (h : separated e) (l : y ≤ z) :
    stage e T S R x y ≤ stage e T S R x z := by
  by_cases a : pass e y
  · have b := pass.up h a l
    by_cases j : pass e x
    · simpa [stage,prefer,a,b,j] using r.inc x trivial y trivial z trivial l
    simpa [stage,prefer,a,b,j] using l
  by_cases b : pass e z
  · by_cases j : pass e x
    · simpa [stage,prefer,a,b,j] using r.above x trivial z trivial
    suffices k : lowerFirst e T S x y ≤ z by simpa [stage,prefer,a,b,j]
    rcases either_notSide (pass.side a) with i|i
    · rcases either_notSide (pass.side j) with w|w
      · rw [lowerFirst_lo t s w.le i.le,t.comm x w.le y i.le]
        exact (below t i.le w.le).trans l
      rw [lowerFirst_gt w i];exact l
    rcases b with m|m
    · exact (m.2 (i.trans l)).elim
    rw [m];exact le_top
  by_cases j : pass e x
  · simp [stage,prefer,a,b,j]
  simpa [stage,prefer,a,b,j] using
    lowerFirst_inc t s (pass.side j) (pass.side a) (pass.side b) l

theorem stage_good (m : e < ⊤) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) (h : separated e) (k : staysBelow e S) : Uni e (stage e T S R) :=
  ⟨⟨stage_basic m t s r h k trivial isUpperSet_univ (by intros;trivial),
    fun _ _ _ _ _ _ l => stage_inc t s r h l⟩,trivial,fun x _ => stage_unit m s x⟩

theorem stage_lo (m : e < ⊤) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (i : x ≤ e) (j : y ≤ e) : stage e T S R x y = T x y := by
  simp [stage,prefer,no_low_pass m i,no_low_pass m j,lowerFirst_lo t s i j]

theorem stage_hi (s : Neutral (High e) e S) (r : Rising univ R)
    (i : e ≤ x) (j : e ≤ y) : stage e T S R x y = S x y := by
  have a : pass e x ↔ x = ⊤ := ⟨fun k => k.resolve_left (fun v => v.2 i),Or.inr⟩
  have b : pass e y ↔ y = ⊤ := ⟨fun k => k.resolve_left (fun v => v.2 j),Or.inr⟩
  simp only [stage,prefer,mem_ofPred_eq,a,b,lowerFirst_hi i j]
  split
  · next m =>
    have v := top_unique (m.ge.trans (aboveHigh s i j))
    split
    · exact (top_unique (m.ge.trans (r.above x trivial y trivial))).trans v.symm
    exact m.trans v.symm
  split
  · next m =>
    rw [s.comm x i y j,top_unique (m.ge.trans (aboveHigh s j i)),m]
  rfl

theorem stage_mixed (m : middle e) (i : x < e) (j : e ≤ y) (a : y < ⊤) :
    stage e T S R x y = x := by
  simp [stage,prefer,no_low_pass m.2 i.le,no_high_pass j a,lowerFirst_lt i j]

theorem stage_pass (m : middle e) (i : x ≤ e) (j : pass e y) : stage e T S R x y = y := by
  simp [stage,prefer,no_low_pass m.2 i,j]

theorem stage_needs (m : middle e) (s : Neutral (High e) e S) (r : Rising univ R)
    (p : Uni e (stage e T S R)) : staysBelow e S := by
  intro x y i u j v
  have a : Neutral univ e (stage e T S R) := p
  have f := a.assoc ⊥ trivial x trivial y trivial
  by_contra n
  have b := not_not.mp (mt lt_top_iff_ne_top.mpr n)
  rw [stage_mixed m m.1 i u,stage_mixed m m.1 j v,stage_hi s r i j,b,
    stage_pass m m.1.le (.inr rfl)] at f
  exact (m.1.trans m.2).ne f

noncomputable def stop (U : Bin L) := prefer {⊥} (fun _ _ => ⊥) U

theorem stop_zero (U : Bin L) (y : L) : stop U ⊥ y = ⊥ := by
  by_cases a : y = ⊥ <;> simp [stop,prefer,a]

theorem stop_right (U : Bin L) (x : L) : stop U x ⊥ = ⊥ := by
  by_cases a : x = ⊥ <;> simp [stop,prefer,a]

theorem stop_pos (a : ⊥ < x) (b : ⊥ < y) : stop U x y = U x y := by
  simp [stop,prefer,a.ne',b.ne']

theorem stop_good (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) (h : separated e) (g : staysAbove e T) (k : staysBelow e S) :
    Uni e (stop (stage e T S R)) := by
  have b : Semi univ (stop (stage e T S R)) := by
    apply Semi.glue
    · exact Semi.single (u:=⊥) (fun _ a => a.2) rfl
    have d : (univ : Set L) \ {⊥} = Ioi (⊥ : L) := by
      ext x;simp [bot_lt_iff_ne_bot]
    rw [d]
    exact stage_basic m.2 t s r h k m.1 (IsUpperSet.Ioi _)
      (fun x a y b i j => g x y a i.le b j.le)
  refine ⟨⟨b,?_⟩,trivial,?_⟩
  · intro x _ y _ z _ l
    by_cases a : x = ⊥
    · rw [a,stop_zero,stop_zero]
    by_cases i : y = ⊥
    · rw [i,stop_right];exact bot_le
    have u := bot_lt_iff_ne_bot.mpr a
    have v := bot_lt_iff_ne_bot.mpr i
    rw [stop_pos u v,stop_pos u (v.trans_le l)]
    exact stage_inc t s r h l
  · intro x _
    by_cases a : x = ⊥
    · rw [a,stop_right]
    rw [stop_pos m.1 (bot_lt_iff_ne_bot.mpr a),stage_unit m.2 s]

noncomputable def uOne (e : L) (T S : Bin L) := stage e T S (fun x y => x ⊔ y)
noncomputable def uThree (e : L) (T R : Bin L) := stop (stage e T (raised e R) R)
noncomputable def uR (e : L) (T R : Bin L) := stage e T (raised e R) R

def claim_14 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S : Bin L, Neutral (Low e) e T → Neutral (High e) e S →
      staysAbove e T → staysBelow e S →
      (separated e → Uni e (stop (uOne e T S))) ∧
      (separated (L:=Lᵒᵈ) e → Uni e (stop (L:=Lᵒᵈ) (uOne (L:=Lᵒᵈ) e S T)))

theorem prove_claim_14 : claim_14 := by
  intro L _ _ e m T S t s g k
  refine ⟨fun h => stop_good m t s (joinRising L) h g k,fun h => ?_⟩
  apply (dualUni (L:=L) (e:=e) (P:=stop (L:=Lᵒᵈ) (uOne (L:=Lᵒᵈ) e S T))).mpr
  exact stop_good (L:=Lᵒᵈ) (e:=e) (T:=S) (S:=T) ⟨m.2,m.1⟩ s.flip t.flip
    (joinRising Lᵒᵈ) h (fun x y a b c d => k x y b a d c)
    (fun x y a b c d => g x y b a d c)

def claim_15 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    (∀ T R : Bin L, Neutral (Low e) e T → Rising univ R → belowTop R → separated e →
      Uni e (uR e T R)) ∧
    (∀ S F : Bin L, Neutral (High e) e S → Falling univ F →
      (∀ x y, ⊥ < x → ⊥ < y → ⊥ < F x y) → separated (L:=Lᵒᵈ) e →
      Uni e (uR (L:=Lᵒᵈ) e S F))

theorem prove_claim_15 : claim_15 := by
  intro L _ _ e m
  refine ⟨fun _ _ t r a h => stage_good m.2 t (raised_high r _) r h (raised_stays a _),?_⟩
  intro S F s f g h
  apply (dualUni (L:=L) (e:=e) (P:=uR (L:=Lᵒᵈ) e S F)).mpr
  exact stage_good (L:=Lᵒᵈ) (e:=e) (T:=S) (R:=F) m.1 s.flip
    (raised_high (L:=Lᵒᵈ) f e) f h (raised_stays (L:=Lᵒᵈ) (R:=F) g e)

def claim_16 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S : Bin L, Neutral (Low e) e T → Neutral (High e) e S →
    (separated e → (Uni e (uOne e T S) ↔ staysBelow e S)) ∧
    (separated (L:=Lᵒᵈ) e → (Uni e (uOne (L:=Lᵒᵈ) e S T) ↔ staysAbove e T))

theorem prove_claim_16 : claim_16 := by
  intro L _ _ e m T S t s
  refine ⟨fun h => ⟨stage_needs m s (joinRising L),
    stage_good m.2 t s (joinRising L) h⟩,?_⟩
  intro h
  refine (dualUni (L:=L) (e:=e) (P:=uOne (L:=Lᵒᵈ) e S T)).trans ⟨?_,?_⟩
  · intro p x y a b c d
    exact stage_needs (L:=Lᵒᵈ) (e:=e) (T:=S) (S:=T) ⟨m.2,m.1⟩ t.flip
      (joinRising Lᵒᵈ) p x y b a d c
  · intro g
    exact stage_good (L:=Lᵒᵈ) (e:=e) (T:=S) (S:=T) m.1 s.flip t.flip
      (joinRising Lᵒᵈ) h (fun x y a b c d => g x y b a d c)

def claim_17 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    (∀ T R : Bin L, Neutral (Low e) e T → Rising univ R → separated e →
      staysAbove e T → belowTop R → Uni e (uThree e T R)) ∧
    (∀ S F : Bin L, Neutral (High e) e S → Falling univ F → separated (L:=Lᵒᵈ) e →
      (∀ x y, ⊥ < x → ⊥ < y → ⊥ < F x y) → staysBelow e S →
      Uni e (uThree (L:=Lᵒᵈ) e S F))

theorem prove_claim_17 : claim_17 := by
  intro L _ _ e m
  refine ⟨fun _ _ t r h g k => stop_good m t (raised_high r _) r h g (raised_stays k _),?_⟩
  intro S F s f h a k
  apply (dualUni (L:=L) (e:=e) (P:=uThree (L:=Lᵒᵈ) e S F)).mpr
  exact stop_good (L:=Lᵒᵈ) (e:=e) (T:=S) (R:=F) ⟨m.2,m.1⟩ s.flip
    (raised_high (L:=Lᵒᵈ) f e) f h (fun x y u v i j => k x y v u j i)
    (raised_stays (L:=Lᵒᵈ) (R:=F) a e)

theorem lowMeet (e : L) : Neutral (Low e) e (fun x y => x ⊓ y) := by
  have p : Neutral univ ⊤ (fun x y : L => x ⊓ y) := (meet_best L).1
  exact ⟨⟨p.toSemi.sub (subset_univ _) (fun _ a _ _ => inf_le_left.trans a),
    fun x _ _ _ _ _ l => inf_le_inf_left x l⟩,le_rfl,fun _ a => inf_eq_right.mpr a⟩

theorem constantTop (L : Type) [Lattice L] [BoundedOrder L] :
    Rising univ (fun _ _ : L => (⊤ : L)) :=
  ⟨⟨⟨fun _ _ _ _ => trivial,fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ => le_rfl⟩,fun _ _ _ _ => le_top⟩

theorem separated_chain {Y : Type} [LinearOrder Y] [OrderTop Y] (e : Y) : separated e :=
  fun x a => ((le_total x e).elim a.1 a.2).elim

theorem stop_upper (m : middle e) (a : ∀ x : L, ⊥ < x → e ≤ x)
    (s : Neutral (High e) e S) (r : Rising univ R) :
    Uni e (stop (stage e T S R)) := by
  have h : Neutral (High e) e (stage e T S R) := by
    have c (x : L) (i : x ∈ High e) (y : L) (j : y ∈ High e) :
        stage e T S R x y ∈ High e := (stage_hi s r i j).symm ▸ s.mul _ i _ j
    refine ⟨⟨⟨c,?_,?_⟩,?_⟩,s.mem,fun x _ => stage_unit m.2 s x⟩
    · intro x i y j
      rw [stage_hi s r i j,stage_hi s r j i,s.comm x i y j]
    · intro x i y j z k
      rw [stage_hi s r (c x i y j) k,stage_hi s r i (c y j z k),stage_hi s r i j,
        stage_hi s r j k,s.assoc x i y j z k]
    · intro x i y j z k l
      rw [stage_hi s r i j,stage_hi s r i k]
      exact s.inc _ i _ j _ k l
  have b : Semi univ (stop (stage e T S R)) := by
    apply Semi.glue
    · exact Semi.single (u:=⊥) (fun _ i => i.2) rfl
    have d : (univ : Set L) \ {⊥} = High e := by
      ext x
      simp only [mem_sdiff,mem_univ,mem_singleton_iff,true_and,High,mem_Ici]
      exact ⟨fun i => a _ (bot_lt_iff_ne_bot.mpr i),fun i => (m.1.trans_le i).ne'⟩
    rw [d]
    exact h.toSemi
  refine ⟨⟨b,?_⟩,trivial,?_⟩
  · intro x _ y _ z _ l
    rcases (bot_le (a:=x)).eq_or_lt with i|i
    · rw [← i,stop_zero,stop_zero]
    rcases (bot_le (a:=y)).eq_or_lt with j|j
    · rw [← j,stop_right];exact bot_le
    rw [stop_pos i j,stop_pos i (j.trans_le l)]
    exact h.inc _ (a x i) _ (a y j) _ (a z (j.trans_le l)) l
  · intro x _
    rcases (bot_le (a:=x)).eq_or_lt with i|i
    · rw [← i,stop_right]
    rw [stop_pos m.1 i,stage_unit m.2 s]

theorem four_atom : middle (1 : Fin 4) ∧ (∀ x : Fin 4, ⊥ < x → 1 ≤ x) :=
  ⟨⟨by decide,by decide⟩,by decide +kernel⟩

abbrev E4 : Fin 4 := 1

noncomputable def highJump : Bin (Fin 4) := raised E4 (fun _ _ => ⊤)

theorem jumpLaw : Neutral (High E4) E4 highJump := raised_high (constantTop _) E4

theorem jumpHit : ¬ staysBelow E4 highJump := by
  intro f
  have v := f 2 2 (by decide) (by decide) (by decide) (by decide)
  have i : E4 < 2 := by decide
  simp [highJump,raised,prefer,i] at v

theorem jumpUni :
    Uni E4 (stop (uOne E4 (fun x y => x ⊓ y) highJump)) :=
  stop_upper four_atom.1 four_atom.2 jumpLaw (joinRising _)

theorem three_limit :
    middle (1 : Fin 3) ∧ staysBelow (1 : Fin 3) (raised 1 (fun _ _ => ⊤)) := by
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro x y a i b j
  have h : ∀ u : Fin 3, 1 ≤ u → u < ⊤ → u = 1 := by decide +kernel
  rw [h _ a i,raised_unit _ b]
  exact j

def claim_18 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S : Bin L, Neutral (Low e) e T → Neutral (High e) e S → separated e →
      (Uni e (stop (uOne e T S)) ↔ staysAbove e T ∧ staysBelow e S)

theorem refute_claim_18 : ¬ claim_18 := fun h =>
  jumpHit (((h _ _ four_atom.1 _ _ (lowMeet _) jumpLaw (separated_chain _)).mp jumpUni).2)

def claim_19 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S : Bin L, Neutral (Low e) e T → Neutral (High e) e S → separated (L:=Lᵒᵈ) e →
      (Uni e (stop (L:=Lᵒᵈ) (uOne (L:=Lᵒᵈ) e S T)) ↔ staysAbove e T ∧ staysBelow e S)

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  have a := (h (Fin 4)ᵒᵈ E4 ⟨four_atom.1.2,four_atom.1.1⟩ highJump (fun x y => x ⊔ y)
    jumpLaw.flip (lowMeet E4).flip (separated_chain _)).mp
    (Neutral.flip (X:=Fin 4) jumpUni)
  exact jumpHit (fun x y b c i j => a.1 x y c b j i)

def claim_20 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T R : Bin L, Neutral (Low e) e T → Rising univ R → separated e →
      (Uni e (uThree e T R) ↔ staysAbove e T ∧ belowTop R)

def claim_21 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S F : Bin L, Neutral (High e) e S → Falling univ F → separated (L:=Lᵒᵈ) e →
      (Uni e (uThree (L:=Lᵒᵈ) e S F) ↔
        (∀ x y, ⊥ < x → ⊥ < y → ⊥ < F x y) ∧ staysBelow e S)

theorem jumpUni3 :
    Uni E4 (uThree E4 (fun x y => x ⊓ y) (fun _ _ => ⊤)) :=
  stop_upper four_atom.1 four_atom.2 jumpLaw (constantTop _)

theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  have a := (h (Fin 4) E4 four_atom.1 _ _ (lowMeet _) (constantTop _) (separated_chain _)).mp
    jumpUni3
  exact (lt_irrefl (⊤ : Fin 4)) (a.2 2 2 (by decide) (by decide))

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have a := (h (Fin 4)ᵒᵈ E4 ⟨four_atom.1.2,four_atom.1.1⟩ (fun x y => x ⊔ y)
    (fun _ _ => ⊥) (lowMeet E4).flip (constantTop (Fin 4)) (separated_chain _)).mp
    (Neutral.flip (X:=Fin 4) jumpUni3)
  exact (lt_irrefl (⊤ : Fin 4)) (a.1 (2:Fin 4) (2:Fin 4) (by decide) (by decide))

def claim_22 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T R : Bin L, Neutral (Low e) e T → Rising univ R → separated e →
      (Uni e (uR e T R) ↔ belowTop R)

def claim_23 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S F : Bin L, Neutral (High e) e S → Falling univ F → separated (L:=Lᵒᵈ) e →
      (Uni e (uR (L:=Lᵒᵈ) e S F) ↔ ∀ x y, ⊥ < x → ⊥ < y → ⊥ < F x y)

theorem jumpUR :
    Uni (1 : Fin 3) (uR 1 (fun x y => x ⊓ y) (fun _ _ => ⊤)) :=
  stage_good three_limit.1.2 (lowMeet _) (raised_high (constantTop _) _)
    (constantTop _) (separated_chain _) three_limit.2

theorem refute_claim_22 : ¬claim_22 := by
  intro h
  have a := (h (Fin 3) 1 three_limit.1 _ _ (lowMeet _) (constantTop _) (separated_chain _)).mp
    jumpUR
  exact (lt_irrefl (⊤ : Fin 3)) (a 1 1 (by decide) (by decide))

theorem refute_claim_23 : ¬claim_23 := by
  intro h
  have a := (h (Fin 3)ᵒᵈ (1 : Fin 3) ⟨three_limit.1.2,three_limit.1.1⟩ (fun x y => x ⊔ y)
    (fun _ _ => ⊥) (lowMeet (1 : Fin 3)).flip (constantTop (Fin 3)) (separated_chain _)).mp
    (Neutral.flip (X:=Fin 3) jumpUR)
  exact (lt_irrefl (⊤ : Fin 3)) (a (1 : Fin 3) (1 : Fin 3) (by decide) (by decide))

theorem raised_iff (e : L) (R : Bin L) :
    staysBelow e (raised e R) ↔ ∀ x y, e < x → x < ⊤ → e < y → y < ⊤ → R x y < ⊤ := by
  constructor
  · intro h x y a b c d
    simpa [raised,prefer,a,c] using h x y a.le b c.le d
  · intro h x y i a j b
    rcases i.eq_or_lt with z|z
    · subst x;rw [raised_unit _ j];exact b
    rcases j.eq_or_lt with v|v
    · subst y;simpa [raised,prefer,z] using a
    simpa [raised,prefer,z,v] using h x y z a v b

theorem localizedCriterion (m : middle e) (t : Neutral (Low e) e T) (r : Rising univ R)
    (h : separated e) : Uni e (uR e T R) ↔
      ∀ x y, e < x → x < ⊤ → e < y → y < ⊤ → R x y < ⊤ := by
  rw [← raised_iff]
  exact ⟨stage_needs m (raised_high r e) r,stage_good m.2 t (raised_high r e) r h⟩

theorem stop_needs (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (p : Uni e (stop (stage e T S R))) : staysAbove e T := by
  intro x y i u j v
  by_contra n
  have b := not_not.mp (mt bot_lt_iff_ne_bot.mpr n)
  have a : Neutral univ e (stop (stage e T S R)) := p
  have f := a.assoc x trivial y trivial ⊤ trivial
  have g := m.1.trans m.2
  rw [stop_pos i j,stage_lo m.2 t s u v,b,stop_zero,stop_pos j g,
    stage_pass m v (.inr rfl),stop_pos i g,stage_pass m u (.inr rfl)] at f
  exact g.ne f

theorem stop_test (m : middle e) (s : Neutral (High e) e S) (r : Rising univ R)
    (p : Uni e (stop (stage e T S R))) (w : ⊥ < z) (n : ¬e ≤ z) : staysBelow e S := by
  have a : Neutral univ e (stop (stage e T S R)) := p
  have d (u : L) (l : e ≤ u) (g : u < ⊤) : stop (stage e T S R) z u = z := by
    rw [stop_pos w (m.1.trans_le l)]
    by_cases i : z ≤ e
    · exact stage_mixed m (lt_iff_le_not_ge.mpr ⟨i,n⟩) l g
    have f : pass e z := .inl ⟨i,n⟩
    simp [stage,prefer,f,no_high_pass l g]
  have k : stop (stage e T S R) z ⊤ = ⊤ := by
    rw [stop_pos w (m.1.trans m.2)]
    by_cases i : z ≤ e
    · exact stage_pass m i (.inr rfl)
    have f : pass e z := .inl ⟨i,n⟩
    have g : pass e ⊤ := .inr rfl
    simpa [stage,prefer,f,g] using (top_unique (r.aboveR (x:=z) (y:=⊤) trivial trivial))
  intro x y i u j v
  by_contra o
  have b := not_not.mp (mt lt_top_iff_ne_top.mpr o)
  have h := a.assoc z trivial x trivial y trivial
  rw [d _ i u,d _ j v,stop_pos (m.1.trans_le i) (m.1.trans_le j),stage_hi s r i j,b,k] at h
  exact n (h.ge.trans' le_top)

theorem exactStop (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) (h : separated e) :
    Uni e (stop (stage e T S R)) ↔ staysAbove e T ∧
      ((∃ z, ⊥ < z ∧ ¬ e ≤ z) → staysBelow e S) := by
  refine ⟨fun p => ⟨stop_needs m t s p,?_⟩,?_⟩
  · rintro ⟨z,i,j⟩
    exact stop_test m s r p i j
  · rintro ⟨a,b⟩
    by_cases l : ∃ z, ⊥ < z ∧ ¬e ≤ z
    · exact stop_good m t s r h a (b l)
    push Not at l
    exact stop_upper m l s r

variable {Y : Type} [Lattice Y] {b a d u v w : Y} {H K : Bin Y}

structure Initial (d a : Y) (H : Bin Y) : Prop extends Neutral (Low a) d H where
  lower : ∀ u, u ≤ d → ∀ v, v ≤ a → ¬v ≤ d → H u v = v

theorem Initial.dom (p : Initial d a H) (i : u ≤ a) (j : v ≤ a) (h : ¬v ≤ d) :
    v ≤ H u v := by
  have k := p.lower (u ⊓ d) inf_le_right v j h
  exact k.ge.trans (p.toRegular.incL (inf_le_left.trans i) i j inf_le_left)

theorem Initial.small (p : Initial d a H) (i : u ≤ d) (j : v ≤ a) : H u v ≤ v :=
  (p.toRegular.incL (i.trans p.mem) p.mem j i).trans (p.unit v j).le

noncomputable def extendAt (d a : Y) (H K : Bin Y) (u v : Y) :=
  if u ≤ a ∧ v ≤ a then H u v
  else if u ≤ d then v else if v ≤ d then u else K (u ⊔ a) (v ⊔ a)

theorem extend_old (i : u ≤ a) (j : v ≤ a) : extendAt d a H K u v = H u v :=
  ite_eq_left ⟨i,j⟩

theorem extend_out (i : ¬u ≤ a) (p : d ≤ a) :
    extendAt d a H K u v = if v ≤ d then u else K (u ⊔ a) (v ⊔ a) := by
  simp [extendAt,i,show ¬u ≤ d from fun j => i (j.trans p)]

theorem extend_low (p : Initial d a H) (i : u ≤ d) (k : ¬v ≤ d) :
    extendAt d a H K u v = v := by
  by_cases n : v ≤ a
  · rw [extend_old (i.trans p.mem) n,p.lower _ i _ n k]
  simp [extendAt,i,n]

theorem intoTop (l : a ≤ b) (i : u ≤ b) : u ⊔ a ∈ Icc a b :=
  ⟨le_sup_right,sup_le i l⟩

theorem extend_comm (p : Initial d a H) (q : Neutral (Icc a b) a K) (i : u ≤ b) (j : v ≤ b) :
    extendAt d a H K u v = extendAt d a H K v u := by
  have l := q.mem.2
  by_cases e : u ≤ a ∧ v ≤ a
  · rw [extend_old e.1 e.2,extend_old e.2 e.1,p.comm _ e.1 _ e.2]
  have f : ¬(v ≤ a ∧ u ≤ a) := fun h => e ⟨h.2,h.1⟩
  rw [extendAt,ite_eq_right e,extendAt,ite_eq_right f]
  by_cases h : u ≤ d
  · simp [h,show ¬v ≤ d from fun k => e ⟨h.trans p.mem,k.trans p.mem⟩]
  by_cases k : v ≤ d
  · simp [h,k]
  simp only [h,k,↓reduceIte]
  exact q.comm _ (intoTop l i) _ (intoTop l j)

theorem extend_mem (p : Initial d a H) (q : Neutral (Icc a b) a K) (i : u ≤ b) (j : v ≤ b) :
    extendAt d a H K u v ≤ b := by
  have l := q.mem.2
  unfold extendAt
  split
  · next h => exact le_trans (p.mul _ h.1 _ h.2) l
  split
  · exact j
  split
  · exact i
  exact (q.mul _ (intoTop l i) _ (intoTop l j)).2

theorem conorm_dom (q : Neutral (Icc a b) a K) (i : u ∈ Icc a b) (j : v ∈ Icc a b) :
    u ≤ K u v := (q.right i).ge.trans (q.inc _ i _ q.mem _ j j.1)

theorem extend_large (p : Initial d a H) (q : Neutral (Icc a b) a K)
    (i : u ≤ b) (j : v ≤ b) (h : ¬u ≤ d) : u ≤ extendAt d a H K u v := by
  unfold extendAt
  split
  · next t =>
    rw [p.comm _ t.1 _ t.2]
    exact p.dom t.2 t.1 h
  split
  · exact le_rfl
  exact le_sup_left.trans (conorm_dom q (intoTop q.mem.2 i) (intoTop q.mem.2 j))

theorem extend_high (p : Initial d a H) (q : Neutral (Icc a b) a K)
    (i : u ≤ b) (j : v ≤ b) (m : ¬u ≤ d) (n : ¬v ≤ d) :
    extendAt d a H K u v ⊔ a = K (u ⊔ a) (v ⊔ a) := by
  unfold extendAt
  split
  · next h =>
    rw [sup_eq_right.mpr (show H u v ≤ a from p.mul _ h.1 _ h.2),sup_eq_right.mpr h.1,
      sup_eq_right.mpr h.2,q.unit _ q.mem]
  exact sup_eq_left.mpr (q.mul _ (intoTop q.mem.2 i) _ (intoTop q.mem.2 j)).1

theorem extend_protect (p : Initial d a H) (i : u ≤ d) (j : v ≤ d) :
    extendAt d a H K u v ≤ d := by
  rw [extend_old (i.trans p.mem) (j.trans p.mem)]
  exact (p.small i (j.trans p.mem)).trans j

theorem extend_out_short (p : Initial d a H) (i : ¬u ≤ a) (j : v ≤ d) :
    extendAt d a H K u v = u := by
  rw [extend_out i p.mem,ite_eq_left j]

theorem extend_out_long (p : Initial d a H) (i : ¬u ≤ a) (j : ¬v ≤ d) :
    extendAt d a H K u v = K (u ⊔ a) (v ⊔ a) := by
  rw [extend_out i p.mem,ite_eq_right j]

theorem extend_triple (p : Initial d a H) (q : Neutral (Icc a b) a K)
    (i : u ≤ b) (j : v ≤ b) (k : w ≤ b) (z : ¬u ≤ a) :
    extendAt d a H K (extendAt d a H K u v) w =
      extendAt d a H K u (extendAt d a H K v w) := by
  have z' : ¬ u ≤ d := fun h => z (h.trans p.mem)
  by_cases r : v ≤ d
  · rw [extend_out_short p z r]
    by_cases s : w ≤ d
    · rw [extend_out_short p z s,extend_out_short p z (extend_protect p r s)]
    · rw [extend_low p r s]
  have f : ¬ extendAt d a H K u v ≤ a := fun g => z ((extend_large p q i j z').trans g)
  by_cases s : w ≤ d
  · rw [extend_out_short p f s,extend_comm p q j k,extend_low p s r]
  have g : ¬ extendAt d a H K v w ≤ d := fun h => r ((extend_large p q j k r).trans h)
  rw [extend_out_long p f s,extend_out_long p z g,extend_high p q i j z' r,
    extend_high p q j k r s,q.assoc _ (intoTop q.mem.2 i) _ (intoTop q.mem.2 j) _
      (intoTop q.mem.2 k)]

theorem extend_assoc (p : Initial d a H) (q : Neutral (Icc a b) a K)
    (i : u ≤ b) (j : v ≤ b) (k : w ≤ b) :
    extendAt d a H K (extendAt d a H K u v) w =
      extendAt d a H K u (extendAt d a H K v w) := by
  by_cases l : u ≤ a
  · by_cases m : v ≤ a
    · by_cases n : w ≤ a
      · rw [extend_old l m,extend_old m n,extend_old (p.mul _ l _ m) n,
          extend_old l (p.mul _ m _ n),p.assoc _ l _ m _ n]
      rw [extend_comm p q (extend_mem p q i j) k,extend_comm p q i j,
        ←extend_triple p q k j i n,extend_comm p q k j,extend_comm p q (extend_mem p q j k) i]
    rw [extend_comm p q i j,extend_triple p q j i k m,extend_comm p q i k,
      ← extend_triple p q j k i m,extend_comm p q (extend_mem p q j k) i]
  exact extend_triple p q i j k l

theorem extend_inc (p : Initial d a H) (q : Neutral (Icc a b) a K)
    (i : u ≤ b) (j : v ≤ b) (k : w ≤ b) (l : v ≤ w) :
    extendAt d a H K u v ≤ extendAt d a H K u w := by
  have g := q.inc _ (intoTop q.mem.2 i) _ (intoTop q.mem.2 j) _ (intoTop q.mem.2 k)
    (sup_le_sup_right l a)
  by_cases s : u ≤ a
  · by_cases t : w ≤ a
    · rw [extend_old s (l.trans t),extend_old s t]
      exact p.inc _ s _ (l.trans t) _ t l
    have n : ¬ w ≤ d := fun h => t (h.trans p.mem)
    by_cases d' : u ≤ d
    · rw [extend_low p d' n]
      by_cases m : v ≤ a
      · rw [extend_old s m];exact (p.small d' m).trans l
      rw [extend_low p d' (show ¬v ≤ d from fun h => m (h.trans p.mem))]
      exact l
    rw [extend_comm p q i k,extend_out_long p t d']
    by_cases r : v ≤ a
    · rw [extend_old s r]
      exact le_trans (show H u v ≤ a from p.mul _ s _ r)
        (q.mul _ (intoTop q.mem.2 k) _ (intoTop q.mem.2 i)).1
    rw [extend_comm p q i j,extend_out_long p r d']
    exact q.toRegular.incL (intoTop q.mem.2 j) (intoTop q.mem.2 k) (intoTop q.mem.2 i)
      (sup_le_sup_right l a)
  by_cases v' : v ≤ d
  · rw [extend_out_short p s v']
    exact extend_large p q i k (fun f => s (f.trans p.mem))
  rw [extend_out_long p s v',extend_out_long p s (fun f => v' (l.trans f))]
  exact g

theorem extend_initial (p : Initial d a H) (q : Neutral (Icc a b) a K) :
    Initial d b (extendAt d a H K) := by
  refine ⟨⟨⟨⟨fun _ i _ j => extend_mem p q i j,fun _ i _ j => extend_comm p q i j,
    fun _ i _ j _ k => extend_assoc p q i j k⟩,fun _ i _ j _ k l => extend_inc p q i j k l⟩,
    le_trans p.mem q.mem.2,?_⟩,fun _ i _ _ n => extend_low p i n⟩
  intro u _
  by_cases r : u ≤ a
  · rw [extend_old p.mem r,p.unit _ r]
  exact extend_low p le_rfl (fun h => r (h.trans p.mem))

def sideAbove (d a u : Y) := (sideways a u ∧ d ≤ u) ∨ a < u
def sideBoth (d a u : Y) := sideways d u ∧ sideways a u

noncomputable def stepFormula (d a : Y) (H K : Bin Y) (u v : Y) :=
  if u ≤ a ∧ v ≤ a then H u v
  else if a < u ∧ a < v then K u v
  else if (u ≤ d ∧ sideAbove d a v) ∨ (sideAbove d a u ∧ v ≤ d) then u ⊔ v
  else if sideBoth d a u ∧ v ≤ d then u
  else if u ≤ d ∧ sideBoth d a v then v
  else K (u ⊔ a) (v ⊔ a)

theorem sideAbove.ge (l : d ≤ a) (h : sideAbove d a u) : d ≤ u :=
  h.elim (fun g => g.2) (fun g => l.trans g.le)

theorem sideAbove.notBelow (h : sideAbove d a u) : ¬ u ≤ a :=
  h.elim (fun g => g.1.1) (fun g => g.not_ge)

theorem exterior_side (l : d ≤ a) (h : ¬ u ≤ a) : sideAbove d a u ∨ sideBoth d a u := by
  by_cases k : a ≤ u
  · exact .inl (.inr (lt_iff_le_not_ge.mpr ⟨k,h⟩))
  by_cases j : d ≤ u
  · exact .inl (.inl ⟨⟨h,k⟩,j⟩)
  exact .inr ⟨⟨fun f => h (f.trans l),j⟩,⟨h,k⟩⟩

theorem step_simplify (l : d ≤ a) (H K : Bin Y) :
    stepFormula d a H K = extendAt d a H K := by
  funext x y
  unfold stepFormula extendAt
  split
  · rfl
  · next n =>
    split
    · next j =>
      rw [ite_eq_right (show ¬ x ≤ d from fun h => j.1.not_ge (h.trans l)),
        ite_eq_right (show ¬ y ≤ d from fun h => j.2.not_ge (h.trans l)),
        sup_eq_left.mpr j.1.le,sup_eq_left.mpr j.2.le]
    split
    · next j =>
      rcases j with ⟨i,g⟩|⟨g,i⟩
      · rw [ite_eq_left i,sup_eq_right.mpr (i.trans (sideAbove.ge l g))]
      rw [ite_eq_right (show ¬x ≤ d from fun f => g.notBelow (f.trans l)),
        ite_eq_left i,sup_eq_left.mpr (i.trans (sideAbove.ge l g))]
    · next j =>
      split
      · next k => rw [ite_eq_right k.1.1.1,ite_eq_left k.2]
      · next k =>
        split
        · next f => rw [ite_eq_left f.1]
        · next f =>
          have p : ¬ x ≤ d := by
            intro r
            rcases exterior_side l (u:=y) (fun z => n ⟨r.trans l,z⟩) with g|g
            · exact j (.inl ⟨r,g⟩)
            exact f ⟨r,g⟩
          have q : ¬ y ≤ d := by
            intro r
            rcases exterior_side l (u:=x) (fun z => n ⟨z,r.trans l⟩) with g|g
            · exact j (.inr ⟨g,r⟩)
            exact k ⟨g,r⟩
          rw [ite_eq_right p,ite_eq_right q]

noncomputable def seqOp (a : ℕ → Y) (T : Bin Y) (S : ℕ → Bin Y) : ℕ → Bin Y
  | 0 => T
  | j + 1 => stepFormula (a 1) (a (j+1)) (seqOp a T S j) (S (j+2))

theorem chain_step (a : ℕ → Y) (T : Bin Y) (S : ℕ → Bin Y) (t : Neutral (Low (a 1)) (a 1) T)
    (k : ℕ) (s : ∀ i, 2 ≤ i → i ≤ k+1 → Neutral (Icc (a (i-1)) (a i)) (a (i-1)) (S i)) :
    Initial (a 1) (a (k+1)) (seqOp a T S k) := by
  induction k with
  | zero =>
    exact ⟨t,fun _ _ _ i j => (j i).elim⟩
  | succ k ih =>
    have p := ih (fun i u v => s i u (by omega))
    have q := s (k+2) (by omega) le_rfl
    rw [seqOp,step_simplify p.mem]
    exact extend_initial p q

theorem chain_all (a : ℕ → Y) (T : Bin Y) (S : ℕ → Bin Y) (n : ℕ)
    (t : Neutral (Low (a 1)) (a 1) T)
    (s : ∀ i, 2 ≤ i → i ≤ n → Neutral (Icc (a (i-1)) (a i)) (a (i-1)) (S i))
    (i : ℕ) (j : 1 ≤ i) (k : i ≤ n) : Neutral (Low (a i)) (a 1) (seqOp a T S (i-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (chain_step a T S t m (fun i f g => s i f (g.trans k))).toNeutral

def claim_24 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (n : ℕ) (a : ℕ → L), 1 ≤ n → a 0 = ⊥ →
    a n = ⊤ → (∀ i < n, a i < a (i+1)) → ∀ (T : Bin L) (S : ℕ → Bin L),
    Neutral (Low (a 1)) (a 1) T →
    (∀ i, 2 ≤ i → i ≤ n → Neutral (Icc (a (i-1)) (a i)) (a (i-1)) (S i)) →
    ∀ i, 2 ≤ i → i ≤ n → Neutral (Low (a i)) (a 1) (seqOp a T S (i-1))

theorem prove_claim_24 : claim_24 := by
  intro L _ _ n a _ _ _ _ T S t s i j k
  exact chain_all a T S n t s i (by omega) k

def claim_25 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (n : ℕ) (b : ℕ → L), 1 ≤ n → b 0 = ⊤ →
    b n = ⊥ → (∀ i < n, b (i+1) ≤ b i) → ∀ (S : Bin L) (T : ℕ → Bin L),
    Neutral (High (b 1)) (b 1) S →
    (∀ i, 2 ≤ i → i ≤ n → Neutral (Icc (b i) (b (i-1))) (b (i-1)) (T i)) →
    ∀ i, 2 ≤ i → i ≤ n → Neutral (High (b i)) (b 1) (seqOp (Y:=Lᵒᵈ) b S T (i-1))

theorem interval_dual (q : Neutral (Icc a b) b H) :
    Neutral (X:=Yᵒᵈ) (Icc b a) b H := by
  have s := q.flip
  have r : (Icc a b : Set Y) = (Icc (α:=Yᵒᵈ) b a) := by
    ext x
    exact and_comm
  exact r ▸ s

theorem prove_claim_25 : claim_25 := by
  intro L _ _ n b _ _ _ _ S T s t i j k
  have g := chain_all (Y:=Lᵒᵈ) b S T n s.flip
    (fun m v w => interval_dual (t m v w)) i (by omega) k
  exact g.flip

theorem join_interval (h : a ≤ b) :
    Neutral (Icc a b) a (fun x y => x ⊔ y) :=
  ⟨⟨⟨fun _ i _ j => ⟨i.1.trans le_sup_left,sup_le i.2 j.2⟩,
    fun x _ y _ => sup_comm x y,fun x _ y _ z _ => sup_assoc x y z⟩,
    fun x _ _ _ _ _ g => sup_le_sup_left g x⟩,⟨le_rfl,h⟩,fun _ j => sup_eq_right.mpr j.1⟩

noncomputable def joinStep (d a : Y) (H : Bin Y) (u v : Y) :=
  if u ≤ a ∧ v ≤ a then H u v
  else if (a < u ∧ a < v) ∨ (u ≤ d ∧ sideAbove d a v) ∨ (sideAbove d a u ∧ v ≤ d)
    then u ⊔ v
  else if sideBoth d a u ∧ v ≤ d then u
  else if u ≤ d ∧ sideBoth d a v then v
  else u ⊔ v ⊔ a

theorem join_step_eq (d a : Y) (H : Bin Y) :
    stepFormula d a H (fun x y => x ⊔ y) = joinStep d a H := by
  funext x y
  have i : (x ⊔ a) ⊔ (y ⊔ a) = x ⊔ y ⊔ a := by
    simp [sup_left_comm,sup_comm]
  unfold stepFormula joinStep
  by_cases b : a < x ∧ a < y
  · simp [b]
  simp only [i,b,false_or,↓reduceIte]

noncomputable def joinSeq (a : ℕ → Y) (T : Bin Y) : ℕ → Bin Y
  | 0 => T
  | k+1 => joinStep (a 1) (a (k+1)) (joinSeq a T k)

theorem join_seq_eq (a : ℕ → Y) (T : Bin Y) (k : ℕ) :
    seqOp a T (fun _ x y => x ⊔ y) k = joinSeq a T k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seqOp,ih,join_step_eq,joinSeq]

theorem join_all (a : ℕ → Y) (T : Bin Y) (n : ℕ) (h : ∀ i < n, a i ≤ a (i+1))
    (t : Neutral (Low (a 1)) (a 1) T) (i : ℕ) (j : 1 ≤ i) (k : i ≤ n) :
    Neutral (Low (a i)) (a 1) (joinSeq a T (i-1)) := by
  rw [←join_seq_eq]
  apply chain_all a T _ n t _ i j k
  intro v b l
  apply join_interval
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ v)] using h (v-1) (by omega)

def claim_26 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (n : ℕ) (a : ℕ → L), 1 ≤ n → a 0 = ⊥ →
    a n = ⊤ → (∀ i < n, a i < a (i+1)) → ∀ T : Bin L, Neutral (Low (a 1)) (a 1) T →
    (∀ i, 2 ≤ i → i ≤ n → seqOp a T (fun _ x y => x ⊔ y) (i-1) = joinSeq a T (i-1) ∧
      Neutral (Low (a i)) (a 1) (joinSeq a T (i-1))) ∧ Uni (a 1) (joinSeq a T (n-1))

theorem prove_claim_26 : claim_26 := by
  intro L _ _ n a v _ e h T t
  have k := join_all a T n (fun i l => (h i l).le) t
  refine ⟨fun i r b => ⟨join_seq_eq _ _ _,k i (by omega) b⟩,?_⟩
  have p := k n v le_rfl
  rw [e,Low,Iic_top] at p
  exact p

def claim_27 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (n : ℕ) (b : ℕ → L), 1 ≤ n → b 0 = ⊤ →
    b n = ⊥ → (∀ i < n, b (i+1) ≤ b i) → ∀ S : Bin L, Neutral (High (b 1)) (b 1) S →
    (∀ i, 2 ≤ i → i ≤ n →
      seqOp (Y:=Lᵒᵈ) b S (fun _ x y => x ⊔ y) (i-1) = joinSeq (Y:=Lᵒᵈ) b S (i-1) ∧
      Neutral (High (b i)) (b 1) (joinSeq (Y:=Lᵒᵈ) b S (i-1))) ∧
      Uni (b 1) (joinSeq (Y:=Lᵒᵈ) b S (n-1))

theorem prove_claim_27 : claim_27 := by
  intro L _ _ n b v _ e h S s
  have k := join_all (Y:=Lᵒᵈ) b S n h s.flip
  refine ⟨fun i r d => ⟨join_seq_eq (Y:=Lᵒᵈ) _ _ _,(k i (by omega) d).flip⟩,?_⟩
  have p : Neutral (High (b n)) (b 1) (joinSeq (Y:=Lᵒᵈ) b S (n-1)) :=
    (k n v le_rfl).flip
  rw [e,High,Ici_bot] at p
  exact p

noncomputable def firstConstruction (d : Y) (H : Bin Y) (u v : Y) :=
  if u ≤ d ∧ v ≤ d then H u v
  else if sideways d u ∧ v ≤ d then u
  else if u ≤ d ∧ sideways d v then v
  else u ⊔ v ⊔ d

theorem first_step (d : Y) (H : Bin Y) :
    stepFormula d d H (fun x y => x ⊔ y) = firstConstruction d H := by
  funext x y
  rw [step_simplify le_rfl]
  unfold extendAt firstConstruction
  split
  · rfl
  · next h =>
    by_cases a : x ≤ d
    · have b : ¬y ≤ d := fun p => h ⟨a,p⟩
      have c : ¬sideways d x := fun p => p.1 a
      by_cases f : d ≤ y
      · have g : ¬sideways d y := fun p => p.2 f
        simp [a,c,g,sup_eq_right.mpr (a.trans f),sup_eq_left.mpr f]
      simp [a,c,show sideways d y from ⟨b,f⟩]
    by_cases b : y ≤ d
    · by_cases f : d ≤ x
      · have g : ¬sideways d x := fun p => p.2 f
        simp [a,b,g,sup_eq_left.mpr (b.trans f),sup_eq_left.mpr f]
      simp [a,b,show sideways d x from ⟨a,f⟩]
    simp [a,b,sup_comm,sup_left_comm]

theorem first_uni (t : Neutral (Low e) e T) : Uni e (firstConstruction e T) := by
  have i : Initial e e T := ⟨t,fun _ _ _ a n => (n a).elim⟩
  have f := (extend_initial i (join_interval le_top)).toNeutral
  rw [←step_simplify le_rfl,first_step,Low,Iic_top] at f
  exact f

def claim_28 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T : Bin L, Neutral (Low e) e T → Uni e (firstConstruction e T)

theorem prove_claim_28 : claim_28 := fun _ _ _ _ _ _ t => first_uni t

def claim_29 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S : Bin L, Neutral (High e) e S → Uni e (firstConstruction (Y:=Lᵒᵈ) e S)

theorem prove_claim_29 : claim_29 := by
  intro L _ _ e _ S s
  exact Neutral.flip (X:=Lᵒᵈ) (first_uni (L:=Lᵒᵈ) (e:=e) (T:=S) s.flip)

def claim_30 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (∀ (a : ℕ → L) (T : Bin L), Neutral (Low (a 1)) (a 1) T →
      joinSeq a T 1 = firstConstruction (a 1) T ∧ Uni (a 1) (firstConstruction (a 1) T)) ∧
    (∀ (b : ℕ → L) (S : Bin L), Neutral (High (b 1)) (b 1) S →
      joinSeq (Y:=Lᵒᵈ) b S 1 = firstConstruction (Y:=Lᵒᵈ) (b 1) S ∧
      Uni (b 1) (firstConstruction (Y:=Lᵒᵈ) (b 1) S))

theorem prove_claim_30 : claim_30 := by
  intro L _ _
  constructor
  · intro a T t
    exact ⟨(join_seq_eq a T 1).symm.trans (first_step _ _),first_uni t⟩
  intro b S s
  exact ⟨(join_seq_eq (Y:=Lᵒᵈ) b S 1).symm.trans (first_step _ _),
    Neutral.flip (X:=Lᵒᵈ) (first_uni (L:=Lᵒᵈ) (e:=b 1) (T:=S) s.flip)⟩

noncomputable def printedD (e a : Y) (T S : Bin Y) (x y : Y) :=
  if x ≤ e ∧ y ≤ e then T x y
  else if e < x ∧ e < y then S x y
  else if ¬ x ≤ e ∧ y ≤ e then x
  else if x ≤ e ∧ ¬ y ≤ e then y
  else S (x ⊔ a) (y ⊔ a)

theorem second_step (e : Y) (T S : Bin Y) :
    stepFormula e e T S = printedD e e T S := by
  rw [step_simplify le_rfl]
  funext x y
  unfold printedD extendAt
  split
  · rfl
  · next i =>
    by_cases c : e < x ∧ e < y
    · rw [ite_eq_left c,ite_eq_right c.1.not_ge,ite_eq_right c.2.not_ge,
        sup_eq_left.mpr c.1.le,sup_eq_left.mpr c.2.le]
    rw [ite_eq_right c]
    by_cases a : x ≤ e
    · simp [a,show ¬y ≤ e from fun b => i ⟨a,b⟩]
    simp [a]

theorem upper_base (t : Neutral (Low e) e T) (s : Neutral (High e) e S) :
    Uni e (printedD e e T S) := by
  have j : Initial e e T := ⟨t,fun _ _ _ a n => (n a).elim⟩
  have l : Neutral (Icc e ⊤) e S := by rw [Icc_top];exact s
  have f := (extend_initial j l).toNeutral
  rw [←step_simplify le_rfl,second_step,Low,Iic_top] at f
  exact f

def claim_31 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S : Bin L, Neutral (Low e) e T → Neutral (High e) e S →
      Uni e (printedD e e T S) ∧ Uni e (printedD (Y:=Lᵒᵈ) e e S T)

theorem prove_claim_31 : claim_31 := by
  intro L _ _ e _ T S t s
  exact ⟨upper_base t s,Neutral.flip (X:=Lᵒᵈ)
    (upper_base (L:=Lᵒᵈ) (e:=e) (T:=S) (S:=T) s.flip t.flip)⟩

def claim_32 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (T S : Bin L), middle e →
    Uni ⊤ T → Uni ⊥ S → Uni e (printedD e a T S) ∧ Uni e (printedD (Y:=Lᵒᵈ) e a S T)

def claim_33 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ S : Bin L, Neutral (High e) ⊤ S → Uni e (firstConstruction (Y:=Lᵒᵈ) e S)

theorem refute_claim_33 : ¬ claim_33 := by
  intro h
  let e : Fin 3 := 1
  have s : Neutral (High e) ⊤ (fun x y => x ⊓ y) := by
    have g : Neutral univ ⊤ (fun x y : Fin 3 => x ⊓ y) := (meet_best _).1
    exact g.restrict (subset_univ _) (show e ≤ ⊤ from le_top) (fun x a y b => (show e ≤ x ⊓ y from le_inf a b))
  have r := (h _ e three_limit.1 _ s).unit ⊤ trivial
  have i : e ≤ ⊤ := le_top
  change firstConstruction (Y:=(Fin 3)ᵒᵈ) e (fun x y => x ⊔ y) e (⊤ : Fin 3) = (⊤ : Fin 3) at r
  have g (Y : Type) [Lattice Y] (e v : Y) (S : Bin Y) (l : v ≤ e) :
      firstConstruction e S e v = S e v := ite_eq_left ⟨le_rfl,l⟩
  have w := g (Fin 3)ᵒᵈ e (⊤ : Fin 3) (fun x y => x ⊔ y) i
  exact three_limit.1.2.ne ((inf_top_eq e).symm.trans (w.symm.trans r))

noncomputable def abrupt (x y : Fin 3) : Fin 3 :=
  if x = ⊤ then y else if y = ⊤ then x else ⊥

theorem abrupt_good : Uni ⊤ abrupt := by
  refine ⟨⟨⟨fun _ _ _ _ => trivial,?_,?_⟩,?_⟩,trivial,?_⟩
  · intro x _ y _
    exact (by decide +kernel : ∀ x y, abrupt x y = abrupt y x) x y
  · intro x _ y _ z _
    exact (by decide +kernel : ∀ x y z, abrupt (abrupt x y) z = abrupt x (abrupt y z)) x y z
  · intro x _ y _ z _
    exact (by decide +kernel : ∀ x y z, y ≤ z → abrupt x y ≤ abrupt x z) x y z
  · intro x _
    simp [abrupt]

theorem refute_claim_32 : ¬ claim_32 := by
  intro h
  have t := (h (Fin 3) 1 1 abrupt _ three_limit.1 abrupt_good (prove_claim_1 _).2.1).1
  have q := t.unit 1 trivial
  rw [printedD,ite_eq_left ⟨le_rfl,le_rfl⟩] at q
  exact (by decide +kernel : abrupt 1 1 ≠ 1) q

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

def figI : Chart 7 where
  base := 0
  peak := 6
  le x y := Nat.testBit (![127,126,100,104,112,96,64] x) y.val
  j := ![![0,1,2,3,4,5,6],
    ![1,1,2,3,4,5,6],
    ![2,2,2,5,5,5,6],
    ![3,3,5,3,5,5,6],
    ![4,4,5,5,4,5,6],
    ![5,5,5,5,5,5,6],
    ![6,6,6,6,6,6,6]]
  m := ![![0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1],
    ![0,1,2,1,1,2,2],
    ![0,1,1,3,1,3,3],
    ![0,1,1,1,4,4,4],
    ![0,1,2,3,4,5,5],
    ![0,1,2,3,4,5,6]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def values1 : Bin (Fin 7) := ![![0,0,0,3,4,0,6],
    ![0,1,1,3,4,1,6],
    ![0,1,2,3,4,5,6],
    ![3,3,3,3,5,3,6],
    ![4,4,4,5,4,4,6],
    ![0,1,5,3,4,5,6],
    ![6,6,6,6,6,6,6]]

def values2 : Bin (Fin 7) := ![![0,0,0,0,0,0,0],
    ![0,1,1,3,4,5,6],
    ![0,1,2,3,4,5,6],
    ![0,3,3,3,1,3,3],
    ![0,4,4,1,4,4,4],
    ![0,5,5,3,4,5,6],
    ![0,6,6,3,4,6,6]]

def values3 : Bin (Fin 7) := ![![0,0,0,0,0,0,0],
    ![0,1,1,3,4,1,6],
    ![0,1,2,3,4,5,6],
    ![0,3,3,3,5,3,6],
    ![0,4,4,5,4,4,6],
    ![0,1,5,3,4,5,6],
    ![0,6,6,6,6,6,6]]

def values4 : Bin (Fin 7) := ![![0,0,0,0,0,0,6],
    ![0,1,1,3,4,5,6],
    ![0,1,2,3,4,5,6],
    ![0,3,3,3,1,3,6],
    ![0,4,4,1,4,4,6],
    ![0,5,5,3,4,5,6],
    ![6,6,6,6,6,6,6]]

def figII : Chart 8 where
  base := 0
  peak := 7
  le x y := Nat.testBit (![255,254,196,216,208,224,192,128] x) y.val
  j := ![![0,1,2,3,4,5,6,7],
    ![1,1,2,3,4,5,6,7],
    ![2,2,2,6,6,6,6,7],
    ![3,3,6,3,4,6,6,7],
    ![4,4,6,4,4,6,6,7],
    ![5,5,6,6,6,5,6,7],
    ![6,6,6,6,6,6,6,7],
    ![7,7,7,7,7,7,7,7]]
  m := ![![0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1],
    ![0,1,2,1,1,1,2,2],
    ![0,1,1,3,3,1,3,3],
    ![0,1,1,3,4,1,4,4],
    ![0,1,1,1,1,5,5,5],
    ![0,1,2,3,4,5,6,6],
    ![0,1,2,3,4,5,6,7]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def values5 : Bin (Fin 8) := ![![0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1],
    ![0,1,2,3,4,5,6,7],
    ![0,1,3,3,4,6,7,7],
    ![0,1,4,4,4,6,7,7],
    ![0,1,5,6,6,5,7,7],
    ![0,1,6,7,7,7,7,7],
    ![0,1,7,7,7,7,7,7]]

def values6 : Bin (Fin 8) := ![![0,0,0,0,0,0,6,7],
    ![0,0,1,0,0,0,6,7],
    ![0,1,2,3,4,5,6,7],
    ![0,0,3,3,3,1,6,7],
    ![0,0,4,3,4,1,6,7],
    ![0,0,5,1,1,5,6,7],
    ![6,6,6,6,6,6,6,7],
    ![7,7,7,7,7,7,7,7]]

def op (M : Chart N) (p : Bin (Fin N)) (x y : Dot M) : Dot M := ⟨p x.id y.id⟩

theorem conflict {e : Y} (o : Bin Y) (a b c p q : Y)
    (k : o a (o b c) = p) (l : o (o a b) c = q) (w : p ≠ q) : ¬Uni e o := by
  intro u
  exact w (k.symm.trans ((u.assoc a trivial b trivial c trivial).symm.trans l))

abbrev Ione := Dot figI
abbrev Itwo := Dot figII

def claim_34 : Prop :=
  let W := op figI values1
  W ⟨1⟩ (W ⟨3⟩ ⟨4⟩) = ⟨1⟩ ∧ W (W ⟨1⟩ ⟨3⟩) ⟨4⟩ = ⟨5⟩ ∧ ¬Uni (⟨2⟩ : Ione) W

theorem prove_claim_34 : claim_34 :=
  ⟨rfl,rfl,conflict (op figI values1) ⟨1⟩ ⟨3⟩ ⟨4⟩ ⟨1⟩ ⟨5⟩ rfl rfl (by decide)⟩

def claim_35 : Prop :=
  let W := op figI values2
  W ⟨5⟩ (W ⟨3⟩ ⟨4⟩) = ⟨5⟩ ∧ W (W ⟨5⟩ ⟨3⟩) ⟨4⟩ = ⟨1⟩ ∧ ¬Uni (⟨2⟩ : Ione) W

theorem prove_claim_35 : claim_35 :=
  ⟨rfl,rfl,conflict (op figI values2) ⟨5⟩ ⟨3⟩ ⟨4⟩ ⟨5⟩ ⟨1⟩ rfl rfl (by decide)⟩

def claim_36 : Prop :=
  let W := op figI values3
  W ⟨1⟩ (W ⟨3⟩ ⟨4⟩) = ⟨1⟩ ∧ W (W ⟨1⟩ ⟨3⟩) ⟨4⟩ = ⟨5⟩ ∧ ¬Uni (⟨2⟩ : Ione) W

theorem prove_claim_36 : claim_36 :=
  ⟨rfl,rfl,conflict (op figI values3) ⟨1⟩ ⟨3⟩ ⟨4⟩ ⟨1⟩ ⟨5⟩ rfl rfl (by decide)⟩

def claim_37 : Prop :=
  let W := op figI values4
  W ⟨5⟩ (W ⟨3⟩ ⟨4⟩) = ⟨5⟩ ∧ W (W ⟨5⟩ ⟨3⟩) ⟨4⟩ = ⟨1⟩ ∧ ¬Uni (⟨2⟩ : Ione) W

theorem prove_claim_37 : claim_37 :=
  ⟨rfl,rfl,conflict (op figI values4) ⟨5⟩ ⟨3⟩ ⟨4⟩ ⟨5⟩ ⟨1⟩ rfl rfl (by decide)⟩

def claim_38 : Prop :=
  let W := op figII values5
  W ⟨5⟩ (W ⟨3⟩ ⟨4⟩) = ⟨6⟩ ∧ W (W ⟨5⟩ ⟨3⟩) ⟨4⟩ = ⟨7⟩ ∧ ¬Uni (⟨2⟩ : Itwo) W

theorem prove_claim_38 : claim_38 :=
  ⟨rfl,rfl,conflict (op figII values5) ⟨5⟩ ⟨3⟩ ⟨4⟩ ⟨6⟩ ⟨7⟩ rfl rfl (by decide)⟩

def claim_39 : Prop :=
  let W := op figII values6
  W ⟨5⟩ (W ⟨3⟩ ⟨4⟩) = ⟨1⟩ ∧ W (W ⟨5⟩ ⟨3⟩) ⟨4⟩ = ⟨0⟩ ∧ ¬Uni (⟨2⟩ : Itwo) W

theorem prove_claim_39 : claim_39 :=
  ⟨rfl,rfl,conflict (op figII values6) ⟨5⟩ ⟨3⟩ ⟨4⟩ ⟨1⟩ ⟨0⟩ rfl rfl (by decide)⟩

def boolPrefer {X : Type} (a : X → Bool) (P Q : Bin X) (x y : X) : X :=
  if a x then if a y then P x y else x else if a y then y else Q x y

structure Encoding (Y : Type) [Lattice Y] [BoundedOrder Y] (N : ℕ) where
  label : Y → Fin N
  inj : Function.Injective label
  top : Fin N
  bot : Fin N
  le : Fin N → Fin N → Bool
  topLab : label ⊤ = top
  botLab : label ⊥ = bot
  compare : ∀ x y, x ≤ y ↔ le (label x) (label y)

variable {Z : Type} [Lattice Z] [BoundedOrder Z] {E : Encoding Z N} {r p q : Bin (Fin N)}
  {G J F : Bin Z} {o : Z}

def Encoding.carry (E : Encoding Z N) (G : Bin Z) (p : Bin (Fin N)) :=
  ∀ x y, E.label (G x y) = p (E.label x) (E.label y)

theorem Encoding.matches (a : E.carry G p) (q : Bin (Fin N))
    (k : ∀ i j, p i j = q i j) (c : E.carry J q) : G = J := by
  funext x y
  exact E.inj ((a _ _).trans ((k _ _).trans (c x y).symm))

theorem Encoding.pref (a : E.carry G p) (b : E.carry J q) (A : Set Z)
    (g : Fin N → Bool) (k : ∀ x, x ∈ A ↔ g (E.label x)) :
    E.carry (prefer A G J) (boolPrefer g p q) := by
  intro x y
  by_cases i : x ∈ A <;> by_cases j : y ∈ A <;>
    simp [prefer,boolPrefer,←k,i,j,a x y,b x y]

def Encoding.lt (E : Encoding Z N) (x y : Fin N) := E.le x y && !(E.le y x)
def Encoding.side (E : Encoding Z N) (x y : Fin N) := !(E.le x y) && !(E.le y x)

theorem Encoding.less (E : Encoding Z N) (x y : Z) : x < y ↔ E.lt (E.label x) (E.label y) := by
  simp [Encoding.lt,lt_iff_le_not_ge,E.compare]

theorem Encoding.aside (E : Encoding Z N) (x y : Z) :
    sideways x y ↔ E.side (E.label x) (E.label y) := by
  simp [Encoding.side,sideways,E.compare,and_comm]

theorem Encoding.single (E : Encoding Z N) (x y : Z) :
    x = y ↔ (E.label x == E.label y) := by simp [E.inj.eq_iff]

def codeStage (E : Encoding Z N) (o : Fin N) (p q r : Bin (Fin N)) :=
  boolPrefer (fun x => E.side o x || x == E.top) r (boolPrefer (fun x => E.lt x o) p q)

theorem Encoding.full (a : E.carry G p) (b : E.carry J q) (c : E.carry F r) (o : Z) :
    E.carry (stage o G J F) (codeStage E (E.label o) p q r) := by
  refine Encoding.pref c (Encoding.pref a b (Iio o) (fun x => E.lt x (E.label o)) (fun x => E.less x o))
    {x | pass o x} (fun x => E.side (E.label o) x || x == E.top) ?_
  intro x
  change pass o x ↔ (E.side (E.label o) (E.label x) || E.label x == E.top) = true
  rw [pass,E.aside,E.single x ⊤,E.topLab,Bool.or_eq_true]

def codeUp (E : Encoding Z N) (o : Fin N) (r : Bin (Fin N)) :=
  boolPrefer (E.lt o) r (fun _ _ => o)

def codeStop (E : Encoding Z N) (p : Bin (Fin N)) :=
  boolPrefer (fun x => x == E.bot) (fun _ _ => E.bot) p

theorem Encoding.up (a : E.carry G p) (o : Z) :
    E.carry (raised o G) (codeUp E (E.label o) p) :=
  Encoding.pref a (fun _ _ => rfl) (Ioi o) (E.lt (E.label o)) (fun x => E.less o x)

theorem Encoding.stopped (a : E.carry G p) :
    E.carry (stop G) (codeStop E p) := by
  refine Encoding.pref (fun _ _ => E.botLab) a {⊥} (fun x => x == E.bot) ?_
  intro x
  rw [mem_singleton_iff,E.single x ⊥,E.botLab]

def codeFive (E : Encoding Z N) (o : Fin N) (p r : Bin (Fin N)) (x y : Fin N) :=
  if E.le x o ∧ E.le y o then p x y
  else if E.lt x o ∨ E.lt y o then p x y
  else if x = o then y else if y = o then x
  else if E.side o x ∧ E.side o y then r x y else E.top

theorem Encoding.five (a : E.carry (fun x y => x ⊓ y) p) (c : E.carry F r) (o : Z) :
    E.carry (fifth o (fun x y => x ⊓ y) F) (codeFive E (E.label o) p r) := by
  intro x y
  have k : E.label (x ⊓ y) = p (E.label x) (E.label y) := a x y
  simp only [fifth,metBlock,peak,codeFive,apply_ite E.label,E.less,E.aside,E.compare,
    k,c x y,E.topLab,E.inj.eq_iff]

def encode (M : Chart N) : Encoding (Dot M) N :=
  ⟨Dot.id,dot_inj,M.peak,M.base,M.le,rfl,rfl,fun _ _ => .rfl⟩

def invert (M : Chart N) : Encoding (Dot M)ᵒᵈ N :=
  ⟨Dot.id,dot_inj,M.base,M.peak,fun x y => M.le y x,rfl,rfl,fun _ _ => .rfl⟩

theorem enInf (M : Chart N) : (encode M).carry (fun x y => x ⊓ y) M.m := fun _ _ => rfl
theorem enSup (M : Chart N) : (encode M).carry (fun x y => x ⊔ y) M.j := fun _ _ => rfl
theorem inInf (M : Chart N) : (invert M).carry (fun x y => x ⊓ y) M.j := fun _ _ => rfl
theorem inSup (M : Chart N) : (invert M).carry (fun x y => x ⊔ y) M.m := fun _ _ => rfl

def claim_40 : Prop :=
  uOne (⟨2⟩ : Ione) (fun x y => x ⊓ y) (fun x y => x ⊔ y) = op figI values1

theorem prove_claim_40 : claim_40 := by
  have t := Encoding.full (enInf figI) (enSup figI) (enSup figI) (⟨2⟩ : Ione)
  exact Encoding.matches t values1 (by decide +kernel)
    (show (encode figI).carry (op figI values1) values1 from fun _ _ => rfl)

def claim_41 : Prop :=
  uOne (L:=Ioneᵒᵈ) (⟨2⟩ : Ione) (fun x y => x ⊓ y) (fun x y => x ⊔ y) = op figI values2

theorem prove_claim_41 : claim_41 := by
  have t := Encoding.full (inInf figI) (inSup figI) (inSup figI) (⟨2⟩ : Ione)
  exact Encoding.matches t values2 (by decide +kernel)
    (show (invert figI).carry (op figI values2) values2 from fun _ _ => rfl)

def claim_42 : Prop :=
  uThree (⟨2⟩ : Ione) (fun x y => x ⊓ y) (fun x y => x ⊔ y) = op figI values3

theorem prove_claim_42 : claim_42 := by
  have t := Encoding.stopped (Encoding.full (enInf figI) (Encoding.up (enSup figI) (⟨2⟩ : Ione)) (enSup figI) (⟨2⟩ : Ione))
  exact Encoding.matches t values3 (by decide +kernel)
    (show (encode figI).carry (op figI values3) values3 from fun _ _ => rfl)

def claim_43 : Prop :=
  uThree (L:=Ioneᵒᵈ) (⟨2⟩ : Ione) (fun x y => x ⊓ y) (fun x y => x ⊔ y) = op figI values4

theorem prove_claim_43 : claim_43 := by
  have t := Encoding.stopped (Encoding.full (inInf figI) (Encoding.up (inSup figI) (⟨2⟩ : Ione)) (inSup figI) (⟨2⟩ : Ione))
  exact Encoding.matches t values4 (by decide +kernel)
    (show (invert figI).carry (op figI values4) values4 from fun _ _ => rfl)

def claim_44 : Prop :=
  fifth (⟨2⟩ : Itwo) (fun x y => x ⊓ y) (fun x y => x ⊔ y) = op figII values5

theorem prove_claim_44 : claim_44 := by
  have t := Encoding.five (enInf figII) (enSup figII) (⟨2⟩ : Itwo)
  exact Encoding.matches t values5 (by decide +kernel)
    (show (encode figII).carry (op figII values5) values5 from fun _ _ => rfl)

def claim_45 : Prop :=
  fifth (L:=Itwoᵒᵈ) (⟨2⟩ : Itwo) (fun x y => x ⊓ y) (fun x y => x ⊔ y) = op figII values6

theorem prove_claim_45 : claim_45 := by
  have t := Encoding.five (inInf figII) (inSup figII) (⟨2⟩ : Itwo)
  exact Encoding.matches t values6 (by decide +kernel)
    (show (invert figII).carry (op figII values6) values6 from fun _ _ => rfl)

def special : Set Bool := {true}
def west : Set Bool := {false}

theorem special_mid : middle special := by
  refine ⟨lt_iff_le_not_ge.mpr ⟨bot_le,fun h => ?_⟩,lt_iff_le_not_ge.mpr ⟨le_top,fun h => ?_⟩⟩
  · exact (h (show true ∈ special from rfl) : true ∈ (⊥ : Set Bool))
  · exact Bool.false_ne_true (h (show false ∈ (⊤ : Set Bool) from trivial) : false ∈ special)

theorem west_side : sideways special west := by
  exact ⟨fun h => Bool.false_ne_true (h (show false ∈ west from rfl)),
    fun h => Bool.false_ne_true.symm (h (show true ∈ special from rfl))⟩

theorem special_high (x : Set Bool) (a : special ≤ x) (b : x < ⊤) : x = special := by
  refine le_antisymm ?_ a
  intro u i
  cases u
  · exact (b.not_ge (by
      intro v _
      cases v
      · exact i
      exact a (show true ∈ special from rfl))).elim
  rfl

theorem special_sep : separated special := by
  intro x i y a b
  rw [special_high y a b]
  exact i

theorem special_pos : staysAbove special (fun x y => x ⊓ y) := by
  have f (x : Set Bool) (a : ⊥ < x) (b : x ≤ special) : x = special := by
    obtain ⟨y,c⟩ := Set.nonempty_iff_ne_empty.mpr a.ne'
    have d : y = true := b c
    exact le_antisymm b (by rw [d] at c;exact singleton_subset_iff.mpr c)
  intro x y a b c d
  simpa [f x a b,f y c d] using special_mid.1

theorem special_r : staysBelow special (raised special (fun _ _ => ⊤)) := by
  intro x y i j k l
  rw [special_high x i j,raised_unit _ k]
  exact l

theorem diamond_example :
    sideways special west ∧ separated special ∧
    Uni special (uThree special (fun x y => x ⊓ y) (fun _ _ => ⊤)) ∧
    Uni special (uR special (fun x y => x ⊓ y) (fun _ _ => ⊤)) ∧
    ¬ belowTop (fun _ _ : Set Bool => (⊤ : Set Bool)) :=
  ⟨west_side,special_sep,
    stop_good special_mid (lowMeet _) (raised_high (constantTop _) _) (constantTop _)
      special_sep special_pos special_r,
    stage_good special_mid.2 (lowMeet _) (raised_high (constantTop _) _) (constantTop _)
      special_sep special_r,
    fun h => lt_irrefl _ (h special special special_mid.2 special_mid.2)⟩

def claim_46 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    separated e → (∃ z, sideways e z) → ∀ T S : Bin L, Neutral (Low e) e T →
    Neutral (High e) e S → (Uni e (stop (uOne e T S)) ↔ staysAbove e T ∧ staysBelow e S)

theorem prove_claim_46 : claim_46 := by
  rintro L _ _ e m h ⟨z,w⟩ T S t s
  have v : ∃ x, ⊥ < x ∧ ¬e ≤ x := ⟨z,lt_iff_le_not_ge.mpr
    ⟨bot_le,fun g => w.1 (g.trans bot_le)⟩,w.2⟩
  simpa only [v,true_implies,uOne] using exactStop m t s (joinRising _) h

def claim_47 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    separated e → (∃ z, sideways e z) → ∀ T R : Bin L, Neutral (Low e) e T →
    Rising univ R → (Uni e (uThree e T R) → belowTop R)

theorem refute_claim_47 : ¬claim_47 := fun h => diamond_example.2.2.2.2
  (h _ _ special_mid special_sep ⟨_,west_side⟩ _ _ (lowMeet _) (constantTop _)
    diamond_example.2.2.1)

def claim_48 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    separated e → (∃ z, sideways e z) → ∀ T R : Bin L, Neutral (Low e) e T →
    Rising univ R → (Uni e (uR e T R) → belowTop R)

theorem refute_claim_48 : ¬claim_48 := fun h => diamond_example.2.2.2.2
  (h _ _ special_mid special_sep ⟨_,west_side⟩ _ _ (lowMeet _) (constantTop _)
    diamond_example.2.2.2.1)

def atEdge (e x : L) := sideways e x ∨ x = ⊤

theorem stage_edge (m : middle e) (i : atEdge e x) :
    stage e T S R x ⊥ = x ∧ stage e T S R ⊥ x = x := by
  have u : pass e x := i
  have j := no_low_pass m.2 (show ⊥ ≤ e from bot_le)
  simp [stage,prefer,u,j]

def claim_49 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S T' S' : Bin L, ∀ x, atEdge e x →
      uOne e T S x ⊥ = x ∧ uOne e T S ⊥ x = x ∧
      stop (uOne e T' S') x ⊥ = ⊥ ∧ stop (uOne e T' S') ⊥ x = ⊥ ∧ x ≠ ⊥

theorem prove_claim_49 : claim_49 := by
  intro L _ _ e m T S T' S' x i
  have a := stage_edge (T:=T) (S:=S) (R:=fun a b => a ⊔ b) m i
  exact ⟨a.1,a.2,stop_right _ _,stop_zero _ _,fun u => no_low_pass m.2 (u.le.trans bot_le) i⟩

def claim_50 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T R T' R' : Bin L, ∀ x, atEdge e x →
      uThree e T R x ⊥ = ⊥ ∧ uThree e T R ⊥ x = ⊥ ∧
      uR e T' R' x ⊥ = x ∧ uR e T' R' ⊥ x = x ∧ x ≠ ⊥

theorem prove_claim_50 : claim_50 := by
  intro L _ _ e m T R T' R' x i
  have a := stage_edge (T:=T') (S:=raised e R') (R:=R') m i
  exact ⟨stop_right _ _,stop_zero _ _,a.1,a.2,fun u => no_low_pass m.2 (u.le.trans bot_le) i⟩

def claim_51 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S R : Bin L, Neutral (Low e) e T → Neutral (High e) e S → Rising univ R →
      (Uni e (stop (uOne e T S)) → staysAbove e (stop (uOne e T S))) ∧
      (Uni e (uThree e T R) → staysAbove e (uThree e T R))

theorem stop_inside (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (p : Uni e (stop (stage e T S R))) : staysAbove e (stop (stage e T S R)) := by
  intro x y i a j b
  rw [stop_pos i j,stage_lo m.2 t s a b]
  exact stop_needs m t s p x y i a j b

theorem prove_claim_51 : claim_51 := by
  intro L _ _ e m T S R t s r
  exact ⟨stop_inside m t s,stop_inside m t (raised_high r _)⟩

def claim_52 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (e : L) (T S R : Bin L),
    middle e ∧ separated e ∧ Neutral (Low e) e T ∧ Neutral (High e) e S ∧ Rising univ R ∧
    staysBelow e S ∧ belowTop R ∧ ¬staysAbove e T ∧ Uni e (uOne e T S) ∧ Uni e (uR e T R) ∧
    ∃ x y, ⊥ < x ∧ x < e ∧ ⊥ < y ∧ y < e ∧ uOne e T S x y = ⊥ ∧ uR e T R x y = ⊥

theorem prove_claim_52 : claim_52 := by
  let e : Fin 4 := 2
  let T := raised (L:=(Fin 4)ᵒᵈ) e (fun _ _ => ⊤)
  let S := fun a b : Fin 4 => a ⊔ b
  have m : middle e := ⟨by decide,by decide⟩
  have r := joinRising (Fin 4)
  have s : Neutral (High e) e S := Neutral.flip (X:=(Fin 4)ᵒᵈ) (lowMeet (L:=(Fin 4)ᵒᵈ) e)
  have t : Neutral (Low e) e T := Neutral.flip (X:=(Fin 4)ᵒᵈ)
    (raised_high (L:=(Fin 4)ᵒᵈ) (constantTop (Fin 4)ᵒᵈ) e)
  have a : belowTop S := by
    intro x y k l
    exact max_lt k l
  have b : staysBelow e S := fun _ _ _ k _ l => a _ _ k l
  have p : T (1 : Fin 4) (1 : Fin 4) = (⊥ : Fin 4) := by
    have f : ∀ (Y : Type) [Lattice Y] (d x : Y) (K : Bin Y), d < x → raised d K x x = K x x :=
      fun _ _ _ _ _ k => by simp [raised,prefer,k]
    exact f (Fin 4)ᵒᵈ e (1:Fin 4) (fun _ _ => ⊤) (by decide)
  refine ⟨Fin 4,inferInstance,inferInstance,e,T,S,S,m,separated_chain _,t,s,r,b,a,?_,
    stage_good m.2 t s r (separated_chain _) b,
    (prove_claim_15 _ _ m).1 _ _ t r a (separated_chain _),1,1,
    by decide,by decide,by decide,by decide,?_,?_⟩
  · intro h
    have f := h 1 1 (by decide) (by decide) (by decide) (by decide)
    rw [p] at f
    exact lt_irrefl _ f
  · exact (stage_lo m.2 t s (by decide) (by decide)).trans p
  · exact (stage_lo m.2 t (raised_high r _) (by decide) (by decide)).trans p

noncomputable def expandedStage (e : L) (T S R : Bin L) (x y : L) :=
  if x ≤ e ∧ y ≤ e then T x y else
  if e ≤ x ∧ e ≤ y then S x y else
  if sideways e x ∧ sideways e y then R x y else
  if x = ⊤ ∨ y = ⊤ then x ⊔ y else
  if sideways e x then x else
  if sideways e y then y else x ⊓ y

theorem stage_as_cases (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) : stage e T S R = expandedStage e T S R := by
  funext x y
  unfold expandedStage
  split
  · next h => exact stage_lo m.2 t s h.1 h.2
  next lo =>
    split
    · next h => exact stage_hi s r h.1 h.2
    next hi =>
      split
      · next h =>
        have a : pass e x := Or.inl h.1
        have b : pass e y := Or.inl h.2
        simp [stage,prefer,a,b]
      next side =>
        split
        · next h =>
          rcases h with rfl | rfl
          · have a : pass e ⊤ := Or.inr rfl
            have b := top_unique (r.above ⊤ trivial y trivial)
            simp [stage,prefer,a,b]
          have a : pass e ⊤ := Or.inr rfl
          have b := top_unique (r.aboveR (x:=x) (y:=⊤) trivial trivial)
          simp [stage,prefer,a,b]
        next nt =>
          have u : x ≠ ⊤ := fun h => nt (.inl h)
          have v : y ≠ ⊤ := fun h => nt (.inr h)
          split
          · next i =>
            have a : pass e x := .inl i
            have b : ¬pass e y := fun h => side ⟨i,h.resolve_right v⟩
            simp [stage,prefer,a,b]
          next i =>
            have a : ¬pass e x := fun h => i (h.resolve_right u)
            split
            · next j =>
              have b : pass e y := .inl j
              simp [stage,prefer,a,b]
            next j =>
              have b : ¬pass e y := fun h => j (h.resolve_right v)
              simp only [stage,prefer,mem_ofPred_eq,ite_eq_right a,ite_eq_right b]
              rcases either_notSide i with l|l <;> rcases either_notSide j with k|k
              · exact (lo ⟨l.le,k.le⟩).elim
              · exact (lowerFirst_lt l k).trans (inf_eq_left.mpr (l.le.trans k)).symm
              · exact (lowerFirst_gt l k).trans (inf_eq_right.mpr (k.le.trans l)).symm
              exact (hi ⟨l,k⟩).elim

theorem stage_zero_iff (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (_r : Rising univ R) :
    stage e T S R ⊥ x = (if pass e x then x else ⊥) ∧
    stage e T S R x ⊥ = (if pass e x then x else ⊥) := by
  by_cases a : pass e x
  · rw [ite_eq_left a]
    exact (stage_edge m a).symm
  rw [ite_eq_right a]
  rcases either_notSide (pass.side a) with h|h
  · rw [stage_lo m.2 t s bot_le h.le,stage_lo m.2 t s h.le bot_le,t.comm x h.le ⊥ bot_le]
    exact ⟨bot_unique (below t bot_le h.le),bot_unique (below t bot_le h.le)⟩
  have u := stage_mixed (T:=T) (S:=S) (R:=R) m m.1 h (pass.notFull a)
  have v := no_low_pass m.2 (show ⊥ ≤ e from bot_le)
  exact ⟨u,by simp [stage,prefer,a,v,lowerFirst_gt h m.1]⟩

omit [BoundedOrder L] in
theorem raised_cases (r : Rising univ R) (i : e ≤ x) (j : e ≤ y) :
    raised e R x y = if e < x ∧ e < y then R x y else x ⊔ y := by
  rcases i.eq_or_lt with l|l
  · subst x
    simp [raised_unit y j,sup_eq_right.mpr j]
  rcases j.eq_or_lt with k|k
  · subst y
    rw [(raised_high r e).right l.le,ite_eq_right (by simp),sup_eq_left.mpr l.le]
  simp [raised,prefer,l,k]

def claim_53 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S R : Bin L, Neutral (Low e) e T → Neutral (High e) e S → Rising univ R →
    ∀ x y, (uOne e T S x y ≠ stop (uOne e T S) x y ↔
      (x = ⊥ ∧ atEdge e y) ∨ (y = ⊥ ∧ atEdge e x)) ∧
      (uR e T R x y ≠ uThree e T R x y ↔
      (x = ⊥ ∧ atEdge e y) ∨ (y = ⊥ ∧ atEdge e x))

theorem stage_compare (m : middle e) (t : Neutral (Low e) e T) (s : Neutral (High e) e S)
    (r : Rising univ R) (x y : L) :
    stage e T S R x y ≠ stop (stage e T S R) x y ↔
      (x = ⊥ ∧ atEdge e y) ∨ (y = ⊥ ∧ atEdge e x) := by
  have f (w : L) (h : pass e w) : w ≠ ⊥ := fun a => no_low_pass m.2 (a.le.trans bot_le) h
  have b : ¬pass e ⊥ := no_low_pass m.2 bot_le
  change _ ↔ (_ ∧ pass e y) ∨ (_ ∧ pass e x)
  by_cases i : x = ⊥
  · subst x
    rw [(stage_zero_iff m t s r).1,stop_zero]
    by_cases p : pass e y
    · simp [p,f y p]
    simp [p,b]
  by_cases j : y = ⊥
  · subst y
    rw [(stage_zero_iff m t s r).2,stop_right]
    by_cases p : pass e x
    · simp [p,i]
    simp [p,i]
  rw [stop_pos (bot_lt_iff_ne_bot.mpr i) (bot_lt_iff_ne_bot.mpr j)]
  simp [i,j]

theorem prove_claim_53 : claim_53 := by
  intro L _ _ e m T S R t s r x y
  exact ⟨stage_compare m t s (joinRising _) x y,stage_compare m t (raised_high r _) r x y⟩

def claim_54 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ T S F : Bin L, Neutral (Low e) e T → Neutral (High e) e S → Falling univ F →
    let V := uOne (L:=Lᵒᵈ) e S T
    let W := uR (L:=Lᵒᵈ) e S F
    (∀ x y : L, (V x y ≠ stop (L:=Lᵒᵈ) V x y ↔
      (x = ⊤ ∧ (sideways e y ∨ y = ⊥)) ∨ (y = ⊤ ∧ (sideways e x ∨ x = ⊥))) ∧
      (W x y ≠ uThree (L:=Lᵒᵈ) e S F x y ↔
      (x = ⊤ ∧ (sideways e y ∨ y = ⊥)) ∨ (y = ⊤ ∧ (sideways e x ∨ x = ⊥)))) ∧
    (Uni e (stop (L:=Lᵒᵈ) V) → staysBelow e (stop (L:=Lᵒᵈ) V) ∧ staysBelow e S) ∧
    (Uni e (uThree (L:=Lᵒᵈ) e S F) → staysBelow e (uThree (L:=Lᵒᵈ) e S F) ∧ staysBelow e S)

theorem prove_claim_54 : claim_54 := by
  intro L _ _ e m T S F t s f V W
  have v : middle (L:=Lᵒᵈ) e := ⟨m.2,m.1⟩
  have a := prove_claim_53 Lᵒᵈ e v S T F s.flip t.flip f
  have b := prove_claim_51 Lᵒᵈ e v S T F s.flip t.flip f
  have c (x : L) : atEdge (L:=Lᵒᵈ) e x ↔ (sideways e x ∨ x = ⊥) :=
    or_congr and_comm Iff.rfl
  have d {G : Bin L} (h : staysAbove (L:=Lᵒᵈ) e G) : staysBelow e G :=
    fun _ _ i j k l => h _ _ j i l k
  refine ⟨fun x y => ?_,fun h => ?_,fun h => ?_⟩
  · simp only [← c]
    exact a x y
  · exact ⟨d (b.1 h.flip),d (stop_needs (L:=Lᵒᵈ) v s.flip t.flip h.flip)⟩
  · exact ⟨d (b.2 h.flip),d (stop_needs (L:=Lᵒᵈ) v s.flip (raised_high (L:=Lᵒᵈ) f e) h.flip)⟩

def claim_55 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (e : L) (T S F : Bin L),
    middle e ∧ separated (L:=Lᵒᵈ) e ∧ Neutral (Low e) e T ∧ Neutral (High e) e S ∧ Falling univ F ∧
    staysAbove e T ∧ (∀ x y, ⊥ < x → ⊥ < y → ⊥ < F x y) ∧ ¬staysBelow e S ∧
    Uni e (uOne (L:=Lᵒᵈ) e S T) ∧ Uni e (uR (L:=Lᵒᵈ) e S F) ∧
    ∃ x y, e < x ∧ x < ⊤ ∧ e < y ∧ y < ⊤ ∧
      uOne (L:=Lᵒᵈ) e S T x y = (⊤ : L) ∧ uR (L:=Lᵒᵈ) e S F x y = (⊤ : L)

theorem prove_claim_55 : claim_55 := by
  obtain ⟨L,_,_,e,T,S,R,m,h,t,s,r,u,k,n,a,b,x,y,i,j,l,w,f,g⟩ := prove_claim_52
  refine ⟨Lᵒᵈ,inferInstance,inferInstance,e,S,T,R,⟨m.2,m.1⟩,h,s.flip,t.flip,r,
    fun x y i j l w => u x y j i w l,k,?_,a.flip,b.flip,x,y,j,i,w,l,f,g⟩
  exact fun v => n fun x y i j l w => v x y j i w l

def claim_56 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (T S : Bin L), middle e →
    Uni ⊤ T → Uni ⊥ S → Uni e (printedD (Y:=Lᵒᵈ) e a S T)

theorem refute_claim_56 : ¬claim_56 := by
  intro h
  have t := h (Fin 3)ᵒᵈ 1 1 _ abrupt ⟨three_limit.1.2,three_limit.1.1⟩
    (prove_claim_1 _).1.1 abrupt_good.flip
  have q := t.unit 1 trivial
  change printedD (Y:=Fin 3) 1 1 abrupt (fun x y => x ⊔ y) 1 1 = 1 at q
  rw [printedD,ite_eq_left ⟨le_rfl,le_rfl⟩] at q
  exact (by decide +kernel : abrupt 1 1 ≠ 1) q

theorem fail_separation (e a g c : L) (h : sideways e c)
    (i : ⊥ < a) (j : a < e) (k : e < g) (l : g < ⊤) (u : a < c) (v : c < g) :
    middle e ∧ ¬ separated e ∧ ¬ separated (L:=Lᵒᵈ) e := by
  exact ⟨⟨i.trans j,k.trans l⟩,fun f => (f c h g k.le l).1 v.le,
    fun f => (f c ⟨h.2,h.1⟩ a j.le i).1 u.le⟩

def claim_57 : Prop :=
  let e : Ione := ⟨2⟩
  let a : Ione := ⟨1⟩
  let g : Ione := ⟨5⟩
  middle e ∧ a < e ∧ e < g ∧
    (∀ w : Ione, w = ⟨3⟩ ∨ w = ⟨4⟩ → sideways e w ∧ a < w ∧ w < g) ∧
    ¬ separated e ∧ ¬ separated (L:=Ioneᵒᵈ) e

def claim_58 : Prop :=
  let e : Itwo := ⟨2⟩
  let a : Itwo := ⟨1⟩
  let g : Itwo := ⟨6⟩
  middle e ∧ a < e ∧ e < g ∧
    (∀ w : Itwo, w = ⟨3⟩ ∨ w = ⟨4⟩ ∨ w = ⟨5⟩ → sideways e w ∧ a < w ∧ w < g) ∧
    ¬ separated e ∧ ¬ separated (L:=Itwoᵒᵈ) e

instance chartDec (x y : Dot M) : Decidable (x ≤ y) :=
  (inferInstance : Decidable (M.le x.id y.id = true))

theorem prove_claim_57 : claim_57 := by
  let e : Ione := ⟨2⟩
  let a : Ione := ⟨1⟩
  let g : Ione := ⟨5⟩
  have h : ∀ w : Ione, w = ⟨3⟩ ∨ w = ⟨4⟩ → sideways e w ∧ a < w ∧ w < g := by
    rintro _ (rfl|rfl) <;> simp only [sideways,lt_iff_le_not_ge] <;> decide +kernel
  have f := h _ (.inl rfl)
  have i : a < e := (by rw [lt_iff_le_not_ge]; decide +kernel)
  have j : e < g := (by rw [lt_iff_le_not_ge]; decide +kernel)
  have q := fail_separation _ _ _ _ f.1 (by rw [lt_iff_le_not_ge]; decide +kernel) i j (by rw [lt_iff_le_not_ge]; decide +kernel) f.2.1 f.2.2
  exact ⟨q.1,i,j,h,q.2⟩

theorem prove_claim_58 : claim_58 := by
  let e : Itwo := ⟨2⟩
  let a : Itwo := ⟨1⟩
  let g : Itwo := ⟨6⟩
  have h : ∀ w : Itwo, w = ⟨3⟩ ∨ w = ⟨4⟩ ∨ w = ⟨5⟩ → sideways e w ∧ a < w ∧ w < g := by
    rintro _ (rfl|rfl|rfl) <;> simp only [sideways,lt_iff_le_not_ge] <;> decide +kernel
  have f := h _ (.inl rfl)
  have i : a < e := (by rw [lt_iff_le_not_ge]; decide +kernel)
  have j : e < g := (by rw [lt_iff_le_not_ge]; decide +kernel)
  have q := fail_separation _ _ _ _ f.1 (by rw [lt_iff_le_not_ge]; decide +kernel) i j (by rw [lt_iff_le_not_ge]; decide +kernel) f.2.1 f.2.2
  exact ⟨q.1,i,j,h,q.2⟩

def claim_59 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : ℕ → L) (T : Bin L) (S : ℕ → Bin L),
    seqOp a T S 1 = printedD (a 1) (a 1) T (S 2)

theorem prove_claim_59 : claim_59 :=
  fun _ _ _ _ _ _ => second_step _ _ _

noncomputable def stepBound (d a c : Y) (H K : Bin Y) (u v : Y) :=
  if u ≤ a ∧ v ≤ a then H u v
  else if a < u ∧ a < v then K u v
  else if (u ≤ d ∧ sideAbove d a v) ∨
      (((sideways a u ∧ d ≤ u) ∨ (a < u ∧ u ≤ c)) ∧ v ≤ d) then u ⊔ v
  else if sideBoth d a u ∧ v ≤ d then u
  else if u ≤ d ∧ sideBoth d a v then v
  else K (u ⊔ a) (v ⊔ a)

theorem stepBound_eq (c : Y) (l : d ≤ a) (q : Neutral (Icc a b) a K) (i : u ≤ b) :
    stepBound d a c H K u v = stepFormula d a H K u v := by
  by_cases h : a < u ∧ v ≤ d
  · have j := h.2.trans l
    have n : ¬sideBoth d a u := fun k => k.2.2 h.1.le
    have p : ¬u ≤ d := fun g => h.1.not_ge (g.trans l)
    have f : K u a = u := q.right ⟨h.1.le,i⟩
    simp [stepBound,stepFormula,h.1.not_ge,j.not_gt,p,n,h.2,sideAbove,h.1,
      sup_eq_left.mpr (j.trans h.1.le),sup_eq_left.mpr h.1.le,sup_eq_right.mpr j,f]
  have s : (((sideways a u ∧ d ≤ u) ∨ (a < u ∧ u ≤ c)) ∧ v ≤ d) ↔
      (sideAbove d a u ∧ v ≤ d) := by
    unfold sideAbove
    grind
  simp only [stepBound,stepFormula,s]

end Audit.A4800
