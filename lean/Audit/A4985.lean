import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985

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

/-- Restrictions in Proposition 2.1. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), middle e →
    ∀ U : Bin L, Uni e U → Neutral (Low e) e U ∧ Neutral (High e) e U

theorem unit_restrict (h : Uni e U) : Neutral (Low e) e U := by
  apply Neutral.restrict h (subset_univ _) le_rfl
  intro x i y j
  exact (h.inc x trivial y trivial e trivial j).trans ((h.right trivial).le.trans i)

theorem dualUni {Y : Type} [PartialOrder Y] {e : Y} {U : Bin Y} :
    Uni e U ↔ Uni (X:=Yᵒᵈ) e U :=
  ⟨fun h => h.flip,fun h => h.flip⟩

theorem prove_claim_1 : claim_1 := by
  intro L _ _ e _ U h
  exact ⟨unit_restrict h,(unit_restrict (L:=Lᵒᵈ) (e:=e) (U:=U) (dualUni.mp h)).flip⟩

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

def claim_2 : Prop :=
  ∀ (X : Type) [Nonempty X] (n : ℕ) (A : Fin n → Set X) (P : Bin X),
    (∀ x y, P x y = P y x) →
    (grouped P ({t | ∃ i, t ∈ A i}) ({t | ∃ i, t ∈ A i}) ({t | ∃ i, t ∈ A i}) ↔
      (∀ i j k, i < j → j < k → alt P (A i) (A j) (A k)) ∧
      (∀ i j, i < j → grouped P (A i) (A i) (A j)) ∧
      (∀ i j, i < j → grouped P (A i) (A j) (A j)) ∧
      ∀ i, grouped P (A i) (A i) (A i))

theorem prove_claim_2 : claim_2 := by
  intro X _ n A P s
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

variable [BoundedOrder L] {r q u v : L}

def fits (x y : L) : Prop := x ≤ y ∨ y ≤ x

def oblique (e r x : L) : Prop := sideways e x ∧ fits x r

def remote (e r x : L) : Prop := sideways r x ∧ fits x e

def farPair (e r x : L) : Prop := sideways e x ∧ sideways r x

def border (e r : L) (U : Bin L) :=
  ∀ x y, x ≤ r → y ≤ r → U x y ≤ e → x ≤ e ∧ y ≤ e

def Ub (e r : L) (U : Bin L) := Neutral (Low r) e U ∧ border e r U

def sep (e r q : L) :=
  ∀ i k, farPair e r i → fits i q → oblique e r k → sideways k i

def extra (e r : L) :=
  ∃ x, remote e r x ∨ farPair e r x ∨ (r < x ∧ x < ⊤)

def pairTop (e r : L) :=
  ∀ i k, farPair e r i → farPair e r k → i ≠ k → i ⊔ k = ⊤

def jump (e r q : L) :=
  ∀ i, farPair e r i → sideways q i → i ⊔ q = ⊤

def firstRegion (e r q : L) := (⊥ < q ∧ q < e) ∨ oblique e r q

noncomputable def outside (e r q : L) (x y : L) : L :=
  if farPair e r x ∧ farPair e r y then x ⊔ y ⊔ q else ⊤

noncomputable def crossUnit (e x y : L) : L := if x ≤ e then y else ⊤

noncomputable def expand (e r : L) (U F : Bin L) (x y : L) : L :=
  if x ≤ r then if y ≤ r then U x y else crossUnit e x y
  else if y ≤ r then crossUnit e y x else F x y

noncomputable def formula (e r q : L) (U : Bin L) : Bin L :=
  expand e r U (outside e r q)

variable {F : Bin L}

omit [BoundedOrder L] in
theorem oblique_lo (h : e ≤ r) (i : oblique e r x) : x ≤ r :=
  i.2.resolve_right (fun a => i.1.2 (h.trans a))

omit [BoundedOrder L] in
theorem remote_hi (h : e ≤ r) (i : remote e r x) : e ≤ x :=
  i.2.resolve_left (fun a => i.1.1 (a.trans h))

theorem extra_point (h : extra e r) : ∃ x, ¬ x ≤ r ∧ x ≠ ⊤ := by
  obtain ⟨x,t⟩ := h
  refine ⟨x,?_⟩
  have k (i : sideways r x) : ¬ x ≤ r ∧ x ≠ ⊤ :=
    ⟨i.1,fun f => i.2 (f.symm ▸ le_top)⟩
  rcases t with a|a|a
  · exact k a.1
  · exact k a.2
  · exact ⟨a.1.not_ge,a.2.ne⟩

omit [BoundedOrder L] in
theorem Neutral.lower_inc (p : Neutral (Low r) e U) (i : x ≤ r) (j : y ≤ e) : U x y ≤ x :=
  (p.inc x i y (j.trans p.mem) e p.mem j).trans (p.right i).le

omit [BoundedOrder L] in
theorem Neutral.closedBelow (p : Neutral (Low r) e U) (i : x ≤ e) (j : y ≤ e) :
    U x y ≤ e :=
  (p.lower_inc (i.trans p.mem) j).trans i

theorem Neutral.atLowerEnd (p : Neutral (Low r) ⊥ U) : border ⊥ r U := by
  intro x y i j a
  exact ⟨(p.right i).ge.trans ((p.inc x i ⊥ bot_le y j bot_le).trans a),
    (p.unit y j).ge.trans ((p.incL bot_le i j bot_le).trans a)⟩

theorem cross_out (i : ¬ y ≤ r) : ¬ crossUnit e x y ≤ r := by
  intro a
  exact i (le_trans (show y ≤ crossUnit e x y by unfold crossUnit;split <;> simp) a)

theorem expand_left (i : x ≤ r) (j : y ≤ r) : expand e r U F x y = U x y := by
  simp only [expand,ite_eq_left i,ite_eq_left j]

theorem expand_across (i : x ≤ r) (j : ¬ y ≤ r) :
    expand e r U F x y = crossUnit e x y := by
  simp only [expand,ite_eq_left i,ite_eq_right j]

theorem expand_back (i : ¬ x ≤ r) (j : y ≤ r) :
    expand e r U F x y = crossUnit e y x := by
  simp only [expand,ite_eq_right i,ite_eq_left j]

theorem expand_right (i : ¬ x ≤ r) (j : ¬ y ≤ r) : expand e r U F x y = F x y := by
  simp only [expand,ite_eq_right i,ite_eq_right j]

structure Shell (e r : L) (F : Bin L) : Prop where
  symm : ∀ x y, F x y = F y x
  grow : ∀ x y, x ≤ F x y
  inc : ∀ x y z, ¬ x ≤ r → ¬ y ≤ r → ¬ z ≤ r → y ≤ z → F x y ≤ F x z
  jam : ∀ x y z, ¬ x ≤ r → y ≤ r → ¬ y ≤ e → ¬ z ≤ r → y ≤ z → F x z = ⊤
  assoc : ∀ x y z, ¬ x ≤ r → ¬ y ≤ r → ¬ z ≤ r → F (F x y) z = F x (F y z)

theorem Shell.stay (s : Shell e r F) (i : ¬ x ≤ r) : ¬ F x y ≤ r :=
  fun l => i ((s.grow _ _).trans l)

theorem Shell.atTop (s : Shell e r F) : F ⊤ x = ⊤ := top_unique (s.grow _ _)

theorem expand_symm (p : Neutral (Low r) e U) (s : Shell e r F) (x y : L) :
    expand e r U F x y = expand e r U F y x := by
  by_cases i : x ≤ r <;> by_cases j : y ≤ r <;> simp only [expand,i,j,↓reduceIte]
  · exact p.comm x i y j
  · exact s.symm x y

theorem expand_inc (p : Neutral (Low r) e U) (s : Shell e r F)
    (k : y ≤ z) : expand e r U F x y ≤ expand e r U F x z := by
  by_cases i : x ≤ r
  · by_cases b : z ≤ r
    · rw [expand_left i (k.trans b),expand_left i b]
      exact p.inc _ i _ (k.trans b) _ b k
    rw [expand_across i b]
    by_cases a : y ≤ r
    · rw [expand_left i a]
      unfold crossUnit
      split
      · next l => exact (p.comm x i y a).le.trans ((p.lower_inc a l).trans k)
      · exact le_top
    rw [expand_across i a]
    unfold crossUnit
    split
    · exact k
    · exact le_rfl
  by_cases b : z ≤ r
  · rw [expand_back i (k.trans b),expand_back i b]
    by_cases c : z ≤ e
    · simp only [crossUnit,ite_eq_left c,ite_eq_left (k.trans c),le_refl]
    · rw [show crossUnit e z x = ⊤ from ite_eq_right c]
      exact le_top
  rw [expand_right i b]
  by_cases a : y ≤ r
  · rw [expand_back i a]
    unfold crossUnit
    split
    · exact s.grow _ _
    · next l => exact (s.jam x y z i a l b k).ge
  rw [expand_right i a]
  exact s.inc x y z i a b k

theorem two_regions (s : ∀ x y, P x y = P y x)
    (a : grouped P A A A) (b : grouped P A A Aᶜ)
    (c : grouped P A Aᶜ Aᶜ) (d : grouped P Aᶜ Aᶜ Aᶜ) (x y z : X) :
    P (P x y) z = P x (P y z) := by
  have v := b.twiceLeft s
  have w := c.twiceRight s
  by_cases i : x ∈ A <;> by_cases j : y ∈ A <;> by_cases k : z ∈ A
  · exact (a _ i _ j _ k).symm
  · exact (b _ i _ j _ k).symm
  · exact (v.cycle _ i _ j _ k).1.trans (s _ _)
  · exact (c _ i _ j _ k).symm
  · exact (v.cycle.cycle _ i _ j _ k).1.trans (s _ _)
  · exact (w.cycle.cycle _ i _ j _ k).1.trans (s _ _)
  · exact (w.cycle _ i _ j _ k).1.trans (s _ _)
  · exact (d _ i _ j _ k).symm

theorem cross_mul (p : Neutral (Low r) e U) (b : border e r U)
    (i : x ≤ r) (j : y ≤ r) (z : L) :
    crossUnit e x (crossUnit e y z) = crossUnit e (U x y) z := by
  have a : U x y ≤ e ↔ x ≤ e ∧ y ≤ e :=
    ⟨b x y i j,fun h => p.closedBelow h.1 h.2⟩
  by_cases l : x ≤ e <;> by_cases m : y ≤ e <;> simp [crossUnit,a,l,m]

theorem expand_assoc (p : Neutral (Low r) e U) (b : border e r U) (s : Shell e r F) (x y z : L) :
    expand e r U F (expand e r U F x y) z = expand e r U F x (expand e r U F y z) := by
  refine two_regions (A:=Low r) (expand_symm p s) ?_ ?_ ?_ ?_ _ _ _
  · intro x i y j z k
    rw [expand_left j k, expand_left i (p.mul _ j _ k),expand_left i j,
      expand_left (p.mul _ i _ j) k]
    exact (p.assoc _ i _ j _ k).symm
  · intro x i y j z k
    rw [expand_across j k,expand_across i (cross_out k),expand_left i j,
      expand_across (p.mul _ i _ j) k]
    exact cross_mul p b i j z
  · intro x i y j z k
    rw [expand_right j k,expand_across i (s.stay j),expand_across i j,
      expand_right (cross_out j) k]
    by_cases h : x ≤ e
    · simp only [crossUnit,ite_eq_left h]
    simp only [crossUnit,ite_eq_right h,s.atTop]
  · intro x i y j z k
    rw [expand_right j k,expand_right i (s.stay j),expand_right i j,expand_right (s.stay i) k]
    exact (s.assoc _ _ _ i j k).symm

theorem expand_uni (p : Neutral (Low r) e U) (b : border e r U) (s : Shell e r F) :
    Uni e (expand e r U F) := by
  refine ⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => expand_symm p s x y,
    fun x _ y _ z _ => expand_assoc p b s x y z⟩,
    fun _ _ _ _ _ _ k => expand_inc p s k⟩,trivial,?_⟩
  intro x _
  by_cases i : x ≤ r
  · rw [expand_left p.mem i]
    exact p.unit _ i
  rw [expand_across p.mem i]
  exact ite_eq_left le_rfl

theorem expand_boundary (p : Neutral (Low r) e U) (h : extra e r)
    (s : Uni e (expand e r U F)) : border e r U := by
  obtain ⟨z,k,l⟩ := extra_point h
  have t : ¬ (⊤ : L) ≤ r := fun a => k (le_top.trans a)
  have one (x y : L) (i : x ≤ r) (j : y ≤ r) (a : U x y ≤ e) : y ≤ e := by
    by_contra n
    have u := s.assoc x trivial y trivial z trivial
    rw [expand_left i j,expand_across (p.mul _ i _ j) k,expand_across j k,
      show crossUnit e y z = ⊤ from ite_eq_right n,expand_across i t,
      show crossUnit e (U x y) z = z from ite_eq_left a] at u
    apply l
    exact u.trans (by unfold crossUnit;split <;> rfl)
  intro x y i j a
  exact ⟨one y x j i ((p.comm y j x i).le.trans a),one x y i j a⟩

theorem outside_symm (x y : L) : outside e r q x y = outside e r q y x := by
  unfold outside
  simp only [and_comm,sup_comm x y]

theorem outside_grows (x y : L) : x ≤ outside e r q x y := by
  unfold outside
  split
  · exact le_sup_of_le_left le_sup_left
  · exact le_top

theorem outside_inc (h : e ≤ r) (i : ¬ y ≤ r) (j : y ≤ z) :
    outside e r q x y ≤ outside e r q x z := by
  unfold outside
  by_cases t : farPair e r x ∧ farPair e r z
  · have yfar : farPair e r y :=
      ⟨⟨fun l => i (l.trans h),fun l => t.2.1.2 (l.trans j)⟩,
        i,fun l => t.2.2.2 (l.trans j)⟩
    rw [ite_eq_left t,ite_eq_left (And.intro t.1 yfar)]
    exact sup_le_sup (sup_le_sup le_rfl j) le_rfl
  rw [ite_eq_right t]
  exact le_top

theorem outside_jam (j : jump e r q) (s : sep e r q)
    (m : y ≤ r) (n : ¬ y ≤ e) (l : y ≤ z) : outside e r q x z = ⊤ := by
  unfold outside
  split
  · next k =>
    have o : oblique e r y := ⟨⟨n,fun a => k.2.1.2 (a.trans l)⟩,.inl m⟩
    have f : sideways q z :=
      ⟨fun a => (s z y k.2 (.inl a) o).2 l,fun a => (s z y k.2 (.inr a) o).2 l⟩
    rw [sup_assoc,j z k.2 f,sup_top_eq]
  rfl

theorem outside_shell (h : e ≤ r) (j : jump e r q) (s : sep e r q)
    (a : ∀ x y z, outside e r q (outside e r q x y) z =
      outside e r q x (outside e r q y z)) : Shell e r (outside e r q) :=
  ⟨outside_symm,outside_grows,fun _ _ _ _ i _ l => outside_inc h i l,
    fun _ _ _ _ m n _ l => outside_jam j s m n l,fun x y z _ _ _ => a x y z⟩

theorem outside_top (x : L) : outside e r q ⊤ x = ⊤ := top_unique (outside_grows _ _)

theorem outside_topR (x : L) : outside e r q x ⊤ = ⊤ :=
  (outside_symm _ _).trans (outside_top _)

theorem sep_needed (h : e ≤ r) (v : q < ⊤) (u : Uni e (formula e r q U)) : sep e r q := by
  intro x y i a j
  have m := oblique_lo h j
  refine ⟨fun l => i.2.1 (l.trans m),?_⟩
  intro l
  have b := u.inc x trivial y trivial x trivial l
  unfold formula at b
  rw [expand_back i.2.1 m,expand_right i.2.1 i.2.1,
    show crossUnit e y x = ⊤ from ite_eq_right j.1.1,
    outside,ite_eq_left (And.intro i i),sup_idem] at b
  rcases a with a|a
  · rw [sup_eq_right.mpr a] at b
    exact v.not_ge b
  rw [sup_eq_left.mpr a] at b
  exact i.2.2 (le_top.trans b)

theorem collapse_distinct (p : pairTop e r) (h : x ≠ y) :
    outside e r q x y = ⊤ := by
  unfold outside
  split
  · next a => rw [p x y a.1 a.2 h,top_sup_eq]
  rfl

theorem collapse_diag (m : q ≤ r) (j : jump e r q) (x : L) :
    outside e r q x x = x ∨ outside e r q x x = ⊤ := by
  unfold outside
  split
  · next a =>
    rw [sup_idem]
    by_cases k : q ≤ x
    · exact .inl (sup_eq_left.mpr k)
    exact .inr (j x a.1 ⟨fun b => a.1.2.1 (b.trans m),k⟩)
  exact .inr rfl

theorem first_assoc (m : q ≤ r) (p : pairTop e r) (j : jump e r q)
    (x y z : L) : outside e r q (outside e r q x y) z =
      outside e r q x (outside e r q y z) := by
  by_cases b : x = y
  · subst y
    by_cases d : x = z
    · subst z
      exact outside_symm _ _
    rw [collapse_distinct p d,outside_topR]
    rcases collapse_diag m j x with a|a
    · rw [a,collapse_distinct p d]
    rw [a,outside_top]
  rw [collapse_distinct p b,outside_top]
  by_cases d : y = z
  · subst z
    rcases collapse_diag m j y with a|a
    · rw [a,collapse_distinct p b]
    rw [a,outside_topR]
  rw [collapse_distinct p d,outside_topR]

theorem remote_result (m : e ≤ q) (j : jump e r q) (x y : L) :
    outside e r q x y = q ∨ outside e r q x y = ⊤ := by
  unfold outside
  split
  · next a =>
    by_cases c : x ≤ q
    · by_cases d : y ≤ q
      · exact .inl (sup_eq_right.mpr (sup_le c d))
      right
      rw [sup_assoc,j y a.2 ⟨d,fun u => a.2.1.2 (m.trans u)⟩,sup_top_eq]
    right
    rw [sup_comm x y,sup_assoc,j x a.1 ⟨c,fun u => a.1.1.2 (m.trans u)⟩,sup_top_eq]
  exact .inr rfl

theorem remote_triple (m : e ≤ q) (j : jump e r q) (x y z : L) :
    outside e r q (outside e r q x y) z = ⊤ := by
  rcases remote_result m j x y with a|a
  · rw [a,outside,ite_eq_right (fun b => b.1.1.2 m)]
  rw [a,outside_top]

theorem remote_assoc (m : e ≤ q) (j : jump e r q) (x y z : L) :
    outside e r q (outside e r q x y) z = outside e r q x (outside e r q y z) := by
  rw [remote_triple m j,outside_symm x _,remote_triple m j]

def twoLaws (e r q : L) (U : Bin L) :=
  (Ub e r U → (Uni e (formula e r q U) ↔ sep e r q)) ∧
  (extra e r → (Uni e (formula e r q U) ↔ Ub e r U ∧ sep e r q))

theorem criterion (p : Neutral (Low r) e U) (v : q < ⊤) (j : jump e r q)
    (a : ∀ x y z, outside e r q (outside e r q x y) z =
      outside e r q x (outside e r q y z)) : twoLaws e r q U := by
  have f (b : Ub e r U) (s : sep e r q) : Uni e (formula e r q U) :=
    expand_uni p b.2 (outside_shell p.mem j s a)
  exact ⟨fun b => ⟨sep_needed p.mem v,f b⟩,fun i =>
    ⟨fun u => ⟨⟨p,expand_boundary p i u⟩,sep_needed p.mem v u⟩,fun t => f t.1 t.2⟩⟩

theorem conorm_aux (p : Neutral (Low r) ⊥ U) (q : L) : Uni ⊥ (formula ⊥ r q U) := by
  have n {x : L} (i : farPair ⊥ r x) : False := i.1.2 bot_le
  have f (x y : L) : outside ⊥ r q x y = ⊤ := ite_eq_right (fun h => n h.1)
  exact expand_uni p p.atLowerEnd (outside_shell bot_le (fun _ i _ => (n i).elim)
    (fun _ _ i _ _ => (n i).elim) (fun x y z => (f _ _).trans (f _ _).symm))

noncomputable def conorm (r : L) (U : Bin L) (x y : L) :=
  if x ≤ r ∧ y ≤ r then U x y
  else if x = ⊥ ∨ y = ⊥ then x ⊔ y else ⊤

noncomputable def norm (r : L) (U : Bin L) : Bin L :=
  conorm (L:=Lᵒᵈ) r U

theorem conorm_eq (r q : L) (U : Bin L) : formula ⊥ r q U = conorm r U := by
  funext x y
  have e : ¬ farPair ⊥ r x := fun t => t.1.2 bot_le
  by_cases i : x ≤ r <;> by_cases j : y ≤ r
  · simp [formula,expand,conorm,i,j]
  · have n : y ≠ ⊥ := fun l => j (l.symm ▸ bot_le)
    by_cases k : x = ⊥
    · subst x
      simp [formula,expand,conorm,crossUnit,j]
    simp [formula,expand,conorm,crossUnit,i,j,k,n]
  · have n : x ≠ ⊥ := fun l => i (l.symm ▸ bot_le)
    by_cases k : y = ⊥
    · subst y
      simp [formula,expand,conorm,crossUnit,i]
    simp [formula,expand,conorm,crossUnit,i,j,k,n]
  have h : x ≠ ⊥ := fun l => i (l.symm ▸ bot_le)
  have k : y ≠ ⊥ := fun l => j (l.symm ▸ bot_le)
  simp [formula,expand,conorm,outside,i,j,e,h,k]

theorem conorm_uni (p : Neutral (Low r) ⊥ U) : Uni ⊥ (conorm r U) :=
  conorm_eq r ⊥ U ▸ conorm_aux p ⊥

def claim_3 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r : L), middle r →
    ∀ V W : Bin L, Neutral (High r) ⊤ V → Neutral (Low r) ⊥ W →
      Uni ⊤ (norm r V) ∧ Uni ⊥ (conorm r W)

theorem prove_claim_3 : claim_3 := by
  intro L _ _ r _ V W p b
  exact ⟨dualUni.mpr (conorm_uni (L:=Lᵒᵈ) (r:=r) (U:=V) p.flip),conorm_uni b⟩

theorem first_lo (h : e ≤ r) (m : firstRegion e r q) : q ≤ r :=
  m.elim (fun a => a.2.le.trans h) (oblique_lo h)

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r → firstRegion e r q →
    ∀ U : Bin L, Neutral (Low r) e U → pairTop e r → jump e r q → twoLaws e r q U

theorem prove_claim_4 : claim_4 := by
  intro L _ _ r e q m k U p a j
  have v := first_lo p.mem k
  exact criterion p (v.trans_lt m.2) j (first_assoc v a j)

def claim_5 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r → remote e r q →
    ∀ U : Bin L, Neutral (Low r) e U → jump e r q → twoLaws e r q U

theorem prove_claim_5 : claim_5 := by
  intro L _ _ r e q _ k U p j
  have v : q < ⊤ := lt_of_le_not_ge le_top (fun a => k.1.2 (le_top.trans a))
  exact criterion p v j (remote_assoc (remote_hi p.mem k) j)

noncomputable def formulaDual (e r q : L) (U : Bin L) : Bin L :=
  formula (L:=Lᵒᵈ) e r q U

def Ut (e r : L) (U : Bin L) := Neutral (High r) e U ∧
  ∀ x y, r ≤ x → r ≤ y → e ≤ U x y → e ≤ x ∧ e ≤ y

def extraDual (e r : L) :=
  ∃ x, remote e r x ∨ farPair e r x ∨ (⊥ < x ∧ x < r)

def twoDualLaws (e r q : L) (U : Bin L) :=
  (Ut e r U → (Uni e (formulaDual e r q U) ↔ sep e r q)) ∧
  (extraDual e r → (Uni e (formulaDual e r q U) ↔ Ut e r U ∧ sep e r q))

def pairBot (e r : L) :=
  ∀ i k, farPair e r i → farPair e r k → i ≠ k → i ⊓ k = ⊥

def fall (e r q : L) :=
  ∀ i, farPair e r i → sideways q i → i ⊓ q = ⊥

def thirdRegion (e r q : L) := (e < q ∧ q < ⊤) ∨ oblique e r q

omit [BoundedOrder L] in
theorem far_rev (i : farPair e r x) : farPair (L:=Lᵒᵈ) e r x :=
  ⟨i.1.symm,i.2.symm⟩

omit [BoundedOrder L] in
theorem obl_rev (i : oblique e r x) : oblique (L:=Lᵒᵈ) e r x :=
  ⟨i.1.symm,i.2.symm⟩

omit [BoundedOrder L] in
theorem rem_rev (i : remote e r x) : remote (L:=Lᵒᵈ) e r x :=
  ⟨i.1.symm,i.2.symm⟩

omit [BoundedOrder L] in
theorem sep_rev (s : sep e r q) : sep (L:=Lᵒᵈ) e r q :=
  fun _ _ i f j => (s _ _ (far_rev i) f.symm (obl_rev j)).symm

theorem extra_rev (i : extraDual e r) : extra (L:=Lᵒᵈ) e r := by
  obtain ⟨x,a⟩ := i
  refine ⟨x,?_⟩
  rcases a with h|h|h
  · exact .inl (rem_rev h)
  · exact .inr (.inl (far_rev h))
  exact .inr (.inr h.symm)

omit [BoundedOrder L] in
theorem top_rev : Ut e r U ↔ Ub (L:=Lᵒᵈ) e r U :=
  ⟨fun h => ⟨h.1.flip,h.2⟩,fun h => ⟨h.1.flip,h.2⟩⟩

theorem law_rev (h : twoLaws (L:=Lᵒᵈ) e r q U) : twoDualLaws e r q U := by
  refine ⟨fun v => ?_,fun k => ?_⟩
  · have b := h.1 (top_rev.mp v)
    exact ⟨fun s => sep_rev (b.mp (dualUni.mp s)),fun a => dualUni.mpr (b.mpr (sep_rev a))⟩
  have f := h.2 (extra_rev k)
  constructor
  · intro u
    obtain ⟨v,s⟩ := f.mp (dualUni.mp u)
    exact ⟨top_rev.mpr v,sep_rev s⟩
  rintro ⟨v,s⟩
  exact dualUni.mpr (f.mpr ⟨top_rev.mp v,sep_rev s⟩)

def claim_6 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r → thirdRegion e r q →
    ∀ U : Bin L, Neutral (High r) e U → pairBot e r → fall e r q → twoDualLaws e r q U

theorem prove_claim_6 : claim_6 := by
  intro L _ _ r e q m k U p a j
  refine law_rev (prove_claim_4 Lᵒᵈ r e q m.symm ?_ U p.flip ?_ ?_)
  · exact k.imp And.symm obl_rev
  · exact fun x y i h n => a x y (far_rev i) (far_rev h) n
  exact fun x i h => j x (far_rev i) h.symm

def claim_7 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r → remote e r q →
    ∀ U : Bin L, Neutral (High r) e U → fall e r q → twoDualLaws e r q U

theorem prove_claim_7 : claim_7 := by
  intro L _ _ r e q m k U p j
  exact law_rev (prove_claim_5 Lᵒᵈ r e q m.symm (rem_rev k) U p.flip
    (fun x i h => j x (far_rev i) h.symm))

def claim_8 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r : L),
    {x | oblique r r x} = ∅ ∧ {x | farPair r r x} = {x | sideways r x}

theorem prove_claim_8 : claim_8 := by
  intro L _ _ r
  constructor
  · exact eq_empty_of_forall_notMem (fun _ h => h.2.elim h.1.1 h.1.2)
  ext
  exact and_self_iff

/-- Figure 1, numbered from the left and from below, starting at zero. -/
noncomputable def rowOf (e r x : L) : Fin 6 :=
  if x ≤ e then 0 else if x ≤ r then (if e ≤ x then 1 else 3)
  else if r ≤ x then 2 else if e ≤ x then 4 else 5

def innerIndex (i : Fin 6) := i = 0 ∨ i = 1 ∨ i = 3

noncomputable def diagram (e r q : L) (U : Bin L) (x y : L) :=
  let i := rowOf e r x
  let k := rowOf e r y
  if innerIndex i ∧ innerIndex k then U x y
  else if i = 0 then y else if k = 0 then x
  else if i = 5 ∧ k = 5 then x ⊔ y ⊔ q else ⊤

omit [BoundedOrder L] in
theorem zones (a : e ≤ r) (x : L) :
    (innerIndex (rowOf e r x) ↔ x ≤ r) ∧ (rowOf e r x = 0 ↔ x ≤ e) ∧
      (rowOf e r x = 5 ↔ farPair e r x) := by
  unfold innerIndex rowOf farPair sideways
  split_ifs <;> simp_all
  order

def claim_9 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r →
    ∀ U : Bin L, Neutral (Low r) e U → formula e r q U = diagram e r q U

theorem prove_claim_9 : claim_9 := by
  intro L _ _ r e q _ U p
  funext x y
  obtain ⟨i,u,m⟩ := zones p.mem x
  obtain ⟨j,v,n⟩ := zones p.mem y
  simp only [diagram,formula,expand,crossUnit,outside,i,j,u,v,m,n]
  by_cases a : x ≤ r <;> by_cases b : y ≤ r
  · simp [a,b]
  · have f : ¬ y ≤ e := fun k => b (k.trans p.mem)
    have g : ¬ farPair e r x := fun k => k.2.1 a
    simp [a,b,f,g]
  · have f : ¬ x ≤ e := fun k => a (k.trans p.mem)
    have g : ¬ farPair e r y := fun k => k.2.1 b
    simp [a,b,f,g]
  have f : ¬ x ≤ e := fun k => a (k.trans p.mem)
  have g : ¬ y ≤ e := fun k => b (k.trans p.mem)
  simp [a,b,f,g]

def claim_10 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r → firstRegion e r q →
    ∀ U : Bin L, Neutral (Low r) e U → pairTop e r → jump e r q →
      ∀ x y, farPair e r x → farPair e r y →
      (fits x q → q < x ∧ x ⊔ y ⊔ q = x ⊔ y) ∧
      (sideways q x → x ⊔ y ⊔ q = ⊤)

theorem prove_claim_10 : claim_10 := by
  intro L _ _ r e q _ h U p _ j x y i _
  constructor
  · intro u
    have a : ¬ x ≤ q := fun b => i.2.1 (b.trans (first_lo p.mem h))
    have b := u.resolve_left a
    exact ⟨lt_of_le_not_ge b a,sup_eq_left.mpr (le_sup_of_le_left b)⟩
  intro u
  rw [sup_comm x y,sup_assoc,j x i u,sup_top_eq]

def bottomReduction (r q : L) (U : Bin L) :=
  {x | sideways (⊥ : L) x} = ∅ ∧ Ub ⊥ r U ∧ jump ⊥ r q ∧ sep ⊥ r q ∧
    formula ⊥ r q U = conorm r U ∧ Uni ⊥ (formula ⊥ r q U)

theorem bottom_case (p : Neutral (Low r) ⊥ U) (q : L) : bottomReduction r q U :=
  ⟨eq_empty_of_forall_notMem (fun _ h => h.2 bot_le),⟨p,p.atLowerEnd⟩,
    fun _ i _ => (i.1.2 bot_le).elim,fun _ _ i _ _ => (i.1.2 bot_le).elim,
    conorm_eq r q U,conorm_aux p q⟩

def claim_11 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r q : L), middle r →
    ∀ U : Bin L, Neutral (Low r) ⊥ U → pairTop ⊥ r ∧ bottomReduction r q U

theorem prove_claim_11 : claim_11 := by
  intro L _ _ r q _ U p
  exact ⟨fun _ _ i _ _ => (i.1.2 bot_le).elim,bottom_case p q⟩

def claim_12 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r q : L), middle r → remote ⊥ r q →
    ∀ U : Bin L, Neutral (Low r) ⊥ U → bottomReduction r q U

theorem prove_claim_12 : claim_12 := by
  intro L _ _ r q _ _ U p
  exact bottom_case p q

def topReduction (r q : L) (U : Bin L) :=
  {x | sideways (⊤ : L) x} = ∅ ∧ Ut ⊤ r U ∧ fall ⊤ r q ∧ sep ⊤ r q ∧
    formulaDual ⊤ r q U = norm r U ∧ Uni ⊤ (formulaDual ⊤ r q U)

theorem top_case (p : Neutral (High r) ⊤ U) (q : L) : topReduction r q U :=
  ⟨eq_empty_of_forall_notMem (fun _ h => h.1 le_top),
    top_rev.mpr ⟨p.flip,Neutral.atLowerEnd (L:=Lᵒᵈ) (r:=r) (U:=U) p.flip⟩,
    fun _ i _ => (i.1.1 le_top).elim,fun _ _ i _ _ => (i.1.1 le_top).elim,
    conorm_eq (L:=Lᵒᵈ) r q U,dualUni.mpr (conorm_aux (L:=Lᵒᵈ) (r:=r) (U:=U) p.flip q)⟩

def claim_13 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r q : L), middle r →
    ∀ U : Bin L, Neutral (High r) ⊤ U → pairBot ⊤ r ∧ topReduction r q U

theorem prove_claim_13 : claim_13 := by
  intro L _ _ r q _ U p
  exact ⟨fun _ _ i _ _ => (i.1.1 le_top).elim,top_case p q⟩

def claim_14 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r q : L), middle r → remote ⊤ r q →
    ∀ U : Bin L, Neutral (High r) ⊤ U → topReduction r q U

theorem prove_claim_14 : claim_14 := by
  intro L _ _ r q _ _ U p
  exact top_case p q

theorem norm_not_conorm (h : middle r) (p : Neutral (High r) ⊤ U) (q : L) :
    ¬ Uni ⊥ (formulaDual ⊤ r q U) := by
  intro a
  have m := (top_case p q).2.2.2.2.2
  exact (h.1.trans h.2).ne ((m.unit ⊥ trivial).symm.trans (a.right trivial))

def classMax (e r : L) (U : Bin L) :=
  Neutral (Low r) e U ∧ ∀ x y, x < e → y ≤ r → ¬ y ≤ e → U x y = y

def classMin (e r : L) (U : Bin L) :=
  Neutral (High r) e U ∧ ∀ x y, e < x → r ≤ y → ¬ e ≤ y → U x y = y

omit [BoundedOrder L] in
theorem class_rev : classMin e r U ↔ classMax (L:=Lᵒᵈ) e r U :=
  ⟨fun p => ⟨p.1.flip,p.2⟩,fun p => ⟨p.1.flip,p.2⟩⟩

theorem as_univ : Neutral (Low ⊤) e U ↔ Uni e U := by
  simp [Uni,Low]

theorem all_formula (e q : L) (U : Bin L) : formula e ⊤ q U = U := by
  funext x y
  exact expand_left le_top le_top

theorem formula_border (p : Neutral (Low r) e U) (b : border e r U) :
    border e ⊤ (formula e r q U) := by
  intro x y _ _ v
  have h : e ≤ r := p.mem
  have w := v.trans h
  unfold formula at w v
  by_cases i : x ≤ r
  · by_cases j : y ≤ r
    · rw [expand_left i j] at v
      exact b x y i j v
    rw [expand_across i j] at w
    exact (cross_out j w).elim
  by_cases j : y ≤ r
  · rw [expand_back i j] at w
    exact (cross_out i w).elim
  rw [expand_right i j] at w
  exact (i ((outside_grows _ _).trans w)).elim

theorem max_iff (p : Neutral (Low r) e U) :
    classMax e ⊤ (formula e r q U) ↔ Uni e (formula e r q U) ∧ classMax e r U := by
  constructor
  · rintro ⟨u,k⟩
    refine ⟨as_univ.mp u,p,?_⟩
    intro x y i j h
    have t := k x y i le_top h
    unfold formula at t
    rw [expand_left (i.le.trans p.mem) j] at t
    exact t
  rintro ⟨u,_,k⟩
  refine ⟨as_univ.mpr u,?_⟩
  intro x y i _ h
  unfold formula
  by_cases j : y ≤ r
  · rw [expand_left (i.le.trans p.mem) j]
    exact k x y i j h
  rw [expand_across (i.le.trans p.mem) j]
  exact ite_eq_left i.le

def transferLaw (e r q : L) (U : Bin L) :=
  (r = ⊤ → formula e r q U = U) ∧
  (Ub e r U → Ub e ⊤ (formula e r q U)) ∧
  (classMax e ⊤ (formula e r q U) ↔ classMax e r U)

def transferDual (e r q : L) (U : Bin L) :=
  (r = ⊥ → formulaDual e r q U = U) ∧
  (Ut e r U → Ut e ⊥ (formulaDual e r q U)) ∧
  (classMin e ⊥ (formulaDual e r q U) ↔ classMin e r U)

theorem transfer (p : Neutral (Low r) e U) (u : Uni e (formula e r q U)) :
    transferLaw e r q U := by
  refine ⟨fun h => h ▸ all_formula e q U,fun b =>
    ⟨as_univ.mpr u,formula_border p b.2⟩,?_⟩
  exact max_iff p |>.trans (and_iff_right u)

theorem transfer_rev : transferDual e r q U ↔ transferLaw (L:=Lᵒᵈ) e r q U := by
  constructor
  · rintro ⟨i,b,m⟩
    exact ⟨i,fun a => top_rev.mp (b (top_rev.mpr a)),class_rev.symm.trans (m.trans class_rev)⟩
  rintro ⟨i,b,m⟩
  exact ⟨i,fun a => top_rev.mpr (b (top_rev.mp a)),class_rev.trans (m.trans class_rev.symm)⟩

def claim_15 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L) (U : Bin L),
    Neutral (High r) e U → Uni e (formulaDual e r q U) → transferDual e r q U

theorem prove_claim_15 : claim_15 := by
  intro L _ _ r e q U p u
  exact transfer_rev.mpr (transfer (L:=Lᵒᵈ) (e:=e) (r:=r) (U:=U) p.flip (dualUni.mp u))

def priorCases (e r q : L) :=
  q = ⊥ ∨ farPair e r q ∨ (e ≤ q ∧ q ≤ r) ∨ r < q

def priorCasesDual (e r q : L) :=
  q = ⊤ ∨ farPair e r q ∨ (r ≤ q ∧ q ≤ e) ∨ q < r

theorem all_regions (m : e ≤ r) (q : L) :
    firstRegion e r q ∨ remote e r q ∨ priorCases e r q := by
  by_cases z : q = ⊥
  · exact .inr (.inr (.inl z))
  by_cases u : q ≤ r
  · by_cases l : e ≤ q
    · exact .inr (.inr (.inr (.inr (.inl ⟨l,u⟩))))
    left
    by_cases b : q ≤ e
    · exact .inl ⟨lt_of_le_of_ne bot_le (Ne.symm z),lt_of_le_not_ge b l⟩
    exact .inr ⟨⟨b,l⟩,.inl u⟩
  by_cases v : r ≤ q
  · exact .inr (.inr (.inr (.inr (.inr (lt_of_le_not_ge v u)))))
  by_cases l : e ≤ q
  · exact .inr (.inl ⟨⟨u,v⟩,.inr l⟩)
  exact .inr (.inr (.inr (.inl ⟨⟨fun b => u (b.trans m),l⟩,u,v⟩)))

def claim_16 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e r s : L), e ≤ r → s ≤ e →
    (∀ q, firstRegion e r q ∨ remote e r q ∨ priorCases e r q) ∧
    (∀ p, thirdRegion e s p ∨ remote e s p ∨ priorCasesDual e s p)

theorem prove_claim_16 : claim_16 := by
  intro L _ _ e r s h k
  refine ⟨all_regions h,?_⟩
  intro p
  rcases all_regions (L:=Lᵒᵈ) (e:=e) (r:=s) k p with a|a|a
  · exact .inl (a.imp And.symm obl_rev)
  · exact .inr (.inl (rem_rev a))
  right;right
  exact a.imp id (Or.imp far_rev (Or.imp And.symm id))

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


instance chartDec (x y : Dot M) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (M.le x.id y.id = true))

instance allDots (P : Dot M → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ i : Fin N, P ⟨i⟩)
    ⟨fun a x => a x.id,fun a i => a ⟨i⟩⟩

instance chartLT (x y : Dot M) : Decidable (x < y) :=
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

def filled (r : Dot M) (b : Fin N → Bool) :=
  ∀ x : Dot M, b x.id = true ↔ x ≤ r

def agreesOn (b : Fin N → Bool) (P Q : Bin (Dot M)) :=
  ∀ x y : Dot M, b x.id = true → b y.id = true → P x y = Q x y

def Increasing (P : Bin L) := ∀ x y z, y ≤ z → P x y ≤ P x z

omit [BoundedOrder L] in
theorem grows_if_uni (h : Uni e U) : Increasing U :=
  fun x y z k => h.inc x trivial y trivial z trivial k

theorem certifyLocal (e r : Dot M) (T : Bin (Dot M))
    (a : ∀ x y, x ≤ r → y ≤ r → T x y ≤ r ∧ T x y = T y x)
    (b : ∀ x y z, x ≤ r → y ≤ r → z ≤ r → T (T x y) z = T x (T y z))
    (c : ∀ x y z, x ≤ r → y ≤ r → z ≤ r → y ≤ z → T x y ≤ T x z)
    (i : e ≤ r) (j : ∀ x, x ≤ r → T e x = x) : Neutral (Low r) e T :=
  ⟨⟨⟨fun _ l _ m => (a _ _ l m).1,fun _ l _ m => (a _ _ l m).2,
    fun _ l _ m _ n => b _ _ _ l m n⟩,fun _ l _ m _ n => c _ _ _ l m n⟩,i,j⟩

/- Fig. 1.1, in full table order: 0, q, e, k, c, R, m, t, s, d, 1. -/
def fig11 : Chart 11 where
  base := 0
  peak := 10
  le x y := Nat.testBit (![2047,2046,1844,1656,1584,1568,1088,1152,1792,1536,1024] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10],
    ![1,1,2,3,4,5,6,7,8,9,10],
    ![2,2,2,4,4,5,10,10,8,9,10],
    ![3,3,4,3,4,5,6,10,9,9,10],
    ![4,4,4,4,4,5,10,10,9,9,10],
    ![5,5,5,5,5,5,10,10,9,9,10],
    ![6,6,10,6,10,10,6,10,10,10,10],
    ![7,7,10,10,10,10,10,7,10,10,10],
    ![8,8,8,9,9,9,10,10,8,9,10],
    ![9,9,9,9,9,9,10,10,9,9,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1,1,1],
    ![0,1,2,1,2,2,1,1,2,2,2],
    ![0,1,1,3,3,3,3,1,1,3,3],
    ![0,1,2,3,4,4,3,1,2,4,4],
    ![0,1,2,3,4,5,3,1,2,5,5],
    ![0,1,1,3,3,3,6,1,1,3,6],
    ![0,1,1,1,1,1,1,7,1,1,7],
    ![0,1,2,1,2,2,1,1,8,8,8],
    ![0,1,2,3,4,5,3,1,8,9,9],
    ![0,1,2,3,4,5,6,7,8,9,10]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D11 := Dot fig11
def e11 : D11 := ⟨2⟩
def r11 : D11 := ⟨5⟩
def q11 : D11 := ⟨1⟩
def labels11 : Fin 11 → Bool := fun i => i.val < 6
def small11 : Bin (Fin 11) := ![![0,0,0,3,4,5,0,0,0,0,0],
    ![0,1,1,3,4,5,0,0,0,0,0],
    ![0,1,2,3,4,5,0,0,0,0,0],
    ![3,3,3,3,4,5,0,0,0,0,0],
    ![4,4,4,4,4,5,0,0,0,0,0],
    ![5,5,5,5,5,5,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]
def big11 : Bin (Fin 11) := ![![0,0,0,3,4,5,6,7,8,9,10],
    ![0,1,1,3,4,5,6,7,8,9,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![3,3,3,3,4,5,10,10,10,10,10],
    ![4,4,4,4,4,5,10,10,10,10,10],
    ![5,5,5,5,5,5,10,10,10,10,10],
    ![6,6,6,10,10,10,6,10,10,10,10],
    ![7,7,7,10,10,10,10,7,10,10,10],
    ![8,8,8,10,10,10,10,10,10,10,10],
    ![9,9,9,10,10,10,10,10,10,10,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
def base11 := op fig11 small11
def full11 := op fig11 big11

def extendCode (M : Chart N) (e r q : Fin N) (T : Bin (Fin N)) (x y : Fin N) :=
  if M.le x r then
    if M.le y r then T x y else if M.le x e then y else M.peak
  else if M.le y r then
    if M.le y e then x else M.peak
  else if ((¬ M.le x e ∧ ¬ M.le e x) ∧ (¬ M.le x r ∧ ¬ M.le r x)) ∧
    ((¬ M.le y e ∧ ¬ M.le e y) ∧ (¬ M.le y r ∧ ¬ M.le r y))
    then M.j (M.j x y) q else M.peak

theorem formula_code (e r q : Dot M) (T : Bin (Fin N)) (x y : Dot M) :
    (formula e r q (op M T) x y).id = extendCode M e.id r.id q.id T x.id y.id := by
  have h (a b : Dot M) : a ≤ b ↔ M.le a.id b.id := Iff.rfl
  simp only [formula,expand,crossUnit,outside,farPair,sideways,apply_ite Dot.id,h,extendCode]
  rfl

theorem exactTable (e r q : Dot M) (T W : Bin (Fin N))
    (s : ∀ x y, W x y = extendCode M e.id r.id q.id T x y) :
    op M W = formula e r q (op M T) := by
  funext x y
  exact dot_inj ((s _ _).trans (formula_code e r q T x y).symm)

theorem base11_ok : Neutral (Low r11) e11 base11 := by
  apply certifyLocal <;> decide +kernel

theorem base11_b : Ub e11 r11 base11 :=
  ⟨base11_ok,by unfold border;decide +kernel⟩

theorem base11_max : classMax e11 r11 base11 :=
  ⟨base11_ok,by decide +kernel⟩

theorem data11 : middle r11 ∧ firstRegion e11 r11 q11 ∧ pairTop e11 r11 ∧
    jump e11 r11 q11 ∧ ¬ sep e11 r11 q11 := by
  refine ⟨?_,.inl ?_,?_,?_,?_⟩
  · unfold middle;decide +kernel
  · decide +kernel
  · unfold pairTop farPair sideways;decide +kernel
  · unfold jump farPair sideways;decide +kernel
  · unfold sep farPair oblique fits sideways;decide +kernel

theorem table_two : full11 = formula e11 r11 q11 base11 :=
  exactTable e11 r11 q11 small11 big11 (by decide +kernel)

theorem not_inc_two : ¬ Increasing full11 := by
  intro h
  have t := h ⟨6⟩ ⟨3⟩ ⟨6⟩ (by decide +kernel)
  exact (show ¬full11 ⟨6⟩ ⟨3⟩ ≤ full11 ⟨6⟩ ⟨6⟩ by decide +kernel) t

def claim_17 : Prop :=
  filled r11 labels11 ∧ Ub e11 r11 base11 ∧ middle r11 ∧
  (⊥ < q11 ∧ q11 < e11) ∧ pairTop e11 r11 ∧ jump e11 r11 q11 ∧
    full11 = formula e11 r11 q11 base11

theorem prove_claim_17 : claim_17 :=
  ⟨by unfold filled;decide +kernel,base11_b,data11.1,by decide +kernel,
    data11.2.2.1,data11.2.2.2.1,table_two⟩

def claim_18 : Prop := Uni e11 full11

theorem refute_claim_18 : ¬claim_18 :=
  fun h => not_inc_two (grows_if_uni h)

def claim_19 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), firstRegion e r q →
    ∀ U : Bin L, Neutral (Low r) e U → transferLaw e r q U

theorem refute_claim_19 : ¬claim_19 := by
  intro h
  have b := (h D11 r11 e11 q11 data11.2.1 base11 base11_ok).2.1 base11_b
  apply refute_claim_18
  unfold claim_18
  rw [table_two]
  exact as_univ.mp b.1

theorem max11_fails : ¬ (classMax e11 ⊤ (formula e11 r11 q11 base11) ↔
    classMax e11 r11 base11) := by
  intro h
  have u := (h.mpr base11_max).1
  apply refute_claim_18
  unfold claim_18
  rw [table_two]
  exact as_univ.mp u

/-- In Figure 3 the two singly incomparable labels exchange their roles.
    Coordinates here use the dual ordering of the first three intervals. -/
def upperInk (i : Fin 6) := i = 0 ∨ i = 1 ∨ i = 4

noncomputable def upperDiagram (e r q : L) (U : Bin L) (x y : L) :=
  let i := rowOf (L:=Lᵒᵈ) e r x
  let k := rowOf (L:=Lᵒᵈ) e r y
  if upperInk i ∧ upperInk k then U x y
  else if i = 0 then y else if k = 0 then x
  else if i = 5 ∧ k = 5 then x ⊓ y ⊓ q else ⊥

theorem picture_oblique (m : r ≤ e) (i : oblique e r x) :
    upperDiagram e r q U x x = ⊥ := by
  have b : r ≤ x := i.2.resolve_left (fun k => i.1.1 (k.trans m))
  have a : rowOf (L:=Lᵒᵈ) e r x = 3 := by
    have w {A : Type} [Lattice A] {a b c : A} (u : ¬ c ≤ a) (v : c ≤ b) (t : ¬ a ≤ c) :
        rowOf a b c = 3 := by simp only [rowOf,ite_eq_right u,ite_eq_left v,ite_eq_right t]
    exact w (A:=Lᵒᵈ) (a:=e) (b:=r) (c:=x) i.1.2 b i.1.1
  simp [upperDiagram,upperInk,a]

def claim_20 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), middle r →
    ∀ U : Bin L, Neutral (High r) e U → formulaDual e r q U = upperDiagram e r q U

theorem picture_fails (m : middle r) (p : Neutral (High r) e U) (i : oblique e r x) (q : L) :
    formulaDual e r q U ≠ upperDiagram e r q U := by
  intro h
  have b : r ≤ x := i.2.resolve_left (fun k => i.1.1 (k.trans p.mem))
  have a : U x x = (⊥ : L) :=
    calc
      U x x = formulaDual e r q U x x := (expand_left (L:=Lᵒᵈ) (r:=r) (x:=x) (y:=x) b b).symm
      _ = ⊥ := (congrFun (congrFun h x) x).trans (picture_oblique p.mem i)
  exact m.1.not_ge ((show r ≤ U x x from p.mul x b x b).trans a.le)

theorem refute_claim_20 : ¬claim_20 := by
  intro h
  have b : oblique e11 r11 (⟨3⟩ : D11) := by unfold oblique sideways fits;decide +kernel
  exact picture_fails (L:=D11ᵒᵈ) (e:=e11) (r:=r11) (x:=⟨3⟩) (U:=base11)
    data11.1.symm base11_ok.flip (obl_rev b) q11
    (h D11ᵒᵈ r11 e11 q11 data11.1.symm base11 base11_ok.flip)

/- Fig. 1.2, in full table order: 0, f, e, c, q, R, s, t, m, d, 1. -/
def fig12 : Chart 11 where
  base := 0
  peak := 10
  le x y := Nat.testBit (![2047,1918,1644,1576,1584,1568,1600,1152,1280,1536,1024] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10],
    ![1,1,2,3,4,5,6,10,8,9,10],
    ![2,2,2,3,5,5,6,10,10,9,10],
    ![3,3,3,3,5,5,9,10,10,9,10],
    ![4,4,5,5,4,5,9,10,10,9,10],
    ![5,5,5,5,5,5,9,10,10,9,10],
    ![6,6,6,9,9,9,6,10,10,9,10],
    ![7,10,10,10,10,10,10,7,10,10,10],
    ![8,8,10,10,10,10,10,10,8,10,10],
    ![9,9,9,9,9,9,9,10,10,9,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,0,1,1,1],
    ![0,1,2,2,1,2,2,0,1,2,2],
    ![0,1,2,3,1,3,2,0,1,3,3],
    ![0,1,1,1,4,4,1,0,1,4,4],
    ![0,1,2,3,4,5,2,0,1,5,5],
    ![0,1,2,2,1,2,6,0,1,6,6],
    ![0,0,0,0,0,0,0,7,0,0,7],
    ![0,1,1,1,1,1,1,0,8,1,8],
    ![0,1,2,3,4,5,6,0,1,9,9],
    ![0,1,2,3,4,5,6,7,8,9,10]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D12 := Dot fig12
def e12 : D12 := ⟨2⟩
def r12 : D12 := ⟨5⟩
def q12 : D12 := ⟨4⟩
def labels12 : Fin 11 → Bool := fun i => i.val < 6
def small12 : Bin (Fin 11) := ![![0,0,0,3,4,5,0,0,0,0,0],
    ![0,1,1,3,4,5,0,0,0,0,0],
    ![0,1,2,3,4,5,0,0,0,0,0],
    ![3,3,3,3,4,5,0,0,0,0,0],
    ![4,4,4,4,4,5,0,0,0,0,0],
    ![5,5,5,5,5,5,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]
def big12 : Bin (Fin 11) := ![![0,0,0,3,4,5,6,7,8,9,10],
    ![0,1,1,3,4,5,6,7,8,9,10],
    ![0,4,2,3,4,5,6,7,8,9,10],
    ![3,3,3,3,4,5,10,10,10,10,10],
    ![4,4,4,4,4,5,10,10,10,10,10],
    ![5,5,5,5,5,5,10,10,10,10,10],
    ![6,6,6,10,10,10,10,10,10,10,10],
    ![7,7,7,10,10,10,10,10,10,10,10],
    ![8,8,8,10,10,10,10,10,10,10,10],
    ![9,9,9,10,10,10,10,10,10,10,10],
    ![10,10,10,10,10,10,10,10,10,10,10]]
def base12 := op fig12 small12
def full12 := op fig12 big12

def claim_21 : Prop := filled r12 labels12 ∧ Neutral (Low r12) e12 base12

theorem refute_claim_21 : ¬claim_21 := by
  intro a
  have u := a.2.inc ⟨3⟩ (by decide +kernel) ⟨0⟩ (by decide +kernel)
    q12 (by decide +kernel) (by decide +kernel)
  exact (show ¬base12 ⟨3⟩ ⟨0⟩ ≤ base12 ⟨3⟩ q12 by decide +kernel) u

def claim_22 : Prop := full12 = formula e12 r12 q12 base12 ∧ Uni e12 full12

theorem fourth_cell :
    full12 e12 ⟨1⟩ = q12 ∧ base12 e12 ⟨1⟩ = ⟨1⟩ ∧ q12 ≠ (⟨1⟩ : D12) := by
  decide +kernel

theorem fourth_fails : full12 ≠ formula e12 r12 q12 base12 ∧ ¬ Uni e12 full12 := by
  constructor
  · intro h
    have l := congrFun (congrFun h e12) ⟨1⟩
    unfold formula at l
    rw [expand_left (by decide +kernel) (by decide +kernel)] at l
    exact fourth_cell.2.2 (fourth_cell.1.symm.trans (l.trans fourth_cell.2.1))
  intro p
  exact fourth_cell.2.2 (fourth_cell.1.symm.trans (p.unit _ trivial))

theorem refute_claim_22 : ¬claim_22 := fun h => fourth_fails.1 h.1

def pairMatch (e r q : Dot M) (T W : Bin (Dot M)) (labels : Fin N → Bool) :=
  ∃ P : Bin (Dot M), Neutral (Low r) e P ∧ agreesOn labels T P ∧ W = formula e r q P

def localWitness (e r : Dot M) (T : Bin (Dot M)) (labels : Fin N → Bool) :=
  ∃ P : Bin (Dot M), Ub e r P ∧ agreesOn labels T P

def printedJump (e r q : L) :=
  ∀ i, oblique e r i → sideways q i → i ⊔ q = ⊤

omit [BoundedOrder L] in
theorem contradict_mono (x y z : L) (k : y ≤ z) (u : ¬ U x y ≤ U x z) :
    ¬ Increasing U ∧ ¬ Uni e U :=
  ⟨fun b => u (b _ _ _ k),fun h => u (grows_if_uni h _ _ _ k)⟩

noncomputable def localOp (e : L) (x y : L) : L :=
  if x ≤ e then if y ≤ e then x ⊓ y else y
  else if y ≤ e then x else x ⊔ y

theorem local_expand (e : L) :
    localOp e = expand e e (fun x y => x ⊓ y) (fun x y => x ⊔ y) := by
  funext x y
  by_cases i : x ≤ e <;> by_cases j : y ≤ e <;> simp [localOp,expand,crossUnit,i,j]

theorem local_uni (e : L) : Uni e (localOp e) := by
  rw [local_expand]
  have p : Neutral (Low e) e (fun x y => x ⊓ y) :=
    ⟨⟨⟨fun _ i _ _ => inf_le_left.trans i,fun _ _ _ _ => inf_comm _ _,
      fun _ _ _ _ _ _ => inf_assoc _ _ _⟩,fun _ _ _ _ _ _ l => inf_le_inf le_rfl l⟩,
      le_rfl,fun _ i => inf_eq_right.mpr i⟩
  refine expand_uni p (fun _ _ i j _ => ⟨i,j⟩) ?_
  exact ⟨sup_comm,fun _ _ => le_sup_left,fun _ _ _ _ _ _ l => sup_le_sup le_rfl l,
    fun _ _ _ _ i j => (j i).elim,fun x y z _ _ _ => sup_assoc x y z⟩

theorem local_props (a : e ≤ r) : Ub e r (localOp e) ∧ classMax e r (localOp e) := by
  have p : Neutral (Low r) e (localOp e) := by
    refine (show Neutral univ e (localOp e) from local_uni e).restrict (subset_univ _) a ?_
    intro x i y j
    change localOp e x y ≤ r
    unfold localOp
    split_ifs
    · exact inf_le_left.trans i
    · exact j
    · exact i
    exact sup_le i j
  refine ⟨⟨p,?_⟩,p,?_⟩
  · intro x y _ _ i
    unfold localOp at i
    split_ifs at i <;> first | exact ⟨by assumption,by assumption⟩ | exact sup_le_iff.mp i
  intro x y i _ j
  simp only [localOp,ite_eq_left i.le,ite_eq_right j]

def localCode (M : Chart N) (e : Fin N) (x y : Fin N) :=
  if M.le x e then if M.le y e then M.m x y else y
  else if M.le y e then x else M.j x y

theorem valid_on_labels (e : Dot M) (T : Bin (Fin N)) (b : Fin N → Bool)
    (p : ∀ x y, b x = true → b y = true → T x y = localCode M e.id x y) :
    agreesOn b (op M T) (localOp e) := by
  intro x y i j
  have h (u v : Dot M) : u ≤ v ↔ M.le u.id v.id := Iff.rfl
  apply dot_inj
  simp only [op,localOp,h,apply_ite Dot.id]
  exact p _ _ i j

theorem printed_missing {b : Fin N → Bool} {r : Dot M} (x : Dot M) (i : x ≤ r)
    (h : b x.id = false) : ¬ filled r b := by
  intro f
  exact Bool.false_ne_true (h.symm.trans ((f x).mpr i))

/- Fig. 1.3, in full table order: 0, q, e, R, s, t, m, d, 1. -/
def fig13 : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,398,396,392,440,416,448,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,2,3,3,7,7,7,8],
    ![2,2,2,3,3,7,7,7,8],
    ![3,3,3,3,3,7,7,7,8],
    ![4,3,3,3,4,5,7,7,8],
    ![5,7,7,7,5,5,7,7,8],
    ![6,7,7,7,7,7,6,7,8],
    ![7,7,7,7,7,7,7,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,0,0,0,1,1],
    ![0,1,2,2,0,0,0,2,2],
    ![0,1,2,3,4,4,0,3,3],
    ![0,0,0,4,4,4,0,4,4],
    ![0,0,0,4,4,5,0,5,5],
    ![0,0,0,0,0,0,6,6,6],
    ![0,1,2,3,4,5,6,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D13 := Dot fig13
def e13 : D13 := ⟨2⟩
def r13 : D13 := ⟨3⟩
def q13 : D13 := ⟨1⟩
def labels13 : Fin 9 → Bool := fun i => i.val < 4
def small13 : Bin (Fin 9) := ![![0,0,0,3,0,0,0,0,0],
    ![0,1,1,3,0,0,0,0,0],
    ![0,1,2,3,0,0,0,0,0],
    ![3,3,3,3,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0]]
def big13 : Bin (Fin 9) := ![![0,0,0,3,4,5,6,7,8],
    ![0,1,1,3,4,5,6,8,8],
    ![0,1,2,3,4,5,6,7,8],
    ![3,3,3,3,8,8,8,8,8],
    ![4,4,4,8,8,8,8,8,8],
    ![5,5,5,8,8,7,7,8,8],
    ![6,6,6,8,8,7,7,8,8],
    ![7,7,7,8,8,8,8,8,8],
    ![8,8,8,8,8,8,8,8,8]]
def base13 := op fig13 small13
def full13 := op fig13 big13

def claim_23 : Prop := filled r13 labels13

theorem refute_claim_23 : ¬claim_23 :=
  printed_missing (r:=r13) (b:=labels13) ⟨4⟩ (by decide +kernel) (by decide +kernel)

def claim_24 : Prop :=
  let t : D13 := ⟨5⟩
  let m : D13 := ⟨6⟩
  let d : D13 := ⟨7⟩
  localWitness e13 r13 base13 labels13 ∧ (⊥ < q13 ∧ q13 < e13) ∧
    sep e13 r13 q13 ∧ t ⊔ m = d ∧ m ⊔ q13 = d ∧ d < ⊤ ∧
    ¬ pairTop e13 r13 ∧ ¬ jump e13 r13 q13

theorem prove_claim_24 : claim_24 := by
  refine ⟨⟨localOp e13,(local_props (e:=e13) (r:=r13) (by decide +kernel)).1,
    valid_on_labels e13 small13 labels13 (by decide +kernel)⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · unfold sep farPair oblique fits sideways;decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    exact (show (⟨5⟩ : D13) ⊔ ⟨6⟩ ≠ ⊤ by decide +kernel)
      (h ⟨5⟩ ⟨6⟩ (by unfold farPair sideways;decide +kernel)
      (by unfold farPair sideways;decide +kernel) (by decide +kernel))
  intro h
  exact (show (⟨6⟩ : D13) ⊔ q13 ≠ ⊤ by decide +kernel)
    (h ⟨6⟩ (by unfold farPair sideways;decide +kernel) (by unfold sideways;decide +kernel))

def claim_25 : Prop := pairMatch e13 r13 q13 base13 full13 labels13

theorem refute_claim_25 : ¬claim_25 := by
  rintro ⟨T,_,_,w⟩
  have a := congrFun (congrFun w q13) ⟨7⟩
  unfold formula at a
  rw [expand_across (by decide +kernel) (by decide +kernel),crossUnit,ite_eq_left (by decide +kernel)] at a
  exact (show full13 q13 ⟨7⟩ ≠ (⟨7⟩ : D13) by decide +kernel) a

def claim_26 : Prop :=
  let s : D13 := ⟨4⟩
  let t : D13 := ⟨5⟩
  let m : D13 := ⟨6⟩
  let d : D13 := ⟨7⟩
  s < t ∧ full13 t m = d ∧ d < ⊤ ∧ full13 s m = ⊤ ∧ ¬ Increasing full13 ∧ ¬ Uni e13 full13

theorem prove_claim_26 : claim_26 := by
  refine ⟨?_,?_,?_,?_,contradict_mono ⟨6⟩ ⟨4⟩ ⟨5⟩ ?_ ?_⟩ <;> decide +kernel

/- Fig. 2.1, in full table order: 0, f, e, c, R, q, t, m, d, 1. -/
def fig21 : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,958,828,792,784,800,576,912,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,2,3,4,5,9,7,8,9],
    ![2,2,2,3,4,5,9,4,8,9],
    ![3,3,3,3,4,8,9,4,8,9],
    ![4,4,4,4,4,8,9,4,8,9],
    ![5,5,5,8,8,5,9,8,8,9],
    ![6,9,9,9,9,9,6,9,9,9],
    ![7,7,4,4,4,8,9,7,8,9],
    ![8,8,8,8,8,8,9,8,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,0,1,1,1],
    ![0,1,2,2,2,2,0,1,2,2],
    ![0,1,2,3,3,2,0,1,3,3],
    ![0,1,2,3,4,2,0,7,4,4],
    ![0,1,2,2,2,5,0,1,5,5],
    ![0,0,0,0,0,0,6,0,0,6],
    ![0,1,1,1,7,1,0,7,7,7],
    ![0,1,2,3,4,5,0,7,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D21 := Dot fig21
def e21 : D21 := ⟨2⟩
def r21 : D21 := ⟨4⟩
def q21 : D21 := ⟨5⟩
def labels21 : Fin 10 → Bool := fun i => i.val < 5
def small21 : Bin (Fin 10) := ![![0,0,0,3,4,0,0,0,0,0],
    ![0,1,1,3,4,0,0,0,0,0],
    ![0,1,2,3,4,0,0,0,0,0],
    ![3,3,3,3,4,0,0,0,0,0],
    ![4,4,4,4,4,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0]]
def big21 : Bin (Fin 10) := ![![0,0,0,3,4,5,6,7,8,9],
    ![0,1,1,3,4,5,6,7,8,9],
    ![0,5,2,3,4,5,6,7,8,9],
    ![3,3,3,3,4,9,9,9,9,9],
    ![4,4,4,4,4,9,9,9,9,9],
    ![5,5,5,9,9,9,9,9,9,9],
    ![6,6,6,9,9,9,9,9,9,9],
    ![7,7,7,9,9,9,9,9,9,9],
    ![8,8,8,9,9,9,9,9,9,9],
    ![9,9,9,9,9,9,9,9,9,9]]
def base21 := op fig21 small21
def full21 := op fig21 big21

def claim_27 : Prop := filled r21 labels21

theorem refute_claim_27 : ¬claim_27 :=
  printed_missing (r:=r21) (b:=labels21) ⟨7⟩ (by decide +kernel) (by decide +kernel)

def claim_28 : Prop :=
  middle r21 ∧ remote e21 r21 q21 ∧ jump e21 r21 q21 ∧ sep e21 r21 q21 ∧
    ∃ T : Bin D21, Ub e21 r21 T ∧ agreesOn labels21 base21 T ∧ Uni e21 (formula e21 r21 q21 T)

theorem prove_claim_28 : claim_28 := by
  have a : middle r21 := by unfold middle;decide +kernel
  have b : remote e21 r21 q21 := by unfold remote sideways fits;decide +kernel
  have c : jump e21 r21 q21 := by unfold jump farPair sideways;decide +kernel
  have d : sep e21 r21 q21 := by unfold sep farPair oblique fits sideways;decide +kernel
  have p := (local_props (e:=e21) (r:=r21) (by decide +kernel)).1
  exact ⟨a,b,c,d,localOp e21,p,valid_on_labels e21 small21 labels21 (by decide +kernel),
    ((prove_claim_5 D21 r21 e21 q21 a b _ p.1 c).1 p).mpr d⟩

def claim_29 : Prop := pairMatch e21 r21 q21 base21 full21 labels21 ∧ Uni e21 full21

theorem eighth_fails : ¬ pairMatch e21 r21 q21 base21 full21 labels21 ∧ ¬ Uni e21 full21 := by
  have n : full21 e21 ⟨1⟩ ≠ (⟨1⟩ : D21) := by decide +kernel
  constructor
  · rintro ⟨T,p,_,w⟩
    have a := congrFun (congrFun w e21) ⟨1⟩
    have i : (⟨1⟩ : D21) ≤ r21 := by decide +kernel
    unfold formula at a
    rw [expand_left p.mem i,p.unit _ i] at a
    exact n a
  exact fun u => n (u.unit _ trivial)

theorem refute_claim_29 : ¬claim_29 := fun h => eighth_fails.2 h.2

/- Fig. 2.2, in full table order: 0, e, R, s, t, m, q, d, 1. -/
def fig22 : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,454,388,428,464,416,448,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,2,2,6,7,6,7,8],
    ![2,2,2,2,7,7,7,7,8],
    ![3,2,2,3,7,5,7,7,8],
    ![4,6,7,7,4,7,6,7,8],
    ![5,7,7,5,7,5,7,7,8],
    ![6,6,7,7,6,7,6,7,8],
    ![7,7,7,7,7,7,7,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,1,0,0,0,1,1,1],
    ![0,1,2,3,0,3,1,2,2],
    ![0,0,3,3,0,3,0,3,3],
    ![0,0,0,0,4,0,4,4,4],
    ![0,0,3,3,0,5,0,5,5],
    ![0,1,1,0,4,0,6,6,6],
    ![0,1,2,3,4,5,6,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D22 := Dot fig22
def e22 : D22 := ⟨1⟩
def r22 : D22 := ⟨2⟩
def q22 : D22 := ⟨6⟩
def labels22 : Fin 9 → Bool := fun i => i.val < 3
def small22 : Bin (Fin 9) := ![![0,0,2,0,0,0,0,0,0],
    ![0,1,2,0,0,0,0,0,0],
    ![2,2,2,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0]]
def big22 : Bin (Fin 9) := ![![0,0,2,3,4,5,6,7,8],
    ![0,1,2,3,4,5,6,7,8],
    ![2,2,2,8,8,8,8,8,8],
    ![3,3,8,8,8,8,8,8,8],
    ![4,4,8,8,7,7,8,8,8],
    ![5,5,8,8,7,7,8,8,8],
    ![6,6,8,8,8,8,8,8,8],
    ![7,7,8,8,8,8,8,8,8],
    ![8,8,8,8,8,8,8,8,8]]
def base22 := op fig22 small22
def full22 := op fig22 big22

def claim_30 : Prop := filled r22 labels22

theorem refute_claim_30 : ¬claim_30 :=
  printed_missing (r:=r22) (b:=labels22) ⟨3⟩ (by decide +kernel) (by decide +kernel)

def claim_31 : Prop :=
  let m : D22 := ⟨5⟩
  let d : D22 := ⟨7⟩
  localWitness e22 r22 base22 labels22 ∧ remote e22 r22 q22 ∧
    sep e22 r22 q22 ∧ m ⊔ q22 = d ∧ d < ⊤ ∧
    ¬ printedJump e22 r22 q22

theorem prove_claim_31 : claim_31 := by
  refine ⟨⟨localOp e22,(local_props (e:=e22) (r:=r22) (by decide +kernel)).1,
    valid_on_labels e22 small22 labels22 (by decide +kernel)⟩,?_,?_,?_,?_,?_⟩
  · unfold remote sideways fits;decide +kernel
  · unfold sep farPair oblique fits sideways;decide +kernel
  · decide +kernel
  · decide +kernel
  intro h
  exact (show (⟨3⟩ : D22) ⊔ q22 ≠ ⊤ by decide +kernel)
    (h ⟨3⟩ (by unfold oblique fits sideways;decide +kernel) (by unfold sideways;decide +kernel))

def claim_32 : Prop := pairMatch e22 r22 q22 base22 full22 labels22

theorem refute_claim_32 : ¬claim_32 := by
  rintro ⟨T,_,_,w⟩
  let t : D22 := ⟨4⟩
  have i : farPair e22 r22 t := by unfold farPair sideways;decide +kernel
  have a := congrFun (congrFun w t) t
  unfold formula at a
  rw [expand_right i.2.1 i.2.1,outside,ite_eq_left (And.intro i i)] at a
  exact (show full22 t t ≠ t ⊔ t ⊔ q22 by decide +kernel) a

def claim_33 : Prop :=
  let s : D22 := ⟨3⟩
  let t : D22 := ⟨4⟩
  let m : D22 := ⟨5⟩
  let d : D22 := ⟨7⟩
  s < m ∧ full22 t m = d ∧ d < ⊤ ∧ full22 t s = ⊤ ∧ ¬ Increasing full22 ∧ ¬ Uni e22 full22

theorem prove_claim_33 : claim_33 := by
  refine ⟨?_,?_,?_,?_,contradict_mono ⟨4⟩ ⟨3⟩ ⟨5⟩ ?_ ?_⟩ <;> decide +kernel

/- Witness 31, elements: 0, q, e, R, d, u, v, 1. -/
def fig31 : Chart 8 where
  base := 0
  peak := 7
  le x y := Nat.testBit (![255,254,156,152,144,176,208,128] x) y.val
  j := ![![0,1,2,3,4,5,6,7],
    ![1,1,2,3,4,5,6,7],
    ![2,2,2,3,4,4,4,7],
    ![3,3,3,3,4,4,4,7],
    ![4,4,4,4,4,4,4,7],
    ![5,5,4,4,4,5,4,7],
    ![6,6,4,4,4,4,6,7],
    ![7,7,7,7,7,7,7,7]]
  m := ![![0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1],
    ![0,1,2,2,2,1,1,2],
    ![0,1,2,3,3,1,1,3],
    ![0,1,2,3,4,5,6,4],
    ![0,1,1,1,5,5,1,5],
    ![0,1,1,1,6,1,6,6],
    ![0,1,2,3,4,5,6,7]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D31 := Dot fig31
def e31 : D31 := ⟨2⟩
def r31 : D31 := ⟨3⟩
def q31 : D31 := ⟨1⟩

/- Witness 32, elements: 0, q, e, R, d, s, u, 1. -/
def fig32 : Chart 8 where
  base := 0
  peak := 7
  le x y := Nat.testBit (![255,158,156,152,144,248,208,128] x) y.val
  j := ![![0,1,2,3,4,5,6,7],
    ![1,1,2,3,4,3,4,7],
    ![2,2,2,3,4,3,4,7],
    ![3,3,3,3,4,3,4,7],
    ![4,4,4,4,4,4,4,7],
    ![5,3,3,3,4,5,6,7],
    ![6,4,4,4,4,6,6,7],
    ![7,7,7,7,7,7,7,7]]
  m := ![![0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,0,0,1],
    ![0,1,2,2,2,0,0,2],
    ![0,1,2,3,3,5,5,3],
    ![0,1,2,3,4,5,6,4],
    ![0,0,0,5,5,5,5,5],
    ![0,0,0,5,6,5,6,6],
    ![0,1,2,3,4,5,6,7]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D32 := Dot fig32
def e32 : D32 := ⟨2⟩
def r32 : D32 := ⟨3⟩
def q32 : D32 := ⟨1⟩

/- Witness 33, elements: 0, e, k, c, R, x, q, 1. -/
def fig33 : Chart 8 where
  base := 0
  peak := 7
  le x y := Nat.testBit (![255,218,252,216,144,224,192,128] x) y.val
  j := ![![0,1,2,3,4,5,6,7],
    ![1,1,3,3,4,6,6,7],
    ![2,3,2,3,4,5,6,7],
    ![3,3,3,3,4,6,6,7],
    ![4,4,4,4,4,7,7,7],
    ![5,6,5,6,7,5,6,7],
    ![6,6,6,6,7,6,6,7],
    ![7,7,7,7,7,7,7,7]]
  m := ![![0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,0,1,1],
    ![0,0,2,2,2,2,2,2],
    ![0,1,2,3,3,2,3,3],
    ![0,1,2,3,4,2,3,4],
    ![0,0,2,2,2,5,5,5],
    ![0,1,2,3,3,5,6,6],
    ![0,1,2,3,4,5,6,7]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

abbrev D33 := Dot fig33
def e33 : D33 := ⟨1⟩
def r33 : D33 := ⟨4⟩
def q33 : D33 := ⟨6⟩

theorem pair_eval (i : farPair e r x) (j : farPair e r y) :
    formula e r q U x y = x ⊔ y ⊔ q := by
  unfold formula
  rw [expand_right i.2.1 j.2.1,outside,ite_eq_left (And.intro i j)]

theorem cross_eval (i : farPair e r x) (j : y ≤ r) (f : ¬ y ≤ e) :
    formula e r q U x y = ⊤ := by
  unfold formula
  rw [expand_back i.2.1 j,crossUnit,ite_eq_right f]

theorem outer_not_mono (y : L) (i : farPair e r x) (j : y ≤ r) (f : ¬ y ≤ e)
    (k : y ≤ x) (n : x ⊔ q ≠ ⊤) : ¬Uni e (formula e r q U) := by
  intro h
  have v := h.inc x trivial y trivial x trivial k
  rw [cross_eval i j f,pair_eval i i,sup_idem] at v
  exact n (top_unique v)

theorem pair31_break (T : Bin D31) : ¬ Uni e31 (formula e31 r31 q31 T) := by
  intro h
  let u : D31 := ⟨5⟩
  let v : D31 := ⟨6⟩
  let d : D31 := ⟨4⟩
  have i : farPair e31 r31 u := by unfold farPair sideways;decide +kernel
  have j : farPair e31 r31 v := by unfold farPair sideways;decide +kernel
  have a : u ⊔ u ⊔ q31 = u := by decide +kernel
  have b : u ⊔ v ⊔ q31 = d := by decide +kernel
  have f : ¬farPair e31 r31 d := by unfold farPair sideways;decide +kernel
  have t := h.assoc u trivial u trivial v trivial
  rw [pair_eval i i,a,pair_eval i j,b] at t
  have k : ¬ d ≤ r31 := by decide +kernel
  have l : formula e31 r31 q31 T u d = ⊤ := by
    unfold formula
    rw [expand_right i.2.1 k,outside,ite_eq_right (fun s => f s.2)]
  exact (show d ≠ ⊤ by decide +kernel) (t.trans l)

theorem jump32_break (T : Bin D32) : ¬ Uni e32 (formula e32 r32 q32 T) := by
  refine outer_not_mono (x:=(⟨6⟩ : D32)) ⟨5⟩ ?_ ?_ ?_ ?_ ?_
  · unfold farPair sideways;decide +kernel
  all_goals decide +kernel

theorem jump22_break (T : Bin D22) : ¬ Uni e22 (formula e22 r22 q22 T) := by
  refine outer_not_mono (x:=(⟨5⟩ : D22)) ⟨3⟩ ?_ ?_ ?_ ?_ ?_
  · unfold farPair sideways;decide +kernel
  all_goals decide +kernel

theorem sep33_break (T : Bin D33) : ¬ Uni e33 (formula e33 r33 q33 T) := by
  refine outer_not_mono (x:=(⟨5⟩ : D33)) ⟨2⟩ ?_ ?_ ?_ ?_ ?_
  · unfold farPair sideways;decide +kernel
  all_goals decide +kernel

def breakLow (e r q : L) (T : Bin L) :=
  middle r ∧ extra e r ∧ Ub e r T ∧ sep e r q ∧ ¬ Uni e (formula e r q T)

theorem data31 :
    firstRegion e31 r31 q31 ∧ breakLow e31 r31 q31 (localOp e31) ∧
    ¬ pairTop e31 r31 ∧ jump e31 r31 q31 ∧ printedJump e31 r31 q31 := by
  refine ⟨.inl ?_,⟨?_,⟨⟨4⟩,.inr (.inr ?_)⟩,(local_props ?_).1,?_,pair31_break _⟩,?_,?_,?_⟩
  · decide +kernel
  · unfold middle;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold sep farPair oblique fits sideways;decide +kernel
  · unfold pairTop farPair sideways;decide +kernel
  · unfold jump farPair sideways;decide +kernel
  · unfold printedJump oblique fits sideways;decide +kernel

theorem data32 :
    firstRegion e32 r32 q32 ∧ breakLow e32 r32 q32 (localOp e32) ∧
    pairTop e32 r32 ∧ ¬ jump e32 r32 q32 ∧ ¬ printedJump e32 r32 q32 := by
  refine ⟨.inl ?_,⟨?_,⟨⟨4⟩,.inr (.inr ?_)⟩,(local_props ?_).1,?_,jump32_break _⟩,?_,?_,?_⟩
  · decide +kernel
  · unfold middle;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold sep farPair oblique fits sideways;decide +kernel
  · unfold pairTop farPair sideways;decide +kernel
  · unfold jump farPair sideways;decide +kernel
  · unfold printedJump oblique fits sideways;decide +kernel

theorem data22 :
    remote e22 r22 q22 ∧ breakLow e22 r22 q22 (localOp e22) ∧
    ¬ jump e22 r22 q22 ∧ ¬ printedJump e22 r22 q22 := by
  refine ⟨prove_claim_31.2.1,⟨?_,⟨⟨7⟩,.inr (.inr ?_)⟩,(local_props ?_).1,
    prove_claim_31.2.2.1,jump22_break _⟩,?_,prove_claim_31.2.2.2.2.2⟩
  · unfold middle;decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold jump farPair sideways;decide +kernel

def claim_34 : Prop :=
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r e q : L) (T : Bin L),
    firstRegion e r q ∧ breakLow e r q T ∧ ¬pairTop e r ∧ printedJump e r q) ∧
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r e q : L) (T : Bin L),
    firstRegion e r q ∧ breakLow e r q T ∧ pairTop e r ∧ ¬printedJump e r q)

theorem prove_claim_34 : claim_34 := by
  obtain ⟨a,b,f,_,j⟩ := data31
  obtain ⟨c,d,g,_,k⟩ := data32
  exact ⟨⟨D31,chartLat,chartBounds,r31,e31,q31,localOp e31,a,b,f,j⟩,
    ⟨D32,chartLat,chartBounds,r32,e32,q32,localOp e32,c,d,g,k⟩⟩

def claim_35 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r e q : L) (T : Bin L),
    remote e r q ∧ breakLow e r q T ∧ ¬printedJump e r q

theorem prove_claim_35 : claim_35 :=
  ⟨D22,chartLat,chartBounds,r22,e22,q22,localOp e22,data22.1,data22.2.1,data22.2.2.2⟩

theorem data33 : middle r33 ∧ remote e33 r33 q33 ∧
    jump e33 r33 q33 ∧ ¬sep e33 r33 q33 ∧
    Ub e33 r33 (localOp e33) ∧ classMax e33 r33 (localOp e33) := by
  refine ⟨?_,?_,?_,?_,local_props ?_⟩
  · unfold middle;decide +kernel
  · unfold remote sideways fits;decide +kernel
  · unfold jump farPair sideways;decide +kernel
  · unfold sep farPair oblique fits sideways;decide +kernel
  · decide +kernel

theorem transfer33_fails :
    ¬ (Ub e33 r33 (localOp e33) → Ub e33 ⊤ (formula e33 r33 q33 (localOp e33))) ∧
    ¬ (classMax e33 ⊤ (formula e33 r33 q33 (localOp e33)) ↔ classMax e33 r33 (localOp e33)) := by
  obtain ⟨_,_,_,_,u,v⟩ := data33
  exact ⟨fun h => sep33_break _ (as_univ.mp (h u).1),
    fun h => sep33_break _ (as_univ.mp (h.mpr v).1)⟩

def claim_36 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), remote e r q →
    ∀ U : Bin L, Neutral (Low r) e U → transferLaw e r q U

theorem refute_claim_36 : ¬claim_36 := by
  intro h
  obtain ⟨_,a,_,_,u,_⟩ := data33
  exact transfer33_fails.1 (h D33 r33 e33 q33 a _ u.1).2.1

def breakHigh (e r q : L) (T : Bin L) :=
  middle r ∧ extraDual e r ∧ Ut e r T ∧ sep e r q ∧ ¬ Uni e (formulaDual e r q T)

theorem break_rev (h : breakLow e r q U) : breakHigh (L:=Lᵒᵈ) e r q U := by
  obtain ⟨m,⟨x,k⟩,b,t,f⟩ := h
  refine ⟨m.symm,⟨x,?_⟩,⟨b.1.flip,b.2⟩,sep_rev t,fun a => f (dualUni.mpr a)⟩
  exact k.imp rem_rev (Or.imp far_rev And.symm)

theorem pair_rev : pairBot (L:=Lᵒᵈ) e r ↔ pairTop e r :=
  ⟨fun h x y i j k => h x y (far_rev i) (far_rev j) k,
    fun h x y i j k => h x y (far_rev i) (far_rev j) k⟩

theorem jump_rev : fall (L:=Lᵒᵈ) e r q ↔ jump e r q :=
  ⟨fun h x i j => h x (far_rev i) j.symm,fun h x i j => h x (far_rev i) j.symm⟩

def claim_37 : Prop :=
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r e q : L) (T : Bin L),
    thirdRegion e r q ∧ breakHigh e r q T ∧ ¬pairBot e r ∧ fall e r q) ∧
  (∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r e q : L) (T : Bin L),
    thirdRegion e r q ∧ breakHigh e r q T ∧ pairBot e r ∧ ¬fall e r q)

theorem prove_claim_37 : claim_37 := by
  obtain ⟨a,b,f,j,_⟩ := data31
  obtain ⟨c,d,g,k,_⟩ := data32
  refine ⟨⟨D31ᵒᵈ,inferInstance,inferInstance,r31,e31,q31,localOp (L:=D31) e31,
    a.imp And.symm obl_rev,break_rev b,fun t => f (pair_rev.mp t),jump_rev.mpr j⟩,
    ⟨D32ᵒᵈ,inferInstance,inferInstance,r32,e32,q32,localOp (L:=D32) e32,
    c.imp And.symm obl_rev,break_rev d,pair_rev.mpr g,fun t => k (jump_rev.mp t)⟩⟩

def claim_38 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r e q : L) (T : Bin L),
    remote e r q ∧ breakHigh e r q T ∧ ¬fall e r q

theorem prove_claim_38 : claim_38 :=
  ⟨D22ᵒᵈ,inferInstance,inferInstance,r22,e22,q22,localOp (L:=D22) e22,rem_rev data22.1,
    break_rev data22.2.1,fun t => data22.2.2.1 (jump_rev.mp t)⟩

def claim_39 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L), remote e r q →
    ∀ U : Bin L, Neutral (High r) e U → transferDual e r q U

theorem refute_claim_39 : ¬claim_39 := by
  intro h
  obtain ⟨_,a,_,_,u,_⟩ := data33
  have b := h D33ᵒᵈ r33 e33 q33 (rem_rev a) _ u.1.flip
  exact transfer33_fails.1 (transfer_rev.mp b).2.1

end Audit.A4985
