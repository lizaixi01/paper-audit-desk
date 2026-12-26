import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9796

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

theorem outside_grows (x y : L) : x ≤ outside e r q x y := by
  unfold outside
  split
  · exact le_sup_of_le_left le_sup_left
  · exact le_top

def classMax (e r : L) (U : Bin L) :=
  Neutral (Low r) e U ∧ ∀ x y, x < e → y ≤ r → ¬ y ≤ e → U x y = y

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

theorem transfer (p : Neutral (Low r) e U) (u : Uni e (formula e r q U)) :
    transferLaw e r q U := by
  refine ⟨fun h => h ▸ all_formula e q U,fun b =>
    ⟨as_univ.mpr u,formula_border p b.2⟩,?_⟩
  exact max_iff p |>.trans (and_iff_right u)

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

 
/- A small product lattice witnesses both parameter regions.
   The preceding transfer theorem covers the separate reading that
   the extension is already known to be a uninorm. -/
abbrev Grid := Fin 3 × Fin 4
instance gridLT (x y : Grid) : Decidable (x < y) :=
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

def cut : Grid := (2,2)
def pt : Grid := (1,1)
def above : Grid := (0,3)
def lowerPoint : Grid := (0,2)
def firstQ : Grid := (0,1)
def secondQ : Grid := (1,3)

theorem onlyAbove (x : Grid) (hi : farPair pt cut x) : x = above := by
  rcases x with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | exfalso; revert hi; unfold farPair sideways; decide

theorem pairs : pairTop pt cut := by
  intro x y hx hy hxy
  exact (hxy ((onlyAbove _ hx).trans (onlyAbove _ hy).symm)).elim

theorem jumpAbove (q : Grid) (h : fits above q) : jump pt cut q := by
  intro x hx hs
  rw [onlyAbove _ hx] at hs
  exact (h.elim hs.1 hs.2).elim

theorem breakAt (q : Grid) (w : above ⊔ q ≠ ⊤) (P : Bin Grid) :
    ¬ Neutral (Low ⊤) pt (formula pt cut q P) := by
  intro h
  have z := h.inc above (show above ≤ ⊤ from le_top)
    lowerPoint (show lowerPoint ≤ ⊤ from le_top) above (show above ≤ ⊤ from le_top)
    (by decide : lowerPoint ≤ above)
  have i : ¬ above ≤ cut := by decide
  have j : lowerPoint ≤ cut := by decide
  have n : ¬ lowerPoint ≤ pt := by decide
  have b : farPair pt cut above := by unfold farPair sideways; decide
  rw [formula, expand_back i j, crossUnit, ite_eq_right n, expand_right i i,
    outside, ite_eq_left (And.intro b b), sup_idem] at z
  exact w (top_unique z)

theorem consequencesFail (q : Grid) (w : above ⊔ q ≠ ⊤) :
    ¬ (Ub pt cut (localOp pt) → Ub pt ⊤ (formula pt cut q (localOp pt))) ∧
    ¬ (classMax pt ⊤ (formula pt cut q (localOp pt)) ↔ classMax pt cut (localOp pt)) := by
  obtain ⟨u,m⟩ := local_props (by decide : pt ≤ cut)
  exact ⟨fun h => breakAt q w _ (h u).1,fun h => breakAt q w _ (h.mpr m).1⟩

-- [REPAIR] IMPLICIT_GUARD: Definition 2.6 uses U_max only for an interior neutral element.
-- The top identity is quantified separately, as it does not use the interior-cut hypothesis.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (∀ (e q : L) (U : Bin L), Neutral (Low ⊤) e U → formula e ⊤ q U = U) ∧
    ∀ (r e q : L) (U : Bin L), middle r → Neutral (Low r) e U →
      firstRegion e r q → pairTop e r → jump e r q →
      (Ub e r U → Ub e ⊤ (formula e r q U)) ∧
      (⊥ < e → e < r → (classMax e ⊤ (formula e r q U) ↔ classMax e r U))

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have b := (local_props (by decide : pt ≤ cut)).1.1
  have k := (h Grid).2 cut pt firstQ _ (by unfold middle; decide) b
    (.inl (by decide)) pairs (jumpAbove firstQ (Or.inr (by decide)))
  exact (consequencesFail firstQ (by decide)).2 (k.2 (by decide) (by decide))

-- [REPAIR] IMPLICIT_GUARD: Definition 2.6 uses U_max only for an interior neutral element.
-- The top identity is independent of q being incomparable with a proper cut in Theorem 3.2.
def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (∀ (e q : L) (U : Bin L), Neutral (Low ⊤) e U → formula e ⊤ q U = U) ∧
    ∀ (r e q : L) (U : Bin L), middle r → Neutral (Low r) e U →
      remote e r q → jump e r q →
      (Ub e r U → Ub e ⊤ (formula e r q U)) ∧
      (⊥ < e → e < r → (classMax e ⊤ (formula e r q U) ↔ classMax e r U))

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have b := (local_props (by decide : pt ≤ cut)).1.1
  have k := (h Grid).2 cut pt secondQ _ (by unfold middle; decide) b
    (by unfold remote sideways fits; decide) (jumpAbove secondQ (Or.inl (by decide)))
  exact (consequencesFail secondQ (by decide)).2 (k.2 (by decide) (by decide))

end Audit.A9796
