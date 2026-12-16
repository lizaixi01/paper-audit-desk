import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5056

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

def sideways (e x : L) := ¬ x ≤ e ∧ ¬ e ≤ x

def oneSide (a b x : L) := sideways a x ∧ (x ≤ b ∨ b ≤ x)

def both (a b x : L) := sideways a x ∧ sideways b x

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L),
    {x | oneSide a a x} = ∅ ∧ {x | both a a x} = {x | sideways a x}

theorem prove_claim_1 : claim_1 := by
  intro L _ _ a
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr ?_,?_⟩
  · rintro x ⟨h,i|i⟩
    · exact h.1 i
    exact h.2 i
  ext
  simp [both]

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

theorem assoc_partition :
  ∀ (X : Type) [Nonempty X] (n : ℕ) (A : Fin n → Set X) (P : Bin X),
    (∀ x y, P x y = P y x) →
    (∀ i j k, i < j → j < k → alt P (A i) (A j) (A k)) →
    (∀ i j, i < j → alt P (A i) (A i) (A j)) →
    (∀ i j, i < j → alt P (A i) (A j) (A j)) →
    (∀ i, alt P (A i) (A i) (A i)) →
    ∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, ∀ z ∈ ⋃ i, A i, P (P x y) z = P x (P y z) := by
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
  ∀ (X : Type) [Nonempty X] (n : ℕ) (A : Fin n → Set X) (P : Bin X),
    (∀ x y, P x y = P y x) →
    (grouped P (⋃ i, A i) (⋃ i, A i) (⋃ i, A i) ↔
      (∀ i j k, i < j → j < k → alt P (A i) (A j) (A k)) ∧
      (∀ i j, i < j → grouped P (A i) (A i) (A j)) ∧
      (∀ i j, i < j → grouped P (A i) (A j) (A j)) ∧
      ∀ i, grouped P (A i) (A i) (A i))

theorem prove_claim_3 : claim_3 := by
  intro X _ n A P s
  constructor
  · intro h
    have f (i j k) : grouped P (A i) (A j) (A k) :=
      fun x l y u z w => h x (mem_iUnion.mpr ⟨i,l⟩) y (mem_iUnion.mpr ⟨j,u⟩) z (mem_iUnion.mpr ⟨k,w⟩)
    refine ⟨?_,fun i j _ => f i i j,fun i j _ => f i j j,fun i => f i i i⟩
    intro i j k _ _ x a y b z c
    refine ⟨(f i j k x a y b z c).symm.trans (s _ _),?_⟩
    rw [← f i j k x a y b z c,s y z,f i k j x a z c y b,s x z]
  rintro ⟨m,u,v,w⟩ x a y b z c
  exact (assoc_partition X n A P s m (fun i j h => (u i j h).twiceLeft s)
    (fun i j h => (v i j h).twiceRight s) (fun i => (w i).twiceLeft s) x a y b z c).symm

def mixed (e a x : L) := oneSide e a x ∨ (e < x ∧ x ≤ a)

def compatible (x z : L) := x ≤ z ∨ z ≤ x

def firstRule (e a : L) (H : Bin L) (C : L → Prop) :=
  ∀ z, C z → ∀ x y, mixed e a x → compatible x z → mixed e a y → compatible y z →
    compatible (H x y) z

def secondRule (e a : L) (H : Bin L) (C : L → Prop) :=
  ∀ z, C z → ∀ x y,
    ((x ≤ a ∧ mixed e a y ∧ sideways z y) ∨ (mixed e a x ∧ sideways z x ∧ y ≤ a)) →
    sideways z (H x y)

def fourRules (e a : L) (H : Bin L) :=
  firstRule e a H (both e a) ∧ secondRule e a H (both e a) ∧
  firstRule e a H (oneSide a e) ∧ secondRule e a H (oneSide a e)

def allowed (e z x : L) := x ≤ e ∨ x ≤ z

def boundaryRule (e a : L) (H : Bin L) :=
  ∀ z, sideways a z → ∀ x y, x ≤ a → y ≤ a →
    (H x y ≤ z ∨ H x y ≤ e ↔ allowed e z x ∧ allowed e z y)

noncomputable def extendJoin (e a : L) (H : Bin L) (x y : L) :=
  if x ≤ a ∧ y ≤ a then H x y else
  if both e a x ∧ y ≤ e then x else
  if x ≤ e ∧ both e a y then y else x ⊔ y

noncomputable def attachJoin (e z x : L) := if x ≤ e then z else z ⊔ x

theorem mixed_iff (l : e ≤ a) : mixed e a x ↔ x ≤ a ∧ ¬x ≤ e := by
  constructor
  · rintro (⟨h,i|i⟩|⟨h,i⟩)
    · exact ⟨i,h.1⟩
    · exact (h.2 (l.trans i)).elim
    exact ⟨i,h.not_ge⟩
  rintro ⟨i,h⟩
  by_cases j : e ≤ x
  · exact .inr ⟨lt_iff_le_not_ge.mpr ⟨j,h⟩,i⟩
  exact .inl ⟨⟨h,j⟩,.inl i⟩

theorem side_or_one (h : sideways a z) : both e a z ∨ oneSide a e z := by
  by_cases k : z ≤ e ∨ e ≤ z
  · exact .inr ⟨h,k⟩
  exact .inl ⟨⟨fun i => k (.inl i),fun i => k (.inr i)⟩,h⟩

theorem out_no (h : ¬z ≤ a) (i : x ≤ a) : ¬z ≤ x := fun g => h (g.trans i)

theorem boundary_first {C : L → Prop} (l : e ≤ a)
    (w : ∀ z, C z → sideways a z)
    (s : Uni e (extendJoin e a H)) : firstRule e a H C := by
  intro z k x y i u j v
  have b := (mixed_iff l).mp i
  have c := (mixed_iff l).mp j
  have h := w z k
  have f := u.resolve_right (out_no h.1 b.1)
  have g := v.resolve_right (out_no h.1 c.1)
  have o : Neutral univ e (extendJoin e a H) := s
  have a' := o.inc x trivial y trivial z trivial g
  rw [extendJoin,ite_eq_left ⟨b.1,c.1⟩] at a'
  have lz : ¬both e a x := fun t => t.2.1 b.1
  simp [extendJoin,h.1,b.2,lz,sup_eq_right.mpr f] at a'
  exact .inl a'

theorem extend_inside (i : x ≤ a) (j : y ≤ a) :
    extendJoin e a H x y = H x y := ite_eq_left ⟨i,j⟩

theorem extend_commutes (p : Neutral (Low a) e H) (x y : L) :
    extendJoin e a H x y = extendJoin e a H y x := by
  by_cases h : x ≤ a ∧ y ≤ a
  · rw [extend_inside h.1 h.2,extend_inside h.2 h.1,p.comm x h.1 y h.2]
  have k : ¬(y ≤ a ∧ x ≤ a) := fun i => h i.symm
  unfold extendJoin
  rw [ite_eq_right h,ite_eq_right k,sup_comm x y]
  split
  · next i =>
    rw [ite_eq_right (fun j => i.1.1.1 j.2),ite_eq_left ⟨i.2,i.1⟩]
  next i =>
    have o : ¬(y ≤ e ∧ both e a x) := fun j => i j.symm
    simp only [ite_eq_right o,and_comm]

theorem extend_outer (l : e ≤ a) (k : ¬z ≤ a) :
    extendJoin e a H z x = attachJoin e z x := by
  have o := out_no k l
  by_cases i : x ≤ e
  · by_cases v : e ≤ z
    · simp [extendJoin,attachJoin,k,o,i,show ¬both e a z from fun f => f.1.2 v,
        sup_eq_left.mpr (i.trans v)]
    have w : both e a z := ⟨⟨o,v⟩,⟨k,fun j => v (l.trans j)⟩⟩
    simp [extendJoin,k,w,i,attachJoin]
  simp [extendJoin,k,o,i,attachJoin]

theorem attach_lower (e z x : L) : z ≤ attachJoin e z x := by
  unfold attachJoin
  split
  · exact le_rfl
  exact le_sup_left

theorem attach_bound : attachJoin e z x ≤ w ↔ z ≤ w ∧ allowed e w x := by
  by_cases i : x ≤ e <;> simp [attachJoin,allowed,i,sup_le_iff]

theorem attach_assoc (e z x y : L) :
    attachJoin e (attachJoin e z x) y = attachJoin e (attachJoin e z y) x := by
  by_cases i : x ≤ e <;> by_cases j : y ≤ e <;>
    simp [attachJoin,i,j,sup_right_comm z x y]

theorem boundary_second {C : L → Prop} (w : ∀ z, C z → sideways a z)
    (p : Neutral (Low a) e H) (s : Uni e (extendJoin e a H)) : secondRule e a H C := by
  intro z k x y r
  have h := w z k
  have l : e ≤ a := p.mem
  have f (u v : L) (j : mixed e a u) (t : sideways z u) (i : v ≤ a) : sideways z (H u v) := by
    obtain ⟨b,c⟩ := (mixed_iff l).mp j
    refine ⟨?_,out_no h.1 (p.mul u b v i)⟩
    intro bad
    have o : Neutral univ e (extendJoin e a H) := s
    have g := o.assoc z trivial u trivial v trivial
    rw [extend_outer l h.1,extend_inside b i,extend_outer l h.1,
      extend_outer l (fun v => h.1 ((attach_lower e z u).trans v))] at g
    have f' : attachJoin e z (H u v) ≤ z := attach_bound.mpr ⟨le_rfl,.inr bad⟩
    have b' := (attach_lower e (attachJoin e z u) v).trans (g.le.trans f')
    exact t.1 ((attach_bound.mp b').2.resolve_left c)
  rcases r with ⟨i,j,t⟩|⟨j,t,i⟩
  · rw [p.comm x i y ((mixed_iff l).mp j).1]
    exact f y x j t i
  exact f x y j t i

theorem four_needed (p : Neutral (Low a) e H) (s : Uni e (extendJoin e a H)) :
    fourRules e a H :=
  ⟨boundary_first p.mem (fun _ h => h.2) s,boundary_second (fun _ h => h.2) p s,
    boundary_first p.mem (fun _ h => h.1) s,boundary_second (fun _ h => h.1) p s⟩

theorem low_helper (p : Neutral (Low a) e H) (i : x ≤ e) (j : y ≤ a) : H x y ≤ y :=
  (p.toRegular.incL (i.trans p.mem) p.mem j i).trans (p.unit y j).le

theorem four_protect [OrderBot L] (p : Neutral (Low a) e H) (f : fourRules e a H)
    (h : sideways a z) (i : x ≤ a) (j : y ≤ a) (r : H x y ≤ z ∨ H x y ≤ e) :
    allowed e z x := by
  by_contra v
  have n : ¬x ≤ e := fun q => v (.inl q)
  have u : ¬x ≤ z := fun q => v (.inr q)
  have d := (mixed_iff (show e ≤ a from p.mem)).mpr ⟨i,n⟩
  have g : sideways z x := ⟨u,out_no h.1 i⟩
  have s (w : L) (k : w ≤ a) : ¬H x w ≤ z := by
    rcases side_or_one (e:=e) h with c|c
    · exact (f.2.1 z c x w (.inr ⟨d,g,k⟩)).1
    exact (f.2.2.2 z c x w (.inr ⟨d,g,k⟩)).1
  rcases r with l|l
  · exact s y j l
  have t := s _ (p.mul y j ⊥ bot_le)
  rw [← p.assoc x i y j ⊥ bot_le] at t
  exact t ((low_helper p l bot_le).trans bot_le)

theorem four_boundary [OrderBot L] (p : Neutral (Low a) e H) (f : fourRules e a H) :
    boundaryRule e a H := by
  intro z h x y i j
  constructor
  · intro r
    refine ⟨four_protect p f h i j r,four_protect p f h j i ?_⟩
    rwa [p.comm y j x i]
  rintro ⟨u,v⟩
  by_cases q : x ≤ e
  · have g := low_helper p q j
    exact v.elim (fun l => .inr (g.trans l)) (fun l => .inl (g.trans l))
  by_cases t : y ≤ e
  · rw [p.comm x i y j]
    exact .inl ((low_helper p t i).trans (u.resolve_left q))
  have g := (mixed_iff (show e ≤ a from p.mem)).mpr ⟨i,q⟩
  have l := (mixed_iff (show e ≤ a from p.mem)).mpr ⟨j,t⟩
  have k : compatible (H x y) z := by
    rcases side_or_one (e:=e) h with c|c
    · exact f.1 z c x y g (.inl (u.resolve_left q)) l (.inl (v.resolve_left t))
    exact f.2.2.1 z c x y g (.inl (u.resolve_left q)) l (.inl (v.resolve_left t))
  exact .inl (k.resolve_right (out_no h.1 (p.mul x i y j)))

theorem boundary_full (p : Neutral (Low a) e H) (f : boundaryRule e a H)
    (k : ¬z ≤ a) (i : x ≤ a) (j : y ≤ a) :
    allowed e z (H x y) ↔ allowed e z x ∧ allowed e z y := by
  by_cases h : a ≤ z
  · exact iff_of_true (.inr (le_trans (p.mul x i y j) h)) ⟨.inr (i.trans h),.inr (j.trans h)⟩
  exact or_comm.trans (f z ⟨k,h⟩ x y i j)

theorem attach_outside (k : ¬z ≤ a) (x : L) : ¬ attachJoin e z x ≤ a :=
  fun f => k ((attach_lower e z x).trans f)

theorem attach_inner (p : Neutral (Low a) e H) (f : boundaryRule e a H)
    (k : ¬z ≤ a) (i : x ≤ a) (j : y ≤ a) :
    attachJoin e (attachJoin e z x) y = attachJoin e z (H x y) := by
  have g (w : L) : attachJoin e (attachJoin e z x) y ≤ w ↔ attachJoin e z (H x y) ≤ w := by
    rw [attach_bound,attach_bound,attach_bound,and_assoc]
    by_cases l : z ≤ w
    · rw [boundary_full p f (fun u => k (l.trans u)) i j]
    simp [l]
  exact le_antisymm ((g _).mpr le_rfl) ((g _).mp le_rfl)

theorem attach_high (i : ¬x ≤ e) : attachJoin e z x = z ⊔ x := ite_eq_right i

theorem extend_outer_assoc (p : Neutral (Low a) e H) (f : boundaryRule e a H)
    (k : ¬z ≤ a) (x y : L) :
    extendJoin e a H (extendJoin e a H z x) y = extendJoin e a H z (extendJoin e a H x y) := by
  have l : e ≤ a := p.mem
  rw [extend_outer l k,extend_outer l (attach_outside k _),extend_outer l k]
  by_cases i : x ≤ a
  · by_cases j : y ≤ a
    · rw [extend_inside i j,attach_inner p f k i j]
    rw [extend_commutes p x y,extend_outer l j]
    have u := out_no j l
    have v := out_no (attach_outside (e:=e) j x) l
    by_cases t : x ≤ e
    · simp [attachJoin,t,u]
    rw [attach_high u,attach_high v,attach_high t,attach_high t]
    exact (sup_right_comm z x y).trans (sup_assoc z y x)
  rw [extend_outer l i]
  have u := out_no i l
  have v := out_no (attach_outside (e:=e) i y) l
  rw [attach_high v,show attachJoin e z x = z ⊔ x from attach_high u]
  by_cases t : y ≤ e <;> simp [attachJoin,t,sup_assoc]

theorem associate_by_outer {V : Bin L} (p : Neutral (Low a) e H)
    (inside : ∀ x y, x ≤ a → y ≤ a → V x y = H x y)
    (cs : ∀ x y, V x y = V y x)
    (outer : ∀ z, ¬z ≤ a → ∀ x y, V (V z x) y = V z (V x y)) (x y z : L) :
    V (V x y) z = V x (V y z) := by
  by_cases i : x ≤ a
  · by_cases j : y ≤ a
    · by_cases k : z ≤ a
      · rw [inside x y i j,inside y z j k,inside _ _ (p.mul x i y j) k,
          inside _ _ i (p.mul y j z k),p.assoc x i y j z k]
      rw [cs _ z,cs y z,cs x (V z y),cs x y,outer z k y x]
    rw [cs x y,outer y j x z,cs x z,← outer y j z x,cs _ x]
  exact outer x i y z

theorem attach_mono (e x : L) (h : y ≤ z) : attachJoin e x y ≤ attachJoin e x z := by
  apply attach_bound.mpr
  refine ⟨attach_lower _ _ _,?_⟩
  by_cases q : z ≤ e
  · exact .inl (h.trans q)
  rw [attach_high q]
  exact .inr (h.trans le_sup_right)

theorem extend_increases (p : Neutral (Low a) e H) (f : fourRules e a H) (h : y ≤ z) :
    extendJoin e a H x y ≤ extendJoin e a H x z := by
  have l : e ≤ a := p.mem
  by_cases i : x ≤ a
  · by_cases k : z ≤ a
    · rw [extend_inside i (h.trans k),extend_inside i k]
      exact p.inc x i y (h.trans k) z k h
    rw [extend_commutes p x z,extend_outer l k]
    by_cases j : y ≤ a
    · rw [extend_inside i j]
      by_cases u : x ≤ e
      · exact (low_helper p u j).trans (h.trans (attach_lower _ _ _))
      rw [attach_high u]
      by_cases v : y ≤ e
      · rw [p.comm x i y j]
        exact (low_helper p v i).trans le_sup_right
      by_cases w : a ≤ z ⊔ x
      · exact le_trans (p.mul x i y j) w
      have q : sideways a (z ⊔ x) := ⟨fun t => k (le_sup_left.trans t),w⟩
      have a₁ := (mixed_iff l).mpr ⟨i,u⟩
      have a₂ := (mixed_iff l).mpr ⟨j,v⟩
      have r : compatible (H x y) (z ⊔ x) := by
        rcases side_or_one (e:=e) q with t|t
        · exact f.1 _ t x y a₁ (.inl le_sup_right) a₂ (.inl (h.trans le_sup_left))
        exact f.2.2.1 _ t x y a₁ (.inl le_sup_right) a₂ (.inl (h.trans le_sup_left))
      exact r.resolve_right (out_no q.1 (p.mul x i y j))
    rw [extend_commutes p x y,extend_outer l j]
    by_cases g : x ≤ e
    · simpa [attachJoin,g] using h
    simpa [attachJoin,g] using sup_le_sup h (le_refl x)
  rw [extend_outer l i,extend_outer l i]
  exact attach_mono _ _ h

theorem extend_criterion [OrderBot L] (p : Neutral (Low a) e H) :
    Uni e (extendJoin e a H) ↔ fourRules e a H := by
  refine ⟨four_needed p,fun f => ?_⟩
  have l : e ≤ a := p.mem
  have h := four_boundary p f
  refine ⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => extend_commutes p x y,?_⟩,
    fun _ _ _ _ _ _ g => extend_increases p f g⟩,trivial,?_⟩
  · intro x _ y _ z _
    exact associate_by_outer p (fun _ _ i j => extend_inside i j) (extend_commutes p)
      (fun _ k => extend_outer_assoc p h k) x y z
  intro x _
  by_cases i : x ≤ a
  · rw [extend_inside l i,p.unit x i]
  rw [extend_commutes p e x,extend_outer l i]
  exact ite_eq_left le_rfl

theorem dualNeutral {P : Bin L} : Uni e P ↔ Uni (X:=Lᵒᵈ) e P :=
  ⟨fun h => h.flip,fun h => h.flip⟩

def claim_4 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L),
    middle a → Neutral (Low a) e H → (Uni e (extendJoin e a H) ↔ fourRules e a H)

theorem prove_claim_4 : claim_4 := fun _ _ _ _ _ _ _ h => extend_criterion h

def claim_5 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b e : L) (H : Bin L),
    middle b → Neutral (High b) e H →
      (Uni e (extendJoin (L:=Lᵒᵈ) e b H) ↔ fourRules (L:=Lᵒᵈ) e b H)

theorem prove_claim_5 : claim_5 := by
  intro L _ _ b e H _ p
  exact dualNeutral.trans (extend_criterion (L:=Lᵒᵈ) (a:=b) (e:=e) (H:=H) p.flip)

theorem empty_mixed (a x : L) : ¬mixed a a x := fun h =>
  let w := (mixed_iff le_rfl).mp h
  w.2 w.1

theorem inside_endpoint (a : L) (H : Bin L) : fourRules a a H := by
  have f (C : L → Prop) : firstRule a a H C :=
    fun _ _ x _ h => (empty_mixed a x h).elim
  have g (C : L → Prop) : secondRule a a H C := by
    rintro z _ x y (⟨_,i,_⟩|⟨i,_,_⟩)
    · exact (empty_mixed a y i).elim
    exact (empty_mixed a x i).elim
  exact ⟨f _,g _,f _,g _⟩

noncomputable def pureJoin (a : L) (H : Bin L) (x y : L) :=
  if x ≤ a ∧ y ≤ a then H x y else
  if sideways a x ∧ y ≤ a then x else
  if x ≤ a ∧ sideways a y then y else x ⊔ y

theorem pure_eq (a : L) (H : Bin L) : extendJoin a a H = pureJoin a H := by
  funext x y
  simp [extendJoin,pureJoin,both]

def claim_6 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (H : Bin L), middle a →
    Neutral (Low a) a H → (∀ x, ¬mixed a a x) ∧ fourRules a a H ∧
      extendJoin a a H = pureJoin a H ∧ Uni a (pureJoin a H)

theorem prove_claim_6 : claim_6 := by
  intro L _ _ a H _ h
  exact ⟨empty_mixed _,inside_endpoint _ _,pure_eq _ _,by
    rw [← pure_eq]
    exact (extend_criterion h).mpr (inside_endpoint _ _)⟩

def claim_7 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (H : Bin L), middle b →
    Neutral (High b) b H → (∀ x, ¬mixed (L:=Lᵒᵈ) b b x) ∧ fourRules (L:=Lᵒᵈ) b b H ∧
      extendJoin (L:=Lᵒᵈ) b b H = pureJoin (L:=Lᵒᵈ) b H ∧ Uni b (pureJoin (L:=Lᵒᵈ) b H)

theorem prove_claim_7 : claim_7 := by
  intro L _ _ b H m h
  obtain ⟨i,j,k,u⟩ := prove_claim_6 Lᵒᵈ b H ⟨m.2,m.1⟩ h.flip
  exact ⟨i,j,k,u.flip⟩

structure JoinClosure (f : L → L) : Prop where
  ext : ∀ x, x ≤ f x
  join : ∀ x y, f (x ⊔ y) = f x ⊔ f y
  twice : ∀ x, f (f x) = f x

variable {f : L → L}

theorem JoinClosure.increases (c : JoinClosure f) : Monotone f := by
  intro x y h
  exact sup_eq_right.mp ((c.join x y).symm.trans (congrArg f (sup_eq_right.mpr h)))

variable [BoundedOrder L]

theorem no_side_bottom (x : L) : ¬sideways ⊥ x := fun p => p.2 bot_le

theorem no_both_bottom (a x : L) : ¬both ⊥ a x := fun h => no_side_bottom x h.1

theorem mixed_bottom : mixed ⊥ a x ↔ ⊥ < x ∧ x ≤ a := by
  simp [mixed,oneSide,no_side_bottom]

theorem side_bottom : oneSide a ⊥ x ↔ sideways a x :=
  ⟨And.left,fun h => ⟨h,.inr bot_le⟩⟩

theorem conorm_top (p : Neutral (Low a) ⊥ S) (i : x ≤ a) (j : y ≤ a) :
    x ⊔ y ≤ S x y :=
  sup_le ((p.right i).ge.trans (p.inc x i ⊥ bot_le y j bot_le))
    ((p.unit y j).ge.trans (p.toRegular.incL bot_le i j bot_le))

theorem conorm_rules (p : Neutral (Low a) ⊥ S) :
    firstRule ⊥ a S (both ⊥ a) ∧ secondRule ⊥ a S (both ⊥ a) ∧
    secondRule ⊥ a S (oneSide a ⊥) := by
  refine ⟨fun z u => (no_both_bottom a z u).elim,fun z u => (no_both_bottom a z u).elim,?_⟩
  intro z k x y w
  rcases w with ⟨i,j,v⟩|⟨j,v,i⟩
  · have b := (mixed_bottom.mp j).2
    exact ⟨fun h => v.1 ((le_sup_right.trans (conorm_top p i b)).trans h),out_no k.1.1 (p.mul x i y b)⟩
  have b := (mixed_bottom.mp j).2
  exact ⟨fun h => v.1 ((le_sup_left.trans (conorm_top p b i)).trans h),out_no k.1.1 (p.mul x b y i)⟩

def claim_8 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (S : Bin L), middle a →
    Neutral (Low a) ⊥ S →
    (∀ x, ¬both ⊥ a x ∧ ¬oneSide ⊥ a x ∧ (mixed ⊥ a x ↔ ⊥ < x ∧ x ≤ a)) ∧
    firstRule ⊥ a S (both ⊥ a) ∧ secondRule ⊥ a S (both ⊥ a) ∧
    secondRule ⊥ a S (oneSide a ⊥)

theorem prove_claim_8 : claim_8 := by
  intro L _ _ a S _ p
  exact ⟨fun x => ⟨no_both_bottom a x,fun h => no_side_bottom x h.1,mixed_bottom⟩,conorm_rules p⟩

def claim_9 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (T : Bin L), middle b →
    Neutral (High b) ⊤ T →
    (∀ x : L, ¬both (L:=Lᵒᵈ) (⊤ : L) b x ∧ ¬oneSide (L:=Lᵒᵈ) (⊤ : L) b x ∧
      (mixed (L:=Lᵒᵈ) (⊤ : L) b x ↔ (x : L) < ⊤ ∧ b ≤ x)) ∧
    firstRule (L:=Lᵒᵈ) (⊤ : L) b T (both (L:=Lᵒᵈ) (⊤ : L) b) ∧
    secondRule (L:=Lᵒᵈ) (⊤ : L) b T (both (L:=Lᵒᵈ) (⊤ : L) b) ∧
    secondRule (L:=Lᵒᵈ) (⊤ : L) b T (oneSide (L:=Lᵒᵈ) b (⊤ : L))

theorem prove_claim_9 : claim_9 := by
  intro L _ _ b T m p
  exact prove_claim_8 Lᵒᵈ b T ⟨m.2,m.1⟩ p.flip

noncomputable def ordinalUp (a : L) (S : Bin L) (x y : L) :=
  if x ≤ a ∧ y ≤ a then S x y else x ⊔ y

def conormTest (a : L) (S : Bin L) :=
  ∀ z, sideways a z → ∀ x y, ⊥ < x → x ≤ a → compatible x z →
    ⊥ < y → y ≤ a → compatible y z → compatible (S x y) z

theorem bottomJoin (a : L) (S : Bin L) : extendJoin ⊥ a S = ordinalUp a S := by
  funext x y
  simp [extendJoin,no_both_bottom,ordinalUp]

theorem conormCriterion (p : Neutral (Low a) ⊥ S) :
    Uni ⊥ (ordinalUp a S) ↔ conormTest a S := by
  rw [← bottomJoin,extend_criterion p]
  obtain ⟨i,j,k⟩ := conorm_rules p
  constructor
  · rintro ⟨_,_,f,_⟩ z h x y u v w r s t
    exact f z (side_bottom.mpr h) x y (mixed_bottom.mpr ⟨u,v⟩) w (mixed_bottom.mpr ⟨r,s⟩) t
  intro f
  refine ⟨i,j,?_,k⟩
  intro z h x y u v w r
  obtain ⟨c,d⟩ := mixed_bottom.mp u
  obtain ⟨t,b⟩ := mixed_bottom.mp w
  exact f z h.1 x y c d v t b r

def claim_10 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (S : Bin L), middle a →
    Neutral (Low a) ⊥ S → (Uni ⊥ (ordinalUp a S) ↔ conormTest a S)

theorem prove_claim_10 : claim_10 := fun _ _ _ _ _ _ p => conormCriterion p

def claim_11 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (T : Bin L), middle b →
    Neutral (High b) ⊤ T →
    (Uni (⊤ : L) (ordinalUp (L:=Lᵒᵈ) b T) ↔ conormTest (L:=Lᵒᵈ) b T)

theorem prove_claim_11 : claim_11 := by
  intro L _ _ b T _ p
  exact dualNeutral.trans (conormCriterion (L:=Lᵒᵈ) (a:=b) (S:=T) p.flip)

def splitLow (a : L) := ∀ z, sideways a z → ∀ y, ⊥ < y → y ≤ a → sideways z y

theorem splitSuffices (h : splitLow a) (p : Neutral (Low a) ⊥ S) :
    Uni ⊥ (ordinalUp a S) := by
  refine (conormCriterion p).mpr ?_
  intro z k x y u v w _ _ _
  exact ((h z k x u v).1 (w.resolve_right (out_no k.1 v))).elim

noncomputable def ceilingSum (a x y : L) :=
  if x = ⊥ then y else if y = ⊥ then x else a

theorem ceiling_good (a : L) : Neutral (Low a) ⊥ (ceilingSum a) := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,bot_le,fun x _ => by simp [ceilingSum]⟩
  · intro x i y j
    change ceilingSum a x y ≤ a
    unfold ceilingSum
    split
    · exact j
    split
    · exact i
    exact le_rfl
  · intro x _ y _
    by_cases i : x = ⊥ <;> by_cases j : y = ⊥ <;> simp [ceilingSum,i,j]
  · intro x hx y _ z _
    by_cases i : x = ⊥
    · simp [ceilingSum,i]
    by_cases j : y = ⊥
    · simp [ceilingSum,i,j]
    by_cases k : z = ⊥
    · simp [ceilingSum,i,j,k]
      exact Eq.symm
    have w : a ≠ ⊥ := by
      intro h
      exact i (bot_unique (le_trans (show x ≤ a from hx) h.le))
    simp [ceilingSum,i,j,k,w]
  · intro x i y _ z _ l
    by_cases u : x = ⊥
    · simpa [ceilingSum,u] using l
    by_cases k : z = ⊥
    · have b := bot_unique (l.trans k.le)
      simp [ceilingSum,k,b]
    by_cases v : y = ⊥
    · simpa [ceilingSum,u,k,v] using (show x ≤ a from i)
    simp [ceilingSum,u,k,v]

theorem criterion_all (a : L) :
    (∀ S : Bin L, Neutral (Low a) ⊥ S → Uni ⊥ (ordinalUp a S)) ↔ splitLow a := by
  refine ⟨fun f z h x i j => ⟨?_,out_no h.1 j⟩,fun h _ p => splitSuffices h p⟩
  intro k
  have g := (conormCriterion (ceiling_good a)).mp (f _ (ceiling_good a))
  have q := g z h x x i j (.inl k) i j (.inl k)
  rw [ceilingSum,ite_eq_right i.ne',ite_eq_right i.ne'] at q
  exact h.2 (q.resolve_right h.1)

def claim_12 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L), middle b →
    ((∀ T : Bin L, Neutral (High b) ⊤ T → Uni (⊤ : L) (ordinalUp (L:=Lᵒᵈ) b T)) ↔
      splitLow (L:=Lᵒᵈ) b)

theorem prove_claim_12 : claim_12 := by
  intro L _ _ b _
  rw [← criterion_all (L:=Lᵒᵈ) b]
  exact ⟨fun h T t => (h T t.flip).flip,fun h T t => (h T t.flip).flip⟩

def claim_13 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L), middle a →
    ((∀ S : Bin L, Neutral (Low a) ⊥ S → Uni ⊥ (ordinalUp a S)) ↔ splitLow a)

theorem prove_claim_13 : claim_13 := fun _ _ _ a _ => criterion_all a

abbrev Slab := Fin 3 × Fin 2

abbrev boundA : Slab := (2,0)

theorem slab_facts : middle boundA ∧ ¬splitLow boundA := by
  refine ⟨⟨by rw [lt_iff_le_not_ge]; decide,by rw [lt_iff_le_not_ge]; decide⟩,?_⟩
  intro h
  exact (h (1,1) ⟨by decide,by decide⟩ (1,0) (by rw [lt_iff_le_not_ge];decide) (by decide)).1 (by decide)

theorem join_conorm (L : Type) [Lattice L] [BoundedOrder L] :
    Uni ⊥ (fun x y : L => x ⊔ y) :=
  ⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => sup_comm x y,fun x _ y _ z _ => sup_assoc x y z⟩,
    fun _ _ _ _ _ _ h => sup_le_sup le_rfl h⟩,trivial,fun x _ => bot_sup_eq x⟩

theorem local_join (a : L) : Neutral (Low a) ⊥ (fun x y => x ⊔ y) :=
  (show Neutral univ ⊥ (fun x y : L => x ⊔ y) from join_conorm _).restrict
    (subset_univ _) bot_le (fun _ i _ j => sup_le i j)

omit [BoundedOrder L] in
theorem same_join (a : L) : ordinalUp a (fun x y => x ⊔ y) = fun x y => x ⊔ y := by
  funext x y
  simp [ordinalUp]

def claim_14 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (T : Bin L), middle b →
    Neutral (High b) ⊤ T →
    (Uni (⊤ : L) (ordinalUp (L:=Lᵒᵈ) b T) ↔ splitLow (L:=Lᵒᵈ) b)

theorem refute_claim_14 : ¬claim_14 := by
  intro h
  have t := h Slabᵒᵈ boundA _ ⟨slab_facts.1.2,slab_facts.1.1⟩ (local_join boundA).flip
  have w : Uni (⊥ : Slab) (ordinalUp boundA (fun x y => x ⊔ y)) := by
    rw [same_join];exact join_conorm _
  exact slab_facts.2 (t.mp w.flip)

def claim_15 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (S : Bin L), middle a →
    Neutral (Low a) ⊥ S → (Uni ⊥ (ordinalUp a S) ↔ splitLow a)

theorem refute_claim_15 : ¬claim_15 := by
  intro h
  exact slab_facts.2 ((h Slab _ _ slab_facts.1 (local_join _)).mp
    (by rw [same_join];exact join_conorm _))

theorem slab_jump : ¬ Uni ⊥ (ordinalUp boundA (ceilingSum boundA)) := by
  intro h
  have q := (conormCriterion (ceiling_good boundA)).mp h
  have n := q (1,1) ⟨by decide,by decide⟩ (1,0) (1,0)
    (by rw [lt_iff_le_not_ge]; decide) (by decide) (.inl (by decide))
    (by rw [lt_iff_le_not_ge]; decide) (by decide) (.inl (by decide))
  have i : ((1,0) : Slab) ≠ ⊥ := by decide
  rw [ceilingSum,ite_eq_right i,ite_eq_right i] at n
  exact (by decide : ¬boundA ≤ (1,1)) (n.resolve_right (by decide))

def claim_16 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (S : Bin L),
    middle a → Neutral (Low a) ⊥ S → fourRules ⊥ a S

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  apply slab_jump
  rw [← bottomJoin]
  exact (extend_criterion (ceiling_good boundA)).mpr (h _ _ _ slab_facts.1 (ceiling_good _))

def claim_17 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (a : L) (S W : Bin L),
    middle a ∧ ¬splitLow a ∧ Neutral (Low a) ⊥ S ∧ Neutral (Low a) ⊥ W ∧
    conormTest a S ∧ ¬conormTest a W

theorem prove_claim_17 : claim_17 := by
  refine ⟨Slab,inferInstance,inferInstance,boundA,_,_,slab_facts.1,slab_facts.2,
    local_join boundA,ceiling_good boundA,?_,fun h => slab_jump ((conormCriterion (ceiling_good _)).mpr h)⟩
  apply (conormCriterion (local_join _)).mp
  rw [same_join]
  exact join_conorm _

def claim_18 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (b : L) (T V : Bin L),
    middle b ∧ ¬splitLow (L:=Lᵒᵈ) b ∧ Neutral (High b) ⊤ T ∧ Neutral (High b) ⊤ V ∧
    conormTest (L:=Lᵒᵈ) b T ∧ ¬conormTest (L:=Lᵒᵈ) b V

theorem prove_claim_18 : claim_18 := by
  obtain ⟨L,_,_,a,S,W,i,j,k,l,p,q⟩ := prove_claim_17
  exact ⟨Lᵒᵈ,inferInstance,inferInstance,a,S,W,⟨i.2,i.1⟩,j,k.flip,l.flip,p,q⟩

def diagonal (A : Set X) (P : Bin X) := ∀ x ∈ A, P x x = x

def prefersHigh (A : Set L) (e : L) (H : Bin L) :=
  ∀ x ∈ A, ∀ y ∈ A, x < e → e < y → H x y = y

omit [BoundedOrder L] in
theorem extension_idem (a e : L) (H : Bin L) :
    diagonal univ (extendJoin e a H) ↔ diagonal (Low a) H := by
  constructor
  · intro h x i
    exact (extend_inside i i).symm.trans (h x trivial)
  intro h x _
  by_cases i : x ≤ a
  · exact (extend_inside i i).trans (h x i)
  unfold extendJoin
  simp [i]

omit [BoundedOrder L] in
theorem extension_prefer (p : Neutral (Low a) e H) :
    prefersHigh univ e (extendJoin e a H) ↔ prefersHigh (Low a) e H := by
  constructor
  · intro h x i y j v w
    exact (extend_inside i j).symm.trans (h x trivial y trivial v w)
  intro h x _ y _ i j
  have l : e ≤ a := p.mem
  by_cases k : y ≤ a
  · exact (extend_inside (i.le.trans l) k).trans (h x (i.le.trans l) y k i j)
  rw [extend_commutes p,extend_outer l k]
  exact ite_eq_left i.le

theorem extension_edge (m : middle a) (p : Neutral (Low a) e H) :
    extendJoin e a H ⊥ ⊤ = ⊤ := by
  rw [extend_commutes p,extend_outer p.mem m.2.not_ge]
  exact ite_eq_left bot_le

theorem extension_full (e : L) (H : Bin L) : extendJoin e ⊤ H = H := by
  funext x y
  exact extend_inside le_top le_top

def claim_19 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L),
    Neutral (Low a) e H →
    (middle a → extendJoin e a H ⊥ ⊤ = ⊤) ∧ (a = ⊤ → extendJoin e a H = H) ∧
    (diagonal univ (extendJoin e a H) ↔ diagonal (Low a) H) ∧
    (prefersHigh univ e (extendJoin e a H) ↔ prefersHigh (Low a) e H)

theorem prove_claim_19 : claim_19 := by
  intro L _ _ a e H p
  exact ⟨fun m => extension_edge m p,by rintro rfl;exact extension_full _ _,
    extension_idem _ _ _,extension_prefer p⟩

def prefersLow (A : Set L) (e : L) (H : Bin L) :=
  ∀ x ∈ A, ∀ y ∈ A, e < x → y < e → H x y = y

def claim_20 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b e : L) (H : Bin L),
    Neutral (High b) e H →
    let V : Bin L := extendJoin (L:=Lᵒᵈ) e b H
    (middle b → V ⊥ ⊤ = ⊥) ∧ (b = ⊥ → V = H) ∧
    (diagonal univ V ↔ diagonal (High b) H) ∧
    (prefersLow univ e V ↔ prefersLow (High b) e H)

theorem prove_claim_20 : claim_20 := by
  intro L _ _ b e H p V
  obtain ⟨i,j,k,l⟩ := prove_claim_19 Lᵒᵈ b e H p.flip
  refine ⟨fun m => ?_,j,k,l⟩
  exact (extend_commutes (L:=Lᵒᵈ) (a:=b) p.flip _ _).trans (i ⟨m.2,m.1⟩)

def claim_21 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L),
    middle a → Neutral (Low a) e H → fourRules e a H → ¬prefersHigh (Low a) e H →
      Uni e (extendJoin e a H) ∧ ¬prefersHigh univ e (extendJoin e a H)

theorem prove_claim_21 : claim_21 := by
  intro L _ _ a e H _ p f n
  exact ⟨(extend_criterion p).mpr f,fun t => n ((extension_prefer p).mp t)⟩

def lowBlock (e a : L) (H : Bin L) :=
  ∀ x, x ≤ a → ∀ y, y ≤ a → (H x y ≤ e ↔ x ≤ e ∧ y ≤ e)

def separated (e a : L) :=
  ∀ x, both e a x → ∀ y, oneSide e a y → sideways x y

def hasRoom (e a : L) :=
  ∃ z, both e a z ∨ oneSide a e z ∨ (a < z ∧ z < ⊤)

def stays (e a : L) (f : L → L) :=
  ∀ x, both e a x → ∀ y, both e a y → both e a (f x ⊔ f y)

def escapes (e a : L) (f : L → L) :=
  ∀ x, both e a x → ∀ y, both e a y → a < f x ⊔ f y

def belowTop (e a : L) (f : L → L) :=
  ∀ x, both e a x → ∀ y, both e a y → f x ⊔ f y < ⊤

noncomputable def rim (e a : L) (f : L → L) (x y : L) : L :=
  if both e a x ∧ both e a y then f x ⊔ f y else ⊤

noncomputable def extendClosed (e a : L) (f : L → L) (H : Bin L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then H x y
  else if ¬x ≤ a ∧ y ≤ e then x
  else if x ≤ e ∧ ¬y ≤ a then y
  else rim e a f x y

theorem rim_left (c : JoinClosure f) (e a x y : L) : x ≤ rim e a f x y := by
  unfold rim
  split
  · exact (c.ext x).trans le_sup_left
  exact le_top

theorem rim_out (c : JoinClosure f) (h : ¬x ≤ a) (e y : L) : ¬rim e a f x y ≤ a :=
  fun l => h ((rim_left c e a x y).trans l)

theorem rim_symm (e a : L) (f : L → L) (x y : L) : rim e a f x y = rim e a f y x := by
  simp only [rim,and_comm,sup_comm (f x)]

theorem rim_off (i : ¬both e a x) : rim e a f x y = ⊤ :=
  ite_eq_right (fun t => i t.1)

theorem top_off : ¬both e a ⊤ := fun t => t.2.2 le_top

theorem rim_fixed (e a : L) (f : L → L) (x y : L) :
    both e a (rim e a f x y) → both e a x ∧ both e a y := by
  by_cases t : both e a x ∧ both e a y
  · exact fun _ => t
  simp [rim,t,top_off]

theorem rim_triple (c : JoinClosure f) (h : stays e a f ∨ escapes e a f) (x y z : L) :
    rim e a f (rim e a f x y) z =
      if stays e a f ∧ both e a x ∧ both e a y ∧ both e a z
      then f x ⊔ f y ⊔ f z else ⊤ := by
  by_cases t : both e a x ∧ both e a y
  · rw [show rim e a f x y = f x ⊔ f y from ite_eq_left t]
    by_cases s : stays e a f
    · simp [rim,s,t.1,t.2,s x t.1 y t.2,c.join,c.twice]
    have b := h.resolve_left s x t.1 y t.2
    have n : ¬both e a (f x ⊔ f y) := fun g => g.2.2 b.le
    simp [rim,n,s]
  have n : ¬both e a (rim e a f x y) := fun u => t (rim_fixed e a f x y u)
  rw [rim_off n, ite_eq_right (fun v => t ⟨v.2.1,v.2.2.1⟩)]

theorem rim_assoc (c : JoinClosure f) (h : stays e a f ∨ escapes e a f) (x y z : L) :
    rim e a f (rim e a f x y) z = rim e a f x (rim e a f y z) := by
  rw [rim_symm e a f x (rim e a f y z),rim_triple c h,rim_triple c h]
  simp only [and_assoc,and_left_comm,and_comm,sup_left_comm,sup_comm]

theorem closed_inner (i : x ≤ a) (j : y ≤ a) : extendClosed e a f H x y = H x y :=
  ite_eq_left ⟨i,j⟩

theorem closed_symm (p : Neutral (Low a) e H) (x y : L) :
    extendClosed e a f H x y = extendClosed e a f H y x := by
  by_cases i : x ≤ a
  · by_cases j : y ≤ a
    · rw [closed_inner i j,closed_inner j i,p.comm x i y j]
    simp [extendClosed,i,j,rim_symm e a f y x]
  by_cases j : y ≤ a
  · simp [extendClosed,i,j,rim_symm e a f y x]
  have l : e ≤ a := p.mem
  simp [extendClosed,i,j,out_no i l,out_no j l,rim_symm e a f y x]

theorem closed_outer (l : e ≤ a) (k : ¬z ≤ a) (x : L) :
    extendClosed e a f H z x = if x ≤ e then z else rim e a f z x := by
  simp [extendClosed,k,out_no k l]

theorem closed_mix (l : e ≤ a) (k : ¬z ≤ a) (i : x ≤ a) :
    extendClosed e a f H z x = if x ≤ e then z else ⊤ := by
  rw [closed_outer l k]
  have no : ¬both e a x := fun h => h.2.1 i
  simp [rim,no]

theorem closed_far (l : e ≤ a) (k : ¬z ≤ a) (i : ¬x ≤ a) :
    extendClosed e a f H z x = rim e a f z x := by
  rw [closed_outer l k,ite_eq_right (out_no i l)]

theorem closed_top_mix (l : e ≤ a) (m : a < ⊤) (x : L) :
    extendClosed e a f H ⊤ x = ⊤ := by
  rw [closed_outer l m.not_ge,rim_off top_off,ite_self]

theorem closed_out_assoc (p : Neutral (Low a) e H) (m : a < ⊤) (b₀ : lowBlock e a H)
    (c : JoinClosure f) (h : stays e a f ∨ escapes e a f) (k : ¬z ≤ a) (x y : L) :
    extendClosed e a f H (extendClosed e a f H z x) y =
      extendClosed e a f H z (extendClosed e a f H x y) := by
  have l : e ≤ a := p.mem
  by_cases i : x ≤ a
  · rw [closed_mix l k i]
    by_cases j : y ≤ a
    · rw [closed_inner i j,closed_mix l k (p.mul x i y j),b₀ x i y j]
      by_cases u : x ≤ e
      · simp [u,closed_mix l k j]
      simp [u,closed_top_mix l m]
    rw [closed_symm p x y,closed_mix l j i]
    by_cases u : x ≤ e
    · simp [u]
    rw [ite_eq_right u,ite_eq_right u,closed_top_mix l m,closed_symm p z ⊤,closed_top_mix l m]
  rw [closed_far l k i]
  by_cases j : y ≤ a
  · rw [closed_mix l (rim_out c k e x) j,closed_mix l i j]
    by_cases u : y ≤ e
    · rw [ite_eq_left u,ite_eq_left u,closed_far l k i]
    rw [ite_eq_right u,ite_eq_right u,closed_symm p z ⊤,closed_top_mix l m]
  rw [closed_far l (rim_out c k e x) j,closed_far l i j,
    closed_far l k (rim_out c i e y),rim_assoc c h]

theorem closed_inc (p : Neutral (Low a) e H) (c : JoinClosure f)
    (d : separated e a) (h : y ≤ z) :
    extendClosed e a f H x y ≤ extendClosed e a f H x z := by
  have l : e ≤ a := p.mem
  by_cases i : x ≤ a
  · by_cases k : z ≤ a
    · rw [closed_inner i (h.trans k),closed_inner i k]
      exact p.inc x i y (h.trans k) z k h
    rw [closed_symm p x z,closed_mix l k i]
    by_cases u : x ≤ e
    · rw [ite_eq_left u]
      by_cases j : y ≤ a
      · rw [closed_inner i j]
        exact (low_helper p u j).trans h
      rw [closed_symm p x y,closed_mix l j i,ite_eq_left u]
      exact h
    rw [ite_eq_right u]
    exact le_top
  rw [closed_outer l i,closed_outer l i]
  by_cases u : y ≤ e
  · rw [ite_eq_left u]
    split
    · exact le_rfl
    exact rim_left c e a x z
  rw [ite_eq_right u,ite_eq_right (fun g => u (h.trans g))]
  by_cases t : both e a x ∧ both e a z
  · have n : ¬ e ≤ y := fun g => t.2.1.2 (g.trans h)
    have j : ¬ y ≤ a := fun g => (d z t.2 y ⟨⟨u,n⟩,.inl g⟩).1 h
    have v : both e a y := ⟨⟨u,n⟩,j,fun g => n (l.trans g)⟩
    rw [rim,ite_eq_left ⟨t.1,v⟩,rim,ite_eq_left t]
    exact sup_le_sup_left (c.increases h) _
  rw [show rim e a f x z = ⊤ from ite_eq_right t]
  exact le_top

theorem closed_suffices (p : Neutral (Low a) e H) (m : a < ⊤) (b₀ : lowBlock e a H)
    (c : JoinClosure f) (h : stays e a f ∨ escapes e a f) (d : separated e a) :
    Uni e (extendClosed e a f H) := by
  have l : e ≤ a := p.mem
  refine ⟨⟨⟨fun _ _ _ _ => trivial,fun x _ y _ => closed_symm p x y,?_⟩,
    fun _ _ _ _ _ _ g => closed_inc p c d g⟩,trivial,?_⟩
  · intro x _ y _ z _
    exact associate_by_outer p (fun _ _ i j => closed_inner i j) (closed_symm p)
      (fun _ k => closed_out_assoc p m b₀ c h k) x y z
  intro x _
  by_cases i : x ≤ a
  · rw [closed_inner l i,p.unit x i]
  rw [closed_symm p e x,closed_mix l i l,ite_eq_left le_rfl]

theorem room_iff (e a : L) : hasRoom e a ↔ ∃ z, ¬z ≤ a ∧ z < ⊤ := by
  constructor
  · rintro ⟨z,h|h|h⟩
    · exact ⟨z,h.2.1,lt_top_iff_ne_top.mpr (fun g => h.2.2 (g ▸ le_top))⟩
    · exact ⟨z,h.1.1,lt_top_iff_ne_top.mpr (fun g => h.1.2 (g ▸ le_top))⟩
    exact ⟨z,h.1.not_ge,h.2⟩
  rintro ⟨z,h,j⟩
  by_cases u : a ≤ z
  · exact ⟨z,.inr (.inr ⟨lt_iff_le_not_ge.mpr ⟨u,h⟩,j⟩)⟩
  exact ⟨z,(side_or_one ⟨h,u⟩).imp id Or.inl⟩

theorem closed_needed_block (p : Neutral (Low a) e H) (v : hasRoom e a)
    (r : Uni e (extendClosed e a f H)) : lowBlock e a H := by
  have u : Neutral univ e (extendClosed e a f H) := r
  have l : e ≤ a := p.mem
  obtain ⟨z,k,j⟩ := (room_iff e a).mp v
  have m : a < ⊤ := lt_top_iff_ne_top.mpr (fun w => k (w ▸ le_top))
  have one : ∀ x, x ≤ a → ∀ y, y ≤ a → H x y ≤ e → x ≤ e := by
    intro x i y o h
    by_contra n
    have eq := u.assoc z trivial x trivial y trivial
    rw [closed_mix l k i,ite_eq_right n,closed_top_mix l m,closed_inner i o,
      closed_mix l k (p.mul x i y o),ite_eq_left h] at eq
    exact j.ne eq.symm
  intro x i y o
  constructor
  · intro h
    exact ⟨one x i y o h,one y o x i ((p.comm y o x i).le.trans h)⟩
  rintro ⟨h,t⟩
  exact (low_helper p h o).trans t

theorem closed_needed_sep (p : Neutral (Low a) e H) (w : belowTop e a f)
    (r : Uni e (extendClosed e a f H)) : separated e a := by
  have u : Neutral univ e (extendClosed e a f H) := r
  have l : e ≤ a := p.mem
  intro z k x i
  have j : x ≤ a := i.2.resolve_right (fun t => i.1.2 (l.trans t))
  refine ⟨fun h => ?_,out_no k.2.1 j⟩
  have h' := u.inc z trivial x trivial z trivial h
  rw [closed_mix l k.2.1 j,ite_eq_right i.1.1,closed_far l k.2.1 k.2.1,
    rim,ite_eq_left ⟨k,k⟩] at h'
  exact (w z k z k).not_ge h'

theorem stays_small (h : stays e a f) : belowTop e a f := by
  intro x i y j
  exact lt_top_iff_ne_top.mpr fun g => (h x i y j).2.2 (g ▸ le_top)

def closedTheorem (e a : L) (f : L → L) (H : Bin L) : Prop :=
  let D := separated e a
  let B := lowBlock e a H
  let U := Uni e (extendClosed e a f H)
  (stays e a f → (B → (U ↔ D)) ∧ (hasRoom e a → (U ↔ B ∧ D))) ∧
    (escapes e a f → (D → B → U) ∧ (belowTop e a f → hasRoom e a → (U ↔ D ∧ B)))

theorem closing_theorem (m : middle a) (p : Neutral (Low a) e H) (c : JoinClosure f) :
    closedTheorem e a f H := by
  constructor
  · intro h
    have d := closed_needed_sep p (stays_small h)
    exact ⟨fun b₀ => ⟨d,closed_suffices p m.2 b₀ c (.inl h)⟩,
      fun t => ⟨fun u => ⟨closed_needed_block p t u,d u⟩,
        fun s => closed_suffices p m.2 s.1 c (.inl h) s.2⟩⟩
  intro h
  exact ⟨fun d b₀ => closed_suffices p m.2 b₀ c (.inr h) d,
    fun v t => ⟨fun u => ⟨closed_needed_sep p v u,closed_needed_block p t u⟩,
      fun s => closed_suffices p m.2 s.2 c (.inr h) s.1⟩⟩

def claim_22 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L) (f : L → L),
    middle a → Neutral (Low a) e H → JoinClosure f → closedTheorem e a f H

theorem prove_claim_22 : claim_22 := fun _ _ _ _ _ _ _ => closing_theorem

def claim_23 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b e : L) (H : Bin L) (g : L → L),
    middle b → Neutral (High b) e H →
    JoinClosure (L:=Lᵒᵈ) g → closedTheorem (L:=Lᵒᵈ) e b g H

theorem prove_claim_23 : claim_23 := by
  intro L _ _ b e H g m p c
  exact closing_theorem (L:=Lᵒᵈ) (a:=b) ⟨m.2,m.1⟩ p.flip c

omit [BoundedOrder L] in
theorem idClosure (L : Type) [Lattice L] : JoinClosure (@id L) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => rfl⟩

def claim_24 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L),
    middle a → Neutral (Low a) e H → closedTheorem e a id H

theorem prove_claim_24 : claim_24 := by
  intro L _ _ a e H m p
  exact closing_theorem m p (idClosure _)

def claim_25 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b e : L) (H : Bin L),
    middle b → Neutral (High b) e H → closedTheorem (L:=Lᵒᵈ) e b id H

theorem prove_claim_25 : claim_25 := by
  intro L _ _ b e H m p
  exact prove_claim_23 L b e H id m p (idClosure _)

def raiseTo (a x : L) := x ⊔ a

omit [BoundedOrder L] in
theorem raise_pair (a x y : L) : raiseTo a x ⊔ raiseTo a y = x ⊔ y ⊔ a := by
  unfold raiseTo
  rw [sup_sup_sup_comm,sup_idem]

omit [BoundedOrder L] in
theorem raisedClosure (a : L) : JoinClosure (raiseTo a) :=
  ⟨fun _ => le_sup_left,fun x y => (raise_pair a x y).symm,by simp [raiseTo]⟩

omit [BoundedOrder L] in
theorem raised_escapes (a e : L) : escapes e a (raiseTo a) := by
  intro x i y _
  rw [raise_pair]
  exact lt_iff_le_not_ge.mpr ⟨le_sup_right,fun h => i.2.1 (le_sup_left.trans (le_sup_left.trans h))⟩

noncomputable def raisedExtension (e a : L) (H : Bin L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then H x y
  else if ¬x ≤ a ∧ y ≤ e then x
  else if x ≤ e ∧ ¬y ≤ a then y
  else if both e a x ∧ both e a y then x ⊔ y ⊔ a else ⊤

theorem raised_eq (e a : L) (H : Bin L) :
    raisedExtension e a H = extendClosed e a (raiseTo a) H := by
  funext x y
  simp only [raisedExtension,extendClosed,rim,raise_pair]

def raisedStatement (e a : L) (H : Bin L) :=
  let U := Uni e (raisedExtension e a H)
  (separated e a → lowBlock e a H → U) ∧
    (hasRoom e a → (∀ x, both e a x → ∀ y, both e a y → x ⊔ y ⊔ a < ⊤) →
      (U ↔ separated e a ∧ lowBlock e a H))

def claim_26 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L),
    middle a → Neutral (Low a) e H → raisedStatement e a H

theorem prove_claim_26 : claim_26 := by
  intro L _ _ a e H m p
  have v := (closing_theorem m p (raisedClosure a)).2 (raised_escapes a e)
  unfold raisedStatement
  rw [raised_eq]
  exact ⟨v.1,fun t h => v.2 (fun x i y j => by rw [raise_pair];exact h x i y j) t⟩

def claim_27 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b e : L) (H : Bin L),
    middle b → Neutral (High b) e H → raisedStatement (L:=Lᵒᵈ) e b H

theorem prove_claim_27 : claim_27 := by
  intro L _ _ b e H m p
  exact prove_claim_26 Lᵒᵈ b e H ⟨m.2,m.1⟩ p.flip

omit [BoundedOrder L] in
theorem beyond_iff : sideways a x ∨ a < x ↔ ¬x ≤ a := by
  constructor
  · rintro (h|h)
    · exact h.1
    exact h.not_ge
  intro h
  by_cases i : a ≤ x
  · exact .inr (lt_iff_le_not_ge.mpr ⟨i,h⟩)
  exact .inl ⟨h,i⟩

noncomputable def zeroExtension (a : L) (S : Bin L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then S x y
  else if (sideways a x ∨ a < x) ∧ y = ⊥ then x
  else if x = ⊥ ∧ (sideways a y ∨ a < y) then y
  else ⊤

theorem bottom_closure (a : L) (f : L → L) (S : Bin L) :
    extendClosed ⊥ a f S = zeroExtension a S := by
  funext x y
  simp [extendClosed,zeroExtension,beyond_iff,rim,no_both_bottom]

def zeroConclusion (a : L) (S : Bin L) (f : L → L) :=
  (∀ x, (oneSide a ⊥ x ↔ sideways a x) ∧ ¬both ⊥ a x ∧ ¬oneSide ⊥ a x ∧ ¬x < ⊥) ∧
  (stays ⊥ a f ∧ escapes ⊥ a f) ∧ lowBlock ⊥ a S ∧ separated ⊥ a ∧
    extendClosed ⊥ a f S = zeroExtension a S ∧ Uni ⊥ (zeroExtension a S)

def claim_28 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (S : Bin L) (f : L → L),
    middle a → Neutral (Low a) ⊥ S → JoinClosure f → zeroConclusion a S f

theorem prove_claim_28 : claim_28 := by
  intro L _ _ a S f m p c
  have u : stays ⊥ a f := fun x i => (no_both_bottom a x i).elim
  have d : separated ⊥ a := fun x i => (no_both_bottom a x i).elim
  have b : lowBlock ⊥ a S := by
    intro x i y j
    have t := conorm_top p i j
    exact ⟨fun h => sup_le_iff.mp (t.trans h),
      fun z => (low_helper p z.1 j).trans z.2⟩
  refine ⟨fun x => ⟨side_bottom,no_both_bottom _ _,fun h => no_side_bottom x h.1,not_lt_bot⟩,
    ⟨u,fun x i => (no_both_bottom a x i).elim⟩,b,d,bottom_closure a f S,?_⟩
  rw [← bottom_closure a f S]
  exact closed_suffices p m.2 b c (.inl u) d

def claim_29 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (T : Bin L) (g : L → L),
    middle b → Neutral (High b) ⊤ T →
    JoinClosure (L:=Lᵒᵈ) g → zeroConclusion (L:=Lᵒᵈ) b T g

theorem prove_claim_29 : claim_29 := by
  intro L _ _ b T g m p c
  exact prove_claim_28 Lᵒᵈ b T g ⟨m.2,m.1⟩ p.flip c

noncomputable def atCut (a : L) (f : L → L) (H : Bin L) (x y : L) : L :=
  if x ≤ a ∧ y ≤ a then H x y
  else if (sideways a x ∨ a < x) ∧ y ≤ a then x
  else if x ≤ a ∧ (sideways a y ∨ a < y) then y
  else if sideways a x ∧ sideways a y then f x ⊔ f y else ⊤

theorem atCut_eq (a : L) (f : L → L) (H : Bin L) :
    extendClosed a a f H = atCut a f H := by
  funext x y
  simp only [extendClosed,atCut,rim,beyond_iff,both,and_self]

omit [BoundedOrder L] in
theorem cutBlock (p : Neutral (Low a) a H) : lowBlock a a H := by
  intro x i y j
  exact ⟨fun _ => ⟨i,j⟩,fun _ => p.mul x i y j⟩

omit [BoundedOrder L] in
theorem cutSeparated (a : L) : separated a a := by
  intro x _ y h
  exact (empty_mixed a y (.inl h)).elim

def atConclusion (a : L) (H : Bin L) (f : L → L) :=
  (∀ x, (both a a x ↔ sideways a x) ∧ ¬mixed a a x) ∧
  lowBlock a a H ∧ separated a a ∧ extendClosed a a f H = atCut a f H ∧
    (stays a a f ∨ escapes a a f → Uni a (atCut a f H))

def claim_30 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (T : Bin L) (f : L → L),
    middle a → Neutral (Low a) a T → JoinClosure f → atConclusion a T f

theorem prove_claim_30 : claim_30 := by
  intro L _ _ a T f m p c
  refine ⟨fun x => ⟨⟨fun h => h.1,fun h => ⟨h,h⟩⟩,empty_mixed a x⟩,cutBlock p,cutSeparated a,atCut_eq a f T,?_⟩
  intro h
  rw [← atCut_eq]
  exact closed_suffices p m.2 (cutBlock p) c h (cutSeparated a)

def claim_31 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (T : Bin L),
    middle a → Neutral (Low a) a T → atConclusion a T id

theorem prove_claim_31 : claim_31 := fun L _ _ a T m p => prove_claim_30 L a T id m p (idClosure L)

def claim_32 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (T : Bin L),
    middle a → Neutral (Low a) a T →
      (∀ x y, raisedExtension a a T x y =
        if x ≤ a ∧ y ≤ a then T x y
        else if ¬x ≤ a ∧ y ≤ a then x
        else if x ≤ a ∧ ¬y ≤ a then y
        else if sideways a x ∧ sideways a y then x ⊔ y ⊔ a else ⊤) ∧
      Uni a (raisedExtension a a T)

theorem prove_claim_32 : claim_32 := by
  intro L _ _ a T m p
  refine ⟨fun x y => ?_,(prove_claim_26 L a a T m p).1 (cutSeparated a) (cutBlock p)⟩
  simp only [raisedExtension,both,and_self]

def claim_33 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (S : Bin L),
    middle b → Neutral (High b) b S →
      let V := raisedExtension (L:=Lᵒᵈ) b b S
      (∀ x y : L, V x y =
        if b ≤ x ∧ b ≤ y then S x y
        else if ¬b ≤ x ∧ b ≤ y then x
        else if b ≤ x ∧ ¬b ≤ y then y
        else if sideways b x ∧ sideways b y then x ⊓ y ⊓ b else ⊥) ∧
      Uni b V

theorem prove_claim_33 : claim_33 := by
  intro L _ _ b S m p V
  have h := prove_claim_32 Lᵒᵈ b S ⟨m.2,m.1⟩ p.flip
  refine ⟨fun x y => ?_,h.2.flip⟩
  have d (z : L) : sideways (L:=Lᵒᵈ) b z ↔ sideways b z := and_comm
  dsimp [V]
  rw [h.1 x y,d x,d y]
  rfl

noncomputable def printedHigh (b : L) (g : L → L) (S : Bin L) (x y : L) : L :=
  if b ≤ x ∧ b ≤ y then S x y
  else if (sideways b x ∧ b ≤ y) ∨ (b ≤ x ∧ y < b) then x
  else if (b ≤ x ∧ sideways b y) ∨ (x < b ∧ b ≤ y) then y
  else if sideways b x ∧ sideways b y then g x ⊓ g y else ⊥

theorem inner_outside (g : L → L) (H : Bin L) (h : ¬y ≤ a) :
    extendClosed a a g H a y = y := by
  simp [extendClosed,h]

theorem print_fails (m : middle b) (g : L → L) (S : Bin L) :
    ¬Uni b (printedHigh b g S) ∧
    extendClosed (L:=Lᵒᵈ) b b g S ≠ printedHigh b g S := by
  have n : ¬b ≤ ⊥ := m.1.not_ge
  have bad : printedHigh b g S b ⊥ = b := by simp [printedHigh,n,m.1]
  have good : extendClosed (L:=Lᵒᵈ) b b g S b (⊥ : L) = (⊥ : L) :=
    inner_outside (L:=Lᵒᵈ) (a:=b) (y:=(⊥ : L)) g S n
  constructor
  · intro h
    exact m.1.ne (h.unit ⊥ trivial |>.symm.trans bad)
  intro h
  rw [h] at good
  exact m.1.ne (good.symm.trans bad)

omit [BoundedOrder L] in
theorem upper_sup (b : L) : Neutral (High b) b (fun x y => x ⊔ y) := by
  exact ⟨⟨⟨fun _ i _ _ => le_trans i le_sup_left,fun _ _ _ _ => sup_comm _ _,
    fun _ _ _ _ _ _ => sup_assoc _ _ _⟩,fun _ _ _ _ _ _ h => sup_le_sup_left h _⟩,
    le_rfl,fun _ h => sup_eq_right.mpr h⟩

theorem chain_stays :
    stays (L:=(Fin 3)ᵒᵈ) (1 : Fin 3) (1 : Fin 3) id := by
  intro x h
  exact ((le_total (1 : Fin 3) (show Fin 3 from x)).elim h.1.1 h.1.2).elim

def claim_34 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (S : Bin L) (g : L → L),
    middle b → Neutral (High b) b S → JoinClosure (L:=Lᵒᵈ) g →
    (stays (L:=Lᵒᵈ) b b g ∨ escapes (L:=Lᵒᵈ) b b g) →
    extendClosed (L:=Lᵒᵈ) b b g S = printedHigh b g S ∧ Uni b (printedHigh b g S)

theorem refute_claim_34 : ¬claim_34 := by
  intro h
  have m : middle (1 : Fin 3) := by unfold middle; decide
  exact (print_fails m id _).1 (h (Fin 3) 1 _ id m (upper_sup _) (idClosure _) (.inl chain_stays)).2

def claim_35 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (S : Bin L),
    middle b → Neutral (High b) b S →
    (stays (L:=Lᵒᵈ) b b id ∨ escapes (L:=Lᵒᵈ) b b id) →
    extendClosed (L:=Lᵒᵈ) b b id S = printedHigh b id S ∧ Uni b (printedHigh b id S)

theorem refute_claim_35 : ¬claim_35 := by
  intro h
  have m : middle (1 : Fin 3) := by unfold middle; decide
  exact (print_fails m id _).1 (h (Fin 3) 1 _ m (upper_sup _) (.inl chain_stays)).2

def claim_36 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (S : Bin L) (g : L → L),
    middle b → Neutral (High b) b S → JoinClosure (L:=Lᵒᵈ) g →
      atConclusion (L:=Lᵒᵈ) b S g ∧ atConclusion (L:=Lᵒᵈ) b S id

theorem prove_claim_36 : claim_36 := by
  intro L _ _ b S g m p c
  exact ⟨prove_claim_30 Lᵒᵈ b S g ⟨m.2,m.1⟩ p.flip c,prove_claim_31 Lᵒᵈ b S ⟨m.2,m.1⟩ p.flip⟩

theorem closed_edge (p : Neutral (Low a) e H) (m : middle a) :
    extendClosed e a f H ⊥ ⊤ = ⊤ := by
  rw [closed_symm p,closed_top_mix p.mem m.2]

theorem closed_prefer (p : Neutral (Low a) e H) :
    prefersHigh univ e (extendClosed e a f H) ↔ prefersHigh (Low a) e H := by
  constructor
  · intro h x i y j v w
    exact (closed_inner i j).symm.trans (h x trivial y trivial v w)
  intro h x _ y _ i j
  have l : e ≤ a := p.mem
  by_cases k : y ≤ a
  · exact (closed_inner (i.le.trans l) k).trans (h x (i.le.trans l) y k i j)
  rw [closed_symm p x y,closed_mix l k (i.le.trans l),ite_eq_left i.le]

theorem closed_strict (p : Neutral (Low a) e H) (i : a < x) :
    extendClosed e a f H x x = ⊤ := by
  have l : e ≤ a := p.mem
  rw [closed_far l i.not_ge i.not_ge]
  exact rim_off (fun t => t.2.2 i.le)

def claim_37 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a e : L) (H : Bin L) (f : L → L),
    Neutral (Low a) e H → JoinClosure f →
    let V := extendClosed e a f H
    (middle a → V ⊥ ⊤ = ⊤) ∧ (a = ⊤ → V = H) ∧
    ((∃ x, a < x ∧ x < ⊤) → (∃ x, a < x ∧ x < ⊤ ∧ V x x = ⊤ ∧ V x x ≠ x) ∧
      ¬diagonal univ V) ∧ (prefersHigh univ e V ↔ prefersHigh (Low a) e H)

theorem prove_claim_37 : claim_37 := by
  intro L _ _ a e H f p _ V
  refine ⟨closed_edge p,?_,?_,closed_prefer p⟩
  · rintro rfl
    funext x y
    exact closed_inner le_top le_top
  rintro ⟨x,h,j⟩
  have t : V x x = ⊤ := closed_strict p h
  have ne : V x x ≠ x := fun u => j.ne (u.symm.trans t)
  exact ⟨⟨x,h,j,t,ne⟩,fun d => ne (d x trivial)⟩

def claim_38 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (b e : L) (H : Bin L) (g : L → L),
    Neutral (High b) e H → JoinClosure (L:=Lᵒᵈ) g →
    let V : Bin L := extendClosed (L:=Lᵒᵈ) e b g H
    (middle b → V ⊥ ⊤ = ⊥) ∧ (b = ⊥ → V = H) ∧
    ((∃ x : L, ⊥ < x ∧ x < b) → (∃ x : L, ⊥ < x ∧ x < b ∧ V x x = ⊥ ∧ V x x ≠ x) ∧
      ¬diagonal univ V) ∧ (prefersLow univ e V ↔ prefersLow (High b) e H)

theorem prove_claim_38 : claim_38 := by
  intro L _ _ b e H g p c V
  obtain ⟨i,j,k,l⟩ := prove_claim_37 Lᵒᵈ b e H g p.flip c
  refine ⟨fun m => ?_,j,?_,l⟩
  · exact (closed_symm (L:=Lᵒᵈ) (f:=g) (a:=b) p.flip _ _).trans (i ⟨m.2,m.1⟩)
  rintro ⟨x,u,v⟩
  obtain ⟨⟨z,r,s,t⟩,n⟩ := k ⟨x,v,u⟩
  exact ⟨⟨z,s,r,t⟩,n⟩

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

variable {i j : Fin N} {p q : Bin (Fin N)} {v : Fin N → Fin N}

def checkedLocal (M : Chart N) (i j : Fin N) (p : Bin (Fin N)) :=
  M.le i j ∧ (∀ x, M.le x j → p i x = x) ∧
  (∀ x y, M.le x j → M.le y j → M.le (p x y) j ∧ p x y = p y x) ∧
  (∀ x y z, M.le x j → M.le y j → M.le z j → p (p x y) z = p x (p y z)) ∧
  (∀ x y z, M.le x j → M.le y j → M.le z j → M.le y z → M.le (p x y) (p x z))

theorem read_local (t : checkedLocal M i j p) :
    Neutral (Low (⟨j⟩ : Dot M)) ⟨i⟩ (op M p) := by
  obtain ⟨u,h,s,r,k⟩ := t
  refine ⟨⟨⟨fun x a y b => (s x.id y.id a b).1,fun x a y b => ?_,?_⟩,
    fun x a y b z c d => k x.id y.id z.id a b c d⟩,u,fun x a => dot_inj (h x.id a)⟩
  · exact dot_inj (s x.id y.id a b).2
  intro x a y b z c
  exact dot_inj (r x.id y.id z.id a b c)

theorem read_global (t : checkedLocal M i M.peak p) : Uni (⟨i⟩ : Dot M) (op M p) := by
  have h : Neutral (Iic (⊤ : Dot M)) ⟨i⟩ (op M p) := read_local t
  rwa [Iic_top] at h

def codeBoth (M : Chart N) (i j x : Fin N) : Bool :=
  !M.le x i && !M.le i x && !M.le x j && !M.le j x

theorem code_both (M : Chart N) (i j x : Fin N) :
    both (⟨i⟩ : Dot M) ⟨j⟩ ⟨x⟩ ↔ codeBoth M i j x := by
  change (¬ M.le x i ∧ ¬ M.le i x) ∧ (¬ M.le x j ∧ ¬ M.le j x) ↔ _
  simp [codeBoth,and_assoc]

theorem chart_le (M : Chart N) (x y : Fin N) :
    (⟨x⟩ : Dot M) ≤ ⟨y⟩ ↔ M.le x y := Iff.rfl

def evalJoin (M : Chart N) (i j : Fin N) (p : Bin (Fin N)) (x y : Fin N) :=
  if M.le x j ∧ M.le y j then p x y else
  if codeBoth M i j x ∧ M.le y i then x else
  if M.le x i ∧ codeBoth M i j y then y else M.j x y

theorem read_join (t : ∀ x y, evalJoin M i j p x y = q x y) :
    extendJoin (⟨i⟩ : Dot M) ⟨j⟩ (op M p) = op M q := by
  funext ⟨x⟩ ⟨y⟩
  apply dot_inj
  rw [extendJoin,code_both,code_both]
  simp only [apply_ite Dot.id,chart_le]
  change _ = q x y
  rw [← t x y,evalJoin]
  split_ifs <;> rfl

def unCode (M : Chart N) (v : Fin N → Fin N) (x : Dot M) : Dot M := ⟨v x.id⟩

def evalClosed (M : Chart N) (i j : Fin N) (v : Fin N → Fin N) (p : Bin (Fin N)) (x y : Fin N) :=
  if M.le x j ∧ M.le y j then p x y else
  if ¬ M.le x j ∧ M.le y i then x else
  if M.le x i ∧ ¬ M.le y j then y else
  if codeBoth M i j x ∧ codeBoth M i j y then M.j (v x) (v y) else M.peak

theorem read_closed (t : ∀ x y, evalClosed M i j v p x y = q x y) :
    extendClosed (⟨i⟩ : Dot M) ⟨j⟩ (unCode M v) (op M p) = op M q := by
  funext ⟨x⟩ ⟨y⟩
  apply dot_inj
  rw [extendClosed,rim,code_both,code_both]
  simp only [apply_ite Dot.id,chart_le]
  change _ = q x y
  rw [← t x y,evalClosed]
  split_ifs <;> rfl

theorem read_closure
    (t : ∀ x, M.le x (v x) ∧ v (v x) = v x)
    (u : ∀ x y, v (M.j x y) = M.j (v x) (v y)) : JoinClosure (unCode M v) :=
  ⟨fun x => (t x.id).1,fun x y => dot_inj (u x.id y.id), fun x => dot_inj (t x.id).2⟩

theorem read_block (t : ∀ x y, M.le x j → M.le y j → (M.le (p x y) i ↔ M.le x i ∧ M.le y i)) :
    lowBlock (⟨i⟩ : Dot M) ⟨j⟩ (op M p) :=
  fun x a y b => t x.id y.id a b

theorem read_sep (t : ∀ x y, codeBoth M i j x →
    (¬M.le y i ∧ ¬M.le i y) ∧ (M.le y j ∨ M.le j y) → ¬M.le y x ∧ ¬M.le x y) :
    separated (⟨i⟩ : Dot M) ⟨j⟩ := by
  rintro ⟨x⟩ a ⟨y⟩ b
  exact t x y ((code_both M i j x).mp a) b

theorem read_stays (t : ∀ x y, codeBoth M i j x → codeBoth M i j y →
    codeBoth M i j (M.j (v x) (v y))) :
    stays (⟨i⟩ : Dot M) ⟨j⟩ (unCode M v) := by
  rintro ⟨x⟩ a ⟨y⟩ b
  exact (code_both M i j _).mpr (t x y ((code_both M i j x).mp a) ((code_both M i j y).mp b))

theorem read_middle (t : M.base ≠ j ∧ j ≠ M.peak) :
    middle (⟨j⟩ : Dot M) :=
  ⟨bot_lt_iff_ne_bot.mpr (fun h => t.1 (congrArg Dot.id h.symm)),
    lt_top_iff_ne_top.mpr (fun h => t.2 (congrArg Dot.id h))⟩

/- Figure 4 in row order 0, e, a, k, m, b, 1. Cover chains 0eab1 0kmb. -/
def fig4 : Chart 7 where
  base := 0
  peak := 6
  le x y := Nat.testBit (![127,102,100,120,112,96,64] x) y.val
  j := ![![0,1,2,3,4,5,6],
    ![1,1,2,5,5,5,6],
    ![2,2,2,5,5,5,6],
    ![3,5,5,3,4,5,6],
    ![4,5,5,4,4,5,6],
    ![5,5,5,5,5,5,6],
    ![6,6,6,6,6,6,6]]
  m := ![![0,0,0,0,0,0,0],
    ![0,1,1,0,0,1,1],
    ![0,1,2,0,0,2,2],
    ![0,0,0,3,3,3,3],
    ![0,0,0,3,4,4,4],
    ![0,1,2,3,4,5,5],
    ![0,1,2,3,4,5,6]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def table6 : Bin (Fin 7) := ![![0,0,2,0,0,0,0],
    ![0,1,2,0,0,0,0],
    ![2,2,2,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0]]

def table7 : Bin (Fin 7) := ![![0,0,2,3,4,5,6],
    ![0,1,2,3,4,5,6],
    ![2,2,2,6,6,6,6],
    ![3,3,6,3,5,6,6],
    ![4,4,6,5,5,6,6],
    ![5,5,6,6,6,6,6],
    ![6,6,6,6,6,6,6]]

def mapFig4 : Fin 7 → Fin 7 := ![0,1,2,3,5,5,6]

abbrev cut4 : Dot fig4 := ⟨2⟩
abbrev unit4 : Dot fig4 := ⟨1⟩
abbrev small4 := op fig4 table6
abbrev large4 := op fig4 table7

theorem inside4 : middle cut4 := read_middle (by decide +kernel)

theorem local4 : Neutral (Low cut4) unit4 small4 := by
  apply read_local
  unfold checkedLocal
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

abbrev closure4 := unCode fig4 mapFig4

theorem closure_ok4 : JoinClosure closure4 := read_closure (by decide +kernel) (by decide +kernel)

theorem formula4 : extendClosed unit4 cut4 closure4 small4 = large4 :=
  read_closed (by decide +kernel)

theorem inner4 : lowBlock unit4 cut4 small4 := read_block (by decide +kernel)

theorem separated4 : separated unit4 cut4 := read_sep (by decide +kernel)

/- Figure 1 in row order 0, b, e, c, m, n, k, d, a, l, s, f, 1. Cover chains 0becdaf1 bmnd bkd bmlf csf. -/
def fig1 : Chart 13 where
  base := 0
  peak := 12
  le x y := Nat.testBit (![8191,8190,7564,7560,7088,6560,6592,6528,6400,6656,7168,6144,4096] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12],
    ![1,1,2,3,4,5,6,7,8,9,10,11,12],
    ![2,2,2,3,7,7,7,7,8,11,10,11,12],
    ![3,3,3,3,7,7,7,7,8,11,10,11,12],
    ![4,4,7,7,4,5,7,7,8,9,11,11,12],
    ![5,5,7,7,5,5,7,7,8,11,11,11,12],
    ![6,6,7,7,7,7,6,7,8,11,11,11,12],
    ![7,7,7,7,7,7,7,7,8,11,11,11,12],
    ![8,8,8,8,8,8,8,8,8,11,11,11,12],
    ![9,9,11,11,9,11,11,11,11,9,11,11,12],
    ![10,10,10,10,11,11,11,11,11,11,10,11,12],
    ![11,11,11,11,11,11,11,11,11,11,11,11,12],
    ![12,12,12,12,12,12,12,12,12,12,12,12,12]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,1,2,2,1,1,1,2,2,1,2,2,2],
    ![0,1,2,3,1,1,1,3,3,1,3,3,3],
    ![0,1,1,1,4,4,1,4,4,4,1,4,4],
    ![0,1,1,1,4,5,1,5,5,4,1,5,5],
    ![0,1,1,1,1,1,6,6,6,1,1,6,6],
    ![0,1,2,3,4,5,6,7,7,4,3,7,7],
    ![0,1,2,3,4,5,6,7,8,4,3,8,8],
    ![0,1,1,1,4,4,1,4,4,9,1,9,9],
    ![0,1,2,3,1,1,1,3,3,1,10,10,10],
    ![0,1,2,3,4,5,6,7,8,9,10,11,11],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def table1 : Bin (Fin 13) := ![![0,0,0,3,4,5,6,7,8,0,0,0,0],
    ![0,1,1,3,4,5,6,7,8,0,0,0,0],
    ![0,1,2,3,4,5,6,7,8,0,0,0,0],
    ![3,3,3,3,7,7,7,7,8,0,0,0,0],
    ![4,4,4,7,4,5,7,7,8,0,0,0,0],
    ![5,5,5,7,5,5,7,7,8,0,0,0,0],
    ![6,6,6,7,7,7,6,7,8,0,0,0,0],
    ![7,7,7,7,7,7,7,7,8,0,0,0,0],
    ![8,8,8,8,8,8,8,8,8,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0]]

def table2 : Bin (Fin 13) := ![![0,0,0,3,4,5,6,7,8,9,10,11,12],
    ![0,1,1,3,4,5,6,7,8,9,10,11,12],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12],
    ![3,3,3,3,7,7,7,7,8,11,10,11,12],
    ![4,4,4,7,4,5,7,7,8,9,11,11,12],
    ![5,5,5,7,5,5,7,7,8,11,11,11,12],
    ![6,6,6,7,7,7,6,7,8,11,11,11,12],
    ![7,7,7,7,7,7,7,7,8,11,11,11,12],
    ![8,8,8,8,8,8,8,8,8,11,11,11,12],
    ![9,9,9,11,9,11,11,11,11,9,11,11,12],
    ![10,10,10,10,11,11,11,11,11,11,10,11,12],
    ![11,11,11,11,11,11,11,11,11,11,11,11,12],
    ![12,12,12,12,12,12,12,12,12,12,12,12,12]]

abbrev cut1 : Dot fig1 := ⟨8⟩
abbrev unit1 : Dot fig1 := ⟨2⟩
abbrev small1 := op fig1 table1
abbrev large1 := op fig1 table2

theorem inside1 : middle cut1 := read_middle (by decide +kernel)

theorem local1 : Neutral (Low cut1) unit1 small1 := by
  apply read_local
  unfold checkedLocal
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem formula1 : extendJoin unit1 cut1 small1 = large1 :=
  read_join (by decide +kernel)

theorem whole1 : Uni unit1 large1 := by
  apply read_global
  unfold checkedLocal
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

/- Figure 2 in row order 0, b, e, m, c, d, a, l, 1. Cover chains 0becda1 bmc bml1. -/
def fig2 : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,510,372,504,368,352,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,2,3,4,5,6,7,8],
    ![2,2,2,4,4,5,6,8,8],
    ![3,3,4,3,4,5,6,7,8],
    ![4,4,4,4,4,5,6,8,8],
    ![5,5,5,5,5,5,6,8,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,7,8,7,8,8,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1],
    ![0,1,2,1,2,2,2,1,2],
    ![0,1,1,3,3,3,3,3,3],
    ![0,1,2,3,4,4,4,3,4],
    ![0,1,2,3,4,5,5,3,5],
    ![0,1,2,3,4,5,6,3,6],
    ![0,1,1,3,3,3,3,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def table3 : Bin (Fin 9) := ![![0,0,0,3,4,4,6,0,0],
    ![0,1,1,3,4,4,6,0,0],
    ![0,1,2,3,4,5,6,0,0],
    ![3,3,3,3,6,6,6,0,0],
    ![4,4,4,6,6,6,6,0,0],
    ![4,4,5,6,6,6,6,0,0],
    ![6,6,6,6,6,6,6,0,0],
    ![0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0]]

def calc2 : Bin (Fin 9) := ![![0,0,0,3,4,4,6,7,8],
    ![0,1,1,3,4,4,6,7,8],
    ![0,1,2,3,4,5,6,7,8],
    ![3,3,3,3,6,6,6,7,8],
    ![4,4,4,6,6,6,6,8,8],
    ![4,4,5,6,6,6,6,8,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,7,7,7,8,8,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]

abbrev cut2 : Dot fig2 := ⟨6⟩
abbrev unit2 : Dot fig2 := ⟨2⟩
abbrev small2 := op fig2 table3
abbrev large2 := op fig2 calc2

theorem inside2 : middle cut2 := read_middle (by decide +kernel)

theorem local2 : Neutral (Low cut2) unit2 small2 := by
  apply read_local
  unfold checkedLocal
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem formula2 : extendJoin unit2 cut2 small2 = large2 :=
  read_join (by decide +kernel)

theorem whole2 : Uni unit2 large2 := by
  apply read_global
  unfold checkedLocal
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

/- Figure 3 in row order 0, b, e, k, c, a, m, t, n, l, s, d, 1. Cover chains 0becad1 bkc csd 0mtld mnl. -/
def fig3 : Chart 13 where
  base := 0
  peak := 12
  le x y := Nat.testBit (![8191,7230,7220,7224,7216,6176,7104,6784,6912,6656,7168,6144,4096] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12],
    ![1,1,2,3,4,5,11,11,11,11,10,11,12],
    ![2,2,2,4,4,5,11,11,11,11,10,11,12],
    ![3,3,4,3,4,5,11,11,11,11,10,11,12],
    ![4,4,4,4,4,5,11,11,11,11,10,11,12],
    ![5,5,5,5,5,5,11,11,11,11,11,11,12],
    ![6,11,11,11,11,11,6,7,8,9,11,11,12],
    ![7,11,11,11,11,11,7,7,9,9,11,11,12],
    ![8,11,11,11,11,11,8,9,8,9,11,11,12],
    ![9,11,11,11,11,11,9,9,9,9,11,11,12],
    ![10,10,10,10,10,11,11,11,11,11,10,11,12],
    ![11,11,11,11,11,11,11,11,11,11,11,11,12],
    ![12,12,12,12,12,12,12,12,12,12,12,12,12]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,0,0,0,0,1,1,1],
    ![0,1,2,1,2,2,0,0,0,0,2,2,2],
    ![0,1,1,3,3,3,0,0,0,0,3,3,3],
    ![0,1,2,3,4,4,0,0,0,0,4,4,4],
    ![0,1,2,3,4,5,0,0,0,0,4,5,5],
    ![0,0,0,0,0,0,6,6,6,6,0,6,6],
    ![0,0,0,0,0,0,6,7,6,7,0,7,7],
    ![0,0,0,0,0,0,6,6,8,8,0,8,8],
    ![0,0,0,0,0,0,6,7,8,9,0,9,9],
    ![0,1,2,3,4,4,0,0,0,0,10,10,10],
    ![0,1,2,3,4,5,6,7,8,9,10,11,11],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def table4 : Bin (Fin 13) := ![![0,0,0,3,4,5,0,0,0,0,0,0,0],
    ![0,1,1,3,4,5,0,0,0,0,0,0,0],
    ![0,1,2,3,4,5,0,0,0,0,0,0,0],
    ![3,3,3,3,4,5,0,0,0,0,0,0,0],
    ![4,4,4,4,4,5,0,0,0,0,0,0,0],
    ![5,5,5,5,5,5,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0]]

def table5 : Bin (Fin 13) := ![![0,0,0,3,4,5,6,7,8,9,10,11,12],
    ![0,1,1,3,4,5,6,7,8,9,10,11,12],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12],
    ![3,3,3,3,4,5,12,12,12,12,12,12,12],
    ![4,4,4,4,4,5,12,12,12,12,12,12,12],
    ![5,5,5,5,5,5,12,12,12,12,12,12,12],
    ![6,6,6,12,12,12,6,7,8,9,12,12,12],
    ![7,7,7,12,12,12,7,7,9,9,12,12,12],
    ![8,8,8,12,12,12,8,9,8,9,12,12,12],
    ![9,9,9,12,12,12,9,9,9,9,12,12,12],
    ![10,10,10,12,12,12,12,12,12,12,12,12,12],
    ![11,11,11,12,12,12,12,12,12,12,12,12,12],
    ![12,12,12,12,12,12,12,12,12,12,12,12,12]]

def mapFig3 : Fin 13 → Fin 13 := ![0,1,2,3,4,5,6,7,8,9,10,11,12]

abbrev cut3 : Dot fig3 := ⟨5⟩
abbrev unit3 : Dot fig3 := ⟨2⟩
abbrev small3 := op fig3 table4
abbrev large3 := op fig3 table5

theorem inside3 : middle cut3 := read_middle (by decide +kernel)

theorem local3 : Neutral (Low cut3) unit3 small3 := by
  apply read_local
  unfold checkedLocal
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

abbrev closure3 := unCode fig3 mapFig3

theorem closure_ok3 : JoinClosure closure3 := read_closure (by decide +kernel) (by decide +kernel)

theorem formula3 : extendClosed unit3 cut3 closure3 small3 = large3 :=
  read_closed (by decide +kernel)

theorem inner3 : lowBlock unit3 cut3 small3 := read_block (by decide +kernel)

theorem separated3 : separated unit3 cut3 := read_sep (by decide +kernel)

def claim_39 : Prop :=
  middle cut1 ∧ Neutral (Low cut1) unit1 small1 ∧ fourRules unit1 cut1 small1 ∧
  extendJoin unit1 cut1 small1 = large1 ∧ Uni unit1 large1

theorem prove_claim_39 : claim_39 := by
  have h : Uni unit1 (extendJoin unit1 cut1 small1) := by rw [formula1];exact whole1
  exact ⟨inside1,local1,(extend_criterion local1).mp h,formula1,whole1⟩

def claim_40 : Prop :=
  middle cut2 ∧ Neutral (Low cut2) unit2 small2 ∧ fourRules unit2 cut2 small2 ∧
    ¬prefersHigh (Low cut2) unit2 small2 ∧ Uni unit2 (extendJoin unit2 cut2 small2) ∧
    ¬prefersHigh univ unit2 (extendJoin unit2 cut2 small2)

theorem prove_claim_40 : claim_40 := by
  have h : Uni unit2 (extendJoin unit2 cut2 small2) := by rw [formula2];exact whole2
  have n : ¬prefersHigh (Low cut2) unit2 small2 := by
    intro g
    let d : Dot fig2 := ⟨5⟩
    have i : d ≤ cut2 := by change fig2.le 5 6; decide +kernel
    have j : unit2 < d := lt_iff_le_not_ge.mpr (by
      change fig2.le 2 5 ∧ ¬fig2.le 5 2
      decide +kernel)
    have k : ⊥ < unit2 := bot_lt_iff_ne_bot.mpr fun t =>
      (by decide : (2 : Fin 9) ≠ 0) (congrArg Dot.id t)
    have bad := congrArg Dot.id (g ⊥ (show (⊥ : Dot fig2) ≤ cut2 from bot_le) d i k j)
    exact (by decide +kernel : table3 0 5 ≠ 5) bad
  exact ⟨inside2,local2,(extend_criterion local2).mp h,n,h,fun w => n ((extension_prefer local2).mp w)⟩

theorem stable3 : stays unit3 cut3 closure3 := read_stays (by decide +kernel)

def claim_41 : Prop :=
  middle cut3 ∧ Neutral (Low cut3) unit3 small3 ∧ closure3 = id ∧ JoinClosure closure3 ∧
  lowBlock unit3 cut3 small3 ∧ separated unit3 cut3 ∧ stays unit3 cut3 closure3 ∧
  extendClosed unit3 cut3 closure3 small3 = large3 ∧ Uni unit3 large3

theorem prove_claim_41 : claim_41 := by
  refine ⟨inside3,local3,?_,closure_ok3,inner3,separated3,stable3,formula3,?_⟩
  · funext ⟨x⟩
    exact dot_inj ((by decide +kernel : ∀ i, mapFig3 i = i) x)
  rw [← formula3]
  exact closed_suffices local3 inside3.2 inner3 closure_ok3 (.inl stable3) separated3

abbrev k4 : Dot fig4 := ⟨3⟩
abbrev m4 : Dot fig4 := ⟨4⟩
abbrev b4 : Dot fig4 := ⟨5⟩

theorem k_both : both unit4 cut4 k4 := (code_both _ _ _ _).mpr (by decide +kernel)
theorem m_both : both unit4 cut4 m4 := (code_both _ _ _ _).mpr (by decide +kernel)

theorem fourth_jump : closure4 m4 ⊔ closure4 k4 = b4 := by
  apply dot_inj
  change fig4.j (mapFig4 4) (mapFig4 3) = 5
  decide +kernel

theorem fourth_out : ¬both unit4 cut4 b4 :=
  fun h => h.2.2 (by change fig4.le 2 5; decide +kernel)

theorem fourth_moves : ¬stays unit4 cut4 closure4 := by
  intro h
  have t := h m4 m_both k4 k_both
  rw [fourth_jump] at t
  exact fourth_out t

theorem fourth_not_above : ¬escapes unit4 cut4 closure4 := by
  intro h
  have t := (h k4 k_both k4 k_both).le
  exact (by decide +kernel : ¬fig4.le 2 (fig4.j (mapFig4 3) (mapFig4 3))) t

theorem fourth_small : belowTop unit4 cut4 closure4 := by
  rintro ⟨x⟩ u ⟨y⟩ v
  have h : ∀ i j, codeBoth fig4 1 2 i → codeBoth fig4 1 2 j →
      fig4.j (mapFig4 i) (mapFig4 j) ≠ 6 := by decide +kernel
  exact lt_top_iff_ne_top.mpr fun a =>
    h x y ((code_both _ _ _ _).mp u) ((code_both _ _ _ _).mp v) (congrArg Dot.id a)

theorem fourth_neq : large4 k4 (large4 k4 m4) ≠ large4 (large4 k4 k4) m4 :=
  fun h => (by decide +kernel : table7 3 (table7 3 4) ≠ table7 (table7 3 3) 4) (congrArg Dot.id h)

def claim_42 : Prop :=
  middle cut4 ∧ Neutral (Low cut4) unit4 small4 ∧ lowBlock unit4 cut4 small4 ∧
  JoinClosure closure4 ∧ closure4 m4 = b4 ∧ (∀ x, x ≠ m4 → closure4 x = x) ∧
  both unit4 cut4 m4 ∧ both unit4 cut4 k4 ∧ closure4 m4 ⊔ closure4 k4 = b4 ∧
  ¬both unit4 cut4 b4 ∧ ¬stays unit4 cut4 closure4 ∧
  extendClosed unit4 cut4 closure4 small4 = large4 ∧
  large4 k4 m4 = b4 ∧ large4 k4 b4 = ⊤ ∧ large4 k4 k4 = k4 ∧
  large4 k4 (large4 k4 m4) = ⊤ ∧ large4 (large4 k4 k4) m4 = b4 ∧
  large4 k4 (large4 k4 m4) ≠ large4 (large4 k4 k4) m4 ∧ ¬ Uni unit4 large4

theorem prove_claim_42 : claim_42 := by
  have km : large4 k4 m4 = b4 := dot_inj (by decide +kernel : table7 3 4 = 5)
  have kb : large4 k4 b4 = ⊤ := dot_inj (by decide +kernel : table7 3 5 = 6)
  have kk : large4 k4 k4 = k4 := dot_inj (by decide +kernel : table7 3 3 = 3)
  refine ⟨inside4,local4,inner4,closure_ok4,dot_inj (by decide +kernel : mapFig4 4 = 5),?_,
    m_both,k_both,fourth_jump,fourth_out,fourth_moves,formula4,km,kb,kk,
    by rw [km,kb],by rw [kk,km],fourth_neq,?_⟩
  · rintro ⟨x⟩ u
    exact dot_inj ((by decide +kernel : ∀ i, i ≠ 4 → mapFig4 i = i) x (fun a => u (dot_inj a)))
  intro h
  exact fourth_neq (h.assoc k4 trivial k4 trivial m4 trivial).symm

def failedAssociativity (P : Bin X) :=
  ∃ x y z, P x (P y z) ≠ P (P x y) z

def droppingHyp (e a : L) (H : Bin L) (f : L → L) :=
  middle a ∧ Neutral (Low a) e H ∧ JoinClosure f ∧
  lowBlock e a H ∧ separated e a ∧ hasRoom e a ∧ belowTop e a f ∧
  ¬stays e a f ∧ ¬escapes e a f ∧ failedAssociativity (extendClosed e a f H) ∧
  ¬Uni e (extendClosed e a f H)

theorem omittedExample : droppingHyp unit4 cut4 small4 closure4 := by
  refine ⟨inside4,local4,closure_ok4,inner4,separated4,⟨k4,Or.inl k_both⟩,fourth_small,
    fourth_moves,fourth_not_above,?_,?_⟩
  · rw [formula4]
    exact ⟨k4,k4,m4,fourth_neq⟩
  rw [formula4]
  exact fun h => fourth_neq (h.assoc k4 trivial k4 trivial m4 trivial).symm

def claim_43 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (e a : L) (H : Bin L) (f : L → L),
    droppingHyp e a H f

theorem prove_claim_43 : claim_43 :=
  ⟨Dot fig4,inferInstance,inferInstance,unit4,cut4,small4,closure4,omittedExample⟩

def claim_44 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (e b : L) (H : Bin L) (g : L → L),
    droppingHyp (L:=Lᵒᵈ) e b H g

theorem prove_claim_44 : claim_44 :=
  ⟨(Dot fig4)ᵒᵈ,inferInstance,inferInstance,unit4,cut4,small4,closure4,omittedExample⟩

def claim_45 : Prop :=
  ∃ (label : Dot fig3 ≃ Dot fig4) (U : Bin (Dot fig4)),
    label unit3 = unit4 ∧ Uni unit4 U ∧ ∀ x y, U (label x) (label y) = label (large3 x y)

theorem refute_claim_45 : ¬claim_45 := by
  rintro ⟨g,-,-⟩
  let ι : Fin 13 → Fin 7 := fun i => (g ⟨i⟩).id
  have h : Function.Injective ι := by
    intro x y he
    exact congrArg Dot.id (g.injective (dot_inj he))
  have bad := Fintype.card_le_of_injective ι h
  rw [Fintype.card_fin,Fintype.card_fin] at bad
  omega

end Audit.A5056
