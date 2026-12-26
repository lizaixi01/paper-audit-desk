import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9803

open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

def off (a x : L) : Prop := ¬x ≤ a ∧ ¬a ≤ x

def interior (a : L) : Prop := a ≠ ⊥ ∧ a ≠ ⊤

structure PairAt (a p q : L) : Prop where
  inner : interior a
  ne : p ≠ q
  left : off a p
  right : off a q
  only : ∀ x, off a x → x = p ∨ x = q

structure NullLaw (a : L) (V : L → L → L) : Prop where
  comm : ∀ x y, V x y = V y x
  assoc : ∀ x y z, V (V x y) z = V x (V y z)
  mono : ∀ x y z, x ≤ y → V x z ≤ V y z
  bot : ∀ x, x ≤ a → V x ⊥ = x
  top : ∀ x, a ≤ x → V x ⊤ = x

structure IdNull (a : L) (V : L → L → L) : Prop extends NullLaw a V where
  idem : ∀ x, V x x = x

variable {a p q x y z w t : L} {V : L → L → L}

theorem NullLaw.other (h : NullLaw a V) (x y z : L) (hy : y ≤ z) :
    V x y ≤ V x z := by
  rw [h.comm x y, h.comm x z]
  exact h.mono y z x hy

theorem NullLaw.zero (h : NullLaw a V) (x : L) : V x a = a := by
  rw [h.comm]
  exact le_antisymm ((h.other a x ⊤ le_top).trans_eq (h.top a le_rfl))
    ((h.bot a le_rfl).symm.trans_le (h.other a ⊥ x bot_le))

theorem IdNull.base (h : IdNull a V) (x : L) : V x ⊥ = x ⊓ a := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact (h.other x _ x bot_le).trans_eq (h.idem x)
  · exact (h.other x _ a bot_le).trans_eq (h.zero x)
  · exact (h.bot (x ⊓ a) inf_le_right).symm.trans_le (h.mono _ x _ inf_le_left)

theorem IdNull.apex (h : IdNull a V) (x : L) : V x ⊤ = x ⊔ a := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · exact (h.mono x (x ⊔ a) _ le_sup_left).trans_eq (h.top _ le_sup_right)
  · exact (h.idem x).symm.trans_le (h.other x x _ le_top)
  · exact (h.zero x).symm.trans_le (h.other x a _ le_top)

theorem IdNull.down (h : IdNull a V) (hx : x ≤ a) (hy : y ≤ a) :
    V x y = x ⊔ y := by
  refine le_antisymm ((h.mono x (x ⊔ y) y le_sup_left).trans
    ((h.other _ y (x ⊔ y) le_sup_right).trans_eq (h.idem _))) (sup_le ?_ ?_)
  · exact (h.bot x hx).symm.trans_le (h.other x _ y bot_le)
  · rw [h.comm]
    exact (h.bot y hy).symm.trans_le (h.other y _ x bot_le)

theorem IdNull.up (h : IdNull a V) (hx : a ≤ x) (hy : a ≤ y) :
    V x y = x ⊓ y := by
  refine le_antisymm (le_inf ?_ ?_) ((h.idem (x ⊓ y)).symm.trans_le
    ((h.mono _ x _ inf_le_left).trans (h.other _ _ y inf_le_right)))
  · exact (h.other x y _ le_top).trans_eq (h.top x hx)
  · rw [h.comm]
    exact (h.other y x _ le_top).trans_eq (h.top y hy)

theorem IdNull.rowL (h : IdNull a V) (hx : x ≤ a) (y : L) :
    V x y = x ⊔ (y ⊓ a) := by
  have h₁ : V x y ≤ a := (h.mono x a y hx).trans_eq ((h.comm a y).trans (h.zero y))
  rw [← h.bot (V x y) h₁, h.assoc, h.base, h.down hx inf_le_right]

theorem IdNull.rowU (h : IdNull a V) (hx : a ≤ x) (y : L) :
    V x y = x ⊓ (y ⊔ a) := by
  have h₁ : a ≤ V x y := (h.zero y).symm.trans_le <|
    (h.comm y a).trans_le (h.mono a x y hx)
  rw [← h.top (V x y) h₁, h.assoc, h.apex, h.up hx le_sup_right]

def lo (a x y : L) := (x ⊓ a) ⊔ (y ⊓ a)

def hi (a x y : L) := (x ⊔ a) ⊓ (y ⊔ a)

def Fits (a x y b : L) : Prop := b ⊓ a = lo a x y ∧ b ⊔ a = hi a x y

theorem IdNull.fit (h : IdNull a V) (x y : L) : Fits a x y (V x y) := by
  constructor
  · rw [← h.base, h.assoc, h.base, h.comm, h.rowL inf_le_right, sup_comm]
    rfl
  · rw [← h.apex, h.assoc, h.apex, h.comm, h.rowU le_sup_right, inf_comm]
    rfl

-- Figure 1 (v2, p. 9): upper row left to right, then lower row left to right.
-- The printed labels 0, a, 1, p, q have indices 0, 4, 8, 9, 10 respectively.
-- The other indices run from left to right below a (1,2 and their join 3)
-- and above a (6,7 and their meet 5). Missing points are omitted panel by panel.
-- The order table is restricted to each displayed vertex set. The explicit
-- list of upward covers below was read from Fig-Nullnorm-1.eps and checked
-- independently on the PDF. Edges in the sublattice need not be covers in L.
def shapeIndex : Fin 6 → Finset (Fin 11) :=
  ![Finset.univ,{0,4,5,6,7,8,9,10},{0,1,4,5,6,7,8,9,10},
    {0,1,2,3,4,8,9,10},{0,1,2,3,4,6,8,9,10},{0,1,4,7,8,9,10}]

def shapeLe : Fin 11 → Fin 11 → Bool :=
  ![![true,true,true,true,true,true,true,true,true,true,true],
    ![false,true,false,true,true,true,true,true,true,true,false],
    ![false,false,true,true,true,true,true,true,true,false,true],
    ![false,false,false,true,true,true,true,true,true,false,false],
    ![false,false,false,false,true,true,true,true,true,false,false],
    ![false,false,false,false,false,true,true,true,true,false,false],
    ![false,false,false,false,false,false,true,false,true,false,false],
    ![false,false,false,false,false,false,false,true,true,false,false],
    ![false,false,false,false,false,false,false,false,true,false,false],
    ![false,false,false,false,false,false,true,false,true,true,false],
    ![false,false,false,false,false,false,false,true,true,false,true]]

def diagramAt (a : L) (k : Fin 6) (e : Fin 11 → L) : Prop :=
  e 4 = a ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, e i = e j → i = j) ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, e i ≤ e j ↔ shapeLe i j = true) ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, ∃ m ∈ shapeIndex k, e m = e i ⊓ e j) ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, ∃ m ∈ shapeIndex k, e m = e i ⊔ e j)

def drawnEdges : Fin 6 → Finset (Fin 11 × Fin 11) :=
  ![{(0,1),(0,2),(1,3),(1,9),(2,3),(2,10),(3,4),(4,5),(5,6),(5,7),(6,8),(7,8),(9,6),(10,7)},
    {(0,4),(0,9),(0,10),(4,5),(5,6),(5,7),(6,8),(7,8),(9,6),(10,7)},
    {(0,1),(0,10),(1,4),(1,9),(4,5),(5,6),(5,7),(6,8),(7,8),(9,6),(10,7)},
    {(0,1),(0,2),(1,3),(1,9),(2,3),(2,10),(3,4),(4,8),(9,8),(10,8)},
    {(0,1),(0,2),(1,3),(1,9),(2,3),(2,10),(3,4),(4,6),(6,8),(9,6),(10,8)},
    {(0,1),(0,10),(1,4),(1,9),(4,7),(7,8),(9,8),(10,7)}]

theorem coversMatch (s : Fin 6) :
    ∀ i ∈ shapeIndex s, ∀ j ∈ shapeIndex s,
    (i,j) ∈ drawnEdges s ↔
      shapeLe i j = true ∧ i ≠ j ∧
        ∀ m ∈ shapeIndex s, shapeLe i m = true → shapeLe m j = true → i = m ∨ m = j := by
  fin_cases s <;> decide +kernel

def diagramMeet (k : Fin 6) (x y m : Fin 11) : Prop :=
  m ∈ shapeIndex k ∧ shapeLe m x = true ∧ shapeLe m y = true ∧
  ∀ u ∈ shapeIndex k, shapeLe u x = true → shapeLe u y = true → shapeLe u m = true

def diagramJoin (k : Fin 6) (x y m : Fin 11) : Prop :=
  m ∈ shapeIndex k ∧ shapeLe x m = true ∧ shapeLe y m = true ∧
  ∀ u ∈ shapeIndex k, shapeLe x u = true → shapeLe y u = true → shapeLe m u = true

def joints : Fin 6 → Fin 6 → Fin 11 :=
  ![![1,2,6,7,3,5],![0,0,6,7,0,5],![1,0,6,7,1,5],![1,2,8,8,3,8],![1,2,6,8,3,6],![1,0,8,7,1,7]]

theorem geometry (k : Fin 6) :
    let d := joints k
    let S := shapeIndex k
    9 ∈ S ∧ 10 ∈ S ∧ 4 ∈ S ∧
    shapeLe 9 4 = false ∧ shapeLe 4 9 = false ∧
    shapeLe 10 4 = false ∧ shapeLe 4 10 = false ∧
    diagramMeet k 9 4 (d 0) ∧ diagramMeet k 10 4 (d 1) ∧
    diagramJoin k 9 4 (d 2) ∧ diagramJoin k 10 4 (d 3) ∧
    diagramJoin k (d 0) (d 1) (d 4) ∧ diagramMeet k (d 2) (d 3) (d 5) ∧
    d 4 ≠ 4 ∧ d 5 ≠ 4 ∧
    ¬(shapeLe (d 2) (d 3) = true ∧ shapeLe (d 1) (d 0) = true) ∧
    ¬(shapeLe (d 3) (d 2) = true ∧ shapeLe (d 0) (d 1) = true) := by
  dsimp only
  unfold diagramMeet diagramJoin
  fin_cases k <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

omit [BoundedOrder L] in

theorem read_meet {k : Fin 6} {e : Fin 11 → L} (g : diagramAt a k e)
    {i j m : Fin 11} (u : i ∈ shapeIndex k) (v : j ∈ shapeIndex k)
    (s : diagramMeet k i j m) : e i ⊓ e j = e m := by
  have t := g.2.2.1
  obtain ⟨h,l,r,f⟩ := s
  obtain ⟨b,hb,w⟩ := g.2.2.2.1 _ u _ v
  refine le_antisymm (w.symm.trans_le ((t _ hb _ h).mpr (f _ hb ?_ ?_)))
    (le_inf ((t _ h _ u).mpr l) ((t _ h _ v).mpr r))
  · exact (t _ hb _ u).mp (w.trans_le inf_le_left)
  · exact (t _ hb _ v).mp (w.trans_le inf_le_right)

omit [BoundedOrder L] in

theorem read_join {k : Fin 6} {e : Fin 11 → L} (g : diagramAt a k e)
    {i j m : Fin 11} (u : i ∈ shapeIndex k) (v : j ∈ shapeIndex k)
    (s : diagramJoin k i j m) : e i ⊔ e j = e m := by
  have t := g.2.2.1
  obtain ⟨h,l,r,f⟩ := s
  obtain ⟨b,hb,w⟩ := g.2.2.2.2 _ u _ v
  refine le_antisymm (sup_le ((t _ u _ h).mpr l) ((t _ v _ h).mpr r))
    (((t _ h _ hb).mpr (f _ hb ?_ ?_)).trans_eq w)
  · exact (t _ u _ hb).mp (le_sup_left.trans_eq w.symm)
  · exact (t _ v _ hb).mp (le_sup_right.trans_eq w.symm)

theorem no_mixed_vertex (s : Fin 6) :
    ∀ i ∈ shapeIndex s, ¬ (diagramMeet s i 4 (joints s 4) ∧ diagramJoin s i 4 (joints s 5)) := by
  unfold diagramMeet diagramJoin
  fin_cases s <;> decide

omit [BoundedOrder L] in
theorem recover_meet {s : Fin 6} {e : Fin 11 → L}
    (h : diagramAt a s e) {i j m : Fin 11}
    (hi : i ∈ shapeIndex s) (hj : j ∈ shapeIndex s) (hm : m ∈ shapeIndex s)
    (hw : e i ⊓ e j = e m) : diagramMeet s i j m := by
  have order := h.2.2.1
  refine ⟨hm,(order _ hm _ hi).mp (hw.symm.trans_le inf_le_left),
    (order _ hm _ hj).mp (hw.symm.trans_le inf_le_right),?_⟩
  intro u hu hu₁ hu₂
  exact (order _ hu _ hm).mp ((le_inf ((order _ hu _ hi).mpr hu₁)
    ((order _ hu _ hj).mpr hu₂)).trans_eq hw)

omit [BoundedOrder L] in
theorem recover_join {s : Fin 6} {e : Fin 11 → L}
    (h : diagramAt a s e) {i j m : Fin 11}
    (hi : i ∈ shapeIndex s) (hj : j ∈ shapeIndex s) (hm : m ∈ shapeIndex s)
    (hw : e i ⊔ e j = e m) : diagramJoin s i j m := by
  have order := h.2.2.1
  refine ⟨hm,(order _ hi _ hm).mp (le_sup_left.trans_eq hw),
    (order _ hj _ hm).mp (le_sup_right.trans_eq hw),?_⟩
  intro u hu hu₁ hu₂
  exact (order _ hm _ hu).mp (hw.symm.trans_le
    (sup_le ((order _ hi _ hu).mpr hu₁) ((order _ hj _ hu).mpr hu₂)))

theorem projections {s : Fin 6} {e : Fin 11 → L} {V : L → L → L}
    (h : diagramAt a s e) (hV : IdNull a V) :
    V (e 9) (e 10) ⊓ a = e (joints s 4) ∧ V (e 9) (e 10) ⊔ a = e (joints s 5) := by
  obtain ⟨p,q,r,_,_,_,_,i,j,w,z,b,c,_⟩ := geometry s
  obtain ⟨low,high⟩ := hV.fit (e 9) (e 10)
  rw [lo,← h.1,read_meet h p r i,read_meet h q r j,read_join h i.1 j.1 b] at low
  rw [hi,← h.1,read_join h p r w,read_join h q r z,read_meet h w.1 z.1 c] at high
  rw [← h.1]
  exact ⟨low,high⟩

theorem outside_order {s : Fin 6} {e : Fin 11 → L} {V : L → L → L}
    (h : diagramAt a s e) (hV : IdNull a V) :
    off a (V (e 9) (e 10)) ∧ ∀ i ∈ shapeIndex s, V (e 9) (e 10) ≠ e i := by
  obtain ⟨_,_,r,_,_,_,_,_,_,_,_,b,c,bl,cu,_⟩ := geometry s
  obtain ⟨low,high⟩ := projections h hV
  constructor
  · constructor
    · intro le
      exact cu (h.2.1 _ c.1 _ r (high.symm.trans ((sup_eq_right.mpr le).trans h.1.symm)))
    · intro le
      exact bl (h.2.1 _ b.1 _ r (low.symm.trans ((inf_eq_right.mpr le).trans h.1.symm)))
  · intro i hi he
    rw [he,← h.1] at low high
    exact no_mixed_vertex s i hi ⟨recover_meet h hi r b.1 low,recover_join h hi r c.1 high⟩

-- Theorem 1 (L250) assumes exactly two incomparable points in the WHOLE
-- lattice. Under this stronger premise the advertised conclusion holds.
-- We prove it separately, to distinguish it from the printed Corollary 1.
def guardedStatement : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    ∀ (k : Fin 6) (e : Fin 11 → X), diagramAt a k e →
      ((∀ x, off a x → x = e 9 ∨ x = e 10) → ¬ ∃ V, IdNull a V) ∧
      (∀ V, IdNull a V → off a (V (e 9) (e 10)) ∧
        ∀ i ∈ shapeIndex k, V (e 9) (e 10) ≠ e i)

theorem guarded_corollary : guardedStatement := by
  intro X _ _ a _ k e diagram
  refine ⟨?_,fun _ h => outside_order diagram h⟩
  rintro onlyTwo ⟨V,h⟩
  obtain ⟨u,v⟩ := outside_order diagram h
  obtain ⟨p,q,_⟩ := geometry k
  exact (onlyTwo _ u).elim (v 9 p) (v 10 q)

-- Corollary 1 (L782-794) with its printed sublattice hypothesis.
-- The first break in the proof is L797: a sublattice copy of the picture
-- does not exclude additional incomparable points in the ambient lattice.
def claim_1 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    (∃ (k : Fin 6) (e : Fin 11 → X), diagramAt a k e) → ¬ ∃ V, IdNull a V

-- The lower right panel has 0 < b < a < c < 1, b < p < 1 and 0 < q < c.
-- Add a new point r between b and c, incomparable with a, p and q.
inductive Eight where
  | bt | bl | ax | cu | tp | pl | qr | mid
  deriving DecidableEq

instance : Fintype Eight where
  elems := {.bt,.bl,.ax,.cu,.tp,.pl,.qr,.mid}
  complete := by intro x; cases x <;> decide

def meetEight : Eight → Eight → Eight
  | .bt => fun
    | .bt => .bt
    | .bl => .bt
    | .ax => .bt
    | .cu => .bt
    | .tp => .bt
    | .pl => .bt
    | .qr => .bt
    | .mid => .bt
  | .bl => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .bl
    | .cu => .bl
    | .tp => .bl
    | .pl => .bl
    | .qr => .bt
    | .mid => .bl
  | .ax => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .ax
    | .tp => .ax
    | .pl => .bl
    | .qr => .bt
    | .mid => .bl
  | .cu => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .cu
    | .pl => .bl
    | .qr => .qr
    | .mid => .mid
  | .tp => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .qr
    | .mid => .mid
  | .pl => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .bl
    | .cu => .bl
    | .tp => .pl
    | .pl => .pl
    | .qr => .bt
    | .mid => .bl
  | .qr => fun
    | .bt => .bt
    | .bl => .bt
    | .ax => .bt
    | .cu => .qr
    | .tp => .qr
    | .pl => .bt
    | .qr => .qr
    | .mid => .bt
  | .mid => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .bl
    | .cu => .mid
    | .tp => .mid
    | .pl => .bl
    | .qr => .bt
    | .mid => .mid

def joinEight : Eight → Eight → Eight
  | .bt => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .qr
    | .mid => .mid
  | .bl => fun
    | .bt => .bl
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .cu
    | .mid => .mid
  | .ax => fun
    | .bt => .ax
    | .bl => .ax
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .cu
  | .cu => fun
    | .bt => .cu
    | .bl => .cu
    | .ax => .cu
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .cu
  | .tp => fun
    | .bt => .tp
    | .bl => .tp
    | .ax => .tp
    | .cu => .tp
    | .tp => .tp
    | .pl => .tp
    | .qr => .tp
    | .mid => .tp
  | .pl => fun
    | .bt => .pl
    | .bl => .pl
    | .ax => .tp
    | .cu => .tp
    | .tp => .tp
    | .pl => .pl
    | .qr => .tp
    | .mid => .tp
  | .qr => fun
    | .bt => .qr
    | .bl => .cu
    | .ax => .cu
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .qr
    | .mid => .cu
  | .mid => fun
    | .bt => .mid
    | .bl => .mid
    | .ax => .cu
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .mid

def leEight (x y : Eight) := meetEight x y = x

instance : Lattice Eight where
  le := leEight
  le_refl := by unfold leEight; decide
  le_trans := by unfold leEight; decide
  le_antisymm := by unfold leEight; decide
  sup := joinEight
  le_sup_left := by unfold leEight; decide
  le_sup_right := by unfold leEight; decide
  sup_le := by unfold leEight; decide
  inf := meetEight
  inf_le_left := by unfold leEight; decide
  inf_le_right := by unfold leEight; decide
  le_inf := by unfold leEight; decide

instance : DecidableLE Eight := fun x y => inferInstanceAs (Decidable (meetEight x y = x))

instance : BoundedOrder Eight where
  bot := .bt
  top := .tp
  bot_le := by decide
  le_top := by decide

def opEight : Eight → Eight → Eight
  | .bt => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .ax
    | .tp => .ax
    | .pl => .bl
    | .qr => .bt
    | .mid => .bl
  | .bl => fun
    | .bt => .bl
    | .bl => .bl
    | .ax => .ax
    | .cu => .ax
    | .tp => .ax
    | .pl => .bl
    | .qr => .bl
    | .mid => .bl
  | .ax => fun
    | .bt => .ax
    | .bl => .ax
    | .ax => .ax
    | .cu => .ax
    | .tp => .ax
    | .pl => .ax
    | .qr => .ax
    | .mid => .ax
  | .cu => fun
    | .bt => .ax
    | .bl => .ax
    | .ax => .ax
    | .cu => .cu
    | .tp => .cu
    | .pl => .cu
    | .qr => .cu
    | .mid => .cu
  | .tp => fun
    | .bt => .ax
    | .bl => .ax
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .cu
  | .pl => fun
    | .bt => .bl
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .mid
    | .mid => .mid
  | .qr => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .cu
    | .pl => .mid
    | .qr => .qr
    | .mid => .mid
  | .mid => fun
    | .bt => .bl
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .cu
    | .pl => .mid
    | .qr => .mid
    | .mid => .mid

instance : DecidableLT Eight := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

def includeLowerRight : Fin 11 → Eight :=
  ![.bt,.bl,.bt,.bt,.ax,.bt,.bt,.cu,.tp,.pl,.qr]

theorem lowerRightOccurs : diagramAt Eight.ax 5 includeLowerRight := by
  unfold diagramAt
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem endpointsPreserved :
    includeLowerRight 0 = ⊥ ∧ includeLowerRight 8 = ⊤ := by decide

theorem threeOff :
    ∀ x : Eight, off Eight.ax x ↔ x = .pl ∨ x = .qr ∨ x = .mid := by
  unfold off
  decide

theorem mixedOutside :
    opEight .pl .qr = .mid ∧
    ∀ i ∈ shapeIndex 5, includeLowerRight i ≠ .mid := by decide

theorem operationLaws : IdNull Eight.ax opEight := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

theorem absorbs : ∀ x : Eight, opEight x .ax = .ax := by decide

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  exact h Eight .ax (by unfold interior; decide) ⟨5,includeLowerRight,lowerRightOccurs⟩
    ⟨opEight,operationLaws⟩

end Audit.A9803
