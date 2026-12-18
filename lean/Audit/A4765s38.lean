import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s38

open scoped Classical

/-- The 10-element finite lattice L of Figure 3 of arXiv:2601.07146v1:
0 < a < b < {c, d, h} < g < {e, f} < 1. -/
inductive Fig3 : Type
  | zero | a | b | c | d | h | g | e | f | one
  deriving DecidableEq

/-- Rank function for Fig3 levels. -/
def Fig3.rank : Fig3 → ℕ
  | .zero => 0
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 3
  | .h => 3
  | .g => 4
  | .e => 5
  | .f => 5
  | .one => 6

/-- Order relation on Fig3. -/
def Fig3.le (x y : Fig3) : Prop :=
  x = y ∨ x.rank < y.rank

/-- Meet operation on Fig3. -/
def Fig3.inf (x y : Fig3) : Fig3 :=
  if x = y then x
  else if x.rank < y.rank then x
  else if y.rank < x.rank then y
  else if x.rank = 3 then .b
  else .g

/-- Join operation on Fig3. -/
def Fig3.sup (x y : Fig3) : Fig3 :=
  if x = y then x
  else if x.rank < y.rank then y
  else if y.rank < x.rank then x
  else if x.rank = 3 then .g
  else .one

/-- All 10 elements of Fig3 as a List. -/
def Fig3.allList : List Fig3 :=
  [.zero, .a, .b, .c, .d, .h, .g, .e, .f, .one]

/-- Partial order and lattice on Fig3. -/
def Fig3.instLattice : Lattice Fig3 where
  le := Fig3.le
  le_refl x := Or.inl rfl
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [Fig3.le, Fig3.rank]
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [Fig3.le, Fig3.rank]
  sup := Fig3.sup
  le_sup_left x y := by
    cases x <;> cases y <;> simp [Fig3.le, Fig3.sup, Fig3.rank]
  le_sup_right x y := by
    cases x <;> cases y <;> simp [Fig3.le, Fig3.sup, Fig3.rank]
  sup_le x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [Fig3.le, Fig3.sup, Fig3.rank]
  inf := Fig3.inf
  inf_le_left x y := by
    cases x <;> cases y <;> simp [Fig3.le, Fig3.inf, Fig3.rank]
  inf_le_right x y := by
    cases x <;> cases y <;> simp [Fig3.le, Fig3.inf, Fig3.rank]
  le_inf x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [Fig3.le, Fig3.inf, Fig3.rank]

/-- Complete lattice instance on Fig3 via finite List.foldr over Fig3.allList. -/
noncomputable instance : CompleteLattice Fig3 :=
  { Fig3.instLattice with
    bot := .zero
    bot_le := fun x => by cases x <;> (first | exact Or.inl rfl | exact Or.inr (by decide))
    top := .one
    le_top := fun x => by cases x <;> (first | exact Or.inl rfl | exact Or.inr (by decide))
    sSup := fun S => (Fig3.allList.filter (fun x => decide (x ∈ S))).foldr Fig3.sup .zero
    isLUB_sSup := fun S => by
      refine ⟨?_, ?_⟩
      · intro x hx
        have hmem : x ∈ Fig3.allList.filter (fun y => decide (y ∈ S)) := by
          rw [List.mem_filter]
          refine ⟨?_, by simp [hx]⟩
          cases x <;> simp [Fig3.allList]
        have hle : ∀ (L : List Fig3), x ∈ L → Fig3.le x (L.foldr Fig3.sup .zero) := by
          intro L
          induction L with
          | nil => simp
          | cons a t ih =>
            intro hxin
            rcases List.mem_cons.mp hxin with rfl | hxt
            · exact Fig3.instLattice.le_sup_left x _
            · exact Fig3.instLattice.le_trans x _ _ (ih hxt) (Fig3.instLattice.le_sup_right a _)
        exact hle _ hmem
      · intro u hu
        have hle : ∀ (L : List Fig3), (∀ y ∈ L, Fig3.le y u) →
            Fig3.le (L.foldr Fig3.sup .zero) u := by
          intro L
          induction L with
          | nil =>
            intro _
            cases u <;> (first | exact Or.inl rfl | exact Or.inr (by decide))
          | cons a t ih =>
            intro hall
            exact Fig3.instLattice.sup_le a _ u (hall a (List.mem_cons_self ..))
              (ih fun y hy => hall y (List.mem_cons_of_mem a hy))
        exact hle _ fun y hy => hu (by simpa using (List.mem_filter.mp hy).2)
    sInf := fun S => (Fig3.allList.filter (fun x => decide (x ∈ S))).foldr Fig3.inf .one
    isGLB_sInf := fun S => by
      refine ⟨?_, ?_⟩
      · intro x hx
        have hmem : x ∈ Fig3.allList.filter (fun y => decide (y ∈ S)) := by
          rw [List.mem_filter]
          refine ⟨?_, by simp [hx]⟩
          cases x <;> simp [Fig3.allList]
        have hle : ∀ (L : List Fig3), x ∈ L → Fig3.le (L.foldr Fig3.inf .one) x := by
          intro L
          induction L with
          | nil => simp
          | cons a t ih =>
            intro hxin
            rcases List.mem_cons.mp hxin with rfl | hxt
            · exact Fig3.instLattice.inf_le_left x _
            · exact Fig3.instLattice.le_trans _ _ x (Fig3.instLattice.inf_le_right a _) (ih hxt)
        exact hle _ hmem
      · intro l hl
        have hle : ∀ (L : List Fig3), (∀ y ∈ L, Fig3.le l y) →
            Fig3.le l (L.foldr Fig3.inf .one) := by
          intro L
          induction L with
          | nil =>
            intro _
            cases l <;> (first | exact Or.inl rfl | exact Or.inr (by decide))
          | cons a t ih =>
            intro hall
            exact Fig3.instLattice.le_inf l a _ (hall a (List.mem_cons_self ..))
              (ih fun y hy => hall y (List.mem_cons_of_mem a hy))
        exact hle _ fun y hy => hl (by simpa using (List.mem_filter.mp hy).2) }

/-- Table 5 (Tab:03) operator T_1 on [b, g]: constant b. -/
def ex41T1 (_ _ : Set.Icc Fig3.b Fig3.g) : Set.Icc Fig3.b Fig3.g :=
  ⟨Fig3.b, Or.inl rfl, Or.inr (by decide)⟩

/-- Table 6 (Tab:04) mapping f_0 on [0, b]: 0 ↦ 0, a ↦ 0, b ↦ a. -/
def ex41f0 (x : Set.Icc Fig3.zero Fig3.b) : Set.Icc Fig3.zero Fig3.b :=
  match x.1 with
  | .b => ⟨Fig3.a, Or.inr (by decide), Or.inr (by decide)⟩
  | _ => ⟨Fig3.zero, Or.inl rfl, Or.inr (by decide)⟩

/-- Operator T_2 on [g, 1]: meet x ⊓ y. -/
noncomputable def ex41T2 (x y : Set.Icc Fig3.g Fig3.one) : Set.Icc Fig3.g Fig3.one :=
  ⟨x.1 ⊓ y.1, le_inf x.2.1 y.2.1, inf_le_left.trans x.2.2⟩

/-- Table 7 (Tab:05) binary operator T on Fig3 as printed in Example 4.1. -/
def ex41Table7 (x y : Fig3) : Fig3 :=
  match x, y with
  | .zero, _ | _, .zero => .zero
  | .a, .a => .zero
  | .a, _ | _, .a => .a
  | .b, .b => .a
  | .b, _ | _, .b => .b
  | .c, .c | .c, .d | .c, .h | .c, .g
  | .d, .c | .d, .d | .d, .h | .d, .g
  | .h, .c | .h, .d | .h, .h | .h, .g
  | .g, .c | .g, .d | .g, .h | .g, .g => .b
  | .c, _ | _, .c => .c
  | .d, _ | _, .d => .d
  | .h, _ | _, .h => .h
  | .g, _ | _, .g => .g
  | .e, .e => .e
  | .e, .f | .f, .e => .g
  | .f, .f => .f
  | .e, .one | .one, .e => .e
  | .f, .one | .one, .f => .f
  | .one, .one => .one

/-- Weak f-mapping on [u, v] (Definition 3.1). -/
def IsWeakFMapIcc {L : Type} [CompleteLattice L] {u v : L}
    (f : Set.Icc u v → Set.Icc u v) : Prop :=
  (∀ x : Set.Icc u v, (f x).1 ≤ x.1) ∧
  (∀ x : Set.Icc u v, f (f x) = f x) ∧
  (∀ (S : Set (Set.Icc u v)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc u v),
      (f ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc u v => (f s).1) '' S)) ∧
  (∀ (x : Set.Icc u v) (S : Set (Set.Icc u v)), S.Nonempty →
    ∀ (hs : sSup ((fun s : Set.Icc u v => (f s).1) '' S) ∈ Set.Icc u v)
      (hm : (f x).1 ⊓ sSup ((fun s : Set.Icc u v => (f s).1) '' S) ∈ Set.Icc u v),
      (f ⟨(f x).1 ⊓ sSup ((fun s : Set.Icc u v => (f s).1) '' S), hm⟩).1 =
        sSup ((fun s : Set.Icc u v =>
          (f ⟨(f x).1 ⊓ (f s).1,
            ⟨le_inf (f x).2.1 (f s).2.1, inf_le_left.trans (f x).2.2⟩⟩).1) '' S))

/-- A t-subnorm on [u, v]. -/
def IsTSubnormIcc {L : Type} [CompleteLattice L] {u v : L}
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  (∀ x y z : Set.Icc u v, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc u v, T x y = T y x) ∧
  (∀ x y z : Set.Icc u v, T (T x y) z = T x (T y z)) ∧
  (∀ x y : Set.Icc u v, (T x y).1 ≤ x.1 ⊓ y.1)

/-- A t-norm on [u, v]. -/
def IsTNormIcc {L : Type} [CompleteLattice L] {u v : L} (huv : u ≤ v)
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  (∀ x : Set.Icc u v, T ⟨v, huv, le_rfl⟩ x = x) ∧
  (∀ x y z : Set.Icc u v, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc u v, T x y = T y x) ∧
  (∀ x y z : Set.Icc u v, T (T x y) z = T x (T y z))

/-- Left-continuity on [u, v]. -/
def IsLeftContinuousIcc {L : Type} [CompleteLattice L] {u v : L}
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  ∀ (x : Set.Icc u v) (S : Set (Set.Icc u v)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc u v),
      (T x ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc u v => (T x s).1) '' S)

/-- A t-norm on L. -/
def IsTNorm {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  (∀ x : L, T ⊤ x = x) ∧
  (∀ x y z : L, y ≤ z → T x y ≤ T x z) ∧
  (∀ x y : L, T x y = T y x) ∧
  (∀ x y z : L, T (T x y) z = T x (T y z))

/-- Left-continuity on L. -/
def IsLeftContinuous {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  ∀ (x : L) (S : Set L), S.Nonempty → T x (sSup S) = sSup (T x '' S)

/-- Theorem 4.2 construction applied to Example 4.1 ({[b, g]}, T_1, f_0, T_2). -/
noncomputable def ex41Constructed (x y : Fig3) : Fig3 :=
  if h2 : (Fig3.g < x ∧ x ≤ Fig3.one) ∧ (Fig3.g < y ∧ y ≤ Fig3.one) then
    (ex41T2 ⟨x, h2.1.1.le, h2.1.2⟩ ⟨y, h2.2.1.le, h2.2.2⟩).1
  else if h1 : (Fig3.b < x ∧ x ≤ Fig3.g) ∧ (Fig3.b < y ∧ y ≤ Fig3.g) then
    (ex41T1 ⟨x, h1.1.1.le, h1.1.2⟩ ⟨y, h1.2.1.le, h1.2.2⟩).1
  else if h0 : (Fig3.zero < x ∧ x ≤ Fig3.b) ∧ (Fig3.zero < y ∧ y ≤ Fig3.b) then
    let fx := ex41f0 ⟨x, h0.1.1.le, h0.1.2⟩
    let fy := ex41f0 ⟨y, h0.2.1.le, h0.2.2⟩
    (ex41f0 ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1
  else
    x ⊓ y

/-- Example 4.1 of arXiv:2601.07146v1 (construction of Table 7):
T_1 is a left-continuous t-subnorm, f_0 is a weak f-mapping, T_2 is a left-continuous
t-norm, the Theorem 4.2 construction produces Table 7, and Table 7 is a left-continuous t-norm. -/
def claim_1 : Prop :=
  IsTSubnormIcc ex41T1 ∧
  IsLeftContinuousIcc ex41T1 ∧
  IsWeakFMapIcc ex41f0 ∧
  IsTNormIcc (Or.inr (by decide) : Fig3.g ≤ Fig3.one) ex41T2 ∧
  IsLeftContinuousIcc ex41T2 ∧
  (∀ x y : Fig3, ex41Constructed x y = ex41Table7 x y) ∧
  IsTNorm ex41Table7 ∧
  IsLeftContinuous ex41Table7

end Audit.A4765s38
