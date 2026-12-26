import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9802

open Set
open scoped Classical

variable {L : Type} [Lattice L]

abbrev Bin (L : Type) := L → L → L

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)

def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)

def sufficient_statement : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L], (distributive L ∨ J (⊤ : L)) → oneDist L

theorem sufficient : sufficient_statement := by
  intro L _ _ h a b e c
  rcases h with d|j
  · rw [← d,e,inf_top_eq]
  rcases j _ _ e with rfl|rfl <;> simp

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

structure Dot (C : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {C : Chart N}

theorem dot_inj : Function.Injective (Dot.id (C:=C)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot C) where
  le x y := C.le x.id y.id
  le_refl x := (C.single _).1
  le_trans _ _ _ := C.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((C.pairs _ _).1 h g)
  sup x y := ⟨C.j x.id y.id⟩
  le_sup_left _ _ := (C.pairs _ _).2.1
  le_sup_right _ _ := (C.pairs _ _).2.2.1
  sup_le _ _ _ := C.upper _ _ _
  inf x y := ⟨C.m x.id y.id⟩
  inf_le_left _ _ := (C.pairs _ _).2.2.2.1
  inf_le_right _ _ := (C.pairs _ _).2.2.2.2
  le_inf _ _ _ := C.lower _ _ _

instance chartBounds : BoundedOrder (Dot C) where
  top := ⟨C.peak⟩
  bot := ⟨C.base⟩
  le_top _ := (C.single _).2.2
  bot_le _ := (C.single _).2.1

instance chartFinite : Finite (Dot C) := Finite.of_injective Dot.id dot_inj

theorem chart_1dist (C : Chart N)
    (h : ∀ a b c : Fin N, C.j a b = C.peak → c = C.j (C.m c a) (C.m c b)) :
    oneDist (Dot C) :=
  fun _ _ e _ => dot_inj (h _ _ _ (congrArg Dot.id e))

-- Both diagrams use 0, m, n, d, b, c, u, v, 1 in that order.
-- The left-hand b is above m,n. On the right it sits just above 0.
def fig1 : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,346,500,328,336,480,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,4,3,4,6,6,8,8],
    ![2,4,2,6,4,5,6,7,8],
    ![3,3,6,3,6,6,6,8,8],
    ![4,4,4,6,4,6,6,8,8],
    ![5,6,5,6,6,5,6,7,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,8,7,8,8,7,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,0,1,0,1],
    ![0,0,2,0,2,2,2,2,2],
    ![0,1,0,3,1,0,3,0,3],
    ![0,1,2,1,4,2,4,2,4],
    ![0,0,2,0,2,5,5,5,5],
    ![0,1,2,3,4,5,6,5,6],
    ![0,0,2,0,2,5,5,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig1star : Chart 9 where
  base := 0
  peak := 8
  le x y := Nat.testBit (![511,330,484,328,504,480,320,384,256] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8],
    ![1,1,6,3,3,6,6,8,8],
    ![2,6,2,6,5,5,6,7,8],
    ![3,3,6,3,3,6,6,8,8],
    ![4,3,5,3,4,5,6,7,8],
    ![5,6,5,6,5,5,6,7,8],
    ![6,6,6,6,6,6,6,8,8],
    ![7,8,7,8,7,7,8,7,8],
    ![8,8,8,8,8,8,8,8,8]]
  m := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,0,0,1,0,1],
    ![0,0,2,0,0,2,2,2,2],
    ![0,1,0,3,4,4,3,4,3],
    ![0,0,0,4,4,4,4,4,4],
    ![0,0,2,4,4,5,5,5,5],
    ![0,1,2,3,4,5,6,5,6],
    ![0,0,2,4,4,5,5,7,7],
    ![0,1,2,3,4,5,6,7,8]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

-- [REPAIR] CONSERVATIVE_WEAKENING: isolate only the left diagram's
-- 1-distributivity conjunct at L301–302. Its failure suffices to refute
-- the conjunction. The right diagram is tested by claim_2, and the
-- remaining assertions for both diagrams are proved in claim_3.
def claim_1 : Prop := oneDist (Dot fig1)

-- [REPAIR] CLAUSE_SPLIT: prove 1-distributivity of the right diagram
-- in L301–302 separately. Its nondistributivity and join-reducible
-- top are included in claim_3. The left diagram is covered in claim_1.
def claim_2 : Prop := oneDist (Dot fig1star)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have e := h ⟨1⟩ ⟨7⟩ rfl ⟨3⟩
  exact (by decide : (3 : Fin 9) ≠ 1) (congrArg Dot.id e)

theorem prove_claim_2 : claim_2 := chart_1dist _ (by decide +kernel)

-- [REPAIR] CLAUSE_SPLIT: the two common properties of both diagrams
-- in L301–302 are grouped here. The 1-distributivity assertions
-- are separately evaluated by claim_1 and claim_2 above.
def claim_3 : Prop :=
  (¬distributive (Dot fig1) ∧ ¬J (⊤ : Dot fig1)) ∧
  (¬distributive (Dot fig1star) ∧ ¬J (⊤ : Dot fig1star))

theorem prove_claim_3 : claim_3 := by
  refine ⟨⟨fun d => refute_claim_1 (sufficient _ (Or.inl d)),
    fun j => refute_claim_1 (sufficient _ (Or.inr j))⟩,?_,?_⟩
  · intro d
    have e := d ⟨3⟩ ⟨1⟩ ⟨2⟩
    exact (by decide : (3 : Fin 9) ≠ 1) (congrArg Dot.id e)
  · intro j
    rcases j ⟨6⟩ ⟨7⟩ rfl with g|g
    · exact (by decide : (6 : Fin 9) ≠ 8) (congrArg Dot.id g)
    · exact (by decide : (7 : Fin 9) ≠ 8) (congrArg Dot.id g)

end Audit.A9802
