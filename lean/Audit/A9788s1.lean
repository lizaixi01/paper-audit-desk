import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9788s1

open Classical

def Parallel {L : Type*} [Lattice L] (x y : L) : Prop :=
  (¬ x ≤ y) ∧ (¬ y ≤ x)

def Ie {L : Type*} [Lattice L] (e : L) : Set L :=
  {x | Parallel x e}

def IsInteriorOperator {L : Type*} [Lattice L] (int : L → L) : Prop :=
  (∀ x : L, int x ≤ x) ∧
  (∀ x y : L, int (x ⊓ y) = int x ⊓ int y) ∧
  (∀ x : L, int (int x) = int x)

def IsTNormOn {L : Type*} [Lattice L] (a b : L) (T : L → L → L) : Prop :=
  (∀ x y : L, x ∈ Set.Icc a b → y ∈ Set.Icc a b → T x y ∈ Set.Icc a b) ∧
  (∀ x y : L, x ∈ Set.Icc a b → y ∈ Set.Icc a b → T x y = T y x) ∧
  (∀ x y z : L, x ∈ Set.Icc a b → y ∈ Set.Icc a b → z ∈ Set.Icc a b →
    T x (T y z) = T (T x y) z) ∧
  (∀ x y z : L, x ∈ Set.Icc a b → y ∈ Set.Icc a b → z ∈ Set.Icc a b →
    x ≤ y → T x z ≤ T y z) ∧
  (∀ x y z : L, x ∈ Set.Icc a b → y ∈ Set.Icc a b → z ∈ Set.Icc a b →
    x ≤ y → T z x ≤ T z y) ∧
  (∀ x : L, x ∈ Set.Icc a b → T b x = x)

def IsUninorm {L : Type*} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U x (U y z) = U (U x y) z) ∧
  (∀ x y z : L, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z : L, x ≤ y → U z x ≤ U z y) ∧
  (∀ x : L, U e x = x)

noncomputable def th31U {L : Type*} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (int1 int2 : L → L) (x y : L) : L :=
  if (x ∈ Set.Icc (⊥ : L) e ∧ y ∈ Set.Icc (⊥ : L) e) then T x y
  else if ((x ∈ (Ie e ∪ Set.Ioo e (⊤ : L))) ∧ y = e) then x
  else if (x = e ∧ (y ∈ (Ie e ∪ Set.Ioo e (⊤ : L)))) then y
  else if (x ∈ Ie e ∧ y ∈ Set.Ico (⊥ : L) e) then int2 x ⊔ (x ⊓ e)
  else if (x ∈ Set.Ico (⊥ : L) e ∧ y ∈ Ie e) then int2 y ⊔ (y ⊓ e)
  else if (x ∈ Set.Ioo e (⊤ : L) ∧ y ∈ Set.Ico (⊥ : L) e) then int1 x ⊔ (x ⊓ e)
  else if (x ∈ Set.Ico (⊥ : L) e ∧ y ∈ Set.Ioo e (⊤ : L)) then int1 y ⊔ (y ⊓ e)
  else ⊤

def InUmaxStar {L : Type*} [Lattice L] [BoundedOrder L]
    (e : L) (U : L → L → L) : Prop :=
  IsUninorm e U ∧
  ∀ x y : L, x ∈ Set.Ico (⊥ : L) e → y ∈ Set.Ioc e (⊤ : L) → U x y = y

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (int1 int2 : L → L),
    e ≠ (⊥ : L) →
    e ≠ (⊤ : L) →
    IsTNormOn (⊥ : L) e T →
    IsInteriorOperator int1 →
    IsInteriorOperator int2 →
    (∀ x : L, x ∉ Set.Icc (⊥ : L) e → int2 x ≤ int1 x) →
    IsUninorm e (th31U e T int1 int2) →
    ((∃ x : L, Set.Ioo e (⊤ : L) ⊆ {x}) ∨
      (∀ x y : L, x ∈ Set.Ioo e (⊤ : L) → y ∈ Set.Ioo e (⊤ : L) → Parallel x y)) →
    InUmaxStar e (th31U e T int1 int2)

end Audit.A9788s1
