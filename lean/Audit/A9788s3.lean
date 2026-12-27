import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9788s3

def pIcc {L : Type*} [Preorder L] (a b : L) : Set L :=
  {x | a ≤ x ∧ x ≤ b}

def pIco {L : Type*} [Preorder L] (a b : L) : Set L :=
  {x | a ≤ x ∧ x < b}

def pIoc {L : Type*} [Preorder L] (a b : L) : Set L :=
  {x | a < x ∧ x ≤ b}

def pIoo {L : Type*} [Preorder L] (a b : L) : Set L :=
  {x | a < x ∧ x < b}

def pIncomp {L : Type*} [LE L] (x y : L) : Prop :=
  (¬ (x ≤ y)) ∧ (¬ (y ≤ x))

def pIncompSet {L : Type*} [LE L] (a : L) : Set L :=
  {x | pIncomp x a}

def IsInterior {L : Type*} [Lattice L] (interior : L → L) : Prop :=
  (∀ x : L, interior x ≤ x) ∧
  (∀ x y : L, interior (x ⊓ y) = interior x ⊓ interior y) ∧
  (∀ x : L, interior (interior x) = interior x)

def IsTNormOn {L : Type*} [Lattice L]
    (T : L → L → L) (a b : L) : Prop :=
  (∀ x y : L, x ∈ pIcc a b → y ∈ pIcc a b → T x y ∈ pIcc a b) ∧
  (∀ x y : L, x ∈ pIcc a b → y ∈ pIcc a b → T x y = T y x) ∧
  (∀ x y z : L, x ∈ pIcc a b → y ∈ pIcc a b → z ∈ pIcc a b →
    T (T x y) z = T x (T y z)) ∧
  (∀ x x' y : L, x ∈ pIcc a b → x' ∈ pIcc a b → y ∈ pIcc a b →
    x ≤ x' → T x y ≤ T x' y) ∧
  (∀ x y y' : L, x ∈ pIcc a b → y ∈ pIcc a b → y' ∈ pIcc a b →
    y ≤ y' → T x y ≤ T x y') ∧
  (∀ x : L, x ∈ pIcc a b → T b x = x)

def IsUninorm {L : Type*} [Lattice L]
    (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U x (U y z) = U (U x y) z) ∧
  (∀ x x' y : L, x ≤ x' → U x y ≤ U x' y) ∧
  (∀ x y y' : L, y ≤ y' → U x y ≤ U x y') ∧
  (∀ x : L, U e x = x)

def IsUmax0 {L : Type*} [Lattice L] [BoundedOrder L]
    (e : L) (U : L → L → L) : Prop :=
  IsUninorm e U ∧
  (∀ x y : L,
    x ∈ pIoo (⊥ : L) e → y ∉ pIcc (⊥ : L) e → U x y = y) ∧
  (∀ y : L,
    y ∉ pIcc (⊥ : L) e → U (⊥ : L) y = (⊥ : L))

def IsTh36Operation {L : Type*} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (int1 int2 : L → L) (U : L → L → L) : Prop :=
  ∀ x y : L,
    ((x ∈ pIoc (⊥ : L) e ∧ y ∈ pIoc (⊥ : L) e) → U x y = T x y) ∧
    (((x ∈ pIncompSet e ∨ x ∈ pIoc e (⊤ : L)) ∧ y = e) → U x y = x) ∧
    ((x = e ∧ (y ∈ pIncompSet e ∨ y ∈ pIoc e (⊤ : L))) → U x y = y) ∧
    ((x ∈ pIoo e (⊤ : L) ∧ y ∈ pIoo (⊥ : L) e) →
      U x y = int1 x ⊔ (x ⊓ e)) ∧
    ((x ∈ pIoo (⊥ : L) e ∧ y ∈ pIoo e (⊤ : L)) →
      U x y = int1 y ⊔ (y ⊓ e)) ∧
    ((x ∈ pIncompSet e ∧ y ∈ pIoo (⊥ : L) e) →
      U x y = int2 x ⊔ (x ⊓ e)) ∧
    ((x ∈ pIoo (⊥ : L) e ∧ y ∈ pIncompSet e) →
      U x y = int2 y ⊔ (y ⊓ e)) ∧
    ((x = (⊥ : L) ∨ y = (⊥ : L)) → U x y = (⊥ : L)) ∧
    ((¬ ((x ∈ pIoc (⊥ : L) e ∧ y ∈ pIoc (⊥ : L) e) ∨
         ((x ∈ pIncompSet e ∨ x ∈ pIoc e (⊤ : L)) ∧ y = e) ∨
         (x = e ∧ (y ∈ pIncompSet e ∨ y ∈ pIoc e (⊤ : L))) ∨
         (x ∈ pIoo e (⊤ : L) ∧ y ∈ pIoo (⊥ : L) e) ∨
         (x ∈ pIoo (⊥ : L) e ∧ y ∈ pIoo e (⊤ : L)) ∨
         (x ∈ pIncompSet e ∧ y ∈ pIoo (⊥ : L) e) ∨
         (x ∈ pIoo (⊥ : L) e ∧ y ∈ pIncompSet e) ∨
         (x = (⊥ : L) ∨ y = (⊥ : L)))) → U x y = (⊤ : L))

def claim_1 : Prop :=
  ∀ {L : Type*} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (int1 int2 : L → L) (U : L → L → L),
    e ≠ (⊥ : L) →
    e ≠ (⊤ : L) →
    IsTNormOn T (⊥ : L) e →
    IsInterior int1 →
    IsInterior int2 →
    (∀ x : L, x ∉ pIcc (⊥ : L) e → int2 x ≤ int1 x) →
    IsTh36Operation e T int1 int2 U →
    IsUninorm e U →
    (((∃ a : L, pIoo e (⊤ : L) ⊆ ({a} : Set L)) ∧
      (∃ b : L, pIncompSet e ⊆ ({b} : Set L))) ∨
     ((∀ x : L, x ∈ pIoo e (⊤ : L) →
        ∀ y : L, y ∈ pIoo e (⊤ : L) → pIncomp x y) ∧
      (∀ x : L, x ∈ pIncompSet e →
        ∀ y : L, y ∈ pIncompSet e → pIncomp x y))) →
    IsUmax0 e U

end Audit.A9788s3
