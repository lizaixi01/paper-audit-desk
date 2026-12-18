import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s9

open scoped FirstOrder
open FirstOrder

def finiteRelational (L : FirstOrder.Language.{0,0}) : Prop :=
  (∀ n, IsEmpty (L.Functions n)) ∧ Finite (Σ n : ℕ, L.Relations n)

def totalOrderRelation {D : Type} (R : D → D → Prop) : Prop :=
  IsStrictTotalOrder D R ∨ IsLinearOrder D R

def ordered (L : FirstOrder.Language.{0,0}) (D : Type) [L.Structure D] : Prop :=
  ∃ r : L.Relations 2, totalOrderRelation (fun x y : D => FirstOrder.Language.Structure.RelMap r ![x,y])

def induced {L : FirstOrder.Language.{0,0}} {D : Type} [L.Structure D]
    (relational : ∀ n, IsEmpty (L.Functions n)) (A : Finset D) : L.Substructure D where
  carrier := (A : Set D)
  fun_mem := fun {n} f => (relational n).elim f

def homogeneous (L : FirstOrder.Language.{0,0}) (relational : ∀ n, IsEmpty (L.Functions n))
    (D : Type) [L.Structure D] : Prop :=
  ∀ (A B : Finset D) (e : induced relational A ≃[L] induced relational B),
    ∃ g : D ≃[L] D, ∀ x : A, g x.1 = (e x).1

def copyInside {L : FirstOrder.Language.{0,0}} {D : Type} [L.Structure D]
    (relational : ∀ n, IsEmpty (L.Functions n)) (A A' B : Finset D) : Prop :=
  A' ⊆ B ∧ Nonempty (induced relational A ≃[L] induced relational A')

def ramsey (L : FirstOrder.Language.{0,0}) (relational : ∀ n, IsEmpty (L.Functions n))
    (D : Type) [L.Structure D] : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (H A : Finset D), ∃ S : Finset D,
    ∀ color : {A' : Finset D // copyInside relational A A' S} → Fin k,
      ∃ H' : Finset D, copyInside relational H H' S ∧
        ∃ c : Fin k, ∀ A' : {B : Finset D // copyInside relational A B S},
          A'.val ⊆ H' → color A' = c

def reduct (T L : FirstOrder.Language.{0,0}) (D : Type) [T.Structure D] [L.Structure D] : Prop :=
  ∀ {n : ℕ} (r : T.Relations n), ∃ φ : L.Formula (Fin n),
    ∀ t : Fin n → D, FirstOrder.Language.Structure.RelMap r t ↔ φ.Realize t
def endomorphisms (T : FirstOrder.Language.{0,0}) (D : Type) [T.Structure D] : Set (D → D) :=
  {f | ∀ {n : ℕ} (r : T.Relations n) (t : Fin n → D),
    FirstOrder.Language.Structure.RelMap r t → FirstOrder.Language.Structure.RelMap r (fun i => f (t i))}

def closedMonoid {D : Type} (M : Set (D → D)) : Prop :=
  id ∈ M ∧ (∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M) ∧
    (∀ f : D → D, (∀ F : Finset D, ∃ g ∈ M, ∀ x ∈ F, g x = f x) → f ∈ M)

def minimalAbove {D : Type} (E M : Set (D → D)) : Prop :=
  closedMonoid E ∧ closedMonoid M ∧ E ⊂ M ∧
    ∀ B : Set (D → D), closedMonoid B → E ⊂ B → B ⊆ M → B = M

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (T L : FirstOrder.Language.{0,0}) (hT : finiteRelational T) (hL : finiteRelational L)
    (D : Type) [Countable D] [T.Structure D] [L.Structure D],
    reduct T L D → ordered L D → homogeneous L hL.1 D → ramsey L hL.1 D →
    let E := endomorphisms T D
    {B | minimalAbove E B}.Finite ∧
      ∀ M : Set (D → D), closedMonoid M → E ⊆ M →
        ∃ B : Set (D → D), minimalAbove E B ∧ B ⊆ M

end Audit.A3422s9
