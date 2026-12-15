import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s15

def degOf (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (v : V) : Nat :=
  ∑ u, e u v

def outdegOf (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (A : Finset V) (v : V) : Nat :=
  ∑ u ∈ Finset.univ \ A, e v u

def chiOf (V : Type) [DecidableEq V] (A : Finset V) (v : V) : Int :=
  if v ∈ A then 1 else 0

def lapApply (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (f : V → Int) (v : V) : Int :=
  ∑ w, (e v w : Int) * (f v - f w)

def redLap (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q : V) :
    Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℚ :=
  fun u v => if (u : V) = (v : V) then (degOf V e (u : V) : ℚ) else -(e (u : V) (v : V) : ℚ)

noncomputable def genInvEntry (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q p v : V) : ℚ :=
  if hp : p ≠ q then
    if hv : v ≠ q then (redLap V e q)⁻¹ ⟨p, hp⟩ ⟨v, hv⟩
    else 0
  else 0

noncomputable def jFunction (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q p v : V) : ℚ :=
  genInvEntry V e q p v

def qReduced (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q : V) (D : V → Int) : Prop :=
  (∀ v, v ≠ q → 0 ≤ D v) ∧
    ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) →
      ∃ v ∈ A, D v < (outdegOf V e A v : Int)

noncomputable def stepOne (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q : V) (D : V → Int) : V → Int :=
  let coordinates : V → Int :=
    fun p => ⌊∑ w, genInvEntry V e q p w * (D w : ℚ)⌋
  fun v => D v - lapApply V e coordinates v

inductive PathExists (V : Type) (e : V → V → Nat) : V → V → Prop where
  | refl (v : V) : PathExists V e v v
  | step (u v w : V) : e u v ≠ 0 → PathExists V e v w → PathExists V e u w

inductive BorrowTraceFrom (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q : V) :
    (V → Int) → (V → Int) → Nat → Prop where
  | nil (D : V → Int) : BorrowTraceFrom V e q D D 0
  | cons (D E F : V → Int) (v : V) (k : Nat) :
      v ≠ q → D v < 0 →
      (∀ w, E w = D w + lapApply V e (chiOf V {v}) w) →
      BorrowTraceFrom V e q E F k → BorrowTraceFrom V e q D F (k + 1)

inductive FireTraceFrom (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat) (q : V) :
    (V → Int) → (V → Int) → Nat → Prop where
  | nil (D : V → Int) : FireTraceFrom V e q D D 0
  | cons (D E F : V → Int) (A : Finset V) (k : Nat) :
      A.Nonempty → (∀ v ∈ A, v ≠ q) →
      (∀ v ∈ A, (outdegOf V e A v : Int) ≤ D v) →
      (∀ w, E w = D w - lapApply V e (chiOf V A) w) →
      FireTraceFrom V e q E F k → FireTraceFrom V e q D F (k + 1)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (e : V → V → Nat),
    (∀ u v, e u v = e v u) →
    (∀ v, e v v = 0) →
    (∀ u v, PathExists V e u v) →
    ∀ (q : V) (D : V → Int),
      ∃ D₁ D₂ D₃ : V → Int, ∃ borrowingMoves firingMoves : Nat,
        D₁ = stepOne V e q D ∧
        BorrowTraceFrom V e q D₁ D₂ borrowingMoves ∧
        FireTraceFrom V e q D₂ D₃ firingMoves ∧
        qReduced V e q D₃ ∧
        ((borrowingMoves + firingMoves : Nat) : ℚ) <
          3 * ∑ v, ∑ p, jFunction V e q p v * (degOf V e v : ℚ)

end Audit.A3560s15
