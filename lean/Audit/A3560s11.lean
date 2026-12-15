import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s11

abbrev Div (V : Type*) := V → ℤ

def degDiv (V : Type*) [Fintype V] (D : Div V) : ℤ :=
  ∑ v, D v

def laplacian (V : Type*) [Fintype V] (edges : V → V → ℕ) (f : V → ℤ) : Div V :=
  fun v => ∑ w, (edges v w : ℤ) * (f v - f w)

def linEquiv (V : Type*) [Fintype V] (edges : V → V → ℕ) (D E : Div V) : Prop :=
  ∃ f : V → ℤ, D - E = laplacian V edges f

def Qmat (V : Type*) [Fintype V] [DecidableEq V] (edges : V → V → ℕ) : Matrix V V ℚ :=
  fun i j => if i = j then ∑ k : V, (edges i k : ℚ) else -(edges i j : ℚ)

def isGenInv (V : Type*) [Fintype V] [DecidableEq V] (edges : V → V → ℕ) (L : Matrix V V ℚ) : Prop :=
  Qmat V edges * L * Qmat V edges = Qmat V edges

def energyPairing (V : Type*) [Fintype V] (L : Matrix V V ℚ) (D₁ D₂ : Div V) : ℚ :=
  ∑ i : V, ∑ j : V, (D₁ i : ℚ) * L i j * (D₂ j : ℚ)

def shiftedDiv (V : Type*) [Fintype V] [DecidableEq V] (q : V) (D : Div V) : Div V :=
  fun v => if v = q then D v - degDiv V D else D v

def b_q (V : Type*) [Fintype V] [DecidableEq V] (q : V) (L : Matrix V V ℚ) (D : Div V) : ℚ :=
  energyPairing V L (shiftedDiv V q (fun _ => 1)) (shiftedDiv V q D)

def outdeg (V : Type*) [Fintype V] [DecidableEq V] (edges : V → V → ℕ) (A : Finset V) (v : V) : ℕ :=
  ∑ w : V, if w ∈ A then 0 else edges v w

def isReduced (V : Type*) [Fintype V] [DecidableEq V] (edges : V → V → ℕ) (q : V) (D : Div V) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ D v) ∧
  ∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, D v < (outdeg V edges A v : ℤ)

def linSystemAt (V : Type*) [Fintype V] (edges : V → V → ℕ) (q : V) (D : Div V) : Set (Div V) :=
  {E | linEquiv V edges E D ∧ ∀ v : V, v ≠ q → 0 ≤ E v}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (edges : V → V → ℕ)
    (hsymm : ∀ u v : V, edges u v = edges v u)
    (hloops : ∀ v : V, edges v v = 0)
    (hconnected : ∀ u v : V, Relation.ReflTransGen (fun a b : V => 0 < edges a b) u v)
    (q : V)
    (L : Matrix V V ℚ)
    (hL : isGenInv V edges L)
    (D : Div V),
    isReduced V edges q D ↔
    (D ∈ linSystemAt V edges q D ∧
     ∀ D' : Div V, D' ∈ linSystemAt V edges q D → D' ≠ D →
       b_q V q L D < b_q V q L D')

end Audit.A3560s11
