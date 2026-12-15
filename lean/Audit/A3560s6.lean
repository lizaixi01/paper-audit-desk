import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s6

structure MultiGraph (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → ℕ
  adj_symm : ∀ u v : V, adj u v = adj v u
  no_loops : ∀ v : V, adj v v = 0
  connected : ∀ u v : V, Relation.ReflTransGen (fun x y : V => adj x y ≠ 0) u v

def vertexDeg {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (v : V) : ℕ :=
  ∑ w : V, G.adj v w

def lapMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) : Matrix V V ℚ :=
  fun i j => if i = j then (vertexDeg G i : ℚ) else -(G.adj i j : ℚ)

def reducedLap {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (q : V) :
    Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℚ :=
  (lapMatrix G).submatrix Subtype.val Subtype.val

noncomputable def genInvQ {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (q : V) :
    Matrix V V ℚ :=
  fun p v =>
    if h : p = q then 0
    else if h' : v = q then 0
    else (reducedLap G q)⁻¹ ⟨p, h⟩ ⟨v, h'⟩

noncomputable def jFun {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (q p v : V) : ℚ :=
  genInvQ G q p v

def lapOp {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (f : V → ℚ) : V → ℚ :=
  fun v => ∑ w : V, (G.adj v w : ℚ) * (f v - f w)

def divDeg {V : Type*} [Fintype V] [DecidableEq V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

def qShift {V : Type*} [Fintype V] [DecidableEq V] (q : V) (D : V → ℤ) : V → ℚ :=
  fun v => (D v : ℚ) - (divDeg D : ℚ) * (if v = q then 1 else 0)

noncomputable def energyPairing {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (q : V)
    (D E : V → ℤ) : ℚ :=
  ∑ p : V, ∑ v : V, qShift q D p * genInvQ G q p v * qShift q E v

noncomputable def bFun {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (q : V)
    (D : V → ℤ) : ℚ :=
  energyPairing G q (fun _ => (1 : ℤ)) D

def gDefining {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V) (q : V)
    (g : V → ℚ) : Prop :=
  lapOp G g = (fun v => 1 - (Fintype.card V : ℚ) * (if v = q then 1 else 0)) ∧ g q = 0

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : MultiGraph V) (q : V) (g : V → ℚ),
    gDefining G q g →
    (∀ v : V, g v = ∑ p : V, jFun G q p v) ∧
    (∀ D : V → ℤ, bFun G q D = ∑ v : V, g v * (D v : ℚ)) ∧
    (∀ D : V → ℤ, bFun G q D = ∑ v : V, ∑ p : V, jFun G q p v * (D v : ℚ)) ∧
    (∀ D : V → ℤ, (∀ v : V, v ≠ q → 0 ≤ D v) → 0 ≤ bFun G q D)

end Audit.A3560s6
