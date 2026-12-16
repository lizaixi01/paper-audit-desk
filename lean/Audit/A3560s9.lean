import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s9

structure GraphData (V : Type*) where
  adj : V → V → ℕ
  symm : ∀ u v, adj u v = adj v u
  no_loops : ∀ v, adj v v = 0

def laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) : Matrix V V ℚ :=
  fun i j => if i = j then ∑ w : V, (G.adj i w : ℚ) else -(G.adj i j : ℚ)

def outdeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) (v : V) (A : Finset V) : ℕ :=
  ∑ w ∈ Aᶜ, G.adj v w

def deg {V : Type*} [Fintype V] (D : V → ℤ) : ℤ := ∑ v : V, D v

def laplacianOp {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) (f : V → ℤ) (v : V) : ℤ :=
  ∑ w : V, (G.adj v w : ℤ) * (f v - f w)

def linEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) (D E : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v : V, E v - D v = laplacianOp G f v

def isReduced {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) (q : V) (D : V → ℤ) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ D v) ∧
  (∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) →
    ∃ v ∈ A, D v < (outdeg G v A : ℤ))

def Dset {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) (q : V) (D : V → ℤ) : Set (V → ℤ) :=
  {E | linEq G D E ∧ ∀ v : V, v ≠ q → 0 ≤ E v}

def energyPair {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℚ) (D₁ D₂ : V → ℤ) : ℚ :=
  ∑ i : V, ∑ j : V, (D₁ i : ℚ) * L i j * (D₂ j : ℚ)

def qEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (q : V) (L : Matrix V V ℚ) (D : V → ℤ) : ℚ :=
  let d := deg D
  let D₀ : V → ℤ := fun v => D v - if v = q then d else 0
  energyPair L D₀ D₀

def isConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : GraphData V) : Prop :=
  ∀ u v : V, ∃ n : ℕ, ∃ path : ℕ → V,
    path 0 = u ∧ path n = v ∧
    ∀ i, i < n → G.adj (path i) (path (i + 1)) > 0

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V],
  ∀ (G : GraphData V),
  isConnected G →
  ∀ (L : Matrix V V ℚ), laplacian G * L * laplacian G = laplacian G →
  ∀ (q : V),
  ∀ (D : V → ℤ),
  isReduced G q D ↔
  (D ∈ Dset G q D ∧
   ∀ D' : V → ℤ, D' ∈ Dset G q D → D' ≠ D →
     qEnergy q L D < qEnergy q L D')

end Audit.A3560s9
