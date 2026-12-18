import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6820

/-- Adjacency in the exponential graph: distinct mappings phi and psi such that
phi x differs from psi y whenever x and y are adjacent in Gamma. The graph Gamma is
allowed to have loops, so it is encoded as a symmetric relation R. -/
def ExpAdj {V : Type*} {c : ℕ} (R : V → V → Prop) (φ ψ : V → Fin c) : Prop :=
  φ ≠ ψ ∧ ∀ x y : V, R x y → φ x ≠ ψ y

/-- A proper coloring of the exponential graph. -/
def ExpProper {V : Type*} {c : ℕ} (R : V → V → Prop) (Ψ : (V → Fin c) → Fin c) : Prop :=
  ∀ φ ψ : V → Fin c, ExpAdj R φ ψ → Ψ φ ≠ Ψ ψ

/-- A suited coloring assigns color i to the constant mapping with value i. -/
def Suited {V : Type*} {c : ℕ} (Ψ : (V → Fin c) → Fin c) : Prop :=
  ∀ i : Fin c, Ψ (fun _ => i) = i

/-- A color is v-robust when every mapping of that color takes the color value
somewhere in the closed neighborhood of v, i.e. at v itself or at a vertex related to v. -/
def Robust {V : Type*} {c : ℕ} (R : V → V → Prop) (Ψ : (V → Fin c) → Fin c)
    (v : V) (b : Fin c) : Prop :=
  ∀ φ : V → Fin c, Ψ φ = b → ∃ w : V, (w = v ∨ R w v) ∧ φ w = b

/-- The number of v-robust colors. -/
noncomputable def robustCount {V : Type*} {c : ℕ} (R : V → V → Prop)
    (Ψ : (V → Fin c) → Fin c) (v : V) : ℕ :=
  Nat.card {b : Fin c // Robust R Ψ v b}

/-- Claim 2 of the paper. The printed hypothesis is |V(G)| = n, and G is never
introduced in the paper; it is kept literally here: G is a finite nonempty graph on
its own vertex type W and n is the cardinality of W (no replacement by |V(Gamma)|).
Gamma is a finite graph with loops allowed, encoded as a symmetric relation R, and
c is a positive integer as fixed before the claim. -/
def claim_2 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop),
    (∀ x y : V, R x y → R y x) →
    ∀ {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W) (n : ℕ),
      n = Fintype.card W →
    ∀ {c : ℕ} (Ψ : (V → Fin c) → Fin c), 0 < c →
      ExpProper R Ψ → Suited Ψ →
      ∃ v : V, (c : ℝ) - (((n : ℝ) ^ 3 * (c : ℝ) ^ ((n : ℝ) - 1)) ^ ((n : ℝ)⁻¹)) ≤
        (robustCount R Ψ v : ℝ)

end Audit.A6820
