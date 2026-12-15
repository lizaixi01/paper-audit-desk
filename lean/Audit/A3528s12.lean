import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s12

noncomputable def DistMat {V : Type*} (G : SimpleGraph V) (i : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v => if G.dist u v = i then (1 : ℝ) else 0

def DistRegGraph {V : Type*} [Nonempty V] (d : ℕ) (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  (∀ u v : V, G.dist u v ≤ d) ∧
  (∃ u v : V, G.dist u v = d) ∧
  ∃ b c : ℕ → ℕ, ∀ (u v : V) (i : ℕ), G.dist u v = i →
    Nat.card {w : V // G.Adj v w ∧ G.dist u w = i - 1} = c i ∧
    Nat.card {w : V // G.Adj v w ∧ G.dist u w = i + 1} = b i

def IsAssocScheme {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ)
    (A : Fin (d + 1) → Matrix V V ℝ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ) : Prop :=
  A 0 = 1 ∧
  (∀ i : Fin (d + 1), ∀ a b : V, A i a b = A i b a) ∧
  ((∑ i : Fin (d + 1), A i) = (Matrix.of fun _ _ => (1 : ℝ))) ∧
  (∀ i : Fin (d + 1), ∀ a b : V, A i a b = 0 ∨ A i a b = 1) ∧
  ∀ i j : Fin (d + 1), A i * A j = ∑ k : Fin (d + 1), (p i j k : ℝ) • A k

def IsMetricScheme {d : ℕ} (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ) : Prop :=
  (∀ i j k : Fin (d + 1), p i j k ≠ 0 → k.val ≤ i.val + j.val) ∧
  ∀ i j : Fin (d + 1), ∀ h : i.val + j.val ≤ d,
    p i j ⟨i.val + j.val, Nat.lt_succ_of_le h⟩ ≠ 0

def oneFin (d : ℕ) : Fin (d + 1) :=
  ⟨1 % (d + 1), Nat.mod_lt _ (Nat.zero_lt_succ d)⟩

def IsPPolynomialScheme {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ)
    (A : Fin (d + 1) → Matrix V V ℝ) : Prop :=
  ∃ (E : Fin (d + 1) → Matrix V V ℝ) (Pmat Qmat : Fin (d + 1) → Fin (d + 1) → ℝ),
    (∀ j : Fin (d + 1), E j ≠ 0) ∧
    (∀ j k : Fin (d + 1), E j * E k = if j = k then E j else 0) ∧
    (∑ j : Fin (d + 1), E j) = 1 ∧
    (∀ j : Fin (d + 1), ∀ a b : V, E j a b = E j b a) ∧
    (∀ i : Fin (d + 1), A i = ∑ j : Fin (d + 1), Pmat j i • E j) ∧
    (∀ j : Fin (d + 1), E j = ((Fintype.card V : ℝ)⁻¹) • ∑ i : Fin (d + 1), Qmat i j • A i) ∧
    ∀ k : Fin (d + 1), ∃ poly : Polynomial ℝ, poly.natDegree = k.val ∧
      ∀ i : Fin (d + 1), Pmat k i = poly.eval (Pmat i (oneFin d))

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ)
    (A : Fin (d + 1) → Matrix V V ℝ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ),
    IsAssocScheme d A p →
    ((IsMetricScheme p ↔ IsPPolynomialScheme d A) ∧
      (IsPPolynomialScheme d A ↔
        ∃ G : SimpleGraph V, DistRegGraph d G ∧ ∀ i : Fin (d + 1), DistMat G i.val = A i))

end Audit.A3528s12
