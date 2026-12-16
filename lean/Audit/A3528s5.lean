import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s5

noncomputable def adjacency {V : Type*} (X : SimpleGraph V) : Matrix V V ℝ :=
  fun a b => @ite ℝ (X.Adj a b) (Classical.propDecidable _) 1 0

def associationScheme {n d : ℕ}
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A 0 = 1 ∧
  (∀ i, Matrix.transpose (A i) = A i) ∧
  (∀ i a b, A i a b = 0 ∨ A i a b = 1) ∧
  (∑ i, A i) = Matrix.of (fun _ _ => (1 : ℝ)) ∧
  ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    ∀ i j, A i * A j = ∑ k, (p i j k : ℝ) • A k

def belongsToScheme {n d : ℕ} (X : SimpleGraph (Fin n))
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  adjacency X ∈ Submodule.span ℝ (Set.range A)

noncomputable def quantumWalk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (A ^ k)

def perfectStateTransfer {n : ℕ} (X : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∃ τ : ℝ, ∃ lam : ℂ,
    Matrix.mulVec (quantumWalk ((adjacency X).map (algebraMap ℝ ℂ)) τ)
      (Pi.single u (1 : ℂ)) = lam • Pi.single v (1 : ℂ)

def hasIntegerEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ θ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot θ →
    ∃ z : ℤ, (z : ℂ) = θ

def claim_1 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n))
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ),
    associationScheme A → belongsToScheme X A →
    perfectStateTransfer X → hasIntegerEigenvalues (adjacency X)

end Audit.A3528s5
