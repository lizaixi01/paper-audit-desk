import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s4

noncomputable def spanDim (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    (s : Set K) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) s)

def genericMatrix (p q r : ℕ) (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (σ : Fin k ↪ Fin q) (τ : Fin k ↪ Fin r), (M.submatrix σ τ).det ≠ 0

def rSubsets (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard r

def cliqueImage (q r n : ℕ) (φ : Fin q → Fin n) : Finset (Finset (Fin n)) :=
  (Finset.image φ Finset.univ).powersetCard r

def cliqueSet (q r n : ℕ) (G : Finset (Fin n) → ℕ) :
    Set (Finset (Finset (Fin n))) :=
  {Q' | ∃ φ : Fin q → Fin n, Function.Injective φ ∧
      Q' = cliqueImage q r n φ ∧ ∀ e ∈ Q', G e > 0}

noncomputable def colourSet (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    (n r z : ℕ) (f : Fin z → (Fin n → K)) (e : Finset (Fin n)) : Set (Fin z) :=
  {j | spanDim p K ((f j) '' (e : Set (Fin n))) = r}

def claim_1 : Prop :=
  ∀ (q r n p a z : ℕ) (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    [Fact (Nat.Prime p)] (M : Matrix (Fin q) (Fin r) (ZMod p))
    (f : Fin z → (Fin n → K)) (G : Finset (Fin n) → ℕ) (φ : Fin q → Fin n)
    (y : Fin r → K) (e : Finset (Fin n)) (j : Fin z),
    1 ≤ r → r < q →
    2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    p ^ a < n * p ^ 2 → n * p ≤ p ^ a →
    z = 2 ^ (50 * q ^ 3) →
    Fintype.card K = p ^ a →
    genericMatrix p q r M →
    (∀ j : Fin z, Function.Injective (f j)) →
    Function.Injective φ →
    cliqueImage q r n φ ∈ cliqueSet q r n G →
    e ∈ cliqueImage q r n φ →
    j ∈ colourSet p K n r z f e →
    (∀ i : Fin q, φ i ∈ e → f j (φ i) = ((M.map (algebraMap (ZMod p) K)).mulVec y) i) →
    (∀ e' ∈ cliqueImage q r n φ, j ∈ colourSet p K n r z f e') ∧
    Function.Injective ((M.map (algebraMap (ZMod p) K)).mulVec y)

end Audit.A3551s4
