import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s51

open Matrix

noncomputable def monomial {I : Type} [Fintype I] (V : I → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i, Matrix (V i) (V i) ℂ) (k : I → ℕ) :
      Matrix (∀ i, V i) (∀ i, V i) ℂ :=
  Matrix.of fun u v => ∏ i, (A i ^ k i) (u i) (v i)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (V : I → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (A : ∀ i, Matrix (V i) (V i) ℂ)
    (q : ℕ) (p : Fin q → I → ℕ),
      (∀ a b, monomial V A (p a) * monomial V A (p b) =
        monomial V A (p b) * monomial V A (p a)) ∧
      ∃ (U : (Matrix (∀ i, V i) (∀ i, V i) ℂ)ˣ) (z : Fin q → (∀ i, V i) → ℂ),
        (∀ a, (U : Matrix _ _ ℂ) * monomial V A (p a) * (↑(U⁻¹) : Matrix _ _ ℂ) = Matrix.diagonal (z a)) ∧
        (U : Matrix _ _ ℂ) * (∑ a, monomial V A (p a)) * (↑(U⁻¹) : Matrix _ _ ℂ) =
          Matrix.diagonal (fun u => ∑ a, z a u)

end Audit.A3636s51
