import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s17

open scoped TensorProduct

noncomputable def wordDim (F : Type) [Field F] {A I : Type} [Ring A] [Algebra F A]
    (g : I → A) (n : ℕ) : ℕ :=
  Module.finrank F (Submodule.span F {x | ∃ w : List I,
    1 ≤ w.length ∧ w.length ≤ n ∧ x = (w.map g).prod})

def claim_1 : Prop :=
  ∀ (F W L : Type) [Field F] [CharZero F] [Ring W] [Algebra F W]
    [Ring L] [Algebra F L] (k l s m : ℕ), l ≤ k → 0 < s →
    ∀ (b : Module.Basis (Fin m) F W)
      (J : Fin ((k+l)*s) → Finset (Fin m)) (u : Fin ((k+l)*s) → L),
    let g := fun j : Fin ((k+l)*s) =>
      ∑ i ∈ J j, b i ⊗ₜ[F] (MvPolynomial.X (j,i) : MvPolynomial (Fin ((k+l)*s) × Fin m) F)
    (∀ (w : List (Fin ((k+l)*s)) →₀ F),
      (∀ i ∈ w.support, i ≠ []) →
      w.sum (fun i a => a • (i.map g).prod) = 0 →
      w.sum (fun i a => a • (i.map u).prod) = 0) →
    ∃ (C : ℝ) (t : ℕ), 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      wordDim F u n ≤ wordDim F g n ∧
      wordDim F g n ≤ m*(n+(k+l)*s)^((k+l)*s*m) ∧
      (m : ℝ)*((n : ℝ)+↑((k+l)*s))^((k+l)*s*m) ≤ C * (n : ℝ)^t

end Audit.A5891s17
