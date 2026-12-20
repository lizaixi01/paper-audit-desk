import Mathlib.RingTheory.AdjoinRoot

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5956s2

open Polynomial

noncomputable def coeffDistance {F : Type} [Field F] (n : ℕ)
    (f g : Polynomial F) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => f.coeff i ≠ g.coeff i).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (ξ : Fˣ),
    Subgroup.closure ({ξ} : Set Fˣ) = ⊤ →
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fˣ),
      Subgroup.closure ({lam, ξ ^ n} : Set Fˣ) =
        Subgroup.closure ({mu, ξ ^ n} : Set Fˣ) →
      ∃ (k : ℕ) (a : Fˣ), 0 < k ∧ k < n ∧ Nat.Coprime k n ∧
        a ^ n * lam = mu ^ k ∧
        (let src : Polynomial F := X ^ n - C ((mu : F) ^ k)
         let dst : Polynomial F := X ^ n - C (lam : F)
         let substPoly : Polynomial F := C (a : F) * X
         ∃ e : AdjoinRoot src ≃ₐ[F] AdjoinRoot dst,
           (∀ f : Polynomial F,
             e (AdjoinRoot.mk src f) = AdjoinRoot.mk dst (f.comp substPoly)) ∧
           (∀ f g : Polynomial F, f.natDegree < n → g.natDegree < n →
             coeffDistance n (f.comp substPoly) (g.comp substPoly) =
               coeffDistance n f g))

end Audit.A5956s2
