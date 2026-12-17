import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Finset.Sort

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s19

open scoped TensorProduct

noncomputable def extWord (F : Type) [Field F] (s : Finset ℕ) :
    ExteriorAlgebra F (ℕ →₀ F) :=
  ((s.sort (· ≤ ·)).map (fun i => ExteriorAlgebra.ι F (Finsupp.single i (1 : F)))).prod

def claim_1 : Prop :=
  ∀ (F B : Type) [Field F] [CharZero F] [Ring B] [Algebra F B]
    (x y : B) (s t : Finset ℕ),
    (x ⊗ₜ[F] extWord F s) * (y ⊗ₜ[F] extWord F t) =
      if Disjoint s t then
        ((-1 : F)^((s ×ˢ t).filter (fun p => p.2 < p.1)).card) •
          ((x*y) ⊗ₜ[F] extWord F (s ∪ t))
      else 0

end Audit.A5891s19
