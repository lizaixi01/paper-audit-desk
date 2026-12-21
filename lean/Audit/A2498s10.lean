import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s10

open Classical

noncomputable def vecSupport {F : Type} [Zero F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def hammingWt {F : Type} [Zero F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (vecSupport v).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (a b : Fin n → F),
    vecSupport b ⊆ vecSupport a ↔
      (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), (hammingWt (a + c • b) : ℤ)) =
        ((Fintype.card F : ℤ) - 1) * (hammingWt a : ℤ) - (hammingWt b : ℤ)

end Audit.A2498s10
