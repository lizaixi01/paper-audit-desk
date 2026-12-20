import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s4

open Classical
def generic {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (i : Fin k ↪ Fin q) (j : Fin k ↪ Fin r),IsUnit (M.submatrix i j).det
noncomputable def dimSpan (p : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K] (S : Finset K) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set K))
def claim_1 : Prop :=
  ∀ q r n a p : ℕ,1≤r → r<q →
    Nat.Prime p → 2^(8*q)<p → p<2^(9*q) → 2≤a → p^(a-2)<n → n≤p^(a-1) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    letI := Classical.decEq K
    Module.finrank (ZMod p) K=a →
      ∀ M : Matrix (Fin q) (Fin r) (ZMod p),generic M →
      ∀ f : Fin n → K,Function.Injective f →
      ∀ (φ : Fin q ↪ Fin n) (I : Finset (Fin q)),I.card=r →
      ∀ y : Fin r → K,
        let v := (M.map (algebraMap (ZMod p) K)).mulVec y
        dimSpan p ((I.image φ).image f)=r →
        (∀ i∈I,f (φ i)=v i) →
        (∀ I'∈Finset.powersetCard r (Finset.univ : Finset (Fin q)),
          dimSpan p ((I'.image φ).image f)=r) ∧ Function.Injective v

end Audit.A3551s4
