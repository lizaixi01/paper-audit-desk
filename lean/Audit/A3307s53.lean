import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s53

def claim_1 : Prop :=
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : ℕ → K),
    (∃! βf : Ultrafilter ℕ → K, Continuous βf ∧ ∀ n : ℕ, βf (pure n : Ultrafilter ℕ) = f n) ∧
    (∀ (βf : Ultrafilter ℕ → K), Continuous βf → (∀ n : ℕ, βf (pure n : Ultrafilter ℕ) = f n) →
      ∀ (p : Ultrafilter ℕ) (x : K),
        x = βf p ↔ ∀ U : Set K, U ∈ nhds x → { n : ℕ | f n ∈ U } ∈ p)

end Audit.A3307s53
