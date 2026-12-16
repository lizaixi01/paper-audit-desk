import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s53

abbrev BetaNat := Ultrafilter ℕ

def principalUltrafilter (n : ℕ) : BetaNat :=
  pure n

def closureSet (A : Set ℕ) : Set BetaNat :=
  { p | A ∈ p.toFilter.sets }

def betaTopology : TopologicalSpace BetaNat :=
  TopologicalSpace.generateFrom { s | ∃ A : Set ℕ, s = closureSet A }

def IsBetaExtension {K : Type*} [TopologicalSpace K] (f : ℕ → K) (F : BetaNat → K) : Prop :=
  @Continuous BetaNat K betaTopology _ F ∧ ∀ n : ℕ, F (principalUltrafilter n) = f n

def HasUltrafilterNeighborhoodProperty {K : Type*} [TopologicalSpace K] (f : ℕ → K) (p : BetaNat) (x : K) : Prop :=
  ∀ U : Set K, U ∈ nhds x → { n : ℕ | f n ∈ U } ∈ p.toFilter.sets

def claim_1 : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : ℕ → K),
    (∃! F : BetaNat → K, IsBetaExtension f F) ∧
    (∀ (p : BetaNat) (F : BetaNat → K), IsBetaExtension f F →
      HasUltrafilterNeighborhoodProperty f p (F p) ∧
      ∀ x : K, HasUltrafilterNeighborhoodProperty f p x → x = F p) ∧
    (∀ p : BetaNat, ∃! x : K, HasUltrafilterNeighborhoodProperty f p x)

end Audit.A3307s53
