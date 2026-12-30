import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s18

def IsFolner (Φ : PNat → Finset PNat) : Prop :=
  (∀ N : PNat, (Φ N).Nonempty) ∧
    ∀ m : PNat,
      Filter.Tendsto
        (fun N : PNat =>
          ((((Φ N).image (fun n => n + m) \ Φ N) ∪
              (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ) /
            ((Φ N).card : ℝ))
        Filter.atTop (nhds (0 : ℝ))

def IsSubsequence (Ψ Φ : PNat → Finset PNat) : Prop :=
  ∃ σ : PNat → PNat, StrictMono σ ∧ ∀ N : PNat, Ψ N = Φ (σ N)

def EventuallyAgreesWithSubseq (Ψ Φ : PNat → Finset PNat) : Prop :=
  ∃ Ξ : PNat → Finset PNat, IsSubsequence Ξ Φ ∧ ∃ N₀ : PNat, ∀ N : PNat, N₀ ≤ N → Ψ N = Ξ N

noncomputable def besicovitchSq (Φ : PNat → Finset PNat) (f : PNat → ℂ) : ENNReal :=
  sInf { a : ENNReal | ∃ M : PNat, ∀ N : PNat, M ≤ N →
    ENNReal.ofReal (((Φ N).card : ℝ)⁻¹ * (Φ N).sum (fun n => ‖f n‖ ^ (2 : ℕ))) ≤ a }

noncomputable def besicovitchNorm (Φ : PNat → Finset PNat) (f : PNat → ℂ) : ENNReal :=
  ENNReal.rpow (besicovitchSq Φ f) ((1 : ℝ) / 2)

def L2 (Φ : PNat → Finset PNat) : Set (PNat → ℂ) :=
  { f : PNat → ℂ | besicovitchNorm Φ f < ⊤ }

def InnerProdExists (Φ : PNat → Finset PNat) (f h : PNat → ℂ) : Prop :=
  ∃ L : ℂ,
    Filter.Tendsto
      (fun N : PNat => ((Φ N).card : ℂ)⁻¹ * (Φ N).sum (fun n => f n * star (h n)))
      Filter.atTop (nhds L)

def IsProjectionFamily
    (U : (Φ : PNat → Finset PNat) → IsFolner Φ → Set (PNat → ℂ)) : Prop :=
  (∀ (Φ : PNat → Finset PNat) (hΦ : IsFolner Φ),
    U Φ hΦ ⊆ L2 Φ ∧
      (fun _ : PNat => (0 : ℂ)) ∈ U Φ hΦ ∧
      (∀ u ∈ U Φ hΦ, ∀ v ∈ U Φ hΦ, (fun n => u n + v n) ∈ U Φ hΦ) ∧
      (∀ (c : ℂ) (u : PNat → ℂ), u ∈ U Φ hΦ → (fun n => c * u n) ∈ U Φ hΦ)) ∧
    (∀ (Φ : PNat → Finset PNat) (hΦ : IsFolner Φ),
      (∀ c : ℂ, (fun _ : PNat => c) ∈ U Φ hΦ) ∧
        (∀ u ∈ U Φ hΦ, (fun n => star (u n)) ∈ U Φ hΦ)) ∧
    (∀ (Φ : PNat → Finset PNat) (hΦ : IsFolner Φ),
      ∀ u ∈ U Φ hΦ, ∀ v ∈ U Φ hΦ, InnerProdExists Φ u v) ∧
    (∀ (Φ : PNat → Finset PNat) (hΦ : IsFolner Φ),
      ∀ u ∈ U Φ hΦ, ∀ v ∈ U Φ hΦ,
        (∀ n : PNat, (u n).im = 0) →
        (∀ n : PNat, (v n).im = 0) →
        (fun n => ((max (u n).re (v n).re : ℝ) : ℂ)) ∈ U Φ hΦ) ∧
    (∀ (Φ : PNat → Finset PNat) (hΦ : IsFolner Φ),
      ∀ g ∈ L2 Φ,
        (∀ ε : ℝ, 0 < ε →
          ∃ u ∈ U Φ hΦ, besicovitchNorm Φ (fun n => g n - u n) < ENNReal.ofReal ε) →
        g ∈ U Φ hΦ) ∧
    (∀ (Φ Ψ : PNat → Finset PNat) (hΦ : IsFolner Φ) (hΨ : IsFolner Ψ),
      EventuallyAgreesWithSubseq Ψ Φ → U Φ hΦ ⊆ U Ψ hΨ)

def claim_1 : Prop :=
  ∀ (U : (Φ : PNat → Finset PNat) → IsFolner Φ → Set (PNat → ℂ)),
    IsProjectionFamily U →
    ∀ (Φ : PNat → Finset PNat) (hΦ : IsFolner Φ) (f : PNat → ℂ),
      f ∈ L2 Φ →
      ∃ (Ψ : PNat → Finset PNat) (hΨ : IsFolner Ψ),
        IsSubsequence Ψ Φ ∧ ∀ u ∈ U Ψ hΨ, InnerProdExists Ψ f u

end Audit.A3307s18
