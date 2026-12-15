import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s49

open Finset BigOperators Filter Topology

noncomputable def ksub (n k : ℕ) : Finset (Finset ℕ) := (Icc 1 n).powersetCard k

noncomputable def δd (n d : ℕ) (ℱ : Finset (Finset ℕ)) : ℝ :=
  ⨅ S ∈ ksub n d, ((ℱ.filter (fun F => S ⊆ F)).card : ℝ)

noncomputable def νstar (n : ℕ) (ℱ : Finset (Finset ℕ)) : ℝ :=
  sSup {r : ℝ | ∃ w : Finset ℕ → ℝ, (∀ F, 0 ≤ w F) ∧ (∀ F, F ∉ ℱ → w F = 0) ∧
    (∀ v ∈ Icc 1 n, ∑ F ∈ ℱ.filter (fun F => v ∈ F), w F ≤ 1) ∧ r = ∑ F ∈ ℱ, w F}

noncomputable def mstar_d (n k d s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ℱ : Finset (Finset ℕ), ℱ ⊆ ksub n k ∧ νstar n ℱ < (s : ℝ) + 1 ∧
    r = δd n d ℱ}

noncomputable def cstar (x : ℝ) (ε : ℝ) (k d : ℕ) : ℝ :=
  limsup (fun n : ℕ =>
    mstar_d n k d (Nat.floor ((x + ε) * (n : ℝ))) / (Nat.choose (n - d) (k - d) : ℝ)) atTop

noncomputable def Nexp (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (1.1 : ℝ))

def claim_1 : Prop :=
  ∀ k d : ℕ, 1 ≤ d → d ≤ k - 1 → ∀ x : ℝ, 0 < x → x < 1 / (k : ℝ) → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, ∃ e₁ e₂ : ℕ → ℝ,
      Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
      ∀ n ≥ n₀, ∀ ℱ : Finset (Finset ℕ), ℱ ⊆ ksub n k →
        (cstar x ε k d + ε) * (Nat.choose (n - d) (k - d) : ℝ) < δd n d ℱ →
        ∃ R : ℕ → Finset ℕ,
          (∀ i, i < Nexp n → R i ⊆ Icc 1 n) ∧
          (∀ v ∈ Icc 1 n,
            (((range (Nexp n)).filter (fun i => v ∈ R i)).card : ℝ) =
              (1 + e₁ n) * (n : ℝ) ^ (0.2 : ℝ)) ∧
          (∀ u ∈ Icc 1 n, ∀ v ∈ Icc 1 n, u ≠ v →
            (((range (Nexp n)).filter (fun i => u ∈ R i ∧ v ∈ R i)).card) ≤ 2) ∧
          (∀ F ∈ ℱ, (((range (Nexp n)).filter (fun i => F ⊆ R i)).card) ≤ 1) ∧
          (∀ i, i < Nexp n →
            ((R i).card : ℝ) = (1 + e₂ n) * (n : ℝ) ^ (0.1 : ℝ)) ∧
          (∀ i, i < Nexp n →
            (cstar x ε k d + ε / 2) * (Nat.choose ((R i).card - d) (k - d) : ℝ) ≤
              δd n d (ℱ.filter (fun F => F ⊆ R i)))

end Audit.A3526s49
