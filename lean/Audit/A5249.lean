import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5249

-- Paper 1502.07943v1: Non-stochastic Best Arm Identification and Hyperparameter Optimization
-- Pointwise smallest non-increasing envelope gamma_i(t) for t >= 1, satisfying |l(t) - nu| <= gamma_i(t)
noncomputable def armGamma (l : ℕ → ℝ) (nu : ℝ) (t : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ tau : ℕ, max 1 t ≤ tau ∧ r = |l tau - nu| }

-- Maximum envelope bar_gamma(t) = max_{i in Fin n} gamma_i(t)
noncomputable def gammaBar {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i => armGamma (l i) (nu i) t)

-- Inverse envelope bar_gamma^{-1}(alpha) = min { t in N_{>=1} : bar_gamma(t) <= alpha }
noncomputable def gammaBarInv {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ) (alpha : ℝ) : ℕ :=
  sInf { t : ℕ | 1 ≤ t ∧ gammaBar hn l nu t ≤ alpha }

-- Cumulative pulls R_k = sum_{j=0}^k floor(B / (|S_j| * ceil(log_2 n))) in Successive Halving
def shCumPulls {n : ℕ} (B : ℕ) (S : ℕ → Finset (Fin n)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), B / ((S j).card * Nat.clog 2 n)

-- Valid execution of the Successive Halving algorithm (Figure 2, as printed)
def IsSHRun {n : ℕ} (hn : 2 ≤ n) (l : Fin n → ℕ → ℝ) (B : ℕ) (S : ℕ → Finset (Fin n)) : Prop :=
  S 0 = Finset.univ ∧
  ∀ k : ℕ, k < Nat.clog 2 n →
    ∃ (hcard : 2 ≤ (S k).card) (sigma : Fin (S k).card ≃ S k),
      (∀ a b : Fin (S k).card, a ≤ b →
        l (sigma a).1 (shCumPulls B S k) ≤ l (sigma b).1 (shCumPulls B S k)) ∧
      S (k + 1) = (S k).filter (fun i =>
        l i (shCumPulls B S k) ≤
          l (sigma ⟨(S k).card / 2 - 1, by omega⟩).1 (shCumPulls B S k))

-- Output of the uniform budget allocation strategy: argmin_i l_{i, B/n}
def IsUniformOutput {n : ℕ} (l : Fin n → ℕ → ℝ) (B : ℕ) (out : Fin n) : Prop :=
  ∀ j : Fin n, l out (B / n) ≤ l j (B / n)

-- Theorem 1 (adaptive)
def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ),
    (∀ i : Fin n, Filter.Tendsto (l i) Filter.atTop (nhds (nu i))) →
    nu ⟨0, by omega⟩ < nu ⟨1, by omega⟩ →
    Monotone nu →
    let hn0 : 0 < n := by omega
    let nonBest : Finset (Fin n) := Finset.univ.filter (fun i => 0 < i.val)
    let hnb : nonBest.Nonempty := ⟨⟨1, by omega⟩, by simp [nonBest]⟩
    let z : ℕ :=
      2 * Nat.clog 2 n *
        nonBest.sup' hnb (fun i =>
          (i.val + 1) * (1 + gammaBarInv hn0 l nu ((nu i - nu ⟨0, hn0⟩) / 2)))
    let zUpper : ℕ :=
      2 * Nat.clog 2 n *
        (n + ∑ i ∈ nonBest, gammaBarInv hn0 l nu ((nu i - nu ⟨0, hn0⟩) / 2))
    z ≤ zUpper ∧
    ∀ B : ℕ, z < B →
      ∃ S : ℕ → Finset (Fin n), IsSHRun hn l B S ∧ S (Nat.clog 2 n) = {⟨0, hn0⟩}

-- Theorem 2 (nonadaptive: Uniform strategy -- sufficiency)
def claim_2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ),
    (∀ i : Fin n, Filter.Tendsto (l i) Filter.atTop (nhds (nu i))) →
    nu ⟨0, by omega⟩ < nu ⟨1, by omega⟩ →
    Monotone nu →
    let hn0 : 0 < n := by omega
    let nonBest : Finset (Fin n) := Finset.univ.filter (fun i => 0 < i.val)
    let hnb : nonBest.Nonempty := ⟨⟨1, by omega⟩, by simp [nonBest]⟩
    let z : ℕ :=
      nonBest.sup' hnb (fun i =>
        n * gammaBarInv hn0 l nu ((nu i - nu ⟨0, hn0⟩) / 2))
    ∀ B : ℕ, n ∣ B → z < B →
      ∀ out : Fin n, IsUniformOutput l B out → out = ⟨0, hn0⟩

-- Theorem 3 (nonadaptive_necessity: Uniform strategy -- necessity)
def claim_3 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (B : ℕ), n ∣ B → n ≤ B →
    ∀ (nu : Fin n → ℝ),
      nu ⟨0, by omega⟩ < nu ⟨1, by omega⟩ →
      Monotone nu →
      let hn0 : 0 < n := by omega
      let nonBest : Finset (Fin n) := Finset.univ.filter (fun i => 0 < i.val)
      let hnb : nonBest.Nonempty := ⟨⟨1, by omega⟩, by simp [nonBest]⟩
      ∃ l : Fin n → ℕ → ℝ,
        (∀ i : Fin n, Filter.Tendsto (l i) Filter.atTop (nhds (nu i))) ∧
        (B < nonBest.sup' hnb (fun i =>
            n * gammaBarInv hn0 l nu ((nu i - nu ⟨0, hn0⟩) / 2)) →
          ∃ out : Fin n, IsUniformOutput l B out ∧ out ≠ ⟨0, hn0⟩)

-- Theorem 4 (thm:prettygood: A pretty good arm)
def claim_4 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (B : ℕ) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ),
    (∀ i : Fin n, Filter.Tendsto (l i) Filter.atTop (nhds (nu i))) →
    (∀ i : Fin n, nu ⟨0, by omega⟩ ≤ nu i) →
    let hn0 : 0 < n := by omega
    (n * Nat.clog 2 n ≤ B →
      ∀ (S : ℕ → Finset (Fin n)) (iSH : Fin n),
        IsSHRun hn l B S → S (Nat.clog 2 n) = {iSH} →
        nu iSH - nu ⟨0, hn0⟩ ≤
          (Nat.clog 2 n : ℝ) * 2 * gammaBar hn0 l nu (B / (n * Nat.clog 2 n))) ∧
    (n ∣ B → n ≤ B →
      ∀ iU : Fin n, IsUniformOutput l B iU →
        nu iU - nu ⟨0, hn0⟩ ≤
          l iU (B / n) - l ⟨0, hn0⟩ (B / n) + 2 * gammaBar hn0 l nu (B / n) ∧
        l iU (B / n) - l ⟨0, hn0⟩ (B / n) + 2 * gammaBar hn0 l nu (B / n) ≤
          2 * gammaBar hn0 l nu (B / n))

end Audit.A5249
