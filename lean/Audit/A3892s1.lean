import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s1

noncomputable def inputBits (A l : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, if A k < t then l k else 0

noncomputable def outputBits (Q l : ℕ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, min (l k) (max 0 (c * (t - Q k)))

structure FIFOSystem where
  R : ℝ
  T : ℝ
  c : ℝ
  α : ℝ → ℝ
  A : ℕ → ℝ
  Q : ℕ → ℝ
  l : ℕ → ℝ
  hR : 0 < R
  hT : 0 ≤ T
  hRc : R ≤ c
  hα : Monotone α
  hA : Monotone A
  hQ : Monotone Q
  hl : ∀ n : ℕ, 0 < l n
  hA0 : 0 ≤ A 0
  hA_fin : ∀ t : ℝ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → t ≤ A k
  hQ_fin : ∀ t : ℝ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → t ≤ Q k
  hcausal : ∀ n : ℕ, A n ≤ Q n
  hnonoverlap : ∀ n : ℕ, Q n + l n / c ≤ Q (n + 1)
  harrival : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    inputBits A l t - inputBits A l s ≤ α (t - s)
  hservice : ∀ t : ℝ, 0 ≤ t → ∃ s ∈ Set.Icc 0 t,
    inputBits A l s + max 0 (R * (t - s - T)) ≤ outputBits Q l c t
  hfin : BddAbove ((fun t : ℝ => α t / R - t) '' Set.Ici 0)

noncomputable def networkCalculusBound (S : FIFOSystem) : ℝ :=
  S.T + sSup ((fun t : ℝ => S.α t / S.R - t) '' Set.Ici 0)

noncomputable def responseTime (S : FIFOSystem) (n : ℕ) : ℝ :=
  S.Q n + S.l n / S.c - S.A n

noncomputable def claim_1 : Prop :=
  ∀ (S : FIFOSystem) (n : ℕ),
    responseTime S n ≤
      networkCalculusBound S - S.l n * (1 / S.R - 1 / S.c)

end Audit.A3892s1
