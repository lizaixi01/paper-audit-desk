import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9438

open scoped BigOperators Matrix
open MeasureTheory

def l1 {N : ℕ} (f : Fin N → ℝ) : ℝ := ∑ t, |f t|

def l1On {N : ℕ} (T : Finset (Fin N)) (f : Fin N → ℝ) : ℝ :=
  ∑ t ∈ T, |f t|

def IsMinimizer {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) : Prop :=
  F *ᵥ g = F *ᵥ f ∧ ∀ u, F *ᵥ u = F *ᵥ f → l1 g ≤ l1 u

def Certificate {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Fin N)) (σ : Fin N → ℝ) : Prop :=
  ∃ V : Fin N → ℝ,
    (∀ t ∈ T, (Fᵀ *ᵥ V) t = σ t) ∧
    (∀ t, t ∉ T → |(Fᵀ *ᵥ V) t| ≤ 1 / 2)

noncomputable def signalSign {N : ℕ} (f : Fin N → ℝ) : Fin N → ℝ :=
  fun t => if 0 ≤ f t then 1 else -1

-- A measurable good event witnesses the probability guarantee. Its complement
-- is the exceptional event; this avoids assigning probability to an
-- unproved-measurable set defined by an existential real vector.
def HighProbability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : ℝ) (P : Ω → Prop) : Prop :=
  ∃ G : Set Ω, MeasurableSet G ∧ 1 - ε ≤ (μ G).toReal ∧ ∀ ω ∈ G, P ω

noncomputable def expectedRows {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (rows : (N : ℕ) → Ω → Finset (Fin N)) (N : ℕ) : ℝ :=
  ∫ ω, ((rows N ω).card : ℝ) ∂μ

def ERP {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ) (K lam : ℕ → ℝ) : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ T : Finset (Fin N),
      (T.card : ℝ) ≤ α * K N / lam N →
      ∀ σ : Fin N → ℝ, (∀ t ∈ T, |σ t| = 1) →
      HighProbability μ (C * (N : ℝ) ^ (-ρ / α))
        (fun ω => Certificate (F N ω) T σ)

-- [REPAIR] REPRESENTATION: A random row subset is represented by an N-by-N
-- matrix with all unsampled rows zero, preserving its measurements, row span
-- and l1 minimizers. K is the expected cardinality of that random subset.
-- [REPAIR] DOMAIN_EXTENSION: If f₀(t)=0, signalSign chooses +1 instead of 0;
-- both choices give f₀(t)*sign=f₀(t)'s absolute value. This permits applying
-- the printed ERP (unit signs on all T) even when T strictly contains support.
-- [REPAIR] ASYMPTOTIC_DOMAIN: N ≥ 2 and a positive oversampling factor make
-- the paper's asymptotic probability estimate and logarithmic examples defined.
-- Excluding the isolated N=1 index does not change the stated big-O estimate.
-- The constants C may depend on α but are chosen before N, T and the signal.
-- Each fixed T and sign has its own good event, as Definition ERP requires.
def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ)
    (rows : (N : ℕ) → Ω → Finset (Fin N)) (lam : ℕ → ℝ),
    (∀ N, Measurable (fun ω => ((rows N ω).card : ℝ))) →
    (∀ N, 2 ≤ N → ∀ ω, (rows N ω).Nonempty) →
    (∀ N ω i, i ∉ rows N ω → ∀ j, F N ω i j = 0) →
    (∀ N, 2 ≤ N → 0 < lam N) →
    ERP μ F (expectedRows μ rows) lam →
    ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 2 ≤ N → ∀ T : Finset (Fin N),
        (T.card : ℝ) ≤ α * expectedRows μ rows N / lam N →
        ∀ f₀ h : Fin N → ℝ, (∀ t, t ∉ T → f₀ t = 0) →
        HighProbability μ (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => ∀ g, IsMinimizer (F N ω) (f₀ + h) g → l1On Tᶜ g ≤ 4 * l1 h)

private theorem dot_transpose {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (u V : Fin N → ℝ) : u ⬝ᵥ (Fᵀ *ᵥ V) = (F *ᵥ u) ⬝ᵥ V := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro t ht
  ring

private theorem stability_of_certificate {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Fin N)) (f₀ h g : Fin N → ℝ)
    (hsupp : ∀ t, t ∉ T → f₀ t = 0) (hg : IsMinimizer F (f₀ + h) g)
    (hcert : Certificate F T (signalSign f₀)) : l1On Tᶜ g ≤ 4 * l1 h := by
  classical
  obtain ⟨hmeas, hmin⟩ := hg
  obtain ⟨V, hPT, hPTc⟩ := hcert
  let P := Fᵀ *ᵥ V
  have hσ (t : Fin N) : |signalSign f₀ t| = 1 := by
    unfold signalSign
    split_ifs <;> norm_num
  have hl1 : l1 g ≤ l1 f₀ + l1 h := by
    refine (hmin (f₀ + h) rfl).trans ?_
    unfold l1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => abs_add_le _ _
  have hid : g ⬝ᵥ P = (f₀ + h) ⬝ᵥ P := by
    dsimp [P]
    rw [dot_transpose, dot_transpose, hmeas]
  have hP (t : Fin N) : |P t| ≤ 1 := by
    by_cases ht : t ∈ T
    · dsimp [P]
      rw [hPT t ht, hσ t]
    · exact (hPTc t ht).trans (by norm_num)
  have hlow : l1 f₀ - l1 h ≤ g ⬝ᵥ P := by
    rw [hid, add_dotProduct]
    have h0 : f₀ ⬝ᵥ P = l1 f₀ := by
      unfold dotProduct l1
      apply Finset.sum_congr rfl
      intro t ht
      by_cases htT : t ∈ T
      · change f₀ t * (Fᵀ *ᵥ V) t = _
        rw [hPT t htT]
        unfold signalSign
        split_ifs with hpos
        · rw [mul_one, abs_of_nonneg hpos]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hpos)]
      · rw [hsupp t htT, zero_mul, abs_zero]
    have hh : |h ⬝ᵥ P| ≤ l1 h := by
      unfold dotProduct l1
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hP t)
    linarith [(abs_le.mp hh).1]
  have hupp : g ⬝ᵥ P ≤ l1 g - (1 / 2 : ℝ) * l1On Tᶜ g := by
    have hsplit : g ⬝ᵥ P = (∑ t ∈ T, g t * P t) + (∑ t ∈ Tᶜ, g t * P t) := by
      unfold dotProduct
      rw [← Finset.sum_add_sum_compl T]
    have h1 : (∑ t ∈ T, g t * P t) ≤ ∑ t ∈ T, |g t| := by
      apply Finset.sum_le_sum
      intro t ht
      calc
        g t * P t ≤ |g t * P t| := le_abs_self _
        _ = |g t| * |P t| := abs_mul _ _
        _ ≤ |g t| := mul_le_of_le_one_right (abs_nonneg _) (hP t)
    have h2 : (∑ t ∈ Tᶜ, g t * P t) ≤ (1 / 2 : ℝ) * l1On Tᶜ g := by
      unfold l1On
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      calc
        g t * P t ≤ |g t * P t| := le_abs_self _
        _ = |g t| * |P t| := abs_mul _ _
        _ ≤ |g t| * (1 / 2) :=
          mul_le_mul_of_nonneg_left (hPTc t (Finset.mem_compl.mp ht)) (abs_nonneg _)
        _ = (1 / 2) * |g t| := mul_comm _ _
    have hsum : (∑ t ∈ T, |g t|) + l1On Tᶜ g = l1 g := by
      exact Finset.sum_add_sum_compl T _
    linarith
  linarith

theorem prove_claim_1 : claim_1 := by
  intro Ω _ μ _ F rows lam _ _ _ _ hERP
  obtain ⟨α₀, ρ, hα₀, hρ, hERP⟩ := hERP
  refine ⟨α₀, ρ, hα₀, hρ, ?_⟩
  intro α hα hαmax
  obtain ⟨C, hC, hERP⟩ := hERP α hα hαmax
  refine ⟨C, hC, ?_⟩
  intro N hN T hT f₀ h hsupp
  have hsign : ∀ t ∈ T, |signalSign f₀ t| = 1 := by
    intro t ht
    unfold signalSign
    split_ifs <;> norm_num
  obtain ⟨G, hG, hprob, hgood⟩ := hERP N hN T hT (signalSign f₀) hsign
  refine ⟨G, hG, hprob, ?_⟩
  intro ω hω g hg
  exact stability_of_certificate (F N ω) T f₀ h g hsupp hg (hgood ω hω)

end Audit.A9438
