import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10683s1

def Data (n : ℕ) := Fin (n + 1) → ℝ × ℝ

def permuteData {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (z : Data n) : Data n :=
  fun i => z (σ i)

def exchangeableData {n : ℕ} [MeasurableSpace (Data n)]
    (μ : MeasureTheory.Measure (Data n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ A : Set (Data n),
    μ (permuteData σ ⁻¹' A) = μ A

noncomputable def empiricalQuantile {ι : Type} [Fintype ι]
    (s : Finset ι) (f : ι → ℝ) (p : ℝ) : ℝ :=
  sInf {z : ℝ | p ≤ ((s.filter (fun i => f i ≤ z)).card : ℝ) / (s.card : ℝ)}

def claim_1 : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (Data n)] (α : ℝ)
    (μ : MeasureTheory.Measure (Data n)) [MeasureTheory.IsProbabilityMeasure μ]
    (I₁ I₂ : Finset (Fin n))
    (qlo qhi : (I₁ → ℝ × ℝ) → ℝ),
    0 < α →
    α < 1 →
    I₂.Nonempty →
    Disjoint I₁ I₂ →
    I₁ ∪ I₂ = Finset.univ →
    exchangeableData μ →
    let train := fun (z : Data n) (i : I₁) => z (Fin.castSucc i.1)
    let score := fun (z : Data n) (i : I₂) =>
      max (qlo (train z) - (z (Fin.castSucc i.1)).2)
        ((z (Fin.castSucc i.1)).2 - qhi (train z))
    let calibrationQuantile := fun (z : Data n) =>
      empiricalQuantile (Finset.univ : Finset I₂) (score z)
        ((1 - α) * (1 + 1 / (I₂.card : ℝ)))
    let interval := fun (z : Data n) =>
      Set.Icc (qlo (train z) - calibrationQuantile z)
        (qhi (train z) + calibrationQuantile z)
    let coverage := ENNReal.toReal (μ {z : Data n | (z (Fin.last n)).2 ∈ interval z})
    coverage ≥ 1 - α ∧
      (∀ᵐ z ∂μ,
        Function.Injective
          (fun i : Option I₂ =>
            match i with
            | some j => score z j
            | none => max (qlo (train z) - (z (Fin.last n)).2)
                ((z (Fin.last n)).2 - qhi (train z)))) →
      coverage ≤ 1 - α + 1 / ((I₂.card : ℝ) + 1)

end Audit.A10683s1
