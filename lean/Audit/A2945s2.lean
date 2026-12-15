import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s2

noncomputable def Minimizers {α : Type*} (I : α → ℝ) (F : Set α) : Set α :=
  {x ∈ F | ∀ y ∈ F, I y ≥ I x}

noncomputable def DistanceToSet {α : Type*} (δ : α → α → ℝ) (x : α) (S : Set α) : ℝ :=
  sInf (δ x '' S)

noncomputable def CondProb {α : Type*} (P : Set α → ℝ) (A B : Set α) : ℝ :=
  P (A ∩ B) / P B

noncomputable def claim_1 : Prop :=
  ∀ (α : Type) [TopologicalSpace α]
    (I : ℝ → α → ℝ) (p : ℝ) (F : Set α) (δ : α → α → ℝ)
    (G : ℕ → α) (P : ℕ → Set α → ℝ),
    (0 < p ∧ p < 1) →
    IsClosed F →
    (sInf (I p '' interior F) = sInf (I p '' F) ∧ 0 < sInf (I p '' F)) →
    IsCompact (Minimizers (I p) F) ∧
    (Minimizers (I p) F).Nonempty ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        CondProb (P n)
          {z | ε ≤ DistanceToSet δ (G n) (Minimizers (I p) F)}
          {z | G n ∈ F} ≤
          Real.exp (-C * (n : ℝ) ^ 2)) ∧
    (∀ h : α, Minimizers (I p) F = {h} →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun n =>
            CondProb (P n)
              {z | ε ≤ δ (G n) h}
              {z | G n ∈ F})
          Filter.atTop (nhds 0))

end Audit.A2945s2
