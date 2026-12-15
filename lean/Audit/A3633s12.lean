import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s12

open Real PMF Classical

noncomputable def matchesPrefix {α : Type} (i : ℕ) (f h : ℕ → α) : Prop :=
  ∀ j, j < i → f j = h j

noncomputable def condProb {α : Type} (U : PMF (ℕ → α)) (i : ℕ) (h : ℕ → α)
    (a : α) : ℝ :=
  ∑' f, (U f).toReal * (if matchesPrefix i f h ∧ f i = a then (1 : ℝ) else 0)

noncomputable def condLoss {α : Type} (U V : PMF (ℕ → α)) (i : ℕ) (h : ℕ → α)
    (a : α) : ℝ :=
  Real.log (condProb U i h a / condProb V i h a)

noncomputable def condMean {α : Type} (U V : PMF (ℕ → α)) (i : ℕ) (h : ℕ → α) : ℝ :=
  ∑' a, condProb U i h a * condLoss U V i h a

noncomputable def condSubgaussian {α : Type} (U V : PMF (ℕ → α)) (i : ℕ) (h : ℕ → α)
    (t : ℝ) : Prop :=
  ∀ lam : ℝ,
    ∑' a, condProb U i h a *
        Real.exp (lam * (condLoss U V i h a - condMean U V i h))
      ≤ Real.exp (lam ^ 2 * t ^ 2 / 2)

def GameCond {α : Type} (k : ℕ) (mu t : ℕ → ℝ) (U V : PMF (ℕ → α)) : Prop :=
  ∀ i < k, ∀ h : ℕ → α,
    (∀ a, 0 < condProb U i h a → 0 < condProb V i h a) ∧
      condMean U V i h ≤ mu i ∧ condSubgaussian U V i h (t i)

noncomputable def lossFun {α : Type} (U V : PMF (ℕ → α)) (f : ℕ → α) : ℝ :=
  Real.log ((U f).toReal / (V f).toReal)

noncomputable def lossMean {α : Type} (U V : PMF (ℕ → α)) : ℝ :=
  ∑' f, (U f).toReal * lossFun U V f

def SubgDiv {α : Type} (U V : PMF (ℕ → α)) (mu t : ℝ) : Prop :=
  (∀ f, 0 < (U f).toReal → 0 < (V f).toReal) ∧
    lossMean U V ≤ mu ∧
    ∀ lam : ℝ,
      ∑' f, (U f).toReal * Real.exp (lam * (lossFun U V f - lossMean U V))
        ≤ Real.exp (lam ^ 2 * t ^ 2 / 2)

def claim_1 : Prop :=
  ∀ (α : Type) (k : ℕ) (mu t : ℕ → ℝ),
    (∀ i, 0 ≤ mu i ∧ 0 ≤ t i) →
    ∀ U V : PMF (ℕ → α),
      GameCond k mu t U V →
      SubgDiv U V
        (∑ i ∈ Finset.range k, mu i)
        ((∑ i ∈ Finset.range k, t i ^ 2) ^ (1 / 2 : ℝ))

end Audit.A3633s12
