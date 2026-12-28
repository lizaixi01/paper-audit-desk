import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3460s4

open scoped BigOperators
open scoped Classical

abbrev DgPolicy (S A : Type*) := S → A → ℝ

def DgProbMass {X : Type*} (d : X → ℝ) : Prop :=
  (∀ x, 0 ≤ d x) ∧ (∑' x, d x) = 1

def DgProbPolicy {S A : Type*} (p : DgPolicy S A) : Prop :=
  ∀ s, DgProbMass (p s)

noncomputable def DgMixPolicy {S A : Type*} (b : ℝ) (p q : DgPolicy S A) : DgPolicy S A :=
  fun s a => b * p s a + (1 - b) * q s a

structure DgDynamics (S A : Type*) where
  initial : S → ℝ
  step : S → A → S → ℝ

noncomputable def DgNextMass {S A : Type*} (D : DgDynamics S A) (p : DgPolicy S A)
    (s s' : S) : ℝ :=
  ∑' a, p s a * D.step s a s'

noncomputable def DgStateDist {S A : Type*} (D : DgDynamics S A) (p : DgPolicy S A)
    (n : ℕ) : S → ℝ :=
  Nat.rec D.initial
    (fun _ prev s' => ∑' s, prev s * DgNextMass D p s s') n

noncomputable def DgDTime {S A : Type*} (D : DgDynamics S A) (p : DgPolicy S A)
    (t : ℕ) : S → ℝ :=
  DgStateDist D p (t - 1)

noncomputable def DgDAvg {S A : Type*} (D : DgDynamics S A) (p : DgPolicy S A)
    (T : ℕ) : S → ℝ :=
  fun s => (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, DgDTime D p t s

noncomputable def DgExpectMass {S : Type*} (d : S → ℝ) (f : S → ℝ) : ℝ :=
  ∑' s, d s * f s

noncomputable def DgLossUnder {S A : Type*} (D : DgDynamics S A) (T : ℕ)
    (l : S → DgPolicy S A → ℝ) (behavior candidate : DgPolicy S A) : ℝ :=
  DgExpectMass (DgDAvg D behavior T) (fun s => l s candidate)

noncomputable def DgBestHindsight {S A : Type*} (D : DgDynamics S A) (T N : ℕ)
    (l : S → DgPolicy S A → ℝ) (pols : Set (DgPolicy S A))
    (behavior : ℕ → DgPolicy S A) : ℝ :=
  sInf {x : ℝ | ∃ p ∈ pols,
    x = (1 / (N : ℝ)) *
      ∑ i ∈ Finset.Icc 1 N, DgLossUnder D T l (behavior i) p}

noncomputable def DgAverageRegret {S A : Type*} (D : DgDynamics S A) (T N : ℕ)
    (l : S → DgPolicy S A → ℝ) (pols : Set (DgPolicy S A))
    (behavior hats : ℕ → DgPolicy S A) : ℝ :=
  ((1 / (N : ℝ)) *
      ∑ i ∈ Finset.Icc 1 N, DgLossUnder D T l (behavior i) (hats i))
    - DgBestHindsight D T N l pols behavior

noncomputable def DgNBeta (N T : ℕ) (β : ℕ → ℝ) : ℕ :=
  ((Finset.range (N + 1)).filter
    (fun n => 1 ≤ n ∧ (1 : ℝ) / (T : ℝ) < β n)).sup (fun n => n)

def claim_1 : Prop :=
  ∀ {S A : Type*} (D : DgDynamics S A) (pols : Set (DgPolicy S A))
    (loss : S → DgPolicy S A → ℝ) (piStar : DgPolicy S A)
    (hats : ℕ → DgPolicy S A) (β : ℕ → ℝ) (T N : ℕ) (lmax : ℝ),
      0 < T →
      0 < N →
      DgProbMass D.initial →
      (∀ s a, DgProbMass (D.step s a)) →
      DgProbPolicy piStar →
      (∀ i ∈ Finset.Icc 1 N, DgProbPolicy (hats i)) →
      (∀ p ∈ pols, DgProbPolicy p) →
      (∀ i ∈ Finset.Icc 1 N, hats i ∈ pols) →
      (∀ i ∈ Finset.Icc 1 N, 0 ≤ β i ∧ β i ≤ 1) →
      (∀ i, 1 ≤ i → β (i + 1) ≤ β i) →
      (∀ i ∈ Finset.Icc 1 N, ∀ s,
        DgDAvg D (hats i) T s > 0 → loss s (hats i) ≤ lmax) →
      let behavior : ℕ → DgPolicy S A :=
        fun i => DgMixPolicy (β i) piStar (hats i);
      let eps : ℝ := DgBestHindsight D T N loss pols behavior;
      let gam : ℝ := DgAverageRegret D T N loss pols behavior hats;
      let nβ : ℕ := DgNBeta N T β;
      ∃ i ∈ Finset.Icc 1 N,
        DgLossUnder D T loss (hats i) (hats i) ≤
          eps + gam + (2 * lmax / (N : ℝ)) *
            ((nβ : ℝ) + (T : ℝ) *
              ∑ j ∈ Finset.Icc (nβ + 1) N, β j)

end Audit.A3460s4
