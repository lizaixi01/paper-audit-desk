import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4421s1

open Filter
open scoped Classical Topology

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

def vertices (n r : ℕ) : Fam n :=
  Finset.powersetCard r Finset.univ

noncomputable def edges {n : ℕ} (A : Fam n) : Finset (Fam n) :=
  (A.powersetCard 2).filter fun B => (B : Set (Finset (Fin n))).Pairwise Disjoint

def starSize (n r : ℕ) := (n-1).choose (r-1)

noncomputable def threshold (n r : ℕ) : ℝ :=
  (((r : ℝ)+1) * Real.log n - r * Real.log r) / starSize n r

def free {n : ℕ} (E : Finset (Fam n)) (A : Fam n) : Prop :=
  Disjoint E (edges A)

def exactSize (n r : ℕ) (E : Finset (Fam n)) : Prop :=
  (∃ A ⊆ vertices n r, free E A ∧ A.card = starSize n r) ∧
  ∀ A ⊆ vertices n r, free E A → A.card ≤ starSize n r

def onlyStars (n r : ℕ) (E : Finset (Fam n)) : Prop :=
  ∀ A ⊆ vertices n r, free E A → A.card = starSize n r →
    ∃ x : Fin n, A = (vertices n r).filter fun S => x ∈ S

noncomputable def chance (n r : ℕ) (p : ℝ) (P : Finset (Fam n) → Prop) : ℝ :=
  let E := edges (vertices n r)
  ∑ H ∈ E.powerset.filter P, p ^ H.card * (1-p) ^ (E.card - H.card)

def claim_1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (r : ℕ → ℕ) (p : ℕ → ℝ),
    (∀ᶠ n in atTop, 2 ≤ r n) →
    Asymptotics.IsLittleO atTop (fun n => (r n : ℝ)) (fun n => (n : ℝ) ^ (1/3 : ℝ)) →
    (∀ᶠ n in atTop, p n ∈ Set.Icc (0 : ℝ) 1) →
    ((∀ᶠ n in atTop, (1+ε) * threshold n (r n) ≤ p n) →
      Tendsto (fun n => chance n (r n) (p n) (exactSize n (r n))) atTop (𝓝 1) ∧
      Tendsto (fun n => chance n (r n) (p n) (onlyStars n (r n))) atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, p n ≤ (1-ε) * threshold n (r n)) →
      Tendsto (fun n => chance n (r n) (p n) (exactSize n (r n))) atTop (𝓝 0))

end Audit.A4421s1
