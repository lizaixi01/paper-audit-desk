import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s7

open scoped BigOperators

noncomputable def avgFinset {α : Type} (A : Finset α) (h : α → ℝ) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ a ∈ A, h a

noncomputable def avgOn {X : Type} [Fintype X] (h : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, h x

noncomputable def inner {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  avgOn (fun x : X => f x * g x)

noncomputable def l1norm {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  avgOn (fun x : X => |f x|)

def slice {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (x : X) : Finset (Fin k → X) :=
  S.filter (fun s : Fin k → X => s j = x)

def homogeneous {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X), (slice S j x).card = (slice S j y).card

noncomputable def conv {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k)
    (h : Fin k → X → ℝ) : X → ℝ :=
  fun x : X => avgFinset (slice S j x)
    (fun s : Fin k → X => ∏ i ∈ Finset.univ.erase j, h i (s i))

noncomputable def capConv {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k)
    (h : Fin k → X → ℝ) : X → ℝ :=
  fun x : X => min (conv S j h x) (2 : ℝ)

def DistinctAfter {k m : ℕ} (j : Fin k) (ι : Fin k → Fin m) : Prop :=
  ∀ (p q : Fin k), j < p → j < q → ι p = ι q → p = q

def firstPos (k : ℕ) (hk : 0 < k) : Fin k :=
  ⟨0, hk⟩

noncomputable def avgIndex {X : Type} {m : ℕ}
    (f : Fin m → X → ℝ) : X → ℝ :=
  fun x : X => (m : ℝ)⁻¹ * ∑ i : Fin m, f i x

def IsBasicAntiUniform {X : Type} [Fintype X] [DecidableEq X] {k m : ℕ}
    (S : Finset (Fin k → X)) (μ : Fin m → X → ℝ) (φ : X → ℝ) : Prop :=
  ∃ (j : Fin k) (g0 : X → ℝ) (ι : Fin k → Fin m) (a : Fin m → X → ℝ),
    (∀ x : X, 0 ≤ g0 x ∧ g0 x ≤ (1 : ℝ)) ∧
    DistinctAfter j ι ∧
    (∀ (p : Fin k), j < p → ∀ x : X,
      0 ≤ a (ι p) x ∧ a (ι p) x ≤ μ (ι p) x) ∧
    φ = capConv S j
      (fun (p : Fin k) (y : X) =>
        if p < j then g0 y else if p = j then g0 y else a (ι p) y)

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) (hk : 0 < k),
  ∀ (S : Finset (Fin k → X)), homogeneous S →
  ∀ (η : ℝ), 0 < η →
  ∀ (m : ℕ), ((2 : ℝ) * (k : ℝ) ^ 3) / η ≤ (m : ℝ) →
  ∀ (μ : Fin m → X → ℝ),
    (∀ (i : Fin m) (x : X), 0 ≤ μ i x) →
    (∀ i : Fin m, l1norm (μ i) ≤ (2 : ℝ)) →
    (∀ (ι : Fin k → Fin m),
      DistinctAfter (firstPos k hk) ι →
      l1norm (fun x : X =>
        conv S (firstPos k hk) (fun p : Fin k => μ (ι p)) x -
        capConv S (firstPos k hk) (fun p : Fin k => μ (ι p)) x) ≤ η) →
    (∀ (j : Fin k), 1 ≤ j.val →
      ∀ (ι : Fin k → Fin m),
        DistinctAfter j ι →
        ∀ x : X,
          conv S j
            (fun (p : Fin k) (y : X) =>
              if p < j then (1 : ℝ)
              else if p = j then (1 : ℝ)
              else μ (ι p) y) x ≤ (2 : ℝ)) →
    ∀ (f : Fin m → X → ℝ),
      (∀ (i : Fin m) (x : X), 0 ≤ f i x ∧ f i x ≤ μ i x) →
    ∀ (g : X → ℝ),
      (∀ x : X, 0 ≤ g x ∧ g x ≤ (1 : ℝ)) →
      (∀ (φ : X → ℝ), IsBasicAntiUniform S μ φ →
        |inner (fun x : X => avgIndex f x - g x) φ| ≤ η / (k : ℝ)) →
      (avgOn g ≥ avgOn (avgIndex f) - η / (k : ℝ)) ∧
      |avgOn (fun idx : Fin k → Fin m =>
          inner (f (idx (firstPos k hk)))
            (capConv S (firstPos k hk) (fun p : Fin k => f (idx p))))
        - inner g (conv S (firstPos k hk) (fun (_ : Fin k) => g))| ≤ (4 : ℝ) * η

end Audit.A3450s7
