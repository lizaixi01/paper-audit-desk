import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s8

open scoped BigOperators

noncomputable def hiddenDot {N2 : ℕ} (x y : Fin N2 → ℝ) : ℝ :=
  ∑ i : Fin N2, x i * y i

noncomputable def tauOf (lam : ℝ) : ℝ :=
  1 / lam

noncomputable def bAt {N1 N2 N3 : ℕ} (b : Fin N3 → Fin N2 → ℝ) (α : Fin N1) :
    Fin N2 → ℝ :=
  if h : α.val < N3 then b ⟨α.val, h⟩ else fun _ : Fin N2 => 0

noncomputable def aAt {N1 N2 N3 : ℕ} (a : Fin N1 → Fin N2 → ℝ) (β : Fin N3) :
    Fin N2 → ℝ :=
  if h : β.val < N1 then a ⟨β.val, h⟩ else fun _ : Fin N2 => 0

noncomputable def sAt {N1 N3 : ℕ} (s : Fin N1 → ℝ) (β : Fin N3) : ℝ :=
  if h : β.val < N1 then s ⟨β.val, h⟩ else 0

noncomputable def modeEnergy (N1 N2 N3 : ℕ) (lam : ℝ)
    (s : Fin N1 → ℝ)
    (a : Fin N1 → Fin N2 → ℝ)
    (b : Fin N3 → Fin N2 → ℝ) : ℝ :=
  (1 / (2 * tauOf lam)) *
      (∑ α : Fin N1, (s α - hiddenDot (a α) (bAt b α)) ^ 2) +
    (1 / (2 * tauOf lam)) *
      (∑ α : Fin N1, ∑ β : Fin N3,
        if α.val ≠ β.val then (hiddenDot (a α) (b β)) ^ 2 else 0)

noncomputable def aField (N1 N2 N3 : ℕ)
    (s : Fin N1 → ℝ)
    (a : Fin N1 → Fin N2 → ℝ)
    (b : Fin N3 → Fin N2 → ℝ)
    (α : Fin N1) : Fin N2 → ℝ :=
  fun i =>
    (s α - hiddenDot (a α) (bAt b α)) * (bAt b α i) -
      ∑ β : Fin N3,
        if α.val ≠ β.val then
          b β i * hiddenDot (a α) (b β)
        else 0

noncomputable def bField (N1 N2 N3 : ℕ)
    (s : Fin N1 → ℝ)
    (a : Fin N1 → Fin N2 → ℝ)
    (b : Fin N3 → Fin N2 → ℝ)
    (β : Fin N3) : Fin N2 → ℝ :=
  fun i =>
    (sAt s β - hiddenDot (aAt a β) (b β)) * (aAt a β i) -
      ∑ α : Fin N1,
        if β.val ≠ α.val then
          a α i * hiddenDot (b β) (a α)
        else 0

noncomputable def perturbMode {M N : ℕ} (w : Fin M → Fin N → ℝ)
    (α : Fin M) (i : Fin N) (t : ℝ) : Fin M → Fin N → ℝ :=
  Function.update w α (Function.update (w α) i (w α i + t))

noncomputable def gradA (N1 N2 N3 : ℕ) (lam : ℝ)
    (s : Fin N1 → ℝ)
    (a : Fin N1 → Fin N2 → ℝ)
    (b : Fin N3 → Fin N2 → ℝ)
    (α : Fin N1) : Fin N2 → ℝ :=
  fun i : Fin N2 =>
    deriv (fun t : ℝ =>
      modeEnergy N1 N2 N3 lam s (perturbMode a α i t) b) 0

noncomputable def gradB (N1 N2 N3 : ℕ) (lam : ℝ)
    (s : Fin N1 → ℝ)
    (a : Fin N1 → Fin N2 → ℝ)
    (b : Fin N3 → Fin N2 → ℝ)
    (β : Fin N3) : Fin N2 → ℝ :=
  fun i : Fin N2 =>
    deriv (fun t : ℝ =>
      modeEnergy N1 N2 N3 lam s a (perturbMode b β i t)) 0

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : ℕ), 0 < N1 → 0 < N2 → 0 < N3 →
  ∀ (lam : ℝ), 0 < lam →
  ∀ (s : Fin N1 → ℝ),
    (∀ α : Fin N1, 0 ≤ s α) →
    (∀ α β : Fin N1, α ≤ β → s β ≤ s α) →
    (∀ α : Fin N1, N3 ≤ α.val → s α = 0) →
  ∀ (a : Fin N1 → Fin N2 → ℝ) (b : Fin N3 → Fin N2 → ℝ),
    (∀ α : Fin N1, ∀ i : Fin N2,
      gradA N1 N2 N3 lam s a b α i =
        - (1 / tauOf lam) * aField N1 N2 N3 s a b α i) ∧
    (∀ β : Fin N3, ∀ i : Fin N2,
      gradB N1 N2 N3 lam s a b β i =
        - (1 / tauOf lam) * bField N1 N2 N3 s a b β i)

end Audit.A10265s8
