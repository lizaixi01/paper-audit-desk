import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s12

def intervalJN (j n : ℕ) : Finset ℕ := Finset.Icc j n

def groundN (n : ℕ) : Finset ℕ := intervalJN 1 n

def binomFamily (X : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  X.powerset.filter (fun A => A.card = r)

def starAt (S : Finset (Finset ℕ)) (x : ℕ) : Finset (Finset ℕ) :=
  S.filter (fun F => x ∈ F)

def IsIntersecting (S : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty

def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then (A \ {i}) ∪ {j} else A

def shiftFamily (i j : ℕ) (S : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  S.image (fun A => if shiftSet i j A ∈ S then A else shiftSet i j A)

def IsShifted (n : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  ∀ j ∈ groundN n, ∀ i ∈ groundN n, j < i → shiftFamily i j S = S

def kappaSet (F : Finset ℕ) : ℕ :=
  ((Finset.range (F.card + 1)).filter
    (fun k => (F ∩ intervalJN 1 (2 * k)).card = k)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      have h : intervalJN 1 (2 * 0) = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by decide)
      rw [h]
      simp⟩⟩

def phiMap (F : Finset ℕ) : Finset ℕ :=
  if 1 ∈ F then F else symmDiff F (intervalJN 1 (2 * kappaSet F))

def setC (r : ℕ) : Finset ℕ := intervalJN 2 (r + 1)

def phiPrimeMap (r : ℕ) (F : Finset ℕ) : Finset ℕ :=
  if F = setC r then F else phiMap F

def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ r → 2 * r < n →
    ∀ F' : Finset (Finset ℕ),
      F' ⊆ binomFamily (groundN n) r →
      IsShifted n F' →
      IsIntersecting F' →
      binomFamily (intervalJN 1 (r + 1)) r ⊆ F' →
      (∀ F ∈ F', phiPrimeMap r F ∈ starAt (binomFamily (groundN n) r) 1) ∧
      (∀ F₁ ∈ F', ∀ F₂ ∈ F', phiPrimeMap r F₁ = phiPrimeMap r F₂ → F₁ = F₂)

end Audit.A3081s12
