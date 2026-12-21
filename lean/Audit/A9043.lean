import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9043

open scoped BigOperators
open MeasureTheory

def genPerm (n : ℕ) (z : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {t | (∑ i, t i) = z Finset.univ ∧ ∀ I : Finset (Fin n), I.Nonempty → z I ≤ ∑ i ∈ I, t i}

def adjIdx (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩
def adjIdxSucc (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

def isGenPerm (n : ℕ) (P : Set (Fin n → ℝ)) : Prop :=
  ∃ v : Equiv.Perm (Fin n) → Fin n → ℝ,
    (∀ (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      ∃ k : ℝ, 0 ≤ k ∧
        v w - v (w * Equiv.swap (adjIdx n i) (adjIdxSucc n i)) =
          k • (Pi.single (w (adjIdx n i)) 1 - Pi.single (w (adjIdxSucc n i)) 1)) ∧
    P = convexHull ℝ (Set.range v)

def deformCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {z | z ∅ = 0 ∧ isGenPerm n (genPerm n z) ∧
    ∀ I : Finset (Fin n), I.Nonempty → ∃ t ∈ genPerm n z, ∑ i ∈ I, t i = z I}

def projFin (n : ℕ) (t : Fin n → ℝ) : Fin (n - 1) → ℝ := fun i => t ⟨i.val, by omega⟩
noncomputable def projVol (n : ℕ) (P : Set (Fin n → ℝ)) : ℝ :=
  (volume (projFin n '' P)).toReal
noncomputable def latCount (n : ℕ) (z : Finset (Fin n) → ℤ) : ℕ :=
  Nat.card {t : Fin n → ℤ | (∑ i, t i) = z Finset.univ ∧
    ∀ I : Finset (Fin n), I.Nonempty → z I ≤ ∑ i ∈ I, t i}

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ p : MvPolynomial (Finset (Fin n)) ℝ,
      ∀ z ∈ deformCone n, projVol n (genPerm n z) = MvPolynomial.eval z p) ∧
    (∃ q : MvPolynomial (Finset (Fin n)) ℚ,
      ∀ z : Finset (Fin n) → ℤ,
        (fun I => (z I : ℝ)) ∈ deformCone n →
        (latCount n z : ℚ) = MvPolynomial.eval (fun I => (z I : ℚ)) q)

end Audit.A9043
