import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s87

noncomputable def paperInterp {F : Type*} [Field F] (D : Finset F) (u : ↥D → F) :
    Polynomial F := by
  classical
  exact ∑ i : ↥D,
    Polynomial.C (u i * (∏ j ∈ D.erase (i : F), ((i : F) - j))⁻¹) *
      ∏ j ∈ D.erase (i : F), (Polynomial.X - Polynomial.C j)

noncomputable def paperDeg {F : Type*} [Field F] (D : Finset F) (u : ↥D → F) : WithBot ℕ :=
  (paperInterp D u).degree

def paperHamming {F : Type*} [DecidableEq F] (D : Finset F) (u v : ↥D → F) : ℕ :=
  (Finset.univ.filter (fun i : ↥D => u i ≠ v i)).card

def paperCode {F : Type*} [Field F] (D : Finset F) (k : ℕ) : Set (↥D → F) :=
  {v | ∃ f : Polynomial F, f.natDegree ≤ k - 1 ∧ ∀ i : ↥D, v i = f.eval (i : F)}

noncomputable def paperDist {F : Type*} [Field F] [Fintype F] (D : Finset F) (k : ℕ)
    (u : ↥D → F) : ℕ := by
  classical
  exact sInf (paperHamming D u '' paperCode D k)

def claim_1 : Prop :=
  ∀ c : ℕ, ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F],
    Q ≤ Fintype.card F →
    ∀ (D : Finset F) (k : ℕ) (u : ↥D → F),
      0 < D.card →
      Fintype.card F - D.card = c →
      1 ≤ k → k ≤ D.card →
      2 < k → k < Fintype.card F - 3 →
      (k : WithBot ℕ) ≤ paperDeg D u →
      paperDeg D u ≤ ((D.card - 1 : ℕ) : WithBot ℕ) →
      paperDeg D u = ((k + 1 : ℕ) : WithBot ℕ) →
      paperDist D k u ≠ D.card - k

end Audit.A3922s87
