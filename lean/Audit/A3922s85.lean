import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s85

noncomputable def wordDist {F : Type} [DecidableEq F] {D : Finset F} (u v : ↥D → F) : ℕ :=
  (Finset.univ.filter fun x : ↥D => u x ≠ v x).card

def isCodeword {F : Type} [Field F] [DecidableEq F] {D : Finset F} (k : ℕ) (v : ↥D → F) : Prop :=
  ∃ f : Polynomial F, f.degree < (k : WithBot ℕ) ∧ ∀ x : ↥D, v x = f.eval (x : F)

noncomputable def duDist {F : Type} [Field F] [DecidableEq F] {D : Finset F} (k : ℕ)
    (u : ↥D → F) : ℕ :=
  sInf {d : ℕ | ∃ v : ↥D → F, isCodeword k v ∧ wordDist u v = d}

noncomputable def dOf {F : Type} [Field F] [DecidableEq F] {D : Finset F} (u : ↥D → F) : ℕ :=
  sInf {r : ℕ | ∃ f : Polynomial F, f.natDegree ≤ r ∧ ∀ x : ↥D, f.eval (x : F) = u x}

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ),
    0 < D.card →
    1 ≤ k →
    k ≤ D.card →
    Fintype.card F ≥ D.card →
    D.card ≥ Fintype.card F - 1 →
    5 < Fintype.card F →
    ∀ u : ↥D → F,
      dOf u = k + 1 →
      2 < k →
      k < Fintype.card F - 3 →
      duDist k u ≠ D.card - k

end Audit.A3922s85
