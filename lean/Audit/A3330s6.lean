import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s6

open scoped Classical

def claimIsEdgeFamily (m k : ℕ) (E : Finset (Finset (Fin m))) : Prop :=
  ∀ e ∈ E, e.card = k

def claimIsLinear (m : ℕ) (E : Finset (Finset (Fin m))) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

def claimHasTriangle (m : ℕ) (E : Finset (Finset (Fin m))) : Prop :=
  ∃ e ∈ E, ∃ f ∈ E, ∃ g ∈ E,
    e ≠ f ∧ f ≠ g ∧ g ≠ e ∧
    (e ∩ f).card = 1 ∧
    (f ∩ g).card = 1 ∧
    (g ∩ e).card = 1 ∧
    (e ∩ f) ≠ (f ∩ g) ∧
    (f ∩ g) ≠ (g ∩ e) ∧
    (g ∩ e) ≠ (e ∩ f)

def claimIsIndependent (m : ℕ) (E : Finset (Finset (Fin m)))
    (Z : Finset (Fin m)) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ Z

noncomputable def claimIndepSets (m : ℕ) (E : Finset (Finset (Fin m))) :
    Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Finset (Fin m))).filter
    (fun Z => claimIsIndependent m E Z)

noncomputable def claimExpectation (m : ℕ) (E : Finset (Finset (Fin m)))
    (F : Finset (Fin m) → ℝ) : ℝ :=
  (claimIndepSets m E).sum F / ((claimIndepSets m E).card : ℝ)

def claimRSets (m r : ℕ) (E : Finset (Finset (Fin m)))
    (Z : Finset (Fin m)) (v : Fin m) : Finset (Finset (Fin m)) :=
  (Z.powerset.filter (fun e => e.card = r)).filter
    (fun e => insert v e ∈ E)

noncomputable def claimOmega (m r : ℕ) (E : Finset (Finset (Fin m)))
    (Z : Finset (Fin m)) (b : ℝ) (v : Fin m) : ℝ :=
  min b ((claimRSets m r E Z v).card : ℝ)

noncomputable def claimH (m r : ℕ) (E : Finset (Finset (Fin m)))
    (Z : Finset (Fin m)) (b : ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin m)) \ Z).sum
    (fun v => claimOmega m r E Z b v)

noncomputable def claimLhs (m r : ℕ) (E : Finset (Finset (Fin m)))
    (b : ℝ) : ℝ :=
  claimExpectation m E (fun Z => claimH m r E Z b) +
    Real.exp b * claimExpectation m E (fun Z => (Z.card : ℝ))

noncomputable def claimRhs (m r : ℕ) (b : ℝ) : ℝ :=
  b * (m : ℝ) /
    (-(((2 : ℝ) ^ r) * Real.log (1 - ((2 : ℝ) ^ r)⁻¹)))

def claim_1 : Prop :=
  ∀ (r m : ℕ) (E : Finset (Finset (Fin m))),
    2 ≤ r →
    claimIsEdgeFamily m (r + 1) E →
    claimIsLinear m E →
    ¬ claimHasTriangle m E →
    ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, B ≤ b →
        claimRhs m r b ≤ (1 + ε) * claimLhs m r E b

end Audit.A3330s6
