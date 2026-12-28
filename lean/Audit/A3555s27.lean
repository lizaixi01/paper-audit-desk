import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s27

open scoped Classical

def hyperedgeDegree {n : ℕ} (E : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

def isUniformHypergraph {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, e.Nonempty) ∧ (∀ e ∈ E, e.card = k)

def hasMaximumDegree {n : ℕ} (E : Finset (Finset (Fin n))) (Delta : ℕ) : Prop :=
  (∀ v : Fin n, hyperedgeDegree E v ≤ Delta) ∧
    ∃ v : Fin n, hyperedgeDegree E v = Delta

def edgeImageCount {n : ℕ} (EH EF : Finset (Finset (Fin n)))
    (f : Equiv.Perm (Fin n)) : ℕ :=
  (EH.filter (fun e => e.image (fun v => f v) ∈ EF)).card

noncomputable def badBijectionCount {n : ℕ} (k : ℕ) (Delta : ℕ) (lam : ℝ)
    (EH EF : Finset (Finset (Fin n))) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun f =>
    |(edgeImageCount EH EF f : ℝ) -
      (((EH.card : ℝ) * (EF.card : ℝ)) / (Nat.choose n k : ℝ))|
      > lam * Real.sqrt (n : ℝ))).card

def claim_1 : Prop :=
  ∀ (n k Delta : ℕ) (lam : ℝ),
    0 < n → 0 < k → 0 < Delta → 0 < lam →
    ∀ (EH EF : Finset (Finset (Fin n))),
      isUniformHypergraph k EH →
      isUniformHypergraph k EF →
      hasMaximumDegree EH Delta →
      ((badBijectionCount k Delta lam EH EF : ℕ) : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
        ≤ 2 * Real.exp (-(lam ^ 2) /
            (2 * (2 * (k : ℝ) + 1) ^ 2 * (Delta : ℝ) ^ 2))

end Audit.A3555s27
