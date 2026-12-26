import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9843s1

def valueAt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (π ⟨i,h⟩).val else 0

def peakSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  ((Finset.range (n - 2)).filter fun k =>
    valueAt π k < valueAt π (k+1) ∧ valueAt π (k+1) > valueAt π (k+2)).image (fun k => k+2)

def countPeaks (S : Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => peakSet π = S)).card

def peakFormula (S : Finset ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ t : ℕ, S.sup id < t →
    (countPeaks S t : ℚ) = p.eval (t : ℚ) * 2 ^ (t - S.card - 1)

def claim_1 : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∃ n : ℕ, 0 < countPeaks S n) →
    let m := S.sup id
    let A := S.erase m
    let B := insert (m - 1) A
    ∀ p p₁ p₂ : Polynomial ℚ, peakFormula S p → peakFormula A p₁ → peakFormula B p₂ →
      ∀ n : ℕ, p.eval (n : ℚ) =
        p₁.eval ((m - 1 : ℕ) : ℚ) * (n.choose (m - 1) : ℚ) -
        2 * p₁.eval (n : ℚ) - p₂.eval (n : ℚ)

end Audit.A9843s1
