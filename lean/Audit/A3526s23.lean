import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s23

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def validFamily (n k : ℕ) (F : Family n) : Prop :=
  ∀ A ∈ F, A.card = k

def fractionalFeasible (n : ℕ) (F : Family n) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) ∧
    ∀ v : Fin n, Finset.sum (F.filter (fun A => v ∈ A)) w ≤ 1

def nuStarLess (n s : ℕ) (F : Family n) : Prop :=
  ∀ w : Finset (Fin n) → ℝ,
    fractionalFeasible n F w → Finset.sum F w < (s : ℝ) + 1

noncomputable def deltaD (d n : ℕ) (F : Family n) : ℕ :=
  sSup {m : ℕ | ∀ S : Finset (Fin n), S.card = d →
    m ≤ (F.filter (fun A => S ⊆ A)).card}

noncomputable def mStar (d n k s : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ F : Family n,
    validFamily n k F ∧ nuStarLess n s F ∧ t = deltaD d n F}

noncomputable def cStar (k d : ℕ) (x : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ =>
      (mStar d n k ⌊x * (n : ℝ)⌋₊ : ℝ) /
        (((n - d).choose (k - d) : ℕ) : ℝ))
    Filter.atTop

def claim_1 : Prop :=
  ∀ (k d : ℕ), d ≤ k - 1 →
    MonotoneOn (cStar k d) (Set.Ico 0 (1 / (k : ℝ))) ∧
      ContinuousOn (cStar k d) (Set.Ico 0 (1 / (k : ℝ)))

end Audit.A3526s23
