import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s23

noncomputable def fractionalMatchingSize {n : ℕ}
    (F : Finset (Finset (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ e ∈ F, 0 ≤ w e ∧ w e ≤ 1) ∧
    (∀ i : Fin n, ∑ e ∈ F.filter (fun e => i ∈ e), w e ≤ 1) ∧
    (∑ e ∈ F, w e) ≥ r}

noncomputable def minDegree {n d : ℕ}
    (F : Finset (Finset (Fin n))) : ℕ :=
  sInf {r : ℕ | ∃ S : Finset (Fin n), S.card = d ∧
    r = (F.filter (fun e => S ⊆ e)).card}

noncomputable def mStar (n k d s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = k) ∧
    fractionalMatchingSize F < (s : ℝ) + 1 ∧
    r = (minDegree (d := d) F : ℝ)}

noncomputable def cStar (k d : ℕ) (x : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ =>
    mStar n k d (Nat.floor (x * n)) /
      (Nat.choose (n - d) (k - d) : ℝ)) Filter.atTop

def claim_1 : Prop :=
  ∀ k d : ℕ, 1 ≤ d → d ≤ k - 1 →
    MonotoneOn (cStar k d) (Set.Ico 0 (1 / (k : ℝ))) ∧
    ContinuousOn (cStar k d) (Set.Ico 0 (1 / (k : ℝ)))

end Audit.A3526s23
