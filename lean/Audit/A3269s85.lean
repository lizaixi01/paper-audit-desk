import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s85

noncomputable def paper_v (q : ℕ) (b : ZMod q) : ℤ :=
  if b = 0 then (q : ℤ) - 1 else -1

noncomputable def paper_N (q k : ℕ) (b : ZMod q) (D : Finset (ZMod q)) : ℕ :=
  (D.powerset.filter (fun s => s.card = k ∧ ∑ x ∈ s, x = b)).card

def claim_1 : Prop :=
  ∀ (q : ℕ) (p : ℕ) [hp : Fact p.Prime] (hq : p < q) (n k : ℕ) (b : ZMod q) (D : Finset (ZMod q)),
    1 ≤ k → k ≤ n → n ≤ q - 2 → D.card = n →
    |(paper_N q k b D : ℝ) - (1 / (q : ℝ)) * (n.choose k : ℝ)| ≤
      ((q - p : ℝ) / (q : ℝ)) * ((k + q - n - 2).choose (q - n - 2) : ℝ) *
        ((q / p - 1).choose (k / p) : ℝ)

end Audit.A3269s85
