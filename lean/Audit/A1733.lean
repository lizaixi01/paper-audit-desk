import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1733

noncomputable def qPochhammer (q : ℂ) (n : Nat) : ℂ :=
  ((List.range n).map fun j => 1 - q^(j + 1)).prod

noncomputable def gaussian (q : ℂ) (n k : Nat) : ℂ :=
  if k ≤ n then qPochhammer q n / (qPochhammer q k * qPochhammer q (n-k)) else 0

noncomputable def printedQLeft (m n : Nat) (q : ℂ) : ℂ :=
  ((List.range (n + 1)).map (fun r =>
    q^((r+1).choose 2) * gaussian q (2*m+r-1) r *
      gaussian q (2*m+2*n) (n-r) * gaussian (q^2) (m+n) n)).sum

noncomputable def printedQRight (m n : Nat) (q : ℂ) : ℂ :=
  (1-q^(n+1)) * gaussian q (2*m+2*n) (2*n+1) * gaussian q (2*n+1) n

def claim_1 : Prop :=
  ∀ (m n : Nat) (q : ℂ), 1 ≤ m → 1 ≤ n → ‖q‖ < 1 →
    printedQLeft m n q = printedQRight m n q

end Audit.A1733
