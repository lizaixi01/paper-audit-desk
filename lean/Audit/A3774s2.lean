import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s2

noncomputable def paperEta {K : Type*} [Field K] (α : K) : ℤ :=
  @ite ℤ (α = 0) (Classical.propDecidable _) 0
    (@ite ℤ (IsSquare α) (Classical.propDecidable _) 1 (-1))

noncomputable def paperD (p n : ℕ) : ℕ := (p ^ n + 1) / 2

noncomputable def paperF {K : Type*} [Field K] (p n : ℕ) (x : K) : K :=
  x ^ paperD p n

noncomputable def paperCDelta {K : Type*} [Field K] (p n : ℕ) (c a b : K) : ℕ :=
  Set.ncard {x : K | paperF p n (x + a) - c * paperF p n x = b}

noncomputable def paperCOmega {K : Type*} [Field K] (p n : ℕ) (c : K) (i : ℕ) : ℕ :=
  Set.ncard {b : K | paperCDelta p n c 1 b = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p → 1 ≤ n →
    ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = p ^ n →
      (paperEta (-1 : K) = 1 →
        paperCOmega p n (-1 : K) 0 = (p ^ n - 1) / 2 ∧
        paperCOmega p n (-1 : K) 1 = (p ^ n - 3) / 2 ∧
        paperCOmega p n (-1 : K) ((p ^ n + 3) / 4) = 2) ∧
      (paperEta (-1 : K) = -1 →
        paperCOmega p n (-1 : K) 0 = (3 * p ^ n - 5) / 4 ∧
        paperCOmega p n (-1 : K) 2 = (p ^ n - 3) / 4 ∧
        paperCOmega p n (-1 : K) ((p ^ n + 1) / 4) = 1 ∧
        paperCOmega p n (-1 : K) ((p ^ n + 5) / 4) = 1)

end Audit.A3774s2
