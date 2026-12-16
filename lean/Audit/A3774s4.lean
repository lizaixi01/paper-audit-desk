import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s4

def quadEta {K : Type*} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then 0
  else if 0 < (Finset.univ.filter (fun y : K => y ^ 2 = x)).card then 1
  else -1

def cDeltaOne {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c b : K) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card

def cOmega {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => cDeltaOne c b d = i)).card

def ellipticTraceA {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) (q : ℕ) : ℤ :=
  (((Finset.univ.filter (fun t : K × K => t.2 ^ 2 = t.1 * (t.1 - 1) * (t.1 - c ^ 2))).card : ℤ) + 1)
    - ((q : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p → 0 < n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = p ^ n →
      ∀ c : K,
        c ≠ 0 → c ≠ 1 → c ≠ -1 →
        quadEta (-1 : K) = 1 →
        quadEta (1 - c ^ 2 : K) = 1 →
        (cOmega c ((p ^ n + 1) / 2) 0 : ℚ)
            = (1 / 8) * ((p : ℚ) ^ n + (ellipticTraceA c (p ^ n) : ℚ) + 5)
          ∧ (cOmega c ((p ^ n + 1) / 2) 1 : ℚ)
            = (1 / 4) * (3 * (p : ℚ) ^ n - (ellipticTraceA c (p ^ n) : ℚ) - 5)
          ∧ (cOmega c ((p ^ n + 1) / 2) 2 : ℚ)
            = (1 / 8) * ((p : ℚ) ^ n + (ellipticTraceA c (p ^ n) : ℚ) + 5)

end Audit.A3774s4
