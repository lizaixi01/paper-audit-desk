import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s6

open Classical in
noncomputable def etaQ {K : Type*} [Field K] [Fintype K] (α : K) : ℤ :=
  if α = 0 then 0
  else if (∃ y : K, y ^ 2 = α) then 1 else -1

noncomputable def cDeltaFn {K : Type*} [Field K] [Fintype K] (d : ℕ) (c a b : K) : ℕ :=
  Nat.card {x : K | (x + a) ^ d - c * x ^ d = b}

noncomputable def cOmegaFn {K : Type*} [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Nat.card {b : K | cDeltaFn d c 1 b = i}

noncomputable def frobTrace {K : Type*} [Field K] [Fintype K] (c : K) : ℤ :=
  (Nat.card {p : K × K | p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - c ^ 2)} : ℤ) + 1
    - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (hp : p.Prime) (hpodd : Odd p) (hn : 1 ≤ n),
  ∀ (K : Type*) [Field K] [Fintype K] (hK : Fintype.card K = p ^ n),
  ∀ (c : K), c ≠ 0 → c ≠ 1 → c ≠ -1 →
    etaQ (-1 : K) = 1 → etaQ (1 - c) = -1 → etaQ (1 + c) = 1 →
    let d : ℕ := (p ^ n + 1) / 2
    let w : ℕ → ℚ := fun i => (cOmegaFn d c i : ℚ)
    let A : ℚ := (frobTrace c : ℚ)
    let q : ℚ := (p ^ n : ℚ)
    let e2 : ℚ := (etaQ (2 : K) : ℚ)
    let ec : ℚ := (etaQ c : ℚ)
    let t1 : ℚ := if etaQ (2 : K) = 1 ∧ etaQ c = 1 then 0
      else if etaQ c = -1 then 1 else 2
    let t3 : ℚ := if etaQ (2 : K) = 1 ∧ etaQ c = 1 then 2
      else if etaQ c = -1 then 1 else 0
    w 1 = (1 / 4) * (q + A + 1) + t1 ∧
    w 2 = (1 / 4) * (q - A - 7) ∧
    w 3 = t3 ∧
    w 4 = (1 / 16) * (q + A - 3 + 4 * e2 * (1 + ec)) ∧
    w 0 = q - (w 1 + w 2 + w 3 + w 4)

end Audit.A3774s6
