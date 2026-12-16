import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s5

open scoped Classical in
noncomputable def eta {K : Type} [Field K] (α : K) : ℤ :=
  if α = 0 then 0 else if IsSquare α then 1 else -1

noncomputable def cDelta {K : Type} [Field K] [Fintype K] (F : K → K) (c a b : K) : ℕ :=
  Set.ncard {x : K | F (x + a) - c * F x = b}

noncomputable def cOmega {K : Type} [Field K] [Fintype K] (F : K → K) (c : K) (i : ℕ) : ℕ :=
  Set.ncard {b : K | cDelta F c 1 b = i}

noncomputable def frobTrace {K : Type} [Field K] [Fintype K] (c : K) : ℤ :=
  (Set.ncard {p : K × K | p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - c ^ 2)} : ℤ) + 1
    - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (hp : p.Prime) (hpodd : Odd p) (hn : n ≥ 1) (K : Type)
    [Field K] [Fintype K] (hK : Fintype.card K = p ^ n) (c : K),
    c ≠ 0 → c ≠ 1 → c ≠ -1 →
    eta (-1 : K) = 1 → eta (1 - c) = 1 → eta (1 + c) = -1 →
    let F : K → K := fun x => x ^ ((p ^ n + 1) / 2)
    let ω : ℕ → ℚ := fun i => (cOmega F c i : ℚ)
    let a : ℚ := (frobTrace c : ℚ)
    ω 1 = ((p : ℚ) ^ n + a + 1) / 4 +
        (if eta (2 : K) = 1 ∧ eta c = 1 then 2 else if eta c = -1 then 1 else 0) ∧
    ω 2 = ((p : ℚ) ^ n - a - 7) / 4 ∧
    ω 3 = (if eta c = -1 then 1 else 0) ∧
    ω 4 = ((p : ℚ) ^ n + a - 3 - 4 * (eta (2 : K) : ℚ) * (1 + (eta c : ℚ))) / 16 ∧
    ω 0 = (p : ℚ) ^ n - (ω 1 + ω 2 + ω 3 + ω 4)

end Audit.A3774s5
