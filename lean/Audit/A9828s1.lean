import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9828s1

def arrowPath (n m : ℕ) (E : Finset (Fin m × Fin m)) : Prop :=
  (∀ e ∈ E, e.1 < e.2) ∧
  ∀ color : Fin m × Fin m → Bool, ∃ (f : Fin n → Fin m) (b : Bool), Function.Injective f ∧
    ∀ i j : Fin n, j.val = i.val + 1 →
      let e := (min (f i) (f j), max (f i) (f j))
      e ∈ E ∧ color e = b

noncomputable def sizeRamsey (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (m : ℕ) (E : Finset (Fin m × Fin m)), E.card = k ∧ arrowPath n m E}

def claim_1 : Prop :=
  (∀ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C < (sizeRamsey n : ℝ) / n) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |(sizeRamsey n : ℝ) / (n:ℝ)^2| < ε)

end Audit.A9828s1
