import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s10

abbrev Q10Vec (m : ℕ) := Fin m → ZMod 2
abbrev Q10Word (m : ℕ) := Q10Vec m → ZMod 2 × ZMod 2

-- Nonzero x index the simplex columns. The zero column appends the zero symbol.
def q10Eval {m : ℕ} (u x : Q10Vec m) : ZMod 2 :=
  Finset.univ.sum (fun i => u i * x i)

-- The pair (a,b) denotes a + ω b. The last two generators add constant pairs.
def q10Code {m : ℕ} (f : Q10Vec m → Q10Vec m) : Set (Q10Word m) :=
  {w | ∃ (u : Q10Vec m) (a b : ZMod 2), ∀ x,
    w x = (q10Eval u x + a, q10Eval (f u) x + b)}

def q10Dual {m : ℕ} (C : Set (Q10Word m)) : Set (Q10Word m) :=
  {w | ∀ v ∈ C, Finset.univ.sum
    (fun x => (w x).1 * (v x).2 + (w x).2 * (v x).1) = 0}

def q10Weight {m : ℕ} (w : Q10Word m) : ℕ :=
  (Finset.univ.filter (fun x => w x ≠ (0, 0))).card

-- For zero logical qubits the paper uses the nonzero words of the self-dual code.
def q10Weights {m : ℕ} (C : Set (Q10Word m)) (k : ℕ) : Set ℕ :=
  {d | ∃ w ∈ q10Dual C,
    (if k = 0 then w ≠ (fun _ => (0, 0)) else w ∉ C) ∧ q10Weight w = d}

-- Aut(S_m) acts as GL(m,2) on the simplex messages.
def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m →
  ∀ (f : Q10Vec m → Q10Vec m), Function.Bijective f →
    (∀ u v : Q10Vec m, f (fun i => u i + v i) = (fun i => f u i + f v i)) →
    (∀ u : Q10Vec m, u ≠ (fun _ => 0) → f u ≠ u) →
    let G := q10Code f
    let k := 2 ^ m - m - 2
    k + (m + 2) = 2 ^ m ∧
    G.ncard = 2 ^ (m + 2) ∧
    G ⊆ q10Dual G ∧
    (k = 0 → G = q10Dual G) ∧
    IsLeast (q10Weights G k) 3

end Audit.A4037s10
