import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s23

open Finset SimpleGraph

def highCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ := (univ.filter (fun v => G.degree v = G.maxDegree)).card

def degreeCounts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℕ) : Prop :=
  let n := Fintype.card V
  (univ.filter (fun v => G.degree v = n - 1)).card = a ∧
  (univ.filter (fun v => G.degree v = n - 2)).card = b

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := Fintype.card V
    let K := highCount G
    4 ≤ N → G.maxDegree = G.minDegree + 1 →
    ¬ (K = 1 ∨ N - K = 1) →
    ¬ (degreeCounts G (N - 2) 2 ∨ degreeCounts G 2 (N - 2)) →
    let n : ℝ := N
    let k : ℝ := K
    let m : ℝ := G.edgeFinset.card
    let d : ℝ := G.minDegree
    2 * m / (n * (m + n)) + 1 / (4 * (m + n) ^ 2) < k * (n - k) / n ^ 2 ∧
    2 * m = d * n + k ∧
    ((k = 2 ∨ n - k = 2) → d ≤ n - 3 ∧ 2 * m ≤ d * n + n - 2 ∧ d * n + n - 2 ≤ n ^ 2 - 2 * n - 2) ∧
    ((3 ≤ k ∧ 3 ≤ n - k) → 6 ≤ n ∧ 2 * m ≤ d * n + n - 3 ∧ d * n + n - 3 ≤ (n - 2) * n + n - 3)

end Audit.A3835s23
