import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s5

noncomputable def rowLength (partition : List Nat) (a : Nat) : Nat :=
  partition.getD a 0

noncomputable def sumRows (partition : List Nat) (k : Nat) : Nat :=
  (List.range k).foldl (fun total b => total + rowLength partition b) 0

noncomputable def transposeCount (partition : List Nat) (t : Nat) : Nat :=
  (List.range partition.length).foldl
    (fun total b => if rowLength partition b ≥ t then total + 1 else total) 0

noncomputable def sumColumns (partition : List Nat) (k : Nat) : Nat :=
  (List.range k).foldl
    (fun total t => total + transposeCount partition (t + 1)) 0

noncomputable def boxesDegree (L : Nat) (partition : List Nat) (a s : Nat) : Nat :=
  L - sumRows partition a - sumColumns partition s + a * s

noncomputable def onDiagram (partition : List Nat) (a s : Nat) : Prop :=
  a < partition.length ∧ s < rowLength partition a

noncomputable def onUpperRightBoundary
    (L : Nat) (partition : List Nat) (a s : Nat) : Prop :=
  onDiagram partition a s ∧ boxesDegree L partition a s = 0

noncomputable def plusEval (hbar : ℂ) (p : Polynomial ℂ) (u : ℂ) : ℂ :=
  p.eval (u + hbar / 2)

noncomputable def minusEval (hbar : ℂ) (p : Polynomial ℂ) (u : ℂ) : ℂ :=
  p.eval (u - hbar / 2)

noncomputable def isQSystem
    (L : Nat)
    (partition : List Nat)
    (hbar : ℂ)
    (Q : Nat → Nat → Polynomial ℂ) : Prop :=
  (∀ a s, onDiagram partition a s → (Q a s).Monic) ∧
  (∀ a s, onUpperRightBoundary L partition a s → Q a s = 1) ∧
  Q 0 0 = Polynomial.X ^ L ∧
  (∀ a s,
    onDiagram partition (a + 1) s →
    onDiagram partition a (s + 1) →
    onDiagram partition (a + 1) (s + 1) →
    ∃ c : ℂ,
      c ≠ 0 ∧
      ∀ u : ℂ,
        (Q (a + 1) s).eval u * (Q a (s + 1)).eval u =
          c * ((plusEval hbar (Q (a + 1) (s + 1)) u) *
            (minusEval hbar (Q a s) u) -
            (minusEval hbar (Q (a + 1) (s + 1)) u) *
            (plusEval hbar (Q a s) u))) ∧
  (∀ a s, onDiagram partition a s → (Q a s).degree = boxesDegree L partition a s)

def claim_1 : Prop :=
  ∃ (L M : Nat) (hbar : ℂ) (Q : Nat → Nat → Polynomial ℂ),
    L = 12 ∧ M = 5 ∧
    2 * M ≤ L ∧
    isQSystem L [L - M, M] hbar Q ∧
    plusEval hbar (Q 1 0) 0 ^ L - minusEval hbar (Q 1 0) 0 ^ L = 0

end Audit.A3559s5
