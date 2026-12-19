import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s26

def bipartiteNbr {k h : ℕ} (adj : Fin k → Fin h → Prop) [DecidableRel adj] (j : Fin h) :
    Finset (Fin k) :=
  Finset.univ.filter (fun i => adj i j)

def vecSupp {F : Type} [Zero F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def MatchesGraph {F : Type} [Zero F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) [DecidableRel adj] (c : Fin h → Fin k → F) : Prop :=
  ∀ j : Fin h, vecSupp (c j) = bipartiteNbr adj j

def InGeneralPosition {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ (I : Finset (Fin k)) (J : Finset (Fin h)) (e : I ≃ J),
    (∀ i : I, adj i.val (e i).val) →
    (Matrix.of (fun (i : I) (j : I) => c (e j).val i.val)).det ≠ 0

def IsEliminated {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) [DecidableRel adj] (c : Fin h → Fin k → F)
    (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∃ μ : Fin h → F,
    (∀ j ∈ J, μ j ≠ 0) ∧
    I = J.biUnion (bipartiteNbr adj) \ vecSupp (∑ j ∈ J, μ j • c j)

/-- Corollary 25 (p. 16) with Definitions 18, 19, 23 and Theorem 24 context of arXiv:1106.3625v1:
If vectors c_1, ..., c_h in F_q^k with supports matching G([k], [h], E) are in general position
and the set I can be eliminated from the union of neighborhoods of j in J, then |I| <= |J| - 1
(written without natural-number subtraction as |I| + 1 <= |J|). -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k h : ℕ) (adj : Fin k → Fin h → Prop) [DecidableRel adj]
    (c : Fin h → Fin k → F) (I : Finset (Fin k)) (J : Finset (Fin h)),
    MatchesGraph adj c →
    InGeneralPosition adj c →
    IsEliminated adj c I J →
    I.card + 1 ≤ J.card

end Audit.A5121s26
