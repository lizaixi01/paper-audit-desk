import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8655

-- Repair of A7326 claim_2 to claim_6: the graph S^k is now the literally
-- printed one. The printed edge set (arXiv 1909.08285, §2) is
-- E(S^k) = {{i s, i t} : i in [3]_0, {s, t} in E(S^{k-1})}
--          union {{i j^{k-1}, j i^{n-1}} : i, j in [3]_0, i = j}.
-- The condition is printed as i = j (not i != j), and the second endpoint
-- j i^{n-1} can only be a vertex of S^k when its length n equals k, so its
-- tail has length k - 1. With i = j both endpoints of a connecting pair are
-- the constant word i^k, so the connecting part contributes only loops.
-- The colouring notions are unchanged from A7326.

def noWalkUpTo {V : Type} (G : SimpleGraph V) (u v : V) (s : Nat) : Prop :=
  ∀ L : Nat, L ≤ s → ¬ ∃ p : G.Walk u v, p.length = L

def IsPackingColoring {V : Type} (G : SimpleGraph V) (s : Nat → Nat) (k : Nat)
    (c : V → Fin k) : Prop :=
  ∀ i : Fin k, ∀ u v : V, u ≠ v → c u = i → c v = i → noWalkUpTo G u v (s (i.val + 1))

def HasPackingColoring {V : Type} (G : SimpleGraph V) (s : Nat → Nat) (k : Nat) : Prop :=
  ∃ c : V → Fin k, IsPackingColoring G s k c

def PackingChromaticEq {V : Type} (G : SimpleGraph V) (s : Nat → Nat) (m : Nat) : Prop :=
  HasPackingColoring G s m ∧ ∀ k : Nat, k < m → ¬ HasPackingColoring G s k

def packingSeq (d n : Nat) : Nat → Nat := fun i => d + (i - 1) / n

abbrev SWord := List (Fin 3)

-- Printed adjacency step: recursive copies with a common first symbol, plus
-- the printed connecting pairs {i j^{k-1}, j i^{k-1}} under the printed
-- condition i = j (here a = i and b = j, so a = b is required; the tail of
-- the first word is constantly j and the tail of the second constantly i).
def sierpStepPrinted : SWord → SWord → Prop
  | [], [] => False
  | a :: xs, b :: ys =>
      (a = b ∧ sierpStepPrinted xs ys) ∨
      (a = b ∧ xs.length = ys.length ∧ (∀ x ∈ xs, x = b) ∧ (∀ y ∈ ys, y = a))
  | _, _ => False

def sierpGraphPrinted : SimpleGraph SWord := SimpleGraph.fromRel sierpStepPrinted

def SGraph (k : Nat) : SimpleGraph {w : SWord // w.length = k} :=
  SimpleGraph.induce {w : SWord | w.length = k} sierpGraphPrinted

def extreme (k : Nat) (i : Fin 3) : SWord := List.replicate k i

def TStep (k : Nat) (u v : {w : SWord // w.length = k}) : Prop :=
  sierpStepPrinted u.1 v.1 ∨
  (∃ i j : Fin 3, i ≠ j ∧ u.1 = extreme k i ∧ v.1 = extreme k j)

def TGraph (k : Nat) : SimpleGraph {w : SWord // w.length = k} :=
  SimpleGraph.fromRel (TStep k)

def claim_2 : Prop :=
  ∀ (k l b n d : Nat), 1 ≤ n → 1 ≤ d → l ≤ k →
    HasPackingColoring (TGraph l) (packingSeq n d) b →
    d + (b - 1) / n ≤ 2 ^ l →
    HasPackingColoring (SGraph k) (packingSeq d n) b

def claim_3 : Prop :=
  ∀ k : Nat, 5 ≤ k → PackingChromaticEq (SGraph k) (packingSeq 1 1) 8

def claim_4 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2 ≤ n →
    ((3 ≤ k ∧ n = 2 → PackingChromaticEq (SGraph k) (packingSeq 1 n) 4) ∧
     (¬ (3 ≤ k ∧ n = 2) → PackingChromaticEq (SGraph k) (packingSeq 1 n) 3))

def claim_5 : Prop :=
  (∀ k : Nat, 6 ≤ k →
    HasPackingColoring (SGraph k) (packingSeq 2 2) 8 ∧
    ¬ HasPackingColoring (SGraph k) (packingSeq 2 2) 6) ∧
  PackingChromaticEq (SGraph 2) (packingSeq 2 2) 6 ∧
  (∀ k : Nat, 3 ≤ k → k ≤ 5 → PackingChromaticEq (SGraph k) (packingSeq 2 2) 7)

def claim_6 : Prop :=
  (∀ k : Nat, (k = 2 ∨ k = 3) → PackingChromaticEq (SGraph k) (packingSeq 2 3) 5) ∧
  (∀ k : Nat, 4 ≤ k → PackingChromaticEq (SGraph k) (packingSeq 2 3) 6)

end Audit.A8655
