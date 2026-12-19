import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7913

open SimpleGraph Finset Filter
abbrev GraphN (n : ℕ) := SimpleGraph (Fin n)

-- Unlabelled subgraphs. In a triangle-free graph a pentagon has no chord.
noncomputable def pentagons {n : ℕ} (G : GraphN n) := G.copyCount (cycleGraph 5)

def target (n : ℕ) := ∏ i ∈ range 5, ((n+i)/5)

def extremal {n : ℕ} (G : GraphN n) : Prop :=
  G.CliqueFree 3 ∧ ∀ H : GraphN n, H.CliqueFree 3 → pentagons H ≤ pentagons G

def attained (n : ℕ) : Prop :=
  IsGreatest {a : ℕ | ∃ G : GraphN n, G.CliqueFree 3 ∧ pentagons G = a} (target n)

def balancedBlow {n : ℕ} (G : GraphN n) : Prop :=
  ∃ side : Fin n → Fin 5,
    (∀ x y, G.Adj x y ↔ (cycleGraph 5).Adj (side x) (side y)) ∧
    ∀ i j : Fin 5, (univ.filter fun v => side v = i).card ≤
      (univ.filter fun v => side v = j).card + 1

-- On eight vertices the extra edges join antipodal vertices of the cycle.
def ladder : GraphN 8 := fromRel fun u v => v = u+1 ∨ v = u+4

def claim_1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, (5 ∣ n ∨ N ≤ n) →
    attained n ∧ ∀ G : GraphN n, extremal G ↔ balancedBlow G

def claim_2 : Prop :=
  ∀ n : ℕ, attained n ∧ (5 ≤ n → ∀ G : GraphN n,
    extremal G ↔ balancedBlow G ∨ (n = 8 ∧ Nonempty (SimpleGraph.Iso G ladder)))

def twoNeighbours {n : ℕ} (G : GraphN n) (c : (cycleGraph 5).Copy G) : Prop :=
  ∀ v, (∀ i, c i ≠ v) → {i : Fin 5 | G.Adj v (c i)}.ncard = 2

def claim_3 : Prop :=
  ∀ (n : ℕ) (G : GraphN n), 10 ≤ n → extremal G →
    ∃ c : (cycleGraph 5).Copy G, twoNeighbours G c

end Audit.A7913
