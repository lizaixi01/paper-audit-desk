import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s15

noncomputable def c1EdgeList (n : Nat) (adj : Fin n → Fin n → Prop) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val < p.2.val ∧ adj p.1 p.2)

noncomputable def c1Deg (n : Nat) (adj : Fin n → Fin n → Prop) (v : Fin n) : Nat := by
  classical
  exact (Finset.univ.filter (fun w : Fin n => adj v w)).card

def c1Reach (n : Nat) (adj : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y : Fin n => adj x y) u v

def c1IsSimple (n : Nat) (adj : Fin n → Fin n → Prop) : Prop :=
  (∀ v : Fin n, ¬ adj v v) ∧
  (∀ u v : Fin n, adj u v → adj v u)

def c1Connected (n : Nat) (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, c1Reach n adj u v

noncomputable def c1Q (n : Nat) (adj : Fin n → Fin n → Prop) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun u v =>
    if u = v then (c1Deg n adj u : ℤ)
    else if adj u v then 1 else 0

noncomputable def c1QPrincipal
    (n : Nat) (adj : Fin n → Fin n → Prop) (i : Fin n) : ℤ :=
  Matrix.det (fun (u v : {x : Fin n // x ≠ i}) =>
    c1Q n adj u.1 v.1)

def c1HAdj (n : Nat) (F : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u.val < v.val ∧ (u, v) ∈ F) ∨
  (v.val < u.val ∧ (v, u) ∈ F)

def c1HReach (n : Nat) (F : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y : Fin n => c1HAdj n F x y) u v

noncomputable def c1CompVerts
    (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w : Fin n => c1HReach n F v w)

noncomputable def c1CompEdges
    (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact F.filter (fun p : Fin n × Fin n =>
    c1HReach n F v p.1 ∧ c1HReach n F v p.2)

def c1IsTreeComp (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) : Prop :=
  (c1CompEdges n F v).card + 1 = (c1CompVerts n F v).card

def c1IsUnicyclicComp (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) : Prop :=
  (c1CompEdges n F v).card = (c1CompVerts n F v).card

def c1CompBipartite (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) : Prop :=
  ∃ color : Fin n → Bool,
    ∀ u w : Fin n,
      c1HReach n F v u →
      c1HReach n F v w →
      c1HAdj n F u w →
      color u ≠ color w

def c1IsOddUnicyclicComp
    (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) : Prop :=
  c1IsUnicyclicComp n F v ∧ ¬ c1CompBipartite n F v

def c1MinimalOfComp
    (n : Nat) (F : Finset (Fin n × Fin n)) (v : Fin n) : Prop :=
  ∀ w : Fin n, w.val < v.val → ¬ c1HReach n F v w

noncomputable def c1CCount (n : Nat) (F : Finset (Fin n × Fin n)) : Nat := by
  classical
  exact (Finset.univ.filter (fun v : Fin n =>
    c1MinimalOfComp n F v ∧ c1IsOddUnicyclicComp n F v)).card

def c1HasUniqueTreeAt
    (n : Nat) (F : Finset (Fin n × Fin n)) (i : Fin n) : Prop :=
  c1IsTreeComp n F i ∧
  ∀ v : Fin n, ¬ c1HReach n F i v → c1IsOddUnicyclicComp n F v

noncomputable def c1GoodSubgraphs
    (n : Nat) (adj : Fin n → Fin n → Prop) (i : Fin n) :
    Finset (Finset (Fin n × Fin n)) := by
  classical
  exact (c1EdgeList n adj).powerset.filter (fun F =>
    F.card = n - 1 ∧ c1HasUniqueTreeAt n F i)

def claim_1 : Prop :=
  ∀ (n : Nat),
    2 ≤ n →
    ∀ (adj : Fin n → Fin n → Prop),
      c1IsSimple n adj →
      c1Connected n adj →
      ∀ i : Fin n,
        c1QPrincipal n adj i =
          Finset.sum (c1GoodSubgraphs n adj i)
            (fun F => (4 : ℤ) ^ c1CCount n F)

end Audit.A3111s15
