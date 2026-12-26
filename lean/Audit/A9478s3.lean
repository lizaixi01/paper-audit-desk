import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9478s3

noncomputable def graphDegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {w : V // G.Adj v w}

def IsBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ {u v : V}, G.Adj u v → color u ≠ color v

def HasSimpleCycleOfLength {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ c : ZMod l → V,
    Function.Injective c ∧
      ∀ i : ZMod l, G.Adj (c i) (c (i + 1))

def OddGirthAtLeast {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ l : ℕ, 3 ≤ l → Odd l → l < m → ¬ HasSimpleCycleOfLength G l

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (n k : ℕ),
    1 ≤ k →
    Fintype.card V = n →
    OddGirthAtLeast G (2 * k + 1) →
    (∀ v : V, 2 * n < (2 * k + 1) * graphDegree G v) →
    IsBipartiteGraph G

end Audit.A9478s3
