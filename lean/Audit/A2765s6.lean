import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s6

noncomputable def qRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧
    ∀ i, ∑ j,
      ((if G.Adj i j then (1 : ℝ) else 0) +
        (if i = j then (G.degree i : ℝ) else 0)) * v j = x * v i}

def HasHamiltonianPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ f : Fin (Fintype.card V + 1) → V,
    Function.Injective f ∧
    ∀ i : Fin (Fintype.card V), G.Adj (f i.castSucc) (f i.succ)

def HasHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ f : Fin (Fintype.card V) → V,
    Function.Injective f ∧
    ∀ i : Fin (Fintype.card V),
      G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (Fin.pos i)⟩)

def TwoDisjointComplete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
    (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)

def TwoCompleteOneCommon {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ A B : Finset V, ∃ z : V,
    z ∈ A ∧ z ∈ B ∧ (A ∩ B).erase z = ∅ ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
    (∀ x ∈ A, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
    (∀ x ∈ Finset.univ \ (A ∪ B), ∀ y, ¬ G.Adj x y)

def CompleteBipartiteSizes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ c : V → Fin 2,
    (∀ x y, G.Adj x y → c x ≠ c y) ∧
    (∀ x y, c x ≠ c y → G.Adj x y) ∧
    Fintype.card {x // c x = 0} = a ∧
    Fintype.card {x // c x = 1} = b

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let H := Gᶜ
    (qRadius H ≤ (n : ℝ) →
      (HasHamiltonianPath G ∨ TwoDisjointComplete G ∨
        (∃ k : ℕ, n = 2 * k ∧ CompleteBipartiteSizes G (k - 1) (k + 1)))) ∧
    (qRadius H ≤ (n : ℝ) - 1 →
      (HasHamiltonianCycle G ∨ TwoCompleteOneCommon G ∨
        (Odd n ∧ CompleteBipartiteSizes G (n / 2) ((n + 1) / 2))))

end Audit.A2765s6
