import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s15

def IsEdgeMetricGenerator {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : {p : V × V // G.Adj p.1 p.2},
    ¬ (e₁.1.1 = e₂.1.1 ∧ e₁.1.2 = e₂.1.2) →
    ¬ (e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1) →
    ∃ w ∈ S, min (G.dist w e₁.1.1) (G.dist w e₁.1.2) ≠
      min (G.dist w e₂.1.1) (G.dist w e₂.1.2)

noncomputable def edim {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

def ThreeSatSatisfiable {n m : ℕ}
    (C : Fin m → Fin 3 → Fin n × Bool) : Prop :=
  ∃ a : Fin n → Bool, ∀ j, ∃ k,
    a (C j k).1 = (C j k).2

def satPairs : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (3, 1), (3, 2), (1, 4),
    (4, 5), (4, 6), (2, 7), (7, 8), (7, 9)]

def IsReductionGraph {n m : ℕ}
    (C : Fin m → Fin 3 → Fin n × Bool)
    {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∃ T F : Fin n → V, ∃ κ : Fin m → Fin 10 → V,
    Function.Injective
      (fun p : Fin n × Bool => if p.2 then T p.1 else F p.1) ∧
    Function.Injective (fun p : Fin m × Fin 10 => κ p.1 p.2) ∧
    (∀ j, ∀ p ∈ satPairs, G.Adj (κ j p.1) (κ j p.2)) ∧
    (∀ j k, (C j k).2 = true →
      G.Adj (T (C j k).1) (κ j 0) ∧ G.Adj (F (C j k).1) (κ j 1)) ∧
    (∀ j k, (C j k).2 = false →
      G.Adj (T (C j k).1) (κ j 1) ∧ G.Adj (F (C j k).1) (κ j 0)) ∧
    (∀ j i, (∀ k, ¬ (C j k = (i, true) ∨ C j k = (i, false))) →
      G.Adj (T i) (κ j 1)) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → G.Adj (κ j₁ 1) (κ j₂ 1))

def claim_1 : Prop :=
  ∀ n m : ℕ, ∀ C : Fin m → Fin 3 → Fin n × Bool,
    ThreeSatSatisfiable C →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsReductionGraph C G → edim G = 2 * m + n

end Audit.A3322s15
