import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s16

noncomputable def bHyp (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (B : Set (Finset V × Finset V)) : Prop :=
  (∀ p ∈ B, (p.2, p.1) ∈ B) ∧
  (Finset.univ ∈ E) ∧
  (∀ T ∈ E, 2 < T.card →
    ∃ A1 ∈ E, ∃ A2 ∈ E, T = A1 ∪ A2 ∧ max A1.card A2.card < T.card ∧ (A1, A2) ∈ B)

noncomputable def setMarg {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (μ : (V → W) → ℝ) (A : Finset V) (g : (↑A : Type) → W) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f : V → W => ∀ a : (↑A : Type), f a.val = g a), μ f

def resU {V W : Type} {A C : Finset V} (h : A ⊆ C)
    (g : (↑C : Type) → W) : (↑A : Type) → W :=
  fun a => g ⟨a.val, h a.property⟩

def subLeft {V : Type} [DecidableEq V] (A1 A2 : Finset V) : A1 ⊆ A1 ∪ A2 :=
  fun a ha => Finset.mem_union.mpr (Or.inl ha)

def subRight {V : Type} [DecidableEq V] (A1 A2 : Finset V) : A2 ⊆ A1 ∪ A2 :=
  fun a ha => Finset.mem_union.mpr (Or.inr ha)

def interSubUnion {V : Type} [DecidableEq V] (A1 A2 : Finset V) : A1 ∩ A2 ⊆ A1 ∪ A2 :=
  fun a ha => Finset.mem_union.mpr (Or.inl ((Finset.mem_inter.mp ha).1))

noncomputable def ciPair {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (μ : (V → W) → ℝ) (A1 A2 : Finset V) : Prop :=
  ∀ g : (↑(A1 ∪ A2) : Type) → W,
    setMarg μ (A1 ∪ A2) g =
      (if setMarg μ (A1 ∩ A2) (resU (interSubUnion A1 A2) g) = 0 then 0
       else setMarg μ A1 (resU (subLeft A1 A2) g) *
            setMarg μ A2 (resU (subRight A1 A2) g) /
            setMarg μ (A1 ∩ A2) (resU (interSubUnion A1 A2) g))

noncomputable def edgeMaps {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset V) :
    Finset ((↑A : Type) → W) :=
  Finset.univ.filter (fun f : (↑A : Type) → W =>
    ∀ x y : (↑A : Type), x ≠ y → G.Adj (f x) (f y))

noncomputable def uniformEdge {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset V) (g : (↑A : Type) → W) : ℝ :=
  if g ∈ edgeMaps G A then 1 / ((edgeMaps G A).card : ℝ) else 0

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (B : Set (Finset V × Finset V)),
    bHyp V E B →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      0 < G.edgeFinset.card →
      ∀ μ1 μ2 : (V → W) → ℝ,
        (∀ f, 0 ≤ μ1 f) → (∑ f : V → W, μ1 f) = 1 →
        (∀ f, 0 ≤ μ2 f) → (∑ f : V → W, μ2 f) = 1 →
        (∀ A1 ∈ E, ∀ A2 ∈ E, (A1, A2) ∈ B → ciPair μ1 A1 A2) →
        (∀ A ∈ E, A.card = 2 → ∀ g : (↑A : Type) → W, setMarg μ1 A g = uniformEdge G A g) →
        (∀ A1 ∈ E, ∀ A2 ∈ E, (A1, A2) ∈ B → ciPair μ2 A1 A2) →
        (∀ A ∈ E, A.card = 2 → ∀ g : (↑A : Type) → W, setMarg μ2 A g = uniformEdge G A g) →
        μ1 = μ2

end Audit.A3076s16
