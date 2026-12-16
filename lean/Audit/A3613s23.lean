import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s23

def K3 : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)

def disjUnion (t : ℕ) {V : Type} (G : SimpleGraph V) : SimpleGraph (Fin t × V) :=
  SimpleGraph.fromRel (fun p q => p.1 = q.1 ∧ G.Adj p.2 q.2)

def bdc {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel
    (fun p q => G.Adj p.1 q.1 ∧ ((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0)))

noncomputable def wgt (act : Fin 3 → ℝ) {V : Type} [Fintype V] {G : SimpleGraph V}
    (f : SimpleGraph.Hom G K3) : ℝ :=
  ∏ v : V, act (f v)

def claim_1 : Prop :=
  ∀ ℓ : ℕ, 5 ≤ ℓ → ∀ act : Fin 3 → ℝ, (∀ i, 0 < act i) →
    ∃ F : SimpleGraph.Hom (disjUnion (2 * ℓ) K3) K3 →
      SimpleGraph.Hom (disjUnion ℓ (bdc K3)) K3,
      Function.Injective F ∧ ∀ f, wgt act (F f) = wgt act f

end Audit.A3613s23
