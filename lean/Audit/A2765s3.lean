import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s3

def turanGraph (r n : ℕ) : SimpleGraph (Fin n) where
  Adj := fun a b => a.val % r ≠ b.val % r
  symm := ⟨@fun a b h => Ne.symm h⟩
  loopless := ⟨@fun a h => h rfl⟩

def containsGraph {α β : Type*} (F : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  ∃ f : α → β, Function.Injective f ∧ ∀ u v : α, F.Adj u v → G.Adj (f u) (f v)

def isPartiteGraph {m : ℕ} (F : SimpleGraph (Fin m)) (k : ℕ) : Prop :=
  ∃ c : Fin m → Fin k, ∀ u v : Fin m, F.Adj u v → c u ≠ c v

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  letI := Classical.decRel G.Adj
  exact G.edgeFinset.card

noncomputable def edgeDifference {n : ℕ} (G H : SimpleGraph (Fin n)) : ℕ := by
  letI := Classical.decRel G.Adj
  letI := Classical.decRel H.Adj
  exact ((G.edgeFinset \ H.edgeFinset) ∪ (H.edgeFinset \ G.edgeFinset)).card

noncomputable def differsFromTuran (r n : ℕ) (G : SimpleGraph (Fin n)) (δ : ℝ) : Prop :=
  ∃ p : Fin n ≃ Fin n,
    (edgeDifference G ((turanGraph r n).map p) : ℝ) < δ * (n : ℝ) ^ 2

def claim_1 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
  ∀ m : ℕ, ∀ F : SimpleGraph (Fin m), isPartiteGraph F (r + 1) →
  ∀ δ : ℝ, 0 < δ →
  ∃ ε : ℝ, 0 < ε ∧
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (1 - 1 / (r : ℝ) - ε) * (n : ℝ) ^ 2 / 2 < (edgeCount G : ℝ) →
    containsGraph F G ∨ differsFromTuran r n G δ

end Audit.A2765s3
