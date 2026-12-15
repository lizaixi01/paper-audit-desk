import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s3

structure Graph where
  V : Type
  fintypeV : Fintype V
  edgeCount : V → V → ℕ
  edgeCount_symm : ∀ u v : V, edgeCount u v = edgeCount v u
  noLoops : ∀ v : V, edgeCount v v = 0
  connected : ∀ u v : V,
    Relation.ReflTransGen (fun x y : V => 0 < edgeCount x y) u v

def M (G : Graph) : Type := G.V → ℤ

def laplacianAt (G : Graph) (f : M G) (v : G.V) : ℤ :=
  G.fintypeV.elems.sum (fun w => (G.edgeCount v w : ℤ) * (f v - f w))

def claim_1 : Prop :=
  ∀ (G : Graph) (f : M G),
    (∃ u v : G.V, f u ≠ f v) →
      ((∃ v : G.V,
          (∀ w : G.V, f v ≥ f w) ∧ laplacianAt G f v > 0) ∧
       (∃ v : G.V,
          (∀ w : G.V, f v ≤ f w) ∧ laplacianAt G f v < 0))

end Audit.A3560s3
