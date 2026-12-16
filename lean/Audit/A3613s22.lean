import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s22

def K3 : SimpleGraph (Fin 3) where
  Adj i j := i ≠ j

def twoK3 : SimpleGraph (Fin 3 × Fin 2) where
  Adj i j := i.1 ≠ j.1 ∧ i.2 = j.2

def K3bipartite : SimpleGraph (Fin 3 × Fin 2) where
  Adj i j := i.2 ≠ j.2 ∧ i.1 ≠ j.1

def isHom (G : SimpleGraph (Fin 3 × Fin 2)) (H : SimpleGraph (Fin 3)) (f : Fin 3 × Fin 2 → Fin 3) : Prop :=
  ∀ i j, G.Adj i j → H.Adj (f i) (f j)

def hasBalancedWeight (f : Fin 3 × Fin 2 → Fin 3) : Prop :=
  ∀ k : Fin 3, (Finset.univ.filter (fun v => f v = k)).card = 2

def claim_1 : Prop :=
  (@Finset.filter (Fin 3 × Fin 2 → Fin 3) (fun f => isHom twoK3 K3 f ∧ hasBalancedWeight f) (fun f => Classical.propDecidable _) Finset.univ).card = 36 ∧
  (@Finset.filter (Fin 3 × Fin 2 → Fin 3) (fun f => isHom K3bipartite K3 f ∧ hasBalancedWeight f) (fun f => Classical.propDecidable _) Finset.univ).card = 24

end Audit.A3613s22
