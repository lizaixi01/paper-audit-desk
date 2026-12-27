import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s14

def IsRGraph (n r : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, e.card = r

def edgeCodegree {n : ℕ} (H : Finset (Finset (Fin n))) (R : Finset (Fin n)) : ℕ :=
  (H.filter (fun e => R ⊆ e)).card

def neighborVertices {n : ℕ} (H : Finset (Finset (Fin n))) (R : Finset (Fin n)) : Finset (Fin n) :=
  (H.filter (fun e => R ⊆ e)).biUnion (fun e => e \ R)

def IsIndependent {n : ℕ} (H : Finset (Finset (Fin n))) (Z : Finset (Fin n)) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ Z

def HasIndependentNeighborhoods (n r : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ R : Finset (Fin n), R.card = r - 1 → IsIndependent H (neighborVertices H R)

def claim_1 : Prop :=
  ∀ (n r t : ℕ) (H : Finset (Finset (Fin n))) (R : Finset (Fin n)),
    2 ≤ r →
    IsRGraph n r H →
    HasIndependentNeighborhoods n r H →
    R.card = r - 1 →
    edgeCodegree H R = t →
    (neighborVertices H R).card = t

end Audit.A3330s14
