import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2405s3

def kStarAdj (n k : ℕ) (u v : Fin n) : Prop := u ≠ v ∧ (u.val < k ∨ v.val < k)

instance kStarAdjDec (n k : ℕ) : DecidableRel (kStarAdj n k) :=
  fun u v => by
    unfold kStarAdj
    infer_instance

def kStarGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj := kStarAdj n k
  symm := ⟨fun u v h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

instance kStarGraphDec (n k : ℕ) : DecidableRel (kStarGraph n k).Adj :=
  fun u v => kStarAdjDec n k u v

def prod2 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
    (G.degree p.1 * G.degree p.2)

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k + 1 ≤ n →
    prod2 n (kStarGraph n k) = (n - k) ^ (k * (n - k)) * k ^ (k * (n - k))

end Audit.A2405s3
