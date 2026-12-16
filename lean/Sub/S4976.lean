import Audit.A3957

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4976

/-- Lemma 2.6 (gkincid): membership in G_k(P) is equivalent to being
counted by at least k ordered pairs (p,q) in P × P with g p = q. -/
theorem prove_claim_7 : Audit.A3957.claim_7 := by
  intro P g k
  unfold Audit.A3957.GkSet
  change k ≤ (P.filter (fun y => g.1 y ∈ P)).card ↔
    k ≤ ((P.product P).filter (fun pq => g.1 pq.1 = pq.2)).card
  have hcard :
      (P.filter (fun y => g.1 y ∈ P)).card =
        ((P.product P).filter (fun pq => g.1 pq.1 = pq.2)).card := by
    apply Finset.card_bij (fun y _ => (y, g.1 y))
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      simpa using Finset.mem_filter.mpr
        ⟨show (y, g.1 y) ∈ P.product P from
          Finset.mem_product.mpr ⟨hy.1, hy.2⟩, rfl⟩
    · intro y hy z hz heq
      exact congrArg Prod.fst heq
    · intro pq hpq
      rw [Finset.mem_filter] at hpq
      refine ⟨pq.1, ?_, Prod.ext rfl hpq.2⟩
      have hpq' := Finset.mem_product.mp hpq.1
      exact Finset.mem_filter.mpr ⟨hpq'.1, by rw [hpq.2]; exact hpq'.2⟩
  rw [hcard]

end Sub.S4976
