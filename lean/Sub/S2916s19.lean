import Audit.A2916
import Audit.A2916s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s19

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2916.claim_19 ↔ Audit.A2916s19.claim_1 := by
  unfold Audit.A2916.claim_19 Audit.A2916s19.claim_1
  constructor
  · intro h k n H lam hk hp hn
    let G : Audit.A2916.KUniformHypergraph k n :=
      ⟨H.edges,H.order_ge,H.enough_vertices,H.uniform_size,H.has_edge⟩
    exact (h G hk hp lam hn).symm
  · intro h k n G hk hp lam hn
    let H : Audit.A2916s19.UniformGraph k n :=
      ⟨G.edges,G.hk,G.hn,G.uniform,G.nonempty_edges⟩
    exact (h H lam hk hp hn).symm

end Sub.S2916s19
