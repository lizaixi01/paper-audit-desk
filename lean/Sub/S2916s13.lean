import Audit.A2916
import Audit.A2916s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s13

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2916.claim_13 ↔ Audit.A2916s13.claim_1 := by
  unfold Audit.A2916.claim_13 Audit.A2916s13.claim_1
  constructor
  · intro h
    constructor
    · intro k1 k2 n1 n2 H1 H2 d hk1 hk2 hlt v1 v2 hs1 hs2
      let G1 : Audit.A2916.KUniformHypergraph k1 n1 :=
        ⟨H1.edges,H1.order_ge,H1.enough_vertices,H1.uniform_size,H1.has_edge⟩
      let G2 : Audit.A2916.KUniformHypergraph k2 n2 :=
        ⟨H2.edges,H2.order_ge,H2.enough_vertices,H2.uniform_size,H2.has_edge⟩
      exact h.1 G1 G2 d v1 v2 hk1 hk2 hlt hs1 hs2
    · intro k1 k2 n1 n2 H1 H2 d hk1 hk2 hlt hc1 hc2
      let G1 : Audit.A2916.KUniformHypergraph k1 n1 :=
        ⟨H1.edges,H1.order_ge,H1.enough_vertices,H1.uniform_size,H1.has_edge⟩
      let G2 : Audit.A2916.KUniformHypergraph k2 n2 :=
        ⟨H2.edges,H2.order_ge,H2.enough_vertices,H2.uniform_size,H2.has_edge⟩
      exact h.2 G1 G2 d hk1 hk2 hlt hc1 hc2
  · intro h
    constructor
    · intro k1 k2 n1 n2 G1 G2 d v1 v2 hk1 hk2 hlt hs1 hs2
      let H1 : Audit.A2916s13.UniformGraph k1 n1 :=
        ⟨G1.edges,G1.hk,G1.hn,G1.uniform,G1.nonempty_edges⟩
      let H2 : Audit.A2916s13.UniformGraph k2 n2 :=
        ⟨G2.edges,G2.hk,G2.hn,G2.uniform,G2.nonempty_edges⟩
      exact h.1 H1 H2 d hk1 hk2 hlt v1 v2 hs1 hs2
    · intro k1 k2 n1 n2 G1 G2 d hk1 hk2 hlt hc1 hc2
      let H1 : Audit.A2916s13.UniformGraph k1 n1 :=
        ⟨G1.edges,G1.hk,G1.hn,G1.uniform,G1.nonempty_edges⟩
      let H2 : Audit.A2916s13.UniformGraph k2 n2 :=
        ⟨G2.edges,G2.hk,G2.hn,G2.uniform,G2.nonempty_edges⟩
      exact h.2 H1 H2 d hk1 hk2 hlt hc1 hc2

end Sub.S2916s13
