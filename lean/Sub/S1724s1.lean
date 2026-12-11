import Mathlib
import Audit.A1724
import Audit.A1724s1

set_option autoImplicit false

namespace Sub.S1724s1

theorem solution : Audit.A1724.claim_1 ↔ Audit.A1724s1.claim_1 := by
  have hnotA : ¬ Audit.A1724.claim_1 := by
    intro h
    have hg := h 5 (fun (u v : Fin 5) => (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val) (by decide) (by decide) (by decide)
    have hbad : Audit.A1724.spectralBipartite (fun (u v : Fin 5) => (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val) = false := by decide
    rw [hbad] at hg
    simp at hg
  have hnotS : ¬ Audit.A1724s1.claim_1 := by
    intro h
    have a01 : (SimpleGraph.cycleGraph 5).Adj 0 1 := by
      first
      | decide
      | simp [SimpleGraph.cycleGraph_adj] <;> norm_num [SimpleGraph.cycleGraph_adj]
      | norm_num [SimpleGraph.cycleGraph_adj]
    have a12 : (SimpleGraph.cycleGraph 5).Adj 1 2 := by
      first
      | decide
      | simp [SimpleGraph.cycleGraph_adj] <;> norm_num [SimpleGraph.cycleGraph_adj]
      | norm_num [SimpleGraph.cycleGraph_adj]
    have a23 : (SimpleGraph.cycleGraph 5).Adj 2 3 := by
      first
      | decide
      | simp [SimpleGraph.cycleGraph_adj] <;> norm_num [SimpleGraph.cycleGraph_adj]
      | norm_num [SimpleGraph.cycleGraph_adj]
    have a34 : (SimpleGraph.cycleGraph 5).Adj 3 4 := by
      first
      | decide
      | simp [SimpleGraph.cycleGraph_adj] <;> norm_num [SimpleGraph.cycleGraph_adj]
      | norm_num [SimpleGraph.cycleGraph_adj]
    have a40 : (SimpleGraph.cycleGraph 5).Adj 4 0 := by
      first
      | decide
      | simp [SimpleGraph.cycleGraph_adj] <;> norm_num [SimpleGraph.cycleGraph_adj]
      | norm_num [SimpleGraph.cycleGraph_adj]
    have hle : SimpleGraph.pathGraph 5 ≤ SimpleGraph.cycleGraph 5 := by
      first
      | decide
      | intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.cycleGraph_adj, SimpleGraph.pathGraph_adj] <;> norm_num [SimpleGraph.cycleGraph_adj]
    have hconn : (SimpleGraph.cycleGraph 5).Connected := by
      first
      | exact SimpleGraph.cycleGraph_connected
      | exact SimpleGraph.cycleGraph_connected (by norm_num)
      | exact SimpleGraph.cycleGraph_connected.mpr (by norm_num)
      | exact (SimpleGraph.pathGraph_connected (n := 5)).monotone hle
      | exact SimpleGraph.Connected.monotone hle (SimpleGraph.pathGraph_connected (n := 5))
      | decide
      | exact (SimpleGraph.isHamiltonianCycle_cycleGraph (by norm_num)).connected
    have hclq : Audit.A1724s1.cliqueNumberEqTwo (SimpleGraph.cycleGraph 5) := by
      refine ⟨⟨0, 1, by decide, a01⟩, ?_⟩
      show ¬ ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (SimpleGraph.cycleGraph 5).Adj i j ∧ (SimpleGraph.cycleGraph 5).Adj i k ∧ (SimpleGraph.cycleGraph 5).Adj j k
      first
      | decide
      | intro htri
        obtain ⟨i, j, k, -, -, -, h1, h2, h3⟩ := htri
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [SimpleGraph.cycleGraph_adj] at h1 h2 h3 <;> norm_num [SimpleGraph.cycleGraph_adj] at h1 h2 h3
    classical
    have key := h 5 (SimpleGraph.cycleGraph 5) hconn hclq
    obtain ⟨c, hc⟩ := key.1
    have e01 := hc 0 1 a01
    have e12 := hc 1 2 a12
    have e23 := hc 2 3 a23
    have e34 := hc 3 4 a34
    have e40 := hc 4 0 a40
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3 <;> cases h4 : c 4 <;> simp [h0, h1, h2, h3, h4] at e01 e12 e23 e34 e40
  exact ⟨fun h => absurd h hnotA, fun h => absurd h hnotS⟩

end Sub.S1724s1
