import Audit.A2192
import Audit.A2192s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2192s1

open Matrix
open Classical

theorem alpha_readback {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) :
    Audit.A2192.matAα G a = Audit.A2192s1.alphaMatrix G a := by
  ext u v
  unfold Audit.A2192.matAα Audit.A2192.matDeg Audit.A2192.matAdj Audit.A2192s1.alphaMatrix
  change a * (Matrix.diagonal (fun x => (G.degree x : ℝ)) u v) +
    (1-a)*G.adjMatrix ℝ u v =
      a * (if u = v then (G.degree u : ℝ) else 0) + (1-a)*G.adjMatrix ℝ u v
  rw [Matrix.diagonal_apply]

theorem radius_readback {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) :
    Audit.A2192.spectralRadius (Audit.A2192.matAα G a) = Audit.A2192s1.graphRadius G a := by
  unfold Audit.A2192.spectralRadius Audit.A2192s1.graphRadius
  rw [alpha_readback G a]
  congr 1
  ext x
  change (∃ z : ℂ, ((Audit.A2192s1.alphaMatrix G a).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ x = ‖z‖) ↔
    ∃ z : ℂ, ((Audit.A2192s1.alphaMatrix G a).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ = x
  exact ⟨fun ⟨z,hz,hx⟩ => ⟨z,hz,hx.symm⟩,fun ⟨z,hz,hx⟩ => ⟨z,hz,hx.symm⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2192.claim_1 ↔ Audit.A2192s1.claim_1 := by
  unfold Audit.A2192.claim_1 Audit.A2192s1.claim_1 Audit.A2192s1.bound
  constructor
  · intro h
    constructor
    · intro n T a hT hΔ ha ha'
      rw [← radius_readback T a]
      exact h.1 n T a hT hΔ ha ha'
    · intro Δ a hΔ ha ha' ε hε
      obtain ⟨n,T,hT,hM,hb⟩ := h.2 Δ a hΔ ha ha' ε hε
      rw [radius_readback T a] at hb
      exact ⟨n,T,hT,hM,hb⟩
  · intro h
    constructor
    · intro n T a hT hΔ ha ha'
      rw [radius_readback T a]
      exact h.1 n T a hT hΔ ha ha'
    · intro Δ a hΔ ha ha' ε hε
      obtain ⟨n,T,hT,hM,hb⟩ := h.2 Δ a hΔ ha ha' ε hε
      rw [← radius_readback T a] at hb
      exact ⟨n,T,hT,hM,hb⟩

end Sub.S2192s1
