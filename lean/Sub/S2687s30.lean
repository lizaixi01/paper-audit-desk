import Mathlib
import Audit.A2687
import Audit.A2687s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s30

theorem solution : Audit.A2687.claim_30 ↔ Audit.A2687s30.claim_1 := by
  constructor
  · intro h G hV hW
    let G' : Audit.A2687.GCDGraph := {
      μ := G.mu,
      V := G.V,
      W := G.W,
      E := G.E,
      P := ∅,
      f := G.f,
      g := G.g,
      μ_nonneg := G.mu_nonneg,
      V_pos := G.V_pos,
      W_pos := G.W_pos,
      E_sub := fun e he => Finset.mem_product.mpr (G.E_sub e he),
      P_prime := fun p hp => by simp at hp,
      dvd_V := fun p hp => by simp at hp,
      dvd_W := fun p hp => by simp at hp,
      gcd_E := fun p hp => by simp at hp,
      exact_V := fun p hp => by simp at hp,
      exact_W := fun p hp => by simp at hp
    }
    have hU : Audit.A2687.unused G' ∅ := fun p hp => by simp at hp
    have htail : Audit.A2687.tailScale ∅ = 1 := by
      unfold Audit.A2687.tailScale
      have hset : {a : ℝ | ∃ S : Finset ℕ, (∀ p ∈ S, p ∈ (∅ : Set ℕ) ∧ p.Prime) ∧
          a = ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10} = {1} := by
        ext a
        constructor
        · rintro ⟨S, hS, rfl⟩
          have hSempty : S = ∅ := by
            ext p
            constructor
            · intro hp
              have hmem := (hS p hp).1
              simp at hmem
            · intro hp
              simp at hp
          rw [hSempty]
          simp
        · rintro rfl
          exact ⟨∅, fun p hp => by simp at hp, by simp⟩
      rw [hset, csInf_singleton, inv_one]
    have hstep := h G' ∅ hU hV hW
    simp only [Audit.A2687.qFull, Audit.A2687.GCDGraph.quality, Audit.A2687.GCDGraph.density,
      htail, Finset.prod_empty, mul_one, G'] at hstep
    unfold Audit.A2687s30.quality Audit.A2687s30.edgeDensity
    rw [if_pos ⟨hV, hW⟩]
    exact congrArg
      (· * tprod (fun p : {x : ℕ // x ∈ G.P} => Audit.A2687s30.qualityFactor G p.1)) hstep
  · intro h G U _hU hV hW
    let G' : Audit.A2687s30.GCDGraph := {
      mu := G.μ,
      mu_nonneg := G.μ_nonneg,
      V := G.V,
      W := G.W,
      V_pos := G.V_pos,
      W_pos := G.W_pos,
      E := G.E,
      E_sub := fun e he => Finset.mem_product.mp (G.E_sub he),
      P := ∅,
      P_prime := fun p hp => by simp at hp,
      f := G.f,
      g := G.g,
      dvd_V := fun p hp => by simp at hp,
      dvd_W := fun p hp => by simp at hp,
      exact_gcd := fun p hp => by simp at hp,
      exact_V_of_ne := fun p hp => by simp at hp,
      exact_W_of_ne := fun p hp => by simp at hp
    }
    have hstep := h G' hV hW
    have htp :
        tprod (fun p : {x : ℕ // x ∈ G'.P} => Audit.A2687s30.qualityFactor G' p.1) = 1 := by
      haveI : IsEmpty {x : ℕ // x ∈ G'.P} := ⟨fun x => x.2⟩
      exact tprod_empty
    simp only [Audit.A2687s30.quality, Audit.A2687s30.edgeDensity, htp, mul_one, G'] at hstep
    rw [if_pos ⟨hV, hW⟩] at hstep
    change (Audit.A2687.esum G.μ G.E / (Audit.A2687.wsum G.μ G.V * Audit.A2687.wsum G.μ G.W)) ^ 10 *
        Audit.A2687.wsum G.μ G.V * Audit.A2687.wsum G.μ G.W =
      Audit.A2687.esum G.μ G.E ^ 10 / (Audit.A2687.wsum G.μ G.V ^ 9 * Audit.A2687.wsum G.μ G.W ^ 9) at hstep
    simp only [Audit.A2687.qFull, Audit.A2687.GCDGraph.quality, Audit.A2687.GCDGraph.density]
    rw [hstep, mul_assoc]

end Sub.S2687s30
