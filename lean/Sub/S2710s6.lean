import Mathlib
import Audit.A2710
import Audit.A2710s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s6

open Finset Audit.A2710 Audit.A2710s6

set_option maxHeartbeats 1050000 in
theorem solution : Audit.A2710.claim_6 ↔ Audit.A2710s6.claim_1 := by
  have vec {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) : vecSupNorm u = ‖u‖ := by
    let z : Fin n := ⟨0,by omega⟩
    let S := Set.range (fun i : Fin n => |u i|)
    have low (i : Fin n) : |u i| ≤ sSup S :=
      le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩
    have pos : 0 ≤ sSup S := (abs_nonneg (u z)).trans (low z)
    apply le_antisymm
    · apply csSup_le (show S.Nonempty from ⟨_,z,rfl⟩)
      rintro _ ⟨i,rfl⟩
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
    · apply (pi_norm_le_iff_of_nonneg pos).mpr
      intro i
      simpa only [Real.norm_eq_abs] using low i
  have mat {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℝ) : matSupNorm w = ‖w‖ := by
    let z : Fin n := ⟨0,by omega⟩
    let S := Set.range (fun p : Fin n × Fin n => |w p.1 p.2|)
    have low (i j : Fin n) : |w i j| ≤ sSup S :=
      le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩
    have pos : 0 ≤ sSup S := (abs_nonneg (w z z)).trans (low z z)
    apply le_antisymm
    · apply csSup_le (show S.Nonempty from ⟨_,(z,z),rfl⟩)
      rintro _ ⟨⟨i,j⟩,rfl⟩
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)
    · apply (pi_norm_le_iff_of_nonneg pos).mpr
      intro i
      apply (pi_norm_le_iff_of_nonneg pos).mpr
      intro j
      simpa only [Real.norm_eq_abs] using low i j
  have total {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) : 0 < totalMass a := by
    exact sum_pos (fun i _ => ha i) ⟨⟨0,by omega⟩,mem_univ _⟩
  have dual {n : ℕ} (p : Uot n) (u v : UotVec n) :
      dualObjective n p.e p.t p.a p.b p.c u v = p.h u v := by
    unfold dualObjective Uot.h Uot.marg Uot.B
    simp only [mul_comm (p.a _),mul_comm (p.b _)]
  have bound {n : ℕ} (p : Uot n) : rQty n p.e p.a p.b p.c = p.R := by
    unfold rQty Uot.R
    rw [vec p.hn,vec p.hn,mat p.hn]
  constructor
  · intro h n hn e t he ht a b ha hb _ _ C hc u v opt
    let p : Uot n := ⟨a,b,C,t,e,hn,ha,hb,hc,ht,he⟩
    have hp : p.opt u v := by
      intro x y
      rw [← dual p u v,← dual p x y]
      exact opt x y
    rw [vec hn,vec hn]
    change max ‖u‖ ‖v‖ ≤ p.t * rQty n p.e p.a p.b p.c
    rw [bound]
    exact h n p u v hp
  · intro h n p u v hp
    have z := h n p.hn p.e p.t p.he p.ht p.a p.b p.ha p.hb (total p.hn _ p.ha)
      (total p.hn _ p.hb) p.c p.hc u v (by
        intro x y
        rw [dual,dual]
        exact hp x y)
    rwa [vec p.hn,vec p.hn,bound] at z

end Sub.S2710s6
