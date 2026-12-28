import Mathlib
import Audit.A2710
import Audit.A2710s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s5

open Finset Audit.A2710 Audit.A2710s5

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A2710.claim_5 ↔ Audit.A2710s5.claim_1 := by
  have total {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i := by
    exact sum_pos (fun i _ => ha i) ⟨⟨0,by omega⟩,mem_univ _⟩
  have expSum (u v c e : ℝ) :
      Real.exp (u/e) * Real.exp (-c/e) * Real.exp (v/e) =
      Real.exp ((u+v-c)/e) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have rwRow {n : ℕ} (p : Uot n) (u v : UotVec n) (i : Fin n) :
      rowMass p.c p.e u v i = p.marg u v i := by
    unfold rowMass Uot.marg bKernel Uot.B
    exact sum_congr rfl fun _ _ => expSum _ _ _ _
  have rwCol {n : ℕ} (p : Uot n) (u v : UotVec n) (j : Fin n) :
      colMass p.c p.e u v j = p.flip.marg v u j := by
    unfold colMass Uot.marg bKernel Uot.B Uot.flip
    apply sum_congr rfl
    intro i _
    rw [expSum,add_comm (u i) (v j)]
  have mx {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ) (e : ℝ) (he : 0 < e) :
      maxOver (fun i => |u i - v i| / e) = ‖u - v‖ / e := by
    let z : Fin n := ⟨0,by omega⟩
    let S := Set.range (fun i => |u i - v i| / e)
    have low (i : Fin n) : |u i - v i| / e ≤ sSup S :=
      le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩
    have pos : 0 ≤ sSup S := (div_nonneg (abs_nonneg _) he.le).trans (low z)
    apply le_antisymm
    · apply csSup_le (show S.Nonempty from ⟨_,z,rfl⟩)
      rintro _ ⟨i,rfl⟩
      apply div_le_div_of_nonneg_right _ he.le
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (u - v) i
    · apply (div_le_iff₀ he).mpr
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg pos he.le)).mpr
      intro i
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using (div_le_iff₀ he).mp (low i)
  have iter {n : ℕ} (p : Uot n) (k : ℕ) :
      sinkhornState p.c p.a p.b p.t p.e k = p.iter k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let step (q : UotVec n × UotVec n) :=
        if k % 2 = 0 then
          ((fun i => (q.1 i / p.e + Real.log (p.a i) - Real.log (rowMass p.c p.e q.1 q.2 i)) *
            (p.e*p.t/(p.e+p.t))), q.2)
        else
          (q.1,(fun j => (q.2 j / p.e + Real.log (p.b j) - Real.log (colMass p.c p.e q.1 q.2 j)) *
            (p.e*p.t/(p.e+p.t))))
      change step (sinkhornState p.c p.a p.b p.t p.e k) = _
      rw [ih,Uot.iter]
      simp only [step,rwRow,rwCol]
      rfl
  have both {n : ℕ} (p : Uot n) (u v : UotVec n) (k : ℕ) :
      ((∀ i, |Real.log
        (rowMass p.c p.e u v i / rowMass p.c p.e (sinkhornU p.c p.a p.b p.t p.e k)
          (sinkhornV p.c p.a p.b p.t p.e k) i) - (u i - sinkhornU p.c p.a p.b p.t p.e k i) / p.e| ≤
          maxOver (fun j => |v j - sinkhornV p.c p.a p.b p.t p.e k j| / p.e)) ∧
       (∀ j, |Real.log
        (colMass p.c p.e u v j / colMass p.c p.e (sinkhornU p.c p.a p.b p.t p.e k)
          (sinkhornV p.c p.a p.b p.t p.e k) j) - (v j - sinkhornV p.c p.a p.b p.t p.e k j) / p.e| ≤
          maxOver (fun i => |u i - sinkhornU p.c p.a p.b p.t p.e k i| / p.e))) ↔
      ((∀ i, |Real.log (p.marg u v i / p.marg (p.u k) (p.v k) i) -
        (u i - p.u k i) / p.e| ≤ ‖v - p.v k‖ / p.e) ∧
       (∀ j, |Real.log (p.flip.marg v u j / p.flip.marg (p.v k) (p.u k) j) -
        (v j - p.v k j) / p.e| ≤ ‖u - p.u k‖ / p.e)) := by
    rw [mx p.hn v _ p.e p.he,mx p.hn u _ p.e p.he]
    simp only [sinkhornU,sinkhornV,iter,rwRow,rwCol,Uot.u,Uot.v]
  constructor
  · intro z n hn C a b t e k u v ha hb _ _ ht he hc opt
    let p : Uot n := ⟨a,b,C,t,e,hn,ha,hb,hc,ht,he⟩
    exact (both p u v k).mpr (z n p u v opt k)
  · intro z n p u v ho k
    exact (both p u v k).mp (z n p.hn p.c p.a p.b p.t p.e k u v p.ha p.hb
      (total p.hn _ p.ha) (total p.hn _ p.hb) p.ht p.he p.hc ho)

end Sub.S2710s5
