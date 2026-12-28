import Mathlib
import Audit.A2710
import Audit.A2710s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s4

open Finset Audit.A2710 Audit.A2710s4

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A2710.claim_4 ↔ Audit.A2710s4.claim_1 := by
  have total {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) : 0 < uotTotalMass n a := by
    exact sum_pos (fun i _ => ha i) ⟨⟨0,by omega⟩,mem_univ _⟩
  have expSum (u v c e : ℝ) :
      Real.exp (u/e) * Real.exp (-c/e) * Real.exp (v/e) =
      Real.exp ((u+v-c)/e) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have rwRow {n : ℕ} (p : Uot n) (u v : UotVec n) (i : Fin n) :
      uotRowSum n p.e p.c u v i = p.marg u v i := by
    unfold uotRowSum Uot.marg uotB Uot.B
    exact sum_congr rfl fun _ _ => expSum _ _ _ _
  have rwCol {n : ℕ} (p : Uot n) (u v : UotVec n) (j : Fin n) :
      uotColSum n p.e p.c u v j = p.flip.marg v u j := by
    unfold uotColSum Uot.marg uotB Uot.B Uot.flip
    apply sum_congr rfl
    intro i _
    rw [expSum,add_comm (u i) (v j)]
  have positive {n : ℕ} (e t : ℝ) (he : 0 < e) (C : Fin n → Fin n → ℝ)
      (a b u v : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
      (ho : ∀ x y, uotDualObjective n e t C a b u v ≤
        uotDualObjective n e t C a b x y) : ∀ i, 0 < a i := by
    intro i
    by_contra hh
    have az : a i = 0 := le_antisymm (not_lt.mp hh) (ha i)
    let w := fun j => if j = i then u i - 1 else u j
    have mon (j k : Fin n) :
        Real.exp ((w j + v k - C j k) / e) ≤ Real.exp ((u j + v k - C j k) / e) := by
      have l : w j ≤ u j := by by_cases h : j = i <;> simp [w,h]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith only [l]) he.le)
    have small : (∑ j : Fin n, ∑ k : Fin n, Real.exp ((w j + v k - C j k) / e)) <
        (∑ j : Fin n, ∑ k : Fin n, Real.exp ((u j + v k - C j k) / e)) := by
      apply Finset.sum_lt_sum (fun j _ => sum_le_sum (fun k _ => mon j k))
      refine ⟨i,mem_univ _,Finset.sum_lt_sum (fun k _ => mon i k) ?_⟩
      refine ⟨i,mem_univ _,Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right he).mpr ?_)⟩
      simp [w]
    have fixed : (∑ j, Real.exp (-w j / t) * a j) = (∑ j, Real.exp (-u j / t) * a j) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · simp [h,az]
      · simp [w,h]
    apply (ho w v).not_gt
    unfold uotDualObjective
    rw [fixed]
    exact add_lt_add_left (add_lt_add_left (mul_lt_mul_of_pos_left small he) _) _
  have flip {n : ℕ} (e t : ℝ) (C : Fin n → Fin n → ℝ) (a b u v : Fin n → ℝ) :
      uotDualObjective n e t (fun i j => C j i) b a v u = uotDualObjective n e t C a b u v := by
    have q : (∑ i, ∑ j, Real.exp ((v i + u j - C j i)/e)) =
        (∑ j, ∑ i, Real.exp ((u j + v i - C j i)/e)) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_comm (v i) (u j)]
    unfold uotDualObjective
    rw [q,add_right_comm]
  have both {n : ℕ} (p : Uot n) (u v : UotVec n) :
      ((∀ i, u i / p.t = Real.log (p.a i) - Real.log (uotRowSum n p.e p.c u v i)) ∧
        (∀ j, v j / p.t = Real.log (p.b j) - Real.log (uotColSum n p.e p.c u v j))) ↔
      ((∀ i, u i / p.t = Real.log (p.a i) - Real.log (p.marg u v i)) ∧
        (∀ j, v j / p.t = Real.log (p.b j) - Real.log (p.flip.marg v u j))) := by
    simp only [rwRow,rwCol]
  constructor
  · intro z n hn a b ha hb _ _ C hc e t he ht u v opt
    have pa := positive e t he C a b u v ha opt
    have pb := positive e t he (fun i j => C j i) b a v u hb (by
      intro x y
      exact (flip e t C a b u v).le.trans ((opt y x).trans (flip e t C a b y x).ge))
    let p : Uot n := ⟨a,b,C,t,e,hn,pa,pb,hc,ht,he⟩
    exact (both p u v).mpr (z n p u v opt)
  · intro z n p u v ho
    exact (both p u v).mp (z n p.hn p.a p.b (fun i => (p.ha i).le) (fun i => (p.hb i).le)
      (total p.hn _ p.ha) (total p.hn _ p.hb) p.c p.hc p.e p.t p.he p.ht u v ho)

end Sub.S2710s4
