import Audit.A9835
import Audit.A9835s1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10002

open Filter Audit.A9835 Audit.A9835s1
open scoped Topology

theorem sameConstant (c : ℝ) : admissibleConstant c ↔ scaleOK c := by
  constructor
  · intro h m n hm hn x L hx hL
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero n := ⟨hn.ne'⟩
    exact h m n L hL x hx
  · intro h m n hm hn L hL x hx
    exact h m n (NeZero.pos m) (NeZero.pos n) x L hx hL

theorem oneLimit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x => x * bh (x/a)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (x/a)) (1/a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).div_const a).exp
  have h := hd.tendsto_slope_zero_right.inv₀ (div_ne_zero one_ne_zero ha.ne')
  simpa [bh,smul_eq_mul,mul_comm] using h

theorem sharpAtGrid {m n : ℕ} [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ)
    (h : positiveGrid L) (c : ℝ) (hc : 2 < c) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) < c * allTerms L x := by
  let S := ∑ i, ∑ j, L i j
  have hr (i) : 0 < rowMass L i :=
    Finset.sum_pos (fun j _ => h i j) Finset.univ_nonempty
  have hs (j) : 0 < colMass L j :=
    Finset.sum_pos (fun i _ => h i j) Finset.univ_nonempty
  have h0 : 0 < S := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hl : Tendsto (fun x => x * ((∑ i, bh (x / rowMass L i)) +
      (∑ j, bh (x / colMass L j)))) (𝓝[>] (0:ℝ)) (𝓝 (S+S)) := by
    have hcS : (∑ j, colMass L j) = S := Finset.sum_comm
    have h₁ := tendsto_finsetSum Finset.univ (fun i _ => oneLimit _ (hr i))
    have h₂ := tendsto_finsetSum Finset.univ (fun j _ => oneLimit _ (hs j))
    rw [hcS] at h₂
    simp only [mul_add, Finset.mul_sum]
    exact h₁.add h₂
  have hu : Tendsto (fun x => x * (c * allTerms L x)) (𝓝[>] (0:ℝ)) (𝓝 (c*S)) := by
    have h₃ := tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => oneLimit _ (h i j)))
    apply (h₃.const_mul c).congr'
    filter_upwards with x
    rw [mul_left_comm x c]
    simp only [allTerms,Finset.mul_sum]
  have hlt : S + S < c*S := by rw [← two_mul]; exact mul_lt_mul_of_pos_right hc h0
  filter_upwards [hl.eventually_lt hu hlt, self_mem_nhdsWithin] with x he hx
  exact lt_of_mul_lt_mul_left he (le_of_lt (show 0 < x from hx))

theorem solution : Audit.A9835.claim_1 ↔ Audit.A9835s1.claim_1 := by
  constructor
  · rintro ⟨h,hc,_⟩
    exact ⟨(sameConstant 2).mp h,fun c ha => le_of_not_gt
      (fun ht => hc ⟨c,ht,(sameConstant c).mpr ha⟩)⟩
  · rintro ⟨h,hc⟩
    refine ⟨(sameConstant 2).mpr h,?_,fun _ _ _ _ => sharpAtGrid⟩
    rintro ⟨c,ht,ha⟩
    exact (not_lt_of_ge (hc c ((sameConstant c).mp ha))) ht

end Sub.S10002
