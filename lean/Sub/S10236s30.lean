import Mathlib
import Audit.A10236
import Audit.A10236s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s30

open Audit.A10236 Audit.A10236s30

private theorem choose30 (w : Fin 2 → ℝ) :
    ({1} : Finset (Fin 2)) ∈ sisSubmodels w 1 ↔ |w 0| ≤ |w 1| := by
  constructor
  · intro hv
    exact hv.2 1 (by simp) 0 (by decide)
  · intro h
    change sisSubmodel w 1 {1}
    refine ⟨by simp,?_⟩
    intro i hi j hj
    rw [Finset.mem_singleton] at hi hj
    obtain rfl : j = 0 := by omega
    exact hi.symm ▸ h

private theorem scores30 (a b c : ℝ) (hc : 0 < c) (h : Audit.A10236s30.claim_1) :
    |a| ≤ |b| ↔ |c*a| ≤ |c*b| := by
  let X : Fin 3 → Fin 2 → ℝ := ![![1,0],![-1,1],![0,-1]]
  let y : Fin 3 → ℝ := ![a,0,-b]
  have hx : standardizedColumns X := by
    intro j
    fin_cases j <;> norm_num [X,Fin.sum_univ_succ]
  have s : sisIntegerPart 3 (1/2) = 1 := by unfold sisIntegerPart;norm_num
  have e := h 3 2 (by decide) (by decide) X y hx (1/2) (by norm_num) (by norm_num) c hc
  rw [s] at e
  let w := componentwiseRegression X y
  have eq : |w 0| ≤ |w 1| ↔ |c*w 0| ≤ |c*w 1| := by
    rw [← choose30 w,← choose30 (fun i => c*w i),e]
  simpa [w,componentwiseRegression,X,y,Fin.sum_univ_succ] using eq

theorem solution : Audit.A10236.claim_30 ↔ Audit.A10236s30.claim_1 := by
  constructor
  · intro h n p _ _ X y _ γ _ _ c hc
    let w := componentwiseRegression X y
    have rank := h p w c hc.ne'
    ext S
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun i hi j hj => (rank j i).mpr (b i hi j hj)⟩
    · rintro ⟨a,b⟩
      exact ⟨a,fun i hi j hj => (rank j i).mp (b i hi j hj)⟩
  · intro h p w c hc i j
    have e := scores30 (w i) (w j) |c| (abs_pos.mpr hc) h
    simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_abs] using e

end Sub.S10236s30
