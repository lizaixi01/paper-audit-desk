import Audit.A2739
import Audit.A2739s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s13

open scoped NNReal

theorem cond_eq {K T : Type} [RCLike K] (a A : K) (f g : T → K) (t : T) :
    Audit.A2739.auditCond a A f g t =
      RCLike.re ((A*g t-f t)*(star (f t)-star a*star (g t))) := by
  unfold Audit.A2739.auditCond
  change RCLike.re ((A*g t-f t)*star (f t-a*g t)) = _
  rw [star_sub,star_mul,mul_comm (star (g t)) (star a)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2739.claim_13 ↔ Audit.A2739s13.claim_1 := by
  unfold Audit.A2739.claim_13 Audit.A2739s13.claim_1
  constructor
  · intro H K _ w a A f g hw hf hg hc
    let u : ℕ → ℝ≥0 := fun i => ⟨w i,hw i⟩
    have hcond : ∀ i, 0 ≤ Audit.A2739.auditCond a A f g i := fun i => by
      rw [cond_eq]
      exact hc i
    have h := H K u a A f g hf hg hcond
    have he : (∑' i, (u i : ℝ) * Audit.A2739.auditCond a A f g i) =
        ∑' i, w i * RCLike.re ((A*g i-f i)*(star (f i)-star a*star (g i))) :=
      tsum_congr (fun i => by rw [cond_eq]; rfl)
    rw [he] at h
    exact h
  · intro H K _ w a A f g hf hg hc
    have hcond : ∀ i, 0 ≤ RCLike.re ((A*g i-f i)*(star (f i)-star a*star (g i))) := fun i => by
      rw [← cond_eq]
      exact hc i
    have h := H K (fun i => (w i : ℝ)) a A f g (fun i => (w i).property) hf hg hcond
    have he : (∑' i, (w i : ℝ) * Audit.A2739.auditCond a A f g i) =
        ∑' i, (w i : ℝ) * RCLike.re ((A*g i-f i)*(star (f i)-star a*star (g i))) :=
      tsum_congr (fun i => by rw [cond_eq])
    rw [he]
    exact h

end Sub.S2739s13
