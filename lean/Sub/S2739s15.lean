import Audit.A2739
import Audit.A2739s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s15

open scoped NNReal

theorem real_cond_eq (a A : ℝ) (f g : ℕ → ℝ) (i : ℕ) :
    Audit.A2739.auditCond a A f g i = (A*g i-f i)*(f i-a*g i) := by
  unfold Audit.A2739.auditCond
  rw [RCLike.conj_to_real,RCLike.re_to_real]

theorem cond_weighted_eq (w : ℕ → ℝ≥0) (f g : ℕ → ℝ) (a A : ℝ) :
    (0 ≤ ∑' i, (w i : ℝ)*Audit.A2739.auditCond a A f g i) ↔
      Audit.A2739s15.cond_5_2 (fun i => (w i:ℝ)) f g a A := by
  unfold Audit.A2739s15.cond_5_2
  rw [tsum_congr (fun i => congrArg (fun x => (w i:ℝ)*x) (real_cond_eq a A f g i))]

theorem cond_plain_eq (f g : ℕ → ℝ) (a A : ℝ) :
    (0 ≤ ∑' i, Audit.A2739.auditCond a A f g i) ↔ Audit.A2739s15.cond_5_5 f g a A := by
  unfold Audit.A2739s15.cond_5_5
  rw [tsum_congr (real_cond_eq a A f g)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2739.claim_15 ↔ Audit.A2739s15.claim_1 := by
  unfold Audit.A2739.claim_15 Audit.A2739s15.claim_1
  constructor
  · intro H w f g a A hw ha hfg
    let u : ℕ → ℝ≥0 := fun i => ⟨w i,hw i⟩
    obtain ⟨H₁,H₂⟩ := H a A ha f g hfg
    exact ⟨fun hf hg => (cond_weighted_eq u f g a A).mp (H₁ u hf hg),
      fun hf hg => (cond_plain_eq f g a A).mp (H₂ hf hg)⟩
  · intro H a A ha f g hfg
    constructor
    · intro w hf hg
      exact (cond_weighted_eq w f g a A).mpr
        ((H (fun i => (w i:ℝ)) f g a A (fun i => (w i).property) ha hfg).1 hf hg)
    · intro hf hg
      exact (cond_plain_eq f g a A).mpr
        ((H (fun _ => 0) f g a A (fun _ => le_rfl) ha hfg).2 hf hg)

end Sub.S2739s15
