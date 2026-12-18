import Audit.A2948
import Audit.A2948s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2948s10

theorem ball_eq {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) (n : ℕ) :
    Audit.A2948.addWordBallNat S n = Audit.A2948s10.ballNat S n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Audit.A2948.addWordBallNat,Audit.A2948s10.ballNat,ih]

theorem real_ball_eq {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) (R : ℝ) :
    Audit.A2948.addWordBall S R = Audit.A2948s10.ball S R := by
  unfold Audit.A2948.addWordBall Audit.A2948s10.ball
  rw [ball_eq S]

theorem subgroup_iff {G : Type} [AddCommGroup G] [DecidableEq G] (S T : Finset G) (K R : ℝ) :
    Audit.A2948.IsAddKRSubgroup S T K R ↔ Audit.A2948s10.quantitativeSubgroup S T K R := by
  unfold Audit.A2948.IsAddKRSubgroup Audit.A2948s10.quantitativeSubgroup
  rw [real_ball_eq S R,real_ball_eq S (K+1),real_ball_eq S K,real_ball_eq T K]

theorem torsion_iff {G : Type} [AddCommGroup G] {d : ℕ} (f : Fin d → G) (M : ℝ) :
    Audit.A2948.IsMTorsionFree f M ↔ Audit.A2948s10.boundedCoefficientInjective f M := by
  unfold Audit.A2948.IsMTorsionFree Audit.A2948s10.boundedCoefficientInjective Set.InjOn
  constructor
  · intro h a ha b hb he
    exact h a b ha hb he
  · intro h a b ha hb he
    exact h ha hb he

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2948.claim_10 ↔ Audit.A2948s10.claim_1 := by
  unfold Audit.A2948.claim_10 Audit.A2948s10.claim_1
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro F hF D hD G _ _ e he
    obtain ⟨M,hM,hC,d,hd,hdD,f,hsub,hf⟩ := h F hF D hD G e he
    exact ⟨M,d,f,hM,hC,hd,hdD,(subgroup_iff _ _ _ _).mp hsub,(torsion_iff f _).mp hf⟩
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro F hF D hD G _ _ e he
    obtain ⟨M,d,f,hM,hC,hd,hdD,hsub,hf⟩ := h F hF D hD G e he
    exact ⟨M,hM,hC,d,hd,hdD,f,(subgroup_iff _ _ _ _).mpr hsub,(torsion_iff f _).mpr hf⟩

end Sub.S2948s10
