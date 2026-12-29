import Audit.A10684
import Audit.A10684s2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10705

open Audit.A10684 Audit.A10684s2
theorem rate_agrees (g d u : ℝ) : rate57 g d u = rate g d u := by
  unfold rate57 rate
  rw [mul_div_assoc,mul_div_assoc]

theorem scaled (g d u c : ℝ) (hc : 0 < c) :
    rate g (c * d) (c * u) = c * rate g d u := by
  unfold rate
  rw [mul_div_mul_left d u hc.ne',mul_assoc]

theorem solution : Audit.A10684.claim_2 ↔ Audit.A10684s2.claim_1 := by
  constructor
  · intro H K g i hg d e u v hd he a ha ha1
    have t := H (g i) d (u i) e (v i) a (1-a) (hg i) hd.1 (hd.2.1 i)
      he.1 (he.2.1 i) ha (sub_nonneg.mpr ha1) (by ring)
    simpa only [rate_agrees] using t
  · intro H g d u e v a b hg hd hu he hv ha hb hab
    let c := (1+d+u+e+v)⁻¹
    have hc : 0 < c := by unfold c; positivity
    have hs : c * (1+d+u+e+v) = 1 := inv_mul_cancel₀ (by positivity)
    have h1 : allowed (c*d) (fun _ : Fin 1 => c*u) := by
      refine ⟨mul_nonneg hc.le hd,fun _ => mul_nonneg hc.le hu,?_⟩
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
      nlinarith [mul_nonneg hc.le he,mul_nonneg hc.le hv]
    have h2 : allowed (c*e) (fun _ : Fin 1 => c*v) := by
      refine ⟨mul_nonneg hc.le he,fun _ => mul_nonneg hc.le hv,?_⟩
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
      nlinarith [mul_nonneg hc.le hd,mul_nonneg hc.le hu]
    have h := H 1 (fun _ => g) 0 (fun _ => hg) (c*d) (c*e)
      (fun _ => c*u) (fun _ => c*v) h1 h2 a ha (by linarith)
    rw [show 1-a=b by linarith,
        show a*(c*d)+b*(c*e)=c*(a*d+b*e) by ring,
        show a*(c*u)+b*(c*v)=c*(a*u+b*v) by ring,
        scaled _ _ _ _ hc,scaled _ _ _ _ hc,scaled _ _ _ _ hc] at h
    simp only [rate_agrees]
    apply le_of_mul_le_mul_left _ hc
    rw [mul_add,mul_left_comm c a,mul_left_comm c b]
    exact h

end Sub.S10705
