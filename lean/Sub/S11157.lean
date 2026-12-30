import Audit.A11132
import Audit.A11132s4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11157

open Finset Audit.A11132s4 Audit.A11132
theorem costPrefix156 {p : ℕ → ℝ} (h : dayLaw p) (B x : ℕ) :
    skiCost B x p = (∑ i ∈ range x, ((B:ℝ)+i)*p i) +
      x * (1 - ∑ i ∈ range x, p i) := by
  have hs := h.2.summable.sum_add_tsum_nat_add x
  rw [h.2.tsum_eq] at hs
  have ht : ∑' i, p (i+x) = 1 - ∑ i ∈ range x, p i := by linarith only [hs]
  rw [skiCost,ht]

noncomputable def off155 (p : ℕ → ℝ) := fun i => p (i+1)
noncomputable def on155 (p : ℕ → ℝ) := fun i => p (i-1)

theorem mdbridge155 {p : ℕ → ℝ} (h : Audit.A11132.mdDist p) (B x : ℕ) :
    Audit.A11132.mdCost B x p = skiCost B x (off155 p) := by
  rw [costPrefix156 (show dayLaw (off155 p) from h)]
  rfl


theorem undo155 (p : ℕ → ℝ) : off155 (on155 p) = p := by
  funext i; simp [off155,on155]
theorem firstToSecond {B y : ℕ} {β γ : ℝ} {p : ℕ → ℝ}
    (h : mdLP B y β γ p) : feasible B y β γ (off155 p) := by
  refine ⟨h.1, ?_, ?_⟩
  · unfold consistentAt
    rw [← mdbridge155 h.1]
    exact h.2.1
  · intro x hx
    unfold robustAt
    rw [← mdbridge155 h.1]
    exact h.2.2 x hx

theorem secondToFirst {B y : ℕ} {β γ : ℝ} {p : ℕ → ℝ}
    (h : feasible B y β γ p) : mdLP B y β γ (on155 p) := by
  have hd : mdDist (on155 p) := show dayLaw (off155 (on155 p)) from (undo155 p).symm ▸ h.1
  refine ⟨hd, ?_, ?_⟩
  · rw [mdbridge155 hd,undo155]
    exact h.2.1
  · intro x hx
    rw [mdbridge155 hd,undo155]
    exact h.2.2 x hx

theorem solution : Audit.A11132.claim_4 ↔ Audit.A11132s4.claim_1 := by
  constructor
  · rintro h B y hb hy β γ bg ⟨p,hp⟩
    obtain ⟨q,hq,r⟩ := h B y β γ hb hy bg ⟨on155 p,secondToFirst hp⟩
    refine ⟨off155 q,firstToSecond hq,?_⟩
    intro k hk ky w x hx hxy
    unfold off155 at w
    rw [show k-1+1 = k by omega] at w
    rw [← mdbridge155 hq.1]
    exact r k hk ky w x hx hxy
  · rintro h B y β γ hb hy bg ⟨p,hp⟩
    obtain ⟨q,hq,r⟩ := h B y hb hy β γ bg ⟨off155 p,firstToSecond hp⟩
    have ho := secondToFirst hq
    refine ⟨on155 q,ho,?_⟩
    intro k hk ky w x hx hxy
    rw [mdbridge155 ho.1,undo155]
    exact r k hk ky w x hx hxy

end Sub.S11157
