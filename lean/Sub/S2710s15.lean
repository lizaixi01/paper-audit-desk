import Mathlib
import Audit.A2710
import Audit.A2710s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s15

open Finset Audit.A2710 Audit.A2710s15

private theorem bounds {n : ℕ} (P : UData n) {a b : ℝ}
    (ha : (∑ i, P.a i) = a) (hb : (∑ j, P.b j) = b) :
    Us P = quantityS a b n ∧ Ut P = quantityT a b n := by
  unfold Us Ut UMass quantityS quantityT
  rw [ha,hb]
  exact ⟨by ring,rfl⟩

private theorem realized (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : UData n, P.τ = t ∧ (∑ i, P.a i) = a ∧ (∑ i, P.b i) = b := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let P : UData n := ⟨fun _ => a/n,fun _ => b/n,fun _ _ => 0,t,hn,
    fun _ => div_pos ha hp,fun _ => div_pos hb hp,fun _ _ => le_rfl,ht⟩
  refine ⟨P,rfl,?_,?_⟩ <;> simp [P,mul_div_cancel₀ _ hp.ne']

private theorem nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ quantityS a b n ∧ 0 ≤ quantityT a b n := by
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hx : 0 < (a+b)/2 := by positivity
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at ht
  have ht' := mul_le_mul_of_nonneg_right ht hx.le
  rw [sub_mul,inv_mul_cancel₀ hx.ne'] at ht'
  constructor
  · unfold quantityS
    positivity
  · unfold quantityT
    nlinarith [mul_nonneg hx.le hl]

theorem solution : Audit.A2710.claim_15 ↔ Audit.A2710s15.claim_1 := by
  constructor
  · intro h a b t ha hb ht
    obtain ⟨C,D,hc,hd,he⟩ := h a b t ha hb ht
    have aux (n) (hn : 2 ≤ n) :
        quantityS a b n ≤ C ∧ quantityT a b n ≤ D * Real.log n := by
      obtain ⟨P,hp,pa,pb⟩ := realized a b t ha hb ht n hn
      obtain ⟨h₁,h₂⟩ := he n P hp pa pb
      obtain ⟨hs,hu⟩ := bounds P pa pb
      rw [hs] at h₁
      rw [hu] at h₂
      exact ⟨(le_abs_self _).trans h₁,(le_abs_self _).trans h₂⟩
    exact ⟨C,D,hc,hd,fun _ hn => (aux _ hn).1,fun _ hn => (aux _ hn).2⟩
  · intro h a b t ha hb ht
    obtain ⟨C,D,hc,hd,hs,hu⟩ := h a b t ha hb ht
    refine ⟨C,D,hc,hd,?_⟩
    intro n P _ pa pb
    obtain ⟨h₁,h₂⟩ := bounds P pa pb
    obtain ⟨pn,pt⟩ := nonneg a b ha hb n P.size
    rw [h₁,h₂,abs_of_nonneg pn,abs_of_nonneg pt]
    exact ⟨hs n P.size,hu n P.size⟩

end Sub.S2710s15
