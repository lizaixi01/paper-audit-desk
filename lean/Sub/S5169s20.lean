import Mathlib
import Audit.A5169
import Audit.A5169s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s20

open Audit.A5169 Audit.A5169s20

set_option maxHeartbeats 100000 in
theorem inverse_match (f : UInterval → EReal) (r : EReal → UInterval) (hr : upInv f r) (t : EReal) :
    r t = pinvIncUnit f t := by
  classical
  unfold pinvIncUnit
  by_cases h : ∃ x, f x = t
  · rw [dif_pos h]
    exact (congrArg r (Classical.choose_spec h).symm).trans (hr.1 _)
  · have hnr : t ∉ Set.range f := h
    have hh : ∃ z : UInterval, IsGLB {x | t < f x} z := ⟨r t,hr.2 t hnr⟩
    rw [dif_neg h,dif_pos hh]
    exact (hr.2 t hnr).unique (Classical.choose_spec hh)

set_option maxHeartbeats 100000 in
theorem high_match (a c x y : EReal) (h : a ≤ c) :
    highPair a c x y ↔ (c < x ∧ c < y) ∨ (c < x ∧ a < y ∧ y ≤ c) ∨ (a < x ∧ x ≤ c ∧ c < y) := by
  unfold highPair
  constructor
  · rintro ⟨hx,hy,hxy⟩
    rcases hxy with hx'|hy'
    · rcases lt_or_ge c y with hy'|hy'
      · exact Or.inl ⟨hx',hy'⟩
      · exact Or.inr (Or.inl ⟨hx',hy,hy'⟩)
    · rcases lt_or_ge c x with hx'|hx'
      · exact Or.inl ⟨hx',hy'⟩
      · exact Or.inr (Or.inr ⟨hx,hx',hy'⟩)
  · rintro (⟨hx,hy⟩|⟨hx,hy,_⟩|⟨hx,_,hy⟩)
    · exact ⟨h.trans_lt hx,h.trans_lt hy,Or.inl hx⟩
    · exact ⟨h.trans_lt hx,hy,Or.inl hx⟩
    · exact ⟨hx,h.trans_lt hy,Or.inr hy⟩

set_option maxHeartbeats 100000 in
theorem operation_match (f : UInterval → EReal) (r : EReal → UInterval) (hr : upInv f r)
    (a c : UInterval) (hac : a ≤ c) (hm : Monotone f) :
    stripFormula f r a c = rem31iiiOp f a c := by
  classical
  funext x y
  unfold stripFormula rem31iiiOp
  have hp : pairUp (f a) (f x) (f y) ↔ (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) := by
    unfold pairUp inUp
    tauto
  have hmix : ((f a < f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a < f y)) ↔
      ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y)) := by
    unfold inUp; tauto
  exact if_congr hp (inverse_match f r hr _) (if_congr hmix rfl
    (if_congr (high_match _ _ _ _ (hm hac)) (inverse_match f r hr _) (inverse_match f r hr _)))

set_option maxHeartbeats 100000 in
theorem axioms_match (b a c : UInterval) (U : UInterval → UInterval → UInterval) (hb : b ≤ a) (hc : a ≤ c) :
    twoAt U b a c ↔ isTwoUninormUnit b a c U := by
  constructor
  · rintro ⟨⟨comm,assoc,ml,mr⟩,_,_,unit1,unit2⟩
    exact ⟨comm,assoc,fun x y z w h k => (ml x y z h).trans (mr z w y k),unit1,unit2⟩
  · rintro ⟨comm,assoc,mono,unit1,unit2⟩
    exact ⟨⟨comm,assoc,fun x y z h => mono x y z z h le_rfl,fun x y z h => mono z z x y le_rfl h⟩,hb,hc,unit1,unit2⟩

set_option maxHeartbeats 100000 in
theorem closure_match (f : UInterval → EReal) (a : UInterval) :
    upClosure f a ↔ (∀ x y : UnitI,
      ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⟨0, le_rfl, zero_le_one⟩) := by
  unfold upClosure pairUp inUp
  simp only [and_assoc]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_20 ↔ Audit.A5169s20.claim_1 := by
  unfold Audit.A5169.claim_20 Audit.A5169s20.claim_1
  constructor
  · intro h b a c hb hc f hi hm hzero hclosure
    obtain ⟨r,hr⟩ := (hasBothInverses hi).1
    have he := h b a c f r hb hc hi hm hzero ((closure_match f a).mpr hclosure) hr
    rw [operation_match f r hr a c hc hm] at he
    exact (axioms_match b a c _ hb hc).mp he
  · intro h b a c f r hb hc hi hm hzero hclosure hr
    rw [operation_match f r hr a c hc hm]
    exact (axioms_match b a c _ hb hc).mpr (h b a c hb hc f hi hm hzero ((closure_match f a).mp hclosure))

end Sub.S5169s20
