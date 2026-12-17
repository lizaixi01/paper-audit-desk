import Mathlib
import Audit.A4171
import Audit.A4171s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4171s17

open scoped Classical

private noncomputable def entry {L : Type} [Lattice L] [BoundedOrder L]
    (a z x y : L) : L :=
  if x ≤ a ∧ y ≤ a then x ⊔ y
  else if a ≤ x ∧ a ≤ y then x ⊓ y
  else if (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) then a
  else if x ≤ a ∧ y ∈ Audit.A4171s17.incompSet a then x ⊔ (y ⊓ a)
  else if x ∈ Audit.A4171s17.incompSet a ∧ y ≤ a then y ⊔ (x ⊓ a)
  else if a ≤ x ∧ y ∈ Audit.A4171s17.incompSet a then x ⊓ (y ⊔ a)
  else if x ∈ Audit.A4171s17.incompSet a ∧ a ≤ y then y ⊓ (x ⊔ a)
  else z

set_option maxHeartbeats 100000 in
private theorem entry_agrees {L : Type} [Lattice L] [BoundedOrder L] (a z x y : L) :
    entry a z x y =
      if x ≤ a ∨ y ≤ a then Audit.A4171.lo a x y
      else if a ≤ x ∨ a ≤ y then Audit.A4171.hi a x y else z := by
  unfold entry
  by_cases hbelow : x ≤ a ∧ y ≤ a
  · rw [if_pos hbelow, if_pos (Or.inl hbelow.1), Audit.A4171.lo,
      inf_eq_left.mpr hbelow.1, inf_eq_left.mpr hbelow.2]
  rw [if_neg hbelow]
  by_cases habove : a ≤ x ∧ a ≤ y
  · rw [if_pos habove]
    by_cases h : x ≤ a ∨ y ≤ a
    · rw [if_pos h, Audit.A4171.lo, inf_eq_right.mpr habove.1, inf_eq_right.mpr habove.2, sup_idem]
      rcases h with hx | hy
      · rw [le_antisymm hx habove.1, inf_eq_left.mpr habove.2]
      · rw [le_antisymm hy habove.2, inf_eq_right.mpr habove.1]
    · rw [if_neg h, if_pos (Or.inl habove.1), Audit.A4171.hi,
        sup_eq_left.mpr habove.1, sup_eq_left.mpr habove.2]
  rw [if_neg habove]
  by_cases hcross : (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a)
  · rw [if_pos hcross]
    rcases hcross with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [if_pos (Or.inl hx), Audit.A4171.lo, inf_eq_left.mpr hx, inf_eq_right.mpr hy, sup_eq_right.mpr hx]
    · rw [if_pos (Or.inr hy), Audit.A4171.lo, inf_eq_right.mpr hx, inf_eq_left.mpr hy, sup_eq_left.mpr hy]
  rw [if_neg hcross]
  by_cases hleft : x ≤ a ∧ y ∈ Audit.A4171s17.incompSet a
  · rw [if_pos hleft, if_pos (Or.inl hleft.1), Audit.A4171.lo, inf_eq_left.mpr hleft.1]
  rw [if_neg hleft]
  by_cases hright : x ∈ Audit.A4171s17.incompSet a ∧ y ≤ a
  · rw [if_pos hright, if_pos (Or.inr hright.2), Audit.A4171.lo, inf_eq_left.mpr hright.2, sup_comm]
  rw [if_neg hright]
  by_cases hleft' : a ≤ x ∧ y ∈ Audit.A4171s17.incompSet a
  · have hlow : ¬ (x ≤ a ∨ y ≤ a) :=
      fun h => h.elim (fun hx => hleft ⟨hx,hleft'.2⟩) hleft'.2.1
    rw [if_pos hleft', if_neg hlow, if_pos (Or.inl hleft'.1), Audit.A4171.hi, sup_eq_left.mpr hleft'.1]
  rw [if_neg hleft']
  by_cases hright' : x ∈ Audit.A4171s17.incompSet a ∧ a ≤ y
  · have hlow : ¬ (x ≤ a ∨ y ≤ a) :=
      fun h => h.elim hright'.1.1 (fun hy => hright ⟨hright'.1,hy⟩)
    rw [if_pos hright', if_neg hlow, if_pos (Or.inr hright'.2), Audit.A4171.hi,
      sup_eq_left.mpr hright'.2, inf_comm]
  rw [if_neg hright']
  have hx : ¬ x ≤ a := fun hx =>
    hleft ⟨hx,fun hy => hbelow ⟨hx,hy⟩,fun hy => hcross (Or.inl ⟨hx,hy⟩)⟩
  have hy : ¬ y ≤ a := fun hy =>
    hright ⟨⟨hx,fun hx' => hcross (Or.inr ⟨hx',hy⟩)⟩,hy⟩
  have hx' : ¬ a ≤ x := fun hx' => hleft' ⟨hx',hy,fun hy' => habove ⟨hx',hy'⟩⟩
  have hy' : ¬ a ≤ y := fun hy' => hright' ⟨⟨hx,hx'⟩,hy'⟩
  rw [if_neg (fun h => h.elim hx hy), if_neg (fun h => h.elim hx' hy')]

private theorem glue_agrees {L : Type} [Lattice L] [BoundedOrder L] (a b x y : L) :
    Audit.A4171s17.V3 a b x y = Audit.A4171.glue a b x y := by
  change entry a (if x = y then x else b) x y = Audit.A4171.glue a b x y
  rw [entry_agrees]
  rfl

private theorem square_agrees {L : Type} [Lattice L] [BoundedOrder L] (a p q x y : L) :
    Audit.A4171s17.V6 a p q x y = Audit.A4171.printedSquare a (p ⊓ q) x y := by
  change entry a (p ⊓ q) x y = Audit.A4171.printedSquare a (p ⊓ q) x y
  rw [entry_agrees]
  unfold Audit.A4171.printedSquare Audit.A4171.glue
  by_cases hlow : x ≤ a ∨ y ≤ a
  · rw [if_pos hlow, if_neg (fun h => hlow.elim h.1.1 h.2.1), if_pos hlow]
  rw [if_neg hlow]
  by_cases hhigh : a ≤ x ∨ a ≤ y
  · rw [if_pos hhigh, if_neg (fun h => hhigh.elim h.1.2 h.2.2), if_neg hlow, if_pos hhigh]
  have h : Audit.A4171.off a x ∧ Audit.A4171.off a y :=
    ⟨⟨fun hx => hlow (Or.inl hx),fun hx => hhigh (Or.inl hx)⟩,
     ⟨fun hy => hlow (Or.inr hy),fun hy => hhigh (Or.inr hy)⟩⟩
  rw [if_neg hhigh, if_pos h]

private theorem incomp_agrees {L : Type} [Lattice L] [BoundedOrder L] {a p q : L}
    (h : Audit.A4171.PairAt a p q) : Audit.A4171s17.incompSet a = {p,q} := by
  ext x
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact h.only x
  · intro hx
    rcases hx with rfl | rfl
    · exact h.left
    · exact h.right

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4171.claim_17 ↔ Audit.A4171s17.claim_1 := by
  unfold Audit.A4171.claim_17 Audit.A4171s17.claim_1
  constructor
  · intro first L _ _ a p q hbot htop hset hne hcomp hmeet
    have hmem : ∀ x, Audit.A4171.off a x ↔ x = p ∨ x = q := by
      intro x
      change x ∈ Audit.A4171s17.incompSet a ↔ _
      rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hpair : Audit.A4171.PairAt a p q :=
      ⟨⟨hbot,htop⟩,hne,(hmem p).mpr (Or.inl rfl),(hmem q).mpr (Or.inr rfl),fun x => (hmem x).mp⟩
    obtain ⟨hp,hq⟩ := first L a p q hpair hcomp hmeet
    constructor
    · intro h x y
      rw [square_agrees, glue_agrees]
      exact congrFun (congrFun (hp h) x) y
    · intro h x y
      change Audit.A4171s17.V6 a p q x y = Audit.A4171s17.V3 a q x y
      rw [square_agrees, glue_agrees]
      exact congrFun (congrFun (hq h) x) y
  · intro second L _ _ a p q hpair hcomp hmeet
    obtain ⟨hp,hq⟩ := second L a p q hpair.inner.1 hpair.inner.2 (incomp_agrees hpair) hpair.ne hcomp hmeet
    constructor
    · intro h
      funext x y
      have he := hp h x y
      rw [square_agrees, glue_agrees] at he
      exact he
    · intro h
      funext x y
      have he := hq h x y
      change Audit.A4171s17.V6 a p q x y = Audit.A4171s17.V3 a q x y at he
      rw [square_agrees, glue_agrees] at he
      exact he

end Sub.S4171s17
