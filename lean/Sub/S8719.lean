import Audit.A5509
import Audit.A5509s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8719

open Audit.A5509 Audit.A5509s63 Set
def raw (u : FN) : ℝ → ℝ := fun x => (u.val x).val

theorem rawSupp (u : FN) : support0 (raw u) = supp u.val := rfl

theorem fuzzyBridge (u : Curve) :
    Fuzzy u ↔ fuzzyNumber (fun x => (u x).val) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.norm
    refine ⟨fun y => (u y).property, ⟨x, congrArg Subtype.val hx⟩,
      fun y z t ht ht' => h.conv y z ⟨t, ht, ht'⟩, ?_, h.compact⟩
    intro y b hb
    by_cases h1 : b ≤ 1
    · exact h.usc y ⟨b, (u y).property.1.trans hb.le, h1⟩ hb
    · exact Filter.Eventually.of_forall fun z =>
        lt_of_le_of_lt (u z).property.2 (lt_of_not_ge h1)
  · rintro ⟨_, ⟨x, hx⟩, hc, hs, hk⟩
    exact ⟨⟨x, Subtype.ext hx⟩, fun y z t => hc y z t.val t.property.1 t.property.2,
      fun y b hb => hs y b.val hb, hk⟩

theorem rawFuzzy (u : FN) : fuzzyNumber (raw u) :=
  (fuzzyBridge u.val).mp u.property

private theorem coreRaw (u : FN) : u.val (coreStart (raw u)) = ⊤ := by
  let A := {x | (⊤ : U) ≤ u.val x}
  have hA : A = {x | raw u x = 1} := by
    ext x
    exact ⟨fun h => congrArg Subtype.val (top_unique h), fun h => (Subtype.ext h : u.val x = ⊤).ge⟩
  have hc : IsCompact A := u.property.compact.of_isClosed_subset
    (u.property.usc.isClosed_preimage ⊤) (fun x h => subset_closure (show (⊥ : U) < u.val x from bot_lt_top.trans_le h))
  obtain ⟨x,hx⟩ := u.property.norm
  have hm := hc.sInf_mem ⟨x,hx.ge⟩
  rw [hA] at hm
  exact Subtype.ext hm

theorem leftRaw (u : FN) (x : ℝ) : leftPart (raw u) x = (faceL u.val x).val := by
  rw [leftPart, rawSupp]
  split
  · rename_i hx
    have hz : faceL u.val x = ⊥ := by
      apply bot_unique
      refine iSup_le fun y => iSup_le fun hy => ?_
      exact le_of_not_gt fun h => hx.not_ge
        ((csInf_le u.property.compact.bddBelow (show y ∈ supp u.val from subset_closure h)).trans hy)
    rw [hz]
    rfl
  split
  · rename_i hx
    rw [u.property.left (coreRaw u) hx]
    rfl
  · rename_i hx
    rw [core_left (coreRaw u) (le_of_not_ge hx)]
    rfl

theorem rightRaw (u : FN) (x : ℝ) : rightPart (raw u) x = (faceR u.val x).val := by
  rw [rightPart, rawSupp]
  split
  · rename_i hx
    rw [core_right (coreRaw u) hx.le]
    rfl
  rename_i hx
  split
  · rw [u.property.right (coreRaw u) (le_of_not_gt hx)]
    rfl
  · rename_i h
    have hz : faceR u.val x = ⊥ := by
      apply bot_unique
      refine iSup_le fun y => iSup_le fun hy => ?_
      exact le_of_not_gt fun k => h
        (hy.trans (le_csSup u.property.compact.bddAbove (show y ∈ supp u.val from subset_closure k)))
    rw [hz]
    rfl


theorem impMinRaw (a b : U) : godelImp a.val b.val = (res min a b).val := by
  rw [godelImp, min_res]
  by_cases h : a ≤ b
  · rw [ite_eq_left h, ite_eq_left (show a.val ≤ b.val from h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ a.val ≤ b.val from h)]

theorem impProdRaw (a b : U) : productImp a.val b.val = (res prodU a b).val := by
  rw [productImp, prod_res]
  rfl


private theorem infRaw (f : ℝ → U) : (⨅ x, (f x).val) = (⨅ x, f x).val := by
  have hb : BddBelow (Set.range fun x => (f x).val) :=
    ⟨0, by rintro _ ⟨x,rfl⟩; exact (f x).property.1⟩
  have h : ∀ x, (⨅ x, (f x).val) ≤ (f x).val := fun x => ciInf_le hb x
  let a : U := ⟨⨅ x, (f x).val, le_ciInf (fun x => (f x).property.1),
    (h 0).trans (f 0).property.2⟩
  exact le_antisymm (show a ≤ ⨅ x, f x from le_iInf fun x => h x)
    (le_ciInf fun x => show (⨅ y, f y) ≤ f x from iInf_le f x)

private theorem cmpRaw (T : Op) (I : ℝ → ℝ → ℝ)
    (h : ∀ a b : U, I a.val b.val = (res T a b).val) (u v : FN) :
    comparison I (raw u) (raw v) = (Pnum T u v).val := by
  unfold comparison Pnum orderV
  rw [← infRaw]
  simp only [leftRaw, rightRaw, h]
  rfl


-- Transfer arbitrary predicates of the two numerical scores, independently
-- of whether either comparison vanishes.
private theorem scores (R : ℝ → ℝ → Prop) (a b : FN) :
    R (Pnum min a b).val (Pnum prodU a b).val ↔
    R (comparison godelImp (raw a) (raw b)) (comparison productImp (raw a) (raw b)) := by
  rw [cmpRaw min _ impMinRaw, cmpRaw prodU _ impProdRaw]

private def pack (u : ℝ → ℝ) (h : fuzzyNumber u) : FN :=
  let f : Curve := fun x => ⟨u x, h.1 x⟩
  ⟨f, (fuzzyBridge f).mpr h⟩

theorem solution : Audit.A5509.claim_63 ↔ Audit.A5509s63.claim_1 := by
  let R := fun x y : ℝ => x = 0 ∧ y = 0
  constructor
  · intro h u v hu hv ne
    let a := pack u hu
    let b := pack v hv
    have sep : ¬ supp a.val ⊆ supp b.val ∨ ¬ supp b.val ⊆ supp a.val := by
      by_cases hab : supp a.val ⊆ supp b.val
      · exact Or.inr fun hba => ne (Set.Subset.antisymm hab hba)
      · exact Or.inl hab
    obtain ⟨hl, hr⟩ := h a b sep
    exact (scores R a b).mp ⟨congrArg Subtype.val hl, congrArg Subtype.val hr⟩
  · intro h a b sep
    have ne : support0 (raw a) ≠ support0 (raw b) := by
      rw [rawSupp, rawSupp]
      intro he
      exact sep.elim (fun hn => hn he.le) (fun hn => hn he.ge)
    have hs := (scores R a b).mpr (h _ _ (rawFuzzy a) (rawFuzzy b) ne)
    exact ⟨Subtype.ext hs.1, Subtype.ext hs.2⟩

end Sub.S8719
