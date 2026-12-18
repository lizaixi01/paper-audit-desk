import Mathlib
import Audit.A4907
import Audit.A4907s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7322

open Audit.A4907 Audit.A4907s41

private theorem lower_eq {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (he : middle e) (T : Bin L) (i : L → L) :
    lowerId e T i = floorCon e T id i := by
  funext x y
  classical
  unfold lowerId
  change _ = (if x = ⊥ ∨ y = ⊥ then ⊥ else
    if x ≤ e then (if y ≤ e then T x y else if x = e then y else
      if y = ⊤ then ⊤ else (if e ≤ y then y else i y) ⊔ (y ⊓ e))
    else if y ≤ e then (if y = e then x else if x = ⊤ then ⊤ else
      (if e ≤ x then x else i x) ⊔ (x ⊓ e)) else ⊤)
  obtain ⟨hb,ht⟩ := he
  have classify (z : L) : z = ⊥ ∨ z = ⊤ ∨ z = e ∨
      (⊥ < z ∧ z < e) ∨ (e < z ∧ z < ⊤) ∨ (¬ z ≤ e ∧ ¬ e ≤ z) := by
    by_cases hz : z = ⊥ <;> by_cases hz' : z = ⊤ <;>
      by_cases hze : z ≤ e <;> by_cases hez : e ≤ z <;>
      simp_all [lt_iff_le_and_ne] <;> grind [le_antisymm]
  rcases classify x with rfl|rfl|rfl|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    rcases classify y with rfl|rfl|rfl|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    simp_all (config := {contextual := true}) [lt_iff_le_and_ne] <;>
    (try split_ifs) <;> grind [le_antisymm, bot_le, le_top, sup_inf_self]

private theorem upper_eq {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (S : Bin L) (d : L → L) : upperPrinted e S d = printed38 e S d := by
  classical
  funext x y
  simp [upperPrinted, printed38, sideways, StrictLo, StrictHi]
  grind

theorem solution : Audit.A4907.claim_41 ↔ Audit.A4907s41.claim_1 := by
  constructor
  · intro h L _ _ e hb ht T hm hc ha hi hu i hle hmeet hid
    have nt : Neutral (Low e) e T := by
      refine ⟨⟨⟨hm,hc,ha⟩,?_⟩,le_rfl,hu⟩
      intro x hx y hy z hz l
      rw [hc x hx y hy,hc x hx z hz]
      exact hi y hy z hz x hx l
    exact (lower_eq e ⟨hb,ht⟩ T i).trans
      ((h Lᵒᵈ e ⟨ht,hb⟩ T nt.flip i ⟨hle,hmeet,hid⟩).symm.trans
        (upper_eq (L:=Lᵒᵈ) e T i).symm)
  · intro h L _ _ e he S hs d hd
    have n := hs.flip
    have r := h Lᵒᵈ e he.2 he.1 S n.mul n.comm n.assoc
      (fun _ hx _ hy _ hz l => n.incL hx hy hz l) n.unit d hd.ext hd.join hd.idem
    exact (upper_eq e S d).symm.trans (r.symm.trans (lower_eq (L:=Lᵒᵈ) e ⟨he.2,he.1⟩ S d))

end Sub.S7322
