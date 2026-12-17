import Mathlib
import Audit.A4907
import Audit.A4907s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s19

open scoped Classical

set_option maxHeartbeats 100000 in
private theorem below_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) :
    Audit.A4907.Neutral (Audit.A4907.Low e) e T ↔ Audit.A4907s19.isLowerTNorm e T := by
  unfold Audit.A4907s19.isLowerTNorm
  constructor
  · intro h
    refine ⟨fun x hx y hy => ⟨bot_le,h.mul x hx.2 y hy.2⟩,
      fun x hx y hy => h.comm x hx.2 y hy.2, fun x hx y hy z hz => h.assoc x hx.2 y hy.2 z hz.2,
      ?_, fun x hx y hy z hz hxy => h.inc z hz.2 x hx.2 y hy.2 hxy, fun x hx => h.unit x hx.2⟩
    intro x hx y hy z hz hxy
    rw [h.comm x hx.2 z hz.2, h.comm y hy.2 z hz.2]
    exact h.inc z hz.2 x hx.2 y hy.2 hxy
  · rintro ⟨hm,hc,ha,_,hi,hu⟩
    exact ⟨⟨⟨fun x hx y hy => (hm x ⟨bot_le,hx⟩ y ⟨bot_le,hy⟩).2,
      fun x hx y hy => hc x ⟨bot_le,hx⟩ y ⟨bot_le,hy⟩,
      fun x hx y hy z hz => ha x ⟨bot_le,hx⟩ y ⟨bot_le,hy⟩ z ⟨bot_le,hz⟩⟩,
      fun x hx y hy z hz hyz => hi y ⟨bot_le,hy⟩ z ⟨bot_le,hz⟩ x ⟨bot_le,hx⟩ hyz⟩,
      le_rfl, fun x hx => hu x ⟨bot_le,hx⟩⟩

private theorem interior_agrees {L : Type} [Lattice L] (f : L → L) :
    Audit.A4907.Inside f ↔ Audit.A4907s19.isInteriorMap f := by
  unfold Audit.A4907.Inside Audit.A4907s19.isInteriorMap
  exact ⟨fun h => ⟨h.ext,h.join,h.idem⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

set_option maxHeartbeats 100000 in
private theorem uninorm_agrees {L : Type} [Lattice L] (e : L) (U : L → L → L) :
    Audit.A4907.Uni e U ↔ Audit.A4907s19.isUninormAt e U := by
  unfold Audit.A4907s19.isUninormAt
  constructor
  · intro h
    have hc : ∀ x y, U x y = U y x := fun x y => h.comm x trivial y trivial
    refine ⟨hc, fun x y z => h.assoc x trivial y trivial z trivial, ?_,
      fun x y z hxy => h.inc z trivial x trivial y trivial hxy, fun x => h.unit x trivial⟩
    intro x y z hxy
    rw [hc x z, hc y z]
    exact h.inc z trivial x trivial y trivial hxy
  · rintro ⟨hc,ha,_,hi,hu⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => hc x y,
      fun x _ y _ z _ => ha x y z⟩, fun x _ y _ z _ hyz => hi y z x hyz⟩,
      trivial, fun x _ => hu x⟩

private theorem lift_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (f : L → L) (x : L) :
    Audit.A4907.liftAt (L := Lᵒᵈ) e f f x =
      (if x = ⊤ then ⊤ else f x ⊔ (x ⊓ e)) := by
  unfold Audit.A4907.liftAt
  change (if x = ⊤ then ⊤ else (if e ≤ x then f x else f x) ⊔ (x ⊓ e)) = _
  rw [ite_self]

private theorem band {L : Type} [Lattice L] [BoundedOrder L] (e : L) (x : L) :
    x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ ↔ ¬ x ≤ e ∧ x ≠ ⊤ := by
  constructor
  · rintro (hi | hi)
    · exact ⟨hi.1, fun h => hi.2 (h.symm ▸ le_top)⟩
    · exact ⟨hi.1.not_ge, ne_of_lt hi.2⟩
  · rintro ⟨h,ht⟩
    by_cases a : e ≤ x
    · exact Or.inr ⟨lt_of_le_not_ge a h, lt_top_iff_ne_top.mpr ht⟩
    · exact Or.inl ⟨h,a⟩

private theorem neutral_band {L : Type} [Lattice L] [BoundedOrder L] (e : L) (x : L) :
    x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ ↔ ¬ x ≤ e := by
  constructor
  · rintro (hi | hi)
    · exact hi.1
    · exact hi.1.not_ge
  · intro hx
    by_cases a : e ≤ x
    · exact Or.inr ⟨lt_of_le_not_ge a hx, le_top⟩
    · exact Or.inl ⟨hx,a⟩

set_option maxHeartbeats 100000 in
private theorem paper_at_bottom {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (f : L → L) (he : e ≠ ⊥) (x y : L)
    (hz : x = ⊥ ∨ y = ⊥) : Audit.A4907s19.oneInteriorU e T f x y = ⊥ := by
  unfold Audit.A4907s19.oneInteriorU
  have hn₁ : (⊥ : L) ∉ Set.Ioc ⊥ e := fun h => lt_irrefl _ h.1
  have hn₂ : (⊥ : L) ∉ Set.Ioo ⊥ e := fun h => lt_irrefl _ h.1
  have hn₃ : (⊥ : L) ∉ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ :=
    fun h => (neutral_band e ⊥).mp h bot_le
  have hn₄ : (⊥ : L) ∉ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ :=
    fun h => ((band e ⊥).mp h).1 bot_le
  rcases hz with rfl | rfl
  · have h₁ : ¬((⊥ : L) ∈ Set.Ioc ⊥ e ∧ y ∈ Set.Ioc ⊥ e) := fun h => hn₁ h.1
    have h₂ : ¬((⊥ : L) ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ ∧ y = e) :=
      fun h => hn₃ h.1
    have h₃ : ¬((⊥ : L) = e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤) :=
      fun h => he h.1.symm
    have h₄ : ¬((⊥ : L) ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ ∧ y ∈ Set.Ioo ⊥ e) :=
      fun h => hn₄ h.1
    have h₅ : ¬((⊥ : L) ∈ Set.Ioo ⊥ e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤) :=
      fun h => hn₂ h.1
    rw [if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄, if_neg h₅, if_pos (Or.inr rfl)]
  · have h₁ : ¬(x ∈ Set.Ioc ⊥ e ∧ (⊥ : L) ∈ Set.Ioc ⊥ e) := fun h => hn₁ h.2
    have h₂ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ ∧ (⊥ : L) = e) :=
      fun h => he h.2.symm
    have h₃ : ¬(x = e ∧ (⊥ : L) ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤) :=
      fun h => hn₃ h.2
    have h₄ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ ∧ (⊥ : L) ∈ Set.Ioo ⊥ e) :=
      fun h => hn₂ h.2
    have h₅ : ¬(x ∈ Set.Ioo ⊥ e ∧ (⊥ : L) ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤) :=
      fun h => hn₄ h.2
    rw [if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄, if_neg h₅, if_pos (Or.inl rfl)]

set_option maxHeartbeats 100000 in
private theorem operation_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (f : L → L) (he : e ≠ ⊥) :
    Audit.A4907.floorCon e T f f = Audit.A4907s19.oneInteriorU e T f := by
  funext x y
  unfold Audit.A4907.floorCon Audit.A4907.capCon Audit.A4907.crown
    Audit.A4907.con Audit.A4907.merge Audit.A4907.act
  change (if x = ⊥ ∨ y = ⊥ then ⊥ else
    if x ≤ e then if y ≤ e then T x y else
      if x = e then y else Audit.A4907.liftAt (L := Lᵒᵈ) e f f y
    else if y ≤ e then if y = e then x else Audit.A4907.liftAt (L := Lᵒᵈ) e f f x else ⊤) = _
  by_cases hz : x = ⊥ ∨ y = ⊥
  · rw [if_pos hz, paper_at_bottom e T f he x y hz]
  · have hxb : ⊥ < x := bot_lt_iff_ne_bot.mpr (fun h => hz (Or.inl h))
    have hyb : ⊥ < y := bot_lt_iff_ne_bot.mpr (fun h => hz (Or.inr h))
    have hflip : ¬(y = ⊥ ∨ x = ⊥) := fun h => hz h.symm
    rw [if_neg hz, lift_agrees, lift_agrees]
    unfold Audit.A4907s19.oneInteriorU
    by_cases hx : x ≤ e
    · by_cases hy : y ≤ e
      · rw [if_pos hx, if_pos hy, if_pos ⟨⟨hxb,hx⟩,⟨hyb,hy⟩⟩]
      · have hn₁ : ¬(x ∈ Set.Ioc ⊥ e ∧ y ∈ Set.Ioc ⊥ e) := fun h => hy h.2.2
        have hn₂ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ ∧ y = e) :=
          fun h => (neutral_band e x).mp h.1 hx
        have hn₄ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ ∧ y ∈ Set.Ioo ⊥ e) :=
          fun h => ((band e x).mp h.1).1 hx
        rw [if_pos hx, if_neg hy, if_neg hn₁, if_neg hn₂]
        by_cases hex : x = e
        · rw [if_pos hex, if_pos ⟨hex,(neutral_band e y).mpr hy⟩]
        · have hn₃ : ¬(x = e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤) :=
            fun h => hex h.1
          rw [if_neg hex, if_neg hn₃, if_neg hn₄]
          by_cases ht : y = ⊤
          · have hn₅ : ¬(x ∈ Set.Ioo ⊥ e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤) :=
              fun h => ((band e y).mp h.2).2 ht
            rw [if_pos ht, if_neg hn₅, if_neg hflip]
          · rw [if_neg ht, if_pos ⟨⟨hxb,lt_of_le_of_ne hx hex⟩,(band e y).mpr ⟨hy,ht⟩⟩]
    · by_cases hy : y ≤ e
      · have hn₁ : ¬(x ∈ Set.Ioc ⊥ e ∧ y ∈ Set.Ioc ⊥ e) := fun h => hx h.1.2
        rw [if_neg hx, if_pos hy, if_neg hn₁]
        by_cases hey : y = e
        · rw [if_pos hey, if_pos ⟨(neutral_band e x).mpr hx,hey⟩]
        · have hn₂ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ ∧ y = e) :=
            fun h => hey h.2
          have hn₃ : ¬(x = e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤) :=
            fun h => hx h.1.le
          rw [if_neg hey, if_neg hn₂, if_neg hn₃]
          by_cases ht : x = ⊤
          · have hn₄ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ ∧ y ∈ Set.Ioo ⊥ e) :=
              fun h => ((band e x).mp h.1).2 ht
            have hn₅ : ¬(x ∈ Set.Ioo ⊥ e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤) :=
              fun h => hx h.1.2.le
            rw [if_pos ht, if_neg hn₄, if_neg hn₅, if_neg hflip]
          · rw [if_neg ht, if_pos ⟨(band e x).mpr ⟨hx,ht⟩,⟨hyb,lt_of_le_of_ne hy hey⟩⟩]
      · have hn₁ : ¬(x ∈ Set.Ioc ⊥ e ∧ y ∈ Set.Ioc ⊥ e) := fun h => hx h.1.2
        have hn₂ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤ ∧ y = e) :=
          fun h => hy h.2.le
        have hn₃ : ¬(x = e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioc e ⊤) :=
          fun h => hx h.1.le
        have hn₄ : ¬(x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤ ∧ y ∈ Set.Ioo ⊥ e) :=
          fun h => hy h.2.2.le
        have hn₅ : ¬(x ∈ Set.Ioo ⊥ e ∧ y ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤) :=
          fun h => hx h.1.2.le
        rw [if_neg hx, if_neg hy, if_neg hn₁, if_neg hn₂, if_neg hn₃, if_neg hn₄, if_neg hn₅,
          if_neg hflip]

private theorem outside_agrees {L : Type} [Lattice L] [BoundedOrder L] (e : L) (f : L → L) :
    (∀ x, Audit.A4907.sideways e x ∨ Audit.A4907.StrictHi e x → ¬ f x ≤ e) ↔
    (∀ x ∈ Audit.A4907s19.incomparableWith e ∪ Set.Ioo e ⊤, f x ∉ Set.Icc ⊥ e) := by
  constructor
  · intro h x hx hf
    exact h x hx hf.2
  · intro h x hx hf
    exact h x hx ⟨bot_le,hf⟩

private theorem positivity_agrees {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (T : L → L → L) : Audit.A4907.long e T ↔ Audit.A4907s19.positiveInside e T :=
  ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4907.claim_19 ↔ Audit.A4907s19.claim_1 := by
  unfold Audit.A4907.claim_19 Audit.A4907s19.claim_1 Audit.A4907.middle Audit.A4907.floorLaw
  constructor
  · intro first L _ _ e T f hb ht hn hi
    have h := first L e ⟨bot_lt_iff_ne_bot.mpr hb, lt_top_iff_ne_top.mpr ht⟩
      T ((below_agrees e T).mpr hn) f ((interior_agrees f).mpr hi)
    rw [operation_agrees e T f hb, uninorm_agrees, outside_agrees, positivity_agrees] at h
    exact h
  · intro second L _ _ e he T hn f hi
    rw [operation_agrees e T f (bot_lt_iff_ne_bot.mp he.1), uninorm_agrees,
      outside_agrees, positivity_agrees]
    exact second L e T f (bot_lt_iff_ne_bot.mp he.1) (lt_top_iff_ne_top.mp he.2)
      ((below_agrees e T).mp hn) ((interior_agrees f).mp hi)

end Sub.S4907s19
