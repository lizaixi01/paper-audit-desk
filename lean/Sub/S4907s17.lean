import Mathlib
import Audit.A4907
import Audit.A4907s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s17

open scoped Classical

set_option maxHeartbeats 100000 in
private theorem below_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) :
    Audit.A4907.Neutral (Audit.A4907.Low e) e T ↔ Audit.A4907s17.isLowerTNorm e T := by
  unfold Audit.A4907s17.isLowerTNorm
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
    Audit.A4907.Inside f ↔ Audit.A4907s17.isInteriorMap f := by
  unfold Audit.A4907.Inside Audit.A4907s17.isInteriorMap
  exact ⟨fun h => ⟨h.ext,h.join,h.idem⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

set_option maxHeartbeats 100000 in
private theorem uninorm_agrees {L : Type} [Lattice L] (e : L) (U : L → L → L) :
    Audit.A4907.Uni e U ↔ Audit.A4907s17.isUninormAt e U := by
  unfold Audit.A4907s17.isUninormAt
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

private theorem neutral_band {L : Type} [Lattice L] [BoundedOrder L] (e : L) (x : L) :
    x ∈ Audit.A4907s17.incomparableWith e ∪ Set.Ioc e ⊤ ↔ ¬ x ≤ e := by
  constructor
  · rintro (hi | hi)
    · exact hi.1
    · exact hi.1.not_ge
  · intro hx
    by_cases a : e ≤ x
    · exact Or.inr ⟨lt_of_le_not_ge a hx, le_top⟩
    · exact Or.inl ⟨hx,a⟩


set_option maxHeartbeats 100000 in
private theorem operation_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (f g : L → L) (he : e ≠ ⊥) :
    Audit.A4907.floorCon e T f g = Audit.A4907s17.twoInteriorU e T f g := by
  funext x y
  unfold Audit.A4907.floorCon Audit.A4907.capCon Audit.A4907.crown
    Audit.A4907.con Audit.A4907.merge Audit.A4907.act Audit.A4907s17.twoInteriorU
  let I := Audit.A4907s17.incomparableWith e
  let A := Set.Ioo (⊥ : L) e
  let B := Set.Ioo e (⊤ : L)
  let J := Set.Ioc (⊥ : L) e
  let O := I ∪ Set.Ioc e (⊤ : L)
  have hO (x : L) : x ∈ O ↔ ¬ x ≤ e := neutral_band e x
  let lift (z : L) : L := if z = ⊤ then ⊤ else (if e ≤ z then f z else g z) ⊔ (z ⊓ e)
  change (if x = ⊥ ∨ y = ⊥ then ⊥ else
    if x ≤ e then if y ≤ e then T x y else if x = e then y else lift y
    else if y ≤ e then if y = e then x else lift x else ⊤) =
    (if x ∈ J ∧ y ∈ J then T x y
    else if x ∈ O ∧ y = e then x
    else if x = e ∧ y ∈ O then y
    else if x ∈ B ∧ y ∈ A then f x ⊔ (x ⊓ e)
    else if x ∈ A ∧ y ∈ B then f y ⊔ (y ⊓ e)
    else if x ∈ I ∧ y ∈ A then g x ⊔ (x ⊓ e)
    else if x ∈ A ∧ y ∈ I then g y ⊔ (y ⊓ e)
    else if y = ⊥ ∨ x = ⊥ then ⊥ else ⊤)
  by_cases hb : x = ⊥ ∨ y = ⊥
  · rw [if_pos hb]
    have hJ : (⊥ : L) ∉ J := fun h => lt_irrefl _ h.1
    have hA : (⊥ : L) ∉ A := fun h => lt_irrefl _ h.1
    have hB : (⊥ : L) ∉ B := fun h => h.1.not_ge bot_le
    have hI : (⊥ : L) ∉ I := fun h => h.1 bot_le
    have ho : (⊥ : L) ∉ O := fun h => (hO ⊥).mp h bot_le
    rcases hb with rfl | rfl
    · have hn₁ : ¬((⊥ : L) ∈ J ∧ y ∈ J) := fun h => hJ h.1
      have hn₂ : ¬((⊥ : L) ∈ O ∧ y = e) := fun h => ho h.1
      have hn₃ : ¬((⊥ : L) = e ∧ y ∈ O) := fun h => he h.1.symm
      have hn₄ : ¬((⊥ : L) ∈ B ∧ y ∈ A) := fun h => hB h.1
      have hn₅ : ¬((⊥ : L) ∈ A ∧ y ∈ B) := fun h => hA h.1
      have hn₆ : ¬((⊥ : L) ∈ I ∧ y ∈ A) := fun h => hI h.1
      have hn₇ : ¬((⊥ : L) ∈ A ∧ y ∈ I) := fun h => hA h.1
      rw [if_neg hn₁, if_neg hn₂, if_neg hn₃, if_neg hn₄, if_neg hn₅, if_neg hn₆, if_neg hn₇,
        if_pos (Or.inr rfl)]
    · have hn₁ : ¬(x ∈ J ∧ (⊥ : L) ∈ J) := fun h => hJ h.2
      have hn₂ : ¬(x ∈ O ∧ (⊥ : L) = e) := fun h => he h.2.symm
      have hn₃ : ¬(x = e ∧ (⊥ : L) ∈ O) := fun h => ho h.2
      have hn₄ : ¬(x ∈ B ∧ (⊥ : L) ∈ A) := fun h => hA h.2
      have hn₅ : ¬(x ∈ A ∧ (⊥ : L) ∈ B) := fun h => hB h.2
      have hn₆ : ¬(x ∈ I ∧ (⊥ : L) ∈ A) := fun h => hA h.2
      have hn₇ : ¬(x ∈ A ∧ (⊥ : L) ∈ I) := fun h => hI h.2
      rw [if_neg hn₁, if_neg hn₂, if_neg hn₃, if_neg hn₄, if_neg hn₅, if_neg hn₆, if_neg hn₇,
        if_pos (Or.inl rfl)]
  · have hxb : ⊥ < x := bot_lt_iff_ne_bot.mpr (fun h => hb (Or.inl h))
    have hyb : ⊥ < y := bot_lt_iff_ne_bot.mpr (fun h => hb (Or.inr h))
    have hflip : ¬(y = ⊥ ∨ x = ⊥) := fun h => hb h.symm
    rw [if_neg hb]
    by_cases hx : x ≤ e
    · rw [if_pos hx]
      by_cases hy : y ≤ e
      · rw [if_pos hy, if_pos ⟨⟨hxb,hx⟩,⟨hyb,hy⟩⟩]
      · have hn₁ : ¬(x ∈ J ∧ y ∈ J) := fun h => hy h.2.2
        have hn₂ : ¬(x ∈ O ∧ y = e) := fun h => (hO x).mp h.1 hx
        rw [if_neg hy, if_neg hn₁, if_neg hn₂]
        by_cases he' : x = e
        · rw [if_pos he', if_pos ⟨he',(hO y).mpr hy⟩]
        · have hn₃ : ¬(x = e ∧ y ∈ O) := fun h => he' h.1
          have hn₄ : ¬(x ∈ B ∧ y ∈ A) := fun h => h.1.1.not_ge hx
          have hn₆ : ¬(x ∈ I ∧ y ∈ A) := fun h => h.1.1 hx
          have ha : x ∈ A := ⟨hxb,lt_of_le_of_ne hx he'⟩
          rw [if_neg he', if_neg hn₃, if_neg hn₄]
          unfold lift
          by_cases ht : y = ⊤
          · have hn₅ : ¬(x ∈ A ∧ y ∈ B) := fun h => (lt_top_iff_ne_top.mp h.2.2) ht
            have hn₇ : ¬(x ∈ A ∧ y ∈ I) := fun h => h.2.2 (ht.symm ▸ le_top)
            rw [if_pos ht, if_neg hn₅, if_neg hn₆, if_neg hn₇, if_neg hflip]
          · rw [if_neg ht]
            by_cases hle : e ≤ y
            · rw [if_pos hle, if_pos ⟨ha,⟨lt_of_le_not_ge hle hy,lt_top_iff_ne_top.mpr ht⟩⟩]
            · have hn₅ : ¬(x ∈ A ∧ y ∈ B) := fun h => hle h.2.1.le
              rw [if_neg hle, if_neg hn₅, if_neg hn₆, if_pos ⟨ha,⟨hy,hle⟩⟩]
    · rw [if_neg hx]
      by_cases hy : y ≤ e
      · have hn₁ : ¬(x ∈ J ∧ y ∈ J) := fun h => hx h.1.2
        rw [if_pos hy, if_neg hn₁]
        by_cases he' : y = e
        · rw [if_pos he', if_pos ⟨(hO x).mpr hx,he'⟩]
        · have hn₂ : ¬(x ∈ O ∧ y = e) := fun h => he' h.2
          have hn₃ : ¬(x = e ∧ y ∈ O) := fun h => hx h.1.le
          have hn₅ : ¬(x ∈ A ∧ y ∈ B) := fun h => hx h.1.2.le
          have hn₇ : ¬(x ∈ A ∧ y ∈ I) := fun h => hx h.1.2.le
          have ha : y ∈ A := ⟨hyb,lt_of_le_of_ne hy he'⟩
          rw [if_neg he', if_neg hn₂, if_neg hn₃]
          unfold lift
          by_cases ht : x = ⊤
          · have hn₄ : ¬(x ∈ B ∧ y ∈ A) := fun h => (lt_top_iff_ne_top.mp h.1.2) ht
            have hn₆ : ¬(x ∈ I ∧ y ∈ A) := fun h => h.1.2 (ht.symm ▸ le_top)
            rw [if_pos ht, if_neg hn₄, if_neg hn₅, if_neg hn₆, if_neg hn₇, if_neg hflip]
          · rw [if_neg ht]
            by_cases hle : e ≤ x
            · rw [if_pos hle, if_pos ⟨⟨lt_of_le_not_ge hle hx,lt_top_iff_ne_top.mpr ht⟩,ha⟩]
            · have hn₄ : ¬(x ∈ B ∧ y ∈ A) := fun h => hle h.1.1.le
              rw [if_neg hle, if_neg hn₄, if_neg hn₅, if_pos ⟨⟨hx,hle⟩,ha⟩]
      · have hn₁ : ¬(x ∈ J ∧ y ∈ J) := fun h => hx h.1.2
        have hn₂ : ¬(x ∈ O ∧ y = e) := fun h => hy h.2.le
        have hn₃ : ¬(x = e ∧ y ∈ O) := fun h => hx h.1.le
        have hn₄ : ¬(x ∈ B ∧ y ∈ A) := fun h => hy h.2.2.le
        have hn₅ : ¬(x ∈ A ∧ y ∈ B) := fun h => hx h.1.2.le
        have hn₆ : ¬(x ∈ I ∧ y ∈ A) := fun h => hy h.2.2.le
        have hn₇ : ¬(x ∈ A ∧ y ∈ I) := fun h => hx h.1.2.le
        rw [if_neg hy, if_neg hn₁, if_neg hn₂, if_neg hn₃, if_neg hn₄, if_neg hn₅, if_neg hn₆,
          if_neg hn₇, if_neg hflip]

private theorem outside_agrees {L : Type} [Lattice L] [BoundedOrder L] (e : L) (f g : L → L) :
    Audit.A4907.belowAvoid e f g ↔
      (∀ x ∈ Audit.A4907s17.incomparableWith e, g x ∉ Set.Icc ⊥ e) ∧
      (∀ x ∈ Set.Ioo e ⊤, f x ∉ Set.Icc ⊥ e) :=
  ⟨fun h => ⟨fun x hx j => h.1 x hx j.2, fun x hx j => h.2 x hx j.2⟩,
   fun h => ⟨fun x hx j => h.1 x hx ⟨bot_le,j⟩, fun x hx j => h.2 x hx ⟨bot_le,j⟩⟩⟩

private theorem comparable_agrees {L : Type} [Lattice L] [BoundedOrder L] (e : L) (f g : L → L) :
    (∀ x, ¬ x ≤ e → g x ≤ f x) ↔ (∀ x, x ∉ Set.Icc ⊥ e → g x ≤ f x) :=
  ⟨fun h x hx => h x (fun hx' => hx ⟨bot_le,hx'⟩),
   fun h x hx => h x (fun hx' => hx hx'.2)⟩

private theorem positivity_agrees {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (T : L → L → L) : Audit.A4907.long e T ↔ Audit.A4907s17.positiveInside e T :=
  ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩


set_option maxHeartbeats 100000 in
theorem solution : Audit.A4907.claim_17 ↔ Audit.A4907s17.claim_1 := by
  unfold Audit.A4907.claim_17 Audit.A4907s17.claim_1 Audit.A4907.middle Audit.A4907.floorLaw
  constructor
  · intro first L _ _ e T f g hb ht hn hf hg hc
    have h := first L e ⟨bot_lt_iff_ne_bot.mpr hb,lt_top_iff_ne_top.mpr ht⟩ T
      ((below_agrees e T).mpr hn) f g ((interior_agrees f).mpr hf) ((interior_agrees g).mpr hg)
      ((comparable_agrees e f g).mpr hc)
    rw [operation_agrees e T f g hb, uninorm_agrees, outside_agrees, positivity_agrees] at h
    exact h
  · intro second L _ _ e he T hn f g hf hg hc
    rw [operation_agrees e T f g (bot_lt_iff_ne_bot.mp he.1), uninorm_agrees, outside_agrees,
      positivity_agrees]
    exact second L e T f g (bot_lt_iff_ne_bot.mp he.1) (lt_top_iff_ne_top.mp he.2)
      ((below_agrees e T).mp hn) ((interior_agrees f).mp hf) ((interior_agrees g).mp hg)
      ((comparable_agrees e f g).mp hc)

end Sub.S4907s17
