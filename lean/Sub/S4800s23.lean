import Audit.A4800
import Audit.A4800s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4800s23

open Set
open Audit.A4800 (sideways pass)

theorem nl {P Q : Prop} (h : ¬ P) : ¬ (P ∧ Q) := fun hPQ => h hPQ.1
theorem nr {P Q : Prop} (h : ¬ Q) : ¬ (P ∧ Q) := fun hPQ => h hPQ.2
theorem no {P Q : Prop} (hp : ¬ P) (hq : ¬ Q) : ¬ (P ∨ Q) := fun h => h.elim hp hq

def tnorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) : Prop :=
  (∀ x y, x ≤ e → y ≤ e → T x y ≤ e) ∧
  (∀ x y, x ≤ e → y ≤ e → T x y = T y x) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → z ≤ y → T x z ≤ T x y) ∧
  (∀ x, x ≤ e → T e x = x)

def subconorm {L : Type} [Lattice L] [BoundedOrder L] (R : L → L → L) : Prop :=
  (∀ x y, R x y = R y x) ∧
  (∀ x y z, R (R x y) z = R x (R y z)) ∧
  (∀ x y z, z ≤ y → R x z ≤ R x y) ∧
  (∀ x y, x ⊔ y ≤ R x y)

def uninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, y ≤ z → U x y ≤ U x z) ∧
  (∀ x, U e x = x)

noncomputable def displayed {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T R : L → L → L) (x y : L) : L := by
  letI := Classical.propDecidable
  exact
    if x ≤ e ∧ y ≤ e then T x y
    else if (¬ e ≤ x ∧ ¬ x ≤ e) ∧ ((y < ⊤ ∧ e ≤ y) ∨ y ≤ e) then x
    else if ((x < ⊤ ∧ e ≤ x) ∨ x ≤ e) ∧ (¬ e ≤ y ∧ ¬ y ≤ e) then y
    else if ((¬ e ≤ x ∧ ¬ x ≤ e) ∧ (¬ e ≤ y ∧ ¬ y ≤ e)) ∨ (e < x ∧ e < y) then R x y
    else if ((¬ e ≤ x ∧ ¬ x ≤ e) ∧ y = ⊤) ∨ (x = ⊤ ∧ (¬ e ≤ y ∧ ¬ y ≤ e)) ∨
      (x ≤ e ∧ y = ⊤) ∨ (x = ⊤ ∧ y ≤ e) ∨ (e ≤ x ∧ y = e) ∨ (x = e ∧ e ≤ y)
    then x ⊔ y else x ⊓ y

set_option maxHeartbeats 100000 in
theorem interval_cases {L : Type} [Lattice L] [BoundedOrder L] (e x : L) (he : e < ⊤) :
    (¬ x ≤ e ∧ e ≤ x ∧ ¬ x < e ∧ e < x ∧ x = ⊤ ∧ ¬ x < ⊤ ∧ ¬ x = e ∧ ¬ sideways e x ∧ pass e x) ∨
    (¬ x ≤ e ∧ ¬ e ≤ x ∧ ¬ x < e ∧ ¬ e < x ∧ ¬ x = ⊤ ∧ x < ⊤ ∧ ¬ x = e ∧ sideways e x ∧ pass e x) ∨
    (x ≤ e ∧ ¬ e ≤ x ∧ x < e ∧ ¬ e < x ∧ ¬ x = ⊤ ∧ x < ⊤ ∧ ¬ x = e ∧ ¬ sideways e x ∧ ¬ pass e x) ∨
    (x ≤ e ∧ e ≤ x ∧ ¬ x < e ∧ ¬ e < x ∧ ¬ x = ⊤ ∧ x < ⊤ ∧ x = e ∧ ¬ sideways e x ∧ ¬ pass e x) ∨
    (¬ x ≤ e ∧ e ≤ x ∧ ¬ x < e ∧ e < x ∧ ¬ x = ⊤ ∧ x < ⊤ ∧ ¬ x = e ∧ ¬ sideways e x ∧ ¬ pass e x) := by
  by_cases ht : x = ⊤
  · have hh : e < x := by rw [ht]; exact he
    have hl : ¬ x ≤ e := not_le_of_gt hh
    have hn : ¬ x < ⊤ := by rw [ht]; exact lt_irrefl _
    exact Or.inl ⟨hl,hh.le,fun h => hl h.le,hh,ht,hn,ne_of_gt hh,
      fun h => h.2 hh.le,Or.inr ht⟩
  · have hn : x < ⊤ := lt_of_le_of_ne le_top ht
    by_cases hxe : x = e
    · have hl := le_of_eq hxe
      have hh := le_of_eq hxe.symm
      have hi : ¬ sideways e x := fun h => h.1 hl
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hl,hh,not_lt_of_ge hh,not_lt_of_ge hl,ht,hn,hxe,hi,fun h => h.elim hi ht⟩)))
    · by_cases hl : x ≤ e
      · have hh : x < e := lt_of_le_of_ne hl hxe
        have hi : ¬ sideways e x := fun h => h.1 hl
        exact Or.inr (Or.inr (Or.inl
          ⟨hl,not_le_of_gt hh,hh,not_lt_of_ge hl,ht,hn,hxe,hi,fun h => h.elim hi ht⟩))
      · by_cases hh : e ≤ x
        · have hlt : e < x := lt_of_le_of_ne hh (Ne.symm hxe)
          have hi : ¬ sideways e x := fun h => h.2 hh
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hl,hh,fun h => hl h.le,hlt,ht,hn,hxe,hi,fun h => h.elim hi ht⟩)))
        · have hi : sideways e x := ⟨hl,hh⟩
          exact Or.inr (Or.inl ⟨hl,hh,fun h => hl h.le,fun h => hh h.le,ht,hn,hxe,hi,Or.inl hi⟩)

set_option maxHeartbeats 100000 in
theorem operations_agree {L : Type} [Lattice L] [BoundedOrder L] (e : L) (he : e < ⊤)
    (T R : L → L → L)
    (hTc : ∀ x y, x ≤ e → y ≤ e → T x y = T y x) (hTu : ∀ x, x ≤ e → T e x = x)
    (hRa : ∀ x y, x ≤ R x y) (hRc : ∀ x y, R x y = R y x) :
    Audit.A4800.uR e T R = displayed e T R := by
  classical
  funext x y
  unfold Audit.A4800.uR Audit.A4800.stage Audit.A4800.lowerFirst Audit.A4800.raised
    Audit.A4800.prefer displayed
  have side_eq (z : L) : (¬ e ≤ z ∧ ¬ z ≤ e) = sideways e z :=
    propext and_comm
  rw [side_eq x, side_eq y]
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, Set.mem_Iio, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioi]
  rcases interval_cases e x he with hx | hx | hx | hx | hx <;>
    rcases interval_cases e y he with hy | hy | hy | hy | hy <;>
    obtain ⟨xl,xh,xll,xhh,xt,xnt,xe,xi,xp⟩ := hx <;>
    obtain ⟨yl,yh,yll,yhh,yt,ynt,ye,yi,yp⟩ := hy
  · rw [if_pos xp, if_pos yp, if_neg (nl xl), if_neg (nl xi), if_neg (nl (no (nl xnt) xl)), if_pos (Or.inr ⟨xhh, yhh⟩)]
  · rw [if_pos xp, if_pos yp, if_neg (nl xl), if_neg (nl xi), if_neg (nl (no (nl xnt) xl)), if_neg (no (nl xi) (nr yhh)), if_pos (Or.inr (Or.inl ⟨xt, yi⟩))]
    rw [xt, top_sup_eq]
    exact top_unique (hRa _ _)
  · rw [if_pos xp, if_neg yp, if_neg (nl xl), if_neg (nl xi), if_neg (nl (no (nl xnt) xl)), if_neg (no (nl xi) (nr yhh)), if_pos (Or.inr (Or.inr (Or.inr (Or.inl ⟨xt, yl⟩))))]
    rw [sup_eq_left.mpr (by rw [xt]; exact le_top)]
  · rw [if_pos xp, if_neg yp, if_neg (nl xl), if_neg (nl xi), if_neg (nl (no (nl xnt) xl)), if_neg (no (nl xi) (nr yhh)), if_pos (Or.inr (Or.inr (Or.inr (Or.inl ⟨xt, yl⟩))))]
    rw [sup_eq_left.mpr (by rw [xt]; exact le_top)]
  · rw [if_pos xp, if_neg yp, if_neg (nl xl), if_neg (nl xi), if_neg (nl (no (nl xnt) xl)), if_pos (Or.inr ⟨xhh, yhh⟩)]
    rw [xt]
    exact (top_unique (hRa _ _)).symm
  · rw [if_pos xp, if_pos yp, if_neg (nl xl), if_neg (nr (no (nl ynt) yl)), if_neg (nl (no (nr xh) xl)), if_neg (no (nr yi) (nl xhh)), if_pos (Or.inl ⟨xi, yt⟩)]
    rw [yt, sup_top_eq, hRc _ _]
    exact top_unique (hRa _ _)
  · rw [if_pos xp, if_pos yp, if_neg (nl xl), if_neg (nr (no (nr yh) yl)), if_neg (nl (no (nr xh) xl)), if_pos (Or.inl ⟨xi, yi⟩)]
  · rw [if_pos xp, if_neg yp, if_neg (nl xl), if_pos ⟨xi, (Or.inr yl)⟩]
  · rw [if_pos xp, if_neg yp, if_neg (nl xl), if_pos ⟨xi, (Or.inl ⟨ynt, yh⟩)⟩]
  · rw [if_pos xp, if_neg yp, if_neg (nl xl), if_pos ⟨xi, (Or.inl ⟨ynt, yh⟩)⟩]
  · rw [if_neg xp, if_pos yp, if_neg (nr yl), if_neg (nl xi), if_neg (nr yi), if_neg (no (nl xi) (nl xhh)), if_pos (Or.inr (Or.inr (Or.inl ⟨xl, yt⟩)))]
    rw [sup_eq_right.mpr (by rw [yt]; exact le_top)]
  · rw [if_neg xp, if_pos yp, if_neg (nr yl), if_neg (nl xi), if_pos ⟨(Or.inr xl), yi⟩]
  · rw [if_neg xp, if_neg yp, if_pos xll, if_pos yll, if_pos ⟨xl, yl⟩]
  · rw [if_neg xp, if_neg yp, if_pos xll, if_neg yll, if_pos ⟨xl, yl⟩]
    rw [ye, hTc x e xl le_rfl, hTu x xl]
  · rw [if_neg xp, if_neg yp, if_pos xll, if_neg yll, if_neg (nr yl), if_neg (nl xi), if_neg (nr yi), if_neg (no (nl xi) (nl xhh)), if_neg (no (nl xi) (no (nl xt) (no (nr yt) (no (nl xt) (no (nl xh) (nl xe))))))]
    rw [inf_eq_left.mpr (le_trans xl yh)]
  · rw [if_neg xp, if_pos yp, if_neg (nr yl), if_neg (nl xi), if_neg (nr yi), if_neg (no (nl xi) (nl xhh)), if_pos (Or.inr (Or.inr (Or.inl ⟨xl, yt⟩)))]
    rw [sup_eq_right.mpr (by rw [yt]; exact le_top)]
  · rw [if_neg xp, if_pos yp, if_neg (nr yl), if_neg (nl xi), if_pos ⟨(Or.inl ⟨xnt, xh⟩), yi⟩]
  · rw [if_neg xp, if_neg yp, if_neg xll, if_pos yll, if_pos ⟨xl, yl⟩]
    rw [xe, hTu y yl]
  · rw [if_neg xp, if_neg yp, if_neg xll, if_neg yll, if_neg xhh, if_neg yhh, if_pos ⟨xl, yl⟩]
    rw [xe, ye, hTu e le_rfl]
  · rw [if_neg xp, if_neg yp, if_neg xll, if_neg yll, if_neg xhh, if_pos yhh, if_neg (nr yl), if_neg (nl xi), if_neg (nr yi), if_neg (no (nl xi) (nl xhh)), if_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xe, yh⟩)))))]
    rw [sup_eq_right.mpr (le_trans xl yh)]
  · rw [if_neg xp, if_pos yp, if_neg (nl xl), if_neg (nl xi), if_neg (nr yi), if_pos (Or.inr ⟨xhh, yhh⟩)]
    rw [yt, hRc _ _]
    exact (top_unique (hRa _ _)).symm
  · rw [if_neg xp, if_pos yp, if_neg (nl xl), if_neg (nl xi), if_pos ⟨(Or.inl ⟨xnt, xh⟩), yi⟩]
  · rw [if_neg xp, if_neg yp, if_neg xll, if_pos yll, if_neg (nl xl), if_neg (nl xi), if_neg (nr yi), if_neg (no (nl xi) (nr yhh)), if_neg (no (nl xi) (no (nl xt) (no (nl xl) (no (nl xt) (no (nr ye) (nl xe))))))]
    rw [inf_eq_right.mpr (le_trans yl xh)]
  · rw [if_neg xp, if_neg yp, if_neg xll, if_neg yll, if_pos xhh, if_neg yhh, if_neg (nl xl), if_neg (nl xi), if_neg (nr yi), if_neg (no (nl xi) (nr yhh)), if_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xh, ye⟩)))))]
    rw [sup_eq_left.mpr (le_trans yl xh)]
  · rw [if_neg xp, if_neg yp, if_neg xll, if_neg yll, if_pos xhh, if_pos yhh, if_neg (nl xl), if_neg (nl xi), if_neg (nr yi), if_pos (Or.inr ⟨xhh, yhh⟩)]

set_option maxHeartbeats 100000 in
theorem tnorm_iff {L : Type} [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) :
    Audit.A4800.Neutral (Ici e) e T ↔ tnorm (L:=Lᵒᵈ) e T := by
  unfold tnorm
  constructor
  · intro h
    exact ⟨fun x y hx hy => h.mul x hx y hy, fun x y hx hy => h.comm x hx y hy,
      fun x y z hx hy hz => h.assoc x hx y hy z hz,
      fun x y z hx hy hz hyz => h.inc x hx y hy z hz hyz, h.unit⟩
  · intro ⟨hm,hc,ha,hi,hu⟩
    exact {
      mul := fun x hx y hy => hm x y hx hy
      comm := fun x hx y hy => hc x y hx hy
      assoc := fun x hx y hy z hz => ha x y z hx hy hz
      inc := fun x hx y hy z hz hyz => hi x y z hx hy hz hyz
      mem := le_rfl
      unit := hu }

set_option maxHeartbeats 100000 in
theorem subconorm_iff {L : Type} [Lattice L] [BoundedOrder L] (R : L → L → L) :
    Audit.A4800.Rising univ R ↔ subconorm R := by
  unfold subconorm
  constructor
  · intro h
    refine ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => h.assoc x trivial y trivial z trivial,
      fun x y z => h.inc x trivial z trivial y trivial, ?_⟩
    intro x y
    refine sup_le (h.above x trivial y trivial) ?_
    rw [h.comm x trivial y trivial]
    exact h.above y trivial x trivial
  · intro ⟨hc,ha,hi,hab⟩
    exact {
      mul := fun _ _ _ _ => trivial
      comm := fun x _ y _ => hc x y
      assoc := fun x _ y _ z _ => ha x y z
      inc := fun x _ y _ z _ h => hi x z y h
      above := fun x _ y _ => le_sup_left.trans (hab x y) }

set_option maxHeartbeats 100000 in
theorem uninorm_iff {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) :
    Audit.A4800.Uni e U ↔ uninorm e U := by
  unfold Audit.A4800.Uni uninorm
  constructor
  · intro h
    exact ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => h.assoc x trivial y trivial z trivial,
      fun x y z => h.inc x trivial y trivial z trivial,
      fun x => h.unit x trivial⟩
  · intro ⟨hc,ha,hi,hu⟩
    exact {
      mul := fun _ _ _ _ => trivial
      comm := fun x _ y _ => hc x y
      assoc := fun x _ y _ z _ => ha x y z
      inc := fun x _ y _ z _ h => hi x y z h
      mem := trivial
      unit := fun x _ => hu x }

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4800.claim_23 ↔ Audit.A4800s23.claim_1 := by
  change Audit.A4800.claim_23 ↔
    ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), e ≠ ⊥ → e ≠ ⊤ →
      ∀ (S F : L → L → L), tnorm (L:=Lᵒᵈ) e S → subconorm (L:=Lᵒᵈ) F →
        (∀ x y, (¬ x ≤ e ∧ ¬ e ≤ x) → ⊥ < y → y ≤ e →
          ¬ x ≤ y ∧ ¬ y ≤ x) →
        (uninorm e (displayed (L:=Lᵒᵈ) e S F) ↔ ∀ x y, ⊥ < x → ⊥ < y → ⊥ < F x y)
  unfold Audit.A4800.claim_23 Audit.A4800.middle
  constructor
  · intro h L _ _ e hb ht S F hS hF hs
    have hx := (tnorm_iff e S).mpr hS
    have hy := (subconorm_iff (L:=Lᵒᵈ) F).mpr hF
    have he : ⊥ < e := lt_of_le_of_ne bot_le (Ne.symm hb)
    have sep : Audit.A4800.separated (L:=Lᵒᵈ) e := by
      intro x hi y hle hlt
      have p := hs x y ⟨hi.2,hi.1⟩ hlt hle
      exact ⟨p.2,p.1⟩
    have hp := h L e ⟨he,lt_of_le_of_ne le_top ht⟩ S F hx hy sep
    have eqop := operations_agree (L:=Lᵒᵈ) e he S F (fun x y hx' hy' => hx.comm x hx' y hy')
      hx.unit (fun x y => hy.above x trivial y trivial) (fun x y => hy.comm x trivial y trivial)
    rw [eqop] at hp
    exact (uninorm_iff (L:=L) e (displayed (L:=Lᵒᵈ) e S F)).symm.trans hp
  · intro h L _ _ e he S F hS hF hs
    have hd : Audit.A4800.Rising (X:=Lᵒᵈ) univ F := hF
    have hp := h L e (ne_of_gt he.1) (ne_of_lt he.2) S F
      ((tnorm_iff e S).mp hS) ((subconorm_iff (L:=Lᵒᵈ) F).mp hd)
      (fun x y hi hlt hle =>
        let p := hs x ⟨hi.2,hi.1⟩ y hle hlt
        ⟨p.2,p.1⟩)
    have eqop := operations_agree (L:=Lᵒᵈ) e he.1 S F (fun x y hx hy => hS.comm x hx y hy)
      hS.unit (fun x y => hd.above x trivial y trivial) (fun x y => hd.comm x trivial y trivial)
    rw [eqop]
    exact (uninorm_iff (L:=L) e (displayed (L:=Lᵒᵈ) e S F)).trans hp

end Sub.S4800s23
