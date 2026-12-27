import Audit.A9806
import Audit.A9806s2
import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Irreducible
import Mathlib.Order.WellFounded
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10151

open Audit.A9806 Audit.A9806s2 Set
open scoped Classical
variable {P X : Type} [CompleteLattice P] [CompleteLattice X]
variable {e : P → X} {w : P → X} {v : Extra P → X}

theorem irreducible47 (x : P) : ji x ↔ SupIrred x := by
  constructor
  · rintro ⟨h,hu⟩
    refine ⟨fun hm => h (isMin_iff_eq_bot.mp hm),?_⟩
    intro a b he
    exact (hu a b he.symm).imp Eq.symm Eq.symm
  · rintro ⟨h,hu⟩
    exact ⟨fun he => h (isMin_iff_eq_bot.mpr he),fun a b he => (hu he.symm).imp Eq.symm Eq.symm⟩

theorem need47 (x : P) : needs x ↔ SupIrred x ∧ ¬ IsAtom x := and_congr (irreducible47 x) Iff.rfl

theorem tn47 (T : Op P) : tn T ↔ TriNorm T := by
  constructor
  · rintro ⟨h,c,a,t⟩
    exact ⟨t,c,fun x y z hyz => h x y x z le_rfl hyz,fun x y z => (a x y z).symm⟩
  · rintro ⟨t,c,m,a⟩
    refine ⟨?_,c,fun x y z => (a x y z).symm,t⟩
    intro x y z u hx hy
    exact (m x y u hy).trans (by rw [c x u,c z u]; exact m u x z hx)

def short47 (w : P → X) : Extra P → X := fun p => w p.val
theorem shortOrder47 (h : extensionOf e w) : InsertOrder e (short47 w) := by
  obtain ⟨_,hin,hb,_,hl,hw,hd,hall⟩ := h
  constructor
  · intro a b
    rw [← inf_eq_left,← (hl a b).1,hin.eq_iff,inf_eq_left]
  · intro p x
    exact (hw _ ((need47 _).mpr p.property)).2.2.2 x
  · intro x p
    obtain ⟨hne,hat,_⟩ := hw _ ((need47 _).mpr p.property)
    change e x ≤ w p.val ↔ _
    rw [(show IsAtom (w p.val) from hat).le_iff]
    exact ⟨fun h => h.elim (fun he => hin (he.trans hb.symm))
      (fun he => (hne ⟨x,he⟩).elim),fun he => Or.inl (he ▸ hb)⟩
  · intro p q
    have ha : IsAtom (w q.val) := (hw _ ((need47 _).mpr q.property)).2.1
    have hp : needs p.val := (need47 _).mpr p.property
    have hb' := (hw _ hp).2.1.1
    change w p.val ≤ w q.val ↔ _
    rw [ha.le_iff_eq hb']
    exact ⟨fun he => Subtype.ext (hd _ _ hp ((need47 _).mpr q.property) he),
      fun he => congrArg (short47 w) he⟩
  · intro y
    rcases hall y with h|⟨p,hp,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨p,(need47 p).mp hp⟩,rfl⟩

noncomputable def long47 (v : Extra P → X) (p : P) : X := if h : needs p then v ⟨p,(need47 p).mp h⟩ else ⊥
theorem longShort47 (v : Extra P → X) (p : P) (h : needs p) :
    long47 v p = v ⟨p,(need47 p).mp h⟩ := by simp [long47,h]

theorem fin47 [Finite P] (h : InsertOrder e v) : Finite X := by
  apply Finite.of_surjective (Sum.elim e v)
  intro y
  rcases h.exhaustive y with ⟨p,hp⟩|⟨p,hp⟩
  · exact ⟨Sum.inl p,hp⟩
  · exact ⟨Sum.inr p,hp⟩

theorem bottom47 (h : InsertOrder e v) : e ⊥ = ⊥ := by
  apply le_bot_iff.mp
  rcases h.exhaustive ⊥ with ⟨a,hb⟩|⟨p,hb⟩
  · exact ((h.old_le _ _).mpr bot_le).trans_eq hb
  · exact ((h.old_small _ _).mpr rfl).trans_eq hb

theorem upper47 (h : InsertOrder e v) (x : X) : x ≤ e ⊤ := by
  rcases h.exhaustive x with ⟨a,rfl⟩|⟨p,rfl⟩
  · exact (h.old_le _ _).mpr le_top
  · exact (h.small_le _ _).mpr le_top

theorem noOld47 (h : InsertOrder e v) (p : Extra P) : v p ∉ range e := by
  rintro ⟨x,he⟩
  have hx := (h.old_small _ _).mp he.le
  have hp := (h.small_le _ _).mp he.ge
  exact p.property.1.1 (isMin_iff_eq_bot.mpr (le_bot_iff.mp (hp.trans_eq hx)))

theorem atom47 (h : InsertOrder e v) (p : Extra P) : IsAtom (v p) := by
  refine ⟨fun he => noOld47 h p ⟨⊥,(bottom47 h).trans he.symm⟩,?_⟩
  intro y hy
  rcases h.exhaustive y with ⟨x,rfl⟩|⟨q,rfl⟩
  · rw [(h.old_small _ _).mp hy.le,bottom47 h]
  · exact (hy.ne (congrArg v ((h.distinct _ _).mp hy.le))).elim

theorem oldMeet47 (h : InsertOrder e v) (x y : P) :
    e (x ⊓ y) = e x ⊓ e y := by
  apply le_antisymm
  · exact le_inf ((h.old_le _ _).mpr inf_le_left) ((h.old_le _ _).mpr inf_le_right)
  · rcases h.exhaustive (e x ⊓ e y) with ⟨z,hz⟩|⟨p,hp⟩
    · exact hz ▸ (h.old_le z (x ⊓ y)).mpr (le_inf
        ((h.old_le _ _).mp (hz.le.trans inf_le_left)) ((h.old_le _ _).mp (hz.le.trans inf_le_right)))
    · exact hp ▸ (h.small_le p (x ⊓ y)).mpr (le_inf
        ((h.small_le _ _).mp (hp.le.trans inf_le_left)) ((h.small_le _ _).mp (hp.le.trans inf_le_right)))

theorem oldJoin47 (h : InsertOrder e v) (x y : P) :
    e (x ⊔ y) = e x ⊔ e y := by
  apply le_antisymm
  · rcases h.exhaustive (e x ⊔ e y) with ⟨z,hz⟩|⟨p,hp⟩
    · rw [← hz,h.old_le]
      exact sup_le ((h.old_le _ _).mp (le_sup_left.trans hz.ge))
        ((h.old_le _ _).mp (le_sup_right.trans hz.ge))
    · have hx := (h.old_small x p).mp (le_sup_left.trans hp.ge)
      have hy := (h.old_small y p).mp (le_sup_right.trans hp.ge)
      rw [hx,hy,sup_idem,bottom47 h]; exact bot_le
  · exact sup_le ((h.old_le _ _).mpr le_sup_left) ((h.old_le _ _).mpr le_sup_right)

theorem longOrder47 (h : InsertOrder e v) (hs : Size2 P) : extensionOf e (long47 v) := by
  refine ⟨hs,?_,bottom47 h,top_le_iff.mp (upper47 h ⊤),
    fun x y => ⟨oldMeet47 h x y,oldJoin47 h x y⟩,?_,?_,?_⟩
  · intro x y he
    exact le_antisymm ((h.old_le _ _).mp he.le) ((h.old_le _ _).mp he.ge)
  · intro p hp
    rw [longShort47 v p hp]
    let t : Extra P := ⟨p,(need47 _).mp hp⟩
    refine ⟨noOld47 h t,atom47 h t,⟨lt_of_le_of_ne ((h.small_le t _).mpr le_rfl)
      (fun he => noOld47 h t ⟨p,he.symm⟩),?_⟩,fun x => h.small_le t x⟩
    intro z hl hu
    rcases h.exhaustive z with ⟨x,rfl⟩|⟨q,rfl⟩
    · exact hu.not_ge ((h.old_le _ _).mpr ((h.small_le t _).mp hl.le))
    · exact hl.ne (congrArg v ((h.distinct t _).mp hl.le))
  · intro p q hp hq he
    rw [longShort47 v p hp,longShort47 v q hq] at he
    exact congrArg Subtype.val ((h.distinct _ _).mp he.le)
  · intro z
    rcases h.exhaustive z with h|⟨t,rfl⟩
    · exact Or.inl h
    · have ht := (need47 _).mpr t.property
      exact Or.inr ⟨t.val,ht,(longShort47 _ _ ht).symm⟩

theorem oldAtom47 (h : InsertOrder e v) (x : P) (hx : IsAtom x) : IsAtom (e x) := by
  refine ⟨?_,?_⟩
  · intro he
    exact hx.1 (le_bot_iff.mp ((h.old_le _ _).mp (he.le.trans bot_le)))
  · intro z hz
    rcases h.exhaustive z with ⟨y,rfl⟩|⟨p,rfl⟩
    · have ht : y < x := lt_iff_le_not_ge.mpr ⟨(h.old_le _ _).mp hz.le,
        fun h' => hz.not_ge ((h.old_le _ _).mpr h')⟩
      rw [hx.2 y ht,bottom47 h]
    · have hn := (need47 _).mpr p.property
      have he := (hx.le_iff_eq hn.1.1).mp ((h.small_le _ _).mp hz.le)
      exact (p.property.2 (he.symm ▸ hx)).elim

theorem oldAtomsBound47 [Finite P] (h : InsertOrder e v) (x : P) (z : X)
    (hz : ∀ a, IsAtom a → a ≤ e x → a ≤ z) : e x ≤ z := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra hn
    have hx : x ≠ ⊥ := by
      rintro rfl
      rw [bottom47 h] at hn
      exact hn bot_le
    have hsmall (y : P) (hy : y < x) : e y ≤ z :=
      ih y hy (fun a ha hl => hz a ha (hl.trans ((h.old_le _ _).mpr hy.le)))
    have hxj : ji x := by
      refine ⟨hx,?_⟩
      intro a b he
      by_cases hxa : x = a
      · exact Or.inl hxa
      by_cases hxb : x = b
      · exact Or.inr hxb
      have ha := hsmall a (lt_of_le_of_ne (by rw [he]; exact le_sup_left) (Ne.symm hxa))
      have hb := hsmall b (lt_of_le_of_ne (by rw [he]; exact le_sup_right) (Ne.symm hxb))
      exact (hn (by rw [he,oldJoin47 h]; exact sup_le ha hb)).elim
    have hna : ¬ IsAtom x := fun ha => hn (hz _ (oldAtom47 h x ha) le_rfl)
    let p : Extra P := ⟨x,(irreducible47 x).mp hxj,hna⟩
    have hp : v p ≤ z := hz _ (atom47 h p) ((h.small_le p x).mpr le_rfl)
    rcases h.exhaustive z with ⟨y,rfl⟩|⟨q,rfl⟩
    · exact hn ((h.old_le _ _).mpr ((h.small_le p _).mp hp))
    · exact hna ⟨hx,fun y hy => (h.old_small _ _).mp (hsmall y hy)⟩

theorem joinAtoms47 [Finite P] (h : InsertOrder e v) (x : X) :
    sSup {a | IsAtom a ∧ a ≤ x} = x := by
  apply le_antisymm
  · exact sSup_le fun _ ha => ha.2
  · rcases h.exhaustive x with ⟨y,rfl⟩|⟨p,rfl⟩
    · exact oldAtomsBound47 h y _ fun a ha hl => le_sSup (show a ∈ {b | IsAtom b ∧ b ≤ e y} from ⟨ha,hl⟩)
    · exact le_sSup (show v p ∈ {b | IsAtom b ∧ b ≤ v p} from ⟨atom47 h p,le_rfl⟩)

theorem generated47 [Finite P] (h : InsertOrder e v) (U : Op X) (hu : tn U) (hc : semi U) :
    Generated U := by
  have sub (x y : X) : U x y ≤ x := (hu.1 x y x ⊤ le_rfl le_top).trans_eq (hu.2.2.2 x)
  have part (a x z : X) (hb : ∀ u, Kappa x u → U a u ≤ z) : U a x ≤ z := by
    by_cases hx : x = ⊤
    · by_cases hz : x = ⊥
      · exact (hu.2.1 a x).le.trans ((sub x a).trans (hz.le.trans bot_le))
      · exact hb x ⟨Or.inr (Or.inl hx),hz,le_rfl⟩
    let S := {u | IsAtom u ∧ u ≤ x}
    have he : sSup S = x := joinAtoms47 h x
    have hl := hc a S (by rw [he]; exact hx)
    rw [he] at hl
    rw [hl]
    apply sSup_le
    rintro y ⟨u,⟨ha,hle⟩,rfl⟩
    exact hb u ⟨Or.inr (Or.inr ha),ha.1,hle⟩
  refine ⟨U,⟨?_,fun x _ => hu.2.2.2 x,fun x _ y _ => hu.2.1 x y,
    fun x _ y _ z _ h' => hu.1 x y x z le_rfl h',
    fun x _ y _ z _ => (hu.2.2.1 x y z).symm⟩,?_⟩
  · intro x hx y hy
    rcases hx with rfl|rfl|hx
    · exact Or.inl (le_bot_iff.mp (sub _ _))
    · rw [hu.2.1,hu.2.2.2]; exact hy
    · rcases hx.le_iff.mp (sub x y) with h0|he
      · exact Or.inl h0
      · exact Or.inr (Or.inr (he.symm ▸ hx))
  · intro x y z
    constructor
    · exact fun hb u ha v hv => (hu.1 u v x y ha.2.2 hv.2.2).trans hb
    · intro hb
      rw [hu.2.1 x y]
      refine part y x z ?_
      intro u hu'
      rw [hu.2.1 y u]
      exact part u y z (hb u hu')

theorem solution : Audit.A9806.claim_2 ↔ Audit.A9806s2.claim_1 := by
  constructor
  · intro H K P _ _ _ _ e w U T he hu hc hj ht hp
    have hi := shortOrder47 he
    exact H K P he.1 e _ hi ((irreducible47 _).mp hj) U T (generated47 hi U hu hc) ((tn47 U).mp hu) hc hp
      ((tn47 T).mp ht)
  · intro H K P _ _ _ hs e v hi hj U T _ hu hc hp ht
    let : Finite P := fin47 hi
    exact H K P e (long47 v) U T (longOrder47 hi hs) ((tn47 U).mpr hu) hc ((irreducible47 _).mpr hj)
      ((tn47 T).mpr ht) hp

end Sub.S10151
