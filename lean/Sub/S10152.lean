import Audit.A9806
import Audit.A9806s3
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
namespace Sub.S10152

open Audit.A9806 Audit.A9806s3 Set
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


variable {A : Set X}

theorem unitR49 (A : Set X) (x : X) : elementary A x ⊤ = x := by
  simp [elementary]
theorem unitL49 (A : Set X) (x : X) : elementary A ⊤ x = x := by
  simp [elementary]

theorem sym49 (A : Set X) (x y : X) : elementary A x y = elementary A y x := by
  by_cases h : x = y
  · rw [h]
  simp [elementary,h,Ne.symm h,or_comm,inf_comm]

theorem sub49 (A : Set X) (x y : X) : elementary A x y ≤ x := by
  unfold elementary
  split
  · exact inf_le_left
  split
  · exact le_rfl
  · exact bot_le

theorem bot49 (A : Set X) (x : X) : elementary A ⊥ x = ⊥ := le_bot_iff.mp (sub49 A _ _)

theorem active49 (x y : X) (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (hh : elementary A x y ≠ ⊥) : x = y ∧ elementary A x y = x := by
  unfold elementary at *
  rw [ite_eq_right (not_or.mpr ⟨hx,hy⟩)] at hh ⊢
  split at hh
  · rename_i he; exact ⟨he.1,ite_eq_left he⟩
  · contradiction

theorem closed49 (A : Set X) : ClosedOn (core X) (elementary A) := by
  intro x hx y hy
  by_cases ht : x = ⊤
  · rw [ht,unitL49]; exact hy
  by_cases hu : y = ⊤
  · rw [hu,unitR49]; exact hx
  by_cases he : elementary A x y = ⊥
  · exact Or.inl he
  · rwa [(active49 _ _ ht hu he).2]

theorem assoc49 (A : Set X) (x y z : X) :
    elementary A (elementary A x y) z = elementary A x (elementary A y z) := by
  by_cases hx : x = ⊤
  · rw [hx,unitL49,unitL49]
  by_cases hy : y = ⊤
  · rw [hy,unitR49,unitL49]
  by_cases hz : z = ⊤
  · rw [hz,unitR49,unitR49]
  by_cases ha : elementary A x y = ⊥
  · rw [ha,bot49]
    by_cases hb : elementary A y z = ⊥
    · rw [hb,sym49 A x,bot49]
    · rw [(active49 _ _ hy hz hb).2,ha]
  · obtain ⟨he,hv⟩ := active49 _ _ hx hy ha
    subst x
    rw [hv]
    by_cases hb : elementary A y z = ⊥
    · rw [hb,sym49 A y,bot49]
    · rw [(active49 _ _ hy hz hb).2,hv]

theorem norm49 (A : Set X) : NormOn (core X) (elementary A) := by
  refine ⟨closed49 A,fun x _ => unitR49 A x,fun x _ y _ => sym49 A x y,?_,
    fun x _ y _ z _ => assoc49 A x y z⟩
  intro x _ y _ z hz h
  rcases hz with rfl | rfl | ha
  · rw [le_bot_iff.mp h]
  · rw [unitR49]; exact sub49 A x y
  · rcases ha.le_iff.mp h with rfl | rfl
    · rw [sym49 A x,bot49]; exact bot_le
    · exact le_rfl

def support49 (T : Op X) : Set X := {x | IsAtom x ∧ T x x ≠ ⊥}

theorem repr49 {T : Op X} (ht : NormOn (core X) T) (x y : X) (hx : x ∈ core X)
    (hy : y ∈ core X) : T x y = elementary (support49 T) x y := by
  obtain ⟨_,hu,hc,hm,_⟩ := ht
  by_cases hx' : x = ⊤
  · rw [hc x hx y hy,hx',hu y hy,unitL49]
  by_cases hy' : y = ⊤
  · rw [hy',hu x hx,unitR49]
  have ht' : (⊤ : X) ∈ core X := Or.inr (Or.inl rfl)
  have h1 := (hm x hx y hy ⊤ ht' le_top).trans_eq (hu x hx)
  have h2 := (hc x hx y hy).le.trans ((hm y hy x hx ⊤ ht' le_top).trans_eq (hu y hy))
  rw [elementary,ite_eq_right (not_or.mpr ⟨hx',hy'⟩)]
  by_cases h0 : T x y = ⊥
  · rw [h0,ite_eq_right]
    rintro ⟨rfl,_,he⟩
    exact he h0
  have a : IsAtom x := hx.elim (fun hb => (h0 (le_bot_iff.mp (h1.trans_eq hb))).elim)
    (fun ho => ho.resolve_left hx')
  have b : IsAtom y := hy.elim (fun hb => (h0 (le_bot_iff.mp (h2.trans_eq hb))).elim)
    (fun ho => ho.resolve_left hy')
  have htx := (a.le_iff_eq h0).mp h1
  have hty := (b.le_iff_eq h0).mp h2
  have hxy := htx.symm.trans hty
  subst y
  rw [ite_eq_left (show x = x ∧ x ∈ support49 T from ⟨rfl,a,h0⟩)]
  exact htx

theorem topNe49 (h : InsertOrder e v) (hs : Size2 P) : (⊤ : X) ≠ ⊥ := by
  intro he
  obtain ⟨x,hx,_⟩ := hs
  exact hx.not_ge ((h.old_le _ _).mp (le_top.trans (he.le.trans bot_le)))

theorem kappa49 (h : (⊤ : X) ≠ ⊥) (x u : X) : u ∈ kappa x ↔ Kappa x u := by
  constructor
  · rintro ⟨ha,hle⟩
    rcases ha with ha|ht
    · exact ⟨Or.inr (Or.inr ha),ha.1,hle⟩
    · exact ⟨Or.inr (Or.inl ht),ht.symm ▸ h,hle⟩
  · rintro ⟨hb|ht|ha,hn,hl⟩
    · exact (hn hb).elim
    · exact ⟨Or.inr ht,hl⟩
    · exact ⟨Or.inl ha,hl⟩

noncomputable def total49 (A : Set X) (x y : X) :=
  ⨆ u ∈ kappa x, ⨆ t ∈ kappa y, elementary A u t

theorem ext49 (hb : (⊤ : X) ≠ ⊥) (A : Set X) :
    ExtendsBy (elementary A) (total49 A) := by
  intro x y z
  simp only [total49,iSup_le_iff,kappa49 hb]

theorem part49 (A : Set X) (x y u t : X) (hu : u ∈ kappa x) (ht : t ∈ kappa y) :
    elementary A u t ≤ total49 A x y := by
  exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))

theorem totalLeft49 (A : Set X) (x y : X) : total49 A x y ≤ x := by
  simp only [total49,iSup_le_iff]
  exact fun u hu t _ => (sub49 _ _ _).trans hu.2

theorem totalSymm49 (A : Set X) (x y : X) : total49 A x y = total49 A y x := by
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => iSup_le fun t => iSup_le fun ht => ?_
    rw [sym49]
    exact part49 _ _ _ _ _ ht hu
  · refine iSup_le fun u => iSup_le fun hu => iSup_le fun t => iSup_le fun ht => ?_
    rw [sym49]
    exact part49 _ _ _ _ _ ht hu

theorem totalTop49 [Finite P] (h : InsertOrder e v) (A : Set X) (x : X) :
    total49 A x ⊤ = x := by
  apply le_antisymm (totalLeft49 _ _ _)
  refine (joinAtoms47 h x).ge.trans ?_
  apply sSup_le
  intro a ha
  have hu : a ∈ kappa x := ⟨Or.inl ha.1,ha.2⟩
  have ht : (⊤ : X) ∈ kappa (⊤ : X) := ⟨Or.inr rfl,le_rfl⟩
  exact (unitR49 A a).ge.trans (part49 _ _ _ _ _ hu ht)

theorem totalOn49 {T U : Op X} (ht : NormOn (core X) T) (hi : ExtendsBy T U)
    (hb : (⊤ : X) ≠ ⊥) (x y : X) : U x y = total49 (support49 T) x y := by
  have hs := ext49 hb (support49 T)
  apply le_antisymm
  · apply (hi _ _ _).mpr
    intro a ha b hb
    rw [repr49 ht a b ha.1 hb.1]
    exact (hs _ _ _).mp le_rfl a ha b hb
  · apply (hs _ _ _).mpr
    intro a ha b hb
    rw [← repr49 ht a b ha.1 hb.1]
    exact (hi _ _ _).mp le_rfl a ha b hb

theorem stdAllowed49 {T : Op X} (he : extensionOf e w)
    (ht : NormOn (core X) T) (hc : ConditionC e (short47 w) T) :
    allowed e w (support49 T) := by
  refine ⟨fun _ ha => ha.1,?_⟩
  intro p hp hn hw
  let a : Extra P := ⟨p,(need47 _).mp hp⟩
  have hv : w p ∈ core X := Or.inr (Or.inr (atom47 (shortOrder47 he) a))
  rw [← repr49 ht _ _ hv hv] at hw
  obtain ⟨b,hb,hne,hpos⟩ := hc a hn hw
  have hbc : b.val ∈ core X := Or.inr (Or.inr b.property)
  exact ⟨b.val,b.property,hb,hne,by rwa [← repr49 ht _ _ hbc hbc]⟩

theorem stdCondition49 (ha : allowed e w A) : ConditionC e (short47 w) (elementary A) := by
  intro p hp h
  obtain ⟨x,hx,h1,h2,h3⟩ := ha.2 p.val ((need47 _).mpr p.property) hp h
  exact ⟨⟨x,hx⟩,h1,h2,h3⟩

def code49 (e : P → X) (R : Op P) := fun x y => e (R x y)

theorem member49 (he : extensionOf e w) (R : Op P) :
    R ∈ Restricted e (short47 w) ↔ code49 e R ∈ family e w := by
  have hb := topNe49 (shortOrder47 he) he.1
  constructor
  · rintro ⟨T,U,ht,hi,hc,hp⟩
    refine ⟨support49 T,stdAllowed49 he ht hc,?_⟩
    funext x y
    exact (hp x y).symm.trans (totalOn49 ht hi hb _ _)
  · rintro ⟨A,ha,h⟩
    exact ⟨elementary A,total49 A,norm49 A,ext49 hb A,stdCondition49 ha,
      fun x y => (congrFun (congrFun h x) y).symm⟩

theorem realizable49 [Finite P] (he : extensionOf e w) (ha : allowed e w A)
    (x y : P) : total49 A (e x) (e y) ∈ range e := by
  have h := shortOrder47 he
  by_cases hx : e x = ⊤
  · rw [hx,totalSymm49,totalTop49 h]; exact ⟨y,rfl⟩
  by_cases hy : e y = ⊤
  · rw [hy,totalTop49 h]; exact ⟨x,rfl⟩
  rcases h.exhaustive (total49 A (e x) (e y)) with hu | ⟨p,hp⟩
  · exact hu
  let b := short47 w p
  have hb : IsAtom b := atom47 h p
  have hl : b ≤ e x := hp.le.trans (totalLeft49 _ _ _)
  have hr : b ≤ e y := hp.le.trans ((totalSymm49 _ _ _).le.trans (totalLeft49 _ _ _))
  have hpt : p.val ≠ ⊤ := by
    intro htop
    have hpx : p.val ≤ x := (h.small_le p x).mp hl
    rw [htop] at hpx
    exact hx (by rw [top_le_iff.mp hpx]; exact top_le_iff.mp (upper47 h ⊤))
  have nonzero : ∃ u ∈ kappa (e x), ∃ t ∈ kappa (e y), elementary A u t ≠ ⊥ := by
    by_contra h0
    apply hb.1
    apply le_bot_iff.mp
    refine hp.le.trans ?_
    simp only [total49,iSup_le_iff]
    intro u hu t ht
    exact le_of_eq (Classical.byContradiction (fun hne => h0 ⟨u,hu,t,ht,hne⟩))
  obtain ⟨u,hu,t,ht,hne⟩ := nonzero
  have hun : u ≠ ⊤ := fun ht => hx (top_le_iff.mp (ht ▸ hu.2))
  have htn : t ≠ ⊤ := fun hs => hy (top_le_iff.mp (hs ▸ ht.2))
  obtain ⟨rfl,hact⟩ := active49 u t hun htn hne
  have hu' : elementary A u u = b := (hb.le_iff_eq hne).mp ((part49 A _ _ _ _ hu ht).trans hp.ge)
  have heq : u = b := hact.symm.trans hu'
  have hbb : elementary A b b ≠ ⊥ := by rwa [← heq]
  obtain ⟨z,hz,hzp,hzb,hzz⟩ := ha.2 p.val ((need47 _).mpr p.property) hpt hbb
  have hzx : z ∈ kappa (e x) :=
    ⟨Or.inl hz,hzp.trans ((h.old_le _ _).mpr ((h.small_le _ _).mp hl))⟩
  have hzy : z ∈ kappa (e y) :=
    ⟨Or.inl hz,hzp.trans ((h.old_le _ _).mpr ((h.small_le _ _).mp hr))⟩
  have ha' : IsAtom z := hz
  have hh := (ha'.le_iff_eq hzz).mp (sub49 A z z)
  exact (hzb ((hb.le_iff_eq ha'.1).mp
    (hh.ge.trans ((part49 A _ _ _ _ hzx hzy).trans hp.ge)))).elim

theorem onto49 [Finite P] (he : extensionOf e w) {U : P → P → X} (hu : U ∈ family e w) :
    ∃ R ∈ Restricted e (short47 w), code49 e R = U := by
  have hx (x y : P) : ∃ z, e z = U x y := by
    obtain ⟨A,ha,h⟩ := hu
    rw [h]
    exact realizable49 he ha x y
  choose R hR using hx
  have hr : code49 e R = U := funext fun x => funext (hR x)
  exact ⟨R,(member49 he R).mpr (hr.symm ▸ hu),hr⟩

theorem order49 (he : extensionOf e w) (R S : Op P) :
    code49 e R ≤ code49 e S ↔ R ≤ S :=
  ⟨fun h x y => ((shortOrder47 he).old_le _ _).mp (h x y),
   fun h x y => ((shortOrder47 he).old_le _ _).mpr (h x y)⟩

theorem nonempty49 [Finite P] (he : extensionOf e w) : (Restricted e (short47 w)).Nonempty := by
  have ha : allowed e w ∅ := by
    refine ⟨fun _ h => h.elim,?_⟩
    intro p hp hn h
    have hp' := (shortOrder47 he).small_le ⟨p,(need47 _).mp hp⟩
    have hw : w p ≠ ⊤ := by
      intro ht
      have h1 : w p ≤ e p := (hp' p).mpr le_rfl
      exact hn (top_le_iff.mp (((shortOrder47 he).old_le _ _).mp
        (le_top.trans (ht.ge.trans h1))))
    exact (h (by simp [elementary,hw])).elim
  obtain ⟨u,hu,_⟩ := onto49 he (show restricted e ∅ ∈ family e w from ⟨∅,ha,rfl⟩)
  exact ⟨u,hu⟩

theorem supPair49 {Y : Type} [PartialOrder Y] (a b c : Y) :
    IsLUB {a,b} c ↔ a ≤ c ∧ b ≤ c ∧ ∀ u, a ≤ u → b ≤ u → c ≤ u := by
  constructor
  · intro h
    refine ⟨h.1 (by simp),h.1 (by simp),?_⟩
    intro z ha hb
    apply h.2
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl|rfl
    · exact ha
    · exact hb
  · rintro ⟨ha,hb,hc⟩
    constructor
    · intro x hx
      rcases (show x = a ∨ x = b by simpa using hx) with rfl|rfl
      · exact ha
      · exact hb
    · intro z hz
      exact hc z (hz (by simp)) (hz (by simp))

theorem infPair49 {Y : Type} [PartialOrder Y] (a b c : Y) :
    IsGLB {a,b} c ↔ c ≤ a ∧ c ≤ b ∧ ∀ u, u ≤ a → u ≤ b → u ≤ c :=
  supPair49 (Y := Yᵒᵈ) a b c

theorem lattice49 [Finite P] (he : extensionOf e w) :
    HasLatticeOrder (Restricted e (short47 w)) ↔
      ∀ U ∈ family e w, ∀ V ∈ family e w,
        (∃ J, joinOf (family e w) U V J) ∧ (∃ M, meetOf (family e w) U V M) := by
  let S := Restricted e (short47 w)
  have code (R : S) : code49 e R.val ∈ family e w := (member49 he _).mp R.property
  have ord (R T : S) : code49 e R.val ≤ code49 e T.val ↔ R ≤ T := order49 he _ _
  constructor
  · intro h U hu V hv
    obtain ⟨a,ha,rfl⟩ := onto49 he hu
    obtain ⟨b,hb,rfl⟩ := onto49 he hv
    let r : S := ⟨a,ha⟩
    let t : S := ⟨b,hb⟩
    obtain ⟨⟨j,hj⟩,⟨m,hm⟩⟩ := h r t
    obtain ⟨ha',hb',hle⟩ := (supPair49 r t j).mp hj
    obtain ⟨hm1,hm2,hge⟩ := (infPair49 r t m).mp hm
    constructor
    · refine ⟨_,code j,(ord r j).mpr ha',(ord t j).mpr hb',?_⟩
      intro Z hz h1 h2
      obtain ⟨z,hz',rfl⟩ := onto49 he hz
      let u : S := ⟨z,hz'⟩
      exact (ord j u).mpr (hle u ((ord r u).mp h1) ((ord t u).mp h2))
    · refine ⟨_,code m,(ord m r).mpr hm1,(ord m t).mpr hm2,?_⟩
      intro Z hz h1 h2
      obtain ⟨z,hz',rfl⟩ := onto49 he hz
      let u : S := ⟨z,hz'⟩
      exact (ord u m).mpr (hge u ((ord u r).mp h1) ((ord u t).mp h2))
  · intro h r t
    obtain ⟨⟨j,hj,h1,h2,h3⟩,⟨m,hm,g1,g2,g3⟩⟩ := h _ (code r) _ (code t)
    obtain ⟨a,ha,rfl⟩ := onto49 he hj
    obtain ⟨b,hb,rfl⟩ := onto49 he hm
    let u : S := ⟨a,ha⟩
    let v : S := ⟨b,hb⟩
    exact ⟨⟨u,(supPair49 _ _ _).mpr ⟨(ord r u).mp h1,(ord t u).mp h2,
      fun z ha' hb' => (ord u z).mp (h3 _ (code z) ((ord r z).mpr ha') ((ord t z).mpr hb'))⟩⟩,
      ⟨v,(infPair49 _ _ _).mpr ⟨(ord v r).mp g1,(ord v t).mp g2,
      fun z ha' hb' => (ord z v).mp (g3 _ (code z) ((ord z r).mpr ha') ((ord z t).mpr hb'))⟩⟩⟩

theorem norms49 [Finite P] (he : extensionOf e w) :
    (∀ R ∈ Restricted e (short47 w), TriNorm R) ↔
    ∀ U ∈ family e w, ∃ T : Op P, tn T ∧ ∀ x y, U x y = e (T x y) := by
  constructor
  · intro h U hu
    obtain ⟨r,hr,rfl⟩ := onto49 he hu
    exact ⟨r,(tn47 _).mpr (h r hr),fun _ _ => rfl⟩
  · intro h R hr
    obtain ⟨t,ht,heq⟩ := h _ ((member49 he R).mp hr)
    have hrt : R = t := funext fun x => funext fun y => he.2.1 (heq x y)
    exact hrt.symm ▸ (tn47 t).mp ht

theorem solution : Audit.A9806.claim_3 ↔ Audit.A9806s3.claim_1 := by
  constructor
  · intro h K P _ _ _ _ e w he
    obtain ⟨⟨_,hl⟩,hn⟩ := h K P he.1 e _ (shortOrder47 he)
    exact ⟨(lattice49 he).mp hl,(norms49 he).mp hn⟩
  · intro h K P _ _ _ hs e v hv
    let : Finite P := fin47 hv
    have he := longOrder47 hv hs
    obtain ⟨hl,hn⟩ := h K P e _ he
    have heq : short47 (long47 v) = v := by
      funext p
      exact longShort47 v p.val ((need47 _).mpr p.property)
    rw [← heq]
    exact ⟨⟨nonempty49 he,(lattice49 he).mpr hl⟩,(norms49 he).mpr hn⟩

end Sub.S10152
