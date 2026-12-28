import Mathlib
import Audit.A9789
import Audit.A9789s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9789s3

open Audit.A9789 Audit.A9789s3

abbrev R2 := ℝ → ℝ → ℝ

abbrev inUnit (x : ℝ) := x ∈ Audit.A9789s3.unitInterval
abbrev isBinaryOp := mapsUnitSquareToUnit
abbrev contOnSquare := continuousOnUnitSquare
abbrev isUninormOp := isUninormWithNeutral
def opMonotone (G : R2) :=
  (∀ x y z, inUnit x → inUnit y → inUnit z → y ≤ z → G x y ≤ G x z) ∧
  (∀ x y z, inUnit x → inUnit y → inUnit z → x ≤ y → G x z ≤ G y z)
def inZk (k : ℝ) (F : R2) := inUnit k ∧ isBinaryOp F ∧ nondecreasingEachOnUnit F ∧
  (∀ x, inUnit x → x ≤ k → F 0 x = x) ∧
  (∀ x, inUnit x → k ≤ x → F 1 x = x) ∧
  (∀ x, inUnit x → F k x = k ∧ F x k = k)

def Along (D : Op) (G : R2) := ∀ x y : Pt, G x y = (D x y : ℝ)
def OnI (f : Fz) (g : ℝ → ℝ) := ∀ x : Pt, g x = (f x : ℝ)
noncomputable def cut : ℝ → Pt := Set.projIcc 0 1 zero_le_one
noncomputable def extend (D : Op) : R2 := fun x y => D (cut x) (cut y)
noncomputable def extF (f : Fz) : ℝ → ℝ := fun x => f (cut x)
theorem back (x : Pt) : cut x = x := Set.projIcc_val _ x
theorem alongE (D : Op) : Along D (extend D) := by
  intro x y
  simp only [extend, back]
theorem alongF (f : Fz) : OnI f (extF f) := by
  intro x
  simp only [extF, back]

variable {D U : Op} {G W : R2} {e k : Pt}

theorem binary (p : Along D G) : isBinaryOp G := by
  intro x y hx hy
  let a : Pt := ⟨x,hx⟩
  let b : Pt := ⟨y,hy⟩
  change inUnit (G a b)
  rw [p a b]
  exact (D a b).property

theorem mono_iff (p : Along D G) : inc2 D ↔ opMonotone G := by
  constructor
  · intro h
    constructor
    · intro x y z hx hy hz hyz
      have q : (D ⟨x,hx⟩ ⟨y,hy⟩ : ℝ) ≤ (D ⟨x,hx⟩ ⟨z,hz⟩ : ℝ) := h le_rfl hyz
      rw [← p, ← p] at q
      exact q
    · intro x y z hx hy hz hxy
      have q : (D ⟨x,hx⟩ ⟨z,hz⟩ : ℝ) ≤ (D ⟨y,hy⟩ ⟨z,hz⟩ : ℝ) := h hxy le_rfl
      rw [← p, ← p] at q
      exact q
  · intro h x y z w a b
    have q := le_trans (h.2 x y z x.2 y.2 z.2 a) (h.1 y z w y.2 z.2 w.2 b)
    rw [p x z, p y w] at q
    exact q

theorem mon3 (p : Along D G) : inc2 D ↔ nondecreasingEachOnUnit G := by
  rw [mono_iff p]
  exact and_comm

theorem neutral_iff (p : Along D G) (e : Pt) : Uni D e ↔ isUninormOp G e := by
  constructor
  · intro h
    refine ⟨e.2, binary p, ?_, ?_, (mon3 p).mp h.inc, ?_⟩
    · intro x y hx hy
      exact (p ⟨x,hx⟩ ⟨y,hy⟩).trans ((congrArg Subtype.val (h.comm _ _)).trans
        (p ⟨y,hy⟩ ⟨x,hx⟩).symm)
    · intro x y z hx hy hz
      let a : Pt := ⟨x,hx⟩
      let b : Pt := ⟨y,hy⟩
      let c : Pt := ⟨z,hz⟩
      change G (G a b) c = G a (G b c)
      rw [p a b, p b c, p, p, h.assoc]
    · intro x hx
      exact (p ⟨x,hx⟩ e).trans (congrArg Subtype.val (h.unit _))
  · rintro ⟨_,_,hc,ha,hm,hu⟩
    refine ⟨⟨?_, ?_, (mon3 p).mpr hm⟩, ?_⟩
    · intro x y
      apply Subtype.ext
      rw [← p, ← p]
      exact hc _ _ x.2 y.2
    · intro x y z
      apply Subtype.ext
      rw [← p, ← p, ← p, ← p]
      exact ha _ _ _ x.2 y.2 z.2
    · intro x
      apply Subtype.ext
      rw [← p]
      exact hu _ x.2

theorem zed_iff (p : Along D G) (k : Pt) : Zed D k ↔ inZk k G := by
  constructor
  · intro h
    refine ⟨k.2, binary p, (mon3 p).mp h.inc, ?_, ?_, ?_⟩
    · intro x hx he
      exact (p ⊥ ⟨x,hx⟩).trans (congrArg Subtype.val (h.atBot _ he))
    · intro x hx he
      exact (p ⊤ ⟨x,hx⟩).trans (congrArg Subtype.val (h.atTop _ he))
    · intro x hx
      exact ⟨(p k ⟨x,hx⟩).trans (congrArg Subtype.val (h.absorb _)),
        (p ⟨x,hx⟩ k).trans (congrArg Subtype.val (h.absorbRight _))⟩
  · rintro ⟨_,_,hm,hb,ht,hz⟩
    refine ⟨(mon3 p).mpr hm, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact Subtype.ext ((p ⊥ x).symm.trans (hb _ x.2 hx))
    · intro x hx; exact Subtype.ext ((p ⊤ x).symm.trans (ht _ x.2 hx))
    · intro x; exact Subtype.ext ((p k x).symm.trans (hz _ x.2).1)
    · intro x; exact Subtype.ext ((p x k).symm.trans (hz _ x.2).2)



def full (P : ℝ → Prop) := {x : ℝ × ℝ | inUnit x.1 ∧ inUnit x.2 ∧ P x.1 ∧ P x.2}
def ctr (G : R2) (P : ℝ → Prop) :=
  ContinuousOn (fun x : ℝ × ℝ => G x.1 x.2) (full P)
theorem contCut : Continuous cut := continuous_projIcc
theorem cut_eq (x : ℝ) (hx : inUnit x) : (cut x : ℝ) = x := by
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show x ∈ Set.Icc (0:ℝ) 1 from hx))

theorem restr (p : Along D G) (P : ℝ → Prop) :
    ContinuousOn (fun x : Pt × Pt => D x.1 x.2) {x | P x.1 ∧ P x.2} ↔ ctr G P := by
  constructor
  · intro h
    let r : ℝ × ℝ → Pt × Pt := fun x => (cut x.1, cut x.2)
    have hr : Continuous r := (contCut.comp continuous_fst).prodMk (contCut.comp continuous_snd)
    have map : Set.MapsTo r (full P) {x : Pt × Pt | P x.1 ∧ P x.2} := by
      intro x hx
      change P (cut x.1) ∧ P (cut x.2)
      rw [cut_eq _ hx.1, cut_eq _ hx.2.1]
      exact hx.2.2
    refine (continuous_subtype_val.comp_continuousOn (h.comp hr.continuousOn map)).congr ?_
    intro x hx
    change G x.1 x.2 = (D (cut x.1) (cut x.2) : ℝ)
    rw [← p, cut_eq _ hx.1, cut_eq _ hx.2.1]
  · intro h
    let r : Pt × Pt → ℝ × ℝ := fun x => (x.1, x.2)
    have hr : Continuous r := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    have map : Set.MapsTo r {x : Pt × Pt | P x.1 ∧ P x.2} (full P) :=
      fun x hx => ⟨x.1.2, x.2.2, hx⟩
    unfold ctr at h
    refine (contCut.comp_continuousOn (h.comp hr.continuousOn map)).congr ?_
    intro x _
    change D x.1 x.2 = cut (G x.1 x.2)
    rw [p, back]

theorem continuous_iff (p : Along D G) : cOp D ↔ contOnSquare G := by
  have a := restr p (fun _ => True)
  change Continuous (fun x : Pt × Pt => D x.1 x.2) ↔ _
  simpa [ctr,full,contOnSquare,continuousOnUnitSquare,unitSquare,inUnit] using a

theorem bot_top (e : Pt) : inner e ↔ (0 : ℝ) < e ∧ (e : ℝ) < 1 := Iff.rfl

theorem side (x y e : Pt) : cross e x y ↔ inE e x y := by
  have q : cross e x y ↔ ¬(x ≤ e ∧ y ≤ e) ∧ ¬(e ≤ x ∧ e ≤ y) := by
    unfold cross
    constructor
    · rintro (⟨a,b⟩|⟨a,b⟩) <;> constructor <;> rintro ⟨c,d⟩ <;> order
    · intro a
      rcases lt_trichotomy x e with b|b|b
      · exact Or.inl ⟨b,lt_of_not_ge (fun t => a.1 ⟨b.le,t⟩)⟩
      · subst x
        exact (le_total y e).elim (fun h => (a.1 ⟨le_rfl,h⟩).elim) (fun h => (a.2 ⟨le_rfl,h⟩).elim)
      · exact Or.inr ⟨lt_of_not_ge (fun t => a.2 ⟨b.le,t⟩), b⟩
  exact q.trans ⟨fun m => ⟨x.2,y.2,fun h => m.1 ⟨h.1.2,h.2.2⟩,fun h => m.2 ⟨h.1.1,h.2.1⟩⟩,
    fun h => ⟨fun m => h.2.2.1 ⟨⟨x.2.1,m.1⟩,y.2.1,m.2⟩,
      fun m => h.2.2.2 ⟨⟨m.1,x.2.2⟩,m.2,y.2.2⟩⟩⟩

theorem mixed_iff (q : Along U W) (hu : Uni U e) :
    isMax U e ↔ isUmax W e := by
  constructor
  · intro h
    refine ⟨(neutral_iff q e).mp hu,?_⟩
    intro a b ab
    let x : Pt := ⟨a,ab.1⟩
    let y : Pt := ⟨b,ab.2.1⟩
    exact (q x y).trans (congrArg Subtype.val (h x y ((side x y e).mpr ab)))
  · intro h x y s
    exact Subtype.ext ((q x y).symm.trans (h.2 x y ((side x y e).mp s)))
theorem zk3 (p : Along D G) (k : Pt) : Zed D k ∧ cOp D ↔ isContinuousZk G k := by
  rw [zed_iff p]
  constructor
  · rintro ⟨⟨a,b,c,d,e,f⟩,g⟩
    exact ⟨⟨a,b,c,fun x t => d x ⟨t.1,t.2.trans a.2⟩ t.2,
      fun x t => e x ⟨a.1.trans t.1,t.2⟩ t.1,f⟩, (continuous_iff p).mp g⟩
  · rintro ⟨⟨a,b,c,d,e,f⟩,g⟩
    exact ⟨⟨a,b,c,fun x t h => d x ⟨t.1,h⟩,fun x t h => e x ⟨h,t.2⟩,f⟩,
      (continuous_iff p).mpr g⟩

theorem cd3 (p : Along D G) (q : Along U W) : CDl D U ↔ isCDl G W := by
  constructor
  · intro h x y z hx hy hz ht
    let a : Pt := ⟨x,hx⟩
    let b : Pt := ⟨y,hy⟩
    let c : Pt := ⟨z,hz⟩
    have less : U b c < ⊤ := by
      change (U b c : ℝ) < 1
      rw [← q]
      exact ht
    change G a (W b c) = W (G a b) (G a c)
    rw [q b c, p a b, p a c, p, q, h a b c less]
  · intro h x y z ht
    apply Subtype.ext
    rw [← p, ← q, ← q, ← p, ← p]
    refine h x y z x.2 y.2 z.2 ?_
    rw [q]
    exact ht

noncomputable def lin (l r x : ℝ) := l + (r-l)*x
noncomputable def inv (l r x : ℝ) := (x-l)/(r-l)
noncomputable def scaled (W : R2) (l r : ℝ) : R2 :=
  fun x y => inv l r (W (lin l r x) (lin l r y))

variable {l r : ℝ}

theorem to_span (lr : l < r) {x : ℝ} (hx : inUnit x) : lin l r x ∈ Set.Icc l r := by
  have d := sub_pos.mpr lr
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg d.le hx.1)
  · have := mul_le_mul_of_nonneg_left hx.2 d.le
    unfold lin
    linarith

theorem to_unit (lr : l < r) {x : ℝ} (hx : x ∈ Set.Icc l r) : inUnit (inv l r x) := by
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr lr.le),
    (div_le_one (sub_pos.mpr lr)).mpr (sub_le_sub_right hx.2 l)⟩

theorem recover (lr : l < r) (x : ℝ) : lin l r (inv l r x) = x := by
  unfold lin inv
  rw [mul_div_cancel₀ _ (sub_pos.mpr lr).ne']
  ring

theorem lin_strict (lr : l < r) : StrictMono (lin l r) := by
  intro x y h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr lr)) _

theorem out (lr : l < r) (W : R2) (x y : ℝ) :
    lin l r (scaled W l r x y) = W (lin l r x) (lin l r y) := recover lr _

theorem normalized {o a : ℝ} (uw : isUninormOp W o)
    (lr : l < r) (lo : 0 ≤ l) (hi : r ≤ 1)
    (wl : W l l = l) (wr : W r r = r) (ua : inUnit a) (unit : lin l r a = o) :
    isUninormOp (scaled W l r) a := by
  have within {x : ℝ} (hx : x ∈ Set.Icc l r) : inUnit x :=
    ⟨lo.trans hx.1,hx.2.trans hi⟩
  have il : inUnit l := ⟨lo,lr.le.trans hi⟩
  have ir : inUnit r := ⟨lo.trans lr.le,hi⟩
  have ok {x : ℝ} (h : inUnit x) := within (to_span lr h)
  have st := lin_strict lr
  obtain ⟨_,_,hc,ha,hm,hu⟩ := uw
  refine ⟨ua, ?_, ?_, ?_, ⟨?_,?_⟩, ?_⟩
  · intro x y hx hy
    apply to_unit lr
    obtain ⟨x0,x1⟩ := to_span lr hx
    obtain ⟨y0,y1⟩ := to_span lr hy
    constructor
    · have := (hm.1 _ _ _ il (ok hx) il x0).trans (hm.2 _ _ _ (ok hx) il (ok hy) y0)
      rwa [wl] at this
    · have := (hm.1 _ _ _ (ok hx) ir (ok hy) x1).trans (hm.2 _ _ _ ir (ok hy) ir y1)
      rwa [wr] at this
  · intro x y hx hy
    apply st.injective
    rw [out lr, out lr, hc _ _ (ok hx) (ok hy)]
  · intro x y z hx hy hz
    apply st.injective
    rw [out lr, out lr, out lr, out lr]
    exact ha _ _ _ (ok hx) (ok hy) (ok hz)
  · intro x y z hx hy hz hxy
    apply st.le_iff_le.mp
    rw [out lr,out lr]
    exact hm.1 _ _ _ (ok hx) (ok hy) (ok hz) (st.monotone hxy)
  · intro x y z hx hy hz hyz
    apply st.le_iff_le.mp
    rw [out lr,out lr]
    exact hm.2 _ _ _ (ok hx) (ok hy) (ok hz) (st.monotone hyz)
  · intro x hx
    apply st.injective
    rw [out lr, unit, hu _ (ok hx)]

theorem rescaled (lr : l < r) (W : R2) :
    ContinuousOn (fun x : ℝ × ℝ => W x.1 x.2) {x | x.1 ∈ Set.Icc l r ∧ x.2 ∈ Set.Icc l r} ↔
    contOnSquare (scaled W l r) := by
  have cf : Continuous (lin l r) := by unfold lin; fun_prop
  have ci : Continuous (inv l r) := by unfold inv; fun_prop
  constructor
  · intro h
    let f (x : ℝ × ℝ) := (lin l r x.1,lin l r x.2)
    have ch : Continuous f := (cf.comp continuous_fst).prodMk (cf.comp continuous_snd)
    unfold contOnSquare continuousOnUnitSquare
    exact ci.comp_continuousOn (h.comp ch.continuousOn
      (fun x hx => ⟨to_span lr hx.1,to_span lr hx.2⟩))
  · intro h
    let f (x : ℝ × ℝ) := (inv l r x.1,inv l r x.2)
    have ch : Continuous f := (ci.comp continuous_fst).prodMk (ci.comp continuous_snd)
    unfold contOnSquare continuousOnUnitSquare at h
    have maps : Set.MapsTo f {x : ℝ × ℝ | x.1 ∈ Set.Icc l r ∧ x.2 ∈ Set.Icc l r}
        {x : ℝ × ℝ | inUnit x.1 ∧ inUnit x.2} := fun x hx => ⟨to_unit lr hx.1,to_unit lr hx.2⟩
    refine (cf.comp_continuousOn (h.comp ch.continuousOn maps)).congr ?_
    intro x _
    change W x.1 x.2 = lin l r (scaled W l r (inv l r x.1) (inv l r x.2))
    rw [out lr, recover lr, recover lr]

theorem wc_iff (q : Along U W) (hu : Uni U e) (he : inner e) :
    weakC U e ↔ isWCU W e := by
  have le : (0:ℝ) < e := he.1
  have lt : (e:ℝ) < 1 := he.2
  have uw := (neutral_iff q e).mp hu
  have u0 : inUnit 0 := ⟨le_rfl,zero_le_one⟩
  have u1 : inUnit 1 := ⟨zero_le_one,le_rfl⟩
  have ue : inUnit (e:ℝ) := e.2
  have mono := uw.2.2.2.2.1
  have unit := uw.2.2.2.2.2
  have wl : W 0 0 = 0 := by
    have h := mono.2 _ _ _ u0 u0 ue le.le
    rw [unit _ u0] at h
    exact le_antisymm h (uw.2.1 _ _ u0 u0).1
  have wr : W 1 1 = 1 := by
    have h := mono.2 _ _ _ u1 ue u1 lt.le
    rw [unit _ u1] at h
    exact le_antisymm (uw.2.1 _ _ u1 u1).2 h
  have sc : scaled W 0 e = underlyingTN W e := by
    funext x y
    simp only [scaled,inv,lin,sub_zero,zero_add,underlyingTN]
  have lo := normalized uw le le_rfl lt.le wl (unit _ ue) u1 (by simp [lin])
  have hi := normalized uw lt le.le le_rfl (unit _ ue) wr u0 (by simp [lin])
  rw [sc] at lo
  have nrm : isTNorm (underlyingTN W e) := lo.2
  have cn : isTConorm (underlyingTC W e) := hi.2
  have left : full (fun t => t ≤ (e:ℝ)) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (e:ℝ) ∧ p.2 ∈ Set.Icc 0 (e:ℝ)} := by
    ext p
    exact ⟨fun t => ⟨⟨t.1.1,t.2.2.1⟩, t.2.1.1,t.2.2.2⟩,
      fun t => ⟨⟨t.1.1,t.1.2.trans lt.le⟩,⟨t.2.1,t.2.2.trans lt.le⟩,t.1.2,t.2.2⟩⟩
  have right : full (fun t => (e:ℝ) ≤ t) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (e:ℝ) 1 ∧ p.2 ∈ Set.Icc (e:ℝ) 1} := by
    ext p
    exact ⟨fun t => ⟨⟨t.2.2.1,t.1.2⟩, t.2.2.2,t.2.1.2⟩,
      fun t => ⟨⟨le.le.trans t.1.1,t.1.2⟩,⟨le.le.trans t.2.1,t.2.2⟩,t.1.1,t.2.1⟩⟩
  have ql := restr q (fun t => t ≤ (e : ℝ))
  have qr := restr q (fun t => (e : ℝ) ≤ t)
  unfold ctr at ql qr
  rw [left, rescaled le, sc] at ql
  rw [right, rescaled lt] at qr
  exact ⟨fun t => ⟨uw,⟨le,lt⟩,nrm,cn,ql.mp t.1,qr.mp t.2⟩,
    fun t => ⟨ql.mpr t.2.2.2.2.1,qr.mpr t.2.2.2.2.2⟩⟩

theorem upper_iff (q : Along U W) (e : Pt) :
    U = upper e ↔ equalsOverlineU W e := by
  constructor
  · intro h x y hx hy
    let a : Pt := ⟨x,hx⟩
    let b : Pt := ⟨y,hy⟩
    constructor
    · intro t
      have h₁ : a ≤ e ∧ b ≤ e := ⟨t.1.2,t.2.2⟩
      have h₂ : U a b = a ⊓ b := by rw [h,upper,maxSide, if_pos h₁]
      exact (q a b).trans (congrArg Subtype.val h₂)
    · intro t
      have h₁ : ¬(a ≤ e ∧ b ≤ e) := fun m => t ⟨⟨hx.1,m.1⟩,hy.1,m.2⟩
      have h₂ : U a b = a ⊔ b := by rw [h,upper,maxSide, if_neg h₁]
      exact (q a b).trans (congrArg Subtype.val h₂)
  · intro h
    funext x y
    apply Subtype.ext
    rw [← q,upper,maxSide]
    split
    · next t => exact (h x y x.2 y.2).1 ⟨⟨x.2.1,t.1⟩,y.2.1,t.2⟩
    · next t => exact (h x y x.2 y.2).2 (fun m => t ⟨m.1.2,m.2.2⟩)

theorem regular_all (zd : Zed D k) (ct : cOp D) (a b c d : Pt) :
    regularOn D a b c d :=
  ⟨ct.continuousOn, fun _ _ _ _ _ _ _ _ h t => zd.inc h t⟩

theorem rinc (z : isContinuousZk G k) (a b c d : Pt) :
    continuousIncreasingOnRect G a b c d := by
  have within {a b : Pt} {x : ℝ} (h : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
      inUnit x := ⟨a.2.1.trans h.1,h.2.trans b.2.2⟩
  have m := z.1.2.2.1
  refine ⟨ContinuousOn.mono z.2 (fun x t => ⟨within t.1,within t.2⟩), ?_, ?_⟩
  · exact fun _ _ _ hx hy hz => m.1 _ _ _ (within hx) (within hy) (within hz)
  · exact fun _ _ _ hx hy hz => m.2 _ _ _ (within hx) (within hy) (within hz)

theorem between_k (zd : Zed D k) {x y : Pt}
    (h : (x ≤ k ∧ k ≤ y) ∨ (y ≤ k ∧ k ≤ x)) : D x y = k := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact le_antisymm ((zd.inc a le_rfl).trans (zd.absorb _).le)
      ((zd.absorbRight _).ge.trans (zd.inc le_rfl b))
  · exact le_antisymm ((zd.inc le_rfl a).trans (zd.absorbRight _).le)
      ((zd.absorb _).ge.trans (zd.inc b le_rfl))

theorem cases_forward (p : Along D G) (q : Along U W) (zd : Zed D k) (ct : cOp D)
    (h : U = upper e ∧ pattern43 D e k) : caseI G W k e := by
  have rin := rinc ((zk3 p k).mp ⟨zd,ct⟩)
  obtain ⟨hU,ha,_,_,hd,hm,hb,_⟩ := h
  refine ⟨G,G,G,G,?_,(upper_iff q e).mp hU⟩
  refine ⟨rin ⊥ e ⊥ e,rin e k e k,rin ⊥ e e k,rin k ⊤ k ⊤,?_,?_,?_,?_,?_⟩
  · intro x hx
    let a : Pt := ⟨x,hx.1,hx.2.trans e.2.2⟩
    have b := ha.2.2 a ⟨bot_le,hx.2⟩
    exact ⟨(p ⊥ a).trans (congrArg Subtype.val b.1),(p a ⊥).trans (congrArg Subtype.val b.2)⟩
  · intro x hx
    let a : Pt := ⟨x,e.2.1.trans hx.1,hx.2.trans k.2.2⟩
    exact (p ⊥ a).trans (congrArg Subtype.val (hd a hx).1)
  · intro x hx
    let a : Pt := ⟨x,k.2.1.trans hx.1,hx.2⟩
    have b := hb.2.2 a ⟨hx.1,le_top⟩
    exact ⟨(p ⊤ a).trans (congrArg Subtype.val b.1),(p a ⊤).trans (congrArg Subtype.val b.2)⟩
  · intro x hx
    let a : Pt := ⟨x,e.2.1.trans hx.1,hx.2.trans k.2.2⟩
    exact (p a e).trans (congrArg Subtype.val (hd a hx).2)
  · intro x y hx hy
    let a : Pt := ⟨x,hx⟩
    let b : Pt := ⟨y,hy⟩
    refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,?_⟩
    · intro t
      exact (p a b).trans (congrArg Subtype.val (hm a b t.1 t.2.2))
    · intro t₁ t₂ t₃ t₄ t₅
      have crossk : (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a) := by
        rcases le_total a k with xk|kx
        · rcases le_total k b with ky|yk
          · exact Or.inl ⟨xk,ky⟩
          rcases le_total a e with xe|ex <;> rcases le_total b e with ye|ey
          · exact (t₁ ⟨⟨hx.1,xe⟩,hy.1,ye⟩).elim
          · exact (t₃ ⟨⟨hx.1,xe⟩,ey,yk⟩).elim
          · exact (t₄ ⟨⟨ex,xk⟩,hy.1,ye⟩).elim
          · exact (t₂ ⟨⟨ex,xk⟩,ey,yk⟩).elim
        · rcases le_total b k with yk|ky
          · exact Or.inr ⟨yk,kx⟩
          · exact (t₅ ⟨⟨kx,hx.2⟩,ky,hy.2⟩).elim
      exact (p a b).trans (congrArg Subtype.val (between_k zd crossk))

theorem cases_back (p : Along D G) (q : Along U W) (zd : Zed D k) (ct : cOp D)
    (ek : e < k) (h : caseI G W k e) : U = upper e ∧ pattern43 D e k := by
  obtain ⟨A1,A2,A3,B,⟨_,_,_,_,lo,middle,hi,right,piece⟩,up⟩ := h
  have pp (x y : Pt) := piece x y x.2 y.2
  have ne (x : Pt) (hx : x ∈ Set.Icc e k) : D x e = x := by
    apply Subtype.ext
    rw [← p]
    exact ((pp x e).2.1 ⟨hx,le_rfl,ek.le⟩).trans (right x hx)
  have ee := ne e ⟨le_rfl,ek.le⟩
  have kk := zd.absorb k
  refine ⟨(upper_iff q e).mpr up, ⟨regular_all zd ct _ _ _ _,?_,?_⟩,
    regular_all zd ct _ _ _ _, regular_all zd ct _ _ _ _, ?_, ?_,
    ⟨regular_all zd ct _ _ _ _,?_,?_⟩,?_⟩
  · intro x y hx hy
    exact ⟨bot_le,(zd.inc hx.2 hy.2).trans ee.le⟩
  · intro x hx
    have hh := lo x hx
    have eq := (pp x ⊥).1 ⟨hx,le_rfl,e.2.1⟩
    exact ⟨zd.atBot x (hx.2.trans ek.le),Subtype.ext ((p x ⊥).symm.trans (eq.trans hh.2))⟩
  · intro x hx
    exact ⟨zd.atBot x hx.2,ne x hx⟩
  · intro x y hx hy
    have eq := (pp x y).2.2.2.1 ⟨hx,y.2.1,hy⟩
    exact Subtype.ext ((p x y).symm.trans eq)
  · intro x y hx hy
    exact ⟨kk.ge.trans (zd.inc hx.1 hy.1),le_top⟩
  · intro x hx
    have hh := hi x hx
    have eq := (pp x ⊤).2.2.2.2.1 ⟨hx,k.2.2,le_rfl⟩
    exact ⟨zd.atTop x hx.1,Subtype.ext ((p x ⊤).symm.trans (eq.trans hh.2))⟩
  · intro x y hxy
    apply between_k zd
    rcases hxy with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨a.le,b.le⟩
    · exact Or.inr ⟨a.le,b.le⟩

theorem prod_bad (e : Pt) (he : inner e) (lt : e < k) (G W : R2) :
    ¬ caseII G W k e := by
  rintro ⟨a,S,A1,A2,A3,B,⟨ka,ax⟩,_,_,_,cl,eq⟩
  have ha : a ∈ Set.Icc a 1 := ⟨le_rfl, ax.le⟩
  have h := (cl a a ha ha).1
  rw [eq a a ha ha,TP] at h
  have hk : (0:ℝ) < k := he.1.trans lt
  have t := mul_lt_mul_of_pos_left ax (hk.trans_le ka)
  rw [mul_one] at t
  exact t.not_ge h

theorem max_cases_iff (p : Along D G) (q : Along U W) (zd : Zed D k) (ct : cOp D)
    (he : inner e) :
    maxCases D U k e ↔ (e:ℝ) < k ∧ exactlyOne (caseI G W k e) (caseII G W k e) := by
  have no2 (hk : e < k) : ¬ (∃ a S T, k ≤ a ∧ a < ⊤ ∧ U = formula37 e a S ∧
      jointGenerator S T ∧ pattern43 D e k ∧ rawTop D a) := by
    rintro ⟨a,S,T,ka,ax,_,_,_,cl⟩
    obtain ⟨la,eq⟩ := cl a a le_rfl le_rfl
    have h := la.1.trans eq.le
    have pos : (0:ℝ) < a := (he.1.trans hk).trans_le ka
    have t := mul_lt_mul_of_pos_left (show (a:ℝ) < 1 from ax) pos
    rw [mul_one] at t
    exact t.not_ge h
  constructor
  · rintro ⟨hk,⟨h,_⟩|⟨wrong,_⟩⟩
    · exact ⟨hk, Or.inl ⟨cases_forward p q zd ct h, prod_bad e he hk G W⟩⟩
    · exact (no2 hk wrong).elim
  · rintro ⟨hk,⟨h,_⟩|⟨wrong,_⟩⟩
    · exact ⟨hk, Or.inl ⟨cases_back p q zd ct hk h,no2 hk⟩⟩
    · exact (prod_bad e he hk G W wrong).elim

theorem align3 (p : Along D G) (q : Along U W) (zd : Zed D k) (ct : cOp D)
    (he : inner e) :
    (CDl D U ↔ maxCases D U k e) ↔
    (isCDl G W ↔ (e:ℝ) < k ∧ exactlyOne (caseI G W k e) (caseII G W k e)) := by
  rw [cd3 p q,max_cases_iff p q zd ct he]

theorem solution : Audit.A9789.claim_3 ↔ Audit.A9789s3.claim_1 := by
  constructor
  · intro old G0 W0 k0 e0 zk mx wc
    let k : Pt := ⟨k0,zk.1.1⟩
    let e : Pt := ⟨e0,mx.1.1⟩
    let D : Op := fun x y => ⟨G0 x y,zk.1.2.1 x y x.2 y.2⟩
    let U : Op := fun x y => ⟨W0 x y,mx.1.2.1 x y x.2 y.2⟩
    have p : Along D G0 := fun _ _ => rfl
    have q : Along U W0 := fun _ _ => rfl
    have zd := (zk3 p k).mpr zk
    have u := (neutral_iff q e).mpr mx.1
    have i : inner e := wc.2.1
    exact (align3 p q zd.1 zd.2 i).mp (old D k U e zd.1 zd.2 u i
      ((mixed_iff q u).mpr mx) ((wc_iff q u i).mpr wc))
  · intro new D k U e zd ct u i mx wc
    have p := alongE D
    have q := alongE U
    exact (align3 p q zd ct i).mpr (new (extend D) (extend U) k e
      ((zk3 p k).mp ⟨zd,ct⟩) ((mixed_iff q u).mp mx) ((wc_iff q u i).mp wc))

end Sub.S9789s3
