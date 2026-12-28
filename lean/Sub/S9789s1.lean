import Mathlib
import Audit.A9789
import Audit.A9789s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9789s1

open Audit.A9789 Audit.A9789s1

abbrev R2 := ℝ → ℝ → ℝ


def inUnit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def isBinaryOp (F : R2) := ∀ x y, inUnit x → inUnit y → inUnit (F x y)
def opMonotone (G : R2) :=
  (∀ x y z, inUnit x → inUnit y → inUnit z → y ≤ z → G x y ≤ G x z) ∧
  (∀ x y z, inUnit x → inUnit y → inUnit z → x ≤ y → G x z ≤ G y z)
def isUninormOp (F : R2) (e : ℝ) := inUnit e ∧ isBinaryOp F ∧
  (∀ x y, inUnit x → inUnit y → F x y = F y x) ∧
  (∀ x y z, inUnit x → inUnit y → inUnit z → F (F x y) z = F x (F y z)) ∧
  opMonotone F ∧ ∀ x, inUnit x → F x e = x
def contOnSquare (F : R2) :=
  ContinuousOn (fun x : ℝ × ℝ => F x.1 x.2) {x | inUnit x.1 ∧ inUnit x.2}
def inZk (k : ℝ) (F : R2) := inUnit k ∧ isBinaryOp F ∧ opMonotone F ∧
  (∀ x, inUnit x → x ≤ k → F 0 x = x) ∧
  (∀ x, inUnit x → k ≤ x → F 1 x = x) ∧
  (∀ x, inUnit x → F k x = k ∧ F x k = k)
def inE (e x y : ℝ) := inUnit x ∧ inUnit y ∧ ¬(x ≤ e ∧ y ≤ e) ∧ ¬(e ≤ x ∧ e ≤ y)
def inUmax (U : R2) (e : ℝ) := isUninormOp U e ∧ 0 < e ∧ e < 1 ∧
  ∀ x y, inE e x y → U x y = max x y
def inWCU (U : R2) (e : ℝ) := isUninormOp U e ∧ 0 < e ∧ e < 1 ∧
  isUninormOp (underlyingT U e) 1 ∧ contOnSquare (underlyingT U e) ∧
  isUninormOp (underlyingS U e) 0 ∧ contOnSquare (underlyingS U e)
def cdr (F U : R2) := ∀ x y z, inUnit x → inUnit y → inUnit z → U x y < 1 →
  F (U x y) z = U (F x z) (F y z)
def isFuzzy (g : ℝ → ℝ) := ∀ x, inUnit x → inUnit (g x)
def fuzzyConvex (g : ℝ → ℝ) := ∀ x y z, inUnit x → inUnit y → inUnit z →
  x ≤ y → y ≤ z → min (g x) (g z) ≤ g y

theorem units (G : R2) (e : ℝ) :
    isUninormOp G e ↔ IsUninormWithNeutral G e := by
  constructor
  · rintro ⟨a,b,c,d,⟨m,n⟩,p⟩
    exact ⟨a.1,a.2, fun x y l r s t => b x y ⟨l,r⟩ ⟨s,t⟩,
      fun x y l r s t => c x y ⟨l,r⟩ ⟨s,t⟩,
      fun x y z l r s t v w => d x y z ⟨l,r⟩ ⟨s,t⟩ ⟨v,w⟩,
      ⟨fun z l r x y s t v w => n x y z ⟨s,t⟩ ⟨v,w⟩ ⟨l,r⟩,
       fun x l r y z s t v w => m x y z ⟨l,r⟩ ⟨s,t⟩ ⟨v,w⟩⟩,
      fun x l r => p x ⟨l,r⟩⟩
  · rintro ⟨a,a',b,c,d,⟨n,m⟩,p⟩
    exact ⟨⟨a,a'⟩, fun x y l r => b x y l.1 l.2 r.1 r.2,
      fun x y l r => c x y l.1 l.2 r.1 r.2,
      fun x y z l r s => d x y z l.1 l.2 r.1 r.2 s.1 s.2,
      ⟨fun x y z l r s => m x l.1 l.2 y z r.1 r.2 s.1 s.2,
       fun x y z l r s => n z s.1 s.2 x y l.1 l.2 r.1 r.2⟩,
      fun x l => p x l.1 l.2⟩

theorem cont_pack (G : R2) : contOnSquare G ↔ ContinuousOnSquare G := by
  have eq : {p : ℝ × ℝ | inUnit p.1 ∧ inUnit p.2} = square := by
    ext x
    exact ⟨fun t => ⟨t.1.1,t.1.2,t.2⟩, fun t => ⟨⟨t.1,t.2.1⟩,t.2.2⟩⟩
  unfold contOnSquare
  rw [eq]
  rfl

theorem pack_wc (U : R2) (e : ℝ) : inWCU U e ↔ InWCU U e := by
  unfold inWCU InWCU
  simp only [units,cont_pack,IsUninormWithNeutral, IsTNorm, IsTConorm,
    le_refl,zero_le_one,true_and]

theorem pack_z (k : ℝ) (F : R2) : inZk k F ↔ InZk F k := by
  constructor
  · rintro ⟨a,b,⟨m,n⟩,c,d,h⟩
    exact ⟨a.1,a.2, fun x y l r s t => b x y ⟨l,r⟩ ⟨s,t⟩,
      ⟨fun z l r x y s t v w => n x y z ⟨s,t⟩ ⟨v,w⟩ ⟨l,r⟩,
       fun x l r y z s t v w => m x y z ⟨l,r⟩ ⟨s,t⟩ ⟨v,w⟩⟩,
      fun x l r => h x ⟨l,r⟩,fun x l r => c x ⟨l,r⟩,fun x l r => d x ⟨l,r⟩⟩
  · rintro ⟨a,a',b,⟨n,m⟩,h,c,d⟩
    exact ⟨⟨a,a'⟩,fun x y l r => b x y l.1 l.2 r.1 r.2,
      ⟨fun x y z l r s => m x l.1 l.2 y z r.1 r.2 s.1 s.2,
       fun x y z l r s => n z s.1 s.2 x y l.1 l.2 r.1 r.2⟩,
      fun x l => c x l.1 l.2,fun x l => d x l.1 l.2,fun x l => h x l.1 l.2⟩

theorem pack_max (U : R2) (e : ℝ) (l : 0 < e) (r : e < 1) :
    inUmax U e ↔ InUMax U e := by
  have ep (x y : ℝ) : inE e x y ↔ InE e x y := by
    unfold inE InE inUnit
    rw [not_or]
    tauto
  unfold inUmax InUMax
  simp only [ep,units,l,r,true_and]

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

theorem neutral_iff (p : Along D G) (e : Pt) : Uni D e ↔ isUninormOp G e := by
  constructor
  · intro h
    refine ⟨e.2, binary p, ?_, ?_, (mono_iff p).mp h.inc, ?_⟩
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
    refine ⟨⟨?_, ?_, (mono_iff p).mpr hm⟩, ?_⟩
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
    refine ⟨k.2, binary p, (mono_iff p).mp h.inc, ?_, ?_, ?_⟩
    · intro x hx he
      exact (p ⊥ ⟨x,hx⟩).trans (congrArg Subtype.val (h.atBot _ he))
    · intro x hx he
      exact (p ⊤ ⟨x,hx⟩).trans (congrArg Subtype.val (h.atTop _ he))
    · intro x hx
      exact ⟨(p k ⟨x,hx⟩).trans (congrArg Subtype.val (h.absorb _)),
        (p ⟨x,hx⟩ k).trans (congrArg Subtype.val (h.absorbRight _))⟩
  · rintro ⟨_,_,hm,hb,ht,hz⟩
    refine ⟨(mono_iff p).mpr hm, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact Subtype.ext ((p ⊥ x).symm.trans (hb _ x.2 hx))
    · intro x hx; exact Subtype.ext ((p ⊤ x).symm.trans (ht _ x.2 hx))
    · intro x; exact Subtype.ext ((p k x).symm.trans (hz _ x.2).1)
    · intro x; exact Subtype.ext ((p x k).symm.trans (hz _ x.2).2)

theorem dist_iff (p : Along D G) (q : Along U W) : Audit.A9789.CDr D U ↔ cdr G W := by
  constructor
  · intro h x y z hx hy hz ht
    let a : Pt := ⟨x,hx⟩
    let b : Pt := ⟨y,hy⟩
    let c : Pt := ⟨z,hz⟩
    have less : U a b < ⊤ := by
      change (U a b : ℝ) < 1
      rw [← q]
      exact ht
    change G (W a b) c = W (G a c) (G b c)
    rw [q a b, p a c, p b c, p, q, h a b c less]
  · intro h x y z ht
    apply Subtype.ext
    rw [← p, ← q, ← q, ← p, ← p]
    refine h x y z x.2 y.2 z.2 ?_
    rw [q]
    exact ht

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
  simpa [ctr,full,contOnSquare] using a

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
  exact q.trans ⟨fun m => ⟨x.2,y.2,m⟩,fun m => m.2.2⟩

theorem mixed_iff (q : Along U W) (hu : Uni U e) (he : inner e) :
    isMax U e ↔ inUmax W e := by
  constructor
  · intro h
    refine ⟨(neutral_iff q e).mp hu,he.1,he.2,?_⟩
    intro a b ab
    let x : Pt := ⟨a,ab.1⟩
    let y : Pt := ⟨b,ab.2.1⟩
    exact (q x y).trans (congrArg Subtype.val (h x y ((side x y e).mpr ab)))
  · intro h x y s
    exact Subtype.ext ((q x y).symm.trans (h.2.2.2 x y ((side x y e).mp s)))

variable {f g h : Fz} {a b c : ℝ → ℝ}
theorem in_range (q : OnI f a) : isFuzzy a := by
  intro x hx
  change inUnit (a (⟨x,hx⟩ : Pt))
  rw [q]
  exact (f _).2

theorem convex_iff (q : OnI h c) : fConvex h ↔ fuzzyConvex c := by
  constructor
  · intro t x y z hx hy hz xy yz
    let u : Pt := ⟨x,hx⟩
    let v : Pt := ⟨y,hy⟩
    let w : Pt := ⟨z,hz⟩
    change min (c u) (c w) ≤ c v
    rw [q u, q v, q w]
    exact t u v w xy yz
  · intro t x y z xy yz
    have r := t x y z x.2 y.2 z.2 xy yz
    rw [q x, q y, q z] at r
    exact r

theorem sup_transport (D : Op) (f g : Fz) (z : Pt) (L : Set ℝ)
    (hle : ∀ r ∈ L, 0 ≤ r ∧ r ≤ (extOp D f g z : ℝ))
    (hmem : ∀ x y : Pt, D x y = z → min (f x : ℝ) (g y : ℝ) ∈ L) :
    sSup L = (extOp D f g z : ℝ) := by
  have hi := Real.sSup_le (fun r hr => (hle r hr).2) (extOp D f g z).2.1
  let w : Pt := ⟨sSup L, Real.sSup_nonneg (fun r hr => (hle r hr).1), hi.trans (extOp D f g z).2.2⟩
  have up : extOp D f g z ≤ w := by
    apply conv_le
    intro x y r
    exact le_csSup ⟨_,fun r hr => (hle r hr).2⟩ (hmem x y r)
  exact le_antisymm hi up

theorem sup_edge (p : Along D G) (r : OnI f a) (s : OnI g b) (z x y : Pt)
    (h : G x y = z) :
    0 ≤ min (a x) (b y) ∧ min (a x) (b y) ≤ (extOp D f g z : ℝ) := by
  rw [p] at h
  rw [r, s]
  refine ⟨le_min (f x).2.1 (g y).2.1, ?_⟩
  have ee : D x y = z := Subtype.ext h
  exact le_conv (f := f) (g := g) (S := (· ⊓ ·)) ee

theorem on_conv (p : Along D G) (r : OnI f a) (s : OnI g b) :
    OnI (extOp D f g) (Audit.A9789s1.conv G a b) := by
  intro z
  unfold Audit.A9789s1.conv
  apply sup_transport
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with h|⟨_,_,x,y,x0,x1,y0,y1,hxy,hv⟩
    · subst v
      exact ⟨le_rfl,(extOp D f g z).2.1⟩
    · rw [hv]
      exact sup_edge p r s z ⟨x,x0,x1⟩ ⟨y,y0,y1⟩ hxy
  · intro x y hxy
    apply Set.mem_insert_of_mem
    exact ⟨le_min (f x).2.1 (g y).2.1, (min_le_left _ _).trans (f x).2.2,
      x,y,x.2.1,x.2.2,y.2.1,y.2.2,(p x y).trans (congrArg Subtype.val hxy),by rw [r, s]⟩

theorem endpoint (p : Along D G) (q : Along U W) (r : OnI f a)
    (s : OnI g b) (t : OnI h c) (z : Pt) :
    extOp U (extOp D f g) h z = extOp U (extOp D f h) (extOp D g h) z ↔
    Audit.A9789s1.conv W (Audit.A9789s1.conv G a b) c z = Audit.A9789s1.conv W (Audit.A9789s1.conv G a c) (Audit.A9789s1.conv G b c) z := by
  rw [on_conv q (on_conv p r s) t z, on_conv q (on_conv p r t) (on_conv p s t) z]
  exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩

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
    · have := (hm.2 _ _ _ il (ok hx) il x0).trans (hm.1 _ _ _ (ok hx) il (ok hy) y0)
      rwa [wl] at this
    · have := (hm.2 _ _ _ (ok hx) ir (ok hy) x1).trans (hm.1 _ _ _ ir (ok hy) ir y1)
      rwa [wr] at this
  · intro x y hx hy
    apply st.injective
    rw [out lr, out lr, hc _ _ (ok hx) (ok hy)]
  · intro x y z hx hy hz
    apply st.injective
    rw [out lr, out lr, out lr, out lr]
    exact ha _ _ _ (ok hx) (ok hy) (ok hz)
  · intro x y z hx hy hz hyz
    apply st.le_iff_le.mp
    rw [out lr,out lr]
    exact hm.1 _ _ _ (ok hx) (ok hy) (ok hz) (st.monotone hyz)
  · intro x y z hx hy hz hxy
    apply st.le_iff_le.mp
    rw [out lr,out lr]
    exact hm.2 _ _ _ (ok hx) (ok hy) (ok hz) (st.monotone hxy)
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
    unfold contOnSquare
    exact ci.comp_continuousOn (h.comp ch.continuousOn
      (fun x hx => ⟨to_span lr hx.1,to_span lr hx.2⟩))
  · intro h
    let f (x : ℝ × ℝ) := (inv l r x.1,inv l r x.2)
    have ch : Continuous f := (ci.comp continuous_fst).prodMk (ci.comp continuous_snd)
    unfold contOnSquare at h
    have maps : Set.MapsTo f {x : ℝ × ℝ | x.1 ∈ Set.Icc l r ∧ x.2 ∈ Set.Icc l r}
        {x : ℝ × ℝ | inUnit x.1 ∧ inUnit x.2} := fun x hx => ⟨to_unit lr hx.1,to_unit lr hx.2⟩
    refine (cf.comp_continuousOn (h.comp ch.continuousOn maps)).congr ?_
    intro x _
    change W x.1 x.2 = lin l r (scaled W l r (inv l r x.1) (inv l r x.2))
    rw [out lr, recover lr, recover lr]

theorem wc_iff (q : Along U W) (hu : Uni U e) (he : inner e) :
    weakC U e ↔ inWCU W e := by
  have le : (0:ℝ) < e := he.1
  have lt : (e:ℝ) < 1 := he.2
  have uw := (neutral_iff q e).mp hu
  have u0 : inUnit 0 := ⟨le_rfl,zero_le_one⟩
  have u1 : inUnit 1 := ⟨zero_le_one,le_rfl⟩
  have ue : inUnit (e:ℝ) := e.2
  have mono := uw.2.2.2.2.1
  have unit := uw.2.2.2.2.2
  have wl : W 0 0 = 0 := by
    have h := mono.1 _ _ _ u0 u0 ue le.le
    rw [unit _ u0] at h
    exact le_antisymm h (uw.2.1 _ _ u0 u0).1
  have wr : W 1 1 = 1 := by
    have h := mono.1 _ _ _ u1 ue u1 lt.le
    rw [unit _ u1] at h
    exact le_antisymm (uw.2.1 _ _ u1 u1).2 h
  have sc : scaled W 0 e = underlyingT W e := by
    funext x y
    simp only [scaled,inv,lin,sub_zero,zero_add,underlyingT]
  have lo := normalized uw le le_rfl lt.le wl (unit _ ue) u1 (by simp [lin])
  have hi := normalized uw lt le.le le_rfl (unit _ ue) wr u0 (by simp [lin])
  rw [sc] at lo
  have nrm := lo
  have cn : isUninormOp (underlyingS W e) 0 := hi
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
  exact ⟨fun t => ⟨uw,le,lt,nrm,ql.mp t.1,cn,qr.mp t.2⟩,
    fun t => ⟨ql.mpr t.2.2.2.2.1,qr.mpr t.2.2.2.2.2.2⟩⟩

theorem solution : Audit.A9789.claim_1 ↔ Audit.A9789s1.claim_1 := by
  constructor
  · intro old k0 e0 G0 W0 c0 zin cont0 side0 wc0 dr0 cc0 a0 b0 a1 b1 z0 lo hi
    have zk := (pack_z _ _).mpr zin
    have con := (cont_pack _).mpr cont0
    have wc := (pack_wc _ _).mpr wc0
    have neutral := wc.1
    have mixed := (pack_max W0 e0 wc.2.1 wc.2.2.1).mpr side0
    have dr : cdr G0 W0 := fun x y z a b c => dr0 x y z a.1 a.2 b.1 b.2 c.1 c.2
    have fc : isFuzzy c0 := fun x hx => cc0.1 _ hx.1 hx.2
    have convex : fuzzyConvex c0 :=
      fun x y z a b c => cc0.2 x y z a.1 a.2 b.1 b.2 c.1 c.2
    have fa : isFuzzy a0 := fun x hx => a1 _ hx.1 hx.2
    have fb : isFuzzy b0 := fun x hx => b1 _ hx.1 hx.2
    have hz : inUnit z0 := ⟨lo,hi⟩
    let k : Pt := ⟨k0,zk.1⟩
    let e : Pt := ⟨e0,neutral.1⟩
    let D : Op := fun x y => ⟨G0 x y,zk.2.1 x y x.2 y.2⟩
    let U : Op := fun x y => ⟨W0 x y,neutral.2.1 x y x.2 y.2⟩
    let f : Fz := fun x => ⟨a0 x, fa x x.2⟩
    let g : Fz := fun x => ⟨b0 x, fb x x.2⟩
    let h : Fz := fun x => ⟨c0 x, fc x x.2⟩
    have p : Along D G0 := fun _ _ => rfl
    have q : Along U W0 := fun _ _ => rfl
    have r : OnI f a0 := fun _ => rfl
    have s : OnI g b0 := fun _ => rfl
    have t : OnI h c0 := fun _ => rfl
    have un := (neutral_iff q e).mpr neutral
    have ie : inner e := ⟨wc.2.1,wc.2.2.1⟩
    have hh := old D k U e ((zed_iff p k).mpr zk) ((continuous_iff p).mpr con)
      un ie ((mixed_iff q un ie).mpr mixed) ((wc_iff q un ie).mpr wc)
      ((dist_iff p q).mpr dr) h ((convex_iff t).mpr convex) f g
    exact (endpoint p q r s t ⟨z0,hz⟩).mp (congrFun hh _)
  · intro new D k U e zk con un ie mixed wc dr h convex f g
    have p := alongE D
    have q := alongE U
    have r := alongF f
    have s := alongF g
    have t := alongF h
    have boundary := (bot_top e).mp ie
    have hh := new k e (extend D) (extend U) (extF h)
      ((pack_z _ _).mp ((zed_iff p k).mp zk))
      ((cont_pack _).mp ((continuous_iff p).mp con))
      ((pack_max _ _ boundary.1 boundary.2).mp ((mixed_iff q un ie).mp mixed))
      ((pack_wc _ _).mp ((wc_iff q un ie).mp wc))
      (fun x y z l r i j u v => (dist_iff p q).mp dr x y z ⟨l,r⟩ ⟨i,j⟩ ⟨u,v⟩)
      ⟨fun x l r => in_range t _ ⟨l,r⟩,
        fun x y z l r i j u v => (convex_iff t).mp convex x y z ⟨l,r⟩ ⟨i,j⟩ ⟨u,v⟩⟩
      (extF f) (extF g) (fun x l v => in_range r _ ⟨l,v⟩) (fun x l r => in_range s _ ⟨l,r⟩)
    funext z
    exact (endpoint p q r s t z).mpr (hh z z.2.1 z.2.2)

end Sub.S9789s1
