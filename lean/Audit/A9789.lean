import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9789

open Set Filter Topology
open scoped Classical

abbrev Pt := unitInterval

abbrev Fz := Pt → Pt

abbrev BOp (A : Type) := A → A → A

abbrev Op := BOp Pt

variable {f g h : Fz} {a b c d x y z w k e t : Pt} {D S F U T A B : Op}

def fConvex (f : Fz) := ∀ x y z, x ≤ y → y ≤ z → f x ⊓ f z ≤ f y

noncomputable def conv (D S : BOp Pt) (f g : Fz) (x : Pt) : Pt :=
  ⨆ y, ⨆ z, ⨆ _ : D y z = x, S (f y) (g z)

theorem le_conv {D S : BOp Pt} (u : D y z = x) :
    S (f y) (g z) ≤ conv D S f g x :=
  le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le u le_rfl))

theorem conv_le {D S : BOp Pt} (h : ∀ y z, D y z = x → S (f y) (g z) ≤ a) :
    conv D S f g x ≤ a :=
  iSup_le fun y => iSup_le fun z => iSup_le (h y z)

def cOp (D : BOp Pt) := Continuous (fun w : Pt × Pt => D w.1 w.2)

noncomputable def extOp (D : BOp Pt) := conv D (· ⊓ ·)

def inc2 (D : BOp Pt) := ∀ {x y z w : Pt}, x ≤ y → z ≤ w → D x z ≤ D y w

noncomputable def half : Pt := ⟨1/2,by constructor <;> norm_num⟩

theorem half_pos : (⊥ : Pt) < half := by
  change (0 : ℝ) < 1/2
  norm_num

theorem half_lt : half < (⊤ : Pt) := by
  change (1/2 : ℝ) < 1
  norm_num

theorem unit_mul_mono (i : a ≤ b) (j : c ≤ d) : a * c ≤ b * d := by
  change (a : ℝ) * c ≤ (b : ℝ) * d
  exact mul_le_mul i j c.2.1 b.2.1

noncomputable def times : BOp Pt := (· * ·)

theorem times_cont : cOp times := by
  have u : Continuous (fun w : Pt × Pt => (w.1 : ℝ) * (w.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  exact u.subtype_mk (fun w => (times w.1 w.2).2)

def inner (a : Pt) := ⊥ < a ∧ a < ⊤

def cross (e x y : Pt) := (x < e ∧ e < y) ∨ (y < e ∧ e < x)

def idemp (U : Op) := ∀ x, U x x = x

structure IncreasingSemigroup (F : Op) : Prop where
  comm : ∀ x y, F x y = F y x
  assoc : ∀ x y z, F (F x y) z = F x (F y z)
  inc : inc2 F

structure Uni (U : Op) (e : Pt) : Prop extends IncreasingSemigroup U where
  unit : ∀ x, U x e = x

abbrev Norm (T : Op) := Uni T ⊤

abbrev Conorm (S : Op) := Uni S ⊥

def isMin (U : Op) (e : Pt) := ∀ x y, cross e x y → U x y = x ⊓ y

def isMax (U : Op) (e : Pt) := ∀ x y, cross e x y → U x y = x ⊔ y

def weakC (U : Op) (e : Pt) :=
  ContinuousOn (fun p : Pt × Pt => U p.1 p.2) {p | p.1 ≤ e ∧ p.2 ≤ e} ∧
  ContinuousOn (fun p : Pt × Pt => U p.1 p.2) {p | e ≤ p.1 ∧ e ≤ p.2}

structure Null (F : Op) (k : Pt) : Prop extends IncreasingSemigroup F where
  atBot : ∀ x, x ≤ k → F ⊥ x = x
  atTop : ∀ x, k ≤ x → F ⊤ x = x

structure Zed (F : Op) (k : Pt) : Prop where
  inc : inc2 F
  atBot : ∀ x, x ≤ k → F ⊥ x = x
  atTop : ∀ x, k ≤ x → F ⊤ x = x
  absorb : ∀ x, F k x = k
  absorbRight : ∀ x, F x k = k

def CDl (F U : Op) := ∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)

def CDr (F U : Op) := ∀ x y z, U x y < ⊤ → F (U x y) z = U (F x z) (F y z)

theorem mid : inner half := ⟨half_pos,half_lt⟩

theorem Uni.left (p : Uni U e) (x : Pt) : U e x = x := (p.comm _ _).trans (p.unit _)

theorem Null.rightAbsorb (p : Null F k) (x : Pt) : F x k = k :=
  le_antisymm ((p.inc le_top le_rfl).trans (p.atTop _ le_rfl).le)
    ((p.atBot _ le_rfl).ge.trans (p.inc bot_le le_rfl))

theorem Null.absorb (p : Null F k) (x : Pt) : F k x = k :=
  (p.comm _ _).trans (p.rightAbsorb x)

theorem Null.relax (p : Null F k) : Zed F k := ⟨p.inc,p.atBot,p.atTop,p.absorb,p.rightAbsorb⟩

theorem cd_equiv (u : ∀ x y, F x y = F y x) : CDl F U ↔ CDr F U := by
  constructor
  · intro t x y z v
    rw [u _ z,t _ _ _ v,u z x,u z y]
  intro t x y z v
  rw [u x _,t _ _ _ v,u y x,u z x]

noncomputable def dotF (a x : Pt) : Pt := if x = a then ⊤ else ⊥

theorem dot_center (x : Pt) : dotF x x = ⊤ := ite_eq_left rfl

theorem dot_convex (a : Pt) : fConvex (dotF a) := by
  intro x y z i j
  by_cases s : x = a
  · by_cases t : z = a
    · rw [le_antisymm (j.trans t.le) (s.ge.trans i),dot_center]
      exact le_top
    exact inf_le_of_right_le ((show dotF a z = ⊥ from ite_eq_right t).le.trans bot_le)
  exact inf_le_of_left_le ((show dotF a x = ⊥ from ite_eq_right s).le.trans bot_le)

theorem dot_inj : Function.Injective dotF := by
  intro a b h
  by_contra v
  exact top_ne_bot ((dot_center a).symm.trans ((congrFun h _).trans (ite_eq_right v)))

theorem dot_ext (F : Op) (a b : Pt) : extOp F (dotF a) (dotF b) = dotF (F a b) := by
  funext x
  apply le_antisymm
  · refine conv_le fun i j u => ?_
    by_cases l : i = a
    · by_cases r : j = b
      · subst i
        subst j
        rw [← u,dot_center (F a b)]
        exact le_top
      exact inf_le_of_right_le ((show dotF b j = ⊥ from ite_eq_right r).le.trans bot_le)
    exact inf_le_of_left_le ((show dotF a i = ⊥ from ite_eq_right l).le.trans bot_le)
  by_cases v : x = F a b
  · subst x
    refine le_trans ?_ (le_conv (y:=a) (z:=b) rfl)
    rw [dot_center,dot_center,dot_center,inf_idem]
  exact (show dotF (F a b) x = ⊥ from ite_eq_right v).le.trans bot_le

def extRightPrint (F U : Op) := ∀ h, fConvex h → ∀ f g,
  extOp U (extOp F f g) h = extOp U (extOp F f h) (extOp F g h)

theorem extRightPrint.scalar (u : extRightPrint F U) (x y z : Pt) :
    U (F x y) z = U (F x z) (F y z) := by
  apply dot_inj
  have t := u _ (dot_convex z) (dotF x) (dotF y)
  simpa only [dot_ext] using t

theorem Norm.leL (p : Norm T) (x y : Pt) : T x y ≤ x :=
  (p.inc le_rfl le_top).trans (p.unit x).le

theorem Norm.leR (p : Norm T) (x y : Pt) : T x y ≤ y :=
  (p.inc le_top le_rfl).trans (p.left y).le

theorem Conorm.geL (p : Conorm S) (x y : Pt) : x ≤ S x y :=
  (p.unit x).ge.trans (p.inc le_rfl bot_le)

theorem min_norm : Norm (· ⊓ ·) :=
  ⟨⟨inf_comm,inf_assoc,fun i j => inf_le_inf i j⟩,inf_top_eq⟩

theorem max_conorm : Conorm (· ⊔ ·) :=
  ⟨⟨sup_comm,sup_assoc,fun i j => sup_le_sup i j⟩,sup_bot_eq⟩

theorem min_cont : cOp (· ⊓ ·) := continuous_fst.min continuous_snd

theorem max_cont : cOp (· ⊔ ·) := continuous_fst.max continuous_snd

theorem times_norm : Norm times :=
  ⟨⟨mul_comm,mul_assoc,fun i j => unit_mul_mono i j⟩,fun x => mul_one x⟩

noncomputable def grid (a b t : Pt) : Pt :=
  ⟨(a : ℝ) + (b - (a : ℝ)) * (t : ℝ), by
    have p := t.2.1
    have q := t.2.2
    change 0 ≤ (a : ℝ) + ((b : ℝ) - a) * t ∧ (a : ℝ) + ((b : ℝ) - a) * t ≤ 1
    constructor
    · nlinarith [mul_nonneg a.2.1 (sub_nonneg.mpr q),mul_nonneg b.2.1 p]
    nlinarith [mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr q),
      mul_nonneg (sub_nonneg.mpr b.2.2) p]⟩

noncomputable def clip (r : ℝ) : Pt := projIcc (0:ℝ) 1 zero_le_one r

noncomputable def coord (a b x : Pt) := clip (((x : ℝ) - a) / ((b : ℝ) - a))

theorem coe_grid (a b x : Pt) : (grid a b x : ℝ) = (a : ℝ) + (b - (a : ℝ)) * (x : ℝ) := rfl

theorem coe_clip {r : ℝ} (i : 0 ≤ r) (j : r ≤ 1) : (clip r : ℝ) = r := by
  rw [clip,projIcc_of_mem zero_le_one (show r ∈ Icc (0:ℝ) 1 from ⟨i,j⟩)]

theorem grid_left (a b : Pt) : grid a b ⊥ = a := by
  apply Subtype.ext
  rw [coe_grid]
  change (a : ℝ) + (b - (a : ℝ)) * 0 = a
  ring

theorem grid_right (a b : Pt) : grid a b ⊤ = b := by
  apply Subtype.ext
  change (a : ℝ) + (b - (a : ℝ)) * 1 = b
  ring

theorem grid_same (a x : Pt) : grid a a x = a := by
  apply Subtype.ext
  rw [coe_grid]
  ring

theorem grid_mono (i : a ≤ b) : Monotone (grid a b) :=
  fun x y u => add_le_add (le_refl (a : ℝ)) (mul_le_mul_of_nonneg_left
    (show (x : ℝ) ≤ y from u) (sub_nonneg.mpr (show (a : ℝ) ≤ b from i)))

theorem grid_strict (i : a < b) : StrictMono (grid a b) :=
  fun x y u => add_lt_add_right (mul_lt_mul_of_pos_left (show (x : ℝ) < y from u)
    (sub_pos.mpr (show (a : ℝ) < b from i))) (a : ℝ)

theorem grid_mem (i : a ≤ b) (x : Pt) : a ≤ grid a b x ∧ grid a b x ≤ b :=
  ⟨(grid_left _ _).ge.trans (grid_mono i bot_le),(grid_mono i le_top).trans (grid_right _ _).le⟩

theorem grid_cont (a b : Pt) : Continuous (grid a b) := by
  have u : Continuous (fun t : Pt => (a : ℝ) + ((b : ℝ) - a) * t) :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  exact u.subtype_mk (fun t => (grid a b t).2)

theorem coord_cont (a b : Pt) : Continuous (coord a b) :=
  continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)

theorem coord_mono (i : a ≤ b) : Monotone (coord a b) :=
  fun x y u => monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (sub_le_sub_right (show (x : ℝ) ≤ y from u) (a : ℝ))
      (sub_nonneg.mpr (show (a : ℝ) ≤ b from i)))

theorem coord_val (i : a < b) (l : a ≤ x) (r : x ≤ b) :
    (coord a b x : ℝ) = ((x : ℝ) - a) / ((b : ℝ) - a) :=
  coe_clip (div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i.le))
    (div_le_one_of_le₀ (sub_le_sub_right (show (x : ℝ) ≤ b from r) _) (sub_nonneg.mpr i.le))

theorem grid_coord (l : a ≤ x) (r : x ≤ b) : grid a b (coord a b x) = x := by
  rcases (l.trans r).eq_or_lt with h|h
  · subst b
    rw [grid_same,le_antisymm l r]
  apply Subtype.ext
  rw [coe_grid,coord_val h l r]
  have v : (b : ℝ) - a ≠ 0 := (sub_pos.mpr (show (a : ℝ) < b from h)).ne'
  field_simp
  ring

theorem coord_grid (i : a < b) (x : Pt) : coord a b (grid a b x) = x :=
  (grid_strict i).injective (grid_coord (grid_mem i.le _).1 (grid_mem i.le _).2)

theorem grid_surj (l : a ≤ x) (r : x ≤ b) : ∃ y, grid a b y = x :=
  ⟨_,grid_coord l r⟩

def block (F : Op) (a b : Pt) (D : Op) :=
  ∀ x y, F (grid a b x) (grid a b y) = grid a b (D x y)

theorem clip_eq_one {r : ℝ} (i : 1 ≤ r) : clip r = ⊤ :=
  projIcc_of_right_le _ i

theorem clip_mono : Monotone clip := monotone_projIcc zero_le_one

theorem clip_cont : Continuous clip := continuous_projIcc (h:=zero_le_one)

theorem clip_val (x : Pt) : clip (x : ℝ) = x := projIcc_val _ _

noncomputable def plusCut (x y : Pt) : Pt := clip ((x : ℝ) + y)

theorem plusCut_coe (i : (x : ℝ) + y ≤ 1) : (plusCut x y : ℝ) = (x : ℝ) + y :=
  coe_clip (add_nonneg x.2.1 y.2.1) i

theorem plusCut_lt (i : plusCut x y < ⊤) : (x : ℝ) + y < 1 :=
  lt_of_not_ge fun h => i.ne (clip_eq_one h)

theorem plusCut_inc : inc2 plusCut :=
  fun {x y z w} i j => clip_mono (add_le_add (show (x : ℝ) ≤ y from i) (show (z : ℝ) ≤ w from j))

theorem plusCut_eq (x y z : Pt) :
    plusCut (plusCut x y) z = clip ((x : ℝ) + y + z) := by
  rcases le_total ((x : ℝ) + y) 1 with i|i
  · rw [plusCut,plusCut_coe i]
  have a : plusCut x y = ⊤ := clip_eq_one i
  rw [a,clip_eq_one (i.trans (le_add_of_nonneg_right z.2.1))]
  exact clip_eq_one (le_add_of_nonneg_right z.2.1)

theorem plusCut_comm (x y : Pt) : plusCut x y = plusCut y x :=
  congrArg clip (add_comm _ _)

theorem plusCut_conorm : Conorm plusCut := by
  refine ⟨⟨plusCut_comm,?_,plusCut_inc⟩,?_⟩
  · intro x y z
    rw [plusCut_eq,plusCut_comm x _,plusCut_eq,add_comm _ (x : ℝ),add_assoc]
  intro x
  change clip ((x : ℝ) + 0) = x
  rw [add_zero,clip_val]

theorem plusCut_cont : cOp plusCut :=
  clip_cont.comp ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))

theorem product_cd : CDl times plusCut := by
  intro x y z h
  have i := (plusCut_lt h).le
  have l : (times x y : ℝ) + times x z ≤ 1 :=
    (add_le_add (show (times x y : ℝ) ≤ y from times_norm.leR _ _)
      (show (times x z : ℝ) ≤ z from times_norm.leR _ _)).trans i
  apply Subtype.ext
  rw [plusCut_coe l]
  change (x : ℝ) * (plusCut y z : ℝ) = x * (y : ℝ) + (x : ℝ) * z
  rw [plusCut_coe i,mul_add]

noncomputable def scaled (a : Pt) (D : Op) (x y : Pt) :=
  grid a ⊤ (D (coord a ⊤ x) (coord a ⊤ y))

theorem scaled_ge (a : Pt) (D : Op) (x y : Pt) : a ≤ scaled a D x y :=
  (grid_mem le_top _).1

theorem scaled_inc (a : Pt) (u : inc2 D) : inc2 (scaled a D) :=
  fun i j => grid_mono le_top (u (coord_mono le_top i) (coord_mono le_top j))

theorem scaled_cont (a : Pt) (u : cOp D) : cOp (scaled a D) :=
  (grid_cont a ⊤).comp ((show Continuous (fun p : Pt × Pt => D p.1 p.2) from u).comp
    (((coord_cont a ⊤).comp continuous_fst).prodMk ((coord_cont a ⊤).comp continuous_snd)))

theorem scaled_block (v : a < ⊤) (D : Op) : block (scaled a D) a ⊤ D := by
  intro x y
  rw [scaled,coord_grid v,coord_grid v]

theorem block.assoc (p : block F a b D) (l : a ≤ x) (r : x ≤ b) (u : a ≤ y)
    (v : y ≤ b) (s : a ≤ z) (t : z ≤ b) (m : ∀ x y z, D (D x y) z = D x (D y z)) :
    F (F x y) z = F x (F y z) := by
  obtain ⟨i,rfl⟩ := grid_surj l r
  obtain ⟨j,rfl⟩ := grid_surj u v
  obtain ⟨q,rfl⟩ := grid_surj s t
  rw [p,p,p,p,m]

theorem assoc_cases {P : Pt → Prop} (m : ∀ x y, F x y = F y x)
    (l : ∀ x, P x → ∀ y z, F (F x y) z = F x (F y z))
    (r : ∀ x y z, ¬P x → ¬P y → ¬P z → F (F x y) z = F x (F y z))
    (x y z : Pt) : F (F x y) z = F x (F y z) := by
  by_cases i : P x
  · exact l x i y z
  by_cases j : P y
  · rw [m x y,l y j,m x z,← l y j,m _ x]
  by_cases v : P z
  · rw [m _ z,m y z,m x y,← l z v,m x _]
  exact r x y z i j v

theorem scaled_left (v : a < ⊤) (p : Conorm S) (l : x ≤ a) (r : a ≤ y) :
    scaled a S x y = y := by
  have h : coord a ⊤ x = ⊥ := bot_unique ((coord_mono le_top l).trans
    (by simpa only [grid_left] using (coord_grid v ⊥).le))
  rw [scaled,h,p.left,grid_coord r le_top]

theorem scaled_comm (a : Pt) (m : ∀ x y, D x y = D y x) (x y : Pt) :
    scaled a D x y = scaled a D y x := by rw [scaled,scaled,m]

noncomputable def highT (a : Pt) (T : Op) (x y : Pt) := (x ⊓ y) ⊓ scaled a T x y

theorem highT_low (i : x ≤ a) (T : Op) (y : Pt) : highT a T x y = x ⊓ y :=
  inf_eq_left.mpr ((inf_le_left.trans i).trans (scaled_ge _ _ _ _))

theorem highT_comm (a : Pt) (p : Norm T) (x y : Pt) :
    highT a T x y = highT a T y x := by
  rw [highT,highT,inf_comm x y,scaled_comm a p.comm]

theorem highT_band (v : a < ⊤) (p : Norm T) : block (highT a T) a ⊤ T := by
  intro x y
  rw [highT,scaled_block v]
  exact inf_eq_right.mpr (le_inf (grid_mono le_top (p.leL _ _)) (grid_mono le_top (p.leR _ _)))

theorem highT_ge (a : Pt) (T : Op) (l : a ≤ x) (r : a ≤ y) :
    a ≤ highT a T x y :=
  le_inf (le_inf l r) (scaled_ge _ _ _ _)

theorem highT_cont (a : Pt) (p : cOp T) : cOp (highT a T) :=
  (show Continuous (fun w : Pt × Pt => w.1 ⊓ w.2) from min_cont).min (scaled_cont a p)

theorem highT_norm (v : a < ⊤) (p : Norm T) : Norm (highT a T) := by
  have m := highT_comm a p
  refine ⟨⟨m,assoc_cases (P:=fun x => x ≤ a) m ?_ ?_,fun i j =>
    inf_le_inf (inf_le_inf i j) (scaled_inc a p.inc i j)⟩,?_⟩
  · intro x i y z
    rw [highT_low i,highT_low (inf_le_left.trans i),highT_low i]
    rcases le_total y a with j|j
    · rw [highT_low j,inf_assoc]
    rcases le_total z a with h|h
    · rw [m y z,highT_low h,inf_comm z y,inf_assoc]
    rw [inf_eq_left.mpr (i.trans j),inf_eq_left.mpr (i.trans h),
      inf_eq_left.mpr (i.trans (highT_ge a T j h))]
  · intro x y z i j h
    exact (highT_band v p).assoc (le_of_not_ge i) le_top (le_of_not_ge j) le_top
      (le_of_not_ge h) le_top p.assoc
  intro x
  rcases le_total x a with i|i
  · rw [highT_low i,inf_top_eq]
  obtain ⟨t,rfl⟩ := grid_surj i (le_top (a:=x))
  exact (congrArg (highT a T (grid a ⊤ t)) (grid_right a ⊤).symm).trans
    (((highT_band v p) _ _).trans (congrArg (grid a ⊤) (p.unit t)))

noncomputable def highS (a : Pt) (S : Op) (x y : Pt) :=
  if a ≤ x ⊔ y then scaled a S x y else x ⊔ y

theorem highS_low (v : a < ⊤) (p : Conorm S) (i : x ≤ a) (y : Pt) :
    highS a S x y = x ⊔ y := by
  unfold highS
  split
  · next h =>
      rcases le_total a y with j|j
      · rw [scaled_left v p i j,sup_eq_right.mpr (i.trans j)]
      have u := le_antisymm h (sup_le i j)
      rcases (le_sup_iff.mp h) with l|l
      · rw [scaled_comm a p.comm,scaled_left v p j l,← u,le_antisymm i l]
      rw [scaled_left v p i l,← u,le_antisymm j l]
  rfl

theorem highS_comm (a : Pt) (p : Conorm S) (x y : Pt) :
    highS a S x y = highS a S y x := by
  rw [highS,highS,sup_comm x y,scaled_comm a p.comm]

theorem highS_band (v : a < ⊤) (S : Op) : block (highS a S) a ⊤ S := by
  intro x y
  rw [highS,ite_eq_left ((grid_mem le_top x).1.trans le_sup_left),scaled_block v]

theorem highS_ge (l : a ≤ x) (S : Op) (y : Pt) : a ≤ highS a S x y := by
  rw [highS,ite_eq_left (l.trans le_sup_left)]
  exact scaled_ge _ _ _ _

theorem highS_cont (v : a < ⊤) (p : Conorm S) (w : cOp S) : cOp (highS a S) := by
  have u : Continuous (fun q : Pt × Pt => q.1 ⊔ q.2) := max_cont
  refine Continuous.if_le (scaled_cont a w) u continuous_const u ?_
  rintro ⟨x,y⟩ h
  change a = x ⊔ y at h
  have i := (le_sup_left : x ≤ x ⊔ y).trans h.ge
  have j := (le_sup_right : y ≤ x ⊔ y).trans h.ge
  change scaled a S x y = x ⊔ y
  rcases le_total x y with l|l
  · rw [sup_eq_right.mpr l] at h ⊢
    exact scaled_left v p i h.le
  rw [sup_eq_left.mpr l] at h ⊢
  rw [scaled_comm a p.comm,scaled_left v p j h.le]

theorem highS_conorm (v : a < ⊤) (p : Conorm S) : Conorm (highS a S) := by
  have m := highS_comm a p
  refine ⟨⟨m,assoc_cases (P:=fun x => x ≤ a) m ?_ ?_,?_⟩,?_⟩
  · intro x i y z
    rw [highS_low v p i,highS_low v p i]
    rcases le_total y a with j|j
    · rw [highS_low v p (sup_le i j),highS_low v p j,sup_assoc]
    rw [sup_eq_right.mpr (i.trans j),sup_eq_right.mpr (i.trans (highS_ge j S z))]
  · intro x y z i j h
    exact (highS_band v S).assoc (le_of_not_ge i) le_top (le_of_not_ge j) le_top
      (le_of_not_ge h) le_top p.assoc
  · intro x y z w i j
    have l := sup_le_sup i j
    unfold highS
    split
    · next h =>
        rw [ite_eq_left (h.trans l)]
        exact scaled_inc _ p.inc i j
    next h =>
      split
      · exact (le_of_not_ge h).trans (scaled_ge _ _ _ _)
      exact l
  intro x
  rw [m,highS_low v p bot_le,bot_sup_eq]

theorem high_cd (v : a < ⊤) (p : Norm T) (q : Conorm S) (w : CDl T S) :
    CDl (highT a T) (highS a S) := by
  intro x y z h
  have m : Monotone (highT a T x) := fun _ _ l => (highT_norm v p).inc le_rfl l
  rcases le_total y a with i|i
  · rw [highS_low v q i,highS_low v q (((highT_norm v p).leR _ _).trans i),m.map_sup]
  rcases le_total z a with j|j
  · rw [highS_comm a q y,highS_comm a q (highT a T x y),highS_low v q j,
      highS_low v q (((highT_norm v p).leR _ _).trans j),m.map_sup]
  rcases le_total x a with l|l
  · rw [highT_low l,highT_low l,highT_low l,inf_eq_left.mpr (l.trans (highS_ge i S z)),
      inf_eq_left.mpr (l.trans i),inf_eq_left.mpr (l.trans j),highS_low v q l,sup_idem]
  obtain ⟨u,rfl⟩ := grid_surj l le_top
  obtain ⟨b,rfl⟩ := grid_surj i le_top
  obtain ⟨c,rfl⟩ := grid_surj j le_top
  rw [highS_band v] at h
  have o : S b c < ⊤ := lt_of_le_of_ne le_top fun u =>
    h.ne (u ▸ grid_right a ⊤)
  rw [highS_band v,highT_band v p,highT_band v p,highT_band v p,highS_band v,w _ _ _ o]

noncomputable def saddle (k : Pt) (T : Op) (x y : Pt) := k ⊓ (x ⊔ y) ⊔ T x y

theorem saddle_comm (k : Pt) (p : Norm T) (x y : Pt) :
    saddle k T x y = saddle k T y x := by
  rw [saddle,saddle,sup_comm x y,p.comm]

theorem saddle_cont (k : Pt) (p : cOp T) : cOp (saddle k T) :=
  (continuous_const.min (continuous_fst.max continuous_snd)).max p

theorem saddle_low (p : Norm T) (i : x ≤ k) (j : y ≤ k) : saddle k T x y = x ⊔ y := by
  rw [saddle,inf_eq_right.mpr (sup_le i j),sup_eq_left.mpr ((p.leL _ _).trans le_sup_left)]

theorem saddle_cross (p : Norm T) (i : x ≤ k) (j : k ≤ y) : saddle k T x y = k := by
  rw [saddle,inf_eq_left.mpr (j.trans le_sup_right),sup_eq_left.mpr ((p.leL _ _).trans i)]

theorem saddle_high (p : Norm T) (t : T k k = k) (i : k ≤ x) (j : k ≤ y) :
    saddle k T x y = T x y := by
  rw [saddle,inf_eq_left.mpr (i.trans le_sup_left),sup_eq_right.mpr (t.ge.trans (p.inc i j))]

theorem saddle_ge (T : Op) (i : k ≤ x) (y : Pt) : k ≤ saddle k T x y :=
  le_sup_of_le_left (le_inf le_rfl (i.trans le_sup_left))

theorem saddle_abs (p : Norm T) (k x : Pt) : saddle k T k x = k := by
  rcases le_total x k with h|h
  · rw [saddle_low p le_rfl h,sup_eq_left.mpr h]
  exact saddle_cross p le_rfl h

theorem saddle_null (p : Norm T) (t : T k k = k) : Null (saddle k T) k := by
  have m := saddle_comm k p
  refine ⟨⟨m,assoc_cases (P:=fun x => x ≤ k) m ?_ ?_,fun i j =>
    sup_le_sup (inf_le_inf le_rfl (sup_le_sup i j)) (p.inc i j)⟩,?_,?_⟩
  · intro x i y z
    rcases le_total y k with j|j
    · rcases le_total z k with l|l
      · rw [saddle_low p i j,saddle_low p j l,saddle_low p (sup_le i j) l,
          saddle_low p i (sup_le j l),sup_assoc]
      rw [saddle_low p i j,saddle_cross p j l,saddle_cross p (sup_le i j) l,
        saddle_cross p i le_rfl]
    rw [saddle_cross p i j,saddle_abs p,saddle_cross p i (saddle_ge _ j _)]
  · intro x y z u v w
    have i := le_of_not_ge u
    have j := le_of_not_ge v
    have l := le_of_not_ge w
    rw [saddle_high p t i j,saddle_high p t j l,
      saddle_high p t (t.ge.trans (p.inc i j)) l,
      saddle_high p t i (t.ge.trans (p.inc j l)),p.assoc]
  · intro x i
    rw [saddle_low p bot_le i,bot_sup_eq]
  intro x i
  rw [saddle_high p t le_top i,p.left]

def basicBelow (S : Op) (a : Pt) := ∀ x y, x ≤ a → S x y = x ⊔ y

theorem basicBelow.shrink (w : basicBelow S a) (l : b ≤ a) : basicBelow S b :=
  fun x y i => w x y (i.trans l)

theorem max_below (a : Pt) : basicBelow (· ⊔ ·) a := fun _ _ _ => rfl

noncomputable def maxSide (e : Pt) (S : Op) (x y : Pt) :=
  if x ≤ e ∧ y ≤ e then x ⊓ y else S x y

noncomputable def minSide (e : Pt) (S : Op) (x y : Pt) :=
  if e ≤ x ∧ e ≤ y then S x y else x ⊓ y

theorem maxSide_comm (e : Pt) (q : Conorm S) (x y : Pt) :
    maxSide e S x y = maxSide e S y x := by
  simp only [maxSide,and_comm,inf_comm,q.comm]

theorem minSide_comm (e : Pt) (q : Conorm S) (x y : Pt) :
    minSide e S x y = minSide e S y x := by
  simp only [minSide,and_comm,inf_comm,q.comm]

theorem maxSide_low (S : Op) (i : x ≤ e) (j : y ≤ e) : maxSide e S x y = x ⊓ y :=
  ite_eq_left ⟨i,j⟩

theorem maxSide_above (S : Op) (i : e < x) (y : Pt) : maxSide e S x y = S x y :=
  ite_eq_right (fun v => i.not_ge v.1)

theorem maxSide_high (w : basicBelow S e) (i : e ≤ x) (j : e ≤ y) :
    maxSide e S x y = S x y := by
  unfold maxSide
  split
  · next h =>
      rw [le_antisymm h.1 i,le_antisymm h.2 j,w _ _ le_rfl,sup_idem,inf_idem]
  rfl

theorem maxSide_cross (w : basicBelow S e) (i : x ≤ e) (j : e < y) :
    maxSide e S x y = y := by
  rw [maxSide,ite_eq_right (fun h => j.not_ge h.2),w _ _ i,sup_eq_right.mpr (i.trans j.le)]

theorem minSide_high (S : Op) (i : e ≤ x) (j : e ≤ y) :
    minSide e S x y = S x y := ite_eq_left ⟨i,j⟩

theorem minSide_below (S : Op) (i : x < e) (y : Pt) :
    minSide e S x y = x ⊓ y := ite_eq_right (fun v => i.not_ge v.1)

theorem minSide_low (w : basicBelow S e) (i : x ≤ e) (j : y ≤ e) :
    minSide e S x y = x ⊓ y := by
  unfold minSide
  split
  · next h =>
      rw [le_antisymm i h.1,le_antisymm j h.2,w _ _ le_rfl,sup_idem,inf_idem]
  rfl

theorem maxSide_uni (q : Conorm S) (w : basicBelow S e) : Uni (maxSide e S) e := by
  have m := maxSide_comm e q
  refine ⟨⟨m,assoc_cases (P:=fun x => x ≤ e) m ?_ ?_,?_⟩,?_⟩
  · intro x i y z
    rcases le_or_gt y e with j|j
    · rcases le_or_gt z e with l|l
      · rw [maxSide_low S i j,maxSide_low S j l,maxSide_low S (inf_le_left.trans i) l,
          maxSide_low S i (inf_le_left.trans j),inf_assoc]
      rw [maxSide_low S i j,maxSide_cross w j l,maxSide_cross w (inf_le_left.trans i) l,
        maxSide_cross w i l]
    rw [maxSide_cross w i j,maxSide_cross w i (j.trans_le
      ((q.geL y z).trans (maxSide_above S j z).ge))]
  · intro x y z i j h
    have l := lt_of_not_ge i
    have r := lt_of_not_ge j
    rw [maxSide_above S l,maxSide_above S r,maxSide_above S (l.trans_le (q.geL _ _)),
      maxSide_above S l,q.assoc]
  · intro x y z t i j
    unfold maxSide
    split
    · split
      · exact inf_le_inf i j
      exact (inf_le_left.trans i).trans (q.geL _ _)
    next l =>
      rw [ite_eq_right fun h => l ⟨i.trans h.1,j.trans h.2⟩]
      exact q.inc i j
  intro x
  rcases le_or_gt x e with i|i
  · rw [maxSide_low S i le_rfl,inf_eq_left.mpr i]
  rw [m,maxSide_cross w le_rfl i]

theorem minSide_uni (q : Conorm S) (w : basicBelow S e) : Uni (minSide e S) e := by
  have m := minSide_comm e q
  refine ⟨⟨m,assoc_cases (P:=fun x => x < e) m ?_ ?_,?_⟩,?_⟩
  · intro x i y z
    rw [minSide_below S i,minSide_below S (inf_le_left.trans_lt i),minSide_below S i]
    rcases lt_or_ge y e with j|j
    · rw [minSide_below S j,inf_assoc]
    rcases lt_or_ge z e with l|l
    · rw [m y z,minSide_below S l,inf_comm z y,inf_assoc]
    rw [minSide_high S j l,inf_eq_left.mpr (i.le.trans j),inf_eq_left.mpr (i.le.trans l),
      inf_eq_left.mpr ((i.le.trans j).trans (q.geL _ _))]
  · intro x y z i j h
    have l := le_of_not_gt i
    have r := le_of_not_gt j
    have s := le_of_not_gt h
    rw [minSide_high S l r,minSide_high S r s,minSide_high S (l.trans (q.geL _ _)) s,
      minSide_high S l (r.trans (q.geL _ _)),q.assoc]
  · intro x y z t i j
    unfold minSide
    split
    · next l =>
        rw [ite_eq_left ⟨l.1.trans i,l.2.trans j⟩]
        exact q.inc i j
    split
    · exact (inf_le_left.trans i).trans (q.geL _ _)
    exact inf_le_inf i j
  intro x
  rcases lt_or_ge x e with i|i
  · rw [minSide_below S i,inf_eq_left.mpr i.le]
  rw [m,minSide_high S le_rfl i,w _ _ le_rfl,sup_eq_right.mpr i]

theorem diag_cont (l : ∀ x y, x ≤ e → y ≤ e → U x y = x ⊓ y)
    (r : ∀ x y, e ≤ x → e ≤ y → U x y = S x y) (c : cOp S) : weakC U e := by
  have q : Continuous (fun p : Pt × Pt => p.1 ⊓ p.2) := min_cont
  have s : Continuous (fun p : Pt × Pt => S p.1 p.2) := c
  exact ⟨q.continuousOn.congr fun p h => l p.1 p.2 h.1 h.2,
    s.continuousOn.congr fun p h => r p.1 p.2 h.1 h.2⟩

theorem maxSide_wc (w : basicBelow S e) (c : cOp S) : weakC (maxSide e S) e :=
  diag_cont (fun _ _ => maxSide_low S) (fun _ _ => maxSide_high w) c

theorem minSide_wc (w : basicBelow S e) (c : cOp S) : weakC (minSide e S) e :=
  diag_cont (fun _ _ => minSide_low w) (fun _ _ => minSide_high S) c

theorem maxSide_type (q : Conorm S) (w : basicBelow S e) : isMax (maxSide e S) e := by
  intro x y h
  rcases h with h|h
  · rw [maxSide_cross w h.1.le h.2,sup_eq_right.mpr (h.1.trans h.2).le]
  rw [maxSide_comm e q,maxSide_cross w h.1.le h.2,sup_eq_left.mpr (h.1.trans h.2).le]

theorem minSide_type (S : Op) (e : Pt) : isMin (minSide e S) e := by
  intro x y h
  exact ite_eq_right fun i => h.elim (fun l => l.1.not_ge i.1) (fun r => r.1.not_ge i.2)

theorem saddle_below (p : Norm T) (i : y ≤ k) (x : Pt) :
    saddle k T x y = k ⊓ (x ⊔ y) :=
  sup_eq_left.mpr (le_inf ((p.leR _ _).trans i) ((p.leL _ _).trans le_sup_left))

theorem saddle_cd (p : Norm T) (t : T k k = k) (q : Conorm S) (b : basicBelow S k)
    (w : CDl T S) : CDl (saddle k T) S := by
  intro x y z h
  have m : Monotone (saddle k T x) := fun _ _ i => (saddle_null p t).inc le_rfl i
  have u (y : Pt) (i : y ≤ k) : saddle k T x y ≤ k := (saddle_below p i x).le.trans inf_le_left
  rcases le_total y k with i|i
  · rw [b _ _ i,b _ _ (u _ i),m.map_sup]
  rcases le_total z k with j|j
  · rw [q.comm y z,q.comm (saddle k T x y) _,b _ _ j,b _ _ (u _ j),m.map_sup]
  rcases le_total x k with l|l
  · rw [saddle_cross p l (i.trans (q.geL _ _)),saddle_cross p l i,saddle_cross p l j,
      b _ _ le_rfl,sup_idem]
  rw [saddle_high p t l (i.trans (q.geL _ _)),saddle_high p t l i,saddle_high p t l j,w _ _ _ h]

theorem maxSide_cd (p : Norm T) (t : T k k = k) (q : Conorm S) (b : basicBelow S k)
    (w : CDl T S) (l : e < k) : CDl (saddle k T) (maxSide e S) := by
  intro x y z h
  have m : Monotone (saddle k T x) := fun _ _ i => (saddle_null p t).inc le_rfl i
  have o := b.shrink l.le
  by_cases j : y ≤ e ∧ z ≤ e
  · rw [maxSide_low S j.1 j.2,m.map_inf]
    rcases le_or_gt x e with r|r
    · rw [saddle_low p (r.trans l.le) (j.1.trans l.le),saddle_low p (r.trans l.le) (j.2.trans l.le),
        maxSide_low S (sup_le r j.1) (sup_le r j.2)]
    rw [saddle_below p (j.1.trans l.le),saddle_below p (j.2.trans l.le),
      sup_eq_left.mpr (j.1.trans r.le),sup_eq_left.mpr (j.2.trans r.le),inf_idem]
    rcases le_total (k ⊓ x) e with i|i
    · rw [maxSide_low S i i,inf_idem]
    rw [maxSide_high o i i,b _ _ inf_le_left,sup_idem]
  have y1 : maxSide e S y z = S y z := ite_eq_right j
  rw [y1] at h ⊢
  rw [saddle_cd p t q b w x y z h]
  by_cases i : saddle k T x y ≤ e ∧ saddle k T x z ≤ e
  · have h1 (y : Pt) (r : saddle k T x y ≤ e) (s : e < y) : e = k := by
      refine le_antisymm l.le ?_
      have k1 : k ⊓ y ≤ e := (inf_le_inf_left k le_sup_right).trans (le_sup_left.trans r)
      exact (min_le_iff.mp k1).resolve_right s.not_ge
    have a : e = k := by
      rcases lt_or_ge e y with s|s
      · exact h1 _ i.1 s
      exact h1 _ i.2 (lt_of_not_ge fun z' => j ⟨s,z'⟩)
    exact (l.ne a).elim
  exact (show maxSide e S _ _ = S (saddle k T x y) (saddle k T x z) from ite_eq_right i).symm

def lowMin (T : Op) (a : Pt) := ∀ x y, x ≤ a → T x y = x ⊓ y

theorem minSide_cd (p : Norm T) (t : T k k = k) (q : Conorm S) (b : basicBelow S e)
    (w : CDl T S) (l : k < e) (r : lowMin T e) : CDl (saddle k T) (minSide e S) := by
  intro x y z h
  have m : Monotone (saddle k T x) := fun _ _ i => (saddle_null p t).inc le_rfl i
  have o (y : Pt) (h : y < e) : saddle k T x y < e :=
    max_lt (inf_le_left.trans_lt l) ((p.leR _ _).trans_lt h)
  rcases lt_or_ge y e with i|i
  · rw [minSide_below S i,minSide_below S (o y i),m.map_inf]
  rcases lt_or_ge z e with j|j
  · rw [minSide_comm e q y z,minSide_comm e q (saddle k T x y) _,minSide_below S j,
      minSide_below S (o z j),m.map_inf]
  rw [minSide_high S i j] at h ⊢
  rcases le_total x e with u|u
  · have v (y : Pt) (a : e ≤ y) : saddle k T x y = k ⊔ x := by
      rw [saddle,inf_eq_left.mpr ((l.le.trans a).trans le_sup_right),r _ _ u,
        inf_eq_left.mpr (u.trans a)]
    rw [v _ (i.trans (q.geL _ _)),v _ i,v _ j,minSide_low b (sup_le l.le u) (sup_le l.le u),inf_idem]
  have n (a b : Pt) (i : e ≤ a) (j : e ≤ b) : e ≤ saddle k T a b :=
    le_sup_of_le_right (le_trans (by rw [r e e le_rfl,inf_idem]) (p.inc i j))
  rw [minSide_high S (n _ _ u i) (n _ _ u j)]
  exact saddle_cd p t q (b.shrink l.le) w _ _ _ h

noncomputable def lower (e : Pt) := minSide e (· ⊔ ·)

noncomputable def upper (e : Pt) := maxSide e (· ⊔ ·)

theorem lower_uni (e : Pt) : Uni (lower e) e := minSide_uni max_conorm (max_below e)

theorem upper_uni (e : Pt) : Uni (upper e) e := maxSide_uni max_conorm (max_below e)

theorem upper_id (e : Pt) : idemp (upper e) := by
  intro x
  unfold upper maxSide
  split <;> first | exact inf_idem x | exact sup_idem x

noncomputable def med (k : Pt) := saddle k (· ⊓ ·)

theorem med_null (k : Pt) : Null (med k) k := saddle_null min_norm (inf_idem k)

theorem med_cont (k : Pt) : cOp (med k) := saddle_cont k min_cont

theorem minmax_cd : CDl (· ⊓ ·) (· ⊔ ·) := fun _ _ _ _ => inf_sup_left _ _ _

theorem med_lower_cd (v : k < e) : CDl (med k) (lower e) :=
  minSide_cd min_norm (inf_idem _) max_conorm (max_below _) minmax_cd v (fun _ _ _ => rfl)

theorem med_upper_cd (v : e < k) : CDl (med k) (upper e) :=
  maxSide_cd min_norm (inf_idem _) max_conorm (max_below _) minmax_cd v

noncomputable def sampleF (k a : Pt) := saddle k (highT a times)

noncomputable def sampleS (a : Pt) := highS a plusCut

noncomputable def sampleUp (e a : Pt) := maxSide e (sampleS a)

theorem sampleF_null (l : k ≤ a) (v : a < ⊤) : Null (sampleF k a) k :=
  saddle_null (highT_norm v times_norm) ((highT_low l times k).trans (inf_idem _))

theorem sampleF_cont (k a : Pt) : cOp (sampleF k a) :=
  saddle_cont k (highT_cont a times_cont)

theorem sampleS_conorm (v : a < ⊤) : Conorm (sampleS a) :=
  highS_conorm v plusCut_conorm

theorem sampleS_cont (v : a < ⊤) : cOp (sampleS a) :=
  highS_cont v plusCut_conorm plusCut_cont

theorem sampleS_low (v : a < ⊤) : basicBelow (sampleS a) a :=
  fun _ _ i => highS_low v plusCut_conorm i _

theorem sampleUp_cd (i : e < k) (l : k ≤ a) (v : a < ⊤) :
    CDl (sampleF k a) (sampleUp e a) :=
  maxSide_cd (highT_norm v times_norm) ((highT_low l times k).trans (inf_idem _))
    (sampleS_conorm v) ((sampleS_low v).shrink l)
    (high_cd v times_norm plusCut_conorm product_cd) i

theorem sampleUp_data (l : e ≤ a) (v : a < ⊤) :
    Uni (sampleUp e a) e ∧ weakC (sampleUp e a) e ∧ isMax (sampleUp e a) e := by
  have w := (sampleS_low v).shrink l
  exact ⟨maxSide_uni (sampleS_conorm v) w,maxSide_wc w (sampleS_cont v),
    maxSide_type (sampleS_conorm v) w⟩

theorem sampleS_block (v : a < ⊤) : block (sampleS a) a ⊤ plusCut := highS_band v plusCut

theorem sampleUp_block (l : e ≤ a) (v : a < ⊤) : block (sampleUp e a) a ⊤ plusCut := by
  intro x y
  rw [sampleUp,maxSide_high ((sampleS_low v).shrink l)
    (l.trans (grid_mem le_top x).1) (l.trans (grid_mem le_top y).1),sampleS_block v]

theorem half_sum : plusCut half half = ⊤ := by
  apply clip_eq_one
  change (1:ℝ) ≤ 1/2 + 1/2
  norm_num

theorem block.saturates (q : block U a ⊤ plusCut) :
    U (grid a ⊤ half) (grid a ⊤ half) = ⊤ := by
  rw [q,half_sum,grid_right]

theorem block.nonId (v : a < ⊤) (q : block U a ⊤ plusCut) : ¬idemp U := by
  intro h
  have b := grid_strict v half_lt
  rw [grid_right] at b
  exact b.ne ((h _).symm.trans q.saturates)

theorem right_fail (p : Null F k) (l : k ≤ e) (u : Uni U e) (v : e < ⊤) :
    ¬extRightPrint F U := by
  intro h
  have a := h.scalar ⊤ ⊤ e
  rw [p.atTop _ le_top,p.atTop e l,u.unit,u.unit] at a
  exact v.ne a.symm

def claim_1 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → inner e → isMax U e → weakC U e →
    CDr F U → extRightPrint F U

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  obtain ⟨e,l,i⟩ := exists_between half_pos
  have p := med_null half
  have r := h _ _ _ _ p.relax (med_cont half) (upper_uni e) ⟨l,i.trans half_lt⟩ (maxSide_type max_conorm (max_below e))
    (maxSide_wc (max_below e) max_cont) ((cd_equiv p.comm).mp (med_upper_cd i))
  have b := r.scalar ⊤ ⊤ half
  rw [p.atTop _ le_top,p.atTop _ le_rfl,upper_id e half,upper,
    maxSide_above _ (i.trans half_lt),top_sup_eq] at b
  exact half_lt.ne b.symm

def claim_2 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → inner e → isMin U e → weakC U e →
    CDr F U → extRightPrint F U

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  have p := med_null k
  exact right_fail p i.le (lower_uni half) half_lt
    (h _ _ _ _ p.relax (med_cont k) (lower_uni half) mid (minSide_type _ _)
      (minSide_wc (max_below half) max_cont) ((cd_equiv p.comm).mp (med_lower_cd i)))

def cNorm (T : Op) := Norm T ∧ cOp T

def cConorm (S : Op) := Conorm S ∧ cOp S

def nilCo (S : Op) := cConorm S ∧ ∀ x, inner x → ∃ n : ℕ, 0 < n ∧ (S x)^[n] ⊥ = ⊤

def strictNorm (T : Op) := cNorm T ∧ ∀ x, ⊥ < x → StrictMono (T x)

def jointGenerator (S T : Op) :=
  nilCo S ∧ strictNorm T ∧ ∃ s : Fz, StrictMono s ∧ Continuous s ∧ s ⊥ = ⊥ ∧ s ⊤ = ⊤ ∧
    (∀ x y, s (S x y) = plusCut (s x) (s y)) ∧
    (∀ x y, s (T x y) = times (s x) (s y))

noncomputable def topFormula (a : Pt) (S : Op) (x y : Pt) :=
  if a ≤ x ∧ a ≤ y then scaled a S x y else x ⊔ y

noncomputable def formula37 (e a : Pt) (S : Op) (x y : Pt) :=
  if x ≤ e ∧ y ≤ e then x ⊓ y else topFormula a S x y

def regularOn (F : Op) (a b c d : Pt) :=
  ContinuousOn (fun p : Pt × Pt => F p.1 p.2) {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc c d} ∧
    ∀ x y z w, x ∈ Icc a b → y ∈ Icc a b → z ∈ Icc c d → w ∈ Icc c d →
      x ≤ y → z ≤ w → F x z ≤ F y w

def neutralBlock (F : Op) (a b e : Pt) :=
  regularOn F a b a b ∧
    (∀ x y, x ∈ Icc a b → y ∈ Icc a b → F x y ∈ Icc a b) ∧
    ∀ x, x ∈ Icc a b → F e x = x ∧ F x e = x

def rawTop (F : Op) (a : Pt) :=
  ∀ x y, a ≤ x → a ≤ y → F x y ∈ Icc a ⊤ ∧ F x y = times x y

def exclusive (A B : Prop) := (A ∧ ¬B) ∨ (B ∧ ¬A)

def pattern43 (F : Op) (e k : Pt) :=
  neutralBlock F ⊥ e ⊥ ∧ regularOn F e k e k ∧ regularOn F ⊥ e e k ∧
    (∀ x, x ∈ Icc e k → F ⊥ x = x ∧ F x e = x) ∧
    (∀ x y, x ∈ Icc e k → y ≤ e → F x y = x ⊔ y) ∧ neutralBlock F k ⊤ ⊤ ∧
    ∀ x y, cross k x y → F x y = k

def maxCases (F U : Op) (k e : Pt) :=
  e < k ∧ exclusive (U = upper e ∧ pattern43 F e k)
    (∃ a S T, k ≤ a ∧ a < ⊤ ∧ U = formula37 e a S ∧ jointGenerator S T ∧
      pattern43 F e k ∧ rawTop F a)

theorem rawTop_impossible (l : ⊥ < a) (u : a < ⊤) : ¬rawTop F a := by
  intro p
  obtain ⟨m,v⟩ := p a a le_rfl le_rfl
  have j := m.1.trans v.le
  have h := mul_lt_mul_of_pos_left (show (a : ℝ) < 1 from u) (show 0 < (a : ℝ) from l)
  rw [mul_one] at h
  exact h.not_ge j

def claim_3 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → inner e → isMax U e → weakC U e →
    (CDl F U ↔ maxCases F U k e)

theorem refute_claim_3 : ¬claim_3 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨e,le,j⟩ := exists_between l
  have p := sampleF_null i.le half_lt
  have q := sampleUp_data (j.trans i).le half_lt
  have b := (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 ⟨le,j.trans (i.trans half_lt)⟩ q.2.2 q.2.1).mp
    (sampleUp_cd j i.le half_lt)
  rcases b.2 with ⟨⟨v,_⟩,_⟩ | ⟨⟨a,_,_,t,v,_,_,_,w⟩,_⟩
  · exact (sampleUp_block (j.trans i).le half_lt).nonId half_lt (v.symm ▸ upper_id e)
  exact rawTop_impossible (l.trans_le t) v w

end Audit.A9789
