import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075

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

noncomputable def meetF := conv (· ⊓ ·) (· ⊓ ·)

noncomputable def joinF := conv (· ⊔ ·) (· ⊓ ·)

theorem le_conv {D S : BOp Pt} (u : D y z = x) :
    S (f y) (g z) ≤ conv D S f g x :=
  le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le u le_rfl))

theorem conv_le {D S : BOp Pt} (h : ∀ y z, D y z = x → S (f y) (g z) ≤ a) :
    conv D S f g x ≤ a :=
  iSup_le fun y => iSup_le fun z => iSup_le (h y z)

theorem conv_witness (p : a < conv D S f g x) :
    ∃ y z, D y z = x ∧ a < S (f y) (g z) := by
  obtain ⟨y,a⟩ := lt_iSup_iff.mp p
  obtain ⟨z,b⟩ := lt_iSup_iff.mp a
  obtain ⟨u,v⟩ := lt_iSup_iff.mp b
  exact ⟨y,z,u,v⟩

theorem fConvex.along (m : fConvex f) (u : x ∈ uIcc y z) : f y ⊓ f z ≤ f x := by
  rcases mem_uIcc.mp u with v|v
  · exact m _ _ _ v.1 v.2
  rw [inf_comm]
  exact m _ _ _ v.1 v.2

def cOp (D : BOp Pt) := Continuous (fun w : Pt × Pt => D w.1 w.2)

theorem cOp.fixR (e : cOp S) (a : Pt) : Continuous (fun x => S x a) :=
  Continuous.comp e (continuous_id.prodMk continuous_const)

theorem cOp.fixL (e : cOp S) (a : Pt) : Continuous (fun x => S a x) :=
  (show Continuous (fun w : Pt × Pt => S w.1 w.2) from e).comp
    (show Continuous (fun t : Pt => (a,t)) from continuous_const.prodMk continuous_id)

noncomputable def extOp (D : BOp Pt) := conv D (· ⊓ ·)

def inc2 (D : BOp Pt) := ∀ {x y z w : Pt}, x ≤ y → z ≤ w → D x z ≤ D y w

def dist2 (D S : BOp Pt) := ∀ x y z, D x (S y z) = S (D x y) (D x z)

theorem ext_witness (u : a < extOp D f g x) :
    ∃ y z, D y z = x ∧ a < f y ∧ a < g z := by
  obtain ⟨y,z,h,k⟩ := conv_witness u
  exact ⟨y,z,h,k.trans_le inf_le_left,k.trans_le inf_le_right⟩

theorem ext_above (t : D y z = x) (l : a < f y) (r : a < g z) : a < extOp D f g x :=
  (lt_min l r).trans_le (le_conv t)

theorem dist_interval (u : inc2 D) (v : inc2 S) (p : dist2 D S) (e : cOp D)
    (x y a b : Pt) :
    ∃ t ∈ uIcc x y, D t (S a b) = S (D x a) (D y b) := by
  apply intermediate_value_uIcc (e.fixR (S a b)).continuousOn
  change S (D x a) (D y b) ∈ uIcc (D x (S a b)) (D y (S a b))
  rw [p,p,mem_uIcc]
  rcases le_total x y with l|l
  · exact Or.inl ⟨v le_rfl (u l le_rfl),v (u l le_rfl) le_rfl⟩
  exact Or.inr ⟨v (u l le_rfl) le_rfl,v le_rfl (u l le_rfl)⟩

theorem ext_dist (u : inc2 D) (v : inc2 S) (p : dist2 D S) (e : cOp D)
    (m : fConvex f) (g h : Fz) :
    extOp D f (extOp S g h) = extOp S (extOp D f g) (extOp D f h) := by
  funext x
  apply le_antisymm
  · by_contra! k
    obtain ⟨a,b,r,l,w⟩ := ext_witness k
    obtain ⟨y,z,t,i,j⟩ := ext_witness w
    subst b
    rw [p] at r
    exact lt_irrefl _ (ext_above r (ext_above rfl l i) (ext_above rfl l j))
  by_contra! k
  obtain ⟨a,b,r,l,w⟩ := ext_witness k
  obtain ⟨y,z,t,i,j⟩ := ext_witness l
  obtain ⟨s,d,o,n,q⟩ := ext_witness w
  subst a
  subst b
  obtain ⟨v,hv,jv⟩ := dist_interval u v p e y s z d
  exact lt_irrefl _ (ext_above (jv.trans r) ((lt_min i n).trans_le (m.along hv))
    (ext_above rfl j q))

theorem ext_meet_dist (u : inc2 D) (e : cOp D) (m : fConvex f) (g h : Fz) :
    extOp D f (meetF g h) = meetF (extOp D f g) (extOp D f h) := by
  refine ext_dist (S:=fun a b => a ⊓ b) u (fun i j => inf_le_inf i j) ?_ e m g h
  intro x y z
  exact (show Monotone (D x) from fun _ _ i => u le_rfl i).map_inf _ _

theorem ext_join_dist (u : inc2 D) (e : cOp D) (m : fConvex f) (g h : Fz) :
    extOp D f (joinF g h) = joinF (extOp D f g) (extOp D f h) := by
  refine ext_dist (S:=fun a b => a ⊔ b) u (fun i j => sup_le_sup i j) ?_ e m g h
  intro x y z
  exact (show Monotone (D x) from fun _ _ i => u le_rfl i).map_sup _ _

def claim_1 : Prop :=
  ∀ F : Op, cOp F → inc2 F → ∀ f, fConvex f → ∀ g h,
    extOp F f (meetF g h) = meetF (extOp F f g) (extOp F f h) ∧
    extOp F f (joinF g h) = joinF (extOp F f g) (extOp F f h)

theorem prove_claim_1 : claim_1 := fun _ p q _ n _ _ =>
  ⟨ext_meet_dist q p n _ _,ext_join_dist q p n _ _⟩

noncomputable def half : Pt := ⟨1/2,by constructor <;> norm_num⟩

theorem half_pos : (⊥ : Pt) < half := by
  change (0 : ℝ) < 1/2
  norm_num

theorem half_lt : half < (⊤ : Pt) := by
  change (1/2 : ℝ) < 1
  norm_num

noncomputable def rev (x : Pt) := unitInterval.symm x

theorem rev_rev (x : Pt) : rev (rev x) = x := unitInterval.symm_symm x

theorem rev_top : rev ⊤ = ⊥ := unitInterval.symm_one

theorem rev_bot : rev ⊥ = ⊤ := unitInterval.symm_zero

theorem rev_le : rev x ≤ rev y ↔ y ≤ x := unitInterval.symm_le_symm

theorem rev_inf (x y : Pt) : rev (x ⊓ y) = rev x ⊔ rev y := by
  rcases le_total x y with i|i
  · rw [inf_eq_left.mpr i,sup_eq_left.mpr (rev_le.mpr i)]
  rw [inf_eq_right.mpr i,sup_eq_right.mpr (rev_le.mpr i)]

theorem rev_sup (x y : Pt) : rev (x ⊔ y) = rev x ⊓ rev y := by
  rcases le_total x y with i|i
  · rw [sup_eq_right.mpr i,inf_eq_right.mpr (rev_le.mpr i)]
  rw [sup_eq_left.mpr i,inf_eq_left.mpr (rev_le.mpr i)]

noncomputable def reverseOp (D : BOp Pt) (x y : Pt) := rev (D (rev x) (rev y))

theorem reverse_reverse (D : BOp Pt) : reverseOp (reverseOp D) = D := by
  funext x y
  simp only [reverseOp,rev_rev]

theorem cOp.flip (e : cOp D) : cOp (reverseOp D) := by
  have b : Continuous rev := unitInterval.continuous_symm
  exact b.comp ((show Continuous (fun w : Pt × Pt => D w.1 w.2) from e).comp
    ((b.comp continuous_fst).prodMk (b.comp continuous_snd)))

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

def CDl (F U : Op) := ∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)
def CDr (F U : Op) := ∀ x y z, U x y < ⊤ → F (U x y) z = U (F x z) (F y z)

theorem mid : inner half := ⟨half_pos,half_lt⟩

theorem rev_mid : rev half = half := by
  apply Subtype.ext
  change (1 : ℝ) - 1/2 = 1/2
  norm_num

theorem Uni.left (p : Uni U e) (x : Pt) : U e x = x := (p.comm _ _).trans (p.unit _)

theorem Null.rightAbsorb (p : Null F k) (x : Pt) : F x k = k :=
  le_antisymm ((p.inc le_top le_rfl).trans (p.atTop _ le_rfl).le)
    ((p.atBot _ le_rfl).ge.trans (p.inc bot_le le_rfl))

theorem Null.absorb (p : Null F k) (x : Pt) : F k x = k :=
  (p.comm _ _).trans (p.rightAbsorb x)

theorem Null.relax (p : Null F k) : Zed F k := ⟨p.inc,p.atBot,p.atTop,p.absorb⟩

theorem cd_equiv (u : ∀ x y, F x y = F y x) : CDl F U ↔ CDr F U := by
  constructor
  · intro t x y z v
    rw [u _ z,t _ _ _ v,u z x,u z y]
  intro t x y z v
  rw [u x _,t _ _ _ v,u y x,u z x]

def diagonal (g : Fz) := ∀ x y, y = g x ↔ x = g y

def boundary (U : Op) (e : Pt) :=
  ∃ g : Fz, Antitone g ∧ diagonal g ∧ g e = e ∧
    (∀ x y, cross e x y →
      ((y < g x ∨ y = g x ∧ x < g (g x)) → U x y = x ⊓ y) ∧
      ((g x < y ∨ y = g x ∧ g (g x) < x) → U x y = x ⊔ y) ∧
      (y = g x ∧ x = g (g x) → U x y = x ∨ U x y = y)) ∧
    ∀ x y, y = g x → x = g (g x) → U x y = U y x

def claim_2 : Prop :=
  ∀ e, inner e → ∀ U, (Uni U e ∧ idemp U ↔ boundary U e)

noncomputable def skew (x y : Pt) : Pt :=
  if x = ⊥ ∧ y = ⊥ then ⊤ else if y ≤ rev x then x ⊓ y else x ⊔ y

theorem skew_comm (x y : Pt) : skew x y = skew y x := by
  have u : y ≤ rev x ↔ x ≤ rev y := by
    rw [← rev_le (x:=rev x) (y:=y),rev_rev]
  simp only [skew,u,and_comm,inf_comm,sup_comm]

theorem skew_neutral (x : Pt) : skew x half = x := by
  rw [skew,ite_eq_right (fun i => half_pos.ne' i.2)]
  have u : half ≤ rev x ↔ x ≤ half := by
    simpa only [rev_mid] using (rev_le (x:=half) (y:=x))
  simp only [u]
  split
  · exact inf_eq_left.mpr (by assumption)
  exact sup_eq_left.mpr (le_of_not_ge (by assumption))

theorem skew_boundary : boundary skew half := by
  refine ⟨rev,fun _ _ l => rev_le.mpr l,?_,rev_mid,?_,fun x y _ _ => skew_comm x y⟩
  · intro x y
    constructor <;> rintro rfl <;> exact (rev_rev _).symm
  intro x y v
  have w : ¬(x = ⊥ ∧ y = ⊥) := by
    rintro ⟨rfl,rfl⟩
    exact half_pos.asymm (v.elim And.right And.right)
  rw [rev_rev,skew,ite_eq_right w]
  refine ⟨fun h => ite_eq_left (h.elim LT.lt.le (fun i => i.1.le)),?_,?_⟩
  · intro h
    exact ite_eq_right (h.elim LT.lt.not_ge (fun i => (lt_irrefl _ i.2).elim))
  intro p
  rw [ite_eq_left p.1.le]
  exact (le_total x y).imp inf_eq_left.mpr inf_eq_right.mpr

theorem refute_claim_2 : ¬claim_2 := by
  intro u
  have h := ((u half mid skew).mpr skew_boundary).2 ⊥
  exact top_ne_bot ((show skew ⊥ ⊥ = ⊤ from ite_eq_left ⟨rfl,rfl⟩).symm.trans h)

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

def extLeft (F U : Op) := ∀ f, fConvex f → ∀ g h,
  extOp F f (extOp U g h) = extOp U (extOp F f g) (extOp F f h)

def extRightPrint (F U : Op) := ∀ h, fConvex h → ∀ f g,
  extOp U (extOp F f g) h = extOp U (extOp F f h) (extOp F g h)

theorem extLeft.scalar (u : extLeft F U) : dist2 F U := by
  intro x y z
  apply dot_inj
  have t := u _ (dot_convex x) (dotF y) (dotF z)
  simpa only [dot_ext] using t

theorem extRightPrint.scalar (u : extRightPrint F U) (x y z : Pt) :
    U (F x y) z = U (F x z) (F y z) := by
  apply dot_inj
  have t := u _ (dot_convex z) (dotF x) (dotF y)
  simpa only [dot_ext] using t

theorem extLeft_iff (p : cOp F) (q : inc2 F) (v : inc2 U) :
    extLeft F U ↔ dist2 F U :=
  ⟨extLeft.scalar,fun d _ u => ext_dist q v d p u⟩

theorem Uni.switch (p : Uni U e) : Uni (reverseOp U) (rev e) := by
  refine ⟨⟨fun _ _ => congrArg rev (p.comm _ _),?_,fun l r =>
    rev_le.mpr (p.inc (rev_le.mpr l) (rev_le.mpr r))⟩,?_⟩
  · intro x y z
    simp only [reverseOp,rev_rev,p.assoc]
  intro x
  simp only [reverseOp,rev_rev,p.unit]

theorem Norm.switch (p : Norm T) : Conorm (reverseOp T) := by
  have h := Uni.switch p
  rwa [rev_top] at h

theorem Conorm.switch (p : Conorm S) : Norm (reverseOp S) := by
  have h := Uni.switch p
  rwa [rev_bot] at h

theorem Norm.leL (p : Norm T) (x y : Pt) : T x y ≤ x :=
  (p.inc le_rfl le_top).trans (p.unit x).le

theorem Norm.leR (p : Norm T) (x y : Pt) : T x y ≤ y :=
  (p.inc le_top le_rfl).trans (p.left y).le

theorem Norm.zero (p : Norm T) (x : Pt) : T x ⊥ = ⊥ := bot_unique (p.leR _ _)

theorem Conorm.geL (p : Conorm S) (x y : Pt) : x ≤ S x y :=
  (p.unit x).ge.trans (p.inc le_rfl bot_le)

theorem Conorm.geR (p : Conorm S) (x y : Pt) : y ≤ S x y :=
  (p.left y).ge.trans (p.inc bot_le le_rfl)

theorem Conorm.one (p : Conorm S) (x : Pt) : S x ⊤ = ⊤ := top_unique (p.geR _ _)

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

theorem grid_unit (x : Pt) : grid ⊥ ⊤ x = x := by
  apply Subtype.ext
  change (0 : ℝ) + (1 - 0) * (x : ℝ) = x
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

noncomputable def part (F : Op) (a b : Pt) (x y : Pt) :=
  coord a b (F (grid a b x) (grid a b y))

theorem block.value (p : block F a b D)
    (l : a ≤ x) (r : x ≤ b) (u : a ≤ y) (v : y ≤ b) :
    F x y = grid a b (D (coord a b x) (coord a b y)) := by
  rw [← p,grid_coord l r,grid_coord u v]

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

theorem block.swap (p : block F a b D) (l : a ≤ x) (r : x ≤ b) (u : a ≤ y) (v : y ≤ b)
    (m : ∀ x y, D x y = D y x) : F x y = F y x := by
  rw [p.value l r u v,p.value u v l r,m]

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

theorem inc_from_right (m : ∀ x y, F x y = F y x) (p : ∀ x, Monotone (F x)) :
    inc2 F := by
  intro x y z w i j
  exact (p x j).trans ((m x w).le.trans ((p w i).trans (m w y).le))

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
noncomputable def crest (e x y : Pt) := if x = ⊤ ∨ y = ⊤ then ⊤ else lower e x y

theorem lower_uni (e : Pt) : Uni (lower e) e := minSide_uni max_conorm (max_below e)
theorem upper_uni (e : Pt) : Uni (upper e) e := maxSide_uni max_conorm (max_below e)
theorem lower_id (e : Pt) : idemp (lower e) := by
  intro x
  unfold lower minSide
  split <;> first | exact inf_idem x | exact sup_idem x

theorem upper_id (e : Pt) : idemp (upper e) := by
  intro x
  unfold upper maxSide
  split <;> first | exact inf_idem x | exact sup_idem x

theorem crest_left (e x : Pt) : crest e ⊤ x = ⊤ := ite_eq_left (Or.inl rfl)
theorem crest_right (e x : Pt) : crest e x ⊤ = ⊤ := ite_eq_left (Or.inr rfl)

theorem crest_open (e : Pt) (i : x < ⊤) (j : y < ⊤) : crest e x y = lower e x y :=
  ite_eq_right (not_or.mpr ⟨i.ne,j.ne⟩)

theorem lower_lt (e : Pt) (i : x < ⊤) (j : y < ⊤) : lower e x y < ⊤ := by
  unfold lower minSide
  split
  · exact max_lt i j
  exact inf_le_left.trans_lt i

theorem crest_uni (u : e < ⊤) : Uni (crest e) e := by
  have p := lower_uni e
  have m (x y : Pt) : crest e x y = crest e y x := by
    simp only [crest,or_comm,p.comm]
  refine ⟨⟨m,assoc_cases (P:=fun x => x = ⊤) m ?_ ?_,?_⟩,?_⟩
  · rintro _ rfl y z
    rw [crest_left,crest_left,crest_left]
  · intro x y z a b c
    have i := lt_of_le_of_ne le_top a
    have j := lt_of_le_of_ne le_top b
    have h := lt_of_le_of_ne le_top c
    rw [crest_open _ i j,crest_open _ j h,crest_open _ (lower_lt _ i j) h,
      crest_open _ i (lower_lt _ j h),p.assoc]
  · intro x y z t i j
    rcases (le_top : y ≤ ⊤).eq_or_lt with l|l
    · rw [l,crest_left]
      exact le_top
    rcases (le_top : t ≤ ⊤).eq_or_lt with h|h
    · rw [h,crest_right]
      exact le_top
    rw [crest_open e (i.trans_lt l) (j.trans_lt h),crest_open e l h]
    exact p.inc i j
  intro x
  rcases (le_top : x ≤ ⊤).eq_or_lt with l|l
  · rw [l,crest_left]
  rw [crest_open e l u,p.unit]

theorem crest_id (e : Pt) : idemp (crest e) := by
  intro x
  rcases (le_top : x ≤ ⊤).eq_or_lt with l|l
  · rw [l,crest_left]
  rw [crest_open _ l l,lower_id e x]

theorem crest_wc (u : e < ⊤) : weakC (crest e) e := by
  refine diag_cont (S:=(· ⊔ ·)) ?_ ?_ max_cont
  · intro x y i j
    rw [crest_open e (i.trans_lt u) (j.trans_lt u),lower,minSide_low (max_below e) i j]
  intro x y i j
  rcases (le_top : x ≤ ⊤).eq_or_lt with l|l
  · rw [l,crest_left,top_sup_eq]
  rcases (le_top : y ≤ ⊤).eq_or_lt with h|h
  · rw [h,crest_right,sup_top_eq]
  rw [crest_open _ l h,lower,minSide_high _ i j]

noncomputable def med (k : Pt) := saddle k (· ⊓ ·)
theorem med_null (k : Pt) : Null (med k) k := saddle_null min_norm (inf_idem k)
theorem med_cont (k : Pt) : cOp (med k) := saddle_cont k min_cont

theorem minmax_cd : CDl (· ⊓ ·) (· ⊔ ·) := fun _ _ _ _ => inf_sup_left _ _ _

theorem med_lower_cd (v : k < e) : CDl (med k) (lower e) :=
  minSide_cd min_norm (inf_idem _) max_conorm (max_below _) minmax_cd v (fun _ _ _ => rfl)

theorem med_upper_cd (v : e < k) : CDl (med k) (upper e) :=
  maxSide_cd min_norm (inf_idem _) max_conorm (max_below _) minmax_cd v

theorem med_lt (l : k < ⊤) (j : y < ⊤) (x : Pt) : med k x y < ⊤ :=
  max_lt (inf_le_left.trans_lt l) (inf_le_right.trans_lt j)

theorem med_crest_cd (i : k < e) (j : e < ⊤) : CDl (med k) (crest e) := by
  intro x y z h
  have l : y < ⊤ := lt_of_le_of_ne le_top (fun v => h.ne (by rw [v,crest_left]))
  have r : z < ⊤ := lt_of_le_of_ne le_top (fun v => h.ne (by rw [v,crest_right]))
  rw [crest_open _ l r,crest_open _ (med_lt (i.trans j) l _) (med_lt (i.trans j) r _)]
  exact med_lower_cd i x y z (lower_lt e l r)

theorem med_crest_fail (i : k < e) (j : e < ⊤) : ¬extLeft (med k) (crest e) := by
  intro h
  have p := h.scalar e ⊥ ⊤
  have t : med k e ⊥ = k := by
    rw [med,saddle_comm _ min_norm,saddle_cross min_norm bot_le i.le]
  have v : med k e ⊤ = e := ((med_null k).comm _ _).trans ((med_null k).atTop _ i.le)
  rw [crest_right,v,t,(crest_uni j).unit] at p
  exact i.ne p.symm

def claim_3 : Prop :=
  ∀ F k U e, Null F k → cOp F → Uni U e → idemp U → extLeft F U

theorem refute_claim_3 : ¬claim_3 := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  exact med_crest_fail i half_lt
    (h _ _ _ _ (med_null k) (med_cont k) (crest_uni half_lt) (crest_id _))

def claim_4 : Prop :=
  ∀ F k U e, Null F k → cOp F → inner k → Uni U e → inner e →
    weakC U e → U ⊤ ⊥ = ⊤ → CDl F U → extLeft F U

theorem refute_claim_4 : ¬claim_4 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  exact med_crest_fail i half_lt
    (h _ _ _ _ (med_null k) (med_cont k) ⟨l,i.trans half_lt⟩ (crest_uni half_lt) mid
      (crest_wc half_lt) (crest_left _ _) (med_crest_cd i half_lt))

noncomputable def sampleF (k a : Pt) := saddle k (highT a times)
noncomputable def sampleS (a : Pt) := highS a plusCut
noncomputable def sampleUp (e a : Pt) := maxSide e (sampleS a)
noncomputable def sampleDown (e a : Pt) := minSide e (sampleS a)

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

theorem sampleS_cd (l : k ≤ a) (v : a < ⊤) : CDl (sampleF k a) (sampleS a) :=
  saddle_cd (highT_norm v times_norm) ((highT_low l times k).trans (inf_idem _))
    (sampleS_conorm v) ((sampleS_low v).shrink l)
    (high_cd v times_norm plusCut_conorm product_cd)

theorem sampleUp_cd (i : e < k) (l : k ≤ a) (v : a < ⊤) :
    CDl (sampleF k a) (sampleUp e a) :=
  maxSide_cd (highT_norm v times_norm) ((highT_low l times k).trans (inf_idem _))
    (sampleS_conorm v) ((sampleS_low v).shrink l)
    (high_cd v times_norm plusCut_conorm product_cd) i

theorem sampleDown_cd (i : k < e) (l : e ≤ a) (v : a < ⊤) :
    CDl (sampleF k a) (sampleDown e a) :=
  minSide_cd (highT_norm v times_norm) ((highT_low (i.le.trans l) times k).trans (inf_idem _))
    (sampleS_conorm v) ((sampleS_low v).shrink l)
    (high_cd v times_norm plusCut_conorm product_cd) i (fun _ _ h => highT_low (h.trans l) _ _)

theorem sampleUp_data (l : e ≤ a) (v : a < ⊤) :
    Uni (sampleUp e a) e ∧ weakC (sampleUp e a) e ∧ isMax (sampleUp e a) e := by
  have w := (sampleS_low v).shrink l
  exact ⟨maxSide_uni (sampleS_conorm v) w,maxSide_wc w (sampleS_cont v),
    maxSide_type (sampleS_conorm v) w⟩

theorem sampleDown_data (l : e ≤ a) (v : a < ⊤) :
    Uni (sampleDown e a) e ∧ weakC (sampleDown e a) e ∧ isMin (sampleDown e a) e := by
  have w := (sampleS_low v).shrink l
  exact ⟨minSide_uni (sampleS_conorm v) w,minSide_wc w (sampleS_cont v),minSide_type _ _⟩

theorem sampleDown_bot (l : ⊥ < e) (a : Pt) : sampleDown e a ⊤ ⊥ = ⊥ :=
  (show sampleDown e a ⊤ ⊥ = ⊤ ⊓ ⊥ from ite_eq_right (fun w => l.not_ge w.2)).trans (inf_bot_eq _)

theorem sampleS_block (v : a < ⊤) : block (sampleS a) a ⊤ plusCut := highS_band v plusCut

theorem sampleUp_block (l : e ≤ a) (v : a < ⊤) : block (sampleUp e a) a ⊤ plusCut := by
  intro x y
  rw [sampleUp,maxSide_high ((sampleS_low v).shrink l)
    (l.trans (grid_mem le_top x).1) (l.trans (grid_mem le_top y).1),sampleS_block v]

theorem sampleDown_block (l : e ≤ a) (v : a < ⊤) : block (sampleDown e a) a ⊤ plusCut := by
  intro x y
  rw [sampleDown,minSide_high _ (l.trans (grid_mem le_top x).1)
    (l.trans (grid_mem le_top y).1),sampleS_block v]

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

theorem block.nondist (p : Null F k) (l : k ≤ a) (v : a < ⊤)
    (q : block U a ⊤ plusCut) : ¬extLeft F U := by
  intro m
  have b := grid_strict v half_lt
  rw [grid_right] at b
  have u : U ⊤ ⊤ = ⊤ := top_unique (by
    have z := q ⊤ ⊤
    rw [grid_right,plusCut_conorm.one,grid_right] at z
    exact z.ge)
  have i : F (grid a ⊤ half) ⊤ = grid a ⊤ half := (p.comm _ _).trans
    (p.atTop _ (l.trans (grid_mem le_top _).1))
  have r := m.scalar (grid a ⊤ half) ⊤ ⊤
  rw [u,i,q.saturates] at r
  exact b.ne r

def claim_5 : Prop :=
  ∀ F k U e, Null F k → cOp F → inner k → Uni U e → inner e →
    weakC U e → U ⊤ ⊥ = ⊥ → CDl F U → extLeft F U

theorem refute_claim_5 : ¬claim_5 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨a,j,v⟩ := exists_between half_lt
  have p := sampleF_null (i.trans j).le v
  have q := sampleDown_data j.le v
  exact (sampleDown_block j.le v).nondist p (i.trans j).le v
    (h _ _ _ _ p (sampleF_cont _ _) ⟨l,i.trans half_lt⟩ q.1 mid q.2.1
      (sampleDown_bot half_pos a) (sampleDown_cd i j.le v))

def claim_6 : Prop :=
  ∀ F k S, Zed F k → cOp F → Conorm S → cOp S → CDl F S → extLeft F S

theorem refute_claim_6 : ¬claim_6 := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  have p := sampleF_null i.le half_lt
  exact (sampleS_block half_lt).nondist p i.le half_lt
    (h _ _ _ p.relax (sampleF_cont _ _) (sampleS_conorm half_lt) (sampleS_cont half_lt)
      (sampleS_cd i.le half_lt))

def claim_7 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → isMax U e → weakC U e → CDl F U → extLeft F U

theorem refute_claim_7 : ¬claim_7 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨e,_,j⟩ := exists_between l
  have p := sampleF_null i.le half_lt
  have q := sampleUp_data (j.trans i).le half_lt
  exact (sampleUp_block (j.trans i).le half_lt).nondist p i.le half_lt
    (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 q.2.2 q.2.1 (sampleUp_cd j i.le half_lt))

def claim_8 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → isMin U e → weakC U e → CDl F U → extLeft F U

theorem refute_claim_8 : ¬claim_8 := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  obtain ⟨a,j,v⟩ := exists_between half_lt
  have p := sampleF_null (i.trans j).le v
  have q := sampleDown_data j.le v
  exact (sampleDown_block j.le v).nondist p (i.trans j).le v
    (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 q.2.2 q.2.1 (sampleDown_cd i j.le v))

theorem right_fail (p : Null F k) (l : k ≤ e) (u : Uni U e) (v : e < ⊤) :
    ¬extRightPrint F U := by
  intro h
  have a := h.scalar ⊤ ⊤ e
  rw [p.atTop _ le_top,p.atTop e l,u.unit,u.unit] at a
  exact v.ne a.symm

def claim_9 : Prop :=
  ∀ F k S, Zed F k → cOp F → Conorm S → cOp S → CDr F S → extRightPrint F S

theorem refute_claim_9 : ¬claim_9 := by
  intro h
  have p := med_null half
  have w : CDl (med half) (· ⊔ ·) :=
    saddle_cd min_norm (inf_idem _) max_conorm (max_below _) minmax_cd
  have b := (h _ _ _ p.relax (med_cont half) max_conorm max_cont
    ((cd_equiv p.comm).mp w)).scalar ⊤ ⊤ half
  rw [p.atTop _ le_top,p.atTop _ le_rfl,top_sup_eq,sup_idem] at b
  exact half_lt.ne b.symm

def claim_10 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → isMax U e → weakC U e →
    CDr F U → extRightPrint F U

theorem refute_claim_10 : ¬claim_10 := by
  intro h
  obtain ⟨e,_,i⟩ := exists_between half_pos
  have p := med_null half
  have r := h _ _ _ _ p.relax (med_cont half) (upper_uni e) (maxSide_type max_conorm (max_below e))
    (maxSide_wc (max_below e) max_cont) ((cd_equiv p.comm).mp (med_upper_cd i))
  have b := r.scalar ⊤ ⊤ half
  rw [p.atTop _ le_top,p.atTop _ le_rfl,upper_id e half,upper,
    maxSide_above _ (i.trans half_lt),top_sup_eq] at b
  exact half_lt.ne b.symm

def claim_11 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → isMin U e → weakC U e →
    CDr F U → extRightPrint F U

theorem refute_claim_11 : ¬claim_11 := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  have p := med_null k
  exact right_fail p i.le (lower_uni half) half_lt
    (h _ _ _ _ p.relax (med_cont k) (lower_uni half) (minSide_type _ _)
      (minSide_wc (max_below half) max_cont) ((cd_equiv p.comm).mp (med_lower_cd i)))

def cNorm (T : Op) := Norm T ∧ cOp T
def cConorm (S : Op) := Conorm S ∧ cOp S
def nilCo (S : Op) := cConorm S ∧ ∀ x, inner x → ∃ n : ℕ, 0 < n ∧ (S x)^[n] ⊥ = ⊤
def strictNorm (T : Op) := cNorm T ∧ ∀ x, ⊥ < x → StrictMono (T x)

def jointGenerator (S T : Op) :=
  nilCo S ∧ strictNorm T ∧ ∃ s : Fz, StrictMono s ∧ Continuous s ∧ s ⊥ = ⊥ ∧ s ⊤ = ⊤ ∧
    (∀ x y, s (S x y) = plusCut (s x) (s y)) ∧
    (∀ x y, s (T x y) = times (s x) (s y))

def flatCross (F : Op) (k : Pt) :=
  ∀ x y, x ⊓ y ≤ k → k ≤ x ⊔ y → F x y = k

def lowCross (F : Op) (e k : Pt) :=
  ∀ x y, x ⊓ y ≤ e → e ≤ x ⊔ y → x ⊔ y ≤ k → F x y = x ⊔ y

def highCross (F : Op) (k e : Pt) :=
  ∀ x y, k ≤ x ⊓ y → x ⊓ y < e → e < x ⊔ y → F x y = x ⊓ y

def threeLow (F : Op) (e k : Pt) :=
  ∃ S₁ S₂ T : Op, cConorm S₁ ∧ cConorm S₂ ∧ cNorm T ∧
    block F ⊥ e S₁ ∧ block F e k S₂ ∧ block F k ⊤ T ∧ lowCross F e k ∧ flatCross F k

def threeHigh (F : Op) (k e : Pt) :=
  ∃ S₁ T₁ T₂ : Op, cConorm S₁ ∧ cNorm T₁ ∧ cNorm T₂ ∧
    block F ⊥ k S₁ ∧ block F k e T₁ ∧ block F e ⊤ T₂ ∧ flatCross F k ∧ highCross F k e

def fourLow (F : Op) (e k a : Pt) (T : Op) :=
  ∃ S₁ S₂ T₁ : Op, cConorm S₁ ∧ cConorm S₂ ∧ cNorm T₁ ∧ block F ⊥ e S₁ ∧
    block F e k S₂ ∧ block F k a T₁ ∧ block F a ⊤ T ∧ lowCross F e k ∧
    (∀ x y, k ≤ x ⊓ y → x ⊓ y ≤ a → a ≤ x ⊔ y → F x y = x ⊓ y) ∧ flatCross F k

def fourHigh (F : Op) (k e a : Pt) (T : Op) :=
  ∃ S₁ T₁ T₂ : Op, cConorm S₁ ∧ cNorm T₁ ∧ cNorm T₁ ∧ block F ⊥ k S₁ ∧
    block F k e T₁ ∧ block F e a T₂ ∧ block F a ⊤ T ∧ flatCross F k ∧
    highCross F k e ∧ highCross F e a

noncomputable def topFormula (a : Pt) (S : Op) (x y : Pt) :=
  if a ≤ x ∧ a ≤ y then scaled a S x y else x ⊔ y

noncomputable def formula37 (e a : Pt) (S : Op) (x y : Pt) :=
  if x ≤ e ∧ y ≤ e then x ⊓ y else topFormula a S x y

noncomputable def formula316 (e a : Pt) (S : Op) (x y : Pt) :=
  if x ≤ e ∨ y ≤ e then x ⊓ y else topFormula a S x y

noncomputable def formula318 (e x y : Pt) :=
  if x ≤ e ∧ y ≤ e then x ⊓ y else if e ≤ x ∧ e ≤ y then x ⊔ y
  else if (x = ⊤ ∧ y ≠ ⊥) ∨ (x ≠ ⊥ ∧ y = ⊤) then ⊤ else x ⊓ y

def conjCases (F U : Op) (k e : Pt) :=
  (k < e ∧ U = lower e ∧ threeHigh F k e) ∨
  (k < e ∧ ∃ a S T, e ≤ a ∧ a < ⊤ ∧ U = formula316 e a S ∧ fourHigh F k e a T ∧
    jointGenerator S T) ∨
  (e < k ∧ U = formula318 e ∧ threeLow F e k)

def disjCases (F U : Op) (k e : Pt) :=
  (e < k ∧ U = upper e ∧ threeLow F e k) ∨
  (e < k ∧ ∃ a S T, k ≤ a ∧ a < ⊤ ∧ U = formula37 e a S ∧ fourLow F e k a T ∧
    jointGenerator S T) ∨
  (k < e ∧ U = crest e ∧ threeHigh F k e)

theorem formula316_fails (u : Uni U e) (l : e < ⊤) (a : Pt) (S : Op) :
    U ≠ formula316 e a S := by
  intro b
  have p := u.left ⊤
  rw [b,formula316,ite_eq_left (Or.inl le_rfl),inf_top_eq] at p
  exact l.ne p

def claim_12 : Prop :=
  ∀ F k U e, Null F k → cOp F → inner k → Uni U e → inner e → weakC U e →
    U ⊤ ⊥ = ⊥ → (CDl F U ↔ conjCases F U k e)

theorem refute_claim_12 : ¬claim_12 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨a,j,v⟩ := exists_between half_lt
  have p := sampleF_null (i.trans j).le v
  have q := sampleDown_data j.le v
  have r := (h _ _ _ _ p (sampleF_cont _ _) ⟨l,i.trans half_lt⟩ q.1 mid q.2.1
    (sampleDown_bot half_pos a)).mp (sampleDown_cd i j.le v)
  rcases r with ⟨_,h,_⟩ | ⟨_,b,S,_,_,_,h,_⟩ | ⟨h,_⟩
  · exact (sampleDown_block j.le v).nonId v (h.symm ▸ lower_id half)
  · exact formula316_fails q.1 half_lt b S h
  exact i.asymm h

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

def pattern42 (F : Op) (k : Pt) :=
  neutralBlock F ⊥ k ⊥ ∧ neutralBlock F k ⊤ ⊤ ∧
    ∀ x y, cross k x y → F x y = k

def pattern43 (F : Op) (e k : Pt) :=
  neutralBlock F ⊥ e ⊥ ∧ regularOn F e k e k ∧ regularOn F ⊥ e e k ∧
    (∀ x, x ∈ Icc e k → F ⊥ x = x ∧ F x e = x) ∧
    (∀ x y, x ∈ Icc e k → y ≤ e → F x y = x ⊔ y) ∧ neutralBlock F k ⊤ ⊤ ∧
    ∀ x y, cross k x y → F x y = k

def pattern44 (F : Op) (k e : Pt) :=
  neutralBlock F ⊥ k ⊥ ∧ regularOn F k e k e ∧ regularOn F e ⊤ k e ∧
    (∀ x, x ∈ Icc k e → F ⊤ x = x ∧ F x e = x) ∧
    (∀ x y, x ∈ Icc k e → e ≤ y → F x y = x ⊓ y) ∧ neutralBlock F e ⊤ ⊤ ∧
    ∀ x y, cross k x y → F x y = k

def conormCases (F S : Op) (k : Pt) :=
  exclusive (S = (· ⊔ ·)) (∃ a, k ≤ a ∧ a < ⊤ ∧ S = topFormula a plusCut ∧
    pattern42 F k ∧ rawTop F a)

def maxCases (F U : Op) (k e : Pt) :=
  e < k ∧ exclusive (U = upper e ∧ pattern43 F e k)
    (∃ a S T, k ≤ a ∧ a < ⊤ ∧ U = formula37 e a S ∧ jointGenerator S T ∧
      pattern43 F e k ∧ rawTop F a)

def minCases (F U : Op) (k e : Pt) :=
  k < e ∧ exclusive (U = lower e ∧ pattern44 F k e)
    (∃ a S T, e ≤ a ∧ a < ⊤ ∧ U = formula316 e a S ∧ jointGenerator S T ∧
      pattern44 F k e ∧ rawTop F a)

theorem rawTop_impossible (l : ⊥ < a) (u : a < ⊤) : ¬rawTop F a := by
  intro p
  obtain ⟨m,v⟩ := p a a le_rfl le_rfl
  have j := m.1.trans v.le
  have h := mul_lt_mul_of_pos_left (show (a : ℝ) < 1 from u) (show 0 < (a : ℝ) from l)
  rw [mul_one] at h
  exact h.not_ge j

def claim_13 : Prop :=
  ∀ F k S, Zed F k → cOp F → Conorm S → cOp S → (CDl F S ↔ conormCases F S k)

theorem refute_claim_13 : ¬claim_13 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  have p := sampleF_null i.le half_lt
  have b := (h _ _ _ p.relax (sampleF_cont _ _) (sampleS_conorm half_lt) (sampleS_cont half_lt)).mp
    (sampleS_cd i.le half_lt)
  rcases b with ⟨j,_⟩ | ⟨⟨a,t,v,_,_,w⟩,_⟩
  · exact (sampleS_block half_lt).nonId half_lt (by rw [j]; exact fun x => sup_idem x)
  exact rawTop_impossible (l.trans_le t) v w

def claim_14 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → isMax U e → weakC U e →
    (CDl F U ↔ maxCases F U k e)

theorem refute_claim_14 : ¬claim_14 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨e,_,j⟩ := exists_between l
  have p := sampleF_null i.le half_lt
  have q := sampleUp_data (j.trans i).le half_lt
  have b := (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 q.2.2 q.2.1).mp
    (sampleUp_cd j i.le half_lt)
  rcases b.2 with ⟨⟨v,_⟩,_⟩ | ⟨⟨a,_,_,t,v,_,_,_,w⟩,_⟩
  · exact (sampleUp_block (j.trans i).le half_lt).nonId half_lt (v.symm ▸ upper_id e)
  exact rawTop_impossible (l.trans_le t) v w

def claim_15 : Prop :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → inner e → isMin U e → weakC U e →
    (CDl F U ↔ minCases F U k e)

theorem refute_claim_15 : ¬claim_15 := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  obtain ⟨a,j,v⟩ := exists_between half_lt
  have p := sampleF_null (i.trans j).le v
  have q := sampleDown_data j.le v
  have b := (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 mid q.2.2 q.2.1).mp
    (sampleDown_cd i j.le v)
  rcases b.2 with ⟨⟨r,_⟩,_⟩ | ⟨⟨t,S,_,_,_,r,_⟩,_⟩
  · exact (sampleDown_block j.le v).nonId v (r.symm ▸ lower_id half)
  exact formula316_fails q.1 half_lt t S r

theorem cOp.map (h : cOp D) {X : Type} [TopologicalSpace X] {u v : X → Pt}
    (m : Continuous u) (n : Continuous v) : Continuous fun x => D (u x) (v x) :=
  (show Continuous (fun w : Pt × Pt => D w.1 w.2) from h).comp (m.prodMk n)

theorem cOp.diag (h : cOp D) : Continuous (fun x => D x x) := h.map continuous_id continuous_id

theorem closed_top {s : Set Pt} (p : IsClosed s) (q : ∀ x : Pt, x < ⊤ → x ∈ s) : ⊤ ∈ s := by
  have w : Ico (⊥ : Pt) ⊤ ⊆ s := fun x h => q _ h.2
  have l := (closure_mono w).trans p.closure_subset
  rw [closure_Ico bot_ne_top] at l
  exact l ⟨bot_le,le_rfl⟩

theorem closed_down {s : Set Pt} (p : IsClosed s) (v : a < ⊤)
    (q : ∀ x : Pt, a < x → x ∈ s) : a ∈ s := by
  have w : Ioc a ⊤ ⊆ s := fun x h => q _ h.1
  have l := (closure_mono w).trans p.closure_subset
  rw [closure_Ioc v.ne] at l
  exact l ⟨le_rfl,le_top⟩

theorem Conorm.span (u : Conorm S) (v : cOp S) (i : x ≤ y) : ∃ z, S x z = y := by
  obtain ⟨z,_,h⟩ := intermediate_value_Icc (a:=⊥) (b:=⊤) bot_le (v.fixL x).continuousOn
    (show S x ⊥ ≤ y ∧ y ≤ S x ⊤ by rw [u.unit,u.one]; exact ⟨i,le_top⟩)
  exact ⟨z,h⟩

theorem Norm.span (u : Norm T) (v : cOp T) (i : y ≤ x) : ∃ z, T x z = y := by
  obtain ⟨z,_,h⟩ := intermediate_value_Icc (a:=⊥) (b:=⊤) bot_le (v.fixL x).continuousOn
    (show T x ⊥ ≤ y ∧ y ≤ T x ⊤ by rw [u.zero,u.unit]; exact ⟨bot_le,i⟩)
  exact ⟨z,h⟩

theorem Conorm.same (u : Conorm S) (v : cOp S) (h : S x x = x) (l : x ≤ y) :
    S x y = y := by
  obtain ⟨z,rfl⟩ := u.span v l
  rw [← u.assoc,h]

theorem Norm.same (u : Norm T) (v : cOp T) (h : T x x = x) (l : y ≤ x) :
    T x y = y := by
  obtain ⟨z,rfl⟩ := u.span v l
  rw [← u.assoc,h]

theorem Conorm.basic (u : Conorm S) (v : cOp S) (h : ∀ x, x ≤ a → S x x = x) :
    basicBelow S a := by
  intro x y i
  rcases le_total x y with j|j
  · rw [u.same v (h _ i) j,sup_eq_right.mpr j]
  rw [u.comm,u.same v (h _ (j.trans i)) j,sup_eq_left.mpr j]

theorem conorm_max (u : Conorm S) (h : idemp S) : S = (· ⊔ ·) := by
  funext x y
  exact le_antisymm ((u.inc le_sup_left le_sup_right).trans (h _).le) (sup_le (u.geL _ _) (u.geR _ _))

def grows (S : Op) := ∀ x, inner x → x < S x x

theorem grows.step (p : grows S) (u : Conorm S) (v : cOp S) (i : x < ⊤)
    (j : ⊥ < y) : x < S x y := by
  by_contra! h
  have k : IsClosed {t | S x t = x} := isClosed_eq (v.fixL x) continuous_const
  obtain ⟨t,h1,h2⟩ := k.isCompact.exists_isGreatest ⟨y,le_antisymm h (u.geL _ _)⟩
  change S x t = x at h1
  have a : ⊥ < t := j.trans_le (h2 (a:=y) (le_antisymm h (u.geL _ _)))
  have b : t < ⊤ := ((u.geR _ _).trans h1.le).trans_lt i
  apply (p t ⟨a,b⟩).not_ge
  apply h2
  change S x (S t t) = x
  rw [← u.assoc,h1,h1]

theorem grows.strict (p : grows S) (u : Conorm S) (v : cOp S) (i : S x y < ⊤)
    (j : y < z) : S x y < S x z := by
  obtain ⟨w,h⟩ := u.span v j.le
  have k : ⊥ < w := lt_of_le_of_ne bot_le (fun l => j.ne (by rw [← h,← l,u.unit]))
  rw [← h,← u.assoc]
  exact p.step u v i k

theorem cd_saturates (p : grows S) (u : Conorm S) (v : cOp S) (q : Norm T)
    (w : cOp T) (d : CDl T S) : ∃ x : Pt, x < ⊤ ∧ S x x = ⊤ := by
  by_contra! h
  have c := isClosed_eq ((w.fixL half).comp v.diag) (v.map (w.fixL half) (w.fixL half))
  have b : T half (S ⊤ ⊤) = S (T half ⊤) (T half ⊤) :=
    closed_top c (fun x i => d half x x (lt_of_le_of_ne le_top (h x i)))
  rw [u.one,q.unit] at b
  exact (p half mid).ne b

noncomputable def multS (S : Op) (x : Pt) (n : ℕ) := (S x)^[n] ⊥

theorem mult_zero (S : Op) (x : Pt) : multS S x 0 = ⊥ := rfl
theorem mult_succ (S : Op) (x : Pt) (n : ℕ) :
    multS S x (n+1) = S x (multS S x n) := Function.iterate_succ_apply' _ _ _

theorem Conorm.mult_one (u : Conorm S) (x : Pt) : multS S x 1 = x :=
  u.unit x

theorem Conorm.mult_two (u : Conorm S) (x : Pt) : multS S x 2 = S x x :=
  (mult_succ _ _ 1).trans (congrArg (S x) (u.mult_one x))

theorem Conorm.mult_add (u : Conorm S) (x : Pt) (m n : ℕ) :
    multS S x (m+n) = S (multS S x m) (multS S x n) := by
  induction m with
  | zero => rw [zero_add,mult_zero,u.left]
  | succ m ih => rw [Nat.succ_add,mult_succ,ih,← u.assoc,mult_succ S x m]

theorem Conorm.mult_mul (u : Conorm S) (x : Pt) (m n : ℕ) :
    multS S x (m*n) = multS S (multS S x n) m := by
  induction m with
  | zero => rw [zero_mul,mult_zero,mult_zero]
  | succ m ih => rw [Nat.succ_mul,u.mult_add,ih,mult_succ _ _ m,u.comm]

theorem Conorm.mult_mono (u : Conorm S) (x : Pt) : Monotone (multS S x) :=
  monotone_nat_of_le_succ fun n => (u.geR _ _).trans (mult_succ S x n).ge

theorem Conorm.mult_inc (u : Conorm S) (i : x ≤ y) (n : ℕ) : multS S x n ≤ multS S y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [mult_succ,mult_succ]; exact u.inc i ih

structure ArchCo (S : Op) : Prop where
  rule : Conorm S
  cont : cOp S
  growth : grows S
  sat : ∃ x : Pt, x < ⊤ ∧ S x x = ⊤

theorem ArchCo.strict_step (p : ArchCo S) (h : ⊥ < x) {m n : ℕ}
    (l : multS S x m < ⊤) (i : m < n) : multS S x m < multS S x n := by
  refine lt_of_lt_of_le ?_ (p.rule.mult_mono x (Nat.succ_le_of_lt i))
  rw [mult_succ,p.rule.comm]
  exact p.growth.step p.rule p.cont l h

theorem ArchCo.hits (p : ArchCo S) (h : ⊥ < x) : ∃ n : ℕ, multS S x n = ⊤ := by
  let b := ⨆ n, multS S x n
  have u (n : ℕ) : multS S x n ≤ b := le_iSup _ n
  have c : IsClosed {y | S x y ≤ b} := isClosed_le (p.cont.fixL _) continuous_const
  have r (n : ℕ) : S x (multS S x n) ≤ b := (mult_succ _ _ n).ge.trans (u _)
  obtain ⟨t,ht,hi⟩ := c.isCompact.exists_isGreatest ⟨_,r 0⟩
  have k : b ≤ t := iSup_le fun n => hi (r n)
  have l : b = ⊤ := by
    by_contra a
    have z := p.growth.step p.rule p.cont (lt_of_le_of_ne le_top a) h
    exact z.not_ge ((p.rule.comm _ _).le.trans ((p.rule.inc le_rfl k).trans ht))
  obtain ⟨z,v,w⟩ := p.sat
  obtain ⟨n,a⟩ := lt_iSup_iff.mp (v.trans_eq l.symm)
  exact ⟨n+n,top_unique (w.ge.trans ((p.rule.inc a.le a.le).trans (p.rule.mult_add x n n).ge))⟩

theorem ArchCo.nil (p : ArchCo S) : nilCo S := by
  refine ⟨⟨p.rule,p.cont⟩,?_⟩
  intro x h
  obtain ⟨n,i⟩ := p.hits h.1
  refine ⟨n,Nat.pos_of_ne_zero ?_,i⟩
  rintro rfl
  exact bot_ne_top i

theorem ArchCo.hasRoot (p : ArchCo S) (x : Pt) : ∃ t, S t t = x := by
  obtain ⟨t,_,h⟩ := intermediate_value_Icc (a:=⊥) (b:=⊤) bot_le p.cont.diag.continuousOn
    (show S ⊥ ⊥ ≤ x ∧ x ≤ S ⊤ ⊤ by rw [p.rule.left,p.rule.one]; exact ⟨bot_le,le_top⟩)
  exact ⟨t,h⟩

noncomputable def ArchCo.root (p : ArchCo S) (n : ℕ) : Pt :=
  Nat.rec half (fun _ x => Classical.choose (p.hasRoot x)) n

theorem ArchCo.root_zero (p : ArchCo S) : p.root 0 = half := rfl

theorem ArchCo.root_next (p : ArchCo S) (n : ℕ) :
    S (p.root (n+1)) (p.root (n+1)) = p.root n :=
  Classical.choose_spec (p.hasRoot _)

theorem ArchCo.root_inner (p : ArchCo S) (n : ℕ) : inner (p.root n) := by
  induction n with
  | zero => exact mid
  | succ n ih =>
    have q := p.root_next n
    refine ⟨lt_of_le_of_ne bot_le ?_,((p.rule.geL _ _).trans q.le).trans_lt ih.2⟩
    intro l
    rw [← l,p.rule.left] at q
    exact ih.1.ne q

noncomputable def ArchCo.point (p : ArchCo S) (n m : ℕ) := multS S (p.root n) m

theorem ArchCo.refine_point (p : ArchCo S) (n m j : ℕ) :
    p.point (n+j) (m * 2^j) = p.point n m := by
  induction j with
  | zero => rw [pow_zero,mul_one,Nat.add_zero]
  | succ j ih =>
    rw [pow_succ,← mul_assoc,Nat.add_succ]
    unfold ArchCo.point at *
    rw [p.rule.mult_mul,p.rule.mult_two,p.root_next,ih]

theorem ArchCo.reference (p : ArchCo S) (n : ℕ) : p.point n (2^n) = half := by
  simpa only [zero_add,one_mul,ArchCo.point,p.root_zero,p.rule.mult_one]
    using p.refine_point 0 1 n

theorem ArchCo.root_limit (p : ArchCo S) : Tendsto p.root atTop (𝓝 ⊥) := by
  apply tendsto_order.mpr
  refine ⟨fun y h => (not_lt_of_ge bot_le h).elim,?_⟩
  intro y h
  obtain ⟨m,w⟩ := p.hits h
  filter_upwards [eventually_ge_atTop m] with n hn
  by_contra! v
  have i : m ≤ 2^n := hn.trans Nat.lt_two_pow_self.le
  have l := w.ge.trans ((p.rule.mult_inc v m).trans (p.rule.mult_mono (p.root n) i))
  exact half_lt.not_ge (l.trans (p.reference n).le)

theorem ArchCo.small (p : ArchCo S) (i : x < y) :
    ∀ᶠ n in atTop, S x (S (p.root n) (p.root n)) < y := by
  have l := ((p.cont.fixL x).comp p.cont.diag).continuousAt.tendsto.comp p.root_limit
  change Tendsto (fun n => S x (S (p.root n) (p.root n))) atTop (𝓝 (S x (S ⊥ ⊥))) at l
  rw [p.rule.left,p.rule.unit] at l
  exact l.eventually (eventually_lt_nhds i)

noncomputable def mesh (n : ℕ) : ℝ := (1/2 : ℝ)^n
noncomputable def ratio (n m : ℕ) : ℝ := m * mesh n

theorem mesh_pos (n : ℕ) : 0 < mesh n := pow_pos (by norm_num) _
theorem mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem ratio_mono (n : ℕ) : StrictMono (ratio n) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (mesh_pos n)

theorem ratio_add (n m l : ℕ) : ratio n (m+l) = ratio n m + ratio n l := by
  simp only [ratio,Nat.cast_add,add_mul]

theorem ratio_next (n m : ℕ) : ratio n (m+1) = ratio n m + mesh n := by
  rw [ratio_add]
  simp only [ratio,Nat.cast_one,one_mul]

theorem ratio_refine (n m j : ℕ) : ratio (n+j) (m * 2^j) = ratio n m := by
  simp only [ratio,mesh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  calc
    _ = (m : ℝ) * (1/2:ℝ)^n * (2 * (1/2:ℝ))^j := by rw [mul_pow]; ring
    _ = _ := by norm_num

theorem ArchCo.compare (p : ArchCo S) {n m l j : ℕ}
    (u : p.point n m ≤ p.point l j) (v : p.point n m < ⊤) :
    ratio n m ≤ ratio l j := by
  rw [← ratio_refine n m l,← ratio_refine l j n,add_comm l n]
  rw [← p.refine_point n m l,← p.refine_point l j n,add_comm l n] at u
  rw [← p.refine_point n m l] at v
  apply (ratio_mono _).monotone
  by_contra! h
  have w := (p.rule.mult_mono (p.root (n+l)) h.le).trans_lt v
  exact (p.strict_step (p.root_inner _).1 w h).not_ge u

def ArchCo.valid (p : ArchCo S) (x : Pt) (n m : ℕ) :=
  p.point n m ≤ x ∧ p.point n m < ⊤

theorem ArchCo.valid_zero (p : ArchCo S) (x : Pt) (n : ℕ) : p.valid x n 0 :=
  ⟨bot_le,bot_lt_top⟩

theorem ArchCo.bound (p : ArchCo S) (x : Pt) (n : ℕ) : ∃ m, ¬p.valid x n (m+1) := by
  obtain ⟨m,h⟩ := p.hits (p.root_inner n).1
  exact ⟨m,fun v => v.2.not_ge (h.ge.trans (p.rule.mult_mono _ (Nat.le_succ m)))⟩

noncomputable def ArchCo.index (p : ArchCo S) (n : ℕ) (x : Pt) : ℕ :=
  Nat.find (p.bound x n)

theorem ArchCo.miss (p : ArchCo S) (n : ℕ) (x : Pt) :
    ¬p.valid x n (p.index n x + 1) := Nat.find_spec (p.bound x n)

theorem ArchCo.hit (p : ArchCo S) (n : ℕ) (x : Pt) :
    p.valid x n (p.index n x) := by
  generalize h : p.index n x = m
  cases m with
  | zero => exact p.valid_zero x n
  | succ m =>
    by_contra t
    have r : p.index n x ≤ m := Nat.find_min' (p.bound x n) t
    rw [h] at r
    exact (Nat.not_succ_le_self m) r

theorem ArchCo.next (p : ArchCo S) (n : ℕ) (x : Pt) :
    x ≤ p.point n (p.index n x + 1) :=
  le_of_not_gt fun h => p.miss n x ⟨h.le,h.trans_le le_top⟩

theorem ArchCo.next_lt (p : ArchCo S) (n : ℕ) (i : x < ⊤) :
    x < p.point n (p.index n x + 1) :=
  lt_of_not_ge fun h => p.miss n x ⟨h,h.trans_lt i⟩

def ArchCo.weights (p : ArchCo S) (x : Pt) : Set ℝ :=
  {r | ∃ n m, p.valid x n m ∧ r = ratio n m}

noncomputable def ArchCo.weight (p : ArchCo S) (x : Pt) := sSup (p.weights x)

theorem ArchCo.wne (p : ArchCo S) (x : Pt) : (p.weights x).Nonempty :=
  ⟨_,0,0,p.valid_zero _ _,rfl⟩

theorem ArchCo.wbdd (p : ArchCo S) (x : Pt) : BddAbove (p.weights x) := by
  refine ⟨ratio 0 (p.index 0 x + 1),?_⟩
  rintro _ ⟨n,m,i,rfl⟩
  exact p.compare (i.1.trans (p.next 0 x)) i.2

theorem ArchCo.weight_upper (p : ArchCo S) {n m : ℕ} (i : x ≤ p.point n m) :
    p.weight x ≤ ratio n m := by
  apply csSup_le (p.wne x)
  rintro _ ⟨u,v,l,rfl⟩
  exact p.compare (l.1.trans i) l.2

theorem ArchCo.weight_lower (p : ArchCo S) {n m : ℕ} (h : p.valid x n m) :
    ratio n m ≤ p.weight x :=
  le_csSup (p.wbdd _) ⟨_,_,h,rfl⟩

theorem ArchCo.weight_exact (p : ArchCo S) {n m : ℕ} (i : p.point n m < ⊤) :
    p.weight (p.point n m) = ratio n m :=
  le_antisymm (p.weight_upper le_rfl) (p.weight_lower ⟨le_rfl,i⟩)

theorem ArchCo.weight_zero (p : ArchCo S) : p.weight ⊥ = 0 := by
  have w := p.weight_exact (n:=0) (m:=0) bot_lt_top
  simpa only [ArchCo.point,mult_zero,ratio,Nat.cast_zero,zero_mul] using w

theorem ArchCo.weight_lo (p : ArchCo S) (n : ℕ) (x : Pt) :
    ratio n (p.index n x) ≤ p.weight x := p.weight_lower (p.hit n x)

theorem ArchCo.weight_hi (p : ArchCo S) (n : ℕ) (x : Pt) :
    p.weight x ≤ ratio n (p.index n x) + mesh n :=
  (p.weight_upper (p.next n x)).trans (ratio_next _ _).le

theorem ArchCo.point_add (p : ArchCo S) (n m j : ℕ) :
    p.point n (m+j) = S (p.point n m) (p.point n j) := p.rule.mult_add _ _ _

theorem ArchCo.jump (p : ArchCo S) (n : ℕ) (x : Pt) :
    p.point n (p.index n x + 2) ≤ S x (S (p.root n) (p.root n)) := by
  rw [p.point_add]
  exact p.rule.inc (p.hit _ _).1 (p.rule.mult_two _).le

theorem ArchCo.weight_strict (p : ArchCo S) : StrictMono p.weight := by
  intro x y l
  obtain ⟨n,h⟩ := (p.small l).exists
  have v := (p.jump n x).trans_lt h
  have u : p.valid y n (p.index n x + 2) := ⟨v.le,v.trans_le le_top⟩
  exact (p.weight_upper (p.next n x)).trans_lt
    ((ratio_mono n (show p.index n x + 1 < p.index n x + 2 from Nat.lt_succ_self _)).trans_le
      (p.weight_lower u))

theorem ArchCo.weight_pos (p : ArchCo S) : 0 < p.weight ⊤ :=
  p.weight_zero.ge.trans_lt (p.weight_strict bot_lt_top)

theorem ArchCo.dense_points (p : ArchCo S) (v : x < y) :
    ∃ n m, x < p.point n m ∧ p.point n m < y := by
  obtain ⟨n,h⟩ := (p.small v).exists
  exact ⟨n,_,p.next_lt n (v.trans_le le_top),
    (p.rule.mult_mono _ (Nat.le_succ _)).trans_lt ((p.jump n x).trans_lt h)⟩

theorem ArchCo.weight_cont (p : ArchCo S) : Continuous p.weight := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b h
    rcases lt_or_ge b 0 with i|i
    · exact Eventually.of_forall fun t =>
        i.trans_le (p.weight_zero.ge.trans (p.weight_strict.monotone bot_le))
    obtain ⟨n,u⟩ := (mesh_limit.eventually (eventually_lt_nhds
      (show 0 < (p.weight x - b)/2 by linarith))).exists
    have v := p.weight_hi n x
    have t := p.hit n x
    cases w : p.index n x with
    | zero =>
      rw [w,ratio,Nat.cast_zero,zero_mul] at v
      linarith
    | succ m =>
      rw [w,ratio_next] at v
      rw [w] at t
      have g := p.strict_step (p.root_inner n).1
        ((p.rule.mult_mono _ (Nat.le_succ m)).trans_lt t.2) (Nat.lt_succ_self m)
      have k : p.point n m < x := g.trans_le t.1
      filter_upwards [eventually_gt_nhds k] with y a
      apply lt_of_lt_of_le _ (p.weight_strict.monotone a.le)
      rw [p.weight_exact (k.trans_le le_top)]
      linarith
  intro b h
  rcases (le_top : x ≤ ⊤).eq_or_lt with i|i
  · exact Eventually.of_forall fun t => (p.weight_strict.monotone (le_top.trans i.ge)).trans_lt h
  obtain ⟨n,u⟩ := (mesh_limit.eventually (eventually_lt_nhds (sub_pos.mpr h))).exists
  filter_upwards [eventually_lt_nhds (p.next_lt n i)] with y a
  refine (p.weight_upper a.le).trans_lt ?_
  rw [ratio_next]
  linarith [p.weight_lo n x]

theorem le_of_mesh {x y : ℝ} (w : ∀ n : ℕ, x ≤ y + 2 * mesh n) : x ≤ y := by
  by_contra! h
  obtain ⟨n,l⟩ := (mesh_limit.eventually
    (eventually_lt_nhds (show 0 < (x-y)/2 by linarith))).exists
  linarith [w n]

theorem ArchCo.add_le (p : ArchCo S) (x y : Pt) :
    p.weight (S x y) ≤ p.weight x + p.weight y := by
  apply le_of_mesh
  intro n
  have l := p.rule.inc (p.next n x) (p.next n y)
  rw [← p.point_add] at l
  refine (p.weight_upper l).trans ?_
  rw [ratio_add,ratio_next,ratio_next]
  linarith [p.weight_lo n x,p.weight_lo n y]

theorem ArchCo.add_of_lt (p : ArchCo S) (h : S x y < ⊤) :
    p.weight (S x y) = p.weight x + p.weight y := by
  refine le_antisymm (p.add_le _ _) (le_of_mesh ?_)
  intro n
  have l := p.rule.inc (p.hit n x).1 (p.hit n y).1
  rw [← p.point_add] at l
  have w := p.weight_lower ⟨l,l.trans_lt h⟩
  rw [ratio_add] at w
  linarith [p.weight_hi n x,p.weight_hi n y]

theorem ArchCo.weight_add (p : ArchCo S) (x y : Pt) :
    p.weight (S x y) = min (p.weight x + p.weight y) (p.weight ⊤) := by
  rcases (le_top : S x y ≤ ⊤).eq_or_lt with i|i
  · rw [i,min_eq_right ((congrArg p.weight i).ge.trans (p.add_le x y))]
  rw [min_eq_left ((p.add_of_lt i).ge.trans (p.weight_strict.monotone i.le)),p.add_of_lt i]

theorem ArchCo.ident (p : ArchCo S) {f g : Pt → ℝ} (u : Continuous f) (v : Continuous g)
    (l : ∀ n m, p.point n m < ⊤ → f (p.point n m) = g (p.point n m)) (x : Pt) :
    f x = g x := by
  have h : IsClosed {y | y ≤ x ∧ f y = g y} := isClosed_Iic.inter (isClosed_eq u v)
  obtain ⟨y,hy,m⟩ := h.isCompact.exists_isGreatest ⟨⊥,bot_le,l 0 0 bot_lt_top⟩
  rcases hy.1.eq_or_lt with i|i
  · exact i ▸ hy.2
  obtain ⟨n,t,a,b⟩ := p.dense_points i
  exact (a.not_ge (m (a:=p.point n t) ⟨b.le,l n t (b.trans_le le_top)⟩)).elim

theorem ArchCo.weight_times_many (p : ArchCo S) (q : Norm T) (d : CDl T S)
    (x : Pt) (n m : ℕ) (h : p.point n m < ⊤) :
    p.weight (T x (p.point n m)) = m * p.weight (T x (p.root n)) := by
  induction m with
  | zero =>
    change p.weight (T x ⊥) = ((0 : ℕ) : ℝ) * _
    rw [q.zero,p.weight_zero,Nat.cast_zero,zero_mul]
  | succ m ih =>
    have l : p.point n m < ⊤ := (p.rule.mult_mono _ (Nat.le_succ _)).trans_lt h
    have z : p.point n (m+1) = S (p.root n) (p.point n m) := mult_succ _ _ _
    have t := (q.leR x _).trans_lt h
    rw [z] at h t ⊢
    rw [d _ _ _ h] at t ⊢
    rw [p.add_of_lt t,ih l,Nat.cast_succ]
    ring

theorem ArchCo.mul_root (p : ArchCo S) (q : Norm T) (d : CDl T S)
    (x : Pt) (n : ℕ) : p.weight (T x (p.root n)) = mesh n * p.weight (T x half) := by
  have h := p.weight_times_many q d x n (2^n) ((p.reference n).le.trans_lt half_lt)
  rw [p.reference,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [h,← mul_assoc,mesh,← mul_pow]
  norm_num

theorem ArchCo.mul_ref (p : ArchCo S) (q : Norm T) (w : cOp T) (d : CDl T S)
    (x y : Pt) : p.weight (T x y) = p.weight y * p.weight (T x half) := by
  refine p.ident (p.weight_cont.comp (w.fixL x)) (p.weight_cont.mul continuous_const) ?_ y
  intro n m i
  change p.weight (T x (p.point n m)) = p.weight (p.point n m) * p.weight (T x half)
  rw [p.weight_times_many q d _ n m i,p.mul_root q d,p.weight_exact i,ratio,mul_assoc]

theorem ArchCo.weight_mul (p : ArchCo S) (q : Norm T) (w : cOp T) (d : CDl T S)
    (x y : Pt) : p.weight (T x y) * p.weight ⊤ = p.weight x * p.weight y := by
  have h := p.mul_ref q w d x ⊤
  rw [q.unit] at h
  rw [p.mul_ref q w d x y,h]
  ring

theorem ArchCo.strict_norm (p : ArchCo S) (q : Norm T) (w : cOp T) (d : CDl T S) :
    strictNorm T := by
  refine ⟨⟨q,w⟩,?_⟩
  intro x i y z l
  have b := p.weight_zero.ge.trans_lt (p.weight_strict i)
  have a := mul_lt_mul_of_pos_left (p.weight_strict l) b
  rw [← p.weight_mul q w d x y,← p.weight_mul q w d x z] at a
  exact p.weight_strict.lt_iff_lt.mp ((mul_lt_mul_iff_left₀ p.weight_pos).mp a)

theorem plusCut_val (x y : Pt) : (plusCut x y : ℝ) = min ((x : ℝ) + y) 1 := by
  rcases le_total ((x : ℝ) + y) 1 with i|i
  · rw [min_eq_left i,plusCut_coe i]
  rw [min_eq_right i,show plusCut x y = ⊤ from clip_eq_one i]
  rfl

noncomputable def ArchCo.scale (p : ArchCo S) (x : Pt) : Pt :=
  ⟨p.weight x / p.weight ⊤,div_nonneg (p.weight_zero.ge.trans
    (p.weight_strict.monotone bot_le)) p.weight_pos.le,
    div_le_one_of_le₀ (p.weight_strict.monotone le_top) p.weight_pos.le⟩

theorem ArchCo.scale_val (p : ArchCo S) (x : Pt) :
    (p.scale x : ℝ) = p.weight x / p.weight ⊤ := rfl

theorem ArchCo.generator (p : ArchCo S) (q : Norm T) (w : cOp T) (d : CDl T S) :
    jointGenerator S T := by
  refine ⟨p.nil,p.strict_norm q w d,p.scale,
    fun _ _ i => div_lt_div_of_pos_right (p.weight_strict i) p.weight_pos,
    (p.weight_cont.div_const _).subtype_mk (fun x => (p.scale x).2),?_,?_,?_,?_⟩
  · apply Subtype.ext
    rw [p.scale_val,p.weight_zero,zero_div]
    rfl
  · apply Subtype.ext
    rw [p.scale_val,div_self p.weight_pos.ne']
    rfl
  · intro x y
    apply Subtype.ext
    rw [p.scale_val,p.weight_add,plusCut_val,p.scale_val,p.scale_val,← add_div,
      ← min_div_div_right p.weight_pos.le,div_self p.weight_pos.ne']
  intro x y
  apply Subtype.ext
  change (p.scale (T x y) : ℝ) = (p.scale x : ℝ) * (p.scale y : ℝ)
  rw [p.scale_val,p.scale_val,p.scale_val]
  have h := p.weight_pos.ne'
  field_simp
  exact p.weight_mul q w d x y

theorem joint_of_growth (p : grows S) (u : cConorm S) (v : cNorm T) (w : CDl T S) :
    jointGenerator S T :=
  ArchCo.generator ⟨u.1,u.2,p,cd_saturates p u.1 u.2 v.1 v.2 w⟩ v.1 v.2 w

theorem jointGenerator.cd (w : jointGenerator S T) : CDl T S := by
  obtain ⟨_,_,s,l,_,_,v,p,q⟩ := w
  intro x y z i
  have h := l i
  rw [p,v] at h
  apply l.injective
  rw [q,p,p,q,q,product_cd _ _ _ h]

def square (F : Op) (a b : Pt) :=
  ContinuousOn (fun p : Pt × Pt => F p.1 p.2) {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b}

theorem cOp.squareOn (p : cOp F) (a b : Pt) : square F a b :=
  (show Continuous (fun w : Pt × Pt => F w.1 w.2) from p).continuousOn

theorem weakC.bottom (p : weakC U e) {a b : Pt} (i : b ≤ e) : square U a b :=
  p.1.mono fun _ h => ⟨h.1.2.trans i,h.2.2.trans i⟩

theorem weakC.top (p : weakC U e) {a b : Pt} (i : e ≤ a) : square U a b :=
  p.2.mono fun _ h => ⟨i.trans h.1.1,i.trans h.2.1⟩

theorem square.mono (p : square F a b) (i : a ≤ c) (j : d ≤ b) : square F c d :=
  ContinuousOn.mono p (fun _ h => ⟨⟨i.trans h.1.1,h.1.2.trans j⟩,⟨i.trans h.2.1,h.2.2.trans j⟩⟩)

theorem square.part_cont (p : square F a b) (i : a ≤ b) : cOp (part F a b) := by
  have u : Continuous (fun w : Pt × Pt => (grid a b w.1,grid a b w.2)) :=
    ((grid_cont a b).comp continuous_fst).prodMk ((grid_cont a b).comp continuous_snd)
  have t : MapsTo (fun w : Pt × Pt => (grid a b w.1,grid a b w.2)) univ
      {q : Pt × Pt | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b} :=
    fun _ _ => ⟨grid_mem i _,grid_mem i _⟩
  have l := continuousOn_univ.mp (ContinuousOn.comp p u.continuousOn t)
  exact (coord_cont a b).comp l

theorem part_block (q : inc2 F) (i : a ≤ b) (l : F a a = a) (r : F b b = b) :
    block F a b (part F a b) := by
  intro x y
  exact (grid_coord (l.ge.trans (q (grid_mem i x).1 (grid_mem i y).1))
    ((q (grid_mem i x).2 (grid_mem i y).2).trans r.le)).symm

theorem block.uni (p : block F a b D) (q : IncreasingSemigroup F) (i : a < b)
    (j : ∀ x, a ≤ x → x ≤ b → F x (grid a b e) = x) : Uni D e := by
  have m := grid_strict i
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x y
    apply m.injective
    rw [← p,← p,q.comm]
  · intro x y z
    apply m.injective
    rw [← p,← p,← p,← p,q.assoc]
  · intro x y z w u v
    apply m.le_iff_le.mp
    rw [← p,← p]
    exact q.inc (m.monotone u) (m.monotone v)
  intro x
  apply m.injective
  rw [← p]
  exact j _ (grid_mem i.le _).1 (grid_mem i.le _).2

theorem part_norm (p : IncreasingSemigroup F) (v : square F a b) (i : a < b)
    (l : F a a = a) (r : ∀ x, a ≤ x → x ≤ b → F x b = x) : cNorm (part F a b) := by
  have t := part_block p.inc i.le l (r b i.le le_rfl)
  exact ⟨t.uni p i (fun x u h => by rw [grid_right,r x u h]),v.part_cont i.le⟩

theorem part_conorm (p : IncreasingSemigroup F) (v : square F a b) (i : a < b)
    (r : F b b = b) (l : ∀ x, a ≤ x → x ≤ b → F x a = x) : cConorm (part F a b) := by
  have t := part_block p.inc i.le (l a le_rfl i.le) r
  exact ⟨t.uni p i (fun x u h => by rw [grid_left,l x u h]),v.part_cont i.le⟩

theorem block.cd (p : block F a ⊤ T) (q : block U a ⊤ S)
    (w : CDl F U) (v : a < ⊤) : CDl T S := by
  intro x y z i
  have h : U (grid a ⊤ y) (grid a ⊤ z) < ⊤ := by
    rw [q]
    exact (grid_strict v i).trans_eq (grid_right _ _)
  have t := w (grid a ⊤ x) _ _ h
  rw [q,p,p,p,q] at t
  exact (grid_strict v).injective t

theorem block.unslice (p : block F a ⊤ T) (q : block U a ⊤ S)
    (w : CDl T S) (i : a ≤ x) (j : a ≤ y) (l : a ≤ z) (v : U y z < ⊤) :
    F x (U y z) = U (F x y) (F x z) := by
  obtain ⟨b,rfl⟩ := grid_surj i le_top
  obtain ⟨c,rfl⟩ := grid_surj j le_top
  obtain ⟨d,rfl⟩ := grid_surj l le_top
  rw [q] at v
  have r : S c d < ⊤ := lt_of_le_of_ne le_top (fun h => v.ne (by rw [h,grid_right]))
  rw [q,p,p,p,q,w _ _ _ r]

theorem cd_idem_down (p : cNorm T) (d : CDl T S)
    (i : a < ⊤) (l : S a a = a) (h : x ≤ a) : S x x = x := by
  obtain ⟨z,t⟩ := p.1.span p.2 h
  have w := d z a a (l.le.trans_lt i)
  rw [l,p.1.comm z a,t] at w
  exact w.symm

theorem find_cut (p : cNorm T) (q : cConorm S) (d : CDl T S)
    (h : S ≠ (· ⊔ ·)) :
    ∃ a : Pt, a < ⊤ ∧ basicBelow S a ∧ ∀ t, a < t → t < ⊤ → t < S t t := by
  have v : ¬idemp S := fun l => h (conorm_max q.1 l)
  unfold idemp at v
  push Not at v
  obtain ⟨z,l⟩ := v
  have u : z < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; exact l (q.1.one _))
  have w : IsClosed {t | t ≤ z ∧ S t t = t} := isClosed_Iic.inter (isClosed_eq q.2.diag continuous_id)
  obtain ⟨a,j,k⟩ := w.isCompact.exists_isGreatest ⟨⊥,bot_le,q.1.left _⟩
  have o := j.1.trans_lt u
  refine ⟨a,o,q.1.basic q.2 (fun _ b => cd_idem_down p d o j.2 b),?_⟩
  intro t i r
  refine lt_of_le_of_ne (q.1.geL _ _) ?_
  intro z1
  rcases le_total t z with b|b
  · exact i.not_ge (k ⟨b,z1.symm⟩)
  exact l (cd_idem_down p d r z1.symm b)

theorem cut_bound (p : cNorm T) (q : cConorm S) (d : CDl T S)
    (l : basicBelow S a) (b : ∀ t, a < t → t < ⊤ → t < S t t)
    (i : a < x) (j : a < y) : a < T x y := by
  have c : IsClosed {t | T x t ≤ a} := isClosed_le (p.2.fixL _) continuous_const
  obtain ⟨t,u,w⟩ := c.isCompact.exists_isGreatest ⟨⊥,(p.1.zero _).le.trans bot_le⟩
  change T x t ≤ a at u
  have v : t < ⊤ := lt_of_le_of_ne le_top (by
    intro k
    rw [k,p.1.unit] at u
    exact i.not_ge u)
  by_contra! h
  have o := j.trans_le (w (a:=y) h)
  obtain ⟨z,r,s⟩ := exists_between (b t o v)
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc (a:=⊥) (b:=t) bot_le (q.2.fixL t).continuousOn
    (show S t ⊥ ≤ z ∧ z ≤ S t t by rw [q.1.unit]; exact ⟨r.le,s.le⟩)
  have g : S t y < ⊤ := hz.le.trans_lt (s.trans_le le_top)
  apply r.not_ge
  apply w
  change T x z ≤ a
  rw [← hz,d _ _ _ g,l _ _ u]
  exact sup_le u ((p.1.inc le_rfl hy.2).trans u)

theorem cut_id (p : cNorm T) (q : cConorm S) (d : CDl T S)
    (l : basicBelow S a) (b : ∀ t, a < t → t < ⊤ → t < S t t) (v : a < ⊤) :
    T a a = a := by
  refine le_antisymm (p.1.leL _ _) ?_
  exact closed_down (isClosed_le continuous_const p.2.diag) v
    (fun x i => (cut_bound p q d l b i i).le)

theorem split_top (p : cNorm T) (q : cConorm S) (d : CDl T S)
    (h : S ≠ (· ⊔ ·)) :
    ∃ a A B, a < ⊤ ∧ basicBelow S a ∧ T a a = a ∧ block T a ⊤ A ∧ block S a ⊤ B ∧
      jointGenerator B A := by
  obtain ⟨a,i,l,v⟩ := find_cut p q d h
  have b := cut_id p q d l v i
  have j : S a a = a := (l a a le_rfl).trans (sup_idem a)
  have f := part_block p.1.inc i.le b (p.1.unit _)
  have g := part_block q.1.inc i.le j (q.1.one _)
  have m := part_norm p.1.toIncreasingSemigroup (p.2.squareOn _ _) i b (fun x _ _ => p.1.unit x)
  have n := part_conorm q.1.toIncreasingSemigroup (q.2.squareOn _ _) i (q.1.one _)
    (fun x t _ => by rw [q.1.comm,l _ _ le_rfl,sup_eq_right.mpr t])
  refine ⟨a,_,_,i,l,b,f,g,joint_of_growth ?_ n m (f.cd g d i)⟩
  intro x r
  apply (grid_strict i).lt_iff_lt.mp
  rw [← g]
  exact v _ ((grid_left a ⊤).ge.trans_lt (grid_strict i r.1))
    ((grid_strict i r.2).trans_eq (grid_right a ⊤))

theorem Null.below (p : Null F k) (i : x ≤ k) (j : y ≤ k) : F x y ≤ k :=
  (p.inc i j).trans (p.absorb _).le

theorem Null.above (p : Null F k) (i : k ≤ x) (j : k ≤ y) : k ≤ F x y :=
  (p.absorb k).ge.trans (p.inc i j)

theorem Null.leftLow (p : Null F k) (i : x ≤ k) (y : Pt) : x ≤ F x y :=
  (p.atBot _ i).ge.trans ((p.inc bot_le (le_refl x)).trans (p.comm _ _).le)

theorem Null.leftHigh (p : Null F k) (i : k ≤ x) (y : Pt) : F x y ≤ x :=
  (p.comm _ _).le.trans ((p.inc le_top le_rfl).trans (p.atTop _ i).le)

theorem Null.rightLow (p : Null F k) (j : y ≤ k) (x : Pt) : y ≤ F x y :=
  (p.atBot _ j).ge.trans (p.inc bot_le le_rfl)

theorem Null.rightHigh (p : Null F k) (j : k ≤ y) (x : Pt) : F x y ≤ y :=
  (p.inc le_top le_rfl).trans (p.atTop _ j).le

theorem Null.bridge (p : Null F k) (i : x ≤ k) (j : k ≤ y) : F x y = k :=
  le_antisymm ((p.inc i le_rfl).trans (p.absorb _).le)
    ((p.rightAbsorb x).ge.trans (p.inc le_rfl j))

theorem Null.flat (p : Null F k) : flatCross F k := by
  intro x y i j
  rcases le_total x y with a|a
  · rw [inf_eq_left.mpr a] at i
    rw [sup_eq_right.mpr a] at j
    exact p.bridge i j
  rw [inf_eq_right.mpr a] at i
  rw [sup_eq_left.mpr a] at j
  exact (p.comm _ _).trans (p.bridge i j)

theorem Null.first (p : Null F k) (x : Pt) : F ⊥ x = k ⊓ x := by
  rcases le_total x k with l|l
  · rw [p.atBot _ l,inf_eq_right.mpr l]
  rw [p.bridge bot_le l,inf_eq_left.mpr l]

theorem Null.last (p : Null F k) (x : Pt) : F ⊤ x = k ⊔ x := by
  rcases le_total x k with l|l
  · rw [p.comm,p.bridge l le_top,sup_eq_left.mpr l]
  rw [p.atTop _ l,sup_eq_right.mpr l]

theorem Null.upperBound (p : Null F k) (x y : Pt) : F x y ≤ k ⊔ y :=
  (p.inc le_top le_rfl).trans (p.last _).le

theorem Null.lowerBound (p : Null F k) (x y : Pt) : k ⊓ y ≤ F x y :=
  (p.first _).ge.trans (p.inc bot_le le_rfl)

theorem Null.lowId (p : Null F k) (v : cOp F) (i : a ≤ k) (t : F a a = a)
    (l : a ≤ y) (r : y ≤ k) : F a y = y := by
  obtain ⟨z,_,h⟩ := intermediate_value_Icc (a:=⊥) (b:=k) bot_le (v.fixL a).continuousOn
    (show F a ⊥ ≤ y ∧ y ≤ F a k by rw [p.comm a ⊥,p.atBot _ i,p.rightAbsorb]; exact ⟨l,r⟩)
  rw [← h,← p.assoc,t]

theorem Null.highId (p : Null F k) (v : cOp F) (i : k ≤ a) (t : F a a = a)
    (l : k ≤ y) (r : y ≤ a) : F a y = y := by
  obtain ⟨z,_,h⟩ := intermediate_value_Icc (a:=k) (b:=⊤) le_top (v.fixL a).continuousOn
    (show F a k ≤ y ∧ y ≤ F a ⊤ by rw [p.rightAbsorb,p.comm a ⊤,p.atTop _ i]; exact ⟨l,r⟩)
  rw [← h,← p.assoc,t]

theorem Null.lowLine (p : Null F k) (v : cOp F) (i : a ≤ k) (t : F a a = a)
    (l : x ≤ a) (r : a ≤ y) (s : y ≤ k) : F x y = y :=
  le_antisymm ((p.inc l le_rfl).trans (p.lowId v i t r s).le) (p.rightLow s x)

theorem Null.highLine (p : Null F k) (v : cOp F) (i : k ≤ a) (t : F a a = a)
    (l : k ≤ x) (r : x ≤ a) (s : a ≤ y) : F x y = x :=
  le_antisymm (p.leftHigh l y) ((p.highId v i t l r).ge.trans
    ((p.comm _ _).le.trans (p.inc le_rfl s)))

theorem Null.lowCuts (p : Null F k) (v : cOp F) (i : a ≤ k) (t : F a a = a) :
    lowCross F a k := by
  intro x y b c d
  rcases le_total x y with l|l
  · rw [inf_eq_left.mpr l] at b
    rw [sup_eq_right.mpr l] at c d ⊢
    exact p.lowLine v i t b c d
  rw [inf_eq_right.mpr l] at b
  rw [sup_eq_left.mpr l] at c d ⊢
  exact (p.comm _ _).trans (p.lowLine v i t b c d)

theorem Null.highCuts (p : Null F k) (v : cOp F) (i : k ≤ a) (t : F a a = a) :
    ∀ x y, k ≤ x ⊓ y → x ⊓ y ≤ a → a ≤ x ⊔ y → F x y = x ⊓ y := by
  intro x y b c d
  rcases le_total x y with l|l
  · rw [inf_eq_left.mpr l] at b c ⊢
    rw [sup_eq_right.mpr l] at d
    exact p.highLine v i t b c d
  rw [inf_eq_right.mpr l] at b c ⊢
  rw [sup_eq_left.mpr l] at d
  exact (p.comm _ _).trans (p.highLine v i t b c d)

theorem Null.hasLow (p : Null F k) (v : cOp F) (i : a < b) (j : b ≤ k)
    (l : F a a = a) (r : F b b = b) :
    ∃ S, cConorm S ∧ block F a b S := by
  refine ⟨_,?_,part_block p.inc i.le l r⟩
  exact part_conorm p.toIncreasingSemigroup (v.squareOn _ _) i r
    (fun _ u w => (p.comm _ _).trans (p.lowId v (i.le.trans j) l u (w.trans j)))

theorem Null.hasHigh (p : Null F k) (v : cOp F) (i : a ≤ b) (j : k ≤ a)
    (l : F a a = a) (r : F b b = b) :
    ∃ T, cNorm T ∧ block F a b T := by
  rcases i.eq_or_lt with h|h
  · subst b
    exact ⟨_,⟨min_norm,min_cont⟩,fun x y => by rw [grid_same,grid_same,l,grid_same]⟩
  refine ⟨_,?_,part_block p.inc i l r⟩
  exact part_norm p.toIncreasingSemigroup (v.squareOn _ _) h l
    (fun _ u w => (p.comm _ _).trans (p.highId v (j.trans i) r (j.trans u) w))

theorem Null.threeLow (p : Null F k) (v : cOp F) (i : e < k) (j : ⊥ < e)
    (t : F e e = e) : threeLow F e k := by
  obtain ⟨u,l,b⟩ := p.hasLow v j i.le (p.atBot _ bot_le) t
  obtain ⟨m,r,c⟩ := p.hasLow v i le_rfl t (p.absorb _)
  obtain ⟨n,h,a⟩ := p.hasHigh v le_top le_rfl (p.absorb _) (p.atTop _ le_top)
  exact ⟨u,m,n,l,r,h,b,c,a,p.lowCuts v i.le t,p.flat⟩

theorem Null.threeHigh (p : Null F k) (v : cOp F) (i : k < e) (j : ⊥ < k)
    (t : F e e = e) : threeHigh F k e := by
  obtain ⟨u,l,b⟩ := p.hasLow v j le_rfl (p.atBot _ bot_le) (p.absorb _)
  obtain ⟨m,r,c⟩ := p.hasHigh v i.le le_rfl (p.absorb _) t
  obtain ⟨n,h,a⟩ := p.hasHigh v le_top i.le t (p.atTop _ le_top)
  exact ⟨u,m,n,l,r,h,b,c,a,p.flat,fun x y q s g => p.highCuts v i.le t x y q s.le g.le⟩

theorem Null.fourLow (p : Null F k) (v : cOp F) (i : e < k) (j : ⊥ < e)
    (t : F e e = e) (z : k ≤ a) (b : F a a = a) (f : block F a ⊤ T) : fourLow F e k a T := by
  obtain ⟨u,h,_,l,r,_,c,d,_,m,n⟩ := p.threeLow v i j t
  obtain ⟨q,w,y⟩ := p.hasHigh v z le_rfl (p.absorb _) b
  exact ⟨u,h,q,l,r,w,c,d,y,f,m,p.highCuts v z b,n⟩

theorem grid_comp (a b c x : Pt) :
    grid a b (grid c ⊤ x) = grid (grid a b c) b x := by
  apply Subtype.ext
  simp only [coe_grid]
  change (a:ℝ) + ((b:ℝ)-a)*((c:ℝ)+(1-(c:ℝ))*x) =
    (a:ℝ)+((b:ℝ)-a)*c+((b:ℝ)-((a:ℝ)+((b:ℝ)-a)*c))*x
  ring

theorem block.nest (p : block F a b D) (q : block D c ⊤ T) :
    block F (grid a b c) b T := by
  intro x y
  rw [← grid_comp,← grid_comp,← grid_comp,p,q]

theorem block.idAt (p : block F a b D) (q : D x x = x) :
    F (grid a b x) (grid a b x) = grid a b x := by rw [p,q]

theorem block.first (p : block F a b D) (q : D ⊥ ⊥ = ⊥) : F a a = a := by
  simpa only [grid_left] using p.idAt q

theorem block.last (p : block F a b D) (q : D ⊤ ⊤ = ⊤) : F b b = b := by
  simpa only [grid_right] using p.idAt q

theorem Uni.below (p : Uni U e) (i : y ≤ e) (x : Pt) : U x y ≤ x :=
  (p.inc le_rfl i).trans (p.unit x).le

theorem Uni.above (p : Uni U e) (i : e ≤ y) (x : Pt) : x ≤ U x y :=
  (p.unit x).ge.trans (p.inc le_rfl i)

theorem Uni.bot (p : Uni U e) : U ⊥ ⊥ = ⊥ := bot_unique (p.below bot_le _)
theorem Uni.top (p : Uni U e) : U ⊤ ⊤ = ⊤ := top_unique (p.above le_top _)

theorem Uni.bot_fix (p : Uni U e) (l : x ≤ e) : U ⊥ x = ⊥ := bot_unique (p.below l _)

theorem Uni.top_fix (p : Uni U e) (l : e ≤ x) : U ⊤ x = ⊤ := top_unique (p.above l _)

theorem Uni.lowBot (p : Uni U e) (x : Pt) : U ⊥ x ≤ x :=
  (p.inc bot_le le_rfl).trans (p.left x).le

theorem Uni.top_from_bot (p : Uni U e) (h : U ⊤ ⊥ = ⊤) (x : Pt) : U ⊤ x = ⊤ :=
  top_unique (h.ge.trans (p.inc le_rfl bot_le))

theorem Uni.minAt (p : Uni U e) (i : x ≤ e) (j : y ≤ e) (l : U (x ⊓ y) (x ⊓ y) = x ⊓ y) :
    U x y = x ⊓ y :=
  le_antisymm (le_inf (p.below j _) ((p.comm _ _).le.trans (p.below i _)))
    (l.ge.trans (p.inc inf_le_left inf_le_right))

theorem Uni.maxAt (p : Uni U e) (i : e ≤ x) (j : e ≤ y) (l : U (x ⊔ y) (x ⊔ y) = x ⊔ y) :
    U x y = x ⊔ y :=
  le_antisymm ((p.inc le_sup_left le_sup_right).trans l.le)
    (sup_le (p.above j _) ((p.above i _).trans (p.comm _ _).ge))

theorem Uni.sameHigh (p : Uni U e) (v : weakC U e) (h : U ⊤ ⊥ = ⊤) (l : e ≤ x)
    (t : U x x = x) (i : x ≤ y) : U x y = y := by
  have m : ContinuousOn (fun z => U x z) (Icc e ⊤) :=
    v.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ w => ⟨l,w.1⟩)
  obtain ⟨z,_,u⟩ := intermediate_value_Icc le_top m
    (show U x e ≤ y ∧ y ≤ U x ⊤ by
      rw [p.unit,p.comm _ ⊤,p.top_from_bot h]
      exact ⟨i,le_top⟩)
  rw [← u,← p.assoc,t]

theorem weakC.diag (h : weakC U e) : Continuous fun x => U x x := by
  have u : Continuous (fun x : Pt => (x,x)) := continuous_id.prodMk continuous_id
  have l : ContinuousOn (fun x => U x x) (Iic e) := h.1.comp u.continuousOn (fun _ i => ⟨i,i⟩)
  have r : ContinuousOn (fun x => U x x) (Ici e) := h.2.comp u.continuousOn (fun _ i => ⟨i,i⟩)
  apply continuousOn_univ.mp
  refine (l.union_of_isClosed r isClosed_Iic isClosed_Ici).mono ?_
  exact fun x _ => le_total x e

theorem cd_low_id (p : Null F k) (q : Uni U e) (d : CDl F U) (i : x ≤ k) :
    U x x = x := by
  have t := d x ⊥ ⊥ (q.bot.le.trans_lt bot_lt_top)
  rw [q.bot,p.comm x ⊥,p.atBot _ i] at t
  exact t.symm

theorem cd_exclude (p : Null F k) (q : Uni U e) (d : CDl F U) (l : inner e) :
    k ≠ e := by
  rintro rfl
  obtain ⟨z,i,j⟩ := exists_between l.2
  have w := (q.lowBot z).trans_lt j
  have a := d ⊤ ⊥ z w
  rw [p.last,p.last,p.last,sup_bot_eq,sup_eq_right.mpr i.le,q.left] at a
  have b := d ⊥ ⊥ z w
  rw [p.first,p.first,p.first,inf_bot_eq,inf_eq_left.mpr i.le,q.unit] at b
  rcases le_total (U ⊥ z) k with r|r
  · rw [sup_eq_left.mpr r] at a
    exact i.ne a
  rw [inf_eq_left.mpr r] at b
  exact l.1.ne b.symm

theorem cd_low_e (p : Null F k) (q : Uni U e) (d : CDl F U) (i : e ≤ k) :
    F e e = e := by
  have w := d e ⊥ e ((q.unit ⊥).le.trans_lt bot_lt_top)
  rw [q.unit,p.comm e ⊥,p.atBot _ i,q.left] at w
  exact w.symm

theorem cd_fix_bot (p : Null F k) (q : Uni U e) (d : CDl F U) (l : ⊥ < k)
    (i : k < e) (j : z < ⊤) : U ⊥ z = ⊥ := by
  have w := d ⊥ ⊥ z ((q.lowBot z).trans_lt j)
  rw [p.first,p.first,p.first,inf_bot_eq,q.bot_fix (inf_le_left.trans i.le)] at w
  exact bot_unique ((min_le_iff.mp w.le).resolve_left l.not_ge)

theorem cd_not_top (p : Null F k) (q : Uni U e) (d : CDl F U) (l : ⊥ < k)
    (i : k < e) (h : U ⊤ ⊥ = ⊤) (u : x < ⊤) (v : y < ⊤) : U x y < ⊤ := by
  have b : U ⊥ (U x y) = ⊥ := by
    rw [← q.assoc,cd_fix_bot p q d l i u,cd_fix_bot p q d l i v]
  refine lt_of_le_of_ne le_top ?_
  intro w
  rw [w,q.comm,h] at b
  exact top_ne_bot b

theorem cd_all_id (p : Null F k) (v : cOp F) (q : Uni U e) (c : weakC U e)
    (d : CDl F U) (l : ⊥ < k) (i : k < e) (h : U ⊤ ⊥ = ⊤) : idemp U := by
  intro x
  rcases le_total x k with j|j
  · exact cd_low_id p q d j
  have a := isClosed_eq ((v.fixL x).comp c.diag) (c.diag.comp (v.fixL x))
  have r : F x (U ⊤ ⊤) = U (F x ⊤) (F x ⊤) :=
    closed_top a fun y u => d x y y (cd_not_top p q d l i h u u)
  rw [q.top,p.comm x ⊤,p.atTop _ j] at r
  exact r.symm

theorem cd_high_e (p : Null F k) (v : cOp F) (q : Uni U e)
    (d : CDl F U) (i : k < e) : F e e = e := by
  refine le_antisymm (p.leftHigh i.le e) ?_
  have a : IsClosed {z | F e z ≤ F e e} := isClosed_le (v.fixL _) continuous_const
  have t : F e ⊤ ≤ F e e := by
    apply closed_top a
    intro z l
    have b := d e e z ((q.left _).le.trans_lt l)
    rw [q.left] at b
    exact b.le.trans (q.below (p.leftHigh i.le z) _)
  rwa [p.comm,p.atTop _ i.le] at t

theorem cd_crest_cross (p : Null F k) (v : cOp F) (q : Uni U e) (d : CDl F U)
    (l : ⊥ < k) (i : k < e) (r : U ⊤ ⊥ = ⊤) (h : idemp U)
    (a : x < e) (b : e ≤ y) (j : y < ⊤) : U x y = x := by
  have u := cd_not_top p q d l i r (a.trans_le (b.trans j.le)) j
  rcases lt_or_ge x k with s|s
  · have t := d ⊥ x y u
    rw [p.first,p.atBot x s.le,p.bridge bot_le (i.le.trans b),
      q.minAt (s.le.trans i.le) i.le (h _),inf_eq_left.mpr s.le] at t
    rcases le_total k (U x y) with w|w
    · rw [inf_eq_left.mpr w] at t
      exact (s.ne t.symm).elim
    rwa [inf_eq_right.mpr w] at t
  have w := cd_high_e p v q d i
  have t := d e x y u
  rw [p.highId v i.le w s a.le,p.highLine v i.le w i.le le_rfl b,q.unit] at t
  rcases le_total (U x y) e with o|o
  · rwa [p.highId v i.le w (s.trans (q.above b x)) o] at t
  rw [p.highLine v i.le w i.le le_rfl o] at t
  exact (a.ne t.symm).elim

theorem cd_crest (p : Null F k) (v : cOp F) (q : Uni U e) (c : weakC U e)
    (d : CDl F U) (l : ⊥ < k) (i : k < e) (h : U ⊤ ⊥ = ⊤) : U = crest e := by
  have m := cd_all_id p v q c d l i h
  funext x y
  rcases (le_top : x ≤ ⊤).eq_or_lt with j|j
  · rw [j,q.top_from_bot h,crest_left]
  rcases (le_top : y ≤ ⊤).eq_or_lt with t|t
  · rw [t,q.comm,q.top_from_bot h,crest_right]
  rw [crest_open e j t,lower]
  rcases lt_or_ge x e with a|a
  · rw [minSide_below _ a]
    rcases le_total y e with b|b
    · exact q.minAt a.le b (m _)
    rw [cd_crest_cross p v q d l i h m a b t,inf_eq_left.mpr (a.le.trans b)]
  rcases lt_or_ge y e with b|b
  · rw [q.comm,minSide_comm _ max_conorm,minSide_below _ b,
      cd_crest_cross p v q d l i h m b a j,inf_eq_left.mpr (b.le.trans a)]
  rw [minSide_high _ a b,q.maxAt a b (m _)]

theorem cd_bot_above (p : Null F k) (v : cOp F) (q : Uni U e) (d : CDl F U)
    (l : e < k) (h : U ⊤ ⊥ = ⊤) (i : e < y) : U ⊥ y = y := by
  rcases (le_top : y ≤ ⊤).eq_or_lt with j|j
  · rw [j,q.comm,h]
  have a := (q.lowBot y).trans_lt j
  rcases le_or_gt y k with b|b
  · have r := cd_low_e p q d l.le
    have t := d e ⊥ y a
    rw [p.comm e ⊥,p.atBot _ l.le,p.lowId v l.le r i.le b,q.left] at t
    rcases le_total (U ⊥ y) e with u|u
    · exact (i.not_ge (t.ge.trans ((p.inc le_rfl u).trans r.le))).elim
    rwa [p.lowId v l.le r u ((q.lowBot _).trans b)] at t
  have t := d ⊤ ⊥ y a
  rw [p.last,p.last,p.last,sup_bot_eq,sup_eq_right.mpr b.le] at t
  have u : y ≤ k ⊔ U ⊥ y := (q.left y).ge.trans ((q.inc l.le le_rfl).trans t.ge)
  exact le_antisymm (q.lowBot _) ((le_max_iff.mp u).resolve_left b.not_ge)

theorem cd_max_cross (p : Null F k) (v : cOp F) (q : Uni U e) (d : CDl F U)
    (l : e < k) (h : U ⊤ ⊥ = ⊤) (i : x ≤ e) (j : e < y) : U x y = y :=
  le_antisymm ((q.inc i le_rfl).trans (q.left _).le)
    ((cd_bot_above p v q d l h j).ge.trans (q.inc bot_le le_rfl))

def maxThrough (U : Op) (e a : Pt) :=
  (∀ x y, x ≤ e → y ≤ e → U x y = x ⊓ y) ∧
  ∀ x y, x ≤ a → (e < x ∨ e < y) → U x y = x ⊔ y

theorem cd_max_through (p : Null F k) (v : cOp F) (q : Uni U e) (c : weakC U e)
    (d : CDl F U) (l : e < k) (h : U ⊤ ⊥ = ⊤) (b : ∀ x, x ≤ a → U x x = x) :
    maxThrough U e a := by
  refine ⟨fun x y i j => q.minAt i j (cd_low_id p q d (inf_le_left.trans (i.trans l.le))),?_⟩
  intro x y i r
  rcases le_or_gt x e with m|m
  · have t := r.resolve_left m.not_gt
    rw [cd_max_cross p v q d l h m t,sup_eq_right.mpr (m.trans t.le)]
  rcases le_or_gt y e with n|n
  · rw [q.comm,cd_max_cross p v q d l h n m,sup_eq_left.mpr (n.trans m.le)]
  rcases le_total x y with t|t
  · rw [q.sameHigh c h m.le (b x i) t,sup_eq_right.mpr t]
  rw [q.comm,q.sameHigh c h n.le (b y (t.trans i)) t,sup_eq_left.mpr t]

theorem maxThrough.upper_eq (p : maxThrough U e ⊤) : U = upper e := by
  funext x y
  unfold upper maxSide
  split
  · next i => exact p.1 x y i.1 i.2
  next i =>
    exact p.2 _ _ le_top (or_iff_not_imp_left.mpr fun a =>
      lt_of_not_ge fun b => i ⟨le_of_not_gt a,b⟩)

theorem maxThrough.formula (p : maxThrough U e a) (q : Uni U e)
    (h : block U a ⊤ S) : U = formula37 e a S := by
  funext x y
  unfold formula37 topFormula
  split
  · next i => exact p.1 x y i.1 i.2
  next i =>
    have o : e < x ∨ e < y := or_iff_not_imp_left.mpr fun r =>
      lt_of_not_ge fun s => i ⟨le_of_not_gt r,s⟩
    split
    · next r => exact h.value r.1 le_top r.2 le_top
    next r =>
      rcases le_total x a with l|l
      · exact p.2 _ _ l o
      have j := (lt_of_not_ge fun s => r ⟨l,s⟩).le
      rw [q.comm,p.2 _ _ j o.symm,sup_comm]

theorem block.extendId (p : block U k ⊤ S) (i : k < ⊤)
    (l : ∀ x, x ≤ k → U x x = x) (b : basicBelow S a) :
    ∀ x, x ≤ grid k ⊤ a → U x x = x := by
  intro x j
  rcases le_total x k with v|v
  · exact l x v
  obtain ⟨t,rfl⟩ := grid_surj v le_top
  exact p.idAt ((b _ _ ((grid_strict i).le_iff_le.mp j)).trans (sup_idem _))

theorem disj_from_cd (p : Null F k) (v : cOp F) (l : inner k) (q : Uni U e)
    (j : inner e) (c : weakC U e) (h : U ⊤ ⊥ = ⊤) (d : CDl F U) : disjCases F U k e := by
  rcases lt_or_gt_of_ne (cd_exclude p q d j) with i|i
  · exact Or.inr (Or.inr ⟨i,cd_crest p v q c d l.1 i h,p.threeHigh v i l.1 (cd_high_e p v q d i)⟩)
  have z := cd_low_e p q d i.le
  have a := cd_low_id p q d (le_refl k)
  have b := part_block p.inc le_top (p.absorb k) (p.atTop _ le_top)
  have g := part_block q.inc le_top a q.top
  have o := part_norm p.toIncreasingSemigroup (v.squareOn _ _) l.2 (p.absorb _)
    (fun _ s _ => (p.comm _ _).trans (p.atTop _ s))
  have n := part_conorm q.toIncreasingSemigroup (c.top i.le) l.2 q.top
    (fun _ s _ => (q.comm _ _).trans (q.sameHigh c h i.le a s))
  have m (x : Pt) (r : x ≤ k) := cd_low_id p q d r
  by_cases u : part U k ⊤ = (· ⊔ ·)
  · have a1 := g.extendId (a:=⊤) l.2 m (by rw [u]; exact max_below _)
    rw [grid_right] at a1
    exact Or.inl ⟨i,(cd_max_through p v q c d i h a1).upper_eq,p.threeLow v i j.1 z⟩
  obtain ⟨s,A,B,t,w,y,f,r,o'⟩ := split_top o n (b.cd g d l.2) u
  have s1 := (grid_mem (b:=⊤) (a:=k) le_top s).1
  have s2 := (grid_strict l.2 t).trans_eq (grid_right k ⊤)
  have u1 := cd_max_through p v q c d i h (g.extendId l.2 m w)
  exact Or.inr (Or.inl ⟨i,_,B,A,s1,s2,u1.formula q (g.nest r),
    p.fourLow v i j.1 z s1 (b.idAt y) (b.nest f),o'⟩)

theorem topFormula_low (q : Conorm S) (v : a < ⊤) (l : x ≤ a) (y : Pt) :
    topFormula a S x y = x ⊔ y := by
  unfold topFormula
  split
  · next r =>
      rw [scaled_left v q l r.2,sup_eq_right.mpr (l.trans r.2)]
  rfl

theorem formula37_through (q : Conorm S) (v : a < ⊤) (e : Pt) :
    maxThrough (formula37 e a S) e a := by
  refine ⟨fun _ _ l r => ite_eq_left ⟨l,r⟩,?_⟩
  intro x y h t
  have z : ¬(x ≤ e ∧ y ≤ e) := fun u => t.elim u.1.not_gt u.2.not_gt
  rw [formula37,ite_eq_right z,topFormula_low q v h]

theorem formula37_band (i : e < a) (v : a < ⊤) (S : Op) :
    block (formula37 e a S) a ⊤ S := by
  intro x y
  have l := (grid_mem (b:=⊤) (a:=a) le_top x).1
  have r := (grid_mem (b:=⊤) (a:=a) le_top y).1
  rw [formula37,ite_eq_right (fun h => i.not_ge (l.trans h.1)),topFormula,
    ite_eq_left ⟨l,r⟩,scaled_block v]

theorem maxThrough.diag (w : maxThrough U e a) (i : x ≤ a) : U x x = x := by
  rcases le_or_gt x e with l|l
  · rw [w.1 _ _ l l,inf_idem]
  rw [w.2 _ _ i (Or.inl l),sup_idem]

theorem low_plateau (p : Null F k) (v : cOp F) (l : e ≤ k) (t : F e e = e)
    (i : e ≤ x) (j : y ≤ e) : F x y = k ⊓ x := by
  rcases le_total x k with r|r
  · rw [p.comm,p.lowLine v l t j i r,inf_eq_right.mpr r]
  rw [p.comm,p.bridge (j.trans l) r,inf_eq_left.mpr r]

theorem high_plateau (p : Null F k) (v : cOp F) (l : k ≤ e) (t : F e e = e)
    (i : x ≤ e) (j : e ≤ y) : F x y = k ⊔ x := by
  rcases le_total k x with r|r
  · rw [p.highLine v l t r i j,sup_eq_right.mpr r]
  rw [p.bridge r (l.trans j),sup_eq_left.mpr r]

theorem cd_max_lift (p : Null F k) (v : cOp F) (q : Uni U e) (w : maxThrough U e a)
    (i : e < k) (l : k ≤ a) (t : F e e = e)
    (top : ∀ x y z, a < y → a < z → U y z < ⊤ →
      F x (U y z) = U (F x y) (F x z)) : CDl F U := by
  intro x y z h
  have m : Monotone (F x) := fun _ _ r => p.inc le_rfl r
  by_cases r : y ≤ e ∧ z ≤ e
  · rw [w.1 _ _ r.1 r.2,m.map_inf]
    rcases le_total x e with j|j
    · rw [w.1 _ _ ((p.inc j r.1).trans t.le) ((p.inc j r.2).trans t.le)]
    rw [low_plateau p v i.le t j r.1,low_plateau p v i.le t j r.2,inf_idem,
      w.diag (inf_le_left.trans l)]
  have o : e < y ∨ e < z :=
    or_iff_not_imp_left.mpr fun s => lt_of_not_ge fun u => r ⟨le_of_not_gt s,u⟩
  have u : e < F x y ∨ e < F x z :=
    o.imp (fun b => (lt_min i b).trans_le (p.lowerBound _ _))
      (fun b => (lt_min i b).trans_le (p.lowerBound _ _))
  rcases le_or_gt y a with b|b
  · rw [w.2 _ _ b o,w.2 _ _ ((p.upperBound x y).trans (sup_le l b)) u,m.map_sup]
  rcases le_or_gt z a with s|s
  · rw [q.comm y z,q.comm (F x y) _,w.2 _ _ s o.symm,
      w.2 _ _ ((p.upperBound x z).trans (sup_le l s)) u.symm,m.map_sup]
  exact top _ _ _ b s h

theorem cd_with_upper (p : Null F k) (v : cOp F) (q : Uni U e)
    (i : e < k) (u : U = upper e) (b : threeLow F e k) : CDl F U := by
  obtain ⟨_,_,_,r,_,_,w,_⟩ := b
  have t := w.last (r.1.one _)
  have m : maxThrough U e ⊤ := by
    rw [u]
    refine ⟨fun _ _ => maxSide_low _,?_⟩
    intro x y _ h
    exact ite_eq_right fun z => h.elim z.1.not_gt z.2.not_gt
  exact cd_max_lift p v q m i le_top t (fun _ _ _ l => (not_lt_of_ge le_top l).elim)

theorem cd_with_formula (p : Null F k) (v : cOp F) (q : Uni U e)
    (i : e < k) (l : k ≤ a) (r : a < ⊤) (u : U = formula37 e a S)
    (b : fourLow F e k a T) (w : jointGenerator S T) : CDl F U := by
  obtain ⟨_,_,_,o,_,_,s,_,_,f,_⟩ := b
  have g : block U a ⊤ S := u.symm ▸ formula37_band (i.trans_le l) r S
  have t := s.last (o.1.one _)
  have m : maxThrough U e a := u.symm ▸ formula37_through w.1.1.1 r e
  refine cd_max_lift p v q m i l t ?_
  intro x y z j k1 h
  rcases le_total a x with c|c
  · exact f.unslice g w.cd c j.le k1.le h
  have d := f.first (w.2.1.1.1.zero _)
  have a1 : a ≤ U y z := j.le.trans (q.above ((i.le.trans l).trans k1.le) _)
  rw [high_plateau p v l d c a1,high_plateau p v l d c j.le,
    high_plateau p v l d c k1.le,m.diag (sup_le l c)]

theorem cd_with_crest (p : Null F k) (v : cOp F) (i : k < e) (b : threeHigh F k e) :
    CDl F (crest e) := by
  obtain ⟨_,_,_,_,r,_,_,s,_⟩ := b
  have t := s.last (r.1.unit _)
  intro x y z h
  have l : y < ⊤ := lt_of_le_of_ne le_top (fun u => h.ne (by rw [u,crest_left]))
  have a : z < ⊤ := lt_of_le_of_ne le_top (fun u => h.ne (by rw [u,crest_right]))
  have g (y : Pt) (j : y < ⊤) : F x y < ⊤ :=
    (p.upperBound _ _).trans_lt (max_lt (i.trans_le le_top) j)
  have m : Monotone (F x) := fun _ _ r => p.inc le_rfl r
  have o (y : Pt) (j : y < e) : F x y < e := (p.upperBound _ _).trans_lt (max_lt i j)
  rw [crest_open _ l a,crest_open _ (g y l) (g z a),lower]
  rcases lt_or_ge y e with j|j
  · rw [minSide_below _ j,minSide_below _ (o _ j),m.map_inf]
  rcases lt_or_ge z e with c|c
  · rw [minSide_comm _ max_conorm y z,minSide_comm _ max_conorm (F x y) _,
      minSide_below _ c,minSide_below _ (o _ c),m.map_inf]
  rw [minSide_high _ j c]
  rcases le_total e x with d|d
  · rw [minSide_high _ (t.ge.trans (p.inc d j)) (t.ge.trans (p.inc d c)),m.map_sup]
  rw [high_plateau p v i.le t d (j.trans le_sup_left),
    high_plateau p v i.le t d j,high_plateau p v i.le t d c]
  exact (lower_id _ _).symm

def claim_16 : Prop :=
  ∀ F k U e, Null F k → cOp F → inner k → Uni U e → inner e → weakC U e →
    U ⊤ ⊥ = ⊤ → (CDl F U ↔ disjCases F U k e)

theorem prove_claim_16 : claim_16 := by
  intro F k U e p v l q j c h
  refine ⟨disj_from_cd p v l q j c h,?_⟩
  rintro (⟨i,u,b⟩ | ⟨i,a,S,T,r,o,u,b,w⟩ | ⟨i,rfl,b⟩)
  · exact cd_with_upper p v q i u b
  · exact cd_with_formula p v q i r o u b w
  exact cd_with_crest p v i b

noncomputable def luka (x y : Pt) := clip ((x:ℝ) + y - 1)
noncomputable def probSum (x y : Pt) := clip ((x:ℝ) + y - (x:ℝ) * y)

theorem coe_rev (x : Pt) : (rev x : ℝ) = 1 - (x:ℝ) := rfl

theorem luka_dual : luka = reverseOp plusCut := by
  funext x y
  unfold luka reverseOp
  apply Subtype.ext
  rw [coe_rev,plusCut_val,coe_rev,coe_rev]
  rcases le_total ((x:ℝ) + y) 1 with i|i
  · have h : clip ((x:ℝ) + y - 1) = ⊥ := projIcc_of_le_left _ (sub_nonpos.mpr i)
    rw [h,min_eq_right (by linarith)]
    change (0:ℝ) = 1-1
    norm_num
  rw [coe_clip (sub_nonneg.mpr i) (by linarith [x.2.2,y.2.2]),min_eq_left (by linarith)]
  ring

theorem prob_dual : probSum = reverseOp times := by
  funext x y
  unfold probSum reverseOp
  apply Subtype.ext
  rw [coe_rev]
  change (clip ((x:ℝ) + y - (x:ℝ)*y):ℝ) = 1 - (rev x : ℝ) * (rev y : ℝ)
  rw [coe_rev,coe_rev]
  have l := mul_nonneg (sub_nonneg.mpr x.2.2) (sub_nonneg.mpr y.2.2)
  have r := mul_le_of_le_one_right x.2.1 y.2.2
  rw [coe_clip (by linarith [y.2.1]) (by linarith)]
  ring

def claim_17 : Prop :=
  cNorm (· ⊓ ·) ∧ cNorm times ∧ cNorm luka ∧ cConorm (· ⊔ ·) ∧
    cConorm probSum ∧ cConorm plusCut ∧
    (∀ x y, (luka x y : ℝ) = max ((x:ℝ) + y - 1) 0) ∧
    (∀ x y, (probSum x y : ℝ) = (x:ℝ) + y - (x:ℝ)*y) ∧
    (∀ x y, (plusCut x y : ℝ) = min ((x:ℝ) + y) 1)

theorem prove_claim_17 : claim_17 := by
  unfold claim_17
  rw [luka_dual,prob_dual]
  refine ⟨⟨min_norm,min_cont⟩,⟨times_norm,times_cont⟩,
    ⟨Conorm.switch plusCut_conorm,plusCut_cont.flip⟩,⟨max_conorm,max_cont⟩,
    ⟨Norm.switch times_norm,times_cont.flip⟩,⟨plusCut_conorm,plusCut_cont⟩,
    ?_,?_,plusCut_val⟩
  · intro x y
    rw [reverseOp,coe_rev,plusCut_val,coe_rev,coe_rev]
    rcases le_total ((x:ℝ) + y) 1 with i|i
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      ring
    rw [min_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  intro x y
  change (1:ℝ) - (1 - (x:ℝ)) * (1 - (y:ℝ)) = _
  ring

theorem Uni.corner (p : Uni U e) : U ⊥ ⊤ = ⊥ ∨ U ⊥ ⊤ = ⊤ := by
  rcases le_total (U ⊥ ⊤) e with i|i
  · have l := p.bot_fix i
    left
    rwa [← p.assoc,p.bot] at l
  have l := p.top_fix i
  right
  rwa [p.comm ⊤ _,p.assoc,p.top] at l

def claim_18 : Prop :=
  ∀ U e, Uni U e → (e = ⊤ → Norm U) ∧ (e = ⊥ → Conorm U) ∧ (U ⊥ ⊤ = ⊥ ∨ U ⊥ ⊤ = ⊤)

theorem prove_claim_18 : claim_18 := fun U e h => ⟨fun a => by subst e; exact h,fun a => by subst e; exact h,h.corner⟩

theorem block.squareOn (p : block F a b D) (v : cOp D) : square F a b := by
  have u := (grid_cont a b).comp (v.map ((coord_cont a b).comp continuous_fst)
    ((coord_cont a b).comp continuous_snd))
  exact u.continuousOn.congr fun _ h => p.value h.1.1 h.1.2 h.2.1 h.2.2

theorem Uni.bottom_block (q : Uni U e) : block U ⊥ e (part U ⊥ e) :=
  part_block q.inc bot_le q.bot (q.unit e)

theorem Uni.top_block (q : Uni U e) : block U e ⊤ (part U e ⊤) :=
  part_block q.inc le_top (q.unit e) q.top

theorem weakC_iff (q : Uni U e) : weakC U e ↔ cOp (part U ⊥ e) ∧ cOp (part U e ⊤) := by
  constructor
  · intro p
    exact ⟨(p.bottom le_rfl).part_cont bot_le,(p.top le_rfl).part_cont le_top⟩
  rintro ⟨l,r⟩
  exact ⟨ContinuousOn.mono (q.bottom_block.squareOn l) (fun _ h => ⟨⟨bot_le,h.1⟩,⟨bot_le,h.2⟩⟩),
    ContinuousOn.mono (q.top_block.squareOn r) (fun _ h => ⟨⟨h.1,le_top⟩,⟨h.2,le_top⟩⟩)⟩

theorem grid_mul (x y : Pt) : grid ⊥ x y = x * y := by
  apply Subtype.ext
  change (0:ℝ)+((x:ℝ)-0)*y=(x:ℝ)*y
  ring

def claim_19 : Prop :=
  ∀ U e, Uni U e → inner e → Norm (part U ⊥ e) ∧ Conorm (part U e ⊤) ∧
    (∀ x y, (part U ⊥ e x y : ℝ) = (U (e*x) (e*y) : ℝ)/(e : ℝ)) ∧
    (∀ x y, (part U e ⊤ x y : ℝ) =
      ((U (grid e ⊤ x) (grid e ⊤ y) : ℝ) - e)/(1-(e : ℝ)))

theorem prove_claim_19 : claim_19 := by
  intro U e q h
  refine ⟨q.bottom_block.uni q.toIncreasingSemigroup h.1 ?_,
    q.top_block.uni q.toIncreasingSemigroup h.2 ?_,?_,?_⟩
  · intro x _ _
    rw [grid_right,q.unit]
  · intro x _ _
    rw [grid_left,q.unit]
  · intro x y
    have w := congrArg Subtype.val (q.bottom_block x y)
    rw [grid_mul,grid_mul,grid_mul] at w
    apply (eq_div_iff (show (e:ℝ) ≠ 0 from (show (0:ℝ) < e from h.1).ne')).mpr
    rw [mul_comm]
    exact w.symm
  intro x y
  have w := congrArg Subtype.val (q.top_block x y)
  rw [coe_grid e ⊤ (part U e ⊤ x y)] at w
  apply (eq_div_iff (show 1-(e:ℝ) ≠ 0 from
    (sub_pos.mpr (show (e:ℝ) < 1 from h.2)).ne')).mpr
  rw [w,mul_comm]
  change (1-(e:ℝ))*(part U e ⊤ x y : ℝ) = (e:ℝ)+(1-(e:ℝ))*(part U e ⊤ x y : ℝ)-e
  ring

def claim_20 : Prop :=
  ∀ U e, Uni U e → inner e → ∀ x y, cross e x y → x ⊓ y ≤ U x y ∧ U x y ≤ x ⊔ y

theorem prove_claim_20 : claim_20 := by
  intro U e p _ x y h
  rcases h with i|i
  · exact ⟨inf_le_left.trans (p.above i.2.le _),
      (p.comm _ _).le.trans ((p.below i.1.le _).trans le_sup_right)⟩
  exact ⟨inf_le_right.trans ((p.above i.2.le _).trans (p.comm _ _).ge),
    (p.below i.1.le _).trans le_sup_left⟩

def claim_21 : Prop :=
  ∀ F k, Null F k → (k = ⊥ → Norm F) ∧ (k = ⊤ → Conorm F) ∧ ∀ x, F k x = k

theorem prove_claim_21 : claim_21 := by
  intro F k p
  refine ⟨?_,?_,p.absorb⟩
  · rintro rfl
    exact ⟨p.toIncreasingSemigroup,fun _ => (p.comm _ _).trans (p.atTop _ bot_le)⟩
  rintro rfl
  exact ⟨p.toIncreasingSemigroup,fun _ => (p.comm _ _).trans (p.atBot _ le_top)⟩

def claim_22 : Prop :=
  ∀ e : Pt, inner e →
    (Uni (lower e) e ∧ idemp (lower e) ∧ isMin (lower e) e) ∧
    (Uni (upper e) e ∧ idemp (upper e) ∧ isMax (upper e) e)

theorem prove_claim_22 : claim_22 := fun e _ =>
  ⟨⟨lower_uni e,lower_id e,minSide_type _ _⟩,
    ⟨upper_uni e,upper_id e,maxSide_type max_conorm (max_below e)⟩⟩

def claim_23 : Prop :=
  ∀ F U : Op, (∀ x y, F x y = F y x) → (CDl F U ↔ CDr F U)

theorem prove_claim_23 : claim_23 := fun _ _ => cd_equiv

def rightConormClassification :=
  ∀ F k S, Zed F k → cOp F → Conorm S → cOp S →
    (CDr F S ↔ conormCases (fun x y => F y x) S k)

def rightMaxClassification :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → isMax U e → weakC U e →
    (CDr F U ↔ maxCases (fun x y => F y x) U k e)

def rightMinClassification :=
  ∀ F k U e, Zed F k → cOp F → Uni U e → inner e → isMin U e → weakC U e →
    (CDr F U ↔ minCases (fun x y => F y x) U k e)

theorem rightConorm_failure : ¬rightConormClassification := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  have p := sampleF_null i.le half_lt
  have b := (h _ _ _ p.relax (sampleF_cont _ _) (sampleS_conorm half_lt) (sampleS_cont half_lt)).mp
    ((cd_equiv p.comm).mp (sampleS_cd i.le half_lt))
  rcases b with ⟨j,_⟩ | ⟨⟨a,t,v,_,_,w⟩,_⟩
  · exact (sampleS_block half_lt).nonId half_lt (by rw [j]; exact fun x => sup_idem x)
  exact rawTop_impossible (l.trans_le t) v w

theorem rightMax_failure : ¬rightMaxClassification := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨e,_,j⟩ := exists_between l
  have p := sampleF_null i.le half_lt
  have q := sampleUp_data (j.trans i).le half_lt
  have b := (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 q.2.2 q.2.1).mp
    ((cd_equiv p.comm).mp (sampleUp_cd j i.le half_lt))
  rcases b.2 with ⟨⟨v,_⟩,_⟩ | ⟨⟨a,_,_,t,v,_,_,_,w⟩,_⟩
  · exact (sampleUp_block (j.trans i).le half_lt).nonId half_lt (v.symm ▸ upper_id e)
  exact rawTop_impossible (l.trans_le t) v w

theorem rightMin_failure : ¬rightMinClassification := by
  intro h
  obtain ⟨k,_,i⟩ := exists_between half_pos
  obtain ⟨a,j,v⟩ := exists_between half_lt
  have p := sampleF_null (i.trans j).le v
  have q := sampleDown_data j.le v
  have b := (h _ _ _ _ p.relax (sampleF_cont _ _) q.1 mid q.2.2 q.2.1).mp
    ((cd_equiv p.comm).mp (sampleDown_cd i j.le v))
  rcases b.2 with ⟨⟨r,_⟩,_⟩ | ⟨⟨t,S,_,_,_,r,_⟩,_⟩
  · exact (sampleDown_block j.le v).nonId v (r.symm ▸ lower_id half)
  exact formula316_fails q.1 half_lt t S r

def claim_24 : Prop :=
  rightConormClassification ∧ rightMaxClassification ∧ rightMinClassification

theorem refute_claim_24 : ¬claim_24 := fun h => rightConorm_failure h.1

theorem extra_idempotent (i : inner e) :
    Uni (crest e) e ∧ idemp (crest e) ∧ ¬isMin (crest e) e ∧ ¬isMax (crest e) e := by
  refine ⟨crest_uni i.2,crest_id e,?_,?_⟩
  · intro l
    have t := l ⊥ ⊤ (Or.inl i)
    rw [crest_right,bot_inf_eq] at t
    exact top_ne_bot t
  intro l
  obtain ⟨x,b,c⟩ := exists_between i.2
  have t := l ⊥ x (Or.inl ⟨i.1,b⟩)
  rw [crest_open _ bot_lt_top c,lower,minSide_below _ i.1,bot_inf_eq,bot_sup_eq] at t
  exact (i.1.trans b).ne t

def claim_25 : Prop :=
  ∀ e U, inner e → Uni U e → idemp U → U = lower e ∨ U = upper e

theorem refute_claim_25 : ¬claim_25 := by
  intro h
  obtain ⟨p,u,m,n⟩ := extra_idempotent mid
  rcases h _ _ mid p u with a|a
  · rw [a] at m
    exact m (minSide_type _ _)
  rw [a] at n
  exact n (maxSide_type max_conorm (max_below _))

noncomputable def leftValues (F U : Op) (f g h : Fz) (z : Pt) :=
  ⨆ x, ⨆ y, ⨆ t, ⨆ _ : F x (U y t) = z, f x ⊓ g y ⊓ h t

noncomputable def rightValues (F U : Op) (f g h : Fz) (z : Pt) :=
  ⨆ x, ⨆ y, ⨆ s, ⨆ t, ⨆ _ : U (F x y) (F s t) = z, f x ⊓ g y ⊓ f s ⊓ h t

def claim_26 : Prop :=
  ∀ F U f g h z, extOp F f (extOp U g h) z = leftValues F U f g h z ∧
    extOp U (extOp F f g) (extOp F f h) z = rightValues F U f g h z

theorem prove_claim_26 : claim_26 := by
  intro F U f g h z
  constructor
  · apply le_antisymm
    · by_contra! l
      obtain ⟨x,t,o,p,r⟩ := ext_witness l
      obtain ⟨u,v,j,b,c⟩ := ext_witness r
      subst t
      have k : f x ⊓ g u ⊓ h v ≤ leftValues F U f g h z :=
        le_iSup_of_le x (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le o le_rfl)))
      exact (lt_min (lt_min p b) c).not_ge k
    refine iSup_le fun x => iSup_le fun y => iSup_le fun t => iSup_le fun v => ?_
    rw [inf_assoc]
    exact (inf_le_inf le_rfl (le_conv rfl)).trans (le_conv v)
  apply le_antisymm
  · by_contra! l
    obtain ⟨a,b,w,u,v⟩ := ext_witness l
    obtain ⟨x,y,i,j,k⟩ := ext_witness u
    obtain ⟨s,t,q,r,m⟩ := ext_witness v
    subst a
    subst b
    have o : f x ⊓ g y ⊓ f s ⊓ h t ≤ rightValues F U f g h z :=
      le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le s (le_iSup_of_le t
        (le_iSup_of_le w le_rfl))))
    exact (lt_min (lt_min (lt_min j k) r) m).not_ge o
  refine iSup_le fun x => iSup_le fun y => iSup_le fun s => iSup_le fun t => iSup_le fun v => ?_
  rw [inf_assoc (f x ⊓ g y)]
  exact (inf_le_inf (le_conv rfl) (le_conv rfl)).trans (le_conv v)

def claim_27 : Prop :=
  ∀ F, cOp F → inc2 F → ∀ f g h : Fz, fConvex f → ∀ p q s t z, F p q ⊓ F s t = z →
    ∃ y, z = F y (q ⊓ t) ∧ f p ⊓ g q ⊓ f s ⊓ h t ≤ f y ⊓ g q ⊓ h t

theorem prove_claim_27 : claim_27 := by
  intro F v u f g h m p q s t z i
  have b : dist2 F (· ⊓ ·) := fun x _ _ =>
    (show Monotone (F x) from fun _ _ j => u le_rfl j).map_inf _ _
  obtain ⟨y,j,r⟩ := dist_interval u min_norm.inc b v p s q t
  refine ⟨y,(r.trans i).symm,inf_le_inf ?_ le_rfl⟩
  exact le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (m.along j))
    (inf_le_left.trans inf_le_right)

def proofComparison (F U : Op) (pts vals : Set Pt) :=
  ∀ f g h : Fz, fConvex f → ∀ p q s t y z,
    p ∈ pts → q ∈ pts → s ∈ pts → t ∈ pts → y ∈ pts → z ∈ vals →
    U (F p q) (F s t) = z → U (F y q) (F y t) = z → U q t < ⊤ →
    f p ⊓ g q ⊓ f s ⊓ h t ≤ f y ⊓ g q ⊓ h t

theorem compare_fails {pts vals : Set Pt} (l : a ∈ pts) (r : b ∈ pts) (o : a ∈ vals)
    (i : a < b) (x : F a a = a) (y : F b a = a) (z : U a a = a) :
    ¬proofComparison F U pts vals := by
  intro u
  have h := u _ (dotF a) (dotF a) (dot_convex a) a a a a b a l l l l r o
    (by rw [x,z]) (by rw [y,z]) (z.le.trans_lt (i.trans_le le_top))
  rw [dot_center,show dotF a b = ⊥ from ite_eq_right i.ne',inf_idem,inf_idem,inf_idem,
    bot_inf_eq,bot_inf_eq] at h
  exact top_ne_bot (bot_unique h)

theorem sampleF_top_block (i : k ≤ a) (v : a < ⊤) : block (sampleF k a) a ⊤ times := by
  have d := (highT_low i times k).trans (inf_idem k)
  intro x y
  rw [sampleF,saddle_high (highT_norm v times_norm) d
    (i.trans (grid_mem le_top x).1) (i.trans (grid_mem le_top y).1),highT_band v times_norm]

theorem sampleUp_top (l : e < a) (v : a < ⊤) : sampleUp e a ⊤ ⊥ = ⊤ := by
  rw [sampleUp,maxSide_above _ (l.trans v),(sampleS_conorm v).unit]

theorem sampleUp_formula (e : Pt) (v : a < ⊤) :
    sampleUp e a = formula37 e a plusCut := by
  have s : sampleS a = topFormula a plusCut := by
    funext x y
    rcases le_total x a with i|i
    · rw [sampleS_low v _ _ i,topFormula_low plusCut_conorm v i]
    rcases lt_or_ge y a with j|j
    · rw [(sampleS_conorm v).comm,sampleS_low v _ _ j.le,
        topFormula,ite_eq_right (fun h => j.not_ge h.2),sup_comm]
    rw [(sampleS_block v).value i le_top j le_top,topFormula,ite_eq_left ⟨i,j⟩]
    rfl
  rw [sampleUp,s]
  rfl

theorem sample_joint : jointGenerator plusCut times := by
  refine joint_of_growth ?_ ⟨plusCut_conorm,plusCut_cont⟩ ⟨times_norm,times_cont⟩ product_cd
  intro x i
  change (x:ℝ) < (plusCut x x:ℝ)
  rw [plusCut_val]
  exact lt_min (lt_add_of_pos_right _ (show 0 < (x:ℝ) from i.1)) i.2

def claim_28 : Prop :=
  ∀ F k U e a S T, Null F k → cOp F → inner k → Uni U e → inner e → weakC U e →
    U ⊤ ⊥ = ⊤ → CDl F U → e < k → k ≤ a → a < ⊤ →
    U = formula37 e a S → fourLow F e k a T → jointGenerator S T →
    proofComparison F U (Icc a ⊤) (Ico a ⊤)

theorem refute_claim_28 : ¬claim_28 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨e,m,j⟩ := exists_between l
  have v : cOp (sampleF k half) := sampleF_cont _ _
  have p := sampleF_null i.le half_lt
  have q := sampleUp_data (j.trans i).le half_lt
  have d := sampleUp_cd j i.le half_lt
  have t := (sampleF_top_block i.le half_lt).first (times_norm.zero _)
  have u := (sampleUp_block (j.trans i).le half_lt).first (plusCut_conorm.unit _)
  have w := p.fourLow v j m (cd_low_e p q.1 d j.le) i.le t (sampleF_top_block i.le half_lt)
  exact compare_fails (pts:=Icc half ⊤) (vals:=Ico half ⊤) (b:=⊤) ⟨le_rfl,le_top⟩ ⟨le_top,le_rfl⟩ ⟨le_rfl,half_lt⟩ half_lt
    t (p.atTop _ i.le) u
    (h _ _ _ _ _ _ _ p v ⟨l,i.trans half_lt⟩ q.1 ⟨m,j.trans (i.trans half_lt)⟩ q.2.1
      (sampleUp_top (j.trans i) half_lt) d j i.le half_lt (sampleUp_formula _ half_lt) w sample_joint)

theorem times_null : Null times ⊥ := by
  refine ⟨times_norm.toIncreasingSemigroup,?_,fun _ _ => times_norm.left _⟩
  intro x i
  rw [bot_unique i,times_norm.zero]

theorem times_42 : pattern42 times ⊥ := by
  have m (a b : Pt) : regularOn times a b a b :=
    ⟨times_cont.squareOn a b,fun _ _ _ _ _ _ _ _ i j => times_norm.inc i j⟩
  refine ⟨⟨m _ _,?_,?_⟩,⟨m _ _,fun _ _ _ _ => ⟨bot_le,le_top⟩,
    fun x _ => ⟨times_norm.left x,times_norm.unit x⟩⟩,?_⟩
  · intro x y w _
    rw [bot_unique w.2,times_norm.comm,times_norm.zero]
    exact ⟨le_rfl,le_rfl⟩
  · intro x i
    rw [bot_unique i.2,times_norm.zero]
    exact ⟨rfl,rfl⟩
  intro x y i
  exact (i.elim (fun l => l.1.not_ge bot_le) (fun l => l.1.not_ge bot_le)).elim

theorem plusCut_origin : plusCut = topFormula ⊥ plusCut := by
  funext x y
  have w (x : Pt) : coord ⊥ ⊤ x = x := by
    simpa only [grid_unit] using coord_grid (a:=⊥) (b:=⊤) bot_lt_top x
  rw [topFormula,ite_eq_left ⟨bot_le,bot_le⟩,scaled,w,w,grid_unit]

def claim_29 : Prop :=
  ∀ F k S a, Zed F k → cOp F → Conorm S → cOp S → CDl F S → k ≤ a → a < ⊤ →
    S = topFormula a plusCut → pattern42 F k → rawTop F a →
    proofComparison F S (Ico a ⊤) (Ico a ⊤)

theorem refute_claim_29 : ¬claim_29 := by
  intro h
  exact compare_fails (pts:=Ico ⊥ ⊤) (vals:=Ico ⊥ ⊤)
    ⟨le_rfl,bot_lt_top⟩ ⟨bot_le,half_lt⟩ ⟨le_rfl,bot_lt_top⟩ half_pos
    (times_norm.zero _) (times_norm.zero _) (plusCut_conorm.unit _)
    (h _ _ _ _ times_null.relax times_cont plusCut_conorm plusCut_cont product_cd le_rfl
      bot_lt_top plusCut_origin times_42 (fun _ _ _ _ => ⟨⟨bot_le,le_top⟩,rfl⟩))

def belowInference (F U : Op) :=
  ∀ y u v, F y (U u v) < ⊤ → U u v < ⊤

def claim_30 : Prop :=
  ∀ F k U e, Null F k → cOp F → inner k → Uni U e → inner e →
    weakC U e → U ⊤ ⊥ = ⊤ → CDl F U → belowInference F U

theorem refute_claim_30 : ¬claim_30 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  have b := h _ _ _ _ (med_null k) (med_cont k) ⟨l,i.trans half_lt⟩ (crest_uni half_lt)
    mid (crest_wc half_lt) (crest_left _ _) (med_crest_cd i half_lt) k ⊤ ⊥
  rw [crest_left,(med_null _).absorb] at b
  exact lt_irrefl _ (b (i.trans half_lt))

def claim_31 : Prop :=
  ∀ F k S, Zed F k → cOp F → Conorm S → cOp S → CDl F S → belowInference F S

theorem refute_claim_31 : ¬claim_31 := by
  intro h
  have w : CDl (med half) (· ⊔ ·) :=
    saddle_cd min_norm (inf_idem _) max_conorm (max_below _) minmax_cd
  have b := h _ _ _ (med_null half).relax (med_cont _) max_conorm max_cont w half ⊤ ⊥
  rw [top_sup_eq,(med_null _).absorb] at b
  exact lt_irrefl _ (b half_lt)

def claim_32 : Prop :=
  ∀ F k U e, Null F k → cOp F → inner k → Uni U e → inner e →
    weakC U e → U ⊤ ⊥ = ⊤ → CDl F U →
    ∀ y u v p q s t, F y (U u v) = ⊤ → U (F p q) (F s t) = ⊤ →
    y = ⊤ ∧ u ⊔ v = ⊤ ∧ ((p = ⊤ ∧ q = ⊤) ∨ (s = ⊤ ∧ t = ⊤))

theorem refute_claim_32 : ¬claim_32 := by
  intro h
  obtain ⟨k,l,i⟩ := exists_between half_pos
  obtain ⟨e,m,j⟩ := exists_between l
  have p := sampleF_null i.le half_lt
  have q := sampleUp_data (j.trans i).le half_lt
  have w := (sampleUp_block (j.trans i).le half_lt).saturates
  let r := grid half ⊤ half
  have t : k ≤ r := i.le.trans (grid_mem le_top _).1
  have u : r < ⊤ := (grid_strict half_lt half_lt).trans_eq (grid_right _ _)
  have y := h _ _ _ _ p (sampleF_cont _ _) ⟨l,i.trans half_lt⟩ q.1 ⟨m,j.trans (i.trans half_lt)⟩
    q.2.1 (sampleUp_top (j.trans i) half_lt) (sampleUp_cd j i.le half_lt) ⊤ r r ⊤ r ⊤ r
    (by unfold r; rw [w,p.atTop _ le_top]) (by rw [p.atTop _ t]; exact w)
  exact u.ne ((sup_idem r).symm.trans y.2.1)

theorem lower_no_graph (i : inner e) : ¬boundary (lower e) e := by
  rintro ⟨g,_,s,_,r,_⟩
  have v (x : Pt) (l : x < e) : g x = ⊤ := by
    by_contra j
    have w := (r x ⊤ (Or.inl ⟨l,i.2⟩)).2.1 (Or.inl (lt_of_le_of_ne le_top j))
    rw [lower,minSide_below _ l,inf_top_eq,sup_top_eq] at w
    exact (l.trans i.2).ne w
  obtain ⟨x,l,u⟩ := exists_between i.1
  exact l.ne (((s ⊥ ⊤).mp (v ⊥ i.1).symm).trans ((s x ⊤).mp (v x u).symm).symm)

theorem lower_direction_fails (i : inner e) :
    Uni (lower e) e ∧ idemp (lower e) ∧ ¬boundary (lower e) e :=
  ⟨lower_uni e,lower_id e,lower_no_graph i⟩

end Audit.A5075
