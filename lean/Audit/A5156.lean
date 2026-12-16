import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5156

open Set Filter Topology
open scoped Classical

abbrev Pt := unitInterval
abbrev Fz := Pt → Pt
abbrev BOp (A : Type) := A → A → A

variable {f g h k : Fz} {a b c d x y z : Pt}

noncomputable def peak (f : Fz) : Pt := ⨆ t, f t
def normalized (f : Fz) := peak f = ⊤
def fConvex (f : Fz) := ∀ x y z, x ≤ y → y ≤ z → f x ⊓ f z ≤ f y
def good (f : Fz) := normalized f ∧ fConvex f

noncomputable def leftE (f : Fz) (t : Pt) : Pt := ⨆ x, ⨆ _ : x ≤ t, f x
noncomputable def rightE (f : Fz) (t : Pt) : Pt := ⨆ x, ⨆ _ : t ≤ x, f x

noncomputable def conv (D S : BOp Pt) (f g : Fz) (x : Pt) : Pt :=
  ⨆ y, ⨆ z, ⨆ _ : D y z = x, S (f y) (g z)

noncomputable def meetF := conv (· ⊓ ·) (· ⊓ ·)
noncomputable def joinF := conv (· ⊔ ·) (· ⊓ ·)
def before (f g : Fz) := meetF f g = f
def prior (f g : Fz) := joinF f g = g

theorem le_leftE (f : Fz) (h : x ≤ y) : f x ≤ leftE f y :=
  le_iSup_of_le x (le_iSup_of_le h le_rfl)

theorem le_rightE (f : Fz) (h : y ≤ x) : f x ≤ rightE f y :=
  le_iSup_of_le x (le_iSup_of_le h le_rfl)

theorem leftE_le (h : ∀ x, x ≤ y → f x ≤ z) : leftE f y ≤ z :=
  iSup_le fun x => iSup_le (h x)

theorem rightE_le (h : ∀ x, y ≤ x → f x ≤ z) : rightE f y ≤ z :=
  iSup_le fun x => iSup_le (h x)

theorem leftE_mono (f : Fz) : Monotone (leftE f) :=
  fun _ _ h => leftE_le fun _ a => le_leftE f (a.trans h)

theorem rightE_anti (f : Fz) : Antitone (rightE f) :=
  fun _ _ h => rightE_le fun _ a => le_rightE f (h.trans a)

theorem le_peak (f : Fz) (x : Pt) : f x ≤ peak f := le_iSup f x

theorem peak_le (p : ∀ x, f x ≤ z) : peak f ≤ z := iSup_le p

theorem leftE_peak (f : Fz) (x : Pt) : leftE f x ≤ peak f :=
  leftE_le fun y _ => le_peak f y

theorem rightE_peak (f : Fz) (x : Pt) : rightE f x ≤ peak f :=
  rightE_le fun y _ => le_peak f y

theorem leftE_top (f : Fz) : leftE f ⊤ = peak f :=
  le_antisymm (leftE_peak _ _) (peak_le fun _ => le_leftE f le_top)

theorem rightE_bot (f : Fz) : rightE f ⊥ = peak f :=
  le_antisymm (rightE_peak _ _) (peak_le fun _ => le_rightE f bot_le)

theorem leftE_bot (f : Fz) : leftE f ⊥ = f ⊥ :=
  le_antisymm (leftE_le fun _ a => (congrArg f (bot_unique a)).le) (le_leftE _ le_rfl)

theorem rightE_top (f : Fz) : rightE f ⊤ = f ⊤ :=
  le_antisymm (rightE_le fun _ a => (congrArg f (top_unique a)).le) (le_rightE _ le_rfl)

theorem coverE (f : Fz) (x : Pt) : leftE f x ⊔ rightE f x = peak f := by
  refine le_antisymm (sup_le (leftE_peak _ _) (rightE_peak _ _)) (peak_le ?_)
  intro t
  exact (le_total t x).elim (fun l => le_sup_of_le_left (le_leftE _ l))
    (fun l => le_sup_of_le_right (le_rightE _ l))

theorem normalized.eitherSide (p : normalized f) (x : Pt) :
    leftE f x = ⊤ ∨ rightE f x = ⊤ := by
  have a := (coverE f x).trans p
  rcases le_total (leftE f x) (rightE f x) with l|l
  · exact .inr ((sup_eq_right.mpr l).symm.trans a)
  exact .inl ((sup_eq_left.mpr l).symm.trans a)

theorem le_conv {D S : BOp Pt} (u : D y z = x) :
    S (f y) (g z) ≤ conv D S f g x :=
  le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le u le_rfl))

theorem conv_le {D S : BOp Pt} (h : ∀ y z, D y z = x → S (f y) (g z) ≤ a) :
    conv D S f g x ≤ a :=
  iSup_le fun y => iSup_le fun z => iSup_le (h y z)

theorem rightE_inf_le (p : ∀ t, x ≤ t → f t ⊓ a ≤ b) : rightE f x ⊓ a ≤ b := by
  simp only [rightE,iSup_inf_eq]
  exact iSup_le fun t => iSup_le (p t)

theorem leftE_inf_le (p : ∀ t, t ≤ x → f t ⊓ a ≤ b) : leftE f x ⊓ a ≤ b := by
  simp only [leftE,iSup_inf_eq]
  exact iSup_le fun t => iSup_le (p t)

theorem meetF_at (f g : Fz) (x : Pt) :
    meetF f g x = (rightE f x ⊓ g x) ⊔ (f x ⊓ rightE g x) := by
  apply le_antisymm
  · apply conv_le
    intro y z h
    change y ⊓ z = x at h
    subst x
    rcases le_total y z with l|l
    · rw [inf_eq_left.mpr l]
      exact le_sup_of_le_right (inf_le_inf le_rfl (le_rightE g l))
    rw [inf_eq_right.mpr l]
    exact le_sup_of_le_left (inf_le_inf (le_rightE f l) le_rfl)
  refine sup_le (rightE_inf_le fun t i => ?_) ?_
  · exact le_conv (D:=(· ⊓ ·)) (S:=(· ⊓ ·)) (f:=f) (g:=g) (inf_eq_right.mpr i)
  rw [inf_comm]
  apply rightE_inf_le
  intro t i
  rw [inf_comm]
  exact le_conv (D:=(· ⊓ ·)) (S:=(· ⊓ ·)) (f:=f) (g:=g) (inf_eq_left.mpr i)

theorem joinF_at (f g : Fz) (x : Pt) :
    joinF f g x = (leftE f x ⊓ g x) ⊔ (f x ⊓ leftE g x) := by
  apply le_antisymm
  · apply conv_le
    intro y z h
    change y ⊔ z = x at h
    subst x
    rcases le_total y z with l|l
    · rw [sup_eq_right.mpr l]
      exact le_sup_of_le_left (inf_le_inf (le_leftE f l) le_rfl)
    rw [sup_eq_left.mpr l]
    exact le_sup_of_le_right (inf_le_inf le_rfl (le_leftE g l))
  refine sup_le (leftE_inf_le fun t i => ?_) ?_
  · exact le_conv (D:=(· ⊔ ·)) (S:=(· ⊓ ·)) (f:=f) (g:=g) (sup_eq_right.mpr i)
  rw [inf_comm]
  apply leftE_inf_le
  intro t i
  rw [inf_comm]
  exact le_conv (D:=(· ⊔ ·)) (S:=(· ⊓ ·)) (f:=f) (g:=g) (sup_eq_left.mpr i)

theorem meet_symm (f g : Fz) : meetF f g = meetF g f := by
  funext x
  rw [meetF_at,meetF_at,sup_comm,inf_comm (f x),inf_comm (rightE f x)]

theorem join_symm (f g : Fz) : joinF f g = joinF g f := by
  funext x
  rw [joinF_at,joinF_at,sup_comm,inf_comm (f x),inf_comm (leftE f x)]

theorem before_iff : before f g ↔ rightE f ⊓ g ≤ f ∧ f ≤ rightE g := by
  constructor
  · intro h
    have m (x) := (meetF_at f g x).symm.trans (congrFun h x)
    exact ⟨fun x => le_sup_left.trans (m x).le,fun x =>
      (m x).ge.trans (sup_le (inf_le_right.trans (le_rightE g le_rfl)) inf_le_right)⟩
  rintro ⟨u,v⟩
  unfold before
  funext x
  rw [meetF_at,inf_eq_left.mpr (v x)]
  exact sup_eq_right.mpr (u x)

theorem prior_iff : prior f g ↔ f ⊓ leftE g ≤ g ∧ g ≤ leftE f := by
  constructor
  · intro h
    have m (x) := (joinF_at f g x).symm.trans (congrFun h x)
    exact ⟨fun x => le_sup_right.trans (m x).le,fun x =>
      (m x).ge.trans (sup_le inf_le_left (inf_le_left.trans (le_leftE f le_rfl)))⟩
  rintro ⟨u,v⟩
  unfold prior
  funext x
  rw [joinF_at,inf_eq_right.mpr (v x)]
  exact sup_eq_left.mpr (u x)

theorem convex_iff : fConvex f ↔ f = leftE f ⊓ rightE f := by
  constructor
  · intro h
    funext x
    refine le_antisymm (le_inf (le_leftE _ le_rfl) (le_rightE _ le_rfl)) ?_
    apply leftE_inf_le
    intro t i
    rw [inf_comm]
    exact rightE_inf_le (fun y j => (inf_comm _ _).le.trans (h _ _ _ i j))
  intro h x y z i j
  rw [congrFun h y]
  exact inf_le_inf (le_leftE _ i) (le_rightE _ j)

theorem fConvex.eq (p : fConvex f) (x : Pt) : f x = leftE f x ⊓ rightE f x :=
  congrFun (convex_iff.mp p) x

theorem l_idem (f : Fz) : leftE (leftE f) = leftE f := by
  funext x
  exact le_antisymm (leftE_le fun _ h => leftE_mono f h) (le_leftE _ le_rfl)

theorem r_idem (f : Fz) : rightE (rightE f) = rightE f := by
  funext x
  exact le_antisymm (rightE_le fun _ h => rightE_anti f h) (le_rightE _ le_rfl)

def envProperties : Prop :=
  ∀ f g : Fz,
    f ≤ leftE f ⊓ rightE f ∧
    (leftE (leftE f) = leftE f ∧ rightE (rightE f) = rightE f) ∧
    (rightE (leftE f) = fun _ => peak f) ∧ (leftE (rightE f) = fun _ => peak f) ∧
    (before f g ↔ rightE f ⊓ g ≤ f ∧ f ≤ rightE g) ∧
    (prior f g ↔ f ⊓ leftE g ≤ g ∧ g ≤ leftE f) ∧
    (fConvex f ↔ f = leftE f ⊓ rightE f)

theorem get_envProperties : envProperties := by
  intro f g
  refine ⟨fun _ => le_inf (le_leftE _ le_rfl) (le_rightE _ le_rfl),
    ⟨l_idem f,r_idem f⟩,?_,?_,before_iff,prior_iff,convex_iff⟩
  · funext x
    exact le_antisymm (rightE_le fun t _ => leftE_peak f t)
      ((leftE_top f).ge.trans (le_rightE _ le_top))
  funext x
  exact le_antisymm (leftE_le fun t _ => rightE_peak f t)
    ((rightE_bot f).ge.trans (le_leftE _ bot_le))

theorem meet_value (f g : Fz) (a b : Pt) : f a ⊓ g b ≤ meetF f g (a ⊓ b) :=
  le_conv (D:=(· ⊓ ·)) (S:=(· ⊓ ·)) (f:=f) (g:=g) rfl

theorem join_value (f g : Fz) (a b : Pt) : f a ⊓ g b ≤ joinF f g (a ⊔ b) :=
  le_conv (D:=(· ⊔ ·)) (S:=(· ⊓ ·)) (f:=f) (g:=g) rfl

theorem right_meet (f g : Fz) : rightE (meetF f g) = rightE f ⊓ rightE g := by
  funext x
  refine le_antisymm (rightE_le fun y i => ?_) ?_
  · apply conv_le
    intro a b v
    change a ⊓ b = y at v
    have w := i.trans v.ge
    exact inf_le_inf (le_rightE f (w.trans inf_le_left)) (le_rightE g (w.trans inf_le_right))
  apply rightE_inf_le
  intro a i
  rw [inf_comm]
  apply rightE_inf_le
  intro b j
  rw [inf_comm]
  exact (meet_value f g a b).trans (le_rightE _ (le_inf i j))

theorem left_join (f g : Fz) : leftE (joinF f g) = leftE f ⊓ leftE g := by
  funext x
  refine le_antisymm (leftE_le fun y i => ?_) ?_
  · apply conv_le
    intro a b v
    change a ⊔ b = y at v
    have w := v.le.trans i
    exact inf_le_inf (le_leftE f (le_sup_left.trans w)) (le_leftE g (le_sup_right.trans w))
  apply leftE_inf_le
  intro a i
  rw [inf_comm]
  apply leftE_inf_le
  intro b j
  rw [inf_comm]
  exact (join_value f g a b).trans (le_leftE _ (sup_le i j))

theorem normalized.over (p : normalized g) (a : Pt) (k : ∀ b, a ⊓ g b ≤ x) : a ≤ x := by
  have w : a ⊓ peak g ≤ x := by
    rw [peak,inf_iSup_eq]
    exact iSup_le k
  rwa [show peak g = ⊤ from p,inf_top_eq] at w

theorem meet_left_lower (f : Fz) (q : normalized g) (x : Pt) :
    leftE f x ≤ leftE (meetF f g) x := by
  apply leftE_le
  intro a i
  exact q.over _ fun b => (meet_value f g a b).trans (le_leftE _ (inf_le_left.trans i))

theorem join_right_lower (f : Fz) (q : normalized g) (x : Pt) :
    rightE f x ≤ rightE (joinF f g) x := by
  apply rightE_le
  intro a i
  exact q.over _ fun b => (join_value f g a b).trans (le_rightE _ (i.trans le_sup_left))

theorem left_meet (p : normalized f) (q : normalized g) :
    leftE (meetF f g) = leftE f ⊔ leftE g := by
  funext x
  refine le_antisymm (leftE_le fun y i => ?_) (sup_le (meet_left_lower f q x) ?_)
  · apply conv_le
    intro a b v
    change a ⊓ b = y at v
    rcases le_total a b with h|h
    · have u := (inf_eq_left.mpr h).symm.trans v
      exact inf_le_left.trans (le_sup_of_le_left (le_leftE _ (u.le.trans i)))
    have u := (inf_eq_right.mpr h).symm.trans v
    exact inf_le_right.trans (le_sup_of_le_right (le_leftE _ (u.le.trans i)))
  rw [meet_symm]
  exact meet_left_lower g p x

theorem right_join (p : normalized f) (q : normalized g) :
    rightE (joinF f g) = rightE f ⊔ rightE g := by
  funext x
  refine le_antisymm (rightE_le fun y i => ?_) (sup_le (join_right_lower f q x) ?_)
  · apply conv_le
    intro a b v
    change a ⊔ b = y at v
    rcases le_total a b with h|h
    · have u := (sup_eq_right.mpr h).symm.trans v
      exact inf_le_right.trans (le_sup_of_le_right (le_rightE _ (i.trans u.ge)))
    have u := (sup_eq_left.mpr h).symm.trans v
    exact inf_le_left.trans (le_sup_of_le_left (le_rightE _ (i.trans u.ge)))
  rw [join_symm]
  exact join_right_lower g p x

theorem meet_top (f g : Fz) : meetF f g ⊤ = f ⊤ ⊓ g ⊤ := by
  rw [← rightE_top (meetF f g),right_meet,Pi.inf_apply,rightE_top,rightE_top]

theorem join_top (p : normalized f) (q : normalized g) : joinF f g ⊤ = f ⊤ ⊔ g ⊤ := by
  rw [← rightE_top (joinF f g),right_join p q,Pi.sup_apply,rightE_top,rightE_top]

theorem good.meet (p : good f) (q : good g) : good (meetF f g) := by
  constructor
  · rw [normalized,← leftE_top,left_meet p.1 q.1,Pi.sup_apply,leftE_top,
      show peak f = ⊤ from p.1,top_sup_eq]
  rw [convex_iff,left_meet p.1 q.1,right_meet]
  funext t
  rw [meetF_at,Pi.inf_apply,Pi.inf_apply,Pi.sup_apply,p.2.eq t,q.2.eq t]
  rw [inf_sup_right]
  ac_rfl

theorem good.join (p : good f) (q : good g) : good (joinF f g) := by
  constructor
  · rw [normalized,← rightE_bot,right_join p.1 q.1,Pi.sup_apply,rightE_bot,
      show peak f = ⊤ from p.1,top_sup_eq]
  rw [convex_iff,left_join,right_join p.1 q.1]
  funext t
  rw [joinF_at,Pi.inf_apply,Pi.inf_apply,Pi.sup_apply,p.2.eq t,q.2.eq t]
  rw [inf_sup_left]
  ac_rfl

theorem good.same (p : good f) (q : good g) (l : leftE f = leftE g) (r : rightE f = rightE g) :
    f = g := (convex_iff.mp p.2).trans ((congrArg₂ (· ⊓ ·) l r).trans (convex_iff.mp q.2).symm)

theorem before_good (p : good f) (q : good g) :
    before f g ↔ leftE g ≤ leftE f ∧ rightE f ≤ rightE g := by
  constructor
  · intro v
    exact ⟨sup_eq_left.mp ((left_meet p.1 q.1).symm.trans (congrArg leftE v)),
      inf_eq_left.mp ((right_meet f g).symm.trans (congrArg rightE v))⟩
  rintro ⟨l,r⟩
  exact (p.meet q).same p ((left_meet p.1 q.1).trans (sup_eq_left.mpr l))
    ((right_meet _ _).trans (inf_eq_left.mpr r))

theorem sup_hit {a b : Pt} : a ⊔ b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  rcases le_total a b with i|i
  · rw [sup_eq_right.mpr i]
    exact ⟨Or.inr,fun u => u.elim (fun j => top_unique (j.ge.trans i)) id⟩
  rw [sup_eq_left.mpr i]
  exact ⟨Or.inl,fun u => u.elim id (fun j => top_unique (j.ge.trans i))⟩

theorem inf_hit {a b : Pt} : a ⊓ b = ⊤ ↔ a = ⊤ ∧ b = ⊤ := by
  simp only [← top_le_iff,le_inf_iff]

noncomputable def half : Pt := ⟨1/2,by constructor <;> norm_num⟩

theorem half_pos : (⊥ : Pt) < half := by
  change (0 : ℝ) < 1/2
  norm_num

theorem half_lt : half < (⊤ : Pt) := by
  change (1/2 : ℝ) < 1
  norm_num

noncomputable def band (a b : Pt) : Fz := fun x => if a ≤ x ∧ x ≤ b then ⊤ else ⊥
noncomputable def atom (a : Pt) := band a a
noncomputable def fullF := band ⊥ ⊤
noncomputable def oneF := atom ⊤
noncomputable def zeroF := atom ⊥

theorem band_at (i : a ≤ x) (j : x ≤ b) : band a b x = ⊤ := ite_eq_left ⟨i,j⟩

theorem band_miss (h : ¬(a ≤ x ∧ x ≤ b)) : band a b x = ⊥ := ite_eq_right h

theorem band_good (i : a ≤ b) : good (band a b) := by
  refine ⟨top_unique ((band_at le_rfl i).ge.trans (le_peak _ _)),?_⟩
  intro x y z h k
  by_cases u : a ≤ x ∧ x ≤ b
  · by_cases v : a ≤ z ∧ z ≤ b
    · rw [band_at (u.1.trans h) (k.trans v.2)]
      exact le_top
    rw [band_miss v,inf_bot_eq]
    exact bot_le
  rw [band_miss u,bot_inf_eq]
  exact bot_le

theorem atom_good (a : Pt) : good (atom a) := band_good le_rfl
theorem one_good : good oneF := atom_good _
theorem zero_good : good zeroF := atom_good _
theorem full_good : good fullF := band_good bot_le

theorem one_at : oneF ⊤ = ⊤ := band_at le_rfl le_rfl
theorem one_miss (i : x < ⊤) : oneF x = ⊥ := band_miss (fun v => i.not_ge v.1)
theorem full_at (x : Pt) : fullF x = ⊤ := band_at bot_le le_top

theorem left_band (l : a ≤ b) (x : Pt) :
    leftE (band a b) x = if a ≤ x then ⊤ else ⊥ := by
  split
  · next i => exact top_unique ((band_at le_rfl l).ge.trans (le_leftE _ i))
  next i =>
    exact bot_unique (leftE_le (fun _ k => (band_miss (fun v => i (v.1.trans k))).le))

theorem right_band (l : a ≤ b) (x : Pt) :
    rightE (band a b) x = if x ≤ b then ⊤ else ⊥ := by
  split
  · next i => exact top_unique ((band_at l le_rfl).ge.trans (le_rightE _ i))
  next i =>
    exact bot_unique (rightE_le (fun _ k => (band_miss (fun v => i (k.trans v.2))).le))

theorem meet_band (i : a ≤ b) (j : c ≤ d) :
    meetF (band a b) (band c d) = band (a ⊓ c) (b ⊓ d) := by
  have p := band_good i
  have q := band_good j
  have t := inf_le_inf i j
  apply (p.meet q).same (band_good t)
  · funext x
    rw [left_meet p.1 q.1,Pi.sup_apply,left_band i,left_band j,left_band t]
    by_cases u : a ≤ x <;> by_cases v : c ≤ x <;> simp [inf_le_iff,u,v]
  funext x
  rw [right_meet,Pi.inf_apply,right_band i,right_band j,right_band t]
  by_cases u : x ≤ b <;> by_cases v : x ≤ d <;> simp [le_inf_iff,u,v]

theorem join_band (i : a ≤ b) (j : c ≤ d) :
    joinF (band a b) (band c d) = band (a ⊔ c) (b ⊔ d) := by
  have p := band_good i
  have q := band_good j
  have t := sup_le_sup i j
  apply (p.join q).same (band_good t)
  · funext x
    rw [left_join,Pi.inf_apply,left_band i,left_band j,left_band t]
    by_cases u : a ≤ x <;> by_cases v : c ≤ x <;> simp [sup_le_iff,u,v]
  funext x
  rw [right_join p.1 q.1,Pi.sup_apply,right_band i,right_band j,right_band t]
  by_cases u : x ≤ b <;> by_cases v : x ≤ d <;> simp [le_sup_iff,u,v]

theorem one_right (x : Pt) : rightE oneF x = ⊤ :=
  top_unique (one_at.ge.trans (le_rightE oneF le_top))

theorem meet_one (f : Fz) : meetF f oneF = f := by
  funext x
  rw [meetF_at,one_right,inf_top_eq]
  rcases (le_top : x ≤ ⊤).eq_or_lt with i|i
  · subst x
    rw [rightE_top,one_at,inf_top_eq,sup_idem]
  rw [one_miss i,inf_bot_eq,bot_sup_eq]

theorem prior_good (p : good f) (q : good g) :
    prior f g ↔ leftE g ≤ leftE f ∧ rightE f ≤ rightE g := by
  constructor
  · intro h
    exact ⟨inf_eq_right.mp ((left_join _ _).symm.trans (congrArg leftE h)),
      sup_eq_right.mp ((right_join p.1 q.1).symm.trans (congrArg rightE h))⟩
  rintro ⟨l,r⟩
  exact (p.join q).same q ((left_join _ _).trans (inf_eq_right.mpr l))
    ((right_join p.1 q.1).trans (sup_eq_right.mpr r))

theorem join_one (p : good f) : joinF f oneF = oneF :=
  (prior_good p one_good).mpr ((before_good p one_good).mp (meet_one f))

theorem before_self (p : good f) : before f f :=
  (before_good p p).mpr ⟨le_rfl,le_rfl⟩

theorem before.trans (p : good f) (q : good g) (r : good h)
    (a : before f g) (b : before g h) : before f h := by
  obtain ⟨m,n⟩ := (before_good p q).mp a
  obtain ⟨v,w⟩ := (before_good q r).mp b
  exact (before_good p r).mpr ⟨v.trans m,n.trans w⟩

theorem before.antisymm (a : before f g) (b : before g f) : f = g := by
  exact (show meetF f g = f from a).symm.trans ((meet_symm f g).trans b)

structure FuzzyMonoid (P : BOp Fz) : Prop where
  closed : ∀ f g, good f → good g → good (P f g)
  comm : ∀ f g, good f → good g → P f g = P g f
  assoc : ∀ f g h, good f → good g → good h → P (P f g) h = P f (P g h)
  unit : ∀ f, good f → P f oneF = f

def fuzzyInc (P : BOp Fz) :=
  ∀ f g h, good f → good g → good h → before f g → before (P f h) (P g h)

structure NarrowLaws (P : BOp Fz) : Prop where
  full : ∀ a b, a ≤ b → P fullF (band a b) = band ⊥ b
  atoms : ∀ a b, ∃ c, P (atom a) (atom b) = atom c
  segments : ∀ a b c d, a ≤ b → c ≤ d → ∃ s t, s ≤ t ∧ P (band a b) (band c d) = band s t

structure BasicNorm (P : BOp Fz) : Prop extends FuzzyMonoid P where
  inc : fuzzyInc P

structure RestrictedNorm (P : BOp Fz) : Prop extends BasicNorm P, NarrowLaws P

variable {D S : BOp Pt}

structure ValueNorm (D : BOp Pt) : Prop where
  comm : ∀ x y, D x y = D y x
  assoc : ∀ x y z, D (D x y) z = D x (D y z)
  inc : ∀ x y z, x ≤ y → D x z ≤ D y z
  unit : ∀ x, D x ⊤ = x

theorem ValueNorm.leftUnit (p : ValueNorm D) (x : Pt) : D ⊤ x = x :=
  (p.comm _ _).trans (p.unit x)

theorem ValueNorm.incR (p : ValueNorm D) (x y z : Pt) (l : y ≤ z) : D x y ≤ D x z :=
  (p.comm x y).le.trans ((p.inc y z x l).trans (p.comm z x).le)

theorem ValueNorm.both (p : ValueNorm D) (i : x ≤ a) (j : y ≤ b) : D x y ≤ D a b :=
  (p.inc _ _ _ i).trans (p.incR _ _ _ j)

theorem ValueNorm.le_l (p : ValueNorm D) (x y : Pt) : D x y ≤ x :=
  (p.incR _ _ _ le_top).trans (p.unit x).le

theorem ValueNorm.le_r (p : ValueNorm D) (x y : Pt) : D x y ≤ y :=
  (p.inc _ _ _ le_top).trans (p.leftUnit y).le

theorem ValueNorm.zero (p : ValueNorm D) (x : Pt) : D x ⊥ = ⊥ := bot_unique (p.le_r _ _)

theorem ValueNorm.hit (p : ValueNorm D) (x y : Pt) : D x y = ⊤ ↔ x = ⊤ ∧ y = ⊤ := by
  constructor
  · exact fun a => ⟨top_unique (a.ge.trans (p.le_l _ _)),top_unique (a.ge.trans (p.le_r _ _))⟩
  rintro ⟨rfl,rfl⟩
  exact p.unit _

theorem conv_top (p : ValueNorm D) (S : BOp Pt) (f g : Fz) :
    conv D S f g ⊤ = S (f ⊤) (g ⊤) := by
  refine le_antisymm (conv_le ?_) (le_conv (p.unit ⊤))
  intro y z h
  obtain ⟨rfl,rfl⟩ := (p.hit _ _).mp h
  exact le_rfl

noncomputable def dropEnd (a x : Pt) := if x = ⊤ then a else ⊤

theorem dropEnd_top (a : Pt) : dropEnd a ⊤ = a := ite_eq_left rfl

theorem dropEnd_good (a : Pt) : good (dropEnd a) := by
  have h : dropEnd a ⊥ = ⊤ := ite_eq_right bot_ne_top
  refine ⟨top_unique (h.ge.trans (le_peak _ _)),?_⟩
  intro x y z _ j
  by_cases m : y = ⊤
  · rw [le_antisymm j (le_top.trans m.ge)]
    exact inf_le_right
  rw [show dropEnd a y = ⊤ from ite_eq_right m]
  exact le_top

theorem dropEnd_order (i : a ≤ b) : before (dropEnd a) (dropEnd b) := by
  apply before_iff.mpr
  constructor
  · intro x
    rw [Pi.inf_apply]
    by_cases l : x = ⊤
    · subst x
      rw [rightE_top]
      exact inf_le_left
    rw [show dropEnd a x = ⊤ from ite_eq_right l]
    exact le_top
  intro x
  apply le_trans _ (le_rightE (dropEnd b) (le_refl x))
  by_cases l : x = ⊤
  · rw [l,dropEnd_top,dropEnd_top]
    exact i
  simp only [dropEnd,ite_eq_right l,le_refl]

theorem last_inc (u : before f g) : f ⊤ ≤ g ⊤ :=
  ((before_iff.mp u).2 ⊤).trans (rightE_top g).le

theorem recover_values (p : ValueNorm D) (n : RestrictedNorm (conv D S)) : ValueNorm S := by
  have z := dropEnd_good
  constructor
  · intro x y
    have k := congrFun (n.comm _ _ (z x) (z y)) ⊤
    simpa only [conv_top p,dropEnd_top] using k
  · intro x y w
    have k := congrFun (n.assoc _ _ _ (z x) (z y) (z w)) ⊤
    simpa only [conv_top p,dropEnd_top] using k
  · intro x y w i
    have k := last_inc (n.inc _ _ _ (z x) (z y) (z w) (dropEnd_order i))
    simpa only [conv_top p,dropEnd_top] using k
  intro x
  have k := congrFun (n.unit _ (z x)) ⊤
  simpa only [conv_top p,dropEnd_top,one_at] using k

def noGaps (D : BOp Pt) := ∀ a b, b ≤ a → ∃ t, D a t = b

theorem conv_range (q : ValueNorm S) (a x : Pt) :
    conv D S (atom a) fullF x = ⊤ ↔ ∃ t, D a t = x := by
  constructor
  · intro h
    by_contra k
    have v : conv D S (atom a) fullF x ≤ ⊥ := by
      apply conv_le
      intro y z i
      have b : ¬ (a ≤ y ∧ y ≤ a) := fun l => k ⟨z,(congrArg (fun w => D w z)
        (le_antisymm l.1 l.2)).trans i⟩
      rw [full_at,q.unit,atom,band_miss b]
    exact top_ne_bot (h.ge.trans v |> bot_unique)
  rintro ⟨t,l⟩
  have u : S (atom a a) (fullF t) ≤ conv D S (atom a) fullF x := le_conv l
  rw [full_at,q.unit,atom,band_at le_rfl le_rfl] at u
  exact top_unique u

theorem recover_gaps (p : ValueNorm D) (n : RestrictedNorm (conv D S)) : noGaps D := by
  have s := recover_values p n
  intro a b k
  have m := (n.closed _ _ (atom_good a) full_good).2 ⊥ b a bot_le k
  have j := (conv_range (D:=D) s a ⊥).mpr ⟨⊥,p.zero a⟩
  have l := (conv_range (D:=D) s a a).mpr ⟨⊤,p.unit a⟩
  rw [j,l,inf_idem] at m
  exact (conv_range s a b).mp (top_unique m)

variable {P Q : BOp Fz}

noncomputable def rev (x : Pt) := unitInterval.symm x
noncomputable def mirror (f : Fz) (x : Pt) := f (rev x)
noncomputable def reverseOp (D : BOp Pt) (x y : Pt) := rev (D (rev x) (rev y))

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

theorem mirror_mirror (f : Fz) : mirror (mirror f) = f := by
  funext x
  simp only [mirror,rev_rev]

theorem reverse_reverse (D : BOp Pt) : reverseOp (reverseOp D) = D := by
  funext x y
  simp only [reverseOp,rev_rev]

theorem mirror_conv (D S : BOp Pt) (f g : Fz) :
    mirror (conv D S f g) = conv (reverseOp D) S (mirror f) (mirror g) := by
  funext x
  refine le_antisymm (conv_le ?_) (conv_le ?_)
  · intro y z h
    have a : reverseOp D (rev y) (rev z) = x := by
      simp only [reverseOp,rev_rev,h]
    have q := le_conv (f:=mirror f) (g:=mirror g) (S:=S) a
    simpa only [mirror,rev_rev] using q
  intro y z h
  have a : D (rev y) (rev z) = rev x := by
    rw [← h,reverseOp,rev_rev]
  exact le_conv (S:=S) (f:=f) (g:=g) a

theorem mirror_meet (f g : Fz) : mirror (meetF f g) = joinF (mirror f) (mirror g) := by
  have r : reverseOp (· ⊓ ·) = (· ⊔ ·) := by
    funext x y
    simp only [reverseOp,rev_inf,rev_rev]
  rw [meetF,mirror_conv,r]
  rfl

theorem mirror_join (f g : Fz) : mirror (joinF f g) = meetF (mirror f) (mirror g) := by
  have r : reverseOp (· ⊔ ·) = (· ⊓ ·) := by
    funext x y
    simp only [reverseOp,rev_sup,rev_rev]
  rw [joinF,mirror_conv,r]
  rfl

theorem good.mirrorGood (p : good f) : good (mirror f) := by
  constructor
  · refine top_unique ((show peak f = ⊤ from p.1).ge.trans (peak_le ?_))
    intro x
    have t := le_peak (mirror f) (rev x)
    simpa only [mirror,rev_rev] using t
  intro x y z i j
  exact (inf_comm _ _).le.trans (p.2 _ _ _ (rev_le.mpr j) (rev_le.mpr i))

theorem mirror_band (a b : Pt) : mirror (band a b) = band (rev b) (rev a) := by
  funext x
  have l : a ≤ rev x ↔ x ≤ rev a := by rw [← rev_le,rev_rev]
  have r : rev x ≤ b ↔ rev b ≤ x := by rw [← rev_le,rev_rev]
  simp only [mirror,band,l,r,and_comm]

theorem mirror_atom (a : Pt) : mirror (atom a) = atom (rev a) := mirror_band a a
theorem mirror_unit : mirror oneF = zeroF := (mirror_atom _).trans (congrArg atom rev_top)
theorem mirror_zero : mirror zeroF = oneF := (mirror_atom _).trans (congrArg atom rev_bot)

theorem mirror_full : mirror fullF = fullF := by
  rw [fullF,mirror_band,rev_top,rev_bot]

theorem meet_assoc (f g h : Fz) : meetF (meetF f g) h = meetF f (meetF g h) := by
  funext x
  simp only [meetF_at,right_meet,Pi.inf_apply]
  rw [inf_sup_right,inf_sup_left]
  simp only [inf_assoc,inf_comm,inf_left_comm,sup_assoc]

theorem join_assoc (f g h : Fz) : joinF (joinF f g) h = joinF f (joinF g h) := by
  apply (Function.LeftInverse.injective (f:=mirror) (g:=mirror) mirror_mirror)
  simp only [mirror_join,meet_assoc]

theorem meet_self (f : Fz) : meetF f f = f := by
  funext x
  have a := le_rightE f (le_refl x)
  rw [meetF_at,inf_eq_right.mpr a,inf_eq_left.mpr a,sup_idem]

theorem join_self (f : Fz) : joinF f f = f := by
  funext x
  have a := le_leftE f (le_refl x)
  rw [joinF_at,inf_eq_right.mpr a,inf_eq_left.mpr a,sup_idem]

noncomputable def bland : Fz := fun _ => ⊥

theorem meet_bland (f : Fz) : meetF f bland = bland := by
  funext x
  apply bot_unique
  exact conv_le fun y z _ => inf_le_right

theorem join_bland (f : Fz) : joinF f bland = bland := by
  funext x
  apply bot_unique
  exact conv_le fun y z _ => inf_le_right

theorem one_not_bland : oneF ≠ bland := fun h =>
  top_ne_bot (one_at.symm.trans (congrFun h ⊤))

def deMorgan : Prop :=
  (∀ f g, mirror (meetF f g) = joinF (mirror f) (mirror g) ∧
    mirror (joinF f g) = meetF (mirror f) (mirror g)) ∧
  (∃ f g, meetF f (joinF f g) ≠ f ∧ joinF f (meetF f g) ≠ f)

theorem get_deMorgan : deMorgan := by
  refine ⟨fun f g => ⟨mirror_meet f g,mirror_join f g⟩,oneF,bland,?_⟩
  rw [join_bland,meet_bland,join_bland]
  exact ⟨Ne.symm one_not_bland,Ne.symm one_not_bland⟩

def orderLaws (R : Fz → Fz → Prop) :=
  (∀ f, R f f) ∧ (∀ f g, R f g → R g f → f = g) ∧
    (∀ f g h, R f g → R g h → R f h)

theorem beforeLaws : orderLaws before := by
  refine ⟨meet_self,fun _ _ a b => before.antisymm a b,?_⟩
  intro f g h a b
  unfold before at a b ⊢
  calc
    meetF f h = meetF (meetF f g) h := congrArg (fun t => meetF t h) a.symm
    _ = f := by rw [meet_assoc,b,a]

theorem priorLaws : orderLaws prior := by
  refine ⟨join_self,?_,?_⟩
  · intro f g a b
    exact (show joinF g f = f from b).symm.trans ((join_symm g f).trans a)
  intro f g h a b
  unfold prior at a b ⊢
  calc
    joinF f h = joinF f (joinF g h) := congrArg (joinF f) b.symm
    _ = h := by rw [← join_assoc,a,b]

theorem mirrored_before (p : good f) (q : good g) (h : before f g) :
    before (mirror g) (mirror f) := by
  apply (before_good q.mirrorGood p.mirrorGood).mpr
  apply (prior_good q.mirrorGood p.mirrorGood).mp
  unfold prior
  rw [join_symm,← mirror_meet,show meetF f g = f from h]

theorem zero_before (p : good f) : before zeroF f := by
  have v := mirrored_before p.mirrorGood one_good (meet_one (mirror f))
  rwa [mirror_unit,mirror_mirror] at v

def partialBounds : Prop :=
  orderLaws before ∧ orderLaws prior ∧ before ≠ prior ∧
  (∀ f g, good f → good g → (before f g ↔ prior f g)) ∧
  good zeroF ∧ good oneF ∧ ∀ f, good f → before zeroF f ∧ before f oneF

theorem get_partialBounds : partialBounds := by
  refine ⟨beforeLaws,priorLaws,?_,fun _ _ p q => (before_good p q).trans (prior_good p q).symm,
    zero_good,one_good,fun f p => ⟨zero_before p,meet_one f⟩⟩
  intro h
  have a : before bland oneF := meet_one _
  rw [h] at a
  exact one_not_bland ((show joinF bland oneF = oneF from a).symm.trans
    ((join_symm _ _).trans (join_bland _)))

variable {A B : Fz} {s : Set Fz}

theorem normal_by_levels (p : ∀ a : Pt, a < ⊤ → ∃ x, a < f x) : normalized f := by
  apply top_unique
  by_contra! h
  obtain ⟨x,k⟩ := p _ h
  exact k.not_ge (le_peak f x)

theorem normalized.above (p : normalized f) (v : a < ⊤) : ∃ x, a < f x :=
  lt_iSup_iff.mp (v.trans_eq (show peak f = ⊤ from p).symm)

theorem envelope_good (i : Monotone A) (j : Antitone B) (n : normalized (A ⊓ B)) :
    good (A ⊓ B) ∧ leftE (A ⊓ B) = A ∧ rightE (A ⊓ B) = B := by
  refine ⟨⟨n,?_⟩,?_,?_⟩
  · intro x y z a b
    exact inf_le_inf (inf_le_left.trans (i a)) (inf_le_right.trans (j b))
  · funext x
    refine le_antisymm (leftE_le fun _ v => inf_le_left.trans (i v)) ?_
    by_contra! h
    obtain ⟨t,w⟩ := n.above (h.trans_le le_top)
    obtain ⟨a,b⟩ := lt_inf_iff.mp w
    rcases le_total t x with r|r
    · exact w.not_ge (le_leftE _ r)
    exact (lt_inf_iff.mpr ⟨h,b.trans_le (j r)⟩).not_ge (le_leftE (A ⊓ B) (le_refl x))
  funext x
  refine le_antisymm (rightE_le fun _ v => inf_le_right.trans (j v)) ?_
  by_contra! h
  obtain ⟨t,w⟩ := n.above (h.trans_le le_top)
  obtain ⟨a,b⟩ := lt_inf_iff.mp w
  rcases le_total x t with r|r
  · exact w.not_ge (le_rightE _ r)
  exact (lt_inf_iff.mpr ⟨a.trans_le (i r),h⟩).not_ge (le_rightE (A ⊓ B) (le_refl x))

noncomputable def lowProfile (s : Set Fz) (x : Pt) := ⨅ f, ⨅ _ : f ∈ s, leftE f x
noncomputable def highProfile (s : Set Fz) (x : Pt) := ⨆ f, ⨆ _ : f ∈ s, rightE f x
noncomputable def past (A : Fz) (x : Pt) := ⨆ t, ⨆ _ : t < x, A t

noncomputable def upperProfile (s : Set Fz) (x : Pt) : Pt :=
  if past (lowProfile s) x < ⊤ then ⊤ else highProfile s x

noncomputable def familyJoin (s : Set Fz) : Fz := lowProfile s ⊓ upperProfile s

theorem low_bound (i : f ∈ s) (x : Pt) : lowProfile s x ≤ leftE f x :=
  iInf_le_of_le f (iInf_le_of_le i le_rfl)

theorem high_bound (i : f ∈ s) (x : Pt) : rightE f x ≤ highProfile s x :=
  le_iSup_of_le f (le_iSup_of_le i le_rfl)

theorem upper_bound (i : f ∈ s) (x : Pt) : rightE f x ≤ upperProfile s x := by
  unfold upperProfile
  split
  · exact le_top
  exact high_bound i x

theorem low_mono (s : Set Fz) : Monotone (lowProfile s) := by
  intro x y i
  exact le_iInf fun f => le_iInf fun h => (low_bound h x).trans (leftE_mono f i)

theorem upper_anti (s : Set Fz) : Antitone (upperProfile s) := by
  intro x y i
  have p : past (lowProfile s) x ≤ past (lowProfile s) y :=
    iSup_le fun t => iSup_le fun l => le_iSup_of_le t (le_iSup_of_le (l.trans_le i) le_rfl)
  unfold upperProfile
  by_cases k : past (lowProfile s) x < ⊤
  · rw [ite_eq_left k]
    exact le_top
  rw [ite_eq_right k,ite_eq_right (fun a => k (p.trans_lt a))]
  exact iSup_le fun f => iSup_le fun h => (rightE_anti f i).trans (high_bound h x)

theorem family_normal (c : ∀ f ∈ s, good f) : normalized (familyJoin s) := by
  apply normal_by_levels
  intro a i
  let d := sInf {x | a < lowProfile s x}
  have k : past (lowProfile s) d ≤ a := by
    refine iSup_le fun t => iSup_le fun l => le_of_not_gt ?_
    intro h
    exact l.not_ge (sInf_le h)
  have v : upperProfile s d = ⊤ := ite_eq_left (k.trans_lt i)
  rcases lt_or_ge a (lowProfile s d) with h|h
  · exact ⟨d,lt_inf_iff.mpr ⟨h,i.trans_eq v.symm⟩⟩
  obtain ⟨b,j,l⟩ := exists_between i
  obtain ⟨f,u⟩ := iInf_lt_iff.mp (h.trans_lt j)
  obtain ⟨m,r⟩ := iInf_lt_iff.mp u
  obtain ⟨x,w⟩ := (c f m).1.above l
  have t : d < x := lt_of_not_ge (fun z => r.not_ge (w.le.trans (le_leftE _ z)))
  obtain ⟨y,e,o⟩ := sInf_lt_iff.mp t
  exact ⟨x,lt_inf_iff.mpr ⟨lt_of_lt_of_le e (low_mono s o.le),
    (j.trans w).trans_le ((le_rightE f le_rfl).trans (upper_bound m x))⟩⟩

theorem forced_top (p : normalized h) (v : leftE h ≤ A) (l : past A x < ⊤) :
    rightE h x = ⊤ := by
  have w : peak h ≤ past A x ⊔ rightE h x := by
    apply peak_le
    intro y
    rcases lt_or_ge y x with i|i
    · apply le_sup_of_le_left
      exact (le_leftE h le_rfl).trans ((v y).trans
        (le_iSup_of_le y (le_iSup_of_le i (show A y ≤ A y from le_rfl))))
    exact le_sup_of_le_right (le_rightE _ i)
  exact (sup_hit.mp (top_unique ((show peak h = ⊤ from p).ge.trans w))).resolve_left l.ne

def fuzzyLUB (s : Set Fz) (g : Fz) :=
  good g ∧ (∀ f ∈ s, before f g) ∧
    ∀ h, good h → (∀ f ∈ s, before f h) → before g h

def fuzzyGLB (s : Set Fz) (g : Fz) :=
  good g ∧ (∀ f ∈ s, before g f) ∧
    ∀ h, good h → (∀ f ∈ s, before h f) → before h g

theorem family_lub (c : ∀ f ∈ s, good f) : fuzzyLUB s (familyJoin s) := by
  obtain ⟨p,a,b⟩ := envelope_good (low_mono s) (upper_anti s) (family_normal c)
  refine ⟨p,?_,?_⟩
  · intro f i
    apply (before_good (c f i) p).mpr
    rw [a,b]
    exact ⟨low_bound i,upper_bound i⟩
  intro h m k
  have v (f : Fz) (i : f ∈ s) := (before_good (c f i) m).mp (k f i)
  have u : leftE h ≤ lowProfile s :=
    fun x => le_iInf fun f => le_iInf fun i => (v f i).1 x
  apply (before_good p m).mpr
  rw [a,b]
  refine ⟨u,?_⟩
  intro x
  unfold upperProfile
  split
  · next i => exact (forced_top m.1 u i).ge
  exact iSup_le fun f => iSup_le fun i => (v f i).2 x

def completeL : Prop :=
  ∀ s : Set Fz, (∀ f ∈ s, good f) →
    (∃ g, fuzzyLUB s g) ∧ (∃ g, fuzzyGLB s g)

theorem get_completeL : completeL := by
  intro s c
  let b := {h : Fz | good h ∧ ∀ f ∈ s, before h f}
  have u := family_lub (s:=b) (fun _ i => i.1)
  exact ⟨⟨_,family_lub c⟩,⟨familyJoin b,u.1,
    fun f i => u.2.2 f (c f i) (fun _ h => h.2 f i),
    fun h m k => u.2.1 h ⟨m,k⟩⟩⟩

noncomputable def drastic {X : Type} (e z x y : X) : X :=
  if x = e then y else if y = e then x else z

theorem drastic_unit {X : Type} (e z x : X) : drastic e z x e = x := by
  by_cases i : x = e <;> simp [drastic,i]

theorem drastic_left {X : Type} (e z x : X) : drastic e z e x = x := ite_eq_left rfl

theorem drastic_symm {X : Type} (e z x y : X) : drastic e z x y = drastic e z y x := by
  by_cases i : x = e
  · rw [i,drastic_left,drastic_unit]
  by_cases j : y = e
  · rw [j,drastic_left,drastic_unit]
  simp [drastic,i,j]

theorem drastic_assoc {X : Type} (e z : X) (n : z ≠ e) (x y w : X) :
    drastic e z (drastic e z x y) w = drastic e z x (drastic e z y w) := by
  by_cases i : x = e
  · rw [i,drastic_left,drastic_left]
  by_cases j : y = e
  · rw [j,drastic_unit,drastic_left]
  by_cases k : w = e
  · rw [k,drastic_unit,drastic_unit]
  simp [drastic,i,j,k,n]

noncomputable def abrupt : BOp Pt := drastic ⊤ ⊥

theorem abrupt_norm : ValueNorm abrupt := by
  refine ⟨drastic_symm _ _,drastic_assoc _ _ bot_ne_top,?_,drastic_unit _ _⟩
  intro x y z i
  unfold abrupt
  by_cases v : z = ⊤
  · rw [v,drastic_unit,drastic_unit]
    exact i
  by_cases l : x = ⊤
  · rw [top_unique (l.ge.trans i),l]
  rw [drastic,ite_eq_right l,ite_eq_right v]
  exact bot_le

theorem abrupt_missing (l : ⊥ < x) (v : x < half) : ¬ ∃ t, abrupt half t = x := by
  rintro ⟨t,h⟩
  rw [abrupt,drastic,ite_eq_right half_lt.ne] at h
  split at h
  · exact v.ne' h
  exact l.ne h

def cOp (D : BOp Pt) := Continuous (fun w : Pt × Pt => D w.1 w.2)

theorem cOp.fixR (e : cOp S) (a : Pt) : Continuous (fun x => S x a) :=
  Continuous.comp e (continuous_id.prodMk continuous_const)

theorem cOp.fixL (e : cOp S) (a : Pt) : Continuous (fun x => S a x) :=
  (show Continuous (fun w : Pt × Pt => S w.1 w.2) from e).comp
    (show Continuous (fun t : Pt => (a,t)) from continuous_const.prodMk continuous_id)

theorem ValueNorm.over {ι : Sort*} {u : ι → Pt} (q : ValueNorm S) (e : cOp S)
    (i : ∀ j, S (u j) a ≤ b) : S (⨆ j, u j) a ≤ b := by
  by_contra! n
  obtain ⟨r,v,l⟩ := exists_between n
  have w : S ⊥ a ≤ r := (q.le_l _ _).trans bot_le
  obtain ⟨t,_,h⟩ := intermediate_value_Icc (a:=⊥) (b:=⨆ j, u j)
    bot_le (e.fixR a).continuousOn (show S ⊥ a ≤ r ∧ r ≤ S (⨆ j, u j) a from ⟨w,l.le⟩)
  have s : t < ⨆ j, u j := lt_of_not_ge fun k =>
    l.not_ge ((q.inc _ _ a k).trans h.le)
  obtain ⟨j,m⟩ := lt_iSup_iff.mp s
  exact v.not_ge (h.ge.trans ((q.inc _ _ a m.le).trans (i j)))

theorem ValueNorm.overConv (q : ValueNorm S) (e : cOp S)
    (u : ∀ y z, D y z = x → S (S (f y) (g z)) a ≤ b) : S (conv D S f g x) a ≤ b :=
  q.over e fun y => q.over e fun z => q.over e (u y z)

theorem conv_normal (D : BOp Pt) (q : ValueNorm S) (e : cOp S)
    (u : normalized f) (v : normalized g) : normalized (conv D S f g) := by
  have t : S (peak f) (peak g) ≤ peak (conv D S f g) := by
    refine q.over e fun a => ?_
    rw [q.comm]
    refine q.over e fun b => ?_
    rw [q.comm]
    exact (le_conv (D:=D) rfl).trans (le_peak _ _)
  rw [show peak f = ⊤ from u, show peak g = ⊤ from v, q.unit] at t
  exact top_unique t

theorem conv_symm (p : ValueNorm D) (q : ValueNorm S) (f g : Fz) :
    conv D S f g = conv D S g f := by
  have u (f g : Fz) : conv D S f g ≤ conv D S g f := by
    intro t
    exact conv_le fun y z v => (q.comm _ _).le.trans (le_conv ((p.comm z y).trans v))
  exact le_antisymm (u f g) (u g f)

theorem conv_assoc (p : ValueNorm D) (q : ValueNorm S) (e : cOp S) (f g h : Fz) :
    conv D S (conv D S f g) h = conv D S f (conv D S g h) := by
  funext t
  apply le_antisymm
  · refine conv_le fun u w a => q.overConv e fun y z b => ?_
    subst u
    rw [q.assoc]
    exact (q.incR _ _ _ (le_conv (D:=D) rfl)).trans
      (le_conv ((p.assoc y z w).symm.trans a))
  refine conv_le fun y u a => ?_
  rw [q.comm]
  refine q.overConv e fun z w b => ?_
  subst u
  rw [q.comm,← q.assoc]
  exact (q.inc _ _ _ (le_conv (D:=D) rfl)).trans
    (le_conv ((p.assoc y z w).trans a))

theorem conv_unit (p : ValueNorm D) (q : ValueNorm S) (f : Fz) :
    conv D S f oneF = f := by
  funext t
  apply le_antisymm
  · refine conv_le fun y z v => ?_
    rcases (le_top : z ≤ ⊤).eq_or_lt with i|i
    · subst z
      rw [one_at,q.unit,← v,p.unit]
    rw [one_miss i,q.zero]
    exact bot_le
  exact (show f t ≤ S (f t) (oneF ⊤) by rw [one_at,q.unit]).trans (le_conv (p.unit t))

theorem fConvex.along (m : fConvex f) (u : x ∈ uIcc y z) : f y ⊓ f z ≤ f x := by
  rcases mem_uIcc.mp u with v|v
  · exact m _ _ _ v.1 v.2
  rw [inf_comm]
  exact m _ _ _ v.1 v.2

theorem high_line {U V : Pt → Pt} (c : Continuous U) (m : Monotone V) (n : fConvex f)
    (l : U y ≤ x) (r : x ≤ U z) (p : a < V (f y)) (q : a < V (f z)) :
    ∃ t, U t = x ∧ a < V (f t) := by
  obtain ⟨t,u,v⟩ := intermediate_value_uIcc c.continuousOn (mem_uIcc_of_le l r)
  refine ⟨t,v,?_⟩
  have b := n.along u
  rcases le_total (f y) (f z) with i|i
  · rw [inf_eq_left.mpr i] at b
    exact p.trans_le (m b)
  rw [inf_eq_right.mpr i] at b
  exact q.trans_le (m b)

theorem conv_row (e : cOp D) (q : ValueNorm S) (m : fConvex f)
    (l : D y b ≤ x) (r : x ≤ D z b) (i : a < S (f y) (g b)) (j : a < S (f z) (g b)) :
    a < conv D S f g x := by
  obtain ⟨t,u,v⟩ := high_line (V:=fun w => S w (g b)) (e.fixR b)
    (fun _ _ a => q.inc _ _ _ a) m l r i j
  exact v.trans_le (le_conv u)

theorem conv_col (e : cOp D) (q : ValueNorm S) (m : fConvex g)
    (l : D b y ≤ x) (r : x ≤ D b z) (i : a < S (f b) (g y)) (j : a < S (f b) (g z)) :
    a < conv D S f g x := by
  obtain ⟨t,u,v⟩ := high_line (V:=fun w => S (f b) w) (e.fixL b)
    (fun _ _ a => q.incR _ _ _ a) m l r i j
  exact v.trans_le (le_conv u)

theorem conv_witness (p : a < conv D S f g x) :
    ∃ y z, D y z = x ∧ a < S (f y) (g z) := by
  obtain ⟨y,a⟩ := lt_iSup_iff.mp p
  obtain ⟨z,b⟩ := lt_iSup_iff.mp a
  obtain ⟨u,v⟩ := lt_iSup_iff.mp b
  exact ⟨y,z,u,v⟩

theorem conv_convex (e : cOp D) (q : ValueNorm S) (m : fConvex f) (n : fConvex g) :
    fConvex (conv D S f g) := by
  intro x y z l r
  by_contra! u
  obtain ⟨i,j,v,a⟩ := conv_witness (u.trans_le inf_le_left)
  obtain ⟨k,t,w,b⟩ := conv_witness (u.trans_le inf_le_right)
  subst x
  subst z
  rcases le_total (f i) (f k) with h|h
  · have c := a.trans_le (q.inc _ _ _ h)
    rcases le_total y (D k j) with s|s
    · exact lt_irrefl _ (conv_row e q m l s a c)
    exact lt_irrefl _ (conv_col e q n s r c b)
  have c := b.trans_le (q.inc _ _ _ h)
  rcases le_total y (D i t) with s|s
  · exact lt_irrefl _ (conv_col e q n l s a c)
  exact lt_irrefl _ (conv_row e q m s r c b)

theorem conv_good (d : cOp D) (q : ValueNorm S) (e : cOp S) (m : good f) (n : good g) :
    good (conv D S f g) :=
  ⟨conv_normal D q e m.1 n.1,conv_convex d q m.2 n.2⟩

theorem conv_inc (p : ValueNorm D) (d : cOp D) (q : ValueNorm S) (e : cOp S) :
    fuzzyInc (conv D S) := by
  intro f g h m n o a
  obtain ⟨l,r⟩ := (before_good m n).mp a
  apply (before_good (conv_good d q e m o) (conv_good d q e n o)).mpr
  constructor
  · intro t
    refine leftE_le fun x i => conv_le fun y z j => ?_
    have u := (le_leftE g (le_refl y)).trans (l y)
    refine (q.inc _ _ _ u).trans (q.over e fun b => q.over e fun k => ?_)
    exact (le_conv rfl).trans (le_leftE _ ((p.inc _ _ z k).trans (j.le.trans i)))
  intro t
  refine rightE_le fun x i => conv_le fun y z j => ?_
  have u := (le_rightE f (le_refl y)).trans (r y)
  refine (q.inc _ _ _ u).trans (q.over e fun b => q.over e fun k => ?_)
  exact (le_conv rfl).trans (le_rightE _ ((i.trans j.ge).trans (p.inc _ _ z k)))

theorem conv_band (p : ValueNorm D) (v : cOp D) (q : ValueNorm S) (i : a ≤ b) (j : c ≤ d) :
    conv D S (band a b) (band c d) = band (D a c) (D b d) := by
  have w := conv_convex v q (band_good i).2 (band_good j).2
  have l : conv D S (band a b) (band c d) (D a c) = ⊤ := by
    apply top_unique
    refine le_trans ?_ (le_conv (D:=D) (y:=a) (z:=c) rfl)
    rw [band_at le_rfl i,band_at le_rfl j,q.unit]
  have r : conv D S (band a b) (band c d) (D b d) = ⊤ := by
    apply top_unique
    refine le_trans ?_ (le_conv (D:=D) (y:=b) (z:=d) rfl)
    rw [band_at i le_rfl,band_at j le_rfl,q.unit]
  funext x
  by_cases h : D a c ≤ x ∧ x ≤ D b d
  · rw [band_at h.1 h.2]
    have k := w _ _ _ h.1 h.2
    rw [l,r,inf_idem] at k
    exact top_unique k
  rw [band_miss h]
  apply bot_unique
  refine conv_le fun y z u => ?_
  by_cases s : a ≤ y ∧ y ≤ b
  · have m : ¬(c ≤ z ∧ z ≤ d) := fun t =>
      h ⟨(p.both s.1 t.1).trans u.le,u.ge.trans (p.both s.2 t.2)⟩
    rw [band_miss m,q.zero]
  exact (q.le_l _ _).trans (band_miss s).le

theorem norm_conv (p : ValueNorm D) (v : cOp D) (q : ValueNorm S) (e : cOp S) :
    RestrictedNorm (conv D S) := by
  have m : FuzzyMonoid (conv D S) :=
    ⟨fun _ _ => conv_good v q e,fun _ _ _ _ => conv_symm p q _ _,
      fun _ _ _ _ _ _ => conv_assoc p q e _ _ _,fun _ _ => conv_unit p q _⟩
  refine ⟨⟨m,conv_inc p v q e⟩,⟨?_,fun a b => ⟨D a b,conv_band p v q le_rfl le_rfl⟩,
    fun _ _ _ _ i j => ⟨_,_,p.both i j,conv_band p v q i j⟩⟩⟩
  intro a b i
  unfold fullF
  rw [conv_band p v q bot_le i,p.leftUnit,p.comm,p.zero]

structure ValueConorm (S : BOp Pt) : Prop where
  comm : ∀ x y, S x y = S y x
  assoc : ∀ x y z, S (S x y) z = S x (S y z)
  inc : ∀ x y z, x ≤ y → S x z ≤ S y z
  unit : ∀ x, S x ⊥ = x

theorem ValueConorm.flip (p : ValueConorm D) : ValueNorm (reverseOp D) := by
  refine ⟨fun _ _ => congrArg rev (p.comm _ _),?_,
    fun _ _ _ l => rev_le.mpr (p.inc _ _ _ (rev_le.mpr l)),?_⟩
  · intro x y z
    simp only [reverseOp,rev_rev,p.assoc]
  intro x
  simp only [reverseOp,rev_top,p.unit,rev_rev]

theorem ValueNorm.flip (p : ValueNorm D) : ValueConorm (reverseOp D) := by
  refine ⟨fun _ _ => congrArg rev (p.comm _ _),?_,
    fun _ _ _ l => rev_le.mpr (p.inc _ _ _ (rev_le.mpr l)),?_⟩
  · intro x y z
    simp only [reverseOp,rev_rev,p.assoc]
  intro x
  simp only [reverseOp,rev_bot,p.unit,rev_rev]

theorem cOp.flip (e : cOp D) : cOp (reverseOp D) := by
  have b : Continuous rev := unitInterval.continuous_symm
  exact b.comp ((show Continuous (fun w : Pt × Pt => D w.1 w.2) from e).comp
    ((b.comp continuous_fst).prodMk (b.comp continuous_snd)))

structure RestrictedConorm (P : BOp Fz) : Prop where
  closed : ∀ f g, good f → good g → good (P f g)
  comm : ∀ f g, good f → good g → P f g = P g f
  assoc : ∀ f g h, good f → good g → good h → P (P f g) h = P f (P g h)
  unit : ∀ f, good f → P f zeroF = f
  inc : fuzzyInc P
  full : ∀ a b, a ≤ b → P fullF (band a b) = band a ⊤
  atoms : ∀ a b, ∃ c, P (atom a) (atom b) = atom c
  segments : ∀ a b c d, a ≤ b → c ≤ d → ∃ s t, s ≤ t ∧ P (band a b) (band c d) = band s t

noncomputable def dualF (P : BOp Fz) (f g : Fz) := mirror (P (mirror f) (mirror g))

theorem dual_dual (P : BOp Fz) : dualF (dualF P) = P := by
  funext f g
  simp only [dualF,mirror_mirror]

theorem dual_conv (D S : BOp Pt) : dualF (conv D S) = conv (reverseOp D) S := by
  funext f g
  rw [dualF,mirror_conv,mirror_mirror,mirror_mirror]

theorem dual_inc (u : ∀ f g, good f → good g → good (P f g))
    (v : fuzzyInc P) : fuzzyInc (dualF P) := by
  intro f g h m n o t
  exact mirrored_before (u _ _ n.mirrorGood o.mirrorGood) (u _ _ m.mirrorGood o.mirrorGood)
    (v _ _ _ n.mirrorGood m.mirrorGood o.mirrorGood (mirrored_before m n t))

theorem dual_atoms (u : ∀ a b, ∃ c, P (atom a) (atom b) = atom c) (a b : Pt) :
    ∃ c, dualF P (atom a) (atom b) = atom c := by
  obtain ⟨c,v⟩ := u (rev a) (rev b)
  exact ⟨rev c,by rw [dualF,mirror_atom,mirror_atom,v,mirror_atom]⟩

theorem dual_bands (u : ∀ a b c d, a ≤ b → c ≤ d →
    ∃ s t, s ≤ t ∧ P (band a b) (band c d) = band s t) (a b c d : Pt)
    (l : a ≤ b) (r : c ≤ d) :
    ∃ s t, s ≤ t ∧ dualF P (band a b) (band c d) = band s t := by
  obtain ⟨s,t,i,v⟩ := u _ _ _ _ (rev_le.mpr l) (rev_le.mpr r)
  exact ⟨rev t,rev s,rev_le.mpr i,by rw [dualF,mirror_band,mirror_band,v,mirror_band]⟩

theorem RestrictedNorm.flip (p : RestrictedNorm P) : RestrictedConorm (dualF P) := by
  refine ⟨fun _ _ m n => (p.closed _ _ m.mirrorGood n.mirrorGood).mirrorGood,
    fun _ _ m n => congrArg mirror (p.comm _ _ m.mirrorGood n.mirrorGood),?_,?_,
    dual_inc p.closed p.inc,?_,dual_atoms p.atoms,dual_bands p.segments⟩
  · intro f g h m n o
    simp only [dualF,mirror_mirror,p.assoc _ _ _ m.mirrorGood n.mirrorGood o.mirrorGood]
  · intro f m
    rw [dualF,mirror_zero,p.unit _ m.mirrorGood,mirror_mirror]
  intro a b i
  rw [dualF,mirror_full,mirror_band,p.full _ _ (rev_le.mpr i),mirror_band,rev_rev,rev_bot]

theorem RestrictedConorm.flip (p : RestrictedConorm P) : RestrictedNorm (dualF P) := by
  refine ⟨⟨⟨fun _ _ m n => (p.closed _ _ m.mirrorGood n.mirrorGood).mirrorGood,
    fun _ _ m n => congrArg mirror (p.comm _ _ m.mirrorGood n.mirrorGood),?_,?_⟩,
    dual_inc p.closed p.inc⟩,⟨?_,dual_atoms p.atoms,dual_bands p.segments⟩⟩
  · intro f g h m n o
    simp only [dualF,mirror_mirror,p.assoc _ _ _ m.mirrorGood n.mirrorGood o.mirrorGood]
  · intro f m
    rw [dualF,mirror_unit,p.unit _ m.mirrorGood,mirror_mirror]
  intro a b i
  rw [dualF,mirror_full,mirror_band,p.full _ _ (rev_le.mpr i),mirror_band,rev_top,rev_rev]

def restrictCases : Prop :=
  (∀ D S : BOp Pt, ValueNorm D → cOp D → ValueNorm S → cOp S → RestrictedNorm (conv D S)) ∧
  (∀ D S : BOp Pt, ValueConorm D → cOp D → ValueNorm S → cOp S → RestrictedConorm (conv D S))

theorem get_restrictCases : restrictCases := by
  refine ⟨fun _ _ => norm_conv,?_⟩
  intro D S p v q e
  have h := (norm_conv p.flip v.flip q e).flip
  rwa [dual_conv,reverse_reverse] at h

def claim_1 : Prop := ∀ f g : Fz,
  (before f g ↔ rightE f ⊓ g ≤ f ∧ f ≤ rightE g) ∧
  (prior f g ↔ f ⊓ leftE g ≤ g ∧ g ≤ leftE f) ∧
  (f ≤ leftE f ∧ f ≤ rightE f) ∧
  (leftE (leftE f) = leftE f ∧ rightE (rightE f) = rightE f) ∧
  (rightE (leftE f) = leftE (rightE f) ∧ leftE (rightE f) = fun _ => peak f)

theorem prove_claim_1 : claim_1 := by
  intro f g
  obtain ⟨_,idp,m,n,p,q,_⟩ := get_envProperties f g
  exact ⟨p,q,⟨fun t => le_leftE f le_rfl,fun t => le_rightE f le_rfl⟩,idp,m.trans n.symm,n⟩

def claim_2 : Prop :=
  ∀ f g : Fz, good f → good g → (before f g ↔ leftE g ≤ leftE f ∧ rightE f ≤ rightE g)

theorem prove_claim_2 : claim_2 := fun _ _ p q => before_good p q

def claim_3 : Prop := ∀ f : Fz, leftE f ⊥ = f ⊥ ∧ rightE f ⊤ = f ⊤

theorem prove_claim_3 : claim_3 := fun f => ⟨leftE_bot f,rightE_top f⟩

def claim_4 : Prop :=
  ∀ S : BOp Pt, ValueNorm S → ∀ x y, S x y = ⊤ ↔ x = ⊤ ∧ y = ⊤

theorem prove_claim_4 : claim_4 := fun _ p => p.hit

def claim_5 : Prop :=
  ∀ D S : BOp Pt, ValueNorm D → cOp D → ∀ f g, conv D S f g ⊤ = S (f ⊤) (g ⊤)

theorem prove_claim_5 : claim_5 := fun _ S p _ => conv_top p S

noncomputable def ramp (x : Pt) : Fz := fun t =>
  ⟨((x : ℝ)-1)*t+1,by
    constructor
    · nlinarith [t.property.2,mul_nonneg x.property.1 t.property.1]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr x.property.2) t.property.1]⟩

theorem ramp0 (x : Pt) : ramp x ⊥ = ⊤ := by
  apply Subtype.ext
  change ((x : ℝ)-1) * 0 + 1 = 1
  ring

theorem ramp1 (x : Pt) : ramp x ⊤ = x := by
  apply Subtype.ext
  change ((x : ℝ)-1) * 1 + 1 = x
  ring

theorem rampDown (x : Pt) : Antitone (ramp x) := by
  intro s t h
  exact add_le_add_left (mul_le_mul_of_nonpos_left (show (s : ℝ) ≤ t from h)
    (sub_nonpos.mpr x.property.2)) 1

theorem rampGood (x : Pt) : good (ramp x) :=
  ⟨top_unique ((ramp0 x).ge.trans (le_peak _ _)),fun _ _ _ _ h =>
    inf_le_right.trans (rampDown x h)⟩

def scalarComm (S : BOp Pt) := ∀ x y, S x y = S y x
def scalarAssoc (S : BOp Pt) := ∀ x y z, S (S x y) z = S x (S y z)
def onComm (P : BOp Fz) := ∀ f g, good f → good g → P f g = P g f
def onAssoc (P : BOp Fz) :=
  ∀ f g h, good f → good g → good h → P (P f g) h = P f (P g h)

theorem swapConv (p : scalarComm D) (q : scalarComm S) (f g : Fz) :
    conv D S f g = conv D S g f := by
  have t (a b : Fz) : conv D S a b ≤ conv D S b a := fun _ =>
    conv_le fun y z h => (q _ _).le.trans (le_conv ((p z y).trans h))
  exact le_antisymm (t _ _) (t _ _)

theorem readComm (p : ValueNorm D) (h : onComm (conv D S)) : scalarComm S := by
  intro a b
  have t := congrFun (h _ _ (rampGood a) (rampGood b)) ⊤
  simpa only [conv_top p,ramp1] using t

theorem readAssoc (p : ValueNorm D) (h : onAssoc (conv D S)) : scalarAssoc S := by
  intro a b c
  have t := congrFun (h _ _ _ (rampGood a) (rampGood b) (rampGood c)) ⊤
  simpa only [conv_top p,ramp1] using t

def claim_6 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E →
    ((onComm (conv D S) ∧ onComm (conv E S)) ↔ scalarComm S) ∧
    (onAssoc (conv D S) ∧ onAssoc (conv E S) → scalarAssoc S)

theorem prove_claim_6 : claim_6 := by
  intro D E S p _ q
  exact ⟨⟨fun h => readComm p h.1,fun h =>
    ⟨fun f g _ _ => swapConv p.comm h f g,fun f g _ _ => swapConv q.comm h f g⟩⟩,
    fun h => readAssoc p h.1⟩

def claim_7 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E →
    (((∀ f g, conv D S f g = conv D S g f) ∧ (∀ f g, conv E S f g = conv E S g f)) ↔
      scalarComm S) ∧
    ((∀ f g h, conv D S (conv D S f g) h = conv D S f (conv D S g h)) ∧
      (∀ f g h, conv E S (conv E S f g) h = conv E S f (conv E S g h)) → scalarAssoc S)

theorem prove_claim_7 : claim_7 := by
  intro D E S p _ q
  exact ⟨⟨fun h => readComm p (fun f g _ _ => h.1 f g),
    fun h => ⟨swapConv p.comm h,swapConv q.comm h⟩⟩,
    fun h => readAssoc p (fun f g k _ _ _ => h.1 f g k)⟩

theorem rampProfiles (a : Pt) : leftE (ramp a) = (fun _ => ⊤) ∧ rightE (ramp a) = ramp a := by
  constructor
  · funext x
    exact top_unique ((ramp0 a).ge.trans (le_leftE _ bot_le))
  funext x
  exact le_antisymm (rightE_le fun _ h => rampDown a h) (le_rightE _ le_rfl)

theorem rampOrder (h : x ≤ y) : before (ramp x) (ramp y) := by
  apply (before_good (rampGood x) (rampGood y)).mpr
  rw [(rampProfiles _).1,(rampProfiles _).1,(rampProfiles _).2,(rampProfiles _).2]
  refine ⟨le_rfl,fun t => ?_⟩
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (sub_le_sub (show (x : ℝ) ≤ y from h) (le_refl 1)) t.property.1) 1

theorem readValues (p : ValueNorm D) (q : BasicNorm (conv D S)) : ValueNorm S := by
  refine ⟨readComm p q.comm,readAssoc p q.assoc,?_,?_⟩
  · intro a b t h
    have l := last_inc (q.inc _ _ _ (rampGood a) (rampGood b) (rampGood t) (rampOrder h))
    simpa only [conv_top p,ramp1] using l
  intro a
  have l := congrFun (q.unit _ (rampGood a)) ⊤
  simpa only [conv_top p,ramp1,one_at] using l

def claim_8 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D → BasicNorm (conv D S) →
    ∀ x, S ⊥ x = ⊥ ∧ S x ⊥ = ⊥

theorem prove_claim_8 : claim_8 := by
  intro D S p _ q x
  have s := readValues p q
  exact ⟨(s.comm _ _).trans (s.zero x),s.zero x⟩

def claim_9 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D → BasicNorm (conv D S) →
    ∀ x, S ⊤ x = x ∧ S x ⊤ = x

theorem prove_claim_9 : claim_9 := by
  intro D S p _ q x
  have s := readValues p q
  exact ⟨s.leftUnit x,s.unit x⟩

def claim_10 : Prop := ∀ x, leftE (ramp x) = (fun _ => ⊤) ∧ rightE (ramp x) = ramp x

theorem prove_claim_10 : claim_10 := rampProfiles

def claim_11 : Prop := ∀ x y, x ≤ y → before (ramp x) (ramp y)

theorem prove_claim_11 : claim_11 := fun _ _ => rampOrder

def claim_12 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D → BasicNorm (conv D S) →
  ∀ y : Pt, ⊥ < y → y < ⊤ → Monotone (fun x => S x y) ∧ Monotone (S y)

theorem prove_claim_12 : claim_12 := by
  intro D S p _ q y _ _
  have s := readValues p q
  exact ⟨fun _ _ h => s.inc _ _ _ h,fun _ _ h => s.incR _ _ _ h⟩

def claim_13 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D → BasicNorm (conv D S) → ValueNorm S

theorem prove_claim_13 : claim_13 := fun _ _ p _ => readValues p

structure BasicConorm (P : BOp Fz) : Prop where
  closed : ∀ f g, good f → good g → good (P f g)
  comm : onComm P
  assoc : onAssoc P
  unit : ∀ f, good f → P f zeroF = f
  inc : fuzzyInc P

theorem RestrictedConorm.basic (p : RestrictedConorm P) : BasicConorm P :=
  ⟨p.closed,p.comm,p.assoc,p.unit,p.inc⟩

theorem BasicConorm.flip (p : BasicConorm P) : BasicNorm (dualF P) := by
  refine ⟨⟨fun _ _ m n => (p.closed _ _ m.mirrorGood n.mirrorGood).mirrorGood,
    fun _ _ m n => congrArg mirror (p.comm _ _ m.mirrorGood n.mirrorGood),?_,?_⟩,
    dual_inc p.closed p.inc⟩
  · intro f g h m n o
    simp only [dualF,mirror_mirror,p.assoc _ _ _ m.mirrorGood n.mirrorGood o.mirrorGood]
  intro f m
  rw [dualF,mirror_unit,p.unit _ m.mirrorGood,mirror_mirror]

theorem fromDual (p : BasicConorm (conv D S)) : BasicNorm (conv (reverseOp D) S) := by
  rw [← dual_conv]
  exact p.flip

def claim_14 : Prop :=
  ∀ D S : BOp Pt, ValueConorm D → cOp D → BasicConorm (conv D S) → ValueNorm S

theorem prove_claim_14 : claim_14 := fun _ _ p _ q => readValues p.flip (fromDual q)

theorem strengthen (p : ValueNorm D) (d : cOp D) (m : BasicNorm (conv D S)) :
    RestrictedNorm (conv D S) := by
  have q := readValues p m
  refine ⟨m,⟨?_,fun a b => ⟨D a b,conv_band p d q le_rfl le_rfl⟩,
    fun _ _ _ _ i j => ⟨_,_,p.both i j,conv_band p d q i j⟩⟩⟩
  intro a b i
  unfold fullF
  rw [conv_band p d q bot_le i,p.leftUnit,p.comm,p.zero]

theorem strengthenDual (p : ValueConorm D) (d : cOp D) (m : BasicConorm (conv D S)) :
    RestrictedConorm (conv D S) := by
  have t := (strengthen p.flip d.flip (fromDual m)).flip
  rwa [dual_conv,reverse_reverse] at t

def claim_15 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E → cOp E →
    (BasicNorm (conv D S) → RestrictedNorm (conv D S)) ∧
    (BasicConorm (conv E S) → RestrictedConorm (conv E S)) ∧
    ((BasicNorm (conv D S) ∨ BasicConorm (conv E S)) → ValueNorm S)

theorem prove_claim_15 : claim_15 :=
  fun _ _ _ p d q e => ⟨strengthen p d,strengthenDual q e,
    fun h => h.elim (readValues p) (prove_claim_14 _ _ q e)⟩

def fiveWays (D E S : BOp Pt) :=
    (ValueNorm S ↔ RestrictedNorm (conv D S)) ∧
    (ValueNorm S ↔ BasicNorm (conv D S)) ∧
    (ValueNorm S ↔ RestrictedConorm (conv E S)) ∧
    (ValueNorm S ↔ BasicConorm (conv E S))

def claim_16 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E → cOp E → cOp S → fiveWays D E S

theorem prove_claim_16 : claim_16 := by
  intro D E S p d q e s
  have u := fun t : ValueNorm S => norm_conv p d t s
  have v := fun t : ValueNorm S => get_restrictCases.2 E S q e t s
  exact ⟨⟨u,fun t => readValues p t.toBasicNorm⟩,
    ⟨fun t => (u t).toBasicNorm,readValues p⟩,
    ⟨v,fun t => prove_claim_14 E S q e t.basic⟩,
    ⟨fun t => (v t).basic,prove_claim_14 E S q e⟩⟩

theorem atomAt (a : Pt) : atom a a = ⊤ := band_at le_rfl le_rfl

theorem atomMiss {a x : Pt} (h : x ≠ a) : atom a x = ⊥ :=
  band_miss fun t => h (le_antisymm t.2 t.1)

theorem atomInj : Function.Injective atom := by
  intro a b h
  by_contra k
  exact top_ne_bot ((atomAt a).symm.trans ((congrFun h a).trans (atomMiss k)))

theorem atomOrder (a b : Pt) : before (atom a) (atom b) ↔ a ≤ b := by
  have k : meetF (atom a) (atom b) = atom (a ⊓ b) := meet_band le_rfl le_rfl
  rw [before,k,atomInj.eq_iff,inf_eq_left]

def claim_17 : Prop := ∀ a b, before (atom a) (atom b) ↔ a ≤ b

theorem prove_claim_17 : claim_17 := atomOrder

theorem actAtom (p : ValueNorm S) (D : BOp Pt) (a b : Pt) :
    conv D S (atom a) (atom b) = atom (D a b) := by
  funext x
  by_cases h : x = D a b
  · subst x
    rw [atomAt]
    apply top_unique
    refine le_trans ?_ (le_conv (f:=atom a) (g:=atom b) (D:=D) (S:=S) (y:=a) (z:=b) rfl)
    rw [atomAt,atomAt,p.unit]
  rw [atomMiss h]
  apply bot_unique
  apply conv_le
  intro y z e
  by_cases k : y = a
  · have l : z ≠ b := fun t => h (e.symm.trans (congrArg₂ D k t))
    rw [atomMiss l,p.zero]
  rw [atomMiss k,p.comm,p.zero]

def claim_18 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S →
  ∀ a b, conv D S (atom a) (atom b) = atom (D a b)

theorem prove_claim_18 : claim_18 := fun _ _ p _ => actAtom p _

theorem opComm (p : ValueNorm S) (h : onComm (conv D S)) : scalarComm D := by
  intro a b
  have t := h _ _ (atom_good a) (atom_good b)
  apply atomInj
  simpa only [actAtom p] using t

theorem opAssoc (p : ValueNorm S) (h : onAssoc (conv D S)) : scalarAssoc D := by
  intro a b c
  have t := h _ _ _ (atom_good a) (atom_good b) (atom_good c)
  apply atomInj
  simpa only [actAtom p] using t

def claim_19 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S →
    (onComm (conv D S) ↔ scalarComm D) ∧ (onAssoc (conv D S) → scalarAssoc D)

theorem prove_claim_19 : claim_19 := fun _ _ p _ =>
  ⟨⟨opComm p,fun h f g _ _ => swapConv h p.comm f g⟩,opAssoc p⟩

theorem opInc (q : ValueNorm S) (h : fuzzyInc (conv D S)) :
    ∀ x y z, x ≤ y → D x z ≤ D y z := by
  intro a b c m
  have t := h _ _ _ (atom_good a) (atom_good b) (atom_good c) ((atomOrder a b).mpr m)
  simpa only [actAtom q,atomOrder] using t

theorem opUnit (q : ValueNorm S) {u : Pt}
    (h : ∀ f, good f → conv D S f (atom u) = f) (x : Pt) : D x u = x := by
  apply atomInj
  simpa only [actAtom q] using h _ (atom_good x)

theorem readOp (q : ValueNorm S) (h : BasicNorm (conv D S)) : ValueNorm D :=
  ⟨opComm q h.comm,opAssoc q h.assoc,opInc q h.inc,opUnit q h.unit⟩

theorem readCo (q : ValueNorm S) (h : BasicConorm (conv D S)) : ValueConorm D :=
  ⟨opComm q h.comm,opAssoc q h.assoc,opInc q h.inc,opUnit q h.unit⟩

def claim_20 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S → BasicNorm (conv D S) →
  ∀ x, D ⊤ x = x ∧ D x ⊤ = x

theorem prove_claim_20 : claim_20 := fun _ _ p _ h x =>
  ⟨(readOp p h).leftUnit x,(readOp p h).unit x⟩

def claim_21 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S → BasicNorm (conv D S) →
  ∀ y, ⊥ < y → y < ⊤ → Monotone (fun x => D x y) ∧ Monotone (D y)

theorem prove_claim_21 : claim_21 := fun _ _ p _ h _ _ _ =>
  ⟨fun _ _ k => (readOp p h).inc _ _ _ k,fun _ _ k => (readOp p h).incR _ _ _ k⟩

def claim_22 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S → cOp D →
    (ValueNorm D ↔ RestrictedNorm (conv D S)) ∧ (ValueNorm D ↔ BasicNorm (conv D S))

theorem prove_claim_22 : claim_22 := by
  intro S D p s d
  have t := fun h : ValueNorm D => norm_conv h d p s
  exact ⟨⟨t,fun h => readOp p h.toBasicNorm⟩,⟨fun h => (t h).toBasicNorm,readOp p⟩⟩

def claim_23 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S → cOp D →
    (ValueConorm D ↔ RestrictedConorm (conv D S)) ∧
    (ValueConorm D ↔ BasicConorm (conv D S))

theorem prove_claim_23 : claim_23 := by
  intro S D p s d
  have t := fun h : ValueConorm D => get_restrictCases.2 _ _ h d p s
  exact ⟨⟨t,fun h => readCo p h.basic⟩,⟨fun h => (t h).basic,readCo p⟩⟩

def claim_24 : Prop := ∀ f g : Fz,
    mirror (meetF f g) = joinF (mirror f) (mirror g) ∧
    mirror (joinF f g) = meetF (mirror f) (mirror g)

theorem prove_claim_24 : claim_24 := get_deMorgan.1

def claim_25 : Prop :=
  ¬ ((∀ f g, meetF f (joinF f g) = f) ∧ (∀ f g, joinF f (meetF f g) = f))

theorem prove_claim_25 : claim_25 := by
  obtain ⟨f,g,k,_⟩ := get_deMorgan.2
  exact fun t => k (t.1 f g)

def claim_26 : Prop := orderLaws before ∧ orderLaws prior

theorem prove_claim_26 : claim_26 := ⟨beforeLaws,priorLaws⟩

def claim_27 : Prop :=
  (∀ f, good f → good (mirror f)) ∧
  (∀ f g, good f → good g →
    good (meetF f g) ∧ good (joinF f g) ∧
    (∀ z, good z → (before z (meetF f g) ↔ before z f ∧ before z g)) ∧
    (∀ z, good z → (before (joinF f g) z ↔ before f z ∧ before g z))) ∧
  ∀ s : Set Fz, (∀ f ∈ s, good f) →
    (∃ g, fuzzyLUB s g) ∧ (∃ g, fuzzyGLB s g)

theorem prove_claim_27 : claim_27 := by
  refine ⟨fun _ p => p.mirrorGood,?_,get_completeL⟩
  intro f g p q
  refine ⟨p.meet q,p.join q,?_,?_⟩
  · intro z h
    rw [before_good h (p.meet q), before_good h p,before_good h q,
      left_meet p.1 q.1,right_meet,sup_le_iff,le_inf_iff]
    tauto
  intro z h
  rw [before_good (p.join q) h,before_good p h,before_good q h,
    left_join,right_join p.1 q.1,le_inf_iff,sup_le_iff]
  tauto

def claim_28 : Prop :=
  good zeroF ∧ good oneF ∧ ∀ f, good f → before zeroF f ∧ before f oneF

theorem prove_claim_28 : claim_28 := get_partialBounds.2.2.2.2

def claim_29 : Prop := ∀ f, Monotone (leftE f) ∧ Antitone (rightE f)

theorem prove_claim_29 : claim_29 := fun f => ⟨leftE_mono f,rightE_anti f⟩

noncomputable def cutRise (x : Pt) : Fz := fun t => if t < x then ⊥ else t

def claim_30 : Prop := ∀ x, Monotone (cutRise x) ∧ good (cutRise x)

theorem prove_claim_30 : claim_30 := by
  intro x
  have m : Monotone (cutRise x) := by
    intro y z h
    by_cases t : y < x
    · rw [cutRise,ite_eq_left t]
      exact bot_le
    rw [cutRise,cutRise,ite_eq_right t,ite_eq_right (not_lt.mpr ((not_lt.mp t).trans h))]
    exact h
  have k : cutRise x ⊤ = ⊤ := ite_eq_right (not_lt.mpr le_top)
  exact ⟨m,top_unique (k.ge.trans (le_peak _ _)),fun _ _ _ h _ => inf_le_left.trans (m h)⟩

def claim_31 : Prop := (∀ x, Antitone (ramp x) ∧ good (ramp x) ∧
    ramp x ⊥ = ⊤ ∧ ramp x ⊤ = x) ∧
    (∀ t, ramp ⊤ t = ⊤ ∧ ramp ⊥ t = rev t) ∧
    (∀ x y, x ≤ y → ramp x ≤ ramp y)

theorem prove_claim_31 : claim_31 := by
  refine ⟨fun x => ⟨rampDown x,rampGood x,ramp0 x,ramp1 x⟩,?_,?_⟩
  · intro t
    constructor
    · apply Subtype.ext
      change ((1 : ℝ)-1)*t+1 = 1
      ring
    apply Subtype.ext
    change ((0 : ℝ)-1)*t+1 = 1-t
    ring
  intro x y h
  have w := ((before_good (rampGood x) (rampGood y)).mp (rampOrder h)).2
  rw [(rampProfiles _).2,(rampProfiles _).2] at w
  exact w

def fibreValues (D S : BOp Pt) (f g : Fz) (x : Pt) :=
  {w : ℝ | ∃ y z, D y z = x ∧ w = (S (f y) (g z) : ℝ)}

theorem missing_fibre (D S : BOp Pt) (f g : Fz) (x : Pt)
    (p : ¬ ∃ y z, D y z = x) :
    (¬ ∃ s : ℝ, IsLUB (fibreValues D S f g x) s) ∧ conv D S f g x = ⊥ := by
  refine ⟨?_,bot_unique (conv_le fun y z e => (p ⟨y,z,e⟩).elim)⟩
  rintro ⟨s,q⟩
  have h : s ≤ s-1 := q.2 (by
    rintro _ ⟨y,z,t,_⟩
    exact (p ⟨y,z,t⟩).elim)
  linarith

def claim_32 : Prop := ∀ D : BOp Pt,
  (Function.Surjective (Function.uncurry D) ↔
    ∀ x, ({p : Pt × Pt | D p.1 p.2 = x} : Set _).Nonempty) ∧
  (∀ (S : BOp Pt) (f g : Fz) (x : Pt), (¬ ∃ y z, D y z = x) →
    (¬ ∃ s : ℝ, IsLUB (fibreValues D S f g x) s) ∧ conv D S f g x = ⊥)

theorem prove_claim_32 : claim_32 := fun D => ⟨Iff.rfl,missing_fibre D⟩

def claim_33 : Prop := ∀ D E S : BOp Pt, ValueNorm D → ValueConorm E →
  RestrictedNorm (conv D S) ∨ RestrictedConorm (conv E S) → ValueNorm S

theorem prove_claim_33 : claim_33 := by
  intro D E S p q h
  exact h.elim (recover_values p) (fun m => readValues q.flip (fromDual m.basic))

def claim_34 : Prop := ∀ D S : BOp Pt, ValueNorm S → cOp S →
    Function.Surjective (Function.uncurry D) → RestrictedNorm (conv D S) → ValueNorm D

theorem prove_claim_34 : claim_34 := fun _ _ p _ _ h => readOp p h.toBasicNorm

noncomputable def minOp : BOp Pt := (· ⊓ ·)
noncomputable def mulOp : BOp Pt := (· * ·)

theorem minN : ValueNorm minOp :=
  ⟨inf_comm,inf_assoc,fun _ _ _ h => inf_le_inf_right _ h,inf_top_eq⟩

theorem mulN : ValueNorm mulOp :=
  ⟨mul_comm,mul_assoc,fun _ _ _ h => mul_le_mul_of_nonneg_right h (show (0:Pt) ≤ _ from bot_le),fun _ => mul_one _⟩

theorem minC : cOp minOp := continuous_fst.min continuous_snd
theorem mulC : cOp mulOp := continuous_fst.mul continuous_snd

noncomputable def missingPeak (x : Pt) : Pt := if x = ⊤ then ⊥ else x

theorem missingPeak_lt (x : Pt) : missingPeak x < ⊤ := by
  by_cases h : x = ⊤
  · rw [missingPeak,ite_eq_left h]
    exact bot_lt_top
  rw [missingPeak,ite_eq_right h]
  exact lt_top_iff_ne_top.mpr h

theorem missingPeak_good : good missingPeak := by
  constructor
  · apply top_unique
    by_contra! h
    obtain ⟨y,l,u⟩ := exists_between h
    exact l.not_ge ((le_of_eq (show y = missingPeak y by rw [missingPeak,ite_eq_right u.ne])).trans
      (le_peak _ y))
  intro a b c h k
  by_cases e : b = ⊤
  · rw [top_unique (e.ge.trans k),e]
    exact inf_le_right
  have z := (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr e)).ne
  exact inf_le_left.trans (show missingPeak a ≤ missingPeak b by
    rw [missingPeak,ite_eq_right z,missingPeak,ite_eq_right e]
    exact h)

theorem no_normal_output (D : BOp Pt) :
    ¬ normalized (conv D abrupt missingPeak missingPeak) := by
  have h : peak (conv D abrupt missingPeak missingPeak) ≤ ⊥ := by
    refine peak_le fun _ => conv_le fun y z _ => ?_
    rw [abrupt,drastic,ite_eq_right (missingPeak_lt y).ne,ite_eq_right (missingPeak_lt z).ne]
  exact fun p => top_ne_bot (p.symm.trans (bot_unique h))

theorem no_closed_at_min : ¬ BasicNorm (conv minOp abrupt) :=
  fun p => no_normal_output minOp (p.closed _ _ missingPeak_good missingPeak_good).1

theorem no_closed_at_max : ¬ BasicConorm (conv (reverseOp minOp) abrupt) :=
  fun p => no_normal_output (reverseOp minOp) (p.closed _ _ missingPeak_good missingPeak_good).1

def claim_35 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E → cOp E → fiveWays D E S

theorem refute_claim_35 : ¬ claim_35 := by
  intro t
  have q := t minOp (reverseOp minOp) abrupt minN minC minN.flip minC.flip
  exact no_closed_at_min (q.2.1.mp abrupt_norm)

def claim_36 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → ValueConorm E → ValueNorm S →
    RestrictedNorm (conv D S) ∧ RestrictedConorm (conv E S)

theorem refute_claim_36 : ¬ claim_36 := by
  intro t
  have q := (t abrupt (reverseOp abrupt) minOp abrupt_norm abrupt_norm.flip minN).1
  obtain ⟨x,h,k⟩ := exists_between half_pos
  exact abrupt_missing h k (recover_gaps abrupt_norm q half x k.le)

def claim_37 : Prop :=
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E → cOp E →
    ValueNorm S → cOp S →
      RestrictedNorm (conv D S) ∧ RestrictedConorm (conv E S)

theorem prove_claim_37 : claim_37 := fun _ E S p d q e s t =>
  ⟨norm_conv p d s t,get_restrictCases.2 E S q e s t⟩

structure StationaryFuzzy {X : Type*} (M : X → X → Pt) (S : BOp Pt) : Prop where
  tnorm : ValueNorm S
  cont : cOp S
  pos : ∀ x y, ⊥ < M x y
  sep : ∀ x y, M x y = ⊤ ↔ x = y
  symm : ∀ x y, M x y = M y x
  triangle : ∀ x y z, S (M x y) (M y z) ≤ M x z

def claim_38 : Prop :=
  ∀ (X : Type*) (M : X → X → Pt) (S : BOp Pt), StationaryFuzzy M S →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ x y u v, 1 - δ < min (M x u : ℝ) (M y v : ℝ) →
         |(M x y : ℝ) - M u v| < ε

theorem distPt (a b : Pt) : dist a b = |(a : ℝ) - b| := rfl

theorem prove_claim_38 : claim_38 := by
  intro X M S m ε e
  have u : UniformContinuous (fun p : Pt × Pt => S p.1 p.2) :=
    CompactSpace.uniformContinuous_of_continuous m.cont
  obtain ⟨r,hr,tr⟩ := Metric.uniformContinuous_iff.mp u (ε/2) (by linarith)
  let δ := min r (1/2)
  have hd : 0 < δ := lt_min hr (by norm_num)
  refine ⟨δ,hd,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  have step (x y z : X) (h : 1 - δ < (M y z : ℝ)) :
      (M x y : ℝ) - ε/2 < M x z := by
    have w : dist (M x y, M y z) (M x y, (⊤ : Pt)) < r := by
      rw [Prod.dist_eq,max_lt_iff]
      refine ⟨by simpa using hr,?_⟩
      change |(M y z : ℝ) - 1| < r
      rw [abs_of_nonpos (sub_nonpos.mpr (M y z).property.2)]
      linarith [show δ ≤ r from min_le_left _ _]
    have b : dist (S (M x y) (M y z)) (S (M x y) ⊤) < ε/2 := tr w
    rw [m.tnorm.unit,distPt,abs_lt] at b
    have k : (S (M x y) (M y z) : ℝ) ≤ M x z := m.triangle x y z
    linarith [b.1]
  have dir (x y u v : X) (h : 1 - δ < (M x u : ℝ)) (k : 1 - δ < (M y v : ℝ)) :
      (M x y : ℝ) - M u v < ε := by
    have t := step y x u h
    rw [m.symm y x,m.symm y u] at t
    linarith [step u y v k]
  intro x y u v h
  obtain ⟨p,q⟩ := lt_min_iff.mp h
  refine abs_lt.mpr ⟨?_,dir x y u v p q⟩
  rw [m.symm x u] at p
  rw [m.symm y v] at q
  linarith [dir u v x y p q]

def nearU (f g : Fz) (r : ℝ) := ∀ x, dist (f x) (g x) < r

def contOnL (P : BOp Fz) :=
  ∀ f g, good f → good g → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h k, good h → good k → nearU f h δ → nearU g k δ → nearU (P f g) (P h k) ε

theorem conv_close_bound {r : ℝ} (hr : 0 ≤ r)
    (w : ∀ y z, dist (S (f y) (g z)) (S (h y) (k z)) < r) (D : BOp Pt) (x : Pt) :
    (conv D S f g x : ℝ) ≤ (conv D S h k x : ℝ) + r := by
  by_contra! e
  let a : Pt := ⟨(conv D S h k x : ℝ) + r, add_nonneg (conv D S h k x).property.1 hr,
    e.le.trans (conv D S f g x).property.2⟩
  refine (not_le.mpr e) (show conv D S f g x ≤ a from conv_le ?_)
  intro y z p
  have q : (S (h y) (k z) : ℝ) ≤ conv D S h k x := le_conv p
  have t := w y z
  rw [distPt,abs_lt] at t
  change (S (f y) (g z) : ℝ) ≤ (conv D S h k x : ℝ) + r
  linarith [t.2]

theorem conv_cont (D : BOp Pt) (s : cOp S) : contOnL (conv D S) := by
  intro f g _ _ ε he
  have t : UniformContinuous (fun w : Pt × Pt => S w.1 w.2) :=
    CompactSpace.uniformContinuous_of_continuous s
  obtain ⟨r,hr,u⟩ := Metric.uniformContinuous_iff.mp t (ε/2) (by linarith)
  refine ⟨r,hr,?_⟩
  intro h k _ _ a b x
  have w (y z : Pt) : dist (S (f y) (g z)) (S (h y) (k z)) < ε/2 := by
    apply u (a:=(f y,g z)) (b:=(h y,k z))
    rw [Prod.dist_eq]
    exact max_lt (a y) (b z)
  have e : 0 ≤ ε/2 := by linarith
  have s₁ := conv_close_bound e w D x
  have s₂ := conv_close_bound (f:=h) (g:=k) (h:=f) (k:=g) (S:=S) e
    (fun y z => by rw [dist_comm]; exact w y z) D x
  rw [distPt,abs_lt]
  constructor <;> linarith

theorem read_cont (p : ValueNorm D) (t : contOnL (conv D S)) : cOp S := by
  apply Metric.continuous_iff.mpr
  rintro ⟨a,b⟩ ε he
  obtain ⟨r,hr,m⟩ := t _ _ (dropEnd_good a) (dropEnd_good b) ε he
  refine ⟨r,hr,?_⟩
  rintro ⟨c,d⟩ e
  rw [Prod.dist_eq,max_lt_iff] at e
  have near (x y : Pt) (w : dist y x < r) : nearU (dropEnd x) (dropEnd y) r := by
    intro z
    by_cases q : z = ⊤
    · subst z
      rw [dropEnd_top,dropEnd_top,dist_comm]
      exact w
    simpa [dropEnd,q] using hr
  have q := m _ _ (dropEnd_good c) (dropEnd_good d) (near a c e.1) (near b d e.2) ⊤
  rw [conv_top p,conv_top p,dropEnd_top,dropEnd_top,dropEnd_top,dropEnd_top,dist_comm] at q
  exact q

theorem read_cont_co (p : ValueConorm D) (t : contOnL (conv D S)) : cOp S := by
  apply read_cont p.flip
  intro f g m n ε he
  obtain ⟨r,hr,u⟩ := t _ _ m.mirrorGood n.mirrorGood ε he
  refine ⟨r,hr,?_⟩
  intro h k a b w v x
  have q := u _ _ a.mirrorGood b.mirrorGood (fun y => w (rev y)) (fun y => v (rev y)) (rev x)
  change dist (mirror (conv D S (mirror f) (mirror g)) x)
    (mirror (conv D S (mirror h) (mirror k)) x) < ε at q
  simpa only [mirror_conv,mirror_mirror] using q

def claim_39 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D →
    ((ValueNorm S ∧ cOp S) ↔ (RestrictedNorm (conv D S) ∧ contOnL (conv D S))) ∧
    ((ValueNorm S ∧ cOp S) ↔ (BasicNorm (conv D S) ∧ contOnL (conv D S)))

theorem prove_claim_39 : claim_39 := by
  intro D S p d
  constructor
  · exact ⟨fun ⟨s,t⟩ => ⟨norm_conv p d s t,conv_cont D t⟩,
      fun ⟨q,t⟩ => ⟨recover_values p q,read_cont p t⟩⟩
  exact ⟨fun ⟨s,t⟩ => ⟨(norm_conv p d s t).toBasicNorm,conv_cont D t⟩,
    fun ⟨q,t⟩ => ⟨readValues p q,read_cont p t⟩⟩

def claim_40 : Prop := ∀ D S : BOp Pt, ValueConorm D → cOp D →
    ((ValueNorm S ∧ cOp S) ↔ (RestrictedConorm (conv D S) ∧ contOnL (conv D S))) ∧
    ((ValueNorm S ∧ cOp S) ↔ (BasicConorm (conv D S) ∧ contOnL (conv D S)))

theorem prove_claim_40 : claim_40 := by
  intro D S p d
  constructor
  · exact ⟨fun ⟨s,t⟩ => ⟨get_restrictCases.2 D S p d s t,conv_cont D t⟩,
      fun ⟨q,t⟩ => ⟨readValues p.flip (fromDual q.basic),read_cont_co p t⟩⟩
  exact ⟨fun ⟨s,t⟩ => ⟨(get_restrictCases.2 D S p d s t).basic,conv_cont D t⟩,
    fun ⟨q,t⟩ => ⟨readValues p.flip (fromDual q),read_cont_co p t⟩⟩

abbrev LPoint := {f : Fz // good f}

def pointOnL (P : BOp Fz) :=
  Continuous (fun w : LPoint × LPoint => P w.1.val w.2.val)

noncomputable def leanLeft : LPoint := ⟨dropEnd ⊥,dropEnd_good _⟩

noncomputable def edgePath (t : Pt) : LPoint :=
  ⟨band ⊥ (max t half),band_good bot_le⟩

theorem edgePath_cont : ContinuousAt edgePath half := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases e : x ≤ half
  · have h (t : Pt) : (edgePath t).val x = ⊤ := band_at bot_le (e.trans (le_max_right _ _))
    simp only [h]
    exact tendsto_const_nhds
  have h (t : Pt) (ht : t < x) : (edgePath t).val x = ⊥ :=
    band_miss (fun s => (max_lt ht (lt_of_not_ge e)).not_ge s.2)
  rw [h half (lt_of_not_ge e)]
  exact tendsto_const_nhds.congr' (by
    filter_upwards [gt_mem_nhds (lt_of_not_ge e)] with t ht
    exact (h t ht).symm)

noncomputable def readEdge (t : Pt) : Pt :=
  conv mulOp minOp leanLeft.val (edgePath t).val half

theorem edgeZero : readEdge half = ⊥ := by
  apply bot_unique
  refine conv_le ?_
  intro y z e
  by_cases h : z ≤ half
  · have hz : z = half := le_antisymm h (e ▸ (unitInterval.mul_le_right (x:=y) (y:=z)))
    subst z
    have y1 : y = ⊤ := by
      apply mul_right_cancel₀ (show half ≠ 0 from half_pos.ne')
      exact (show y * half = half from e).trans (one_mul half).symm
    exact (inf_le_left).trans (show dropEnd ⊥ y ≤ ⊥ by rw [y1,dropEnd_top])
  exact inf_le_right.trans (show (edgePath half).val z ≤ ⊥ from
    le_of_eq (band_miss (fun s => h (by simpa using s.2))))

theorem edgeOne (t : Pt) (ht : half < t) : readEdge t = ⊤ := by
  have h : (0 : ℝ) < t := half_pos.trans ht
  let y : Pt := ⟨(half : ℝ) / t,div_nonneg half.property.1 h.le,
    (div_le_one h).mpr (show (half : ℝ) ≤ t from ht.le)⟩
  have ly : y < ⊤ := (div_lt_one h).mpr (show (half : ℝ) < t from ht)
  have e : mulOp y t = half := Subtype.ext (div_mul_cancel₀ _ h.ne')
  apply top_unique
  refine le_trans ?_ (le_conv (D:=mulOp) (S:=minOp) (f:=leanLeft.val) (g:=(edgePath t).val) e)
  have a : leanLeft.val y = ⊤ := ite_eq_right ly.ne
  have b : (edgePath t).val t = ⊤ := band_at bot_le (le_max_left _ _)
  rw [a,b,minOp,inf_idem]

theorem pointFails : ¬ pointOnL (conv mulOp minOp) := by
  intro h
  have t : ContinuousAt (fun z => (leanLeft, edgePath z)) half :=
    continuousAt_const.prodMk edgePath_cont
  unfold pointOnL at h
  have e := (continuous_apply half).comp h
  have s := e.continuousAt.comp (x:=half) t
  have w : Tendsto readEdge (𝓝 half) (𝓝 (readEdge half)) := s
  rw [edgeZero] at w
  have v : {a | readEdge a < half} ∈ 𝓝 half := w (gt_mem_nhds half_pos)
  have mem : half ∈ closure (Ioi half) := by
    rw [closure_Ioi' ⟨⊤,half_lt⟩]
    exact (le_refl half)
  obtain ⟨u,hu,gu⟩ := mem_closure_iff_nhds.mp mem _ v
  change readEdge u < half at hu
  rw [edgeOne u gu] at hu
  exact (not_lt_of_ge le_top) hu

theorem pointFlip (h : pointOnL (conv D S)) : pointOnL (conv (reverseOp D) S) := by
  let r : LPoint → LPoint := fun f => ⟨mirror f.val,f.property.mirrorGood⟩
  have c : Continuous r := by
    have u : Continuous (fun f : LPoint => mirror f.val) :=
      continuous_pi fun x => (continuous_apply (rev x)).comp continuous_subtype_val
    exact u.subtype_mk (fun f => f.property.mirrorGood)
  have e : Continuous (fun w : LPoint × LPoint =>
      conv D S (r w.1).val (r w.2).val) := h.comp ((c.comp continuous_fst).prodMk (c.comp continuous_snd))
  have m : Continuous mirror := continuous_pi fun x => continuous_apply (rev x)
  have t := m.comp e
  unfold pointOnL
  simpa only [Function.comp_def,r,mirror_conv,mirror_mirror] using t

def claim_41 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D →
  ((ValueNorm S ∧ cOp S) ↔ (RestrictedNorm (conv D S) ∧ pointOnL (conv D S))) ∧
  ((ValueNorm S ∧ cOp S) ↔ (BasicNorm (conv D S) ∧ pointOnL (conv D S)))

theorem refute_claim_41 : ¬ claim_41 :=
  fun h => pointFails (((h mulOp minOp mulN mulC).1.mp ⟨minN,minC⟩).2)

def claim_42 : Prop := ∀ D S : BOp Pt, ValueConorm D → cOp D →
  ((ValueNorm S ∧ cOp S) ↔ (RestrictedConorm (conv D S) ∧ pointOnL (conv D S))) ∧
  ((ValueNorm S ∧ cOp S) ↔ (BasicConorm (conv D S) ∧ pointOnL (conv D S)))

theorem refute_claim_42 : ¬ claim_42 := by
  intro h
  have m := pointFlip (((h (reverseOp mulOp) minOp mulN.flip mulC.flip).1.mp ⟨minN,minC⟩).2)
  rw [reverse_reverse] at m
  exact pointFails m

def claim_43 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D →
    BasicNorm (conv D S) → ∀ x t : Pt, ⊥ < t → t < x → x < ⊤ →
    cutRise x t = ⊥ ∧ conv D S (cutRise x) oneF t = ⊥ ∧
    ∃ z, ⊥ < z ∧ z < ⊤ ∧ D x z = t ∧ S (cutRise x x) (oneF z) = S x ⊥ ∧ S x ⊥ = ⊥

theorem inner_preimage (p : ValueNorm D) (d : cOp D) (h : ⊥ < y) (k : y < x) :
    ∃ z, ⊥ < z ∧ z < ⊤ ∧ D x z = y := by
  have c : Continuous (D x) := d.comp (continuous_const.prodMk continuous_id)
  have u : D x ⊥ ≤ y := (p.zero x).le.trans h.le
  have v : y ≤ D x ⊤ := k.le.trans (p.unit x).ge
  obtain ⟨z,_,e⟩ := intermediate_value_uIcc c.continuousOn (mem_uIcc_of_le u v)
  refine ⟨z,lt_of_le_of_ne bot_le ?_,lt_of_le_of_ne le_top ?_,e⟩
  · rintro rfl
    exact h.ne ((p.zero _).symm.trans e)
  rintro rfl
  exact k.ne (e.symm.trans (p.unit _))

theorem prove_claim_43 : claim_43 := by
  intro D S p d m x t h k _
  obtain ⟨z,a,b,e⟩ := inner_preimage p d h k
  have l : cutRise x t = ⊥ := ite_eq_left k
  refine ⟨l,((congrFun (m.unit _ (prove_claim_30 x).2) t).trans l),z,a,b,e,?_,(readValues p m).zero x⟩
  rw [one_miss b,cutRise,ite_eq_right (lt_irrefl x)]

noncomputable def quarter : Pt := ⟨1/4,by constructor <;> norm_num⟩

def claim_44 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D →
    BasicNorm (conv D S) → conv D S zeroF oneF quarter = ⊥ ∧
    ∃ y, ⊥ < y ∧ y < ⊤ ∧ D y half = quarter ∧
      S (zeroF y) (oneF half) = S ⊥ ⊥ ∧ S ⊥ ⊥ = ⊥

theorem prove_claim_44 : claim_44 := by
  intro D S p d m
  have l : ⊥ < quarter := by change (0 : ℝ) < 1/4; norm_num
  have k : quarter < half := by change (1/4 : ℝ) < 1/2; norm_num
  obtain ⟨y,a,b,e⟩ := inner_preimage p d l k
  refine ⟨?_,y,a,b,(p.comm _ _).trans e,?_,(readValues p m).zero _⟩
  · rw [m.unit _ zero_good]
    exact atomMiss l.ne'
  rw [one_miss half_lt,zeroF,atomMiss a.ne']

def claim_45 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D →
    BasicNorm (conv D S) → ∀ x, ⊥ < x → x < ⊤ →
    conv D S (cutRise x) oneF x = x ∧
    ∀ y z, D y z = x → ((z = ⊤ → y = x ∧ S (cutRise x y) (oneF z) = S x ⊤) ∧
      (z < ⊤ → S (cutRise x y) (oneF z) = ⊥))

theorem prove_claim_45 : claim_45 := by
  intro D S p _ m x _ _
  have l : cutRise x x = x := ite_eq_right (lt_irrefl x)
  refine ⟨((congrFun (m.unit _ (prove_claim_30 x).2) x).trans l),?_⟩
  intro y z e
  constructor
  · rintro rfl
    have j := (p.unit y).symm.trans e
    exact ⟨j,by rw [j,l,one_at]⟩
  intro b
  rw [one_miss b,(readValues p m).zero]

def claim_46 : Prop := ∀ x y, x ≤ y →
  leftE (ramp y) ≤ leftE (ramp x) ∧ rightE (ramp x) ≤ rightE (ramp y)

theorem prove_claim_46 : claim_46 := fun _ _ h =>
  (before_good (rampGood _) (rampGood _)).mp (rampOrder h)

def claim_47 : Prop := ∀ D S : BOp Pt, ValueNorm D → cOp D →
  BasicNorm (conv D S) → ∀ x y t, x ≤ y →
  let f := conv D S (ramp x) (ramp t)
  let g := conv D S (ramp y) (ramp t)
  before f g ∧ rightE f ≤ rightE g ∧ S x t = rightE f ⊤ ∧ S y t = rightE g ⊤

theorem prove_claim_47 : claim_47 := by
  intro D S p _ m x y t h
  have v := m.inc _ _ _ (rampGood _) (rampGood _) (rampGood t) (rampOrder h)
  have k := (before_good (m.closed _ _ (rampGood _) (rampGood _))
    (m.closed _ _ (rampGood _) (rampGood _))).mp v
  exact ⟨v,k.2,by rw [rightE_top,conv_top p,ramp1,ramp1],
    by rw [rightE_top,conv_top p,ramp1,ramp1]⟩

def claim_48 : Prop := ∀ x t,
  leftE (atom x) t = (if x ≤ t then ⊤ else ⊥) ∧
  rightE (atom x) t = (if t ≤ x then ⊤ else ⊥)

theorem prove_claim_48 : claim_48 := fun x t => ⟨left_band (le_refl x) t,right_band (le_refl x) t⟩

def claim_49 : Prop := ∀ S : BOp Pt, ValueNorm S → cOp S → ∀ x y a b,
  (S (atom x a) (atom y b) = ⊥ ∨ S (atom x a) (atom y b) = ⊤) ∧
  (S (atom x a) (atom y b) = ⊤ ↔ a = x ∧ b = y)

theorem prove_claim_49 : claim_49 := by
  intro S p _ x y a b
  by_cases h : a = x
  · subst a
    rw [atomAt,p.leftUnit]
    by_cases k : b = y
    · subst b
      simp [atomAt]
    simp [atomMiss k,k]
  rw [atomMiss h,p.comm,p.zero]
  simp [h]

def claim_50 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S → onAssoc (conv D S) →
  ∀ x y z, D (D x y) x = D x (D y z)

theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  have a := h minOp minOp minN minC
    (fun f g k _ _ _ => conv_assoc minN minN minC f g k) ⊤ ⊤ ⊥
  rw [minN.unit,minN.unit,minN.zero,minN.zero] at a
  exact top_ne_bot a

def allComm (P : BOp Fz) := ∀ f g, P f g = P g f
def allAssoc (P : BOp Fz) := ∀ f g h, P (P f g) h = P f (P g h)

def claim_51 : Prop :=
  (∀ P, (allComm P → onComm P) ∧ (allAssoc P → onAssoc P)) ∧
  ∀ D E S : BOp Pt, ValueNorm D → cOp D → ValueConorm E →
  ((allComm (conv D S) ∧ allComm (conv E S)) ↔
    (onComm (conv D S) ∧ onComm (conv E S)))

theorem prove_claim_51 : claim_51 := by
  refine ⟨fun _ => ⟨fun t f g _ _ => t f g,fun t f g h _ _ _ => t f g h⟩,?_⟩
  intro D E S p d q
  exact (prove_claim_7 D E S p d q).1.trans (prove_claim_6 D E S p d q).1.symm

def claim_52 : Prop := ∀ S D : BOp Pt, ValueNorm S → cOp S → BasicNorm (conv D S) →
  ∀ x y t, x ≤ y →
  before (atom x) (atom y) ∧
  conv D S (atom x) (atom t) = atom (D x t) ∧
  conv D S (atom y) (atom t) = atom (D y t) ∧
  before (atom (D x t)) (atom (D y t)) ∧ D x t ≤ D y t

theorem prove_claim_52 : claim_52 := by
  intro S D p _ m x y t h
  have w := (readOp p m).inc x y t h
  exact ⟨(atomOrder _ _).mpr h,actAtom p _ _ _,actAtom p _ _ _,(atomOrder _ _).mpr w,w⟩

abbrev MembershipInterval := {w : Pt × Pt // w.1 ≤ w.2}

noncomputable def asBand (i : MembershipInterval) : Fz := band i.val.1 i.val.2

theorem band_ext {a b c d : Pt} (i : a ≤ b) (j : c ≤ d) (h : band a b = band c d) :
    a = c ∧ b = d := by
  have mem (x y z : Pt) (t : band x y z = ⊤) : x ≤ z ∧ z ≤ y := by
    by_contra bad
    exact bot_ne_top ((band_miss bad).symm.trans t)
  have u := mem c d a ((congrFun h a).symm.trans (band_at le_rfl i))
  have v := mem a b c ((congrFun h c).trans (band_at le_rfl j))
  have w := mem c d b ((congrFun h b).symm.trans (band_at i le_rfl))
  have t := mem a b d ((congrFun h d).trans (band_at j le_rfl))
  exact ⟨le_antisymm v.1 u.1,le_antisymm w.2 t.2⟩

def claim_53 : Prop :=
  (∀ i, good (asBand i)) ∧
  ∀ X : Type*, Function.Injective (fun f : X → MembershipInterval => fun x => asBand (f x)) ∧
    Function.Injective (fun f : X → Pt => fun x => atom (f x)) ∧
    ∀ f : X → Pt, ∃ g : X → MembershipInterval, ∀ x, asBand (g x) = atom (f x)

theorem prove_claim_53 : claim_53 := by
  refine ⟨fun i => band_good i.property,?_⟩
  intro X
  refine ⟨?_,fun f g h => funext fun x => atomInj (congrFun h x),
    fun f => ⟨fun x => ⟨(f x,f x),le_rfl⟩,fun _ => rfl⟩⟩
  intro f g h
  funext x
  have e := band_ext (f x).property (g x).property (congrFun h x)
  exact Subtype.ext (Prod.ext e.1 e.2)

noncomputable def truth (b : Bool) : Pt := if b then ⊤ else ⊥

def claim_54 : Prop := ∀ D E : BOp Pt, ValueNorm D → ValueConorm E →
  ∀ a b : Bool, D (truth a) (truth b) = truth (a && b) ∧
    E (truth a) (truth b) = truth (a || b)

theorem prove_claim_54 : claim_54 := by
  intro D E p q a b
  have u (x : Pt) : E ⊤ x = ⊤ := top_unique ((q.unit _).ge.trans
    ((q.comm _ _).le.trans ((q.inc _ _ _ bot_le).trans (q.comm _ _).le)))
  have v (x : Pt) : E ⊥ x = x := (q.comm _ _).trans (q.unit _)
  have w (x : Pt) : D ⊥ x = ⊥ := (p.comm _ _).trans (p.zero _)
  cases a <;> cases b <;> simp [truth,u,v,w,p.leftUnit]

end Audit.A5156
