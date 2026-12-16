import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5208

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

noncomputable def front (f : Fz) := sInf {x | leftE f x = ⊤}
noncomputable def back (f : Fz) := sSup {x | rightE f x = ⊤}

theorem front_le (h : leftE f x = ⊤) : front f ≤ x := sInf_le h

theorem le_back (h : rightE f x = ⊤) : x ≤ back f := le_sSup h

theorem after_front (h : front f < x) : leftE f x = ⊤ := by
  obtain ⟨t,v,l⟩ := sInf_lt_iff.mp h
  exact top_unique ((show leftE f t = ⊤ from v).ge.trans (leftE_mono f l.le))

theorem before_back (h : x < back f) : rightE f x = ⊤ := by
  obtain ⟨t,v,l⟩ := lt_sSup_iff.mp h
  exact top_unique ((show rightE f t = ⊤ from v).ge.trans (rightE_anti f l.le))

theorem normalized.ordered (p : normalized f) : front f ≤ back f := by
  by_contra! h
  obtain ⟨x,a,b⟩ := exists_between h
  exact (p.eitherSide x).elim (fun m => b.not_ge (front_le m)) (fun m => a.not_ge (le_back m))

theorem sup_hit {a b : Pt} : a ⊔ b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  rcases le_total a b with i|i
  · rw [sup_eq_right.mpr i]
    exact ⟨Or.inr,fun u => u.elim (fun j => top_unique (j.ge.trans i)) id⟩
  rw [sup_eq_left.mpr i]
  exact ⟨Or.inl,fun u => u.elim id (fun j => top_unique (j.ge.trans i))⟩

theorem inf_hit {a b : Pt} : a ⊓ b = ⊤ ↔ a = ⊤ ∧ b = ⊤ := by
  simp only [← top_le_iff,le_inf_iff]

theorem front_meet (p : normalized f) (q : normalized g) :
    front (meetF f g) = front f ⊓ front g := by
  have t : {x | leftE (meetF f g) x = ⊤} =
      {x | leftE f x = ⊤} ∪ {x | leftE g x = ⊤} := by
    ext x
    simp only [mem_ofPred_eq,mem_union,left_meet p q,Pi.sup_apply,sup_hit]
  unfold front
  rw [t,sInf_union]

theorem back_join (p : normalized f) (q : normalized g) :
    back (joinF f g) = back f ⊔ back g := by
  have t : {x | rightE (joinF f g) x = ⊤} =
      {x | rightE f x = ⊤} ∪ {x | rightE g x = ⊤} := by
    ext x
    simp only [mem_ofPred_eq,mem_union,right_join p q,Pi.sup_apply,sup_hit]
  unfold back
  rw [t,sSup_union]

theorem front_join (f g : Fz) : front (joinF f g) = front f ⊔ front g := by
  have w (x : Pt) : leftE (joinF f g) x = ⊤ ↔ leftE f x = ⊤ ∧ leftE g x = ⊤ := by
    rw [left_join,Pi.inf_apply,inf_hit]
  apply le_antisymm
  · by_contra! b
    obtain ⟨x,i,j⟩ := exists_between b
    exact j.not_ge (front_le ((w x).mpr
      ⟨after_front (le_sup_left.trans_lt i),after_front (le_sup_right.trans_lt i)⟩))
  exact le_sInf fun x h => sup_le (front_le ((w x).mp h).1) (front_le ((w x).mp h).2)

theorem back_meet (f g : Fz) : back (meetF f g) = back f ⊓ back g := by
  have w (x : Pt) : rightE (meetF f g) x = ⊤ ↔ rightE f x = ⊤ ∧ rightE g x = ⊤ := by
    rw [right_meet,Pi.inf_apply,inf_hit]
  apply le_antisymm
  · exact sSup_le fun x h => le_inf (le_back ((w x).mp h).1) (le_back ((w x).mp h).2)
  by_contra! b
  obtain ⟨x,i,j⟩ := exists_between b
  exact i.not_ge (le_back ((w x).mpr
    ⟨before_back (j.trans_le inf_le_left),before_back (j.trans_le inf_le_right)⟩))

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

theorem before_self (p : good f) : before f f :=
  (before_good p p).mpr ⟨le_rfl,le_rfl⟩

theorem before.trans (p : good f) (q : good g) (r : good h)
    (a : before f g) (b : before g h) : before f h := by
  obtain ⟨m,n⟩ := (before_good p q).mp a
  obtain ⟨v,w⟩ := (before_good q r).mp b
  exact (before_good p r).mpr ⟨v.trans m,n.trans w⟩

theorem before.antisymm (a : before f g) (b : before g f) : f = g := by
  exact (show meetF f g = f from a).symm.trans ((meet_symm f g).trans b)

theorem before_not_one (a : before f g) (b : g ≠ oneF) : f ≠ oneF := by
  intro h
  subst f
  exact b (before.antisymm (meet_one g) a)

theorem meet_le (p : good f) (q : good g) : before (meetF f g) f := by
  apply (before_good (p.meet q) p).mpr
  rw [left_meet p.1 q.1,right_meet]
  exact ⟨le_sup_left,inf_le_left⟩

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

structure LatticeNorm (P : BOp Fz) : Prop extends FuzzyMonoid P, NarrowLaws P where
  distJoin : ∀ f g h, good f → good g → good h → P f (joinF g h) = joinF (P f g) (P f h)
  distMeet : ∀ f g h, good f → good g → good h → P f (meetF g h) = meetF (P f g) (P f h)

theorem LatticeNorm.isTr {P : BOp Fz} (u : LatticeNorm P) : RestrictedNorm P := by
  refine ⟨⟨u.toFuzzyMonoid,?_⟩,u.toNarrowLaws⟩
  intro f g h p q r k
  have w := u.distMeet h f g r p q
  rw [show meetF f g = f from k,u.comm _ _ r p,u.comm _ _ r q] at w
  exact w.symm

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

theorem norm_continuous (p : ValueNorm D) (n : noGaps D) :
    Continuous (fun w : Pt × Pt => D w.1 w.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,b⟩
  have u : Tendsto Prod.fst (𝓝 (a,b)) (𝓝 a) := continuous_fst.continuousAt
  have v : Tendsto Prod.snd (𝓝 (a,b)) (𝓝 b) := continuous_snd.continuousAt
  apply tendsto_order.mpr
  constructor
  · intro c k
    change c < D a b at k
    obtain ⟨d,i,j⟩ := exists_between k
    obtain ⟨x,l⟩ := n b d (j.le.trans (p.le_r _ _))
    have h : D x b = d := (p.comm _ _).trans l
    have xlt : x < a := lt_of_not_ge fun f => j.not_ge ((p.inc _ _ b f).trans h.le)
    obtain ⟨w,r,s⟩ := exists_between i
    obtain ⟨y,t⟩ := n x w (s.le.trans (h.ge.trans (p.le_l _ _)))
    have ylt : y < b := lt_of_not_ge fun f =>
      s.not_ge (h.ge.trans ((p.incR x _ _ f).trans t.le))
    filter_upwards [u.eventually (eventually_gt_nhds xlt),v.eventually (eventually_gt_nhds ylt)]
      with z g m
    exact r.trans_le (t.ge.trans (p.both g.le m.le))
  intro c k
  change D a b < c at k
  rcases lt_or_ge b c with h|h
  · filter_upwards [v.eventually (eventually_lt_nhds h)] with z i
    exact (p.le_r _ _).trans_lt i
  obtain ⟨d,i,j⟩ := exists_between k
  obtain ⟨x,l⟩ := n b d (j.le.trans h)
  have t := (p.comm x b).trans l
  have xgt : a < x := lt_of_not_ge fun f => i.not_ge (t.ge.trans (p.inc _ _ b f))
  rcases lt_or_ge x c with g|g
  · filter_upwards [u.eventually (eventually_lt_nhds (xgt.trans g))] with z w
    exact (p.le_l _ _).trans_lt w
  obtain ⟨w,r,s⟩ := exists_between j
  obtain ⟨y,f⟩ := n x w (s.le.trans g)
  have ygt : b < y := lt_of_not_ge fun v =>
    r.not_ge (f.ge.trans ((p.incR x _ _ v).trans t.le))
  filter_upwards [u.eventually (eventually_lt_nhds xgt),v.eventually (eventually_lt_nhds ygt)]
    with z m o
  exact (p.both m.le o.le).trans_lt (f.le.trans_lt s)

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

def cOp (D : BOp Pt) := Continuous (fun w : Pt × Pt => D w.1 w.2)

theorem cOp.fixR (e : cOp S) (a : Pt) : Continuous (fun x => S x a) :=
  Continuous.comp e (continuous_id.prodMk continuous_const)

theorem cOp.fixL (e : cOp S) (a : Pt) : Continuous (fun x => S a x) :=
  (show Continuous (fun w : Pt × Pt => S w.1 w.2) from e).comp
    (show Continuous (fun t : Pt => (a,t)) from continuous_const.prodMk continuous_id)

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

def scalarComm (S : BOp Pt) := ∀ x y, S x y = S y x
theorem atomAt (a : Pt) : atom a a = ⊤ := band_at le_rfl le_rfl

theorem atomMiss {a x : Pt} (h : x ≠ a) : atom a x = ⊥ :=
  band_miss fun t => h (le_antisymm t.2 t.1)

theorem atomInj : Function.Injective atom := by
  intro a b h
  by_contra k
  exact top_ne_bot ((atomAt a).symm.trans ((congrFun h a).trans (atomMiss k)))

def claim_1 : Prop := ∀ f g : Fz,
    f ≤ leftE f ⊓ rightE f ∧
    (leftE (leftE f) = leftE f ∧ rightE (rightE f) = rightE f) ∧
    (rightE (leftE f) = fun _ => peak f) ∧ (leftE (rightE f) = fun _ => peak f) ∧
    (before f g ↔ rightE f ⊓ g ≤ f ∧ f ≤ rightE g) ∧
    (prior f g ↔ f ⊓ leftE g ≤ g ∧ g ≤ leftE f) ∧
    (fConvex f ↔ f = leftE f ⊓ rightE f)

theorem prove_claim_1 : claim_1 := get_envProperties

def claim_2 : Prop := ∀ f g : Fz, good f → good g →
  (before f g ↔ leftE g ≤ leftE f ∧ rightE f ≤ rightE g)

theorem prove_claim_2 : claim_2 := fun _ _ p q => before_good p q

def claim_3 : Prop := ∀ f g : Fz, good f → good g →
  leftE (meetF f g) = leftE f ⊔ leftE g ∧ rightE (meetF f g) = rightE f ⊓ rightE g ∧
  leftE (joinF f g) = leftE f ⊓ leftE g ∧ rightE (joinF f g) = rightE f ⊔ rightE g

theorem prove_claim_3 : claim_3 := fun f g p q =>
  ⟨left_meet p.1 q.1,right_meet f g,left_join f g,right_join p.1 q.1⟩

theorem splitBound (a b x y : Pt) (p : a ≤ x) (q : b ≤ y) :
    (x ⊓ b) ⊔ (a ⊓ y) = (a ⊔ b) ⊓ (x ⊓ y) := by
  apply le_antisymm
  · exact sup_le (le_inf (inf_le_right.trans le_sup_right) (inf_le_inf le_rfl q))
      (le_inf (inf_le_left.trans le_sup_left) (inf_le_inf p le_rfl))
  rw [inf_sup_right,inf_comm x b]
  exact sup_le (le_sup_of_le_right (inf_le_inf le_rfl inf_le_right))
    (le_sup_of_le_left (inf_le_inf le_rfl inf_le_left))

def claim_4 : Prop := ∀ f g : Fz,
  joinF f g = (f ⊔ g) ⊓ (leftE f ⊓ leftE g) ∧
  meetF f g = (f ⊔ g) ⊓ (rightE f ⊓ rightE g)

theorem prove_claim_4 : claim_4 := by
  intro f g
  exact ⟨funext fun x => (joinF_at f g x).trans
    (splitBound _ _ _ _ (le_leftE f le_rfl) (le_leftE g le_rfl)),
    funext fun x => (meetF_at f g x).trans
    (splitBound _ _ _ _ (le_rightE f le_rfl) (le_rightE g le_rfl))⟩

def claim_5 : Prop := ∀ P : BOp Fz, LatticeNorm P → RestrictedNorm P

theorem prove_claim_5 : claim_5 := fun _ h => h.isTr

def claim_6 : Prop := ∀ f : Fz, normalized f → front f ≤ back f

theorem prove_claim_6 : claim_6 := fun _ h => h.ordered

noncomputable def capsL (wide : Bool) (f : Fz) : Fz := fun x =>
  if wide then ⊤ else if x < front f then leftE f x else ⊤

noncomputable def capsR (f : Fz) : Fz := fun x =>
  if x ≤ back f then rightE f x else ⊥

noncomputable def trimF (wide : Bool) (f : Fz) : Fz := capsL wide f ⊓ capsR f

theorem capsL_mono (w : Bool) (f : Fz) : Monotone (capsL w f) := by
  cases w
  · intro x y h
    by_cases l : y < front f
    · simpa [capsL,l,h.trans_lt l] using leftE_mono f h
    simp [capsL,l]
  intro x y _
  simp [capsL]

theorem capsL_ge (w : Bool) (f : Fz) : leftE f ≤ capsL w f := by
  intro x
  unfold capsL
  split_ifs <;> simp

theorem capsR_anti (f : Fz) : Antitone (capsR f) := by
  intro x y h
  by_cases l : y ≤ back f
  · simpa [capsR,l,h.trans l] using rightE_anti f h
  simp [capsR,l]

theorem trim_dominates (w : Bool) (p : normalized f) (x : Pt) :
    f x ≤ trimF w f (x ⊓ back f) := by
  apply le_inf
  · rcases le_total x (back f) with h|h
    · rw [inf_eq_left.mpr h]
      exact (le_leftE f le_rfl).trans (capsL_ge w f _)
    rw [inf_eq_right.mpr h]
    simp [capsL,not_lt.mpr p.ordered]
  rw [capsR,ite_eq_left inf_le_right]
  exact le_rightE f inf_le_left

theorem trim_profile (w : Bool) (p : normalized f) :
    good (trimF w f) ∧ leftE (trimF w f) = capsL w f ∧ rightE (trimF w f) = capsR f := by
  apply envelope_good (capsL_mono _ _) (capsR_anti _)
  apply top_unique
  rw [← (show peak f = ⊤ from p)]
  exact peak_le fun x => (trim_dominates w p x).trans (le_peak _ _)

theorem trim_good (w : Bool) (p : normalized f) : good (trimF w f) :=
  (trim_profile w p).1

theorem trim_before (w : Bool) (p : good f) : before (trimF w f) f := by
  apply (before_good (trim_good _ p.1) p).mpr
  rw [(trim_profile w p.1).2.1,(trim_profile w p.1).2.2]
  refine ⟨capsL_ge _ _,?_⟩
  intro x
  simp only [capsR]
  split <;> simp

theorem front_trim (p : normalized f) : front (trimF false f) = front f := by
  apply le_antisymm
  · apply front_le (x:=front f)
    simp [(trim_profile false p).2.1,capsL]
  refine le_sInf fun t h => ?_
  change leftE (trimF false f) t = ⊤ at h
  rw [(trim_profile false p).2.1] at h
  by_contra! k
  exact k.not_ge (front_le (by simpa [capsL,k] using h))

theorem back_trim (w : Bool) (p : normalized f) : back (trimF w f) = back f := by
  have t : {x | rightE (trimF w f) x = ⊤} = {x | rightE f x = ⊤} := by
    ext x
    rw [mem_ofPred_eq,mem_ofPred_eq,(trim_profile w p).2.2]
    by_cases h : x ≤ back f
    · rw [capsR,ite_eq_left h]
    simp [capsR,h,show rightE f x ≠ ⊤ from fun q => h (le_back q)]
  exact congrArg sSup t

theorem trim_twice (w : Bool) (p : normalized f) : trimF w (trimF w f) = trimF w f := by
  funext x
  simp only [trimF,Pi.inf_apply]
  change capsL w (trimF w f) x ⊓ capsR (trimF w f) x = _
  have r : capsR (trimF w f) x = capsR f x := by
    rw [capsR,back_trim w p,(trim_profile w p).2.2]
    by_cases h : x ≤ back f <;> simp [capsR,h]
  rw [r]
  cases w
  · by_cases h : x < front f <;> simp [capsL,front_trim p,(trim_profile false p).2.1,h]
  simp [capsL]

theorem trim_meet (w : Bool) (p : good f) (q : good g) :
    trimF w (meetF f g) = meetF (trimF w f) (trimF w g) := by
  have m := trim_profile w p.1
  have n := trim_profile w q.1
  have u := trim_profile w (p.meet q).1
  apply u.1.same (m.1.meet n.1)
  · rw [u.2.1,left_meet m.1.1 n.1.1,m.2.1,n.2.1]
    funext x
    cases w
    · simp only [capsL,front_meet p.1 q.1,left_meet p.1 q.1,Pi.sup_apply,lt_inf_iff]
      by_cases a : x < front f <;> by_cases b : x < front g <;> simp [a,b]
    simp [capsL]
  rw [u.2.2,right_meet,m.2.2,n.2.2]
  funext x
  simp only [capsR,back_meet,right_meet,Pi.inf_apply,le_inf_iff]
  by_cases a : x ≤ back f <;> by_cases b : x ≤ back g <;> simp [a,b]

theorem trim_mono (w : Bool) (p : good f) (q : good g) (h : before f g) :
    before (trimF w f) (trimF w g) := by
  rw [before,← trim_meet w p q,show meetF f g = f from h]

theorem trim_collapseL (w : Bool) (p : good f) (q : good g) :
    trimF w (meetF (trimF w f) g) = trimF w (meetF f g) := by
  rw [trim_meet w (trim_good _ p.1) q,trim_twice w p.1,← trim_meet w p q]

theorem trim_collapseR (w : Bool) (p : good f) (q : good g) :
    trimF w (meetF f (trimF w g)) = trimF w (meetF f g) := by
  rw [meet_symm,trim_collapseL w q p,meet_symm]

noncomputable def alt (w : Bool) (f g : Fz) : Fz :=
  if f = oneF then g else if g = oneF then f else trimF w (meetF f g)

noncomputable def hollow : BOp Fz := alt false
noncomputable def solid : BOp Fz := alt true

theorem alt_apply (w : Bool) (a : f ≠ oneF) (b : g ≠ oneF) :
    alt w f g = trimF w (meetF f g) := by simp [alt,a,b]

theorem alt_one (w : Bool) (f : Fz) : alt w f oneF = f := by
  by_cases a : f = oneF <;> simp [alt,a]

theorem one_alt (w : Bool) (f : Fz) : alt w oneF f = f := by simp [alt]

theorem alt_comm (w : Bool) (f g : Fz) : alt w f g = alt w g f := by
  by_cases a : f = oneF
  · rw [a,one_alt,alt_one]
  by_cases b : g = oneF
  · rw [b,one_alt,alt_one]
  rw [alt_apply w a b,alt_apply w b a,meet_symm]

theorem alt_good (w : Bool) (p : good f) (q : good g) : good (alt w f g) := by
  by_cases a : f = oneF
  · rw [a,one_alt]; exact q
  by_cases b : g = oneF
  · rw [b,alt_one]; exact p
  rw [alt_apply w a b]
  exact trim_good _ (p.meet q).1

theorem alt_bound (w : Bool) (p : good f) (q : good g) : before (alt w f g) f := by
  by_cases a : f = oneF
  · rw [a,one_alt]
    exact meet_one g
  by_cases b : g = oneF
  · rw [b,alt_one]
    exact before_self p
  rw [alt_apply w a b]
  exact before.trans (trim_good _ (p.meet q).1) (p.meet q) p
    (trim_before w (p.meet q)) (meet_le p q)

theorem alt_ne_one (w : Bool) (p : good f) (q : good g) (a : f ≠ oneF) :
    alt w f g ≠ oneF := before_not_one (alt_bound w p q) a

theorem alt_assoc (w : Bool) (p : good f) (q : good g) (r : good h) :
    alt w (alt w f g) h = alt w f (alt w g h) := by
  by_cases a : f = oneF
  · rw [a,one_alt,one_alt]
  by_cases b : g = oneF
  · rw [b,alt_one,one_alt]
  by_cases c : h = oneF
  · rw [c,alt_one,alt_one]
  rw [alt_apply w (alt_ne_one w p q a) c,alt_apply w a (alt_ne_one w q r b),
    alt_apply w a b,alt_apply w b c,trim_collapseL w (p.meet q) r,
    trim_collapseR w p (q.meet r),meet_assoc]

theorem alt_meet (w : Bool) (p : good f) (q : good g) (r : good h) :
    alt w f (meetF g h) = meetF (alt w f g) (alt w f h) := by
  by_cases a : f = oneF
  · rw [a,one_alt,one_alt,one_alt]
  by_cases b : g = oneF
  · rw [b,meet_symm oneF,meet_one,alt_one,meet_symm]
    exact (alt_bound w p r).symm
  by_cases c : h = oneF
  · rw [c,meet_one,alt_one]
    exact (alt_bound w p q).symm
  have ne := before_not_one (meet_le q r) b
  rw [alt_apply w a ne,alt_apply w a b,alt_apply w a c,← trim_meet w (p.meet q) (p.meet r)]
  have k : meetF (meetF f g) f = meetF f g := meet_le p q
  rw [← meet_assoc (meetF f g) f h,k,meet_assoc]

theorem alt_basic (w : Bool) : BasicNorm (alt w) := by
  refine ⟨⟨fun _ _ p q => alt_good w p q,fun f g _ _ => alt_comm w f g,
    fun _ _ _ p q r => alt_assoc w p q r,fun f _ => alt_one w f⟩,?_⟩
  intro f g h p q r m
  have v := alt_meet w r p q
  rw [show meetF f g = f from m,alt_comm w h f,alt_comm w h g] at v
  exact v.symm

theorem front_band (h : a ≤ b) : front (band a b) = a := by
  apply le_antisymm
  · apply front_le
    simp [left_band h]
  refine le_sInf fun x k => ?_
  change leftE (band a b) x = ⊤ at k
  by_contra e
  simp [left_band h,e] at k

theorem back_band (h : a ≤ b) : back (band a b) = b := by
  apply le_antisymm
  · refine sSup_le fun x k => ?_
    change rightE (band a b) x = ⊤ at k
    by_contra e
    simp [right_band h,e] at k
  apply le_back
  simp [right_band h]

theorem trim_band (h : a ≤ b) : trimF false (band a b) = band a b := by
  funext x
  simp only [trimF,Pi.inf_apply,capsL,capsR,front_band h,back_band h,
    left_band h,right_band h]
  by_cases m : a ≤ x <;> by_cases n : x ≤ b <;>
    simp [band,m,n,lt_iff_not_ge]

theorem hollow_band (i : a ≤ b) (j : c ≤ d) :
    hollow (band a b) (band c d) = band (a ⊓ c) (b ⊓ d) := by
  rw [← meet_band i j]
  by_cases x : band a b = oneF
  · rw [x,hollow,one_alt,meet_symm,meet_one]
  by_cases y : band c d = oneF
  · rw [y,hollow,alt_one,meet_one]
  rw [hollow,alt_apply false x y,meet_band i j,trim_band (inf_le_inf i j)]

def claim_7 : Prop := RestrictedNorm hollow

theorem prove_claim_7 : claim_7 := by
  refine ⟨alt_basic false,⟨?_,?_,?_⟩⟩
  · intro a b h
    rw [fullF,hollow_band bot_le h,bot_inf_eq,top_inf_eq]
  · intro a b
    exact ⟨a ⊓ b,hollow_band le_rfl le_rfl⟩
  intro a b c d i j
  exact ⟨_,_,inf_le_inf i j,hollow_band i j⟩

noncomputable def eta (f g : Fz) : Pt := front f ⊓ front g
noncomputable def xi (f g : Fz) : Pt := back f ⊓ back g

theorem cuts_ordered (p : good f) (q : good g) : eta f g ≤ xi f g :=
  inf_le_inf p.1.ordered q.1.ordered

noncomputable def leftFormula (f g : Fz) : Fz := fun t =>
  if t < eta f g then leftE f t ⊔ leftE g t else ⊤

noncomputable def rightFormula (f g : Fz) : Fz := fun t =>
  if t < xi f g then ⊤ else if t = xi f g then rightE f (xi f g) ⊓ rightE g (xi f g) else ⊥

theorem alt_right (w : Bool) (p : good f) (q : good g) (a : f ≠ oneF) (b : g ≠ oneF) :
    rightE (alt w f g) = rightFormula f g := by
  rw [alt_apply w a b,(trim_profile _ (p.meet q).1).2.2]
  funext t
  have m : back (meetF f g) = xi f g := back_meet _ _
  rw [capsR,m,rightFormula]
  rcases lt_trichotomy t (xi f g) with h | h | h
  · rw [ite_eq_left h.le,ite_eq_left h]
    exact before_back (h.trans_le m.ge)
  · subst t
    rw [ite_eq_left (le_refl _),ite_eq_right (lt_irrefl _),ite_eq_left rfl,right_meet]
    rfl
  rw [ite_eq_right h.not_ge,ite_eq_right h.not_gt,ite_eq_right h.ne']

def claim_8 : Prop := ∀ f g, good f → good g → f ≠ oneF → g ≠ oneF →
  leftE (hollow f g) = leftFormula f g ∧ rightE (hollow f g) = rightFormula f g

theorem prove_claim_8 : claim_8 := by
  intro f g p q a b
  refine ⟨?_,alt_right false p q a b⟩
  rw [hollow,alt_apply _ a b,(trim_profile _ (p.meet q).1).2.1]
  funext t
  simp [capsL,front_meet p.1 q.1,left_meet p.1 q.1,leftFormula,eta]

def claim_9 : Prop := ∀ f g, good f → good g → f ≠ oneF → g ≠ oneF → hollow f g ≠ oneF

theorem prove_claim_9 : claim_9 := fun _ _ p q a _ => alt_ne_one false p q a

def claim_10 : Prop := ∀ f g h, good f → good g → good h →
  hollow f (meetF g h) = meetF (hollow f g) (hollow f h)

theorem prove_claim_10 : claim_10 := fun _ _ _ p q r => alt_meet false p q r

noncomputable def hollowBody (f g : Fz) : Fz := fun t =>
  if t < eta f g then leftE f t ⊔ leftE g t else rightFormula f g t

theorem hollow_body (p : good f) (q : good g) (a : f ≠ oneF) (b : g ≠ oneF) :
    hollow f g = hollowBody f g := by
  have m := prove_claim_8 f g p q a b
  have n := (alt_good false p q).2
  change fConvex (hollow f g) at n
  rw [convex_iff.mp n,m.1,m.2]
  funext t
  rw [Pi.inf_apply,leftFormula,hollowBody]
  by_cases h : t < eta f g
  · rw [ite_eq_left h,ite_eq_left h,rightFormula,ite_eq_left (h.trans_le (cuts_ordered p q)),inf_top_eq]
  rw [ite_eq_right h,ite_eq_right h,top_inf_eq]

theorem solid_body (p : good f) (q : good g) (a : f ≠ oneF) (b : g ≠ oneF) :
    solid f g = rightFormula f g := by
  have r := alt_right true p q a b
  rw [solid,← r,alt_apply true a b,(trim_profile _ (p.meet q).1).2.2]
  funext t
  simp [trimF,capsL]

noncomputable def quarter3 : Pt := ⟨3/4,by constructor <;> norm_num⟩
noncomputable def twoThird : Pt := ⟨2/3,by constructor <;> norm_num⟩

theorem mid_lt_q : half < quarter3 := by
  change (1/2 : ℝ) < 3/4
  norm_num

theorem q_lt_end : quarter3 < ⊤ := by
  change (3/4 : ℝ) < 1
  norm_num

noncomputable def profileL : Fz := fun t => if t ≤ half then ⊥ else ⊤

noncomputable def profileR : Fz := fun t =>
  if v : t ≤ half then ⊤ else
    ⟨2 * (1 - (t : ℝ)),by
      have u : (1/2 : ℝ) < t.val := lt_of_not_ge v
      constructor
      · linarith [t.property.2]
      linarith⟩

noncomputable def exF := atom quarter3
noncomputable def exG := profileL ⊓ profileR
noncomputable def exH : Fz := fun t => t

theorem profRval {t : Pt} (v : half < t) : (profileR t : ℝ) = 2 * (1 - (t : ℝ)) := by
  simp [profileR,v.not_ge]

theorem profileG : good exG ∧ leftE exG = profileL ∧ rightE exG = profileR := by
  apply envelope_good
  · intro x y h
    by_cases u : y ≤ half
    · simp [profileL,u,h.trans u]
    simp [profileL,u]
  · intro x y h
    by_cases u : x ≤ half
    · simp [profileR,u]
    have a := lt_of_not_ge u
    change (profileR y : ℝ) ≤ (profileR x : ℝ)
    rw [profRval (a.trans_le h),profRval a]
    change (x : ℝ) ≤ (y : ℝ) at h
    linarith
  apply normal_by_levels
  intro a h
  change (a : ℝ) < 1 at h
  let t : Pt := ⟨(3 - (a : ℝ)) / 4,by constructor <;> linarith [a.property.1]⟩
  have u : half < t := by
    change (1/2 : ℝ) < (3 - (a : ℝ)) / 4
    linarith
  refine ⟨t,?_⟩
  rw [Pi.inf_apply,show profileL t = ⊤ by simp [profileL,u.not_ge],top_inf_eq]
  change (a : ℝ) < (profileR t : ℝ)
  rw [profRval u]
  change (a : ℝ) < 2 * (1 - (3 - (a : ℝ)) / 4)
  linarith

theorem exG_at (h : x ≤ half) : exG x = ⊥ := by simp [exG,profileL,h]

theorem exG_tail (h : half < x) : (exG x : ℝ) = 2 * (1 - (x : ℝ)) := by
  simp [exG,profileL,h.not_ge,profRval h]

theorem exG_no_max (x : Pt) : exG x < ⊤ := by
  rcases le_or_gt x half with e|e
  · rw [exG_at e]
    exact bot_lt_top
  change (exG x : ℝ) < 1
  rw [exG_tail e]
  change (1/2 : ℝ) < (x : ℝ) at e
  linarith

theorem profileH : good exH ∧ leftE exH = exH ∧ rightE exH = (fun _ => ⊤) := by
  exact ⟨⟨top_unique (le_peak exH ⊤),fun _ _ _ h _ => inf_le_left.trans h⟩,
    funext fun x => le_antisymm (leftE_le fun _ k => k) (le_leftE exH le_rfl),
    funext fun _ => top_unique (le_rightE exH le_top)⟩

theorem cutG : front exG = half ∧ back exG = half := by
  have a : half ≤ front exG := by
    apply le_sInf
    intro x h
    change leftE exG x = ⊤ at h
    by_contra! v
    simp [profileG.2.1,profileL,v.le] at h
  have b : back exG ≤ half := by
    apply sSup_le
    intro x h
    change rightE exG x = ⊤ at h
    by_contra! v
    have m : exG x = ⊤ := by
      rw [profileG.1.2.eq x,h,profileG.2.1]
      simp [profileL,v.not_ge]
    exact (exG_no_max x).ne m
  have p := profileG.1.1.ordered
  exact ⟨le_antisymm (p.trans b) a,le_antisymm b (a.trans p)⟩

theorem cutH : front exH = ⊤ ∧ back exH = ⊤ := by
  have a : front exH = ⊤ := top_unique (le_sInf fun x h => by
    change leftE exH x = ⊤ at h
    rw [profileH.2.1] at h
    exact h.ge)
  exact ⟨a,top_unique (a.ge.trans profileH.1.1.ordered)⟩

noncomputable def exJ := joinF exG exH
noncomputable def jump : Fz := fun t => if t ≤ half then ⊥ else t

theorem profileJ : good exJ ∧ leftE exJ = jump ∧ rightE exJ = (fun _ => ⊤) ∧ exJ = jump := by
  have g := profileG.1.join profileH.1
  have l : leftE exJ = jump := by
    rw [exJ,left_join,profileG.2.1,profileH.2.1]
    funext t
    by_cases i : t ≤ half <;> simp [jump,profileL,exH,i]
  have r : rightE exJ = (fun _ => ⊤) := by
    rw [exJ,right_join profileG.1.1 profileH.1.1,profileH.2.2]
    funext t
    simp
  refine ⟨g,l,r,?_⟩
  have e := convex_iff.mp (show fConvex exJ from g.2)
  rw [e,l,r]
  funext t
  simp

theorem exF_ne : exF ≠ oneF := fun h => q_lt_end.ne (atomInj h)
theorem exG_ne : exG ≠ oneF := fun h =>
  (exG_no_max ⊤).ne ((congrFun h ⊤).trans one_at)
theorem exH_ne : exH ≠ oneF := fun h =>
  half_pos.ne' ((congrFun h half).trans (one_miss half_lt))
theorem exJ_ne : exJ ≠ oneF := by
  intro h
  have m := congrFun h quarter3
  rw [profileJ.2.2.2,jump,ite_eq_right mid_lt_q.not_ge,one_miss q_lt_end] at m
  exact (half_pos.trans mid_lt_q).ne' m

noncomputable def snap (a : Pt) (v : Fz) : Fz := fun t =>
  if t < a then v t else if t = a then ⊤ else ⊥

theorem exF_product (p : good f) (q : f ≠ oneF) (a : Pt)
    (l : quarter3 ⊓ front f = a) (r : quarter3 ⊓ back f = a)
    (h : rightE f a = ⊤) : hollow exF f = snap a (leftE f) := by
  have u : a ≤ quarter3 := l.ge.trans inf_le_left
  rw [hollow_body (show good exF from atom_good _) p exF_ne q]
  funext t
  have e : eta exF f = a := by rw [eta,exF,atom,front_band le_rfl,l]
  have z : xi exF f = a := by rw [xi,exF,atom,back_band le_rfl,r]
  rw [hollowBody,e,snap]
  by_cases b : t < a
  · rw [ite_eq_left b,ite_eq_left b,exF,atom,left_band le_rfl,
        ite_eq_right (b.trans_le u).not_ge,bot_sup_eq]
  rw [ite_eq_right b,ite_eq_right b,rightFormula,z,ite_eq_right b,h,
    exF,atom,right_band le_rfl,ite_eq_left u,top_inf_eq]

theorem exFG : hollow exF exG = atom half := by
  rw [exF_product profileG.1 exG_ne half (by rw [cutG.1,inf_eq_right.mpr mid_lt_q.le])
    (by rw [cutG.2,inf_eq_right.mpr mid_lt_q.le])
    (by simp [profileG.2.2,profileR]),profileG.2.1]
  funext t
  rcases lt_trichotomy t half with i|i|i
  · rw [snap,ite_eq_left i,profileL,ite_eq_left i.le,atomMiss i.ne]
  · subst t
    simp [snap,atomAt]
  rw [snap,ite_eq_right i.not_gt,ite_eq_right i.ne',atomMiss i.ne']

theorem exFH : hollow exF exH = snap quarter3 exH := by
  rw [exF_product profileH.1 exH_ne quarter3 (by rw [cutH.1,inf_top_eq])
    (by rw [cutH.2,inf_top_eq]) (by rw [profileH.2.2]),profileH.2.1]

theorem exFJ : hollow exF exJ = snap quarter3 jump := by
  rw [exF_product profileJ.1 exJ_ne quarter3
    (by rw [exJ,front_join,cutH.1,sup_top_eq,inf_top_eq])
    (by rw [exJ,back_join profileG.1.1 profileH.1.1,cutH.2,sup_top_eq,inf_top_eq])
    (by rw [profileJ.2.2.1]),profileJ.2.1]

theorem distinct_sides :
    hollow exF exJ half = ⊥ ∧ joinF (hollow exF exG) (hollow exF exH) half = half := by
  constructor
  · simp [exFJ,snap,mid_lt_q,jump]
  have m := (prove_claim_8 exF exH (atom_good _) profileH.1 exF_ne exH_ne).1
  have l : leftE (hollow exF exH) half = half := by
    rw [m,leftFormula,eta,exF,atom,front_band le_rfl,cutH.1,inf_top_eq,
      ite_eq_left mid_lt_q,left_band le_rfl,ite_eq_right mid_lt_q.not_ge,bot_sup_eq,profileH.2.1]
    rfl
  rw [joinF_at,exFG,l,atomAt,exFH,snap,ite_eq_left mid_lt_q]
  change (leftE (atom half) half ⊓ half) ⊔ (⊤ ⊓ half) = half
  rw [top_inf_eq,sup_eq_right.mpr inf_le_right]

def claim_11 : Prop := ∃ f g h, good f ∧ good g ∧ good h ∧
  hollow f (joinF g h) ≠ joinF (hollow f g) (hollow f h)

theorem prove_claim_11 : claim_11 := by
  refine ⟨exF,exG,exH,atom_good _,profileG.1,profileH.1,fun e => ?_⟩
  exact half_pos.ne (distinct_sides.1.symm.trans ((congrFun e half).trans distinct_sides.2))

def O5 (P : BOp Fz) : Prop := ∀ a b, a ≤ b → P fullF (band a b) = band ⊥ b
def O6 (P : BOp Fz) : Prop := ∀ a b, ∃ c, P (atom a) (atom b) = atom c
def O7 (P : BOp Fz) : Prop := ∀ a b c d, a ≤ b → c ≤ d →
    ∃ s t, s ≤ t ∧ P (band a b) (band c d) = band s t

def claim_12 : Prop := ∀ f g, good f → good g → good (solid f g)

theorem prove_claim_12 : claim_12 := fun _ _ p q => alt_good true p q

def claim_13 : Prop := ∀ f g, good f → good g → f ≠ oneF → g ≠ oneF →
  leftE (solid f g) = (fun _ => ⊤) ∧ rightE (solid f g) = rightFormula f g

theorem prove_claim_13 : claim_13 := by
  intro f g p q a b
  refine ⟨?_,alt_right true p q a b⟩
  rw [solid,alt_apply _ a b,(trim_profile _ (p.meet q).1).2.1]
  funext t
  simp [capsL]

theorem solid_atoms (u : a < ⊤) (v : b < ⊤) :
    solid (atom a) (atom b) = band ⊥ (a ⊓ b) := by
  have i : atom a ≠ oneF := fun h => u.ne (atomInj h)
  have j : atom b ≠ oneF := fun h => v.ne (atomInj h)
  rw [solid,alt_apply true i j,atom,atom,meet_band le_rfl le_rfl]
  funext t
  simp only [trimF,Pi.inf_apply,capsL,capsR,back_band le_rfl,right_band le_rfl]
  by_cases k : t ≤ a ⊓ b <;> simp [band,k]

theorem band_ne_single (u : ⊥ < a) (c : Pt) : band ⊥ a ≠ atom c := by
  intro eq
  have hit : ∀ x, x ≤ a → x = c := by
    intro x h
    by_contra e
    exact top_ne_bot ((band_at (bot_le : (⊥ : Pt) ≤ x) h).symm.trans
      ((congrFun eq x).trans (atomMiss e)))
  exact u.ne ((hit _ bot_le).trans (hit _ le_rfl).symm)

def claim_14 : Prop := ¬O6 solid

theorem prove_claim_14 : claim_14 := by
  intro p
  obtain ⟨c,h⟩ := p half half
  rw [solid_atoms half_lt half_lt,inf_idem] at h
  exact band_ne_single half_pos c h

def claim_15 : Prop := BasicNorm solid ∧ ¬RestrictedNorm solid

theorem prove_claim_15 : claim_15 :=
  ⟨alt_basic true,fun h => prove_claim_14 h.atoms⟩

def incBoth (D : BOp Pt) : Prop := ∀ {x y u v}, x ≤ u → y ≤ v → D x y ≤ D u v
def horiz (D : BOp Pt) : Prop := ∀ a, Continuous (fun x => D x a)
def vert (D : BOp Pt) : Prop := ∀ a, Continuous (fun x => D a x)

theorem holdBelow {q : Pt → Prop} (p : ∀ᶠ x in 𝓝 a, q x) :
    ∃ u, q u ∧ ∀ᶠ x in 𝓝 a, u ≤ x := by
  rcases eq_bot_or_bot_lt a with h | h
  · exact ⟨a,p.self_of_nhds,Eventually.of_forall fun _ => h.le.trans bot_le⟩
  obtain ⟨l,r,s⟩ := exists_Ioc_subset_of_mem_nhds p ⟨_,h⟩
  obtain ⟨u,i,j⟩ := exists_between r
  exact ⟨u,s ⟨i,j.le⟩,(eventually_gt_nhds j).mono fun _ z => z.le⟩

theorem holdAbove {q : Pt → Prop} (p : ∀ᶠ x in 𝓝 a, q x) :
    ∃ u, q u ∧ ∀ᶠ x in 𝓝 a, x ≤ u := by
  rcases eq_top_or_lt_top a with h | h
  · exact ⟨a,p.self_of_nhds,Eventually.of_forall fun _ => le_top.trans h.ge⟩
  obtain ⟨l,r,s⟩ := exists_Ico_subset_of_mem_nhds p ⟨_,h⟩
  obtain ⟨u,i,j⟩ := exists_between r
  exact ⟨u,s ⟨i.le,j⟩,(eventually_lt_nhds i).mono fun _ z => z.le⟩

def claim_16 : Prop := ∀ D, incBoth D → (cOp D ↔ vert D ∧ horiz D)

theorem prove_claim_16 : claim_16 := by
  intro D m
  refine ⟨fun e => ⟨e.fixL,e.fixR⟩,?_⟩
  rintro ⟨u,v⟩
  rw [cOp,continuous_iff_continuousAt]
  rintro ⟨a,b⟩
  have s : Tendsto Prod.fst (𝓝 (a,b)) (𝓝 a) := continuous_fst.continuousAt
  have t : Tendsto Prod.snd (𝓝 (a,b)) (𝓝 b) := continuous_snd.continuousAt
  apply tendsto_order.mpr
  constructor
  · intro c h
    change c < D a b at h
    have k : ∀ᶠ y in 𝓝 b, c < D a y := (u a).continuousAt.eventually (eventually_gt_nhds h)
    obtain ⟨y,i,j⟩ := holdBelow k
    have l : ∀ᶠ x in 𝓝 a, c < D x y := (v y).continuousAt.eventually (eventually_gt_nhds i)
    filter_upwards [s.eventually l,t.eventually j] with w e g
    exact e.trans_le (m le_rfl g)
  intro c h
  change D a b < c at h
  have k : ∀ᶠ y in 𝓝 b, D a y < c := (u a).continuousAt.eventually (eventually_lt_nhds h)
  obtain ⟨y,i,j⟩ := holdAbove k
  have l : ∀ᶠ x in 𝓝 a, D x y < c := (v y).continuousAt.eventually (eventually_lt_nhds i)
  filter_upwards [s.eventually l,t.eventually j] with w e g
  exact (m le_rfl g).trans_lt e

theorem comm_sections (p : incBoth D) (q : scalarComm D) : horiz D ↔ cOp D := by
  rw [prove_claim_16 _ p]
  refine ⟨fun e => ⟨?_,e⟩,And.right⟩
  intro a
  rw [show (fun x => D a x) = (fun x => D x a) from funext (q a)]
  exact e a

theorem ValueConorm.both (p : ValueConorm D) (i : x ≤ a) (j : y ≤ b) : D x y ≤ D a b :=
  (p.inc _ _ _ i).trans ((p.comm a y).le.trans ((p.inc _ _ _ j).trans (p.comm b a).le))

theorem ValueConorm.hit (p : ValueConorm D) (x y : Pt) : D x y = ⊥ ↔ x = ⊥ ∧ y = ⊥ := by
  constructor
  · intro h
    exact ⟨bot_unique ((p.unit x).ge.trans ((p.both le_rfl bot_le).trans h.le)),
      bot_unique ((p.unit y).ge.trans
        ((p.both le_rfl bot_le).trans ((p.comm y x).le.trans h.le)))⟩
  rintro ⟨rfl,rfl⟩
  exact p.unit _

def claim_17 : Prop :=
  (∀ D, ValueNorm D → ∀ x y, D x y = ⊤ ↔ x = ⊤ ∧ y = ⊤) ∧
  (∀ D, ValueConorm D → ∀ x y, D x y = ⊥ ↔ x = ⊥ ∧ y = ⊥)

theorem prove_claim_17 : claim_17 := ⟨fun _ p => p.hit,fun _ p => p.hit⟩

def zero3 (S : BOp Pt) : Prop := S ⊥ ⊥ = ⊥ ∧ S ⊥ ⊤ = ⊥ ∧ S ⊤ ⊥ = ⊥
def bool4 (S : BOp Pt) : Prop := zero3 S ∧ S ⊤ ⊤ = ⊤
def pointLaw (D S : BOp Pt) := ∀ a b, conv D S (atom a) (atom b) = atom (D a b)

theorem point_table (h : zero3 S) (a b y z : Pt) :
    S (atom a y) (atom b z) = if y = a ∧ z = b then S ⊤ ⊤ else ⊥ := by
  rcases eq_or_ne y a with u|u <;> rcases eq_or_ne z b with v|v
  · simp [u,v,atomAt]
  · simp [u,v,atomAt,atomMiss v,h.2.2]
  · simp [u,v,atomAt,atomMiss u,h.2.1]
  simp [u,v,atomMiss u,atomMiss v,h.1]

theorem point_product (h : zero3 S) (D : BOp Pt) (a b x : Pt) :
    conv D S (atom a) (atom b) x = if x = D a b then S ⊤ ⊤ else ⊥ := by
  apply le_antisymm
  · apply conv_le
    intro y z m
    rw [point_table h]
    split
    · next t =>
        obtain ⟨rfl,rfl⟩ := t
        rw [ite_eq_left m.symm]
    exact bot_le
  split
  · next m =>
      have v := le_conv (S := S) (f := atom a) (g := atom b) m.symm
      simpa only [atomAt] using v
  exact bot_le

theorem point_law (h : bool4 S) : pointLaw D S := by
  intro a b
  funext x
  rw [point_product h.1,h.2]
  by_cases k : x = D a b
  · rw [k,ite_eq_left rfl,atomAt]
  rw [ite_eq_right k,atomMiss k]

theorem get_one_one (h : zero3 S) (k : O6 (conv D S)) : S ⊤ ⊤ = ⊤ := by
  obtain ⟨u,i⟩ := k ⊥ ⊥
  have e := congrFun i u
  rw [point_product h,atomAt] at e
  split at e
  · exact e
  exact False.elim (bot_ne_top e)

def claim_18 : Prop := ∀ D S, ValueNorm D → zero3 S → O6 (conv D S) →
  S ⊤ ⊤ = ⊤ ∧ pointLaw D S

theorem prove_claim_18 : claim_18 :=
  fun _ _ _ h k => ⟨get_one_one h k,point_law ⟨h,get_one_one h k⟩⟩

theorem two_outputs {u s : Pt} (l : s ≤ atom u half) (r : s ≤ atom u ⊤) : s = ⊥ := by
  by_cases e : half = u
  · rw [← e,atomMiss half_lt.ne'] at r
    exact bot_unique r
  rw [atomMiss e] at l
  exact bot_unique l

theorem get_zero3 (p : ValueNorm D) (k : O6 (conv D S)) : zero3 S := by
  have z (b : Pt) : S ⊥ (atom b ⊤) = ⊥ := by
    obtain ⟨u,i⟩ := k ⊥ b
    have t (x : Pt) (h : ⊥ < x) : S ⊥ (atom b ⊤) ≤ atom u x := by
      have v := le_conv (S := S) (f := atom ⊥) (g := atom b) (p.unit x)
      rw [i,atomMiss h.ne'] at v
      exact v
    exact two_outputs (t _ half_pos) (t _ bot_lt_top)
  have a := z half
  have b := z ⊤
  rw [atomMiss half_lt.ne'] at a
  rw [atomAt] at b
  refine ⟨a,b,?_⟩
  obtain ⟨u,i⟩ := k ⊤ ⊥
  have t (x : Pt) (h : ⊥ < x) : S ⊤ ⊥ ≤ atom u x := by
    have v := le_conv (S := S) (f := atom ⊤) (g := atom ⊥) (p.leftUnit x)
    rw [i,atomAt,atomMiss h.ne'] at v
    exact v
  exact two_outputs (t _ half_pos) (t _ bot_lt_top)

def claim_20 : Prop := ∀ D S, ValueNorm D →
  (O6 (conv D S) ↔ bool4 S) ∧ (bool4 S ↔ pointLaw D S)

theorem point_iff {D S : BOp Pt} (m : O6 (conv D S) → bool4 S) :
    (O6 (conv D S) ↔ bool4 S) ∧ (bool4 S ↔ pointLaw D S) := by
  have r : pointLaw D S → O6 (conv D S) := fun q a b => ⟨_,q a b⟩
  exact ⟨⟨m,fun h => r (point_law h)⟩,⟨point_law,fun h => m (r h)⟩⟩

theorem prove_claim_20 : claim_20 := by
  intro D S p
  apply point_iff
  intro h
  exact ⟨get_zero3 p h,get_one_one (get_zero3 p h) h⟩

def edge2 (S : BOp Pt) : Prop := S ⊤ ⊥ = ⊥ ∧ S ⊤ ⊤ = ⊤
def O5dual (P : BOp Fz) := ∀ a b, a ≤ b → P fullF (band a b) = band a ⊤

theorem edge_necessary (p : ValueNorm D) (k : O5 (conv D S)) : edge2 S := by
  have i := congrFun (k ⊥ ⊥ le_rfl) ⊤
  have j := congrFun (k ⊤ ⊤ le_rfl) ⊤
  rw [conv_top p,full_at,band_miss (a := ⊥) (b := ⊥) (x := ⊤)
    (fun v => bot_lt_top.not_ge v.2)] at i
  rw [conv_top p,full_at,band_at le_rfl le_rfl,band_at bot_le le_rfl] at j
  exact ⟨i,j⟩

theorem O5_gaps (p : ValueNorm D) (k : O5 (conv D S)) : noGaps D := by
  intro b x h
  by_contra u
  have z : conv D S fullF (band b b) x ≤ ⊥ := by
    apply conv_le
    intro y t i
    have e : t ≠ b := by
      rintro rfl
      exact u ⟨y,(p.comm _ _).trans i⟩
    change S (fullF y) (atom b t) ≤ ⊥
    rw [full_at,atomMiss e,(edge_necessary p k).1]
  rw [k b b le_rfl,band_at bot_le h] at z
  exact bot_lt_top.not_ge z

theorem gap_of_continuity (p : ValueNorm D) (e : cOp D) : noGaps D := by
  intro b x h
  have t : x ∈ Icc (D b ⊥) (D b ⊤) := by rw [p.zero,p.unit]; exact ⟨bot_le,h⟩
  obtain ⟨y,_,u⟩ := intermediate_value_Icc bot_le (e.fixL b).continuousOn t
  exact ⟨y,u⟩

theorem edge_sufficient (p : ValueNorm D) (e : edge2 S) (k : noGaps D) : O5 (conv D S) := by
  intro a b i
  funext x
  by_cases h : x ≤ b
  · obtain ⟨z,u⟩ := k b x h
    have v := le_conv (f := fullF) (g := band a b) (S := S) ((p.comm z b).trans u)
    rw [full_at,band_at i le_rfl,e.2] at v
    rw [band_at bot_le h,top_unique v]
  rw [band_miss (fun w => h w.2)]
  apply bot_unique
  apply conv_le
  intro y z r
  rw [full_at,band_miss (fun w => h (r.ge.trans ((p.le_r y z).trans w.2))),e.1]

def edgeIff (D S : BOp Pt) (P : Prop) : Prop :=
  (P ↔ edge2 S ∧ horiz D) ∧ ((edge2 S ∧ horiz D) ↔ (edge2 S ∧ cOp D))

def claim_19 : Prop := ∀ D S, ValueNorm D → edgeIff D S (O5 (conv D S))

theorem prove_claim_19 : claim_19 := by
  intro D S p
  have e : horiz D ↔ cOp D := comm_sections (fun u v => p.both u v) p.comm
  refine ⟨⟨fun k => ⟨edge_necessary p k,(norm_continuous p (O5_gaps p k) |> e.mpr)⟩,
    fun k => edge_sufficient p k.1 (gap_of_continuity p (e.mp k.2))⟩,and_congr_right' e⟩

def rectImage (D : BOp Pt) (a b c d : Pt) : Set Pt :=
  (fun p : Pt × Pt => D p.1 p.2) '' (Icc a b ×ˢ Icc c d)

theorem rect_eq (m : incBoth D) (t : cOp D) (i : a ≤ b) (j : c ≤ d) :
    rectImage D a b c d = Icc (D a c) (D b d) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    exact ⟨m hy.1 hz.1,m hy.2 hz.2⟩
  have l : (a,c) ∈ Icc a b ×ˢ Icc c d := ⟨⟨le_rfl,i⟩,⟨le_rfl,j⟩⟩
  have r : (b,d) ∈ Icc a b ×ˢ Icc c d := ⟨⟨i,le_rfl⟩,⟨j,le_rfl⟩⟩
  exact (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value l r
    (Continuous.continuousOn t)

theorem band_table (k : bool4 S) (a b c d y z : Pt) :
    S (band a b y) (band c d z) =
      if (y,z) ∈ Icc a b ×ˢ Icc c d then ⊤ else ⊥ := by
  by_cases i : a ≤ y ∧ y ≤ b <;> by_cases j : c ≤ z ∧ z ≤ d <;>
    simp only [mem_prod_eq,mem_Icc,band,i,j,ite_true,ite_false,true_and,false_and,
      k.1.1,k.1.2.1,k.1.2.2,k.2]

theorem band_image (k : bool4 S) (D : BOp Pt) (a b c d x : Pt) :
    conv D S (band a b) (band c d) x = if x ∈ rectImage D a b c d then ⊤ else ⊥ := by
  split
  · next h =>
      obtain ⟨⟨y,z⟩,m,w⟩ := h
      have v := le_conv (S := S) (f := band a b) (g := band c d) (show D y z = x from w)
      rw [band_table k,ite_eq_left m] at v
      exact top_unique v
  next h =>
    apply bot_unique
    apply conv_le
    intro y z m
    rw [band_table k,ite_eq_right (fun i => h ⟨(y,z),i,m⟩)]

theorem band_product (m : incBoth D) (t : cOp D) (k : bool4 S) (i : a ≤ b) (j : c ≤ d) :
    conv D S (band a b) (band c d) = band (D a c) (D b d) := by
  funext x
  rw [band_image k,rect_eq m t i j,band]
  simp only [mem_Icc]

theorem get_cont (p : ValueNorm D) (k : O5 (conv D S)) : cOp D :=
  norm_continuous p (O5_gaps p k)

def claim_21 : Prop := ∀ D S, ValueNorm D → O5 (conv D S) → O6 (conv D S) → O7 (conv D S)

theorem prove_claim_21 : claim_21 := by
  intro D S p h k a b c d i j
  exact ⟨_,_,p.both i j,band_product (fun u v => p.both u v) (get_cont p h)
    ((prove_claim_20 _ _ p).1.mp k) i j⟩

def claim_22 : Prop := ∀ D S, ValueNorm D → cOp D → RestrictedNorm (conv D S) → ValueNorm S

theorem prove_claim_22 : claim_22 := fun _ _ p _ h => recover_values p h

def claim_23 : Prop := ∀ D S, ValueConorm D → cOp D → RestrictedConorm (conv D S) → ValueNorm S

theorem prove_claim_23 : claim_23 := by
  intro D S p _ k
  have v := k.flip
  rw [dual_conv] at v
  exact recover_values p.flip v

def claim_24 : Prop := ∀ D S, ValueNorm D → RestrictedNorm (conv D S) → cOp D ∧ ValueNorm S

theorem prove_claim_24 : claim_24 := by
  intro D S p k
  have c := get_cont p k.full
  exact ⟨c,prove_claim_22 _ _ p c k⟩

def claim_25 : Prop := ∀ D S, ValueConorm D → zero3 S → O6 (conv D S) →
  S ⊤ ⊤ = ⊤ ∧ pointLaw D S

theorem prove_claim_25 : claim_25 :=
  fun _ _ _ h k => ⟨get_one_one h k,point_law ⟨h,get_one_one h k⟩⟩

theorem dualO5 (p : O5dual P) : O5 (dualF P) := by
  intro a b i
  rw [dualF,mirror_full,mirror_band,p _ _ (rev_le.mpr i),mirror_band,rev_top,rev_rev]

theorem dualO5back (p : O5 P) : O5dual (dualF P) := by
  intro a b i
  rw [dualF,mirror_full,mirror_band,p _ _ (rev_le.mpr i),mirror_band,rev_rev,rev_bot]

theorem edge_conorm (p : ValueConorm D) : O5dual (conv D S) ↔ edge2 S ∧ cOp D := by
  constructor
  · intro h
    have v := dualO5 h
    rw [dual_conv] at v
    have u := (get_cont p.flip v).flip
    rw [reverse_reverse] at u
    exact ⟨edge_necessary p.flip v,u⟩
  rintro ⟨h,u⟩
  have w := dualO5back (edge_sufficient p.flip h (gap_of_continuity p.flip u.flip))
  rw [dual_conv,reverse_reverse] at w
  exact w

def claim_26 : Prop := ∀ D S, ValueConorm D → edgeIff D S (O5dual (conv D S))

theorem prove_claim_26 : claim_26 := by
  intro D S p
  have eq : edge2 S ∧ horiz D ↔ edge2 S ∧ cOp D :=
    and_congr_right' (comm_sections (fun u v => p.both u v) p.comm)
  exact ⟨(edge_conorm p).trans eq.symm,eq⟩

def claim_27 : Prop := ∀ D S, ValueConorm D →
  (O6 (conv D S) ↔ bool4 S) ∧ (bool4 S ↔ pointLaw D S)

theorem prove_claim_27 : claim_27 := by
  intro D S p
  apply point_iff
  intro k
  have v : O6 (dualF (conv D S)) := dual_atoms k
  rw [dual_conv] at v
  exact (prove_claim_20 _ _ p.flip).1.mp v

def claim_28 : Prop := ∀ D S, ValueConorm D → O5dual (conv D S) → O6 (conv D S) → O7 (conv D S)

theorem prove_claim_28 : claim_28 := by
  intro D S p h k a b c d i j
  exact ⟨_,_,p.both i j,band_product (fun u v => p.both u v) ((edge_conorm p).mp h).2
    ((prove_claim_27 _ _ p).1.mp k) i j⟩

def claim_29 : Prop := ∀ D S, ValueConorm D → RestrictedConorm (conv D S) → cOp D ∧ ValueNorm S

theorem prove_claim_29 : claim_29 := by
  intro D S p k
  have c := ((edge_conorm p).mp k.full).2
  exact ⟨c,prove_claim_23 _ _ p c k⟩

noncomputable def leftW (f : Fz) (t : Pt) : Pt :=
  if t = ⊥ then f ⊥ else ⨆ x, ⨆ _ : x < t, f x
noncomputable def rightW (f : Fz) (t : Pt) : Pt :=
  if t = ⊤ then f ⊤ else ⨆ x, ⨆ _ : t < x, f x

theorem le_leftW (f : Fz) (l : x < y) : f x ≤ leftW f y := by
  have n : y ≠ ⊥ := (bot_le.trans_lt l).ne'
  rw [leftW,ite_eq_right n]
  exact le_iSup_of_le x (le_iSup_of_le l le_rfl)

theorem le_rightW (f : Fz) (l : y < x) : f x ≤ rightW f y := by
  rw [rightW,ite_eq_right (l.trans_le le_top).ne]
  exact le_iSup_of_le x (le_iSup_of_le l le_rfl)

theorem leftW_le (n : ⊥ < x) (h : ∀ y, y < x → f y ≤ a) : leftW f x ≤ a := by
  rw [leftW,ite_eq_right n.ne']
  exact iSup_le fun t => iSup_le (h t)

theorem rightW_le (n : x < ⊤) (h : ∀ y, x < y → f y ≤ a) : rightW f x ≤ a := by
  rw [rightW,ite_eq_right n.ne]
  exact iSup_le fun t => iSup_le (h t)

theorem leftW_below (f : Fz) (x : Pt) : leftW f x ≤ leftE f x := by
  rcases (bot_le : ⊥ ≤ x).eq_or_lt with i|i
  · subst x
    rw [leftW,ite_eq_left rfl,leftE_bot]
  exact leftW_le i (fun _ h => le_leftE _ h.le)

theorem rightW_below (f : Fz) (x : Pt) : rightW f x ≤ rightE f x := by
  rcases (le_top : x ≤ ⊤).eq_or_lt with i|i
  · subst x
    rw [rightW,ite_eq_left rfl,rightE_top]
  exact rightW_le i (fun _ h => le_rightE _ h.le)

theorem cover_leftW (f : Fz) (x : Pt) : rightE f x ⊔ leftW f x = peak f := by
  refine le_antisymm (sup_le (rightE_peak _ _) ((leftW_below _ _).trans (leftE_peak _ _)))
    (peak_le fun t => ?_)
  rcases lt_or_ge t x with a|a
  · exact le_sup_of_le_right (le_leftW _ a)
  exact le_sup_of_le_left (le_rightE _ a)

theorem cover_rightW (f : Fz) (x : Pt) : leftE f x ⊔ rightW f x = peak f := by
  refine le_antisymm (sup_le (leftE_peak _ _) ((rightW_below _ _).trans (rightE_peak _ _)))
    (peak_le fun t => ?_)
  rcases lt_or_ge x t with a|a
  · exact le_sup_of_le_right (le_rightW _ a)
  exact le_sup_of_le_left (le_leftE _ a)

def claim_30 : Prop :=
  ∀ f : Fz, Monotone (leftE f) ∧ Monotone (leftW f) ∧ Antitone (rightE f) ∧
    Antitone (rightW f) ∧ ∀ x, leftE f x ⊔ rightE f x = peak f ∧
    leftE f x ⊔ rightW f x = peak f ∧ rightE f x ⊔ leftW f x = peak f

theorem prove_claim_30 : claim_30 := by
  intro f
  refine ⟨leftE_mono f,?_,rightE_anti f,?_,fun x => ⟨coverE f x,cover_rightW f x,cover_leftW f x⟩⟩
  · intro x y i
    rcases i.eq_or_lt with rfl|l
    · exact le_rfl
    exact (leftW_below _ _).trans (leftE_le (fun _ j => le_leftW f (j.trans_lt l)))
  intro x y i
  rcases i.eq_or_lt with rfl|l
  · exact le_rfl
  exact (rightW_below _ _).trans (rightE_le (fun _ j => le_rightW f (l.trans_le j)))

def claim_31 : Prop := ∀ f : Fz, ∀ x, (⨆ y, ⨆ _ : rev y = x, f y) = mirror f x

theorem prove_claim_31 : claim_31 := by
  intro f x
  refine le_antisymm (iSup_le fun y => iSup_le fun e => ?_)
    (le_iSup_of_le (rev x) (le_iSup_of_le (rev_rev x) le_rfl))
  rw [mirror,← e,rev_rev]

def claim_32 : Prop := deMorgan

theorem prove_claim_32 : claim_32 := get_deMorgan

def claim_33 : Prop := partialBounds

theorem prove_claim_33 : claim_33 := get_partialBounds

def claim_34 : Prop := completeL

theorem prove_claim_34 : claim_34 := get_completeL

theorem inf_value : ValueNorm (fun x y => x ⊓ y) :=
  ⟨inf_comm,inf_assoc,fun _ _ _ i => inf_le_inf i le_rfl,inf_top_eq⟩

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

theorem continuous_case_of_intro (p : ValueNorm D) (e : cOp D) : LatticeNorm (extOp D) := by
  have v : cOp (fun a b => a ⊓ b) := continuous_fst.min continuous_snd
  have w := norm_conv p e inf_value v
  have i : inc2 D := fun i j => p.both i j
  exact ⟨w.toFuzzyMonoid,w.toNarrowLaws,fun _ _ _ a _ _ => ext_join_dist i e a.2 _ _,
    fun _ _ _ a _ _ => ext_meet_dist i e a.2 _ _⟩

def claim_35 : Prop := ∀ D, ValueNorm D → cOp D → LatticeNorm (extOp D)

theorem prove_claim_35 : claim_35 := fun _ p e => continuous_case_of_intro p e

def claim_36 : Prop := LatticeNorm meetF

theorem prove_claim_36 : claim_36 :=
  continuous_case_of_intro inf_value (continuous_fst.min continuous_snd)

def claim_37 : Prop :=
  (∀ P, LatticeNorm P → RestrictedNorm P) ∧
  (RestrictedNorm hollow ∧ ¬LatticeNorm hollow) ∧
  (∀ P, RestrictedNorm P → BasicNorm P) ∧
  (BasicNorm solid ∧ ¬RestrictedNorm solid)

theorem prove_claim_37 : claim_37 := by
  refine ⟨prove_claim_5,⟨prove_claim_7,?_⟩,fun _ h => h.toBasicNorm,prove_claim_15⟩
  intro h
  obtain ⟨u,v,w,p,q,r,k⟩ := prove_claim_11
  exact k (h.distJoin u v w p q r)

def claim_38 : Prop := ∀ f g, good f → good g →
  eta f g ≤ xi f g ∧ MonotoneOn (hollow f g) (Iio (eta f g))

theorem prove_claim_38 : claim_38 := by
  intro f g p q
  refine ⟨cuts_ordered p q,?_⟩
  by_cases a : f = oneF
  · subst f
    rw [hollow,one_alt]
    intro x _ y hy h
    have v : y < back g := (show y < eta oneF g from hy).trans_le
      (inf_le_right.trans q.1.ordered)
    rw [q.2.eq x,q.2.eq y,before_back v,inf_top_eq]
    exact inf_le_left.trans (leftE_mono _ h)
  by_cases b : g = oneF
  · subst g
    rw [hollow,alt_one]
    intro x _ y hy h
    have v : y < back f := (show y < eta f oneF from hy).trans_le
      (inf_le_left.trans p.1.ordered)
    rw [p.2.eq x,p.2.eq y,before_back v,inf_top_eq]
    exact inf_le_left.trans (leftE_mono _ h)
  intro x hx y hy h
  rw [hollow_body p q a b,hollowBody,ite_eq_left (show x < eta f g from hx),
    hollowBody,ite_eq_left (show y < eta f g from hy)]
  exact sup_le_sup (leftE_mono _ h) (leftE_mono _ h)

theorem pairRightAt (p : good f) (q : good g) (a : f ≠ oneF) (b : g ≠ oneF)
    (m : x ≤ xi f g) : rightE (hollow f g) x = rightE f x ⊓ rightE g x := by
  unfold xi at m
  rw [hollow,alt_apply _ a b,(trim_profile _ (p.meet q).1).2.2,capsR,
    back_meet,ite_eq_left m,right_meet]
  rfl

def claim_39 : Prop := ∀ f g h, good f → good g → good h →
  f ≠ oneF → g ≠ oneF → h ≠ oneF →
  let t := xi f g ⊓ xi f h
  rightE (hollow f g) t ⊓ rightE (hollow f h) t = rightE f t ⊓ rightE g t ⊓ rightE h t

theorem prove_claim_39 : claim_39 := by
  intro f g h p q r a b c t
  rw [pairRightAt p q a b (show t ≤ xi f g from inf_le_left),
    pairRightAt p r a c (show t ≤ xi f h from inf_le_right)]
  rw [← inf_assoc,inf_right_comm (rightE f t) (rightE g t) (rightE f t),inf_idem]

def claim_40 : Prop := ∀ g h, good g → good h →
  front (meetF g h) = front g ⊓ front h

theorem prove_claim_40 : claim_40 := fun _ _ p q => front_meet p.1 q.1

def claim_41 : Prop := ∀ g h, good g → good h →
  back (meetF g h) = back g ⊓ back h

theorem prove_claim_41 : claim_41 := fun g h _ _ => back_meet g h

def claim_42 : Prop := ∀ D S, ValueNorm D → O5 (conv D S) →
  ∀ b : Pt, ⊥ < b → b < ⊤ → Continuous (fun x => D x b)

theorem prove_claim_42 : claim_42 :=
  fun _ _ p u b _ _ => (get_cont p u).fixR b

def claim_43 : Prop := ∀ D S, ValueNorm D → O6 (conv D S) → S ⊥ ⊥ = ⊥

theorem prove_claim_43 : claim_43 := fun _ _ p h => (get_zero3 p h).1

def claim_44 : Prop := ∀ D S, ValueNorm D → O6 (conv D S) → S ⊥ ⊤ = ⊥

theorem prove_claim_44 : claim_44 := fun _ _ p h => (get_zero3 p h).2.1

def claim_45 : Prop := ∀ D S, ValueNorm D → O6 (conv D S) → S ⊤ ⊥ = ⊥

theorem prove_claim_45 : claim_45 := fun _ _ p h => (get_zero3 p h).2.2

def claim_46 : Prop := ∀ D S, ValueNorm D → O6 (conv D S) → S ⊤ ⊤ = ⊤

theorem prove_claim_46 : claim_46 := fun _ _ p h => get_one_one (get_zero3 p h) h

def claim_47 : Prop :=
  good exF ∧ good exG ∧ good exH ∧
    (∀ x, leftE exF x = if x < quarter3 then ⊥ else ⊤) ∧
    (∀ x, rightE exF x = if x ≤ quarter3 then ⊤ else ⊥) ∧
    leftE exH = exH ∧ rightE exH = (fun _ => ⊤) ∧
    leftE exG = profileL ∧ rightE exG = profileR

theorem prove_claim_47 : claim_47 := by
  refine ⟨atom_good _,profileG.1,profileH.1,?_,right_band le_rfl,profileH.2.1,
    profileH.2.2,profileG.2⟩
  intro x
  rw [exF,atom,left_band le_rfl]
  by_cases u : x < quarter3
  · rw [ite_eq_right u.not_ge,ite_eq_left u]
  rw [ite_eq_left (le_of_not_gt u),ite_eq_right u]

noncomputable def pointPeak (x : Pt) : ℝ := ((exG ⊔ exH) x : ℝ)

def claim_48 : Prop := ∀ x : Pt,
  (x ≤ half → pointPeak x = x) ∧
  (half ≤ x → x ≤ twoThird → pointPeak x = 2 * (1 - (x : ℝ))) ∧
  (twoThird < x → pointPeak x = x)

theorem refute_claim_48 : ¬claim_48 := by
  intro h
  have l : half ≤ twoThird := by change (1/2 : ℝ) ≤ 2/3; norm_num
  have t := (h half).1 le_rfl
  have k := (h half).2.1 le_rfl l
  have e := t.symm.trans k
  change (1/2 : ℝ) = 2 * (1 - 1/2) at e
  norm_num at e

theorem exPointwise : ∀ x : Pt,
  (x ≤ half → pointPeak x = x) ∧
  (half < x → x ≤ twoThird → pointPeak x = 2 * (1 - (x : ℝ))) ∧
  (twoThird < x → pointPeak x = x) := by
  intro x
  have l : half < twoThird := by change (1/2 : ℝ) < 2/3; norm_num
  refine ⟨fun h => ?_,fun h k => ?_,fun k => ?_⟩
  · rw [pointPeak,Pi.sup_apply,exG_at h,bot_sup_eq]; rfl
  · have j : exH x ≤ exG x := by
      change (x : ℝ) ≤ (exG x : ℝ)
      rw [exG_tail h]
      change (x : ℝ) ≤ 2/3 at k
      linarith
    rw [pointPeak,Pi.sup_apply,sup_eq_left.mpr j,exG_tail h]
  have j : exG x ≤ exH x := by
    change (exG x : ℝ) ≤ (x : ℝ)
    rw [exG_tail (l.trans k)]
    change (2/3 : ℝ) < (x : ℝ) at k
    linarith
  rw [pointPeak,Pi.sup_apply,sup_eq_right.mpr j]
  rfl

def claim_50 : Prop := hollow exF exG = atom half ∧ hollow exF exH = snap quarter3 exH ∧
  joinF (hollow exF exG) (hollow exF exH) half = half

theorem prove_claim_50 : claim_50 := ⟨exFG,exFH,distinct_sides.2⟩

def claim_51 : Prop := exJ = (exG ⊔ exH) ⊓ (leftE exG ⊓ leftE exH) ∧
  exJ = jump ∧ leftE exJ = jump ∧ rightE exJ = (fun _ => ⊤)

theorem prove_claim_51 : claim_51 :=
  ⟨(prove_claim_4 _ _).1,profileJ.2.2.2,profileJ.2.1,profileJ.2.2.1⟩

def claim_52 : Prop := hollow exF exJ = snap quarter3 jump ∧ hollow exF exJ half = ⊥ ∧
  hollow exF exJ ≠ joinF (hollow exF exG) (hollow exF exH)

theorem prove_claim_52 : claim_52 :=
  ⟨exFJ,distinct_sides.1,fun e =>
    half_pos.ne (distinct_sides.1.symm.trans ((congrFun e half).trans distinct_sides.2))⟩

def claim_53 : Prop := ∀ a b : Pt, ⊥ < a → a < ⊤ → ⊥ < b → b < ⊤ →
  solid (atom a) (atom b) = band ⊥ (a ⊓ b) ∧ ∀ c, solid (atom a) (atom b) ≠ atom c

theorem prove_claim_53 : claim_53 := by
  intro a b i j k l
  rw [solid_atoms j l]
  exact ⟨rfl,band_ne_single (lt_min i k)⟩

theorem RestrictedNorm.transport (u : RestrictedNorm P)
    (k : ∀ f g, good f → good g → P f g = Q f g) : RestrictedNorm Q := by
  have c (f g : Fz) (p : good f) (q : good g) : good (Q f g) :=
    (k _ _ p q) ▸ u.closed f g p q
  refine ⟨⟨⟨c,?_,?_,?_⟩,?_⟩,⟨?_,?_,?_⟩⟩
  · intro f g p q
    rw [← k _ _ p q,← k _ _ q p,u.comm f g p q]
  · intro f g h p q r
    rw [← k _ _ (c _ _ p q) r,← k _ _ p (c _ _ q r),← k _ _ p q,
      ← k _ _ q r,u.assoc f g h p q r]
  · intro f p
    rw [← k _ _ p one_good,u.unit f p]
  · intro f g h p q r hfg
    rw [← k _ _ p r,← k _ _ q r]
    exact u.inc _ _ _ p q r hfg
  · intro a b i
    rw [← k _ _ full_good (band_good i),u.full _ _ i]
  · intro a b
    rw [← k _ _ (atom_good a) (atom_good b)]
    exact u.atoms a b
  intro a b c d i j
  rw [← k _ _ (band_good i) (band_good j)]
  exact u.segments _ _ _ _ i j

def claim_54 : Prop := ¬∃ D S, ValueNorm D ∧
  ∀ f g, good f → good g → hollow f g = conv D S f g

theorem prove_claim_54 : claim_54 := by
  rintro ⟨D,S,p,v⟩
  have n := (show RestrictedNorm hollow from prove_claim_7).transport v
  have w := recover_values p n
  have e : ∀ a b, D a b = a ⊓ b := by
    intro a b
    apply atomInj
    have m := ((prove_claim_20 D S p).2.mp ((prove_claim_20 D S p).1.mp n.atoms)) a b
    rw [← m,← v _ _ (atom_good _) (atom_good _)]
    exact hollow_band le_rfl le_rfl
  have k : conv D S exF exG half ≤ ⊥ := by
    apply conv_le
    intro y z t
    rw [e] at t
    rcases eq_or_ne y quarter3 with i|i
    · subst y
      have j : z = half := by
        rcases le_total quarter3 z with l|l
        · rw [inf_eq_left.mpr l] at t
          exact False.elim (mid_lt_q.ne' t)
        exact (inf_eq_right.mpr l).symm.trans t
      rw [j,exG_at le_rfl,w.zero]
    exact (w.le_l _ _).trans (atomMiss i).le
  rw [← v _ _ (show good exF from atom_good _) profileG.1,exFG,atomAt] at k
  exact bot_lt_top.not_ge k

def claim_55 : Prop :=
  (∃ P, RestrictedNorm P ∧ ¬∃ D S, ValueNorm D ∧
    ∀ f g, good f → good g → P f g = conv D S f g) ∧
  (∃ Q, RestrictedConorm Q ∧ ¬∃ D S, ValueConorm D ∧
    ∀ f g, good f → good g → Q f g = conv D S f g)

theorem prove_claim_55 : claim_55 := by
  have n : RestrictedNorm hollow := prove_claim_7
  refine ⟨⟨hollow,n,prove_claim_54⟩,dualF hollow,n.flip,?_⟩
  rintro ⟨D,S,p,v⟩
  apply prove_claim_54
  refine ⟨reverseOp D,S,p.flip,?_⟩
  intro f g u w
  have e := congrArg mirror (v _ _ u.mirrorGood w.mirrorGood)
  change dualF (dualF hollow) f g = dualF (conv D S) f g at e
  rw [dual_dual,dual_conv] at e
  exact e

def claim_56 : Prop := ∀ f g h, good f → good g → good h →
  f ≠ oneF → g ≠ oneF → h ≠ oneF →
  eta f (meetF g h) = eta f g ⊓ eta f h ∧ xi f (meetF g h) = xi f g ⊓ xi f h ∧
    (∀ t, leftE (meetF (hollow f g) (hollow f h)) t =
      if t < eta f g ⊓ eta f h then leftE f t ⊔ (leftE g t ⊔ leftE h t) else ⊤) ∧
    (∀ t, rightE (meetF (hollow f g) (hollow f h)) t =
      if t < xi f g ⊓ xi f h then ⊤ else if t = xi f g ⊓ xi f h
      then rightE f t ⊓ (rightE g t ⊓ rightE h t) else ⊥) ∧
    leftE (hollow f (meetF g h)) = leftE (meetF (hollow f g) (hollow f h)) ∧
    rightE (hollow f (meetF g h)) = rightE (meetF (hollow f g) (hollow f h))

theorem repeat_inf (x y z : Pt) : x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ (x ⊓ z) := by
  rw [← inf_assoc,← inf_assoc,inf_right_comm x y x,inf_idem]

theorem prove_claim_56 : claim_56 := by
  intro f g h p q r a b _
  have l : eta f (meetF g h) = eta f g ⊓ eta f h := by
    simp only [eta,front_meet q.1 r.1]
    exact repeat_inf _ _ _
  have m : xi f (meetF g h) = xi f g ⊓ xi f h := by
    simp only [xi,back_meet]
    exact repeat_inf _ _ _
  have n := prove_claim_10 f g h p q r
  have v := prove_claim_8 f _ p (q.meet r) a (before_not_one (meet_le q r) b)
  refine ⟨l,m,?_,?_,congrArg leftE n,congrArg rightE n⟩
  · intro t
    rw [← n,v.1,leftFormula,l,left_meet q.1 r.1,Pi.sup_apply]
  intro t
  rw [← n,v.2,rightFormula,m,right_meet]
  by_cases e : t = xi f g ⊓ xi f h
  · subst t
    rfl
  rw [ite_eq_right e,ite_eq_right e]

def claim_57 : Prop := ∀ f g h, good f → good g → good h →
  (f = oneF → hollow f (meetF g h) = meetF g h ∧
    meetF (hollow f g) (hollow f h) = meetF g h) ∧
  (g = oneF → hollow f (meetF g h) = hollow f h ∧
    meetF (hollow f g) (hollow f h) = hollow f h ∧ before (hollow f h) f) ∧
  (h = oneF → hollow f (meetF g h) = hollow f g ∧
    meetF (hollow f g) (hollow f h) = hollow f g ∧ before (hollow f g) f)

theorem prove_claim_57 : claim_57 := by
  intro f g h p q r
  rw [← prove_claim_10 _ _ _ p q r]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp only [hollow,one_alt,and_self]
  · rintro rfl
    rw [meet_symm oneF,meet_one]
    exact ⟨rfl,rfl,alt_bound false p r⟩
  rintro rfl
  rw [meet_one]
  exact ⟨rfl,rfl,alt_bound false p q⟩

def claim_49 : Prop := ∀ D S, ValueNorm D → zero3 S → O6 (conv D S) →
  ∀ a b y z, (S (atom a y) (atom b z) = ⊥ ∨ S (atom a y) (atom b z) = S ⊤ ⊤) ∧
    (S (atom a y) (atom b z) = S ⊤ ⊤ ↔ y = a ∧ z = b) ∧
    ∀ x, conv D S (atom a) (atom b) x = if x = D a b then S ⊤ ⊤ else ⊥

theorem prove_claim_49 : claim_49 := by
  intro D S _ h k a b y z
  refine ⟨?_,?_,point_product h D a b⟩
  · rw [point_table h]
    split
    · exact Or.inr rfl
    exact Or.inl rfl
  rw [point_table h,get_one_one h k]
  by_cases v : y = a ∧ z = b <;> simp [v]

def claim_58 : Prop := ∀ D S, ValueNorm D → O5 (conv D S) →
  (∀ z, half < z → conv D S fullF (band ⊥ half) z = ⊥ ∧
    S (fullF ⊤) (band ⊥ half z) ≤ conv D S fullF (band ⊥ half) z ∧
    S (fullF ⊤) (band ⊥ half z) = S ⊤ ⊥) ∧
  conv D S fullF (band ⊥ half) ⊥ = ⊤ ∧
  conv D S fullF (band ⊥ half) ⊥ ∈ ({S ⊤ ⊥, S ⊤ ⊤} : Set Pt) ∧ edge2 S

theorem prove_claim_58 : claim_58 := by
  intro D S p h
  have c := edge_necessary p h
  have u : conv D S fullF (band ⊥ half) ⊥ = ⊤ := by
    rw [h _ _ bot_le,band_at le_rfl bot_le]
  refine ⟨?_,u,?_,c⟩
  · intro z hz
    have m : band ⊥ half z = ⊥ := band_miss (fun t => hz.not_ge t.2)
    refine ⟨?_,le_conv (p.leftUnit z),?_⟩
    · rw [h _ _ bot_le,m]
    rw [full_at,m]
  simp [u,c.2]

def claim_59 : Prop := ∀ D S, ValueNorm D → O5 (conv D S) → ∀ b,
  (∀ y, conv D S fullF (band b b) (D y b) = ⊤) ∧
  (∀ x, x ∉ Set.range (fun y => D y b) →
    (∀ y z, D y z = x → z ≠ b) ∧ conv D S fullF (band b b) x = ⊥) ∧
  Set.range (fun y => D y b) = Icc ⊥ b ∧
  conv D S fullF (band b b) = fun x => if x ∈ Set.range (fun y => D y b) then ⊤ else ⊥

theorem normRange (p : ValueNorm D) (k : noGaps D) (b : Pt) :
    Set.range (fun y => D y b) = Icc ⊥ b := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨bot_le,p.le_r y b⟩
  intro w
  obtain ⟨y,v⟩ := k b x w.2
  exact ⟨y,(p.comm _ _).trans v⟩

theorem prove_claim_59 : claim_59 := by
  intro D S p k b
  have m := normRange p (O5_gaps p k) b
  refine ⟨?_,?_,m,?_⟩
  · intro y
    rw [k b b le_rfl,band_at bot_le (p.le_r _ _)]
  · intro x u
    constructor
    · rintro y z v rfl
      exact u ⟨y,v⟩
    rw [m] at u
    rw [k b b le_rfl,band_miss (fun t => u t)]
  funext x
  rw [k b b le_rfl,m,band]
  simp only [mem_Icc]

def claim_60 : Prop := ∀ D S, ValueNorm D → cOp D → edge2 S → ∀ a b, a ≤ b →
  Set.range (fun y => D y b) = Icc ⊥ b ∧
  Set.range (fun y => D y b) ⊆ rectImage D ⊥ ⊤ a b ∧
  rectImage D ⊥ ⊤ a b ⊆ Icc (D ⊥ a) (D ⊤ b) ∧
  Icc (D ⊥ a) (D ⊤ b) = Icc ⊥ b ∧
  conv D S fullF (band a b) = (fun x => if x ∈ rectImage D ⊥ ⊤ a b then ⊤ else ⊥) ∧
  conv D S fullF (band a b) = band ⊥ b

theorem prove_claim_60 : claim_60 := by
  intro D S p t h a b i
  have e := edge_sufficient p h (gap_of_continuity p t) a b i
  have m := normRange p (gap_of_continuity p t) b
  have q := rect_eq (D := D) (fun u v => p.both u v) t (show (⊥ : Pt) ≤ ⊤ from bot_le) i
  have l : Icc (D ⊥ a) (D ⊤ b) = Icc ⊥ b := by rw [p.leftUnit,p.comm,p.zero]
  refine ⟨m,?_,q.le,l,?_,e⟩
  · rw [m,q,l]
  funext x
  rw [e,q,l,band]
  simp only [mem_Icc]

def claim_61 : Prop := ∀ D S, ValueNorm D → O5 (conv D S) → O6 (conv D S) →
  ∀ a b c d, a ≤ b → c ≤ d →
    IsCompact (Icc a b ×ˢ Icc c d) ∧ IsConnected (Icc a b ×ˢ Icc c d) ∧
    IsCompact (rectImage D a b c d) ∧ IsConnected (rectImage D a b c d) ∧
    rectImage D a b c d = Icc (D a c) (D b d) ∧
    conv D S (band a b) (band c d) = (fun x => if x ∈ rectImage D a b c d then ⊤ else ⊥) ∧
    conv D S (band a b) (band c d) = band (D a c) (D b d)

theorem prove_claim_61 : claim_61 := by
  intro D S p k h a b c d i j
  have m : incBoth D := fun x y => p.both x y
  have t := get_cont p k
  have u := (prove_claim_20 _ _ p).1.mp h
  have w := rect_eq m t i j
  refine ⟨isCompact_Icc.prod isCompact_Icc,(isConnected_Icc i).prod (isConnected_Icc j),
    ?_,?_,w,funext (band_image u _ _ _ _ _),band_product m t u i j⟩
  · rw [w]; exact isCompact_Icc
  rw [w]
  exact isConnected_Icc (p.both i j)

def claim_62 : Prop :=
  (∀ D S, ValueNorm D → cOp D → ValueNorm S → cOp S → RestrictedNorm (conv D S)) ∧
  (∀ D S, ValueConorm D → cOp D → ValueNorm S → cOp S → RestrictedConorm (conv D S))

theorem prove_claim_62 : claim_62 := by
  refine ⟨fun _ _ p t q v => norm_conv p t q v,?_⟩
  intro D S p t q v
  have w := (norm_conv p.flip t.flip q v).flip
  rw [dual_conv,reverse_reverse] at w
  exact w

def claim_63 : Prop :=
  (∀ D, ValueNorm D → (horiz D ↔ cOp D)) ∧
  (∀ D, ValueNorm D → (vert D ↔ cOp D))

theorem prove_claim_63 : claim_63 := by
  refine ⟨fun _ p => comm_sections (fun u v => p.both u v) p.comm,?_⟩
  intro D p
  refine ⟨fun h => (prove_claim_16 D (fun u v => p.both u v)).mpr ⟨h,?_⟩,
    fun e => e.fixL⟩
  intro a
  rw [show (fun x => D x a) = (fun x => D a x) by funext x; exact p.comm _ _]
  exact h a

def claim_64 : Prop :=
  (∀ x y z : Pt, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) ∧
    x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)) ∧
  (∀ x : Pt, x ⊓ ⊤ = x ∧ x ⊔ ⊥ = x ∧ rev (rev x) = x) ∧
  (∀ x y, rev (x ⊓ y) = rev x ⊔ rev y ∧ rev (x ⊔ y) = rev x ⊓ rev y ∧
    x ⊓ rev x ≤ y ⊔ rev y)

theorem prove_claim_64 : claim_64 := by
  refine ⟨fun _ _ _ => ⟨inf_sup_left _ _ _,sup_inf_left _ _ _⟩,
    fun _ => ⟨inf_top_eq _,sup_bot_eq _,rev_rev _⟩,fun x y => ⟨rev_inf _ _,rev_sup _ _,?_⟩⟩
  rcases le_total x y with h|h
  · exact inf_le_left.trans (h.trans le_sup_left)
  exact inf_le_right.trans ((rev_le.mpr h).trans le_sup_right)

structure FuzzyDM (A : Fz → Prop) : Prop where
  constants : A zeroF ∧ A oneF
  invariant : ∀ f, A f → A (mirror f)
  closed : ∀ f g, A f → A g → A (meetF f g) ∧ A (joinF f g)
  bounds : ∀ f, A f → meetF f oneF = f ∧ joinF f zeroF = f
  involution : ∀ f, A f → mirror (mirror f) = f
  reversal : ∀ f g, A f → A g → mirror (meetF f g) = joinF (mirror f) (mirror g) ∧
    mirror (joinF f g) = meetF (mirror f) (mirror g)
  comm : ∀ f g, A f → A g → meetF f g = meetF g f ∧ joinF f g = joinF g f
  assoc : ∀ f g h, A f → A g → A h →
    meetF (meetF f g) h = meetF f (meetF g h) ∧ joinF (joinF f g) h = joinF f (joinF g h)
  absorb : ∀ f g, A f → A g → meetF f (joinF f g) = f ∧ joinF f (meetF f g) = f
  dist : ∀ f g h, A f → A g → A h →
    meetF f (joinF g h) = joinF (meetF f g) (meetF f h) ∧
    joinF f (meetF g h) = meetF (joinF f g) (joinF f h)

theorem joint_zero (f : Fz) : joinF f zeroF = f := by
  apply (Function.LeftInverse.injective (f:=mirror) (g:=mirror) mirror_mirror)
  rw [mirror_join,mirror_zero,meet_one]

theorem absorption_good (p : good f) (q : good g) :
    meetF f (joinF f g) = f ∧ joinF f (meetF f g) = f := by
  constructor
  · apply (before_good p (p.join q)).mpr
    rw [left_join,right_join p.1 q.1]
    exact ⟨inf_le_left,le_sup_left⟩
  rw [join_symm]
  apply (prior_good (p.meet q) p).mpr
  exact (before_good (p.meet q) p).mp (meet_le p q)

theorem dist_good (p : good f) (q : good g) (r : good h) :
    meetF f (joinF g h) = joinF (meetF f g) (meetF f h) ∧
    joinF f (meetF g h) = meetF (joinF f g) (joinF f h) := by
  have d : LatticeNorm meetF := prove_claim_36
  refine ⟨d.distJoin _ _ _ p q r,?_⟩
  apply (Function.LeftInverse.injective (f:=mirror) (g:=mirror) mirror_mirror)
  simp only [mirror_join,mirror_meet]
  exact d.distJoin _ _ _ p.mirrorGood q.mirrorGood r.mirrorGood

theorem subalgebra_DM {R : Fz → Prop} (c : R zeroF ∧ R oneF)
    (u : ∀ f, R f → good f) (n : ∀ f, R f → R (mirror f))
    (m : ∀ f g, R f → R g → R (meetF f g) ∧ R (joinF f g)) : FuzzyDM R :=
  ⟨c,n,m,fun f _ => ⟨meet_one f,joint_zero f⟩,fun f _ => mirror_mirror f,
    fun f g _ _ => ⟨mirror_meet f g,mirror_join f g⟩,
    fun f g _ _ => ⟨meet_symm f g,join_symm f g⟩,
    fun f g h _ _ _ => ⟨meet_assoc f g h,join_assoc f g h⟩,
    fun _ _ p q => absorption_good (u _ p) (u _ q),
    fun _ _ _ p q r => dist_good (u _ p) (u _ q) (u _ r)⟩

def claim_65 : Prop := FuzzyDM good

theorem prove_claim_65 : claim_65 :=
  subalgebra_DM ⟨zero_good,one_good⟩ (fun _ p => p) (fun _ p => p.mirrorGood)
    (fun _ _ p q => ⟨p.meet q,p.join q⟩)

def intervalValues (f : Fz) := ∃ a b, a ≤ b ∧ f = band a b

def claim_66 : Prop := FuzzyDM intervalValues

theorem prove_claim_66 : claim_66 := by
  apply subalgebra_DM ⟨⟨⊥,⊥,le_rfl,rfl⟩,⟨⊤,⊤,le_rfl,rfl⟩⟩
  · rintro _ ⟨a,b,i,rfl⟩
    exact band_good i
  · rintro _ ⟨a,b,i,rfl⟩
    exact ⟨_,_,rev_le.mpr i,mirror_band _ _⟩
  rintro _ _ ⟨a,b,i,rfl⟩ ⟨c,d,j,rfl⟩
  exact ⟨⟨_,_,inf_le_inf i j,meet_band i j⟩,⟨_,_,sup_le_sup i j,join_band i j⟩⟩

noncomputable def triRaw (a b c t : Pt) : ℝ :=
  if t < b then (if a < t then ((t : ℝ)-a)/((b : ℝ)-a) else 0)
  else if b < t then (if t < c then ((c : ℝ)-t)/((c : ℝ)-b) else 0)
  else 1

theorem tri_ratio {u v w : ℝ} (i : u < v) (j : v < w) :
    0 ≤ (v-u)/(w-u) ∧ (v-u)/(w-u) < 1 := by
  have a := sub_pos.mpr (i.trans j)
  exact ⟨div_nonneg (sub_nonneg.mpr i.le) a.le,(div_lt_one a).mpr (by linarith)⟩

theorem tri_lt (a b c : Pt) (h : x ≠ b) :
    0 ≤ triRaw a b c x ∧ triRaw a b c x < 1 := by
  rcases h.lt_or_gt with k|k
  · rw [triRaw,ite_eq_left k]
    split
    · next i => exact tri_ratio (show (a : ℝ) < x from i) k
    exact ⟨le_rfl,zero_lt_one⟩
  rw [triRaw,ite_eq_right k.not_gt,ite_eq_left k]
  split
  · next i =>
      have u : (b : ℝ) < x := k
      have v : (x : ℝ) < c := i
      exact ⟨div_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr (u.trans v).le),
        (div_lt_one (sub_pos.mpr (u.trans v))).mpr (by linarith)⟩
  exact ⟨le_rfl,zero_lt_one⟩

noncomputable def linearTri (a b c : Pt) : Fz := fun x => ⟨triRaw a b c x,by
  rcases eq_or_ne x b with i|i
  · simp [triRaw,i]
  have h := tri_lt a b c i
  exact ⟨h.1,h.2.le⟩⟩

def triangleValues (f : Fz) := ∃ a b c : Pt, a ≤ b ∧ b ≤ c ∧ f = linearTri a b c

theorem tri_at (a b c : Pt) : linearTri a b c b = ⊤ := by
  apply Subtype.ext
  change triRaw a b c b = 1
  simp [triRaw]

theorem tri_only (m : linearTri a b c x = ⊤) : x = b := by
  by_contra i
  exact (tri_lt a b c i).2.ne (congrArg Subtype.val m)

noncomputable def quarter1 : Pt := ⟨1/4,by constructor <;> norm_num⟩
noncomputable def eighth1 : Pt := ⟨1/8,by constructor <;> norm_num⟩
noncomputable def triA := linearTri ⊥ quarter3 ⊤
noncomputable def triB := linearTri quarter1 half quarter3

theorem q1_lt : quarter1 < half := by change (1/4 : ℝ) < 1/2; norm_num

theorem tri_left (i : 0 < (x : ℝ)) (j : x ≤ quarter1) :
    (meetF triA triB x : ℝ) = (x : ℝ)/(3/4) := by
  have t : rightE triB x = ⊤ :=
    top_unique ((tri_at _ _ _).ge.trans (le_rightE _ (j.trans q1_lt.le)))
  have z : triB x = ⊥ := by
    apply Subtype.ext
    change triRaw quarter1 half quarter3 x = 0
    rw [triRaw,ite_eq_left (j.trans_lt q1_lt),ite_eq_right j.not_gt]
  rw [meetF_at,z,t,inf_bot_eq,inf_top_eq,bot_sup_eq]
  change triRaw ⊥ quarter3 ⊤ x = _
  rw [triRaw,ite_eq_left ((j.trans_lt q1_lt).trans mid_lt_q),ite_eq_left (show ⊥ < x from i)]
  change ((x : ℝ)-0)/(3/4-0) = _
  simp

theorem triangle_failure : ¬triangleValues (meetF triA triB) := by
  rintro ⟨a,b,c,_,_,e⟩
  have hit : meetF triA triB half = ⊤ := by
    apply top_unique
    have w := le_conv (D := (· ⊓ ·)) (S := (· ⊓ ·)) (f := triA) (g := triB)
      (inf_eq_right.mpr mid_lt_q.le)
    rw [triA,triB,tri_at,tri_at,inf_idem] at w
    exact w
  rw [e] at hit
  have r := tri_only hit
  subst b
  have v : eighth1 < quarter1 := by change (1/8 : ℝ) < 1/4; norm_num
  have m := tri_left (x := eighth1) (by change (0 : ℝ) < 1/8; norm_num) v.le
  have n := tri_left (x := quarter1) (by change (0 : ℝ) < 1/4; norm_num) le_rfl
  rw [e] at m n
  change triRaw a half c eighth1 = (1/8)/(3/4) at m
  change triRaw a half c quarter1 = (1/4)/(3/4) at n
  rw [triRaw,ite_eq_left (v.trans q1_lt)] at m
  by_cases h : a < eighth1
  · rw [triRaw,ite_eq_left q1_lt,ite_eq_left (h.trans v)] at n
    change ((1/4 : ℝ) - (a : ℝ))/(1/2 - (a : ℝ)) = _ at n
    change (a : ℝ) < 1/8 at h
    have k := (div_eq_iff (show (1/2 : ℝ) - a.val ≠ 0 by linarith)).mp n
    linarith
  rw [ite_eq_right h] at m
  norm_num at m

def claim_67 : Prop := FuzzyDM triangleValues

theorem refute_claim_67 : ¬claim_67 := by
  intro h
  exact triangle_failure (h.closed triA triB
    ⟨_,_,_,bot_le,le_top,rfl⟩ ⟨_,_,_,q1_lt.le,mid_lt_q.le,rfl⟩).1

def claim_68 : Prop := ∀ S : BOp Pt, zero3 S →
    ∀ a b y z, S (atom a y) (atom b z) = S ⊤ ⊤ ↔ y = a ∧ z = b

theorem refute_claim_68 : ¬claim_68 := by
  intro h
  have v := (h (fun _ _ => ⊥) ⟨rfl,rfl,rfl⟩ ⊥ ⊥ ⊤ ⊥).mp rfl
  exact top_ne_bot v.1

def claim_69 : Prop := ∀ P, LatticeNorm P → ∀ f g h, good f → good g → good h →
    before f g →
    meetF (P f h) (P g h) = P (meetF f g) h ∧ P (meetF f g) h = P f h ∧
    before (P f h) (P g h)

theorem prove_claim_69 : claim_69 := by
  intro P u f g h p q r i
  have v := u.isTr.inc _ _ _ p q r i
  rw [show meetF f g = f from i]
  exact ⟨v,rfl,v⟩

def claim_70 : Prop :=
  (∀ f g, good f → good g →
    (f = oneF → hollow f g = g ∧ hollow g f = g ∧ solid f g = g ∧ solid g f = g) ∧
    (f ≠ oneF → g ≠ oneF → hollow f g = hollowBody f g ∧ solid f g = rightFormula f g)) ∧
  (∀ f g, good f → good g → before (hollow f g) f ∧ before (hollow f g) g)

theorem prove_claim_70 : claim_70 := by
  constructor
  · intro f g p q
    refine ⟨?_,fun a b => ⟨hollow_body p q a b,solid_body p q a b⟩⟩
    rintro rfl
    exact ⟨one_alt _ _,alt_one _ _,one_alt _ _,alt_one _ _⟩
  intro f g p q
  refine ⟨alt_bound false p q,?_⟩
  rw [hollow,alt_comm]
  exact alt_bound false q p

def claim_71 : Prop := ∀ g h, good g → good h →
  {x | leftE (meetF g h) x = ⊤} =
    {x | leftE g x = ⊤} ∪ {x | leftE h x = ⊤} ∧
  {x | rightE (meetF g h) x = ⊤} =
    {x | rightE g x = ⊤} ∩ {x | rightE h x = ⊤} ∧
  Iio (back g ⊓ back h) ⊆ {x | rightE (meetF g h) x = ⊤}

theorem prove_claim_71 : claim_71 := by
  intro g h p q
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [mem_ofPred_eq,mem_union,left_meet p.1 q.1,Pi.sup_apply,sup_hit]
  · ext x
    simp only [mem_ofPred_eq,mem_inter_iff,right_meet,Pi.inf_apply,inf_hit]
  intro x m
  apply before_back
  rw [back_meet]
  exact m

def claim_72 : Prop := ∀ f g h, good f → good g → good h →
  f ≠ oneF → g ≠ oneF → h ≠ oneF → xi f g < xi f h →
  (∃ t, xi f g < t ∧ t ≤ back h ∧ rightE h t = ⊤) ∧
    rightE h (xi f g) = ⊤ ∧ rightE (hollow f h) (xi f g) = ⊤ ∧
    rightE (hollow f g) (xi f g) = rightE f (xi f g) ⊓ rightE g (xi f g)

theorem prove_claim_72 : claim_72 := by
  intro f g h p q r i j k m
  have l := m.trans_le (show xi f h ≤ back h from inf_le_right)
  obtain ⟨t,v,w⟩ := exists_between l
  refine ⟨⟨t,v,w.le,before_back w⟩,before_back l,?_,pairRightAt p q i j le_rfl⟩
  rw [(prove_claim_8 _ _ p r i k).2,rightFormula,ite_eq_left m]

end Audit.A5208
