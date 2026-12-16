import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5039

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
noncomputable def leftW (f : Fz) (t : Pt) : Pt :=
  if t = ⊥ then f ⊥ else ⨆ x, ⨆ _ : x < t, f x
noncomputable def rightW (f : Fz) (t : Pt) : Pt :=
  if t = ⊤ then f ⊤ else ⨆ x, ⨆ _ : t < x, f x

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

def claim_1 : Prop :=
  ∀ f g : Fz,
    f ≤ leftE f ⊓ rightE f ∧
    (leftE (leftE f) = leftE f ∧ rightE (rightE f) = rightE f) ∧
    (rightE (leftE f) = fun _ => peak f) ∧ (leftE (rightE f) = fun _ => peak f) ∧
    (before f g ↔ rightE f ⊓ g ≤ f ∧ f ≤ rightE g) ∧
    (prior f g ↔ f ⊓ leftE g ≤ g ∧ g ≤ leftE f) ∧
    (fConvex f ↔ f = leftE f ⊓ rightE f)

theorem prove_claim_1 : claim_1 := by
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

def claim_2 : Prop :=
  ∀ f g : Fz, good f → good g →
    leftE (meetF f g) = leftE f ⊔ leftE g ∧ rightE (meetF f g) = rightE f ⊓ rightE g ∧
    leftE (joinF f g) = leftE f ⊓ leftE g ∧ rightE (joinF f g) = rightE f ⊔ rightE g

theorem prove_claim_2 : claim_2 :=
  fun f g p q => ⟨left_meet p.1 q.1,right_meet f g,left_join f g,right_join p.1 q.1⟩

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

def claim_3 : Prop :=
  ∀ f g : Fz, good f → good g → (before f g ↔ leftE g ≤ leftE f ∧ rightE f ≤ rightE g)

theorem prove_claim_3 : claim_3 := fun _ _ p q => before_good p q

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

theorem leftW_sup (f : Fz) (l : ⊥ < x) :
    leftW f x = ⨆ t, ⨆ _ : t < x, leftE f t := by
  refine le_antisymm (leftW_le l fun t h => ?_) (iSup_le fun t => iSup_le fun b => ?_)
  · exact le_iSup_of_le t (le_iSup_of_le h (le_leftE f le_rfl))
  exact leftE_le (fun _ a => le_leftW _ (a.trans_lt b))

theorem leftW_tendsto (f : Fz) (l : ⊥ < x) : Tendsto (leftE f) (𝓝[<] x) (𝓝 (leftW f x)) := by
  rw [leftW_sup f l]
  apply tendsto_order.mpr
  constructor
  · intro a u
    obtain ⟨t,m⟩ := lt_iSup_iff.mp u
    obtain ⟨v,k⟩ := lt_iSup_iff.mp m
    have b : Ioi t ∈ 𝓝[<] x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds v)
    exact Filter.mem_of_superset b (fun _ i => k.trans_le (leftE_mono f (le_of_lt i)))
  intro a u
  have b : Iio x ∈ 𝓝[<] x := self_mem_nhdsWithin
  rw [← leftW_sup f l] at u
  exact Filter.mem_of_superset b fun t i =>
    lt_of_le_of_lt (leftE_le fun _ j => le_leftW f (j.trans_lt i)) u

def claim_4 : Prop :=
  ∀ f : Fz, ∀ x : Pt, ⊥ < x →
    (leftW f x = ⨆ t, ⨆ _ : t < x, leftE f t) ∧
    Tendsto (leftE f) (𝓝[<] x) (𝓝 (leftW f x))

theorem prove_claim_4 : claim_4 := fun f _ l => ⟨leftW_sup f l,leftW_tendsto f l⟩

def claim_5 : Prop :=
  ∀ f g : Fz, good f → good g → ∀ x : Pt, ⊥ < x →
    leftW (meetF f g) x = leftW f x ⊔ leftW g x ∧
    leftW (joinF f g) x = leftW f x ⊓ leftW g x

theorem prove_claim_5 : claim_5 := by
  intro f g p q x l
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨⊥,l⟩
  have a := leftW_tendsto f l
  have b := leftW_tendsto g l
  constructor
  · apply tendsto_nhds_unique (leftW_tendsto (meetF f g) l)
    rw [left_meet p.1 q.1]
    exact a.max b
  apply tendsto_nhds_unique (leftW_tendsto (joinF f g) l)
  rw [left_join]
  exact a.min b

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

def claim_6 : Prop := ∀ f : Fz, normalized f → front f ≤ back f

theorem prove_claim_6 : claim_6 := fun _ h => h.ordered

noncomputable def balanceB (f : Fz) := sSup {x | f x = leftE f x}
noncomputable def balanceC (f : Fz) := sInf {x | f x = rightE f x}

theorem good.isLeft (p : good f) : f x = leftE f x ↔ rightE f x = ⊤ := by
  constructor
  · intro u
    rcases p.1.eitherSide x with a|a
    · exact top_unique ((u.trans a).ge.trans (le_rightE f le_rfl))
    exact a
  intro b
  rw [p.2.eq x,b,inf_top_eq]

theorem good.isRight (p : good f) : f x = rightE f x ↔ leftE f x = ⊤ := by
  constructor
  · intro u
    rcases p.1.eitherSide x with a|a
    · exact a
    exact top_unique ((u.trans a).ge.trans (le_leftE f le_rfl))
  intro b
  rw [p.2.eq x,b,top_inf_eq]

def claim_7 : Prop := ∀ f : Fz, good f → balanceB f = back f ∧ front f = balanceC f

theorem prove_claim_7 : claim_7 := by
  intro f p
  exact ⟨congrArg sSup (Set.ext fun _ => p.isLeft),congrArg sInf (Set.ext fun _ => p.isRight.symm)⟩

def claim_8 : Prop :=
  ∀ f : Fz, normalized f →
    (∀ x, front f < x → leftE f x = ⊤) ∧ (∀ x, x < back f → rightE f x = ⊤)

theorem prove_claim_8 : claim_8 := fun _ _ => ⟨fun _ l => after_front l,fun _ l => before_back l⟩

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

def claim_9 : Prop :=
  ∀ f g : Fz, good f → good g →
    front (meetF f g) = front f ⊓ front g ∧ back (meetF f g) = back f ⊓ back g ∧
    front (joinF f g) = front f ⊔ front g ∧ back (joinF f g) = back f ⊔ back g

theorem prove_claim_9 : claim_9 :=
  fun f g p q => ⟨front_meet p.1 q.1,back_meet f g,front_join f g,back_join p.1 q.1⟩

noncomputable def piece (f : Fz) (x : Pt) :=
  if x < front f then leftE f x else if x = front f then f (front f)
  else if x < back f then ⊤ else if x = back f then f (back f) else rightE f x

theorem good.leftOf (p : good f) (i : x < back f) : f x = leftE f x := p.isLeft.mpr (before_back i)

theorem good.rightOf (p : good f) (i : front f < x) : f x = rightE f x :=
  p.isRight.mpr (after_front i)

theorem good.inMiddle (p : good f) (i : front f < x) (j : x < back f) : f x = ⊤ :=
  (p.leftOf j).trans (after_front i)

def claim_10 : Prop := ∀ f : Fz, good f → ∀ x : Pt, f x = piece f x

theorem prove_claim_10 : claim_10 := by
  intro f p x
  unfold piece
  split
  · next i => exact p.leftOf (i.trans_le p.1.ordered)
  · next i =>
    split
    · next k => exact congrArg f k
    · next k =>
      have l := lt_of_le_of_ne (not_lt.mp i) (Ne.symm k)
      split
      · next j => exact p.inMiddle l j
      split
      · next j => exact congrArg f j
      · exact p.rightOf l

noncomputable def tail (f : Fz) (x : Pt) := ⨆ y, ⨆ _ : x ≤ y ∧ y < ⊤, f y

theorem le_tail (f : Fz) (a : x ≤ y) (b : y < ⊤) : f y ≤ tail f x :=
  le_iSup_of_le y (le_iSup_of_le (And.intro a b) le_rfl)

theorem tail_le (a : ∀ y, x ≤ y → y < ⊤ → f y ≤ b) : tail f x ≤ b :=
  iSup_le fun y => iSup_le fun v => a y v.1 v.2

theorem tail_eq (p : good f) (i : back f < ⊤) (j : x < ⊤) : rightE f x = tail f x := by
  apply le_antisymm
  · obtain ⟨t,l,r⟩ := exists_between (max_lt i j)
    have a := p.rightOf (p.1.ordered.trans_lt (lt_of_le_of_lt (le_max_left _ _) l))
    apply rightE_le
    intro y k
    rcases (le_top : y ≤ ⊤).eq_or_lt with m|m
    · subst y
      exact (le_rightE f le_top).trans
        (a.ge.trans (le_tail f (le_max_right _ _ |>.trans l.le) r))
    exact le_tail f k m
  exact tail_le fun _ l _ => le_rightE f l

def claim_11 : Prop :=
  ∀ f : Fz, good f → back f < ⊤ → ∀ x : Pt, x < ⊤ → rightE f x = tail f x

theorem prove_claim_11 : claim_11 := fun _ p h _ i => tail_eq p h i

structure Segment where
  lo : Pt
  hi : Pt
  ordered : lo ≤ hi

def pointSeg (x : Pt) : Segment := ⟨x,x,le_rfl⟩
def segMeet (u v : Segment) : Segment := ⟨u.lo ⊓ v.lo,u.hi ⊓ v.hi,inf_le_inf u.ordered v.ordered⟩
def segJoin (u v : Segment) : Segment := ⟨u.lo ⊔ v.lo,u.hi ⊔ v.hi,sup_le_sup u.ordered v.ordered⟩
def singletonSeg (u : Segment) := u.lo = u.hi
def included (u v : Segment) := v.lo ≤ u.lo ∧ u.hi ≤ v.hi

def claim_12 : Prop := ∀ u v : Segment,
  singletonSeg (segMeet u v) → singletonSeg u ∨ singletonSeg v

theorem prove_claim_12 : claim_12 := by
  intro u v p
  change u.lo ⊓ v.lo = u.hi ⊓ v.hi at p
  rcases le_total u.hi v.hi with h|h
  · rw [inf_eq_left.mpr h] at p
    exact .inl (le_antisymm u.ordered (p.ge.trans inf_le_left))
  rw [inf_eq_right.mpr h] at p
  exact .inr (le_antisymm v.ordered (p.ge.trans inf_le_right))

def claim_13 : Prop := ∀ u v : Segment,
  singletonSeg (segJoin u v) → singletonSeg u ∨ singletonSeg v

theorem prove_claim_13 : claim_13 := by
  intro u v p
  change u.lo ⊔ v.lo = u.hi ⊔ v.hi at p
  rcases le_total u.lo v.lo with h|h
  · rw [sup_eq_right.mpr h] at p
    exact .inr (le_antisymm v.ordered (le_sup_right.trans p.ge))
  rw [sup_eq_left.mpr h] at p
  exact .inl (le_antisymm u.ordered (le_sup_left.trans p.ge))

def products (u v : Segment) : Set Pt :=
  {p | ∃ x ∈ Icc u.lo u.hi, ∃ y ∈ Icc v.lo v.hi, p = x * y}

noncomputable def circleOp (u v : Segment) : Segment := pointSeg (sSup (products u v))

theorem unit_mul_mono (i : a ≤ b) (j : c ≤ d) : a * c ≤ b * d := by
  change (a : ℝ) * c ≤ (b : ℝ) * d
  exact mul_le_mul i j c.2.1 b.2.1

theorem circle_max (u v : Segment) : IsGreatest (products u v) (u.hi * v.hi) := by
  constructor
  · exact ⟨u.hi,⟨u.ordered,le_rfl⟩,v.hi,⟨v.ordered,le_rfl⟩,rfl⟩
  rintro _ ⟨x,h,y,k,rfl⟩
  exact unit_mul_mono h.2 k.2

theorem circle_eq (u v : Segment) : circleOp u v = pointSeg (u.hi * v.hi) :=
  congrArg pointSeg (le_antisymm (sSup_le (fun _ h => (circle_max u v).2 h))
    (le_sSup (circle_max u v).1))

def inclusionLaw (P : BOp Segment) :=
  ∀ u v w, included u v → included (P u w) (P v w)

def joinLaw (P : BOp Segment) :=
  ∀ u v w, P u (segJoin v w) = segJoin (P u v) (P u w)

def meetLaw (P : BOp Segment) :=
  ∀ u v w, P u (segMeet v w) = segMeet (P u v) (P u w)

noncomputable def half : Pt := ⟨1/2,by constructor <;> norm_num⟩

theorem half_pos : (⊥ : Pt) < half := by
  change (0 : ℝ) < 1/2
  norm_num

theorem half_lt : half < (⊤ : Pt) := by
  change (1/2 : ℝ) < 1
  norm_num

theorem half_witness :
    ¬ included (circleOp (pointSeg half) (pointSeg half))
      (circleOp ⟨half,⊤,le_top⟩ (pointSeg half)) := by
  rw [circle_eq,circle_eq]
  intro p
  have h := p.1
  change (1 : ℝ) * (1/2) ≤ (1/2) * (1/2) at h
  norm_num at h

def claim_14 : Prop := ¬inclusionLaw circleOp

theorem prove_claim_14 : claim_14 :=
  fun h => half_witness (h _ _ _ ⟨le_rfl,le_top⟩)

theorem mul_const_mono (x : Pt) : Monotone (fun t : Pt => x * t) :=
  fun _ _ i => unit_mul_mono le_rfl i

def claim_15 : Prop := joinLaw circleOp

theorem prove_claim_15 : claim_15 := by
  intro u v w
  rw [circle_eq,circle_eq,circle_eq]
  exact congrArg pointSeg ((mul_const_mono u.hi).map_max (a:=v.hi) (b:=w.hi))

def claim_16 : Prop := meetLaw circleOp

theorem prove_claim_16 : claim_16 := by
  intro u v w
  rw [circle_eq,circle_eq,circle_eq]
  exact congrArg pointSeg ((mul_const_mono u.hi).map_min (a:=v.hi) (b:=w.hi))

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

theorem one_iff (p : normalized f) :
    f = oneF ↔ ∀ x, x < ⊤ → f x = ⊥ := by
  constructor
  · rintro rfl
    exact fun _ h => one_miss h
  intro k
  have m : peak f ≤ f ⊤ := by
    apply peak_le
    intro x
    rcases (le_top : x ≤ ⊤).eq_or_lt with u|u
    · exact (congrArg f u).le
    rw [k x u]
    exact bot_le
  funext x
  rcases (le_top : x ≤ ⊤).eq_or_lt with u|u
  · subst x
    exact (top_unique ((show peak f = ⊤ from p).ge.trans m)).trans one_at.symm
  exact (k x u).trans (one_miss u).symm

noncomputable def wipe (f : Fz) (x : Pt) : Pt := if x = ⊤ then ⊥ else f x

theorem wipe_top (f : Fz) : wipe f ⊤ = ⊥ := ite_eq_left rfl
theorem wipe_at (f : Fz) (i : x < ⊤) : wipe f x = f x := ite_eq_right i.ne

theorem wipe_le (f : Fz) : wipe f ≤ f := by
  intro x
  rcases (le_top : x ≤ ⊤).eq_or_lt with u|u
  · subst x
    rw [wipe_top]
    exact bot_le
  exact (wipe_at f u).le

theorem wipe_normal (p : normalized f) (h : f ⊤ < ⊤) : normalized (wipe f) := by
  have w : peak f ≤ peak (wipe f) ⊔ f ⊤ := by
    apply peak_le
    intro t
    rcases (le_top : t ≤ ⊤).eq_or_lt with u|u
    · subst t
      exact le_sup_right
    exact le_sup_of_le_left ((wipe_at f u).ge.trans (le_peak _ t))
  exact (sup_hit.mp (top_unique ((show peak f = ⊤ from p).ge.trans w))).resolve_right h.ne

theorem wipe_good (p : good f) (h : f ⊤ < ⊤) : good (wipe f) := by
  refine ⟨wipe_normal p.1 h,?_⟩
  intro x y z i j
  rcases (le_top : y ≤ ⊤).eq_or_lt with m|m
  · have l := le_antisymm j (le_top.trans m.ge)
    rw [l]
    exact inf_le_right
  rw [wipe_at f m]
  exact (inf_le_inf (wipe_le f x) (wipe_le f z)).trans (p.2 _ _ _ i j)

theorem left_wipe (p : normalized f) (h : f ⊤ < ⊤) : leftE (wipe f) = leftE f := by
  funext x
  rcases (le_top : x ≤ ⊤).eq_or_lt with m|m
  · subst x
    rw [leftE_top,leftE_top]
    exact (show peak (wipe f) = ⊤ from wipe_normal p h).trans (show peak f = ⊤ from p).symm
  refine le_antisymm (leftE_le fun z i => (wipe_le f z).trans (le_leftE f i)) ?_
  exact leftE_le fun _ i => (wipe_at f (i.trans_lt m)).ge.trans (le_leftE _ i)

theorem right_wipe (p : good f) (h : f ⊤ < ⊤) (i : x < ⊤) :
    rightE (wipe f) x = rightE f x := by
  refine le_antisymm (rightE_le fun z j => (wipe_le f z).trans (le_rightE f j)) ?_
  have u : f ⊤ < peak f := h.trans_eq (show peak f = ⊤ from p.1).symm
  obtain ⟨y,b⟩ := lt_iSup_iff.mp u
  have n : y < ⊤ := lt_of_le_of_ne le_top (fun a => b.ne' (congrArg f a))
  have k : f ⊤ ≤ rightE (wipe f) x := by
    rcases le_total x y with m|m
    · exact b.le.trans ((wipe_at f n).ge.trans (le_rightE _ m))
    have v := p.2 y x ⊤ m le_top
    rw [inf_eq_right.mpr b.le] at v
    exact v.trans ((wipe_at f i).ge.trans (le_rightE _ le_rfl))
  apply rightE_le
  intro t j
  rcases (le_top : t ≤ ⊤).eq_or_lt with m|m
  · subst t
    exact k
  exact (wipe_at f m).ge.trans (le_rightE _ j)

theorem back_wipe (p : good f) (h : f ⊤ < ⊤) : back (wipe f) = back f := by
  apply congrArg sSup
  ext x
  change rightE (wipe f) x = ⊤ ↔ rightE f x = ⊤
  rcases (le_top : x ≤ ⊤).eq_or_lt with m|m
  · subst x
    rw [rightE_top,rightE_top,wipe_top]
    exact ⟨fun i => (bot_ne_top i).elim,fun i => (h.ne i).elim⟩
  rw [right_wipe p h m]

noncomputable def starF (f g : Fz) : Fz :=
  if f = oneF then g else if g = oneF then f
  else if f ⊤ ⊓ g ⊤ = ⊤ then meetF f g else wipe (meetF f g)

theorem star_lt (i : f ≠ oneF) (j : g ≠ oneF) (h : f ⊤ ⊓ g ⊤ < ⊤) :
    starF f g = wipe (meetF f g) := by
  rw [starF,ite_eq_right i,ite_eq_right j,ite_eq_right h.ne]

theorem star_full (i : f ≠ oneF) (j : g ≠ oneF) (h : f ⊤ ⊓ g ⊤ = ⊤) :
    starF f g = meetF f g := by
  rw [starF,ite_eq_right i,ite_eq_right j,ite_eq_left h]

theorem star_cases (f g : Fz) :
    starF f g = meetF f g ∨ (meetF f g ⊤ < ⊤ ∧ starF f g = wipe (meetF f g)) := by
  unfold starF
  rw [meet_top]
  split
  · next i => left;rw [i,meet_symm,meet_one]
  split
  · next i => left;rw [i,meet_one]
  split
  · exact .inl rfl
  next h => exact .inr ⟨lt_of_le_of_ne le_top h,rfl⟩

theorem star_left (p : good f) (q : good g) : leftE (starF f g) = leftE (meetF f g) := by
  rcases star_cases f g with h|⟨i,h⟩
  · rw [h]
  rw [h,left_wipe (p.meet q).1 i]

theorem star_right (p : good f) (q : good g) (m : x < ⊤) :
    rightE (starF f g) x = rightE (meetF f g) x := by
  rcases star_cases f g with h|⟨i,h⟩
  · rw [h]
  rw [h,right_wipe (p.meet q) i m]

def claim_17 : Prop :=
  ∀ f g : Fz, good f → good g →
    leftE (starF f g) = leftE (meetF f g) ∧
    (f ⊤ ⊓ g ⊤ < ⊤ → f ≠ oneF → g ≠ oneF →
      ∀ x, rightE (starF f g) x = if x = ⊤ then ⊥ else rightE (meetF f g) x) ∧
    (f ⊤ ⊓ g ⊤ = ⊤ → f ≠ oneF → g ≠ oneF → rightE (starF f g) = rightE (meetF f g))

theorem prove_claim_17 : claim_17 := by
  intro f g p q
  refine ⟨star_left p q,?_,fun h i j => congrArg rightE (star_full i j h)⟩
  intro h i j x
  split
  · next m => rw [m,rightE_top,star_lt i j h,wipe_top]
  next m => exact star_right p q (lt_of_le_of_ne le_top m)

def claim_18 : Prop := ∀ f g : Fz, good f → good g → good (starF f g)

theorem good.star (p : good f) (q : good g) : good (starF f g) := by
  rcases star_cases f g with h|⟨i,h⟩
  · rw [h]
    exact p.meet q
  rw [h]
  exact wipe_good (p.meet q) i

theorem prove_claim_18 : claim_18 := fun _ _ p q => p.star q

def claim_19 : Prop :=
  ∀ f g : Fz, good f → good g → back (starF f g) = back f ⊓ back g

theorem prove_claim_19 : claim_19 := by
  intro f g p q
  rcases star_cases f g with h|⟨i,h⟩
  · rw [h,back_meet]
  rw [h,back_wipe (p.meet q) i,back_meet]

theorem star_top (i : f ≠ oneF) (j : g ≠ oneF) :
    starF f g ⊤ = if f ⊤ ⊓ g ⊤ = ⊤ then ⊤ else ⊥ := by
  split
  · next k => rw [star_full i j k,meet_top,k]
  next k => rw [star_lt i j (lt_of_le_of_ne le_top k),wipe_top]

def claim_20 : Prop :=
  ∀ f g : Fz, good f → good g → f ≠ oneF → g ≠ oneF →
    (starF f g ⊤ = ⊤ ↔ f ⊤ ⊓ g ⊤ = ⊤)

theorem prove_claim_20 : claim_20 := by
  intro f g _ _ i j
  rw [star_top i j]
  split <;> simp_all

theorem star_comm (f g : Fz) : starF f g = starF g f := by
  by_cases i : f = oneF
  · subst f
    by_cases j : g = oneF
    · rw [j]
    simp [starF,j]
  by_cases j : g = oneF
  · subst g
    simp [starF,i]
  simp only [starF,ite_eq_right i,ite_eq_right j,inf_comm (f ⊤),meet_symm f g]

theorem star_oneL (f : Fz) : starF oneF f = f := ite_eq_left rfl

theorem star_one (f : Fz) : starF f oneF = f := (star_comm _ _).trans (star_oneL f)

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

theorem left_le_wiped (p : good f) (h : f ⊤ < ⊤) : before (wipe f) f := by
  apply (before_good (wipe_good p h) p).mpr
  rw [left_wipe p.1 h]
  exact ⟨le_rfl,fun _ => rightE_le (fun t v => (wipe_le _ t).trans (le_rightE _ v))⟩

theorem star_le (p : good f) (q : good g) : before (starF f g) f := by
  rcases star_cases f g with a|⟨i,a⟩
  · rw [a]
    exact meet_le p q
  rw [a]
  exact before.trans (wipe_good (p.meet q) i) (p.meet q) p
    (left_le_wiped (p.meet q) i) (meet_le p q)

def claim_21 : Prop :=
  ∀ f g : Fz, good f → good g → before (starF f g) f ∧ before (starF f g) g ∧
    (f ≠ oneF → g ≠ oneF → starF f g ≠ oneF)

theorem prove_claim_21 : claim_21 := by
  intro f g p q
  refine ⟨star_le p q,?_,fun i _ => before_not_one (star_le p q) i⟩
  rw [star_comm]
  exact star_le q p

theorem not_one_join (p : good f) (q : good g) (i : f ≠ oneF) (j : g ≠ oneF) :
    joinF f g ≠ oneF := by
  have v := mt (one_iff p.1).mpr i
  have w := mt (one_iff q.1).mpr j
  push Not at v w
  obtain ⟨x,a,b⟩ := v
  obtain ⟨y,c,d⟩ := w
  intro h
  have m := join_value f g x y
  rw [h,one_miss (sup_lt_iff.mpr ⟨a,c⟩)] at m
  exact (lt_inf_iff.mpr ⟨lt_of_le_of_ne bot_le (Ne.symm b),lt_of_le_of_ne bot_le (Ne.symm d)⟩).not_ge m

theorem good.byProfiles (p : good f) (q : good g) (l : leftE f = leftE g)
    (r : ∀ x, x < ⊤ → rightE f x = rightE g x) (t : f ⊤ = g ⊤) : f = g := by
  refine p.same q l ?_
  funext x
  rcases (le_top : x ≤ ⊤).eq_or_lt with i|i
  · rw [i,rightE_top,rightE_top,t]
  exact r x i

theorem sL (p : good f) (q : good g) :
    leftE (starF f g) = leftE f ⊔ leftE g :=
  (star_left p q).trans (left_meet p.1 q.1)

theorem sR (p : good f) (q : good g) (l : x < ⊤) :
    rightE (starF f g) x = rightE f x ⊓ rightE g x := by
  rw [star_right p q l,right_meet,Pi.inf_apply]

theorem end_hit (i : f ≠ oneF) (j : g ≠ oneF) :
    starF f g ⊤ = ⊤ ↔ f ⊤ = ⊤ ∧ g ⊤ = ⊤ := by
  rw [star_top i j,← inf_hit]
  split <;> simp_all

theorem star_assoc (p : good f) (q : good g) (r : good h) :
    starF (starF f g) h = starF f (starF g h) := by
  by_cases i : f = oneF
  · rw [i,star_oneL,star_oneL]
  by_cases j : g = oneF
  · rw [j,star_one,star_oneL]
  by_cases k : h = oneF
  · rw [k,star_one,star_one]
  apply ((p.star q).star r).byProfiles (p.star (q.star r))
  · rw [sL (p.star q) r,sL p (q.star r),sL p q,sL q r,sup_assoc]
  · intro x a
    rw [sR (p.star q) r a,sR p (q.star r) a,sR p q a,sR q r a,inf_assoc]
  have u := before_not_one (star_le p q) i
  have v := before_not_one (star_le q r) j
  rw [star_top u k,star_top i v]
  simp only [inf_hit,end_hit i j,end_hit j k,and_assoc]

theorem star_join (p : good f) (q : good g) (r : good h) :
    starF f (joinF g h) = joinF (starF f g) (starF f h) := by
  by_cases i : f = oneF
  · rw [i,star_oneL,star_oneL,star_oneL]
  by_cases j : g = oneF
  · rw [j,join_symm oneF,join_one r,star_one,join_symm f]
    exact Eq.symm ((prior_good (p.star r) p).mpr ((before_good (p.star r) p).mp (star_le p r)))
  by_cases k : h = oneF
  · rw [k,join_one q,star_one]
    exact Eq.symm ((prior_good (p.star q) p).mpr ((before_good (p.star q) p).mp (star_le p q)))
  apply (p.star (q.join r)).byProfiles ((p.star q).join (p.star r))
  · rw [sL p (q.join r),left_join,left_join,sL p q,sL p r,sup_inf_left]
  · intro x a
    rw [sR p (q.join r) a,right_join q.1 r.1,right_join (p.star q).1 (p.star r).1,
      Pi.sup_apply,Pi.sup_apply,sR p q a,sR p r a,inf_sup_left]
  rw [join_top (p.star q).1 (p.star r).1,star_top i (not_one_join q r j k),
    join_top q.1 r.1,star_top i j,star_top i k]
  simp only [inf_hit,sup_hit]
  by_cases a : f ⊤ = ⊤ <;> by_cases b : g ⊤ = ⊤ <;> by_cases c : h ⊤ = ⊤ <;>
    simp [a,b,c]

theorem star_meet (p : good f) (q : good g) (r : good h) :
    starF f (meetF g h) = meetF (starF f g) (starF f h) := by
  by_cases i : f = oneF
  · rw [i,star_oneL,star_oneL,star_oneL]
  by_cases j : g = oneF
  · rw [j,meet_symm oneF,meet_one,star_one,meet_symm f]
    exact Eq.symm (show meetF (starF f h) f = starF f h from star_le p r)
  by_cases k : h = oneF
  · rw [k,meet_one,star_one]
    exact Eq.symm (show meetF (starF f g) f = starF f g from star_le p q)
  apply (p.star (q.meet r)).byProfiles ((p.star q).meet (p.star r))
  · rw [sL p (q.meet r),left_meet q.1 r.1,left_meet (p.star q).1 (p.star r).1,
      sL p q,sL p r,← sup_assoc,← sup_assoc,sup_right_comm (leftE f) (leftE g) (leftE f),sup_idem]
  · intro x a
    rw [sR p (q.meet r) a,right_meet,right_meet,Pi.inf_apply,Pi.inf_apply,
      sR p q a,sR p r a,← inf_assoc,← inf_assoc,inf_right_comm (rightE f x) (rightE g x) (rightE f x),inf_idem]
  rw [meet_top,star_top i (before_not_one (meet_le q r) j),meet_top,star_top i j,star_top i k]
  simp only [inf_hit]
  by_cases a : f ⊤ = ⊤ <;> by_cases b : g ⊤ = ⊤ <;> by_cases c : h ⊤ = ⊤ <;>
    simp [a,b,c]

theorem band_star (i : a ≤ b) (j : c ≤ d) :
    starF (band a b) (band c d) = band (a ⊓ c) (b ⊓ d) := by
  rcases star_cases (band a b) (band c d) with u|⟨h,u⟩
  · exact u.trans (meet_band i j)
  rw [u,meet_band i j]
  rw [meet_band i j] at h
  funext x
  rcases (le_top : x ≤ ⊤).eq_or_lt with l|l
  · rw [l,wipe_top]
    exact (band_miss fun t => h.ne (band_at t.1 t.2)).symm
  exact wipe_at _ l

theorem atom_star (a b : Pt) : starF (atom a) (atom b) = atom (a ⊓ b) :=
  band_star le_rfl le_rfl

theorem full_star (i : a ≤ b) : starF fullF (band a b) = band ⊥ b := by
  unfold fullF
  rw [band_star bot_le i,bot_inf_eq,top_inf_eq]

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

def claim_22 : Prop := LatticeNorm starF ∧ RestrictedNorm starF

theorem prove_claim_22 : claim_22 := by
  have m : FuzzyMonoid starF :=
    ⟨prove_claim_18,fun _ _ _ _ => star_comm _ _,fun _ _ _ => star_assoc,fun f _ => star_one f⟩
  have n : NarrowLaws starF :=
    ⟨fun _ _ i => full_star i,fun a b => ⟨_,atom_star a b⟩,
      fun _ _ _ _ i j => ⟨_,_,inf_le_inf i j,band_star i j⟩⟩
  have t : LatticeNorm starF := ⟨m,n,fun _ _ _ => star_join,fun _ _ _ => star_meet⟩
  exact ⟨t,t.isTr⟩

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

def claim_23 : Prop :=
  ∀ S D : BOp Pt, ValueNorm D → RestrictedNorm (conv D S) →
    (ValueNorm D ∧ Continuous (fun w : Pt × Pt => D w.1 w.2)) ∧ ValueNorm S

theorem prove_claim_23 : claim_23 := by
  intro S D p n
  exact ⟨⟨p,norm_continuous p (recover_gaps p n)⟩,recover_values p n⟩

def claim_24 : Prop :=
  ∀ S : BOp Pt, ValueNorm S → ∀ x y, S x y = ⊤ ↔ x = ⊤ ∧ y = ⊤

theorem prove_claim_24 : claim_24 := fun _ p => p.hit

variable {P Q : BOp Fz}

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

noncomputable def tent (x : Pt) : Pt :=
  if h : (x : ℝ) ≤ 1/2 then ⟨2*(x:ℝ),by
    have k := x.2.1
    constructor <;> linarith⟩
  else ⟨3/2-(x:ℝ),by
    have k := x.2.2
    constructor <;> linarith⟩

theorem tent_up (h : (x : ℝ) ≤ 1/2) : (tent x : ℝ) = 2*(x:ℝ) := by
  simp only [tent,dite_eq_left h]

theorem tent_down (h : 1/2 < (x : ℝ)) : (tent x : ℝ) = 3/2-(x:ℝ) := by
  simp only [tent,dite_eq_right h.not_ge]

theorem tent_max : tent half = ⊤ := by
  apply Subtype.ext
  rw [tent_up (x:=half) (show (1/2:ℝ) ≤ 1/2 from le_rfl)]
  change (2:ℝ)*(1/2)=1
  norm_num

theorem tent_last : tent ⊤ = half := by
  apply Subtype.ext
  rw [tent_down (x:=⊤) (show (1/2:ℝ) < 1 by norm_num)]
  change (3/2:ℝ)-1=1/2
  norm_num

theorem tent_good : good tent := by
  refine ⟨top_unique (tent_max.ge.trans (le_peak _ half)),?_⟩
  intro x y z i j
  change (x : ℝ) ≤ y at i
  change (y : ℝ) ≤ z at j
  rcases le_or_gt (y:ℝ) (1/2) with k|k
  · apply inf_le_left.trans
    change (tent x : ℝ) ≤ tent y
    rw [tent_up (i.trans k),tent_up k]
    linarith
  apply inf_le_right.trans
  change (tent z : ℝ) ≤ tent y
  rw [tent_down (k.trans_le j),tent_down k]
  linarith

theorem star_tent_last : starF fullF tent ⊤ = ⊥ := by
  have p : fullF ≠ oneF := fun h =>
    top_ne_bot ((full_at half).symm.trans ((congrFun h _).trans (one_miss half_lt)))
  have q : tent ≠ oneF := fun h =>
    top_ne_bot (tent_max.symm.trans ((congrFun h _).trans (one_miss half_lt)))
  rw [star_top p q,full_at,tent_last,top_inf_eq,ite_eq_right half_lt.ne]

theorem conv_tent_last (p : ValueNorm D) (q : ValueNorm S) :
    conv D S fullF tent ⊤ = half := by
  rw [conv_top p,full_at,tent_last,q.leftUnit]

theorem inf_value : ValueNorm (fun x y => x ⊓ y) :=
  ⟨inf_comm,inf_assoc,fun _ _ _ i => inf_le_inf i le_rfl,inf_top_eq⟩

theorem convolution_diff (S : BOp Pt) (p : ValueNorm D) :
    ∃ f g, good f ∧ good g ∧ starF f g ≠ conv D S f g := by
  by_contra! k
  have u := prove_claim_22.2.transport (Q:=conv D S) (fun f g a b => k f g a b)
  have q := (prove_claim_23 S D p u).2
  have a := congrFun (k fullF tent full_good tent_good) ⊤
  rw [star_tent_last,conv_tent_last p q] at a
  exact half_pos.ne a

def claim_25 : Prop :=
  (∀ S D : BOp Pt, ValueNorm D →
    ∃ f g, good f ∧ good g ∧ starF f g ≠ conv D S f g) ∧
  (∀ D : BOp Pt, ValueNorm D →
    ∃ f g, good f ∧ good g ∧ starF f g ≠ conv D (· ⊓ ·) f g)

theorem prove_claim_25 : claim_25 :=
  ⟨fun S _ p => convolution_diff S p,fun _ p => convolution_diff _ p⟩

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

def claim_26 : Prop :=
  ∀ f : Fz, Monotone (leftE f) ∧ Monotone (leftW f) ∧ Antitone (rightE f) ∧
    Antitone (rightW f) ∧ ∀ x, leftE f x ⊔ rightE f x = peak f ∧
    leftE f x ⊔ rightW f x = peak f ∧ rightE f x ⊔ leftW f x = peak f

theorem prove_claim_26 : claim_26 := by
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

def claim_27 : Prop :=
  ∀ f g : Fz, good f → good g →
    (meetF f g ⊤ = rightE (meetF f g) ⊤ ∧ rightE (meetF f g) ⊤ = f ⊤ ⊓ g ⊤) ∧
    (joinF f g ⊤ = rightE (joinF f g) ⊤ ∧ rightE (joinF f g) ⊤ = f ⊤ ⊔ g ⊤)

theorem prove_claim_27 : claim_27 := by
  intro f g p q
  exact ⟨⟨(rightE_top _).symm,(rightE_top _).trans (meet_top f g)⟩,
    ⟨(rightE_top _).symm,(rightE_top _).trans (join_top p.1 q.1)⟩⟩

def claim_28 : Prop :=
  ∀ f : Fz, good f →
    MonotoneOn f (Iio (front f)) ∧ (∀ x ∈ Ioo (front f) (back f), f x = ⊤) ∧
    AntitoneOn f (Ioi (back f)) ∧
    (front f < back f → leftW f (front f) ≤ f (front f) ∧
      (∀ x, x < front f → f x ≤ f (front f)) ∧ rightW f (back f) ≤ f (back f))

theorem prove_claim_28 : claim_28 := by
  intro f p
  have m := p.1.ordered
  refine ⟨?_,fun _ i => p.inMiddle i.1 i.2,?_,?_⟩
  · intro x i y j l
    rw [p.leftOf (lt_of_lt_of_le i m),p.leftOf (lt_of_lt_of_le j m)]
    exact leftE_mono f l
  · intro x i y j l
    rw [p.rightOf (lt_of_le_of_lt m i),p.rightOf (lt_of_le_of_lt m j)]
    exact rightE_anti f l
  intro h
  rw [p.leftOf h,p.rightOf h]
  exact ⟨leftW_below _ _,fun _ i => le_leftE _ i.le,rightW_below _ _⟩

def claim_29 : Prop :=
  ∃ P : BOp Segment, joinLaw P ∧ meetLaw P ∧ ¬inclusionLaw P

theorem prove_claim_29 : claim_29 := ⟨circleOp,prove_claim_15,prove_claim_16,prove_claim_14⟩

def claim_30 : Prop :=
  ∀ f g : Fz, good f → good g → f ≠ oneF → g ≠ oneF →
    starF f g ⊤ = if f ⊤ ⊓ g ⊤ = ⊤ then ⊤ else ⊥

theorem prove_claim_30 : claim_30 := fun _ _ _ _ => star_top

def claim_31 : Prop :=
  {h : Fz | ∃ f g, good f ∧ good g ∧ h = starF f g} ⊆ {h | good h}

theorem prove_claim_31 : claim_31 := by
  rintro _ ⟨f,g,p,q,rfl⟩
  exact p.star q

theorem image_all (f : Fz) (p : good f) : ∃ g h, good g ∧ good h ∧ f = starF g h :=
  ⟨f,oneF,p,one_good,(star_one f).symm⟩

def claim_32 : Prop :=
  ∃ P : BOp Fz, LatticeNorm P ∧
    ¬ ∃ D : BOp Pt, ValueNorm D ∧ ∀ f g, good f → good g → P f g = conv D (· ⊓ ·) f g

theorem prove_claim_32 : claim_32 := by
  refine ⟨starF,prove_claim_22.1,?_⟩
  rintro ⟨D,p,k⟩
  obtain ⟨f,g,a,b,v⟩ := prove_claim_25.2 D p
  exact v (k f g a b)

def claim_33 : Prop :=
  (∀ a b, starF (atom a) (atom b) = atom (a ⊓ b)) ∧
  (∀ a b c d, a ≤ b → c ≤ d → starF (band a b) (band c d) = band (a ⊓ c) (b ⊓ d))

theorem prove_claim_33 : claim_33 := ⟨atom_star,fun _ _ _ _ => band_star⟩

variable {V : BOp Segment}

def wideSeg : Segment := ⟨⊥,⊤,bot_le⟩

structure IntervalNorm (V : BOp Segment) : Prop where
  one : ∀ u, V (pointSeg ⊤) u = u
  symm : ∀ u v, V u v = V v u
  assoc : ∀ u v w, V (V u v) w = V u (V v w)
  join : joinLaw V
  meet : meetLaw V
  wide : ∀ u, V wideSeg u = ⟨⊥,u.hi,bot_le⟩
  diag : ∀ a b, a ≤ b → ∃ c, V (pointSeg a) (pointSeg b) = pointSeg c

def scalar (V : BOp Segment) (x y : Pt) : Pt := (V (pointSeg x) (pointSeg y)).lo

theorem seg_ext {u v : Segment} (i : u.lo = v.lo) (j : u.hi = v.hi) : u = v := by
  cases u
  cases v
  simp_all

theorem IntervalNorm.pt (p : IntervalNorm V) (a b : Pt) :
    V (pointSeg a) (pointSeg b) = pointSeg (scalar V a b) := by
  have u : ∃ c, V (pointSeg a) (pointSeg b) = pointSeg c := by
    rcases le_total a b with h|h
    · exact p.diag _ _ h
    rw [p.symm]
    exact p.diag _ _ h
  obtain ⟨c,j⟩ := u
  unfold scalar
  rw [j]
  rfl

theorem IntervalNorm.values (p : IntervalNorm V) : ValueNorm (scalar V) := by
  constructor
  · intro x y
    exact congrArg Segment.lo (p.symm _ _)
  · intro x y z
    have h := p.assoc (pointSeg x) (pointSeg y) (pointSeg z)
    rw [p.pt x y,p.pt y z] at h
    exact congrArg Segment.lo h
  · intro x y z h
    have d : segJoin (pointSeg x) (pointSeg y) = pointSeg y := by
      apply seg_ext <;> exact sup_eq_right.mpr h
    have i := p.join (pointSeg z) (pointSeg x) (pointSeg y)
    rw [d,p.symm _ (pointSeg y),p.symm _ (pointSeg x)] at i
    exact sup_eq_right.mp (congrArg Segment.lo i.symm)
  intro x
  unfold scalar
  rw [p.symm,p.one]
  rfl

theorem IntervalNorm.absorb (p : IntervalNorm V) (u v : Segment) :
    V (V wideSeg u) v = V wideSeg (V u v) := p.assoc _ _ _

theorem IntervalNorm.lo_absorb (p : IntervalNorm V) (u v : Segment) :
    (V u (V wideSeg v)).lo = ⊥ := by
  rw [p.symm u,p.absorb,p.wide]

theorem IntervalNorm.lo_diag (p : IntervalNorm V) (u v : Segment) :
    (V u v).lo = (V u (pointSeg v.lo)).lo := by
  have a : segJoin (pointSeg v.lo) (V wideSeg v) = v := by
    rw [p.wide]
    exact seg_ext (sup_eq_left.mpr bot_le) (sup_eq_right.mpr v.ordered)
  have k := p.join u (pointSeg v.lo) (V wideSeg v)
  rw [a] at k
  rw [k]
  change _ ⊔ (V u (V wideSeg v)).lo = _
  rw [p.lo_absorb,sup_bot_eq]

theorem IntervalNorm.hi_diag (p : IntervalNorm V) (u v : Segment) :
    (V u v).hi = (V u (pointSeg v.hi)).hi := by
  have a : V wideSeg v = V wideSeg (pointSeg v.hi) := by rw [p.wide,p.wide];rfl
  have b : V wideSeg (V v u) = V wideSeg (V (pointSeg v.hi) u) := by
    rw [← p.absorb,a,p.absorb]
  rw [p.symm v u,p.symm (pointSeg v.hi) u,p.wide,p.wide] at b
  have hb := congrArg Segment.hi b
  exact hb

def claim_34 : Prop :=
  ∀ V : BOp Segment, IntervalNorm V → ∃ D : BOp Pt, ValueNorm D ∧
    ∀ u v, (V u v).lo = D u.lo v.lo ∧ (V u v).hi = D u.hi v.hi

theorem prove_claim_34 : claim_34 := by
  intro V p
  refine ⟨scalar V,p.values,?_⟩
  intro u v
  constructor
  · rw [p.lo_diag,p.symm,p.lo_diag,p.symm]
    rfl
  rw [p.hi_diag,p.symm,p.hi_diag,p.symm,p.pt]
  rfl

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

def claim_35 : Prop :=
  (∀ f g, mirror (meetF f g) = joinF (mirror f) (mirror g) ∧
    mirror (joinF f g) = meetF (mirror f) (mirror g)) ∧
  (∃ f g, meetF f (joinF f g) ≠ f ∧ joinF f (meetF f g) ≠ f)

theorem prove_claim_35 : claim_35 := by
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

def claim_36 : Prop :=
  orderLaws before ∧ orderLaws prior ∧ before ≠ prior ∧
  (∀ f g, good f → good g → (before f g ↔ prior f g)) ∧
  good zeroF ∧ good oneF ∧ ∀ f, good f → before zeroF f ∧ before f oneF

theorem prove_claim_36 : claim_36 := by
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

def claim_37 : Prop :=
  ∀ s : Set Fz, (∀ f ∈ s, good f) →
    (∃ g, fuzzyLUB s g) ∧ (∃ g, fuzzyGLB s g)

theorem prove_claim_37 : claim_37 := by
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

def claim_38 : Prop :=
  ∀ D : BOp Pt, ValueNorm D → LatticeNorm (conv D (· ⊓ ·))

theorem refute_claim_38 : ¬claim_38 := by
  intro t
  obtain ⟨x,h,k⟩ := exists_between half_pos
  exact abrupt_missing h k
    (recover_gaps abrupt_norm (t abrupt abrupt_norm).isTr half x k.le)

theorem zero_ne_one : zeroF ≠ oneF := by
  intro h
  have u : zeroF ⊤ = ⊥ := band_miss fun i => top_ne_bot (bot_unique i.2)
  exact top_ne_bot (one_at.symm.trans ((congrFun h.symm _).trans u))

theorem full_ne_one : fullF ≠ oneF := fun h =>
  top_ne_bot ((full_at half).symm.trans ((congrFun h _).trans (one_miss half_lt)))

noncomputable def tiny : BOp Fz := drastic oneF zeroF

theorem tiny_basic : BasicNorm tiny := by
  have c (f g : Fz) (p : good f) (q : good g) : good (tiny f g) := by
    unfold tiny drastic
    split_ifs <;> first | assumption | exact zero_good
  refine ⟨⟨c,fun _ _ _ _ => drastic_symm _ _ _ _,
    fun _ _ _ _ _ _ => drastic_assoc _ _ zero_ne_one _ _ _,fun _ _ => drastic_unit _ _ _⟩,?_⟩
  intro f g h p q r a
  by_cases i : h = oneF
  · rw [i,tiny,drastic_unit,drastic_unit]
    exact a
  by_cases j : f = oneF
  · have b : g = oneF := before.antisymm (meet_one g) (j ▸ a)
    rw [j,b]
    exact before_self (c _ _ one_good r)
  have d : tiny f h = zeroF := by simp [tiny,drastic,i,j]
  rw [d]
  exact zero_before (c g h q r)

theorem tiny_failure : ¬RestrictedNorm tiny := by
  intro a
  have u := a.full ⊥ ⊤ bot_le
  change tiny fullF fullF = fullF at u
  have j : tiny fullF fullF = zeroF := by simp [tiny,drastic,full_ne_one]
  have l : zeroF ⊤ = ⊥ := band_miss fun i => top_ne_bot (bot_unique i.2)
  exact top_ne_bot ((full_at ⊤).symm.trans ((congrFun (u.symm.trans j) _).trans l))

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

def claim_39 : Prop :=
  (∀ D S : BOp Pt, ValueNorm D → cOp D → ValueNorm S → cOp S → RestrictedNorm (conv D S)) ∧
  (∀ D S : BOp Pt, ValueConorm D → cOp D → ValueNorm S → cOp S → RestrictedConorm (conv D S))

theorem prove_claim_39 : claim_39 := by
  refine ⟨fun _ _ => norm_conv,?_⟩
  intro D S p v q e
  have h := (norm_conv p.flip v.flip q e).flip
  rwa [dual_conv,reverse_reverse] at h

def claim_40 : Prop :=
  ∀ D S : BOp Pt, ValueConorm D → RestrictedConorm (conv D S) → cOp D ∧ ValueNorm S

theorem prove_claim_40 : claim_40 := by
  intro D S p k
  have h := k.flip
  rw [dual_conv] at h
  obtain ⟨⟨_,v⟩,q⟩ := prove_claim_23 S _ p.flip h
  have w := cOp.flip v
  rw [reverse_reverse] at w
  exact ⟨w,q⟩

def claim_41 : Prop :=
  (∃ P, RestrictedNorm P ∧ ∀ D S : BOp Pt, ValueNorm D →
    ∃ f g, good f ∧ good g ∧ P f g ≠ conv D S f g) ∧
  (∃ P, RestrictedConorm P ∧ ∀ D S : BOp Pt, ValueConorm D →
    ∃ f g, good f ∧ good g ∧ P f g ≠ conv D S f g)

theorem prove_claim_41 : claim_41 := by
  refine ⟨⟨starF,prove_claim_22.2,fun _ S p => convolution_diff S p⟩,
    dualF starF,prove_claim_22.2.flip,?_⟩
  intro D S p
  obtain ⟨f,g,m,n,h⟩ := convolution_diff S p.flip
  refine ⟨mirror f,mirror g,m.mirrorGood,n.mirrorGood,fun v => h ?_⟩
  have a := congrArg mirror v
  simpa only [dualF,mirror_conv,mirror_mirror] using a

noncomputable def times : BOp Pt := (· * ·)

theorem times_norm : ValueNorm times := by
  refine ⟨mul_comm,mul_assoc,fun _ _ _ l => unit_mul_mono l le_rfl,?_⟩
  intro x
  exact mul_one x

theorem times_cont : cOp times := by
  have u : Continuous (fun w : Pt × Pt => (w.1 : ℝ) * (w.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  exact u.subtype_mk (fun w => (times w.1 w.2).2)

noncomputable def firstHigh (x : Pt) := if x = ⊥ then (⊤ : Pt) else half

theorem firstHigh_good : good firstHigh := by
  have w : firstHigh ⊥ = ⊤ := ite_eq_left rfl
  refine ⟨top_unique (w.ge.trans (le_peak _ _)),?_⟩
  intro x y z _ j
  rcases (bot_le : ⊥ ≤ y).eq_or_lt with i|i
  · rw [← i,w]
    exact le_top
  rw [show firstHigh y = half from ite_eq_right i.ne',
    show firstHigh z = half from ite_eq_right (i.trans_le j).ne']
  exact inf_le_right

theorem times_small :
    conv times times (dropEnd half) (meetF firstHigh (atom half)) half ≤ times half half := by
  refine conv_le fun y z v => ?_
  have u := le_rightE (meetF firstHigh (atom half)) (le_refl z)
  rw [right_meet,Pi.inf_apply] at u
  have s : half ≤ z := v.ge.trans (times_norm.le_r _ _)
  rcases s.eq_or_lt with l|l
  · subst z
    have w : y = ⊤ := by
      apply Subtype.ext
      have a := congrArg Subtype.val v
      change (y : ℝ) * (1/2) = 1/2 at a
      change (y : ℝ) = 1
      linarith
    rw [w,dropEnd_top]
    refine times_norm.incR _ _ _ ((u.trans inf_le_left).trans (rightE_le fun t i => ?_))
    exact (show firstHigh t = half from ite_eq_right (half_pos.trans_le i).ne').le
  have w : rightE (atom half) z ≤ ⊥ :=
    rightE_le fun t i => (show atom half t = ⊥ from
      band_miss fun j => (l.trans_le i).not_ge j.2).le
  exact (times_norm.le_r _ _).trans ((u.trans inf_le_right).trans (w.trans bot_le))

theorem times_large :
    half ≤ meetF (conv times times (dropEnd half) firstHigh)
      (conv times times (dropEnd half) (atom half)) half := by
  have a : half ≤ conv times times (dropEnd half) firstHigh half := by
    refine le_trans ?_ (le_conv (times_norm.unit half))
    rw [show dropEnd half half = ⊤ from ite_eq_right half_lt.ne,
      show firstHigh ⊤ = half from ite_eq_right top_ne_bot,times_norm.leftUnit]
  have b : half ≤ conv times times (dropEnd half) (atom half) half := by
    refine le_trans ?_ (le_conv (times_norm.leftUnit half))
    rw [dropEnd_top,show atom half half = ⊤ from band_at le_rfl le_rfl,times_norm.unit]
  have w := (le_inf a b).trans (meet_value _ _ half half)
  rwa [inf_idem] at w

theorem times_not_lattice : ¬LatticeNorm (conv times times) := by
  intro u
  have a := times_small
  rw [u.distMeet _ _ _ (dropEnd_good half) firstHigh_good (atom_good half)] at a
  have b := times_large.trans a
  change (1/2 : ℝ) ≤ (1/2)*(1/2) at b
  norm_num at b

def claim_42 : Prop :=
  (∀ P, LatticeNorm P → RestrictedNorm P) ∧
  (∃ P, RestrictedNorm P ∧ ¬LatticeNorm P) ∧
  (∀ P, RestrictedNorm P → BasicNorm P) ∧
  (∃ P, BasicNorm P ∧ ¬RestrictedNorm P)

theorem prove_claim_42 : claim_42 :=
  ⟨fun _ p => p.isTr,⟨_,norm_conv times_norm times_cont times_norm times_cont,times_not_lattice⟩,
    fun _ p => p.toBasicNorm,⟨tiny,tiny_basic,tiny_failure⟩⟩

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

end Audit.A5039
