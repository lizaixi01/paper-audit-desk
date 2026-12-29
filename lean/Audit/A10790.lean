import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10790

open Set

open scoped Classical

variable {L : Type} [Lattice L]

def modularLaw (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)

def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)

def diamond (m x y c t : L) :=
  m < x ∧ m < y ∧ m < c ∧ x < t ∧ y < t ∧ c < t ∧
    x ⊓ y = m ∧ x ⊓ c = m ∧ y ⊓ c = m ∧ x ⊔ y = t ∧ x ⊔ c = t ∧ y ⊔ c = t

def wing (x t a A : L) := x < a ∧ t < A ∧ a ⊓ t = x ∧ a ⊔ t = A

def hasM3 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c : L, diamond m x y c ⊤

def hasM32 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c t a : L, diamond m x y c t ∧ wing x t a ⊤

def hasM34 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c t a A b B : L, diamond m x y c t ∧ wing x t a A ∧ wing y t b B ∧
    A ⊓ B = t ∧ A ⊔ B = ⊤

def forbidden (L : Type) [Lattice L] [OrderTop L] := hasM3 L ∨ hasM32 L ∨ hasM34 L

theorem equal_meets [OrderTop L] (md : modularLaw L) (nd : ¬oneDist L) :
    ∃ a b c m : L, a ⊔ b = ⊤ ∧ a ⊓ b = m ∧ a ⊓ c = m ∧ b ⊓ c = m ∧ m < c := by
  unfold oneDist at nd
  push Not at nd
  obtain ⟨x,y,j,z,n⟩ := nd
  let d := (z ⊓ x) ⊔ (z ⊓ y)
  let a := (z ⊓ y) ⊔ x
  let b := (z ⊓ x) ⊔ y
  let m := a ⊓ b
  have za : z ⊓ a = d := (md _ _ _ inf_le_left).trans (sup_comm _ _)
  have zb : z ⊓ b = d := md _ _ _ inf_le_left
  have dl : d ≤ m := le_inf (za.ge.trans inf_le_right) (zb.ge.trans inf_le_right)
  have bad : ¬ z ≤ m := fun p =>
    n ((inf_eq_left.mpr (p.trans inf_le_left)).symm.trans za)
  refine ⟨a,b,m ⊔ z,m,?_,rfl,?_,?_,lt_of_le_not_ge le_sup_left (fun l => bad (le_sup_right.trans l))⟩
  · exact top_unique (j ▸ (show x ⊔ y ≤ a ⊔ b from sup_le_sup le_sup_right le_sup_right))
  · rw [md a m z inf_le_left,inf_comm a,za,sup_eq_left.mpr dl]
  · rw [md b m z inf_le_right,inf_comm b,zb,sup_eq_left.mpr dl]

theorem make_diamond {m x y c t : L} (h : m < c)
    (xy : x ⊓ y = m) (xc : x ⊓ c = m) (yc : y ⊓ c = m)
    (s : x ⊔ y = t) (u : x ⊔ c = t) (v : y ⊔ c = t) : diamond m x y c t := by
  have mx : m ≤ x := xy.ge.trans inf_le_left
  have my : m ≤ y := xy.ge.trans inf_le_right
  have nx : ¬c ≤ x := fun e => h.not_ge ((inf_eq_right.mpr e).ge.trans xc.le)
  have ny : ¬c ≤ y := fun e => h.not_ge ((inf_eq_right.mpr e).ge.trans yc.le)
  have ct : c ≤ t := le_sup_right.trans u.le
  have xt : x ≤ t := le_sup_left.trans s.le
  have yt : y ≤ t := le_sup_right.trans s.le
  have lx : m < x := lt_of_le_not_ge mx (fun e => ny (ct.trans (s.ge.trans (sup_le (e.trans my) le_rfl))))
  refine ⟨lx,lt_of_le_not_ge my ?_,h,lt_of_le_not_ge xt (fun e => nx (ct.trans e)),
    lt_of_le_not_ge yt (fun e => ny (ct.trans e)),lt_of_le_not_ge ct ?_,xy,xc,yc,s,u,v⟩
  · intro e
    exact nx (ct.trans (s.ge.trans (sup_le le_rfl (e.trans mx))))
  · intro e
    exact lx.not_ge ((inf_eq_left.mpr (xt.trans e)).ge.trans xc.le)

theorem wing_or_eq {x t a A : L} (u : x ≤ t) (i : a ⊓ t = x) (j : a ⊔ t = A) :
    (x = a ∧ t = A) ∨ wing x t a A := by
  by_cases l : a ≤ t
  · exact Or.inl ⟨i.symm.trans (inf_eq_left.mpr l),(sup_eq_right.mpr l).symm.trans j⟩
  exact Or.inr ⟨lt_of_le_not_ge (i.ge.trans inf_le_left) (fun e => l (e.trans u)),
    lt_of_le_not_ge (le_sup_right.trans j.le) (fun e => l (le_sup_left.trans (j.le.trans e))),i,j⟩

theorem get_patterns [OrderTop L] (md : modularLaw L) (nd : ¬oneDist L) : forbidden L := by
  obtain ⟨a,b,c,m,j,ab,ac,bc,mc⟩ := equal_meets md nd
  let A := a ⊔ c
  let B := b ⊔ c
  let x := a ⊓ B
  let y := b ⊓ A
  let t := A ⊓ B
  have ca : c ≤ A := le_sup_right
  have cb : c ≤ B := le_sup_right
  have aa : a ≤ A := le_sup_left
  have bb : b ≤ B := le_sup_left
  have ct : c ≤ t := le_inf ca cb
  have jt : A ⊔ B = ⊤ := top_unique (j ▸ sup_le_sup aa bb)
  have xy : x ⊓ y = m := by
    rw [← ab]
    exact le_antisymm (inf_le_inf inf_le_left inf_le_left)
      (le_inf (le_inf inf_le_left (inf_le_right.trans bb))
        (le_inf inf_le_right (inf_le_left.trans aa)))
  have xc : x ⊓ c = m := by
    unfold x
    rw [inf_assoc,inf_eq_right.mpr cb,ac]
  have yc : y ⊓ c = m := by
    unfold y
    rw [inf_assoc,inf_eq_right.mpr ca,bc]
  have xc' : x ⊔ c = t := by
    unfold x t
    rw [inf_comm a,sup_comm _ c,← md _ c a cb,sup_comm c a,inf_comm B]
  have yc' : y ⊔ c = t := by
    unfold y t
    rw [inf_comm b,sup_comm _ c,← md _ c b ca,sup_comm c b]
  have ay : a ⊔ y = A := by
    unfold y
    rw [inf_comm b,← md _ a b aa,j,inf_top_eq]
  have yb : y ≤ B := inf_le_left.trans bb
  have xy' : x ⊔ y = t := by
    unfold x t
    rw [inf_comm a,sup_comm _ y,← md _ y a yb,sup_comm y a,ay,inf_comm B]
  have d := make_diamond mc xy xc yc xy' xc' yc'
  have i : a ⊓ t = x := by unfold t;rw [← inf_assoc,inf_eq_left.mpr aa]
  have k : b ⊓ t = y := by unfold t;rw [inf_comm A,← inf_assoc,inf_eq_left.mpr bb]
  have u : a ⊔ t = A :=
    le_antisymm (sup_le aa inf_le_left) (sup_le_sup le_rfl ct)
  have v : b ⊔ t = B :=
    le_antisymm (sup_le bb inf_le_right) (sup_le_sup le_rfl ct)
  rcases wing_or_eq (le_sup_left.trans xc'.le) i u with ⟨_,e⟩|wa <;>
    rcases wing_or_eq (le_sup_left.trans yc'.le) k v with ⟨_,f⟩|wb
  · have eq : t = ⊤ := (sup_idem (a:=t)).symm.trans ((congrArg₂ (· ⊔ ·) e f).trans jt)
    exact Or.inl ⟨m,x,y,c,eq ▸ d⟩
  · have eq : B = ⊤ := (sup_eq_right.mpr (e.ge.trans inf_le_right)).symm.trans jt
    have d' := make_diamond mc ((inf_comm _ _).trans xy) yc xc ((sup_comm _ _).trans xy') yc' xc'
    exact Or.inr (Or.inl ⟨m,y,x,c,t,b,d',eq ▸ wb⟩)
  · have eq : A = ⊤ := (sup_eq_left.mpr (f.ge.trans inf_le_left)).symm.trans jt
    exact Or.inr (Or.inl ⟨m,x,y,c,t,a,d,eq ▸ wa⟩)
  · exact Or.inr (Or.inr ⟨m,x,y,c,t,a,A,b,B,d,wa,wb,rfl,jt⟩)

structure Positions (L : Type) where
  hor : L → ℝ
  ht : L → ℝ

def segment (p : Positions L) (a b : L) (t u : ℝ) :=
  (a = b ∨ a ⋖ b) ∧ ∃ r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧
    t = p.ht a + r * (p.ht b - p.ht a) ∧ u = p.hor a + r * (p.hor b - p.hor a)

def straight (p : Positions L) :=
  StrictMono p.ht ∧ ∀ a b c d t u, segment p a b t u → segment p c d t u →
    a = c ∨ a = d ∨ b = c ∨ b = d

def planar (L : Type) [Lattice L] := ∃ p : Positions L, straight p

def traceBetween (p : Positions L) (a b : L) (f : ℝ → ℝ) :=
  Continuous f ∧ f (p.ht a) = p.hor a ∧ f (p.ht b) = p.hor b ∧
    ∀ t ∈ Icc (p.ht a) (p.ht b), ∃ x y, a ≤ x ∧ y ≤ b ∧ segment p x y t (f t)

noncomputable def splice (p : Positions L) (x : L) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun t => if t ≤ p.ht x then f t else g t

variable {p : Positions L} {u v w : L} {f₁ f₂ : ℝ → ℝ}

theorem traceJoin (d : straight p) (l : u ≤ v) (r : v ≤ w)
    (f : traceBetween p u v f₁) (g : traceBetween p v w f₂) :
    traceBetween p u w (splice p v f₁ f₂) := by
  refine ⟨continuous_if_le continuous_id continuous_const f.1.continuousOn g.1.continuousOn
    (fun t e => ?_),?_,?_,?_⟩
  · change t = p.ht v at e
    rw [e,f.2.2.1,g.2.1]
  · simp [splice,d.1.monotone l,f.2.1]
  · unfold splice
    split
    · next h =>
      have e := le_antisymm h (d.1.monotone r)
      rw [e,f.2.2.1,← g.2.1,← e,g.2.2.1]
    · exact g.2.2.1
  · intro t ht
    unfold splice
    split
    · next h =>
      obtain ⟨x,y,a,b,c⟩ := f.2.2.2 t ⟨ht.1,h⟩
      exact ⟨x,y,a,b.trans r,c⟩
    · next h =>
      obtain ⟨x,y,a,b,c⟩ := g.2.2.2 t ⟨le_of_not_ge h,ht.2⟩
      exact ⟨x,y,l.trans a,b,c⟩

theorem traceEdge (d : straight p) (h : u ⋖ v) : ∃ f, traceBetween p u v f := by
  let s (t : ℝ) := (t - p.ht u) / (p.ht v - p.ht u)
  have pos := sub_pos.mpr (d.1 h.1)
  refine ⟨fun t => p.hor u + s t * (p.hor v - p.hor u),?_,?_,?_,?_⟩
  · unfold s
    fun_prop
  · simp [s]
  · simp [s,div_self pos.ne']
  · intro t h'
    refine ⟨u,v,le_rfl,le_rfl,Or.inr h,s t,⟨div_nonneg (sub_nonneg.mpr h'.1) pos.le,
      (div_le_one pos).mpr (sub_le_sub h'.2 le_rfl)⟩,?_,rfl⟩
    unfold s
    rw [div_mul_cancel₀ _ pos.ne']
    ring

-- [REPAIR] No ambient top, bottom or finite cardinal is assumed.
-- Every individual closed interval is finite, including when the lattice is infinite.
def finiteIntervals (L : Type) [Lattice L] := ∀ a b : L, (Icc a b).Finite

theorem traceExist {u v : L} (hf : finiteIntervals L) (d : straight p) (h : u ≤ v) :
    ∃ f, traceBetween p u v f := by
  rcases h.eq_or_lt with e|l
  · subst v
    refine ⟨fun _ => p.hor u,continuous_const,rfl,rfl,?_⟩
    intro t ht
    exact ⟨u,u,le_rfl,le_rfl,Or.inl rfl,0,by simp,by simpa using le_antisymm ht.2 ht.1,by simp⟩
  obtain ⟨z,hz,k⟩ := ((hf u v).subset Ioc_subset_Icc_self).exists_minimal ⟨v,l,le_rfl⟩
  have c : u ⋖ z := ⟨hz.1,fun x hx xz => xz.not_ge (k ⟨hx,xz.le.trans hz.2⟩ xz.le)⟩
  obtain ⟨f,hf'⟩ := traceEdge d c
  obtain ⟨g,hg⟩ := traceExist hf d hz.2
  exact ⟨_,traceJoin d c.le hz.2 hf' hg⟩
termination_by (hf u v).toFinset.card
decreasing_by
  apply Finset.card_lt_card
  exact Set.Finite.toFinset_ssubset_toFinset.mpr
    ⟨fun _ h' => ⟨hz.1.le.trans h'.1,h'.2⟩,fun hs => hz.1.not_ge (hs ⟨le_rfl,l.le⟩).1⟩

def endpointOutside (p : Positions L) (right : Bool) (x : L) :=
  ∀ a b h, segment p a b (p.ht x) h → if right then h ≤ p.hor x else p.hor x ≤ h

def incmp (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

theorem segment_le {t z : ℝ} (h : segment p u v t z) : u ≤ v :=
  h.1.elim Eq.le CovBy.le

theorem traceVia (hf : finiteIntervals L) (d : straight p) (l : u ≤ v) (r : v ≤ w) :
    ∃ f, traceBetween p u w f ∧ ∀ t ∈ Icc (p.ht u) (p.ht w),
      ∃ a b, u ≤ a ∧ b ≤ w ∧ segment p a b t (f t) ∧ (b ≤ v ∨ v ≤ a) := by
  obtain ⟨f,h⟩ := traceExist hf d l
  obtain ⟨g,k⟩ := traceExist hf d r
  refine ⟨_,traceJoin d l r h k,?_⟩
  intro t ht
  unfold splice
  split
  · next e =>
      obtain ⟨a,b,x,y,z⟩ := h.2.2.2 t ⟨ht.1,e⟩
      exact ⟨a,b,x,y.trans r,z,Or.inl y⟩
  · next e =>
      obtain ⟨a,b,x,y,z⟩ := k.2.2.2 t ⟨le_of_not_ge e,ht.2⟩
      exact ⟨a,b,l.trans x,y,z,Or.inr x⟩

theorem crossAt {a b : ℝ} (ab : a ≤ b) (f : Continuous f₁) (g : Continuous f₂)
    (l : f₁ a ≤ f₂ a) (r : f₂ b ≤ f₁ b) :
    ∃ t ∈ Icc a b, f₁ t = f₂ t := by
  obtain ⟨t,h,e⟩ := intermediate_value_Icc ab (f.sub g).continuousOn
    (show (0 : ℝ) ∈ Icc ((f₁ - f₂) a) ((f₁ - f₂) b) from ⟨sub_nonpos.mpr l,sub_nonneg.mpr r⟩)
  exact ⟨t,h,sub_eq_zero.mp e⟩

def doubleIrr (a : L) := J a ∧ M a

theorem avoidTop (e : u ⋖ v) (n : ¬ M u) : ∃ a, u ≤ a ∧ incmp a v := by
  unfold M at n
  push Not at n
  obtain ⟨x,y,h,p',q⟩ := n
  have pick (a : L) (l : u ≤ a) (ne : a ≠ u) (r : ¬ v ≤ a) : ∃ a, u ≤ a ∧ incmp a v :=
    ⟨a,l,fun g => r (e.eq_or_eq l g |>.resolve_left ne).ge,r⟩
  by_cases k : v ≤ x
  · exact pick y (h.ge.trans inf_le_right) q (fun l => e.1.not_ge ((le_inf k l).trans h.le))
  · exact pick x (h.ge.trans inf_le_left) p' k

theorem belowCover (e : u ⋖ v) (j : J v) (l : w < v) : w ≤ u := by
  rcases e.eq_or_eq (le_sup_left (b:=w)) (sup_le e.le l.le) with eq|eq
  · exact le_sup_right.trans eq.le
  · exact False.elim ((j u w eq).elim e.1.ne l.ne)

theorem aboveCover (e : u ⋖ v) (j : M u) (l : u < w) : v ≤ w :=
  belowCover (L:=Lᵒᵈ) (v:=OrderDual.toDual u) (u:=OrderDual.toDual v)
    (w:=OrderDual.toDual w) ⟨e.1,fun _ i k => e.2 k i⟩ j l

theorem subDrawing {K : Type} [Lattice K] (f : K → L) (i : Function.Injective f)
    (m : StrictMono f) (l : ∀ x y, x ⋖ y → f x ⋖ f y) (h : planar L) : planar K := by
  obtain ⟨p,d⟩ := h
  let q : Positions K := ⟨fun x => p.hor (f x),fun x => p.ht (f x)⟩
  have lift {a b : K} {t z : ℝ} (e : segment q a b t z) : segment p (f a) (f b) t z :=
    ⟨e.1.imp (congrArg f) (l _ _),e.2⟩
  refine ⟨q,d.1.comp m,fun a b c z _ _ s g => ?_⟩
  rcases d.2 _ _ _ _ _ _ (lift s) (lift g) with e|e|e|e
  · exact Or.inl (i e)
  · exact Or.inr (Or.inl (i e))
  · exact Or.inr (Or.inr (Or.inl (i e)))
  · exact Or.inr (Or.inr (Or.inr (i e)))

theorem diamond_below (md : modularLaw L) (nd : ¬ distributive L) :
    ∃ m x y c t : L, diamond m x y c t := by
  unfold distributive at nd
  push Not at nd
  obtain ⟨z,a,b,e⟩ := nd
  let v := a ⊔ b
  have mod' : modularLaw (Iic v) := fun x y w h => Subtype.ext (md x.val y.val w.val h)
  have fail : ¬oneDist (Iic v) := by
    intro h
    have r := h ⟨a,le_sup_left⟩ ⟨b,le_sup_right⟩ rfl ⟨z ⊓ v,inf_le_right⟩
    have k : z ⊓ v = z ⊓ v ⊓ a ⊔ z ⊓ v ⊓ b := congrArg Subtype.val r
    rw [inf_assoc,inf_eq_right.mpr (show a ≤ v from le_sup_left),inf_assoc,
      inf_eq_right.mpr (show b ≤ v from le_sup_right)] at k
    exact e k
  obtain ⟨m,x,y,c,t,h⟩ : ∃ m x y c t : Iic v, diamond m x y c t := by
    rcases get_patterns mod' fail with ⟨m,x,y,c,d⟩|⟨m,x,y,c,t,_,d,_⟩|⟨m,x,y,c,t,_,_,_,_,d,_⟩
    · exact ⟨m,x,y,c,⊤,d⟩
    · exact ⟨m,x,y,c,t,d⟩
    · exact ⟨m,x,y,c,t,d⟩
  obtain ⟨_,_,l,_,_,_,r,s,g,u,w,k⟩ := h
  exact ⟨m.val,x.val,y.val,c.val,t.val,make_diamond l (congrArg Subtype.val r) (congrArg Subtype.val s)
    (congrArg Subtype.val g) (congrArg Subtype.val u) (congrArg Subtype.val w) (congrArg Subtype.val k)⟩

theorem asMod (md : modularLaw L) : IsModularLattice L := by
  constructor
  intro a c b h
  rw [inf_comm,md _ _ _ h,inf_comm b c]

theorem atom_pair {m x y : L} (a : m ⋖ x) (b : m ⋖ y) (n : x ≠ y) :
    x ⊓ y = m := by
  refine (a.eq_or_eq (le_inf a.le b.le) inf_le_left).resolve_right ?_
  intro e
  exact n ((b.eq_or_eq a.le (e.ge.trans inf_le_right)).resolve_left a.1.ne')

theorem atom_sup [IsModularLattice L] {m x y : L} (a : m ⋖ x) (b : m ⋖ y) (n : x ≠ y) :
    x ⋖ x ⊔ y := by
  rw [sup_comm]
  apply IsUpperModularLattice.covBy_sup_of_inf_covBy
  rw [atom_pair b a (Ne.symm n)]
  exact b

theorem shrink_side [IsModularLattice L] {m x y c t a : L}
    (p : m ⋖ a) (ax : a ≤ x) (xy : x ⊓ y = m) (yc : y ⊓ c = m)
    (v : y ⊔ c = t) (xt : x ≤ t) (md : modularLaw L) :
    m ⋖ (a ⊔ y) ⊓ c := by
  have ay : a ⊓ y = m := le_antisymm ((inf_le_inf_right _ ax).trans xy.le)
    (le_inf p.le (xy.ge.trans inf_le_right))
  have edge : y ⋖ a ⊔ y := IsUpperModularLattice.covBy_sup_of_inf_covBy (by rw [ay];exact p)
  have j : y ⊔ ((a ⊔ y) ⊓ c) = a ⊔ y := by
    rw [← md _ y c le_sup_right,v,inf_eq_left.mpr (sup_le (ax.trans xt) (le_sup_left.trans v.le))]
  have i : y ⊓ ((a ⊔ y) ⊓ c) = m := by
    rw [← inf_assoc,inf_eq_left.mpr (show y ≤ a ⊔ y from le_sup_right),yc]
  rw [← i]
  apply IsLowerModularLattice.inf_covBy_of_covBy_sup
  rw [j]
  exact edge

def fiveCovers (m x y z t : L) :=
  m ⋖ x ∧ m ⋖ y ∧ m ⋖ z ∧ x ⋖ t ∧ y ⋖ t ∧ z ⋖ t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem small_diamond (hf : finiteIntervals L) (md : modularLaw L) (nd : ¬ distributive L) :
    ∃ m a b e u : L, fiveCovers m a b e u := by
  have mo := asMod md
  obtain ⟨m,x,y,c,t,d⟩ := diamond_below md nd
  obtain ⟨mx,_,_,xt,_,_,xy,xc,yc,_,_,v⟩ := d
  obtain ⟨a,ha,k⟩ := ((hf m x).subset Ioc_subset_Icc_self).exists_minimal ⟨x,mx,le_rfl⟩
  have ma : m ⋖ a := ⟨ha.1,fun _ h l => l.not_ge (k ⟨h,l.le.trans ha.2⟩ l.le)⟩
  let b := (a ⊔ c) ⊓ y
  let e := (a ⊔ y) ⊓ c
  have mb : m ⋖ b := shrink_side ma ha.2 xc ((inf_comm _ _).trans yc)
    ((sup_comm _ _).trans v) xt.le md
  have me : m ⋖ e := shrink_side ma ha.2 xy yc v xt.le md
  have ab : a ≠ b := fun h => ma.1.not_ge ((le_inf ha.2 (h.le.trans inf_le_right)).trans xy.le)
  have ae : a ≠ e := fun h => ma.1.not_ge ((le_inf ha.2 (h.le.trans inf_le_right)).trans xc.le)
  have be : b ≠ e := fun h => mb.1.not_ge ((le_inf (inf_le_right (a:=a ⊔ c))
    (h.le.trans inf_le_right)).trans yc.le)
  have eq : a ⊔ b = a ⊔ e := by
    unfold b e
    rw [← md _ _ _ le_sup_left,← md (a ⊔ y) _ _ le_sup_left,inf_comm]
  refine ⟨m,a,b,e,a ⊔ b,ma,mb,me,atom_sup ma mb ab,?_,?_,ab,ae,be⟩
  · rw [sup_comm]
    exact atom_sup mb ma (Ne.symm ab)
  · rw [eq,sup_comm]
    exact atom_sup me ma (Ne.symm ae)

theorem pointSegment (p : Positions L) (a : L) : segment p a a (p.ht a) (p.hor a) :=
  ⟨Or.inl rfl,0,by simp,by simp,by simp⟩

theorem touches (d : straight p) {a b c : L}
    (s : segment p b c (p.ht a) (p.hor a)) : a = b ∨ a = c := by
  rcases d.2 _ _ _ _ _ _ (pointSegment _ _) s with e|e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inl e
  · exact Or.inr e

theorem collinearStep (d : straight p) {a b c : L}
    (e : a = c ∨ a ⋖ c) {r s : ℝ} (r0 : 0 < r) (s0 : 0 ≤ s) (sr : s ≤ r)
    (x : r * (p.ht b - p.ht a) = s * (p.ht c - p.ht a))
    (y : r * (p.hor b - p.hor a) = s * (p.hor c - p.hor a)) : b = a ∨ b = c := by
  apply touches d
  refine ⟨e,s/r,⟨div_nonneg s0 r0.le,(div_le_one r0).mpr sr⟩,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem sameTail (d : straight p) {a b c : L} {t z : ℝ}
    (s : segment p a b t z) (g : segment p a c t z) (q : p.ht a < t) : b = c := by
  obtain ⟨e,r,hr,h,k⟩ := s
  obtain ⟨f,u,hu,v,w⟩ := g
  have r0 : 0 < r := lt_of_le_of_ne hr.1 (by intro eq;rw [← eq,zero_mul,add_zero] at h;exact q.ne h.symm)
  have u0 : 0 < u := lt_of_le_of_ne hu.1 (by intro eq;rw [← eq,zero_mul,add_zero] at v;exact q.ne v.symm)
  rcases le_total u r with l|l
  · refine (collinearStep d (a:=a) (b:=b) (c:=c) f r0 hu.1 l (by linarith) (by linarith)).resolve_left ?_
    rintro rfl
    simp at h
    exact q.ne h.symm
  · symm
    refine (collinearStep d (a:=a) (b:=c) (c:=b) e u0 hr.1 l (by linarith) (by linarith)).resolve_left ?_
    rintro rfl
    simp at v
    exact q.ne v.symm

theorem sameHead (d : straight p) {a b c : L} {t z : ℝ}
    (s : segment p b a t z) (g : segment p c a t z) (q : t < p.ht a) : b = c := by
  have aux (u w : L) (e : u = a ∨ u ⋖ a) (n : w ≠ a)
      {r s : ℝ} (r0 : 0 < r) (s0 : 0 ≤ s) (l : s ≤ r)
      (x : r * (p.ht w - p.ht a) = s * (p.ht u - p.ht a))
      (y : r * (p.hor w - p.hor a) = s * (p.hor u - p.hor a)) : w = u := by
    refine (touches d (a:=w) (b:=u) (c:=a) ?_).resolve_right n
    refine ⟨e,1-s/r,⟨sub_nonneg.mpr ((div_le_one r0).mpr l),sub_le_self _ (div_nonneg s0 r0.le)⟩,?_,?_⟩
    · field_simp
      linarith
    · field_simp
      linarith
  obtain ⟨e,r,hr,h,k⟩ := s
  obtain ⟨f,u,hu,v,w⟩ := g
  have r0 : 0 < 1-r := by
    have n : r ≠ 1 := fun e => by rw [e] at h;linarith
    exact sub_pos.mpr (lt_of_le_of_ne hr.2 n)
  have u0 : 0 < 1-u := by
    have n : u ≠ 1 := fun e => by rw [e] at v;linarith
    exact sub_pos.mpr (lt_of_le_of_ne hu.2 n)
  rcases le_total (1-u) (1-r) with l|l
  · exact aux c b f (by rintro rfl;simp at h;exact q.ne h) r0 u0.le l (by linarith) (by linarith)
  · exact (aux b c e (by rintro rfl;simp at v;exact q.ne v) u0 r0.le l (by linarith) (by linarith)).symm

theorem segLevel (d : straight p) {a b : L} {t z : ℝ} (s : segment p a b t z) :
    p.ht a ≤ t ∧ t ≤ p.ht b := by
  have e := sub_nonneg.mpr (d.1.monotone (segment_le s))
  obtain ⟨_,r,h,rfl,_⟩ := s
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.1 e),by
    linarith [mul_le_of_le_one_left e h.2]⟩

structure Trail (p : Positions L) (S : Set L) (a b : L) where
  atH : ℝ → ℝ
  cont : Continuous atH
  low : atH (p.ht a) = p.hor a
  high : atH (p.ht b) = p.hor b
  passes : ∀ t ∈ Icc (p.ht a) (p.ht b), ∃ x ∈ S, ∃ y ∈ S, segment p x y t (atH t)

variable {P Q R : Set L} {a₀ a₁ a₂ a₃ : L}

theorem trailEdge (d : straight p) (e : a₀ ⋖ a₁) (h : a₀ ∈ P) (g : a₁ ∈ P) :
    Nonempty (Trail p P a₀ a₁) := by
  obtain ⟨f,c,u,v,t⟩ := traceEdge d e
  refine ⟨f,c,u,v,?_⟩
  intro r hr
  obtain ⟨a,b,ua,bv,s⟩ := t r hr
  have mem (x : L) (l : a₀ ≤ x) (k : x ≤ a₁) : x ∈ P :=
    (e.eq_or_eq l k).elim (fun q => q ▸ h) (fun q => q ▸ g)
  exact ⟨a,mem a ua ((segment_le s).trans bv),b,mem b (ua.trans (segment_le s)) bv,s⟩

noncomputable def appendTrail (d : straight p) (l : a₀ ≤ a₁) (r : a₁ ≤ a₂)
    (f : Trail p P a₀ a₁) (g : Trail p P a₁ a₂) : Trail p P a₀ a₂ where
  atH := splice p a₁ f.atH g.atH
  cont := continuous_if_le continuous_id continuous_const f.cont.continuousOn g.cont.continuousOn
    (fun t e => by change t = p.ht a₁ at e;rw [e,f.high,g.low])
  low := by simp [splice,d.1.monotone l,f.low]
  high := by
    unfold splice
    split
    · next h =>
      have e := le_antisymm h (d.1.monotone r)
      rw [e,f.high,← g.low,← e,g.high]
    · exact g.high
  passes := by
    intro t ht
    unfold splice
    split
    · next e => exact f.passes t ⟨ht.1,e⟩
    · next e => exact g.passes t ⟨le_of_not_ge e,ht.2⟩

theorem joinLevel (d : straight p) (l : a₀ ≤ a₁) (r : a₁ ≤ a₂)
    (f : Trail p P a₀ a₁) (g : Trail p P a₁ a₂) :
    (appendTrail d l r f g).atH (p.ht a₁) = p.hor a₁ := by
  simp [appendTrail,splice,f.high]

theorem disjointTrails (d : straight p) (f : Trail p P a₀ a₂) (g : Trail p Q a₀ a₂)
    (h : ∀ x ∈ P, x ∈ Q → x = a₀ ∨ x = a₂) (n : ¬ a₀ ⋖ a₂)
    {t : ℝ} (u : t ∈ Ioo (p.ht a₀) (p.ht a₂)) : f.atH t ≠ g.atH t := by
  intro eq
  have v : t ∈ Icc (p.ht a₀) (p.ht a₂) := ⟨u.1.le,u.2.le⟩
  obtain ⟨a,ha,b,hb,i⟩ := f.passes _ v
  obtain ⟨x,hx,y,hy,j⟩ := g.passes _ v
  rw [eq] at i
  have il := segLevel d i
  have jl := segLevel d j
  have lo (a : L) (aP : a ∈ P) (aQ : a ∈ Q) (al : p.ht a ≤ t) : a = a₀ :=
    (h a aP aQ).resolve_right (by rintro rfl;exact u.2.not_ge al)
  have hi (a : L) (aP : a ∈ P) (aQ : a ∈ Q) (al : t ≤ p.ht a) : a = a₂ :=
    (h a aP aQ).resolve_left (by rintro rfl;exact u.1.not_ge al)
  have both (r : a = x) (s : b = y) : False := by
    have m := lo a ha (r ▸ hx) il.1
    have k := hi b hb (s ▸ hy) il.2
    rw [m,k] at i
    exact n (i.1.resolve_left (fun e => (u.1.trans u.2).ne (congrArg _ e)))
  rcases d.2 _ _ _ _ _ _ i j with rfl|rfl|rfl|rfl
  · exact both rfl (sameTail d i j (by rw [lo _ ha hx il.1];exact u.1))
  · exact u.1.not_ge ((lo _ ha hy il.1) ▸ jl.2)
  · exact u.2.not_ge ((hi _ hb hx il.2) ▸ jl.1)
  · exact both (sameHead d i j (by rw [hi _ hb hy il.2];exact u.2)) rfl

theorem orderedTrails (d : straight p) (f : Trail p P a₀ a₂) (g : Trail p Q a₀ a₂)
    (h : ∀ x ∈ P, x ∈ Q → x = a₀ ∨ x = a₂) (n : ¬ a₀ ⋖ a₂)
    {s : ℝ} (v : s ∈ Ioo (p.ht a₀) (p.ht a₂)) (l : f.atH s ≤ g.atH s)
    {t : ℝ} (u : t ∈ Ioo (p.ht a₀) (p.ht a₂)) : f.atH t < g.atH t := by
  by_contra! k
  obtain ⟨_,q,e⟩ := isPreconnected_Ioo.intermediate_value₂ v u f.cont.continuousOn
    g.cont.continuousOn l k
  exact disjointTrails d f g h n q e

def twoStep (p : Positions L) (m x t : L) :=
  ∃ f : Trail p {m,x,t} m t, f.atH (p.ht x) = p.hor x

theorem twoStep_exists (d : straight p) {m x t : L} (e : m ⋖ x) (h : x ⋖ t) :
    twoStep p m x t := by
  obtain ⟨f⟩ := trailEdge (P:={m,x,t}) d e (by simp) (by simp)
  obtain ⟨g⟩ := trailEdge (P:={m,x,t}) d h (by simp) (by simp)
  exact ⟨_,joinLevel d e.le h.le f g⟩

theorem avoidLow (hf : finiteIntervals L) (d : straight p) {m x y z t : L}
    (e : m ⋖ x) (k : x ⋖ t) (u : m ⋖ y) (v : m ⋖ z) (xy : x ≠ y) (xz : x ≠ z)
    (f : Trail p {m,y,t} m t) (g : Trail p {m,z,t} m t)
    (lf : f.atH (p.ht x) < p.hor x) (rg : p.hor x < g.atH (p.ht x)) : J x := by
  by_contra n
  obtain ⟨b,l,bm⟩ := avoidTop (L:=Lᵒᵈ) (u:=OrderDual.toDual x) (v:=OrderDual.toDual m)
    ⟨e.1,fun _ i j => e.2 j i⟩ n
  obtain ⟨h,c,a⟩ := traceVia hf d (show m ⊓ OrderDual.ofDual b ≤ OrderDual.ofDual b from inf_le_right)
    (show OrderDual.ofDual b ≤ x from l)
  have no (w : L) (mw : m ⋖ w) (nw : x ≠ w) (q : Trail p {m,w,t} m t)
      (s : ℝ) (hs : s ∈ Icc (p.ht m) (p.ht x)) (ep : q.atH s = h s) : False := by
    obtain ⟨i,hi,j,hj,r⟩ := q.passes s ⟨hs.1,hs.2.trans (d.1.monotone k.le)⟩
    obtain ⟨i',j',_,jx,r',o⟩ := a s ⟨(d.1.monotone inf_le_left).trans hs.1,hs.2⟩
    have bad (z : L) (hz : z ∈ ({m,w,t} : Set L)) (il : i' ≤ z) (lj : z ≤ j') : False := by
      rcases hz with rfl|rfl|rfl
      · exact o.elim (fun l' => bm.1 (lj.trans l')) (fun l' => bm.2 (l'.trans il))
      · exact nw ((e.eq_or_eq mw.le (lj.trans jx)).resolve_left mw.1.ne').symm
      · exact k.1.not_ge (lj.trans jx)
    rw [ep] at r
    have u' := segment_le r'
    rcases d.2 _ _ _ _ _ _ r r' with rfl|rfl|rfl|rfl
    · exact bad _ hi le_rfl u'
    · exact bad _ hi u' le_rfl
    · exact bad _ hj le_rfl u'
    · exact bad _ hj u' le_rfl
  rcases le_total (p.hor m) (h (p.ht m)) with left|right
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone e.le) g.cont c.1 (by rwa [g.low]) (by rw [c.2.2.1];exact rg.le)
    exact no _ v xz g _ hs q
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone e.le) c.1 f.cont (by rwa [f.low]) (by rw [c.2.2.1];exact lf.le)
    exact no _ u xy f _ hs q.symm

theorem avoidHigh (hf : finiteIntervals L) (d : straight p) {m x y z t : L}
    (e : m ⋖ x) (k : x ⋖ t) (u : y ⋖ t) (v : z ⋖ t) (xy : x ≠ y) (xz : x ≠ z)
    (f : Trail p {m,y,t} m t) (g : Trail p {m,z,t} m t)
    (lf : f.atH (p.ht x) < p.hor x) (rg : p.hor x < g.atH (p.ht x)) : M x := by
  by_contra n
  obtain ⟨b,l,bm⟩ := avoidTop k n
  obtain ⟨h,c,a⟩ := traceVia hf d l (show b ≤ b ⊔ t from le_sup_left)
  have no (w : L) (mw : w ⋖ t) (nw : x ≠ w) (q : Trail p {m,w,t} m t)
      (s : ℝ) (hs : s ∈ Icc (p.ht x) (p.ht t)) (ep : q.atH s = h s) : False := by
    obtain ⟨i,hi,j,hj,r⟩ := q.passes s ⟨(d.1.monotone e.le).trans hs.1,hs.2⟩
    obtain ⟨i',j',xi,_,r',o⟩ := a s ⟨hs.1,hs.2.trans (d.1.monotone le_sup_right)⟩
    have bad (z : L) (hz : z ∈ ({m,w,t} : Set L)) (il : i' ≤ z) (lj : z ≤ j') : False := by
      rcases hz with rfl|rfl|rfl
      · exact e.1.not_ge (xi.trans il)
      · exact nw ((k.eq_or_eq (xi.trans il) mw.le).resolve_right mw.1.ne).symm
      · exact o.elim (fun l' => bm.2 (lj.trans l')) (fun l' => bm.1 (l'.trans il))
    rw [ep] at r
    have u' := segment_le r'
    rcases d.2 _ _ _ _ _ _ r r' with rfl|rfl|rfl|rfl
    · exact bad _ hi le_rfl u'
    · exact bad _ hi u' le_rfl
    · exact bad _ hj le_rfl u'
    · exact bad _ hj u' le_rfl
  rcases le_total (p.hor t) (h (p.ht t)) with left|right
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone k.le) c.1 g.cont (by rw [c.2.1];exact rg.le) (by rwa [g.high])
    exact no _ v xz g _ hs q.symm
  · obtain ⟨s,hs,q⟩ := crossAt (d.1.monotone k.le) f.cont c.1 (by rw [c.2.1];exact lf.le) (by rwa [f.high])
    exact no _ u xy f _ hs q

def eye (p : Positions L) (x : L) :=
  doubleIrr x ∧ (∀ s, ¬endpointOutside p s x) ∧ ∃ m y z t, fiveCovers m x y z t

theorem eyeMiddle (hf : finiteIntervals L) (d : straight p) {m x y z t : L}
    (e : fiveCovers m x y z t) (f : Trail p {m,y,t} m t) (g : Trail p {m,z,t} m t)
    (k : Trail p {m,x,t} m t) (kx : k.atH (p.ht x) = p.hor x)
    {s : ℝ} (u : s ∈ Ioo (p.ht m) (p.ht t)) (l : f.atH s ≤ k.atH s) (r : k.atH s ≤ g.atH s) :
    eye p x := by
  obtain ⟨a,b,c,i,j,h,xy,xz,yz⟩ := e
  have n : ¬m ⋖ t := fun e => e.2 a.1 i.1
  have hx : p.ht x ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 a.1,d.1 i.1⟩
  have left := orderedTrails d f k (by simp only [mem_insert_iff,mem_singleton_iff];grind) n u l hx
  have right := orderedTrails d k g (by simp only [mem_insert_iff,mem_singleton_iff];grind) n u r hx
  rw [kx] at left right
  refine ⟨⟨avoidLow hf d a i b c xy xz f g left right,avoidHigh hf d a i j h xy xz f g left right⟩,
    ?_,m,y,z,t,a,b,c,i,j,h,xy,xz,yz⟩
  intro s out
  cases s
  · obtain ⟨w,_,v,_,seg⟩ := f.passes _ ⟨hx.1.le,hx.2.le⟩
    exact left.not_ge (out w v _ seg)
  · obtain ⟨w,_,v,_,seg⟩ := g.passes _ ⟨hx.1.le,hx.2.le⟩
    exact right.not_ge (out w v _ seg)

-- Compare the two-edge paths at a single common height in the open interval.
noncomputable def halfway (p : Positions L) (m t : L) := (p.ht m + p.ht t)/2

noncomputable def branch (p : Positions L) (m t x : L) :=
  if h : twoStep p m x t then (Classical.choose h).atH (halfway p m t) else 0

def arms (m t : L) : Set L := {x | m ⋖ x ∧ x ⋖ t}

def bracket (p : Positions L) (m x y z t : L) :=
  fiveCovers m x y z t ∧ branch p m t y < branch p m t x ∧ branch p m t x < branch p m t z

def interiorEye (p : Positions L) (x : L) :=
  ∃ m y z t, bracket p m x y z t

theorem branch_spec (d : straight p) {m t x : L} (h : x ∈ arms m t) :
    ∃ f : Trail p {m,x,t} m t,
      f.atH (p.ht x) = p.hor x ∧ f.atH (halfway p m t) = branch p m t x := by
  have h' := twoStep_exists d h.1 h.2
  exact ⟨Classical.choose h',Classical.choose_spec h',by rw [branch,dite_eq_left h']⟩

theorem half_inside (d : straight p) {m t : L} (h : m < t) :
    halfway p m t ∈ Ioo (p.ht m) (p.ht t) := by
  have h' := d.1 h
  unfold halfway
  exact ⟨by linarith,by linarith⟩

theorem branch_inj (d : straight p) (m t : L) : Set.InjOn (branch p m t) (arms m t) := by
  intro x hx y hy e
  obtain ⟨f,_,hf⟩ := branch_spec d hx
  obtain ⟨g,_,hg⟩ := branch_spec d hy
  by_contra hn
  have nc : ¬m ⋖ t := fun h => h.2 hx.1.1 hx.2.1
  have hm := half_inside d (hx.1.1.trans hx.2.1)
  exact disjointTrails d f g (by simp only [mem_insert_iff,mem_singleton_iff];grind)
    nc hm (hf.trans (e.trans hg.symm))

theorem eye_of_bracket (hf : finiteIntervals L) (d : straight p) {m x y z t : L}
    (b : bracket p m x y z t) : eye p x := by
  obtain ⟨⟨a,i,j,k,l,r,xy,xz,yz⟩,hl,hr⟩ := b
  obtain ⟨f,_,hfy⟩ := branch_spec d (show y ∈ arms m t from ⟨i,l⟩)
  obtain ⟨g,_,hfz⟩ := branch_spec d (show z ∈ arms m t from ⟨j,r⟩)
  obtain ⟨q,hqx,hq⟩ := branch_spec d (show x ∈ arms m t from ⟨a,k⟩)
  exact eyeMiddle hf d ⟨a,i,j,k,l,r,xy,xz,yz⟩ f g q hqx
    (half_inside d (a.1.trans k.1)) (by rw [hfy,hq];exact hl.le) (by rw [hq,hfz];exact hr.le)

theorem eye_of_interior (hf : finiteIntervals L) (d : straight p) {x : L} (h : interiorEye p x) :
    eye p x := by
  obtain ⟨_,_,_,_,hb⟩ := h
  exact eye_of_bracket hf d hb

theorem three_force_eye (d : straight p) {m x y z t : L} (c : fiveCovers m x y z t) :
    interiorEye p x ∨ interiorEye p y ∨ interiorEye p z := by
  obtain ⟨a,b,c,i,j,k,xy,xz,yz⟩ := c
  have f := branch_inj d m t
  have x' : x ∈ arms m t := ⟨a,i⟩
  have y' : y ∈ arms m t := ⟨b,j⟩
  have z' : z ∈ arms m t := ⟨c,k⟩
  have nx := mt (f x' y') xy
  have ny := mt (f x' z') xz
  have nz := mt (f y' z') yz
  rcases lt_or_gt_of_ne nx with r|r
  · rcases lt_or_gt_of_ne nz with s|s
    · exact .inr (.inl ⟨m,x,z,t,⟨b,a,c,j,i,k,xy.symm,yz,xz⟩,r,s⟩)
    rcases lt_or_gt_of_ne ny with v|v
    · exact .inr (.inr ⟨m,x,y,t,⟨c,a,b,k,i,j,xz.symm,yz.symm,xy⟩,v,s⟩)
    exact .inl ⟨m,z,y,t,⟨a,c,b,i,k,j,xz,xy,yz.symm⟩,v,r⟩
  rcases lt_or_gt_of_ne ny with s|s
  · exact .inl ⟨m,y,z,t,⟨a,b,c,i,j,k,xy,xz,yz⟩,r,s⟩
  rcases lt_or_gt_of_ne nz with v|v
  · exact .inr (.inr ⟨m,y,x,t,⟨c,b,a,k,j,i,yz.symm,xz.symm,xy.symm⟩,v,s⟩)
  exact .inr (.inl ⟨m,z,x,t,⟨b,c,a,j,k,i,yz,xy.symm,xz.symm⟩,v,r⟩)

-- The retained sublattice keeps exactly the two outer arms of each thickened square.
def retained (p : Positions L) : Set L := {x | ¬interiorEye p x}

theorem unique_ends {m t a b x : L} (h : doubleIrr x)
    (hx : x ∈ arms m t) (hx' : x ∈ arms a b) : a = m ∧ b = t :=
  ⟨le_antisymm (belowCover hx.1 h.1 hx'.1.1) (belowCover hx'.1 h.1 hx.1.1),
   le_antisymm (aboveCover hx'.2 h.2 hx.2.1) (aboveCover hx.2 h.2 hx'.2.1)⟩

theorem extreme_retained (hf : finiteIntervals L) (d : straight p) {m t x : L}
    (hx : x ∈ arms m t)
    (hex : (∀ y ∈ arms m t, branch p m t x ≤ branch p m t y) ∨
           (∀ y ∈ arms m t, branch p m t y ≤ branch p m t x)) : x ∈ retained p := by
  intro hi
  have h := (eye_of_interior hf d hi).1
  obtain ⟨a,y,z,b,⟨u,v,w,i,j,k,_⟩,hl,hr⟩ := hi
  obtain ⟨rfl,rfl⟩ := unique_ends h hx (show x ∈ arms a b from ⟨u,i⟩)
  exact hex.elim (fun l => hl.not_ge (l y ⟨v,j⟩)) (fun r => hr.not_ge (r z ⟨w,k⟩))

theorem ends_retained (hf : finiteIntervals L) (d : straight p) {m t x y : L}
    (hx : x ∈ arms m t) (hy : y ∈ arms m t) (hne : x ≠ y) :
    m ∈ retained p ∧ t ∈ retained p := by
  constructor
  · intro h
    have e := (eye_of_interior hf d h).1.2 x y (atom_pair hx.1 hy.1 hne)
    exact e.elim hx.1.1.ne' hy.1.1.ne'
  intro h
  have e : x ⊔ y = t :=
    atom_pair (L := Lᵒᵈ) (m := OrderDual.toDual t) (x := OrderDual.toDual x)
      (y := OrderDual.toDual y) ⟨hx.2.1,fun _ g f => hx.2.2 f g⟩
      ⟨hy.2.1,fun _ g f => hy.2.2 f g⟩ hne
  exact ((eye_of_interior hf d h).1.1 x y e).elim hx.2.1.ne hy.2.1.ne

theorem permanent_square (hf : finiteIntervals L) (d : straight p) {x : L} (h : interiorEye p x) :
    ∃ m y z t, bracket p m x y z t ∧ m ∈ retained p ∧ y ∈ retained p ∧
      z ∈ retained p ∧ t ∈ retained p := by
  obtain ⟨m,y,z,t,⟨a,b,c,i,j,k,xy,_,_⟩,l,r⟩ := h
  have hA : (arms m t).Finite := (hf m t).subset fun _ g => ⟨g.1.le,g.2.le⟩
  have hN : (arms m t).Nonempty := ⟨x,a,i⟩
  obtain ⟨s,hs,hmin⟩ := Set.exists_min_image (arms m t) (branch p m t) hA hN
  obtain ⟨u,hu,hmax⟩ := Set.exists_max_image (arms m t) (branch p m t) hA hN
  have sl := (hmin y ⟨b,j⟩).trans_lt l
  have ur := r.trans_le (hmax z ⟨c,k⟩)
  have xs : x ≠ s := fun e => sl.ne (congrArg (branch p m t) e.symm)
  have xu : x ≠ u := fun e => ur.ne (congrArg (branch p m t) e)
  have su : s ≠ u := fun e => (sl.trans ur).ne (congrArg (branch p m t) e)
  have he := ends_retained hf d (show x ∈ arms m t from ⟨a,i⟩) ⟨b,j⟩ xy
  exact ⟨m,s,u,t,⟨⟨a,hs.1,hu.1,i,hs.2,hu.2,xs,xu,su⟩,sl,ur⟩,he.1,
    extreme_retained hf d hs (.inl hmin),extreme_retained hf d hu (.inr hmax),he.2⟩

theorem two_retained (d : straight p) {m t y z : L} (hy : y ∈ arms m t) (hz : z ∈ arms m t)
    (hne : y ≠ z) (ry : y ∈ retained p) (rz : z ∈ retained p) {u : L}
    (hu : u ∈ arms m t) (ru : u ∈ retained p) : u = y ∨ u = z := by
  by_contra! hn
  have h := three_force_eye d
    (show fiveCovers m u y z t from ⟨hu.1,hy.1,hz.1,hu.2,hy.2,hz.2,hn.1,hn.2,hne⟩)
  exact h.elim ru (fun e => e.elim ry rz)

-- Each intermediate carrier is formed inside the original lattice; no quotient is taken.
def stage (hf : finiteIntervals L) (d : straight p) (E : Set L) : Sublattice L where
  carrier := retained p ∪ E
  supClosed' := by
    intro i hi j hj
    by_contra hn
    have hh : interiorEye p (i ⊔ j) := by
      by_contra hn'
      exact hn (.inl hn')
    rcases (eye_of_interior hf d hh).1.1 i j rfl with h|h
    · exact hn (h ▸ hi)
    exact hn (h ▸ hj)
  infClosed' := by
    intro i hi j hj
    by_contra hn
    have hh : interiorEye p (i ⊓ j) := by
      by_contra hn'
      exact hn (.inl hn')
    rcases (eye_of_interior hf d hh).1.2 i j rfl with h|h
    · exact hn (h ▸ hi)
    exact hn (h ▸ hj)

def baseLayer (hf : finiteIntervals L) (d : straight p) := stage hf d ∅

def drawing (p : Positions L) (S : Sublattice L) : Positions S :=
  ⟨fun x => p.hor x.val,fun x => p.ht x.val⟩

theorem in_stage {hf : finiteIntervals L} {d : straight p} {E : Set L} {x : L} :
    x ∈ stage hf d E ↔ x ∈ retained p ∨ x ∈ E := Iff.rfl

theorem in_base {hf : finiteIntervals L} {d : straight p} {x : L} :
    x ∈ baseLayer hf d ↔ x ∈ retained p := by
  rw [baseLayer,in_stage]
  simp

theorem intervals_sub (hf : finiteIntervals L) (S : Sublattice L) : finiteIntervals S := by
  intro a b
  exact Set.Finite.of_injOn (f := (Subtype.val : S → L))
    (s := Icc a b) (t := Icc a.val b.val) (fun _ h => h) Subtype.val_injective.injOn (hf _ _)

theorem modular_sub (md : modularLaw L) (S : Sublattice L) : modularLaw S :=
  fun a b c h => Subtype.ext (md a.val b.val c.val h)

theorem covering_sub {S : Sublattice L} {a b : S} (h : a.val ⋖ b.val) : a ⋖ b :=
  ⟨h.1,fun z u v => h.2 (c := z.val) u v⟩

theorem inherited_covers (hf : finiteIntervals L) (d : straight p) {S : Sublattice L}
    (hs : retained p ⊆ S) (a b : S) : a ⋖ b ↔ a.val ⋖ b.val := by
  refine ⟨fun c => ⟨c.1,?_⟩,covering_sub⟩
  intro x l r
  by_cases hx : x ∈ S
  · exact c.2 (c := (⟨x,hx⟩ : S)) l r
  have h : interiorEye p x := by
    by_contra hn
    exact hx (hs hn)
  obtain ⟨m,y,z,t,⟨⟨i,j,_,k,g,_⟩,_⟩,_,hy,_⟩ := permanent_square hf d h
  have h' := (eye_of_interior hf d h).1
  have left := (belowCover i h'.1 l).trans_lt j.1
  have right := g.1.trans_le (aboveCover k h'.2 r)
  exact c.2 (c := (⟨y,hs hy⟩ : S)) left right

theorem drawing_sub (hf : finiteIntervals L) (d : straight p) {S : Sublattice L}
    (hs : retained p ⊆ S) : straight (drawing p S) := by
  have lift {a b : S} {s u : ℝ} (g : segment (drawing p S) a b s u) :
      segment p a.val b.val s u :=
    ⟨g.1.imp (congrArg Subtype.val) (inherited_covers hf d hs a b).mp,g.2⟩
  refine ⟨fun _ _ h => d.1 h,?_⟩
  intro a b c e t u i j
  rcases d.2 _ _ _ _ _ _ (lift i) (lift j) with q|q|q|q
  · exact .inl (Subtype.ext q)
  · exact .inr (.inl (Subtype.ext q))
  · exact .inr (.inr (.inl (Subtype.ext q)))
  exact .inr (.inr (.inr (Subtype.ext q)))

theorem base_distributive (hf : finiteIntervals L) (d : straight p) (md : modularLaw L) :
    distributive (baseLayer hf d) := by
  by_contra hn
  obtain ⟨m,x,y,z,t,a,b,c,i,j,k,xy,xz,yz⟩ :=
    small_diamond (intervals_sub hf _) (modular_sub md _) hn
  have hc := inherited_covers hf d (S := baseLayer hf d) (fun _ h => in_base.mpr h)
  have h := three_force_eye d (show fiveCovers m.val x.val y.val z.val t.val from
    ⟨(hc _ _).mp a,(hc _ _).mp b,(hc _ _).mp c,(hc _ _).mp i,(hc _ _).mp j,(hc _ _).mp k,
      fun e => xy (Subtype.ext e),fun e => xz (Subtype.ext e),fun e => yz (Subtype.ext e)⟩)
  exact h.elim (in_base.mp x.property) (fun g => g.elim (in_base.mp y.property) (in_base.mp z.property))

theorem arms_fill (md : modularLaw L) {m t x : L} (hx : x ∈ arms m t) :
    Ioo m t = arms m t := by
  have mo := asMod md
  ext z
  refine ⟨?_,fun h => ⟨h.1.1,h.2.1⟩⟩
  rintro ⟨l,r⟩
  by_cases he : z = x
  · exact he.symm ▸ hx
  have hi : x ⊓ z = m := by
    refine (hx.1.eq_or_eq (le_inf hx.1.le l.le) inf_le_left).resolve_right fun h => ?_
    exact he ((hx.2.eq_or_eq (h.ge.trans inf_le_right) r.le).resolve_right r.ne)
  have hs : x ⊔ z = t := by
    refine (hx.2.eq_or_eq le_sup_left (sup_le hx.2.le r.le)).resolve_left fun h => ?_
    exact he ((hx.1.eq_or_eq l.le (le_sup_right.trans h.le)).resolve_left l.ne')
  constructor
  · rw [← hi]
    apply IsLowerModularLattice.inf_covBy_of_covBy_sup
    rw [hs]
    exact hx.2
  rw [← hs]
  apply IsUpperModularLattice.covBy_sup_of_inf_covBy
  rw [hi]
  exact hx.1

theorem base_square (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    {x : L} (h : interiorEye p x) :
    ∃ m y z t, bracket p m x y z t ∧ m ∈ baseLayer hf d ∧ t ∈ baseLayer hf d ∧
      Ioo m t ∩ (baseLayer hf d : Set L) = {y,z} := by
  obtain ⟨m,y,z,t,hb,hm,hy,hz,ht⟩ := permanent_square hf d h
  refine ⟨m,y,z,t,hb,in_base.mpr hm,in_base.mpr ht,?_⟩
  obtain ⟨⟨i,j,k,a,b,c,_,_,yz⟩,_⟩ := hb
  rw [arms_fill md (show x ∈ arms m t from ⟨i,a⟩)]
  ext u
  rw [mem_inter_iff,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hu,ru⟩
    exact two_retained d ⟨j,b⟩ ⟨k,c⟩ yz hy hz hu (in_base.mp ru)
  rintro (rfl|rfl)
  · exact ⟨⟨j,b⟩,in_base.mpr hy⟩
  exact ⟨⟨k,c⟩,in_base.mpr hz⟩

-- The two permanent side paths certify interiority in every intermediate drawing.
theorem segment_inside {S : Sublattice L} {a b : L} {s r : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (h : segment p a b s r) :
    segment (drawing p S) ⟨a,ha⟩ ⟨b,hb⟩ s r :=
  ⟨h.1.imp (fun e => Subtype.ext e) (fun e => covering_sub e),h.2⟩

theorem within_side {S : Sublattice L} {m t x y : L}
    (hm : m ∈ S) (ht : t ∈ S) (hx : x ∈ S) (hy : y ∈ S) {side : Bool}
    (o : endpointOutside (drawing p S) side ⟨x,hx⟩)
    (f : Trail p {m,y,t} m t) (h : p.ht x ∈ Icc (p.ht m) (p.ht t)) :
    if side then f.atH (p.ht x) ≤ p.hor x else p.hor x ≤ f.atH (p.ht x) := by
  obtain ⟨a,ha,b,hb,g⟩ := f.passes _ h
  have sub : ({m,y,t} : Set L) ⊆ S := by
    intro q hq
    rcases hq with rfl|rfl|h'
    · exact hm
    · exact hy
    exact (mem_singleton_iff.mp h').symm ▸ ht
  exact o _ _ _ (segment_inside (sub ha) (sub hb) g)

theorem still_an_eye (hf : finiteIntervals L) (d : straight p) {S : Sublattice L}
    (hs : retained p ⊆ S) {x : L} (h : interiorEye p x) (hx : x ∈ S) :
    eye (drawing p S) ⟨x,hx⟩ := by
  obtain ⟨m,y,z,t,⟨⟨a,b,c,i,j,k,xy,xz,yz⟩,l,r⟩,hm,hy,hz,ht⟩ := permanent_square hf d h
  have irr := (eye_of_interior hf d h).1
  refine ⟨⟨?_,?_⟩,?_,⟨m,hs hm⟩,⟨y,hs hy⟩,⟨z,hs hz⟩,⟨t,hs ht⟩,
    covering_sub a,covering_sub b,covering_sub c,covering_sub i,covering_sub j,covering_sub k,
    fun e => xy (congrArg Subtype.val e),fun e => xz (congrArg Subtype.val e),
    fun e => yz (congrArg Subtype.val e)⟩
  · intro u v eq
    exact (irr.1 u.val v.val (congrArg Subtype.val eq)).imp Subtype.ext Subtype.ext
  · intro u v eq
    exact (irr.2 u.val v.val (congrArg Subtype.val eq)).imp Subtype.ext Subtype.ext
  intro side o
  obtain ⟨f,_,hfy⟩ := branch_spec d (show y ∈ arms m t from ⟨b,j⟩)
  obtain ⟨g,_,hfz⟩ := branch_spec d (show z ∈ arms m t from ⟨c,k⟩)
  obtain ⟨q,hqx,hq⟩ := branch_spec d (show x ∈ arms m t from ⟨a,i⟩)
  have h₀ := half_inside d (a.1.trans i.1)
  have h₁ : p.ht x ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 a.1,d.1 i.1⟩
  have h₂ : p.ht x ∈ Icc (p.ht m) (p.ht t) := ⟨h₁.1.le,h₁.2.le⟩
  have hnc : ¬m ⋖ t := fun h' => h'.2 a.1 i.1
  cases side
  · have hlt := orderedTrails d f q (by simp only [mem_insert_iff,mem_singleton_iff];grind)
      hnc h₀ (by rw [hfy,hq];exact l.le) h₁
    rw [hqx] at hlt
    exact hlt.not_ge (within_side (hs hm) (hs ht) hx (hs hy) o f h₂)
  have hlt := orderedTrails d q g (by simp only [mem_insert_iff,mem_singleton_iff];grind)
    hnc h₀ (by rw [hq,hfz];exact r.le) h₁
  rw [hqx] at hlt
  exact hlt.not_ge (within_side (hs hm) (hs ht) hx (hs hz) o g h₂)

-- M_n as a genuine interval with exactly n middle points. Every distinct pair
-- of middle points has meet m and join t, and both bounding edges are covers.
def diamondInterval (S : Sublattice L) (m t : L) (F : Finset L) : Prop :=
  m ∈ S ∧ t ∈ S ∧ 2 ≤ F.card ∧ (F : Set L) = Ioo m t ∩ (S : Set L) ∧
  (∀ a ∈ F, m ⋖ a ∧ a ⋖ t) ∧
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a ⊓ b = m ∧ a ⊔ b = t

theorem diamond_shape (md : modularLaw L) {S : Sublattice L} {m t y z : L}
    (hm : m ∈ S) (ht : t ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ay : y ∈ arms m t) (az : z ∈ arms m t) (ne : y ≠ z)
    {F : Finset L} (hF : (F : Set L) = Ioo m t ∩ (S : Set L)) :
    diamondInterval S m t F := by
  have hA : (F : Set L) = arms m t ∩ (S : Set L) := by rw [hF,arms_fill md ay]
  have subset : ({y,z} : Finset L) ⊆ F := by
    intro i hi
    change i ∈ (F : Set L)
    rw [hA]
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact ⟨ay,hy⟩
    rw [Finset.mem_singleton.mp h]
    exact ⟨az,hz⟩
  have hcard : 2 ≤ F.card := by simpa [ne] using Finset.card_le_card subset
  have hmid (i) (hi : i ∈ F) : i ∈ arms m t :=
    (show i ∈ arms m t ∩ (S : Set L) by rw [← hA];exact hi).1
  refine ⟨hm,ht,hcard,hF,hmid,?_⟩
  intro a ha b hb h
  obtain ⟨ia,ja⟩ := hmid a ha
  obtain ⟨ib,jb⟩ := hmid b hb
  exact ⟨atom_pair ia ib h,atom_pair (L := Lᵒᵈ) (m := OrderDual.toDual t)
    (x := OrderDual.toDual a) (y := OrderDual.toDual b)
    ⟨ja.1,fun _ g f => ja.2 f g⟩ ⟨jb.1,fun _ g f => jb.2 f g⟩ h⟩

theorem insertion_intervals (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    {S T : Sublattice L} (hs : retained p ⊆ S) {x : L} (hx : x ∉ S)
    (step : (T : Set L) = insert x (S : Set L)) :
    ∃ (m y z t : L) (F : Finset L), bracket p m x y z t ∧
      diamondInterval (baseLayer hf d) m t {y,z} ∧
      diamondInterval S m t F ∧ diamondInterval T m t (insert x F) ∧
      (insert x F).card = F.card + 1 ∧
      (∀ a ∈ S, (a < x ↔ a ≤ m) ∧ (x < a ↔ t ≤ a)) := by
  have h : interiorEye p x := by
    by_contra hn
    exact hx (hs hn)
  obtain ⟨m,y,z,t,b,hm,ht,hb⟩ := base_square hf d md h
  have keep := b
  obtain ⟨⟨a,i,j,k,l,r,_,_,yz⟩,_⟩ := b
  have hy : y ∈ baseLayer hf d := (show y ∈ Ioo m t ∩ (baseLayer hf d : Set L)
    by rw [hb];simp).2
  have hz : z ∈ baseLayer hf d := (show z ∈ Ioo m t ∩ (baseLayer hf d : Set L)
    by rw [hb];simp).2
  have s : (baseLayer hf d : Set L) ⊆ S := fun _ he => hs (in_base.mp he)
  have s' : (S : Set L) ⊆ T := by rw [step];exact Set.subset_insert _ _
  have hF : (Ioo m t ∩ (S : Set L)).Finite :=
    (hf m t).subset fun _ e => ⟨e.1.1.le,e.1.2.le⟩
  let F := hF.toFinset
  have eqF : (F : Set L) = Ioo m t ∩ (S : Set L) := hF.coe_toFinset
  have hn : x ∉ F := fun e => hx (show x ∈ Ioo m t ∩ (S : Set L) by rw [← eqF];exact e).2
  have eqF' : ((insert x F : Finset L) : Set L) = Ioo m t ∩ (T : Set L) := by
    rw [Finset.coe_insert,eqF,step]
    ext u
    simp only [mem_insert_iff,mem_inter_iff]
    exact ⟨fun e => e.elim (fun e' => ⟨e'.symm ▸ ⟨a.1,k.1⟩,.inl e'⟩)
      (fun h' => ⟨h'.1,.inr h'.2⟩),fun e => e.2.elim Or.inl (fun e' => .inr ⟨e.1,e'⟩)⟩
  refine ⟨m,y,z,t,F,keep,diamond_shape md hm ht hy hz ⟨i,l⟩ ⟨j,r⟩ yz (by rw [hb];simp),
    diamond_shape md (s hm) (s ht) (s hy) (s hz) ⟨i,l⟩ ⟨j,r⟩ yz eqF,
    diamond_shape md (s' (s hm)) (s' (s ht)) (s' (s hy)) (s' (s hz)) ⟨i,l⟩ ⟨j,r⟩ yz eqF',
    Finset.card_insert_of_notMem hn,?_⟩
  intro u _
  have irr := (eye_of_interior hf d h).1
  exact ⟨⟨belowCover a irr.1,fun q => q.trans_lt a.1⟩,
    ⟨aboveCover k irr.2,fun q => k.1.trans_le q⟩⟩

-- Each step goes forward from S to T. The original square in B remains visible.
def eyeStep (p : Positions L) (B S T : Sublattice L) (x : L) :=
  B ≤ S ∧ S ≤ T ∧ x ∉ S ∧ (T : Set L) = insert x (S : Set L) ∧
  straight (drawing p S) ∧ straight (drawing p T) ∧ modularLaw S ∧ modularLaw T ∧
  (∀ a b : S, a ⋖ b ↔ a.val ⋖ b.val) ∧ (∀ a b : T, a ⋖ b ↔ a.val ⋖ b.val) ∧
  (∃ hx : x ∈ T, eye (drawing p T) ⟨x,hx⟩) ∧
  ∃ (m y z t : L) (F : Finset L), bracket p m x y z t ∧
    diamondInterval B m t {y,z} ∧ diamondInterval S m t F ∧
    diamondInterval T m t (insert x F) ∧ (insert x F).card = F.card + 1 ∧
    (∀ a ∈ S, (a < x ↔ a ≤ m) ∧ (x < a ↔ t ≤ a))

def buildEyes (p : Positions L) (B : Sublattice L) : ℕ → Sublattice L → Prop
  | 0,T => T = B
  | n+1,T => ∃ (S : Sublattice L) (x : L), buildEyes p B n S ∧ eyeStep p B S T x

theorem add_one (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    {S T : Sublattice L} (hs : baseLayer hf d ≤ S) {x : L} (hx : x ∉ S)
    (step : (T : Set L) = insert x (S : Set L)) : eyeStep p (baseLayer hf d) S T x := by
  have s : retained p ⊆ S := fun _ h => hs (in_base.mpr h)
  have st : (S : Set L) ⊆ T := by rw [step];exact Set.subset_insert _ _
  have t := s.trans st
  have hu : x ∈ T := by rw [← SetLike.mem_coe,step];exact Set.mem_insert x _
  have h : interiorEye p x := by
    by_contra hn
    exact hx (s hn)
  exact ⟨hs,st,hx,step,drawing_sub hf d s,drawing_sub hf d t,modular_sub md S,modular_sub md T,
    inherited_covers hf d s,inherited_covers hf d t,⟨hu,still_an_eye hf d t h hu⟩,
    insertion_intervals hf d md s hx step⟩

theorem build_finite (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    (F : Finset L) (hF : ∀ i ∈ F, i ∉ baseLayer hf d) :
    buildEyes p (baseLayer hf d) F.card (stage hf d F) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,buildEyes,Finset.coe_empty]
    rfl
  | @insert x F hx ih =>
    have hs : baseLayer hf d ≤ stage hf d F :=
      fun _ h => in_stage.mpr (.inl (in_base.mp h))
    have he : x ∉ stage hf d F := by
      intro e
      rcases in_stage.mp e with h|h
      · exact hF x (Finset.mem_insert_self _ _) (in_base.mpr h)
      exact hx h
    rw [Finset.card_insert_of_notMem hx,buildEyes]
    refine ⟨stage hf d F,x,ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)),add_one hf d md hs he ?_⟩
    ext a
    change a ∈ stage hf d (↑(insert x F : Finset L)) ↔ a ∈ insert x ((stage hf d F) : Set L)
    rw [in_stage,Set.mem_insert_iff]
    change _ ↔ a = x ∨ a ∈ stage hf d F
    rw [in_stage,Finset.coe_insert,Set.mem_insert_iff]
    tauto

theorem build_diff {B T : Sublattice L} {n : ℕ} (h : buildEyes p B n T) :
    ∃ F : Finset L, (F : Set L) = (T : Set L) \ (B : Set L) ∧ F.card = n := by
  induction n generalizing T with
  | zero =>
    rw [buildEyes] at h
    subst T
    exact ⟨∅,by simp,rfl⟩
  | succ n ih =>
    rw [buildEyes] at h
    obtain ⟨S,x,h,bs,_,hx,s,_⟩ := h
    obtain ⟨F,hF,hc⟩ := ih h
    have he : x ∉ F := by
      intro e
      exact hx (show x ∈ (S : Set L) \ (B : Set L) by rw [← hF];exact e).1
    have hb : x ∉ B := fun g => hx (bs g)
    refine ⟨insert x F,?_,by rw [Finset.card_insert_of_notMem he,hc]⟩
    rw [Finset.coe_insert,hF,s]
    ext u
    simp only [mem_insert_iff,mem_sdiff]
    constructor
    · rintro (rfl|⟨h₁,h₂⟩)
      · exact ⟨.inl rfl,hb⟩
      exact ⟨.inr h₁,h₂⟩
    exact fun h' => h'.1.elim Or.inl (fun v => .inr ⟨v,h'.2⟩)

theorem build_exactly (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    {T : Sublattice L} (hT : baseLayer hf d ≤ T) (n : ℕ) :
    buildEyes p (baseLayer hf d) n T ↔
      ∃ F : Finset L, (F : Set L) = (T : Set L) \ (baseLayer hf d : Set L) ∧ F.card = n := by
  refine ⟨build_diff,?_⟩
  rintro ⟨F,hF,rfl⟩
  have he : ∀ i ∈ F, i ∉ baseLayer hf d := by
    intro i hi
    exact (show i ∈ (T : Set L) \ (baseLayer hf d : Set L) by rw [← hF];exact hi).2
  have hs : stage hf d F = T := by
    apply Sublattice.ext
    intro a
    rw [in_stage,hF,mem_sdiff]
    constructor
    · exact fun h => h.elim (fun k => hT (in_base.mpr k)) And.left
    intro ha
    by_cases hb : a ∈ baseLayer hf d
    · exact .inl (in_base.mp hb)
    exact .inr ⟨ha,hb⟩
  rw [← hs]
  exact build_finite hf d md F he

def reachableStage (p : Positions L) (B T : Sublattice L) := ∃ n, buildEyes p B n T

theorem starts_at_base {B T : Sublattice L} {n : ℕ} (h : buildEyes p B n T) : B ≤ T := by
  cases n with
  | zero => rw [buildEyes] at h;exact h.ge
  | succ n =>
    rw [buildEyes] at h
    obtain ⟨_,_,_,hs,ht,_⟩ := h
    exact hs.trans ht

theorem exact_stage (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    (T : Sublattice L) (n : ℕ) :
    buildEyes p (baseLayer hf d) n T ↔ baseLayer hf d ≤ T ∧
      ∃ F : Finset L, (F : Set L) = (T : Set L) \ (baseLayer hf d : Set L) ∧ F.card = n :=
  ⟨fun h => ⟨starts_at_base h,build_diff h⟩,fun h => (build_exactly hf d md h.1 n).mpr h.2⟩

theorem stage_iff_finite (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    (T : Sublattice L) : reachableStage p (baseLayer hf d) T ↔
      baseLayer hf d ≤ T ∧ ((T : Set L) \ (baseLayer hf d : Set L)).Finite := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨l,F,g,_⟩ := (exact_stage hf d md T n).mp h
    exact ⟨l,g ▸ F.finite_toSet⟩
  rintro ⟨l,f⟩
  exact ⟨f.toFinset.card,(exact_stage hf d md T _).mpr ⟨l,f.toFinset,f.coe_toFinset,rfl⟩⟩

theorem stage_contains (hf : finiteIntervals L) (d : straight p) (md : modularLaw L)
    {E : Set L} (hE : E.Finite) :
    ∃ T : Sublattice L, reachableStage p (baseLayer hf d) T ∧
      (T : Set L) = (baseLayer hf d : Set L) ∪ E := by
  have he : (stage hf d E : Set L) = (baseLayer hf d : Set L) ∪ E := by
    ext x
    exact in_stage.trans (or_congr in_base.symm Iff.rfl)
  refine ⟨stage hf d E,(stage_iff_finite hf d md _).mpr ⟨?_,?_⟩,he⟩
  · exact fun _ h => in_stage.mpr (.inl (in_base.mp h))
  rw [he]
  exact hE.subset fun _ h => h.1.resolve_left h.2

theorem stage_directed (hf : finiteIntervals L) (d : straight p) (md : modularLaw L) :
    DirectedOn (· ≤ ·) {T : Sublattice L | reachableStage p (baseLayer hf d) T} := by
  intro S hS T hT
  have s := ((stage_iff_finite hf d md S).mp hS).2
  have t := ((stage_iff_finite hf d md T).mp hT).2
  obtain ⟨U,hU,he⟩ := stage_contains hf d md (s.union t)
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    change x ∈ (U : Set L)
    rw [he]
    by_cases h : x ∈ baseLayer hf d
    · exact .inl h
    exact .inr (.inl ⟨hx,h⟩)
  intro x hx
  change x ∈ (U : Set L)
  rw [he]
  by_cases h : x ∈ baseLayer hf d
  · exact .inl h
  exact .inr (.inr ⟨hx,h⟩)

theorem base_nontrivial [Nontrivial L] (hf : finiteIntervals L) (d : straight p) :
    Nontrivial (baseLayer hf d) := by
  by_cases h : ∃ x : L, interiorEye p x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨_,y,z,_,⟨⟨_,_,_,_,_,_,_,_,hne⟩,_⟩,_,hy,hz,_⟩ := permanent_square hf d hx
    exact ⟨⟨y,in_base.mpr hy⟩,⟨z,in_base.mpr hz⟩,fun e => hne (congrArg Subtype.val e)⟩
  obtain ⟨x,y,hxy⟩ := exists_pair_ne L
  have hs (z : L) : z ∈ baseLayer hf d := in_base.mpr (fun hn => h ⟨z,hn⟩)
  exact ⟨⟨x,hs x⟩,⟨y,hs y⟩,fun e => hxy (congrArg Subtype.val e)⟩

-- [REPAIR] In the infinite extension the whole lattice is a directed union of
-- stages obtained from a fixed distributive base by finitely many actual insertions.
-- A single finite list suffices exactly when only finitely many points are missing.
def eyeConstruction (p : Positions L) (B : Sublattice L) :=
  straight p ∧ Nontrivial B ∧ (B : Set L) = retained p ∧
  distributive B ∧ straight (drawing p B) ∧
  (∀ S : Sublattice L, B ≤ S → straight (drawing p S) ∧ modularLaw S ∧
    (∀ a b : S, a ⋖ b ↔ a.val ⋖ b.val) ∧
    (∀ x : L, ∀ hx : x ∈ S, x ∉ B → eye (drawing p S) ⟨x,hx⟩)) ∧
  (∀ S T : Sublattice L, B ≤ S → ∀ x ∉ S, (T : Set L) = insert x (S : Set L) →
    eyeStep p B S T x) ∧
  (∀ T : Sublattice L, ∀ n, buildEyes p B n T ↔
    B ≤ T ∧ ∃ F : Finset L, (F : Set L) = (T : Set L) \ (B : Set L) ∧ F.card = n) ∧
  (∀ E : Set L, E.Finite → ∃ T : Sublattice L, reachableStage p B T ∧
    (T : Set L) = (B : Set L) ∪ E) ∧
  DirectedOn (· ≤ ·) {T : Sublattice L | reachableStage p B T} ∧
  (⋃ T ∈ {T : Sublattice L | reachableStage p B T}, (T : Set L)) = univ ∧
  (reachableStage p B ⊤ ↔ (B : Set L)ᶜ.Finite)

theorem construct_eyes [Nontrivial L] (hf : finiteIntervals L) (d : straight p) (md : modularLaw L) :
    eyeConstruction p (baseLayer hf d) := by
  have hb : (baseLayer hf d : Set L) = retained p := Set.ext fun _ => in_base
  refine ⟨d,base_nontrivial hf d,hb,base_distributive hf d md,
    drawing_sub hf d (S := baseLayer hf d) hb.ge,?_,?_,exact_stage hf d md,
    fun _ h => stage_contains hf d md h,stage_directed hf d md,?_,?_⟩
  · intro S hs
    have hS : retained p ⊆ S := fun _ h => hs (in_base.mpr h)
    refine ⟨drawing_sub hf d hS,modular_sub md S,inherited_covers hf d hS,?_⟩
    intro x hx hn
    apply still_an_eye hf d hS _ hx
    by_contra h
    exact hn (in_base.mpr h)
  · exact fun _ _ hs _ hx h => add_one hf d md hs hx h
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨T,hT,e⟩ := stage_contains hf d md (Set.finite_singleton x)
    exact Set.mem_iUnion₂.mpr ⟨T,hT,by rw [e];exact .inr rfl⟩
  rw [stage_iff_finite hf d md,Sublattice.coe_top,
    show univ \ (baseLayer hf d : Set L) = (baseLayer hf d : Set L)ᶜ by ext; simp]
  exact and_iff_right le_top

-- [REPAIR] The first clause covers the entire finite setting of Section 5.
-- The second allows infinite and unbounded lattices with finite closed intervals.
-- [REPAIR] L104,L622,L637,L640-642. L640 does not repeat the word finite.
-- The first implication uses the finite §5 scope announced in L622 and
-- L104's two-element minimum. It supplies an actual finite sequence,
-- not merely a list of deletions or the rectangular case of L724.
-- [ADDITION] The second implication treats all lattices with finite
-- closed intervals, even infinite and unbounded ones, and works in
-- EVERY given straight planar drawing. No finite global construction
-- is inferred solely from local finiteness.
-- [ADDITION] In both implications eyeConstruction chooses the retained
-- base by keeping the extreme branches in each thick square. Every
-- intermediate sublattice containing this base inherits the drawing,
-- modular law and covers, and its added elements remain eyes. A step
-- gives all comparisons with old points and the exact diamond sizes.
-- The eyes may be inserted in any order. A target is reached in n steps
-- exactly when it extends the base by n elements. Any finite batch may
-- be added. The finite stages are directed with union the whole lattice.
-- The whole lattice is a finite stage iff the complement of the base
-- is finite. These stronger conclusions are proved here, not asserted
-- as separate claims of the paper or used as extra premises on L.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [Nontrivial L], planar L → modularLaw L →
    (Finite L → ∃ (p : Positions L) (B : Sublattice L) (n : ℕ),
      eyeConstruction p B ∧ Finite B ∧ buildEyes p B n ⊤) ∧
    (finiteIntervals L → ∀ p : Positions L, straight p →
      ∃ B : Sublattice L, eyeConstruction p B)

theorem prove_claim_1 : claim_1 := by
  rintro L _ _ ⟨q,d⟩ md
  constructor
  · intro h
    let _ : Finite L := h
    have hf : finiteIntervals L := fun _ _ => Set.toFinite _
    have hfull : reachableStage q (baseLayer hf d) ⊤ :=
      (stage_iff_finite hf d md _).mpr ⟨le_top,Set.toFinite _⟩
    obtain ⟨n,hn⟩ := hfull
    exact ⟨q,baseLayer hf d,n,construct_eyes hf d md,inferInstance,hn⟩
  exact fun hf _ ds => ⟨_,construct_eyes hf ds md⟩

end Audit.A10790
