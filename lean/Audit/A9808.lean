import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9808

open Set
open scoped Classical

variable {L : Type} [Lattice L]

def modularLaw (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q

def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)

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

def endpointOutside (p : Positions L) (right : Bool) (x : L) :=
  ∀ a b h, segment p a b (p.ht x) h → if right then h ≤ p.hor x else p.hor x ≤ h

def satChain [BoundedOrder L] (S : Set L) :=
  ⊥ ∈ S ∧ ⊤ ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → ¬z < y) → x ⋖ y)

def boundary [BoundedOrder L] (p : Positions L) (right : Bool) (S : Set L) :=
  satChain S ∧ ∀ x ∈ S, endpointOutside p right x

def incmp (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

theorem segment_le {t z : ℝ} (h : segment p u v t z) : u ≤ v :=
  h.1.elim Eq.le CovBy.le

theorem crossAt {a b : ℝ} (ab : a ≤ b) (f : Continuous f₁) (g : Continuous f₂)
    (l : f₁ a ≤ f₂ a) (r : f₂ b ≤ f₁ b) :
    ∃ t ∈ Icc a b, f₁ t = f₂ t := by
  obtain ⟨t,h,e⟩ := intermediate_value_Icc ab (f.sub g).continuousOn
    (show (0 : ℝ) ∈ Icc ((f₁ - f₂) a) ((f₁ - f₂) b) from ⟨sub_nonpos.mpr l,sub_nonneg.mpr r⟩)
  exact ⟨t,h,sub_eq_zero.mp e⟩

def doubleIrr (a : L) := J a ∧ M a

theorem distMod (d : distributive L) : modularLaw L := by
  intro a b c e
  rw [d,inf_eq_right.mpr e]

def joinPrime (b : L) := ∀ x y, b ≤ x ⊔ y → b ≤ x ∨ b ≤ y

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

def tripleStep (p : Positions L) (m a b t : L) :=
  ∃ f : Trail p {m,a,b,t} m t, f.atH (p.ht a) = p.hor a ∧ f.atH (p.ht b) = p.hor b

theorem tripleStep_exists (d : straight p) {m a b t : L} (i : m ⋖ a) (j : a ⋖ b) (k : b ⋖ t) :
    tripleStep p m a b t := by
  obtain ⟨f⟩ := trailEdge (P:={m,a,b,t}) d i (by simp) (by simp)
  obtain ⟨g⟩ := trailEdge (P:={m,a,b,t}) d j (by simp) (by simp)
  obtain ⟨h⟩ := trailEdge (P:={m,a,b,t}) d k (by simp) (by simp)
  refine ⟨appendTrail d (i.le.trans j.le) k.le (appendTrail d i.le j.le f g) h,?_,
    joinLevel d _ _ _ _⟩
  change splice p b _ _ _ = _
  rw [splice,ite_eq_left (d.1.monotone j.le),joinLevel]

theorem routeBarrier (d : straight p) {m t x y : L} (g : Trail p P m t)
    (e : x ⋖ y) (nx : x ∉ P) (ny : y ∉ P) (l : m ≤ x) (r : y ≤ t)
    (f : (p.hor x ≤ g.atH (p.ht x) ∧ g.atH (p.ht y) ≤ p.hor y) ∨
      (g.atH (p.ht x) ≤ p.hor x ∧ p.hor y ≤ g.atH (p.ht y))) : False := by
  obtain ⟨q⟩ := trailEdge (P:={x,y}) d e (by simp) (by simp)
  obtain ⟨s,hs,h⟩ : ∃ s ∈ Icc (p.ht x) (p.ht y), q.atH s = g.atH s := by
    rw [← q.low,← q.high] at f
    rcases f with ⟨a,b⟩|⟨a,b⟩
    · exact crossAt (d.1.monotone e.le) q.cont g.cont a b
    · obtain ⟨s,u,v⟩ := crossAt (d.1.monotone e.le) g.cont q.cont a b
      exact ⟨s,u,v.symm⟩
  obtain ⟨a,ha,b,hb,j⟩ := q.passes s hs
  obtain ⟨u,hu,v,hv,k⟩ := g.passes s ⟨(d.1.monotone l).trans hs.1,hs.2.trans (d.1.monotone r)⟩
  rw [h] at j
  have bad (w : L) (r : w ∈ ({x,y} : Set L)) : w ∉ P := by
    rcases r with rfl|rfl
    · exact nx
    · exact ny
  rcases d.2 _ _ _ _ _ _ j k with rfl|rfl|rfl|rfl
  · exact bad _ ha hu
  · exact bad _ ha hv
  · exact bad _ hb hu
  · exact bad _ hb hv

theorem cutAcross (d : straight p) {m t x y : L} (g : Trail p P m t)
    (f : Trail p Q m t) (h : Trail p R m t)
    (ql : ∀ w ∈ Q, w ∈ P → w = m ∨ w = t)
    (rl : ∀ w ∈ R, w ∈ P → w = m ∨ w = t)
    (e : x ⋖ y) (l : m < x) (r : y < t) (xh : x ∈ Q) (yh : y ∈ R)
    (a : f.atH (p.ht x) = p.hor x) (b : h.atH (p.ht y) = p.hor y)
    {s : ℝ} (hs : s ∈ Ioo (p.ht m) (p.ht t))
    (mid : (f.atH s ≤ g.atH s ∧ g.atH s ≤ h.atH s) ∨
      (h.atH s ≤ g.atH s ∧ g.atH s ≤ f.atH s)) : False := by
  have xt := e.1.trans r
  have my := l.trans e.1
  have n : ¬m ⋖ t := fun v => v.2 l xt
  have vx : p.ht x ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 l,d.1 xt⟩
  have vy : p.ht y ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 my,d.1 r⟩
  refine routeBarrier d g e (fun i => (ql _ xh i).elim l.ne' xt.ne)
    (fun i => (rl _ yh i).elim my.ne' r.ne) l.le r.le ?_
  rw [← a,← b]
  rcases mid with ⟨u,v⟩|⟨u,v⟩
  · exact Or.inl ⟨(orderedTrails d f g ql n hs u vx).le,
      (orderedTrails d g h (fun _ i j => rl _ j i) n hs v vy).le⟩
  · exact Or.inr ⟨(orderedTrails d g f (fun _ i j => ql _ j i) n hs v vx).le,
      (orderedTrails d h g rl n hs u vy).le⟩

theorem disjointSteps {m a b x y t : L} (ma : m ⋖ a) (mb : m ⋖ b)
    (i : a ⋖ x) (j : b ⋖ y) (ab : a ≠ b) (xy : x ≠ y) :
    ∀ w ∈ ({m,a,x,t} : Set L), w ∈ ({m,b,y,t} : Set L) → w = m ∨ w = t := by
  have ay : a ≠ y := by rintro rfl;exact ma.2 mb.1 j.1
  have bx : b ≠ x := by rintro rfl;exact mb.2 ma.1 i.1
  simp only [mem_insert_iff,mem_singleton_iff]
  grind

theorem noCube (d : straight p) {m a b c x y z t : L}
    (ma : m ⋖ a) (mb : m ⋖ b) (mc : m ⋖ c) (ax : a ⋖ x) (by' : b ⋖ y) (cz : c ⋖ z)
    (xt : x ⋖ t) (yt : y ⋖ t) (zt : z ⋖ t) (az : a ⋖ z) (bx : b ⋖ x) (cy : c ⋖ y)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    False := by
  obtain ⟨f,fa,fx⟩ := tripleStep_exists d ma ax xt
  obtain ⟨g,gb,gy⟩ := tripleStep_exists d mb by' yt
  obtain ⟨h,hc,hz⟩ := tripleStep_exists d mc cz zt
  let s := p.ht a
  have u : s ∈ Ioo (p.ht m) (p.ht t) := ⟨d.1 ma.1,d.1 (ax.1.trans xt.1)⟩
  have fg := disjointSteps (t:=t) ma mb ax by' ab xy
  have gh := disjointSteps (t:=t) mb mc by' cz bc yz
  have hf := disjointSteps (t:=t) mc ma cz ax ca zx
  have cutg := cutAcross d g f h fg (fun _ i j => gh _ j i) az ma.1 zt.1 (by simp) (by simp) fa hz u
  have cuth := cutAcross d h g f gh (fun _ i j => hf _ j i) bx mb.1 xt.1 (by simp) (by simp) gb fx u
  have cutf := cutAcross d f h g hf (fun _ i j => fg _ j i) cy mc.1 yt.1 (by simp) (by simp) hc gy u
  rcases le_total (f.atH s) (g.atH s) with l|l
  · rcases le_total (g.atH s) (h.atH s) with v|v
    · exact cutg (Or.inl ⟨l,v⟩)
    rcases le_total (h.atH s) (f.atH s) with w|w
    · exact cutf (Or.inl ⟨w,l⟩)
    · exact cuth (Or.inr ⟨w,v⟩)
  · rcases le_total (f.atH s) (h.atH s) with v|v
    · exact cutf (Or.inr ⟨l,v⟩)
    rcases le_total (g.atH s) (h.atH s) with w|w
    · exact cuth (Or.inl ⟨w,v⟩)
    · exact cutg (Or.inr ⟨w,l⟩)

theorem Jprime (h : distributive L) (k : J u) : joinPrime u := by
  intro a b e
  have g := (h u a b).symm.trans (inf_eq_left.mpr e)
  exact (k _ _ g).imp (fun r => r.ge.trans inf_le_right) (fun r => r.ge.trans inf_le_right)

theorem finishCube [IsModularLattice L] {m a b c : L} (cm : m ⋖ c) (am : m ⋖ a)
    (n : ¬c ≤ a ⊔ b) : a ⊔ b ⋖ a ⊔ b ⊔ c := by
  rw [sup_comm (a ⊔ b)]
  apply IsUpperModularLattice.covBy_sup_of_inf_covBy
  have e := cm.eq_or_eq (le_inf cm.le (am.le.trans (le_sup_left (b:=b)))) inf_le_left
  rw [e.resolve_right (fun f => n (f.ge.trans inf_le_right))]
  exact cm

theorem Jwidth [Finite L] [OrderBot L] (g : planar L) (d : distributive L)
    {a b c : L} (ja : J a) (jb : J b) (jc : J c)
    (ab : incmp a b) (bc : incmp b c) (ca : incmp c a) : False := by
  obtain ⟨p,h⟩ := g
  have mo := asMod (distMod d)
  let P := ({a,b,c} : Set L)
  let Q := {u : L | ∀ v ∈ P, ¬v ≤ u}
  have start : ⊥ ∈ Q := by
    intro v i f
    rcases i with rfl|rfl|rfl
    · exact ab.1 (f.trans bot_le)
    · exact bc.1 (f.trans bot_le)
    · exact ca.1 (f.trans bot_le)
  obtain ⟨m,k,w⟩ := (toFinite Q).exists_maximal ⟨⊥,start⟩
  have primes (v : L) (i : v ∈ P) : joinPrime v := by
    rcases i with rfl|rfl|rfl
    · exact Jprime d ja
    · exact Jprime d jb
    · exact Jprime d jc
  have eqs (v x : L) (i : v ∈ P) (j : x ∈ P) (l : v ≤ x) : v = x := by
    unfold incmp at *
    simp only [P,mem_insert_iff,mem_singleton_iff] at i j
    grind
  have arms (v : L) (i : v ∈ P) : m ⋖ m ⊔ v := by
    refine ⟨lt_of_le_not_ge le_sup_left (fun f => k v i (le_sup_right.trans f)),?_⟩
    intro y l r
    apply l.not_ge
    refine w ?_ l.le
    intro x j e
    have h := ((primes _ j) _ _ (e.trans r.le)).resolve_left (k x j)
    rw [eqs _ _ j i h] at e
    exact r.not_ge (sup_le l.le e)
  have gap3 (v x y : L) (i : v ∈ P) (l : ¬v ≤ x) (r : ¬v ≤ y) :
      ¬m ⊔ v ≤ (m ⊔ x) ⊔ (m ⊔ y) := by
    intro e
    have q := primes _ i
    exact (q _ _ (le_sup_right.trans e)).elim
      (fun u => (q _ _ u).elim (k _ i) l) (fun u => (q _ _ u).elim (k _ i) r)
  have ma := arms a (by simp [P])
  have mb := arms b (by simp [P])
  have mc := arms c (by simp [P])
  have u := gap3 a b c (by simp [P]) ab.1 ca.2
  have v := gap3 b c a (by simp [P]) bc.1 ab.2
  have r := gap3 c a b (by simp [P]) ca.1 bc.2
  have i : m ⊔ a ≠ m ⊔ b := fun e => u (e.le.trans le_sup_left)
  have j : m ⊔ b ≠ m ⊔ c := fun e => v (e.le.trans le_sup_left)
  have o : m ⊔ c ≠ m ⊔ a := fun e => r (e.le.trans le_sup_left)
  have right {a b : L} (x : m ⋖ a) (y : m ⋖ b) (n : a ≠ b) : b ⋖ a ⊔ b := by
    rw [sup_comm]
    exact atom_sup y x n.symm
  refine noCube h ma mb mc (atom_sup ma mb i) (atom_sup mb mc j) (atom_sup mc ma o)
    (finishCube mc ma r) ?_ ?_ (right mc ma o) (right ma mb i) (right mb mc j) i j o ?_ ?_ ?_
  · convert finishCube ma mb u using 1
    ac_rfl
  · convert finishCube mb mc v using 1
    ac_rfl
  · exact fun e => u (le_sup_left.trans e.le)
  · exact fun e => v (le_sup_left.trans e.le)
  · exact fun e => r (le_sup_left.trans e.le)

def orderedSet (A : Set L) := ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x

def thinSet (A : Set L) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, incmp a b → incmp b c → incmp c a → False

def twoLines (S : Set L) :=
  ∃ A B : Set L, orderedSet A ∧ orderedSet B ∧ S = A ∪ B

theorem orientLines {S : Set L} (h : twoLines S) (a b : L) (i : a ∈ S) (j : b ∈ S)
    (n : incmp a b) :
    ∃ A B : Set L, orderedSet A ∧ orderedSet B ∧ S = A ∪ B ∧ a ∈ A ∧ b ∈ B := by
  obtain ⟨A,B,p',q,rfl⟩ := h
  rcases i with i|i <;> rcases j with j|j
  · exact False.elim ((p' _ i _ j).elim n.1 n.2)
  · exact ⟨A,B,p',q,rfl,i,j⟩
  · exact ⟨B,A,q,p',union_comm _ _,i,j⟩
  · exact False.elim ((q _ i _ j).elim n.1 n.2)

def downPair (a b : L) : Set L := {x | x ≤ a ∨ x ≤ b}

def upPair (a b : L) : Set L := {x | a ≤ x ∨ b ≤ x}

theorem linkLines {a b : L} {A B : Set L} (n : incmp a b) (p' : orderedSet A) (q : orderedSet B)
    (u : a ∈ A) (v : a ∈ B) (l : A ⊆ downPair a b) (r : B ⊆ upPair a b) :
    orderedSet (A ∪ B) := by
  have cross (x : L) (hx : x ∈ A) (y : L) (hy : y ∈ B) : x ≤ y := by
    have i := (l hx).elim id (fun xb => (p' x hx a u).resolve_right (fun z => n.1 (z.trans xb)))
    have j := (r hy).elim id (fun by' => (q a v y hy).resolve_right (fun z => n.2 (by'.trans z)))
    exact i.trans j
  intro x hx y hy
  rcases hx with h|h <;> rcases hy with k|k
  · exact p' _ h _ k
  · exact Or.inl (cross _ h _ k)
  · exact Or.inr (cross _ k _ h)
  · exact q _ h _ k

theorem thin_two [Finite L] (S : Set L) (w : thinSet S) : twoLines S := by
  rcases S.eq_empty_or_nonempty with e|hn
  · subst S
    exact ⟨∅,∅,by simp [orderedSet],by simp [orderedSet],by simp⟩
  by_cases c : ∀ a ∈ S, ∀ b ∈ S, incmp a b → S ⊆ downPair a b ∨ S ⊆ upPair a b
  · obtain ⟨u,hu,f⟩ := (toFinite S).exists_minimal hn
    obtain ⟨v,hv,g⟩ := (toFinite (S ∩ Ici u)).exists_maximal ⟨u,hu,le_rfl⟩
    have l : u ≤ v := hv.2
    refine ⟨{u,v},S \ {u,v},?_,?_,?_⟩
    · intro x h y i
      rcases h with rfl|rfl <;> rcases i with rfl|rfl <;> first | exact Or.inl le_rfl | exact Or.inl l | exact Or.inr l
    · rintro x ⟨i,n⟩ y ⟨j,m⟩
      by_contra! fail
      have lo (x : L) (p' : x ∈ S) (r : x ∉ ({u,v} : Set L)) (q : x ≤ u) : False :=
        r (Or.inl (le_antisymm q (f p' q)))
      have hi (x : L) (p' : x ∈ S) (r : x ∉ ({u,v} : Set L)) (q : v ≤ x) : False :=
        r (Or.inr (le_antisymm (g ⟨p',l.trans q⟩ q) q))
      exact (c _ i _ j fail).elim (fun z => (z hv.1).elim (hi _ i n) (hi _ j m))
        (fun z => (z hu).elim (lo _ i n) (lo _ j m))
    · exact (union_sdiff_cancel (show ({u,v} : Set L) ⊆ S from
        insert_subset hu (singleton_subset_iff.mpr hv.1))).symm
  push Not at c
  obtain ⟨a,ha,b,hb,n,lo,hi⟩ := c
  let D := S ∩ downPair a b
  let U := S ∩ upPair a b
  have sub (s : Set L) : thinSet (S ∩ s) :=
    fun _ x _ y _ z => w _ x.1 _ y.1 _ z.1
  have dl : D.ncard < S.ncard := ncard_lt_ncard ⟨inter_subset_left,fun l => lo (l.trans inter_subset_right)⟩
  have ul : U.ncard < S.ncard := ncard_lt_ncard ⟨inter_subset_left,fun l => hi (l.trans inter_subset_right)⟩
  obtain ⟨A,B,l,k,ed,i,j⟩ := orientLines (thin_two D (sub _)) a b
    ⟨ha,Or.inl le_rfl⟩ ⟨hb,Or.inr le_rfl⟩ n
  obtain ⟨E,F,r,t,eu,x,y⟩ := orientLines (thin_two U (sub _)) a b
    ⟨ha,Or.inl le_rfl⟩ ⟨hb,Or.inr le_rfl⟩ n
  have ld : A ∪ B ⊆ downPair a b := ed ▸ inter_subset_right
  have lu : E ∪ F ⊆ upPair a b := eu ▸ inter_subset_right
  have cov : S = D ∪ U := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset inter_subset_left inter_subset_left)
    by_contra h
    have f : incmp b z :=
      ⟨fun l => h (Or.inr ⟨hz,Or.inr l⟩),fun l => h (Or.inl ⟨hz,Or.inr l⟩)⟩
    exact w _ ha _ hb _ hz n f ⟨fun l => h (Or.inl ⟨hz,Or.inl l⟩),fun l => h (Or.inr ⟨hz,Or.inl l⟩)⟩
  refine ⟨A ∪ E,B ∪ F,linkLines n l r i x (subset_union_left.trans ld) (subset_union_left.trans lu),
    linkLines (a:=b) (b:=a) ⟨n.2,n.1⟩ k t j y (fun _ h => (ld (Or.inr h)).symm)
      (fun _ h => (lu (Or.inr h)).symm),?_⟩
  rw [cov,ed,eu]
  ac_rfl
termination_by S.ncard
decreasing_by all_goals assumption

theorem Jtest [Finite L] [OrderBot L] (x y : L)
    (h : ∀ a, J a → a ≠ ⊥ → a ≤ x → a ≤ y) : x ≤ y := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases k : x = ⊥
    · exact k.le.trans bot_le
    by_cases r : J x
    · exact h _ r k le_rfl
    unfold J at r
    push Not at r
    obtain ⟨a,b,e,m,n⟩ := r
    have l := le_sup_left.trans e.le
    have u := le_sup_right.trans e.le
    exact e.ge.trans (sup_le
      (ih a (lt_of_le_of_ne l m) (fun v j i q => h v j i (q.trans l)))
      (ih b (lt_of_le_of_ne u n) (fun v j i q => h v j i (q.trans u))))

theorem fullLines {S : Set L} (s : S.Nonempty) (t : twoLines S) :
    ∃ A B : Set L, A.Nonempty ∧ B.Nonempty ∧ orderedSet A ∧ orderedSet B ∧ S = A ∪ B := by
  obtain ⟨A,B,p',q,rfl⟩ := t
  rcases A.eq_empty_or_nonempty with a|a
  · subst A
    rw [empty_union] at s ⊢
    exact ⟨B,B,s,s,q,q,by simp⟩
  rcases B.eq_empty_or_nonempty with b|b
  · subst B
    rw [union_empty]
    exact ⟨A,A,a,a,p',p',by simp⟩
  exact ⟨A,B,a,b,p',q,rfl⟩

def shade (A : Set L) (x : L) := A ∩ Iic x

theorem shade_cmp (g : orderedSet P) (x y : L) : shade P x ⊆ shade P y ∨ shade P y ⊆ shade P x := by
  by_contra! h
  obtain ⟨i,hi,ki⟩ := not_subset.mp h.1
  obtain ⟨j,hj,kj⟩ := not_subset.mp h.2
  rcases g _ hi.1 _ hj.1 with e|e
  · exact ki ⟨hi.1,e.trans hj.2⟩
  · exact kj ⟨hj.1,e.trans hi.2⟩

theorem shade_le [Finite L] (g : orderedSet P) (x y : L) :
    (shade P x).ncard ≤ (shade P y).ncard ↔ shade P x ⊆ shade P y := by
  refine ⟨fun h => ?_,fun l => ncard_le_ncard l⟩
  by_contra n
  exact h.not_gt (ncard_lt_ncard ⟨(shade_cmp g x y).resolve_left n,n⟩)

theorem axisMap [Finite L] [BoundedOrder L] (A : Set L) (n : A.Nonempty)
    (ne : ∀ a ∈ A, a ≠ ⊥) (t : orderedSet A) :
    ∃ (k : ℕ) (f : L → Fin k), 2 ≤ k ∧ Function.Surjective f ∧
    ∀ x y, f x ≤ f y ↔ shade A x ⊆ shade A y := by
  let c : L → ℕ := fun x => (shade A x).ncard
  let R := range c
  have s : Finite R := (finite_range c).to_subtype
  let _ := Fintype.ofFinite R
  let e := (Fintype.orderIsoFinOfCardEq R rfl).symm
  let f : L → Fin (Fintype.card R) := fun x => e ⟨c x,mem_range_self _⟩
  have cmp (x y : L) : f x ≤ f y ↔ shade A x ⊆ shade A y :=
    e.le_iff_le.trans (shade_le t x y)
  refine ⟨_,f,?_,?_,cmp⟩
  · obtain ⟨a,ha⟩ := n
    have bad : ¬ f a ≤ f ⊥ := fun l =>
      ne a ha (le_bot_iff.mp (((cmp _ _).mp l) (show a ∈ shade A a from ⟨ha,le_rfl⟩)).2)
    have lt := lt_of_not_ge bad
    omega
  · intro y
    obtain ⟨⟨w,x,ex⟩,rfl⟩ := e.surjective y
    exact ⟨x,congrArg e (Subtype.ext ex)⟩

theorem axisMeet {k : ℕ} (f : L → Fin k)
    (cmp : ∀ x y, f x ≤ f y ↔ shade P x ⊆ shade P y)
    (x y : L) : f (x ⊓ y) = f x ⊓ f y := by
  refine le_antisymm (le_inf ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 inf_le_left⟩)
    ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 inf_le_right⟩)) ?_
  rcases le_total (f x) (f y) with e|e
  · apply le_trans inf_le_left
    exact (cmp _ _).mpr (fun a h => ⟨h.1,le_inf h.2 (((cmp x y).mp e) h).2⟩)
  · apply le_trans inf_le_right
    exact (cmp _ _).mpr (fun a h => ⟨h.1,le_inf (((cmp y x).mp e) h).2 h.2⟩)

def frame {k l : ℕ} (W : Set (Fin k × Fin l)) :=
  (∀ x, ∃ y, (x,y) ∈ W) ∧ (∀ y, ∃ x, (x,y) ∈ W) ∧
  ∀ x ∈ W, ∀ y ∈ W, x ⊓ y ∈ W ∧ x ⊔ y ∈ W

theorem axisJoin {k : ℕ} (f : L → Fin k)
    (cmp : ∀ x y, f x ≤ f y ↔ shade P x ⊆ shade P y)
    (pr : ∀ a ∈ P, joinPrime a) (x y : L) : f (x ⊔ y) = f x ⊔ f y := by
  refine le_antisymm ?_ (sup_le ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 le_sup_left⟩)
    ((cmp _ _).mpr fun _ h => ⟨h.1,le_trans h.2 le_sup_right⟩))
  rcases le_total (f x) (f y) with e|e
  · apply le_trans _ le_sup_right
    exact (cmp _ _).mpr (fun a h => (pr a h.1 _ _ h.2).elim
      (fun l => (cmp x y).mp e ⟨h.1,l⟩) (fun l => ⟨h.1,l⟩))
  · apply le_trans _ le_sup_left
    exact (cmp _ _).mpr (fun a h => (pr a h.1 _ _ h.2).elim
      (fun l => ⟨h.1,l⟩) (fun l => (cmp y x).mp e ⟨h.1,l⟩))

theorem mesh_of_planar [Finite L] [BoundedOrder L] [Nontrivial L] (h : planar L) (d : distributive L) :
    ∃ (k l : ℕ) (V : Set (Fin k × Fin l)), 2 ≤ k ∧ 2 ≤ l ∧ frame V ∧ Nonempty (L ≃o V) := by
  let S := {a : L | J a ∧ a ≠ ⊥}
  have t : thinSet S := fun _ ha _ hb _ hc => Jwidth h d ha.1 hb.1 hc.1
  have ne : S.Nonempty := by
    by_contra n
    exact bot_lt_top.not_ge (Jtest (⊤:L) ⊥ fun a j i _ => (n ⟨a,j,i⟩).elim)
  obtain ⟨A,B,na,nb,ca,cb,r⟩ := fullLines ne (thin_two S t)
  have aS : A ⊆ S := by rw [r];exact subset_union_left
  have bS : B ⊆ S := by rw [r];exact subset_union_right
  obtain ⟨k,f,k2,sf,u⟩ := axisMap A na (fun _ a => (aS a).2) ca
  obtain ⟨l,g,l2,sg,v⟩ := axisMap B nb (fun _ b => (bS b).2) cb
  let F : L → Fin k × Fin l := fun x => (f x,g x)
  have em (x y : L) : F x ≤ F y ↔ x ≤ y := by
    refine ⟨fun e => Jtest _ _ ?_,fun e => ⟨(u _ _).mpr (fun _ q => ⟨q.1,le_trans q.2 e⟩),
      (v _ _).mpr (fun _ q => ⟨q.1,le_trans q.2 e⟩)⟩⟩
    intro a j i w
    have ab : a ∈ A ∪ B := r ▸ (show a ∈ S from ⟨j,i⟩)
    rcases ab with ac|bc
    · exact ((u x y).mp e.1 ⟨ac,w⟩).2
    · exact ((v x y).mp e.2 ⟨bc,w⟩).2
  refine ⟨k,l,range F,k2,l2,⟨?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,rfl⟩ := sf i
    exact ⟨g x,x,rfl⟩
  · intro i
    obtain ⟨x,rfl⟩ := sg i
    exact ⟨f x,x,rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨⟨x ⊓ y,Prod.ext (axisMeet f u x y) (axisMeet g v x y)⟩,
      ⟨x ⊔ y,Prod.ext (axisJoin f u (fun _ a => Jprime d (aS a).1) x y)
        (axisJoin g v (fun _ a => Jprime d (bS a).1) x y)⟩⟩
  · refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
      (fun x => (⟨F x,mem_range_self x⟩ : range F)) em) ?_⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩

abbrev Board (k l : ℕ) := Fin k × Fin l

variable {k l : ℕ}

def farther (x y : Board k l) := x.1 ≤ y.1 ∧ y.2 ≤ x.2

def missing (E : Set (Board k l)) := {x | ¬∃ y ∈ E, farther x y}

theorem missing_eq {E : Set (Board k l)} (h : frame E) :
    E = {x | x ∉ missing E ∧ x.swap ∉ missing (Prod.swap '' E)} := by
  ext x
  refine ⟨fun hx => ⟨fun m => m ⟨x,hx,le_rfl,le_rfl⟩,
    fun m => m ⟨x.swap,⟨x,hx,rfl⟩,le_rfl,le_rfl⟩⟩,fun ⟨a,b⟩ => ?_⟩
  obtain ⟨y,hy,i,j⟩ := not_not.mp a
  obtain ⟨_,⟨z,hz,rfl⟩,u,v⟩ := not_not.mp b
  change x.2 ≤ z.2 at u
  change z.1 ≤ x.1 at v
  obtain ⟨s,hs⟩ := h.1 x.1
  obtain ⟨t,ht⟩ := h.2.1 x.2
  have e : ((x.1,s) ⊓ y) ⊔ ((t,x.2) ⊓ z) = x := by
    apply Prod.ext
    · change x.1 ⊓ y.1 ⊔ t ⊓ z.1 = x.1
      rw [inf_eq_left.mpr i,sup_eq_left.mpr (inf_le_right.trans v)]
    · change s ⊓ y.2 ⊔ x.2 ⊓ z.2 = x.2
      rw [inf_eq_left.mpr u,sup_eq_right.mpr (inf_le_right.trans j)]
  exact e ▸ (h.2.2 _ (h.2.2 _ hs _ hy).1 _ (h.2.2 _ ht _ hz).1).2

variable [NeZero k] [NeZero l]

def isCut (A : Set (Board k l)) :=
  (⊥,⊤) ∉ A ∧ ∀ x ∈ A, ∀ y, farther x y → y ∈ A

theorem missing_cut {E : Set (Board k l)} (h : E.Nonempty) : isCut (missing E) := by
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := h
    exact fun m => m ⟨x,hx,bot_le,le_top⟩
  · rintro x a y b ⟨z,c,d⟩
    exact a ⟨z,c,b.1.trans d.1,d.2.trans b.2⟩

variable {A : Set (Board k l)} {hA : isCut A}

def Rem (_ : isCut A) := {x : Board k l // x ∉ A}

instance remOrder : PartialOrder (Rem hA) := inferInstanceAs (PartialOrder {x : Board k l // x ∉ A})

theorem remJoin (x y : Rem hA) : x.val ⊔ y.val ∉ A := by
  intro e
  rcases le_total x.val.1 y.val.1 with l'|l'
  · exact y.property (hA.2 _ e _ ⟨sup_le l' le_rfl,le_sup_right⟩)
  · exact x.property (hA.2 _ e _ ⟨sup_le le_rfl l',le_sup_left⟩)

theorem remMeet (x y : Rem hA) : x.val ⊓ y.val ∉ A := by
  intro e
  rcases le_total x.val.2 y.val.2 with l'|l'
  · exact x.property (hA.2 _ e _ ⟨inf_le_left,le_inf le_rfl l'⟩)
  · exact y.property (hA.2 _ e _ ⟨inf_le_right,le_inf l' le_rfl⟩)

noncomputable instance remLat : Lattice (Rem hA) where
  sup x y := ⟨x.val ⊔ y.val,remJoin x y⟩
  inf x y := ⟨x.val ⊓ y.val,remMeet x y⟩
  le_sup_left x y := @le_sup_left (Board k l) _ x.val y.val
  le_sup_right x y := @le_sup_right (Board k l) _ x.val y.val
  sup_le x y z := @sup_le (Board k l) _ x.val y.val z.val
  inf_le_left x y := @inf_le_left (Board k l) _ x.val y.val
  inf_le_right x y := @inf_le_right (Board k l) _ x.val y.val
  le_inf x y z := @le_inf (Board k l) _ x.val y.val z.val

instance remFinite : Finite (Rem hA) := Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance remBounds : BoundedOrder (Rem hA) := by
  let _ : Fintype (Rem hA) := Fintype.ofFinite _
  let _ : Nonempty (Rem hA) := ⟨⟨(⊥,⊤),hA.1⟩⟩
  exact Fintype.toBoundedOrder _

theorem remDist (h : isCut A) : distributive (Rem h) :=
  fun x a b => Subtype.ext (inf_sup_left x.val a.val b.val)

def row (x : Rem hA) := x.val.1

def col (x : Rem hA) := x.val.2

theorem remLE (x y : Rem hA) : x ≤ y ↔ row x ≤ row y ∧ col x ≤ col y := Iff.rfl

theorem remEq (x y : Rem hA) (i : row x = row y) (j : col x = col y) : x = y :=
  Subtype.ext (Prod.ext i j)

noncomputable def gridPos (h : isCut A) : Positions (Rem h) :=
  ⟨fun x => ((col x).val : ℝ) - (row x).val,fun x => ((row x).val : ℝ) + (col x).val⟩

theorem remMono (h : isCut A) : StrictMono (gridPos h).ht := by
  intro x y l'
  obtain ⟨a,b⟩ := (remLE _ _).mp l'.le
  have n := mt (remLE _ _).mpr l'.not_ge
  change ((row x).val : ℝ) + (col x).val < (row y).val + (col y).val
  exact_mod_cast (show (row x).val + (col x).val < (row y).val + (col y).val by omega)

theorem gridBox {a b : Rem hA} {t z : ℝ} (e : segment (gridPos hA) a b t z) :
    ((row a).val : ℝ) ≤ (t-z)/2 ∧ (t-z)/2 ≤ (row b).val ∧
    ((col a).val : ℝ) ≤ (t+z)/2 ∧ (t+z)/2 ≤ (col b).val := by
  obtain ⟨i,j⟩ := (remLE a b).mp (segment_le e)
  have hi : ((row a).val : ℝ) ≤ (row b).val := Nat.cast_le.mpr i
  have hj : ((col a).val : ℝ) ≤ (col b).val := Nat.cast_le.mpr j
  obtain ⟨_,r,hr,rfl,rfl⟩ := e
  simp only [gridPos]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hi)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hi)]
  · linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hj)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hj)]

theorem gridLe {a b c d : Rem hA} {t z : ℝ}
    (e : segment (gridPos hA) a b t z) (g : segment (gridPos hA) c d t z) : a ≤ d :=
  ⟨Fin.le_def.mpr (Nat.cast_le.mp ((gridBox e).1.trans (gridBox g).2.1)),
    Fin.le_def.mpr (Nat.cast_le.mp ((gridBox e).2.2.1.trans (gridBox g).2.2.2))⟩

theorem edgeOrEq {t z : ℝ} (e : segment p u v t z) (a : u ≤ w) (b : w ≤ v) : w = u ∨ w = v := by
  rcases e.1 with rfl|c
  · exact Or.inl (le_antisymm b a)
  · exact c.eq_or_eq a b

theorem gridStraight (h : isCut A) : straight (gridPos h) := by
  refine ⟨remMono h,?_⟩
  intro a b c d t z e g
  have l := edgeOrEq e (le_sup_left (b:=c)) (sup_le (segment_le e) (gridLe g e))
  have r := edgeOrEq g (le_sup_right (a:=a)) (sup_le (gridLe e g) (segment_le g))
  grind

def leftRim (h : isCut A) : Set (Rem h) :=
  {x | ∀ y : Rem h, row x < row y → ¬col y < col x}

theorem edgeAxis {a b : Rem hA} {z t : ℝ} (e : segment (gridPos hA) a b t z) :
    row a = row b ∨ col a = col b := by
  obtain ⟨i,j⟩ := (remLE a b).mp (segment_le e)
  have m : (row a,col b) ∉ A := fun h => a.property (hA.2 _ h _ ⟨le_rfl,j⟩)
  let w : Rem hA := ⟨(row a,col b),m⟩
  rcases edgeOrEq e (show a ≤ w from ⟨le_rfl,j⟩) (show w ≤ b from ⟨i,le_rfl⟩) with u|u
  · have f := congrArg col u.symm
    exact Or.inr f
  · have f := congrArg row u
    exact Or.inl f

theorem rimOutside {x : Rem hA} (h : x ∈ leftRim hA) : endpointOutside (gridPos hA) false x := by
  intro a b w hw
  change (gridPos hA).hor x ≤ w
  by_contra! l'
  obtain ⟨_,i,j,_⟩ := gridBox hw
  simp only [gridPos] at l' i j
  have r : row x < row b := Fin.lt_def.mpr (Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [l',i]))
  have s : col a < col x := Fin.lt_def.mpr (Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [l',j]))
  rcases edgeAxis hw with e|e
  · exact h a (r.trans_eq e.symm) s
  · exact h b r (e.symm.trans_lt s)

theorem rimTotal {x y : Rem hA} (a : x ∈ leftRim hA) (b : y ∈ leftRim hA) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy (row x) (row y) with h|h|h
  · exact Or.inl ⟨h.le,le_of_not_gt (a y h)⟩
  · exact (le_total (col x) (col y)).imp (fun i => ⟨h.le,i⟩) (fun j => ⟨h.ge,j⟩)
  · exact Or.inr ⟨h.le,le_of_not_gt (b x h)⟩

theorem rimInter {x y z : Rem hA} (a : x ∈ leftRim hA) (b : y ∈ leftRim hA)
    (i : x < z) (j : z < y) {w : Rem hA} (c : row z < row w) (d : col w < col z) : w ∈ Ioo x y := by
  have u := lt_of_le_of_lt ((remLE _ _).mp i.le).1 c
  have v := lt_of_lt_of_le d ((remLE _ _).mp j.le).2
  exact ⟨lt_of_le_of_ne ⟨u.le,le_of_not_gt (a w u)⟩ (fun e => u.ne (congrArg row e)),
    lt_of_le_of_ne ⟨le_of_not_gt (fun t => b w t v),v.le⟩ (fun e => v.ne (congrArg col e))⟩

def across (x : Board k l) : ℤ := (x.2.val : ℤ) - x.1.val

theorem rimBoundary (h : isCut A) : boundary (gridPos h) false (leftRim h) := by
  refine ⟨⟨?_,?_,fun _ a _ b => rimTotal a b,?_⟩,fun _ a => rimOutside a⟩
  · intro y _
    exact ((remLE _ y).mp bot_le).2.not_gt
  · intro y j
    exact (((remLE y _).mp le_top).1.not_gt j).elim
  intro x a y b i j
  refine ⟨i,?_⟩
  intro v u w
  obtain ⟨z,hz,m⟩ := (Ioo x y).exists_min_image (fun t => across t.val) (toFinite _) ⟨v,u,w⟩
  apply j z _ hz.1 hz.2
  intro t k' l'
  have e := m _ (rimInter a b hz.1 hz.2 k' l')
  change (↑(col z).val : ℤ) - (row z).val ≤ (↑(col t).val : ℤ) - (row t).val at e
  omega

def outermost (x : Rem hA) := ∀ y : Rem hA, farther x.val y.val → y = x

theorem outer_double {x : Rem hA} (h : outermost x) : doubleIrr x := by
  constructor
  · intro a b e
    have d := congrArg row e
    change row a ⊔ row b = row x at d
    rcases le_total (row a) (row b) with u|u
    · rw [sup_eq_right.mpr u] at d
      exact Or.inr (h b ⟨d.ge,((remLE _ _).mp (le_sup_right.trans e.le)).2⟩)
    · rw [sup_eq_left.mpr u] at d
      exact Or.inl (h a ⟨d.ge,((remLE _ _).mp (le_sup_left.trans e.le)).2⟩)
  · intro a b e
    have d := congrArg col e
    change col a ⊓ col b = col x at d
    rcases le_total (col a) (col b) with u|u
    · rw [inf_eq_left.mpr u] at d
      exact Or.inl (h a ⟨((remLE _ _).mp (e.ge.trans inf_le_left)).1,d.le⟩)
    · rw [inf_eq_right.mpr u] at d
      exact Or.inr (h b ⟨((remLE _ _).mp (e.ge.trans inf_le_right)).1,d.le⟩)

theorem outer_rim {x : Rem hA} (h : outermost x) : x ∈ leftRim hA := by
  intro y i j
  exact i.ne (congrArg row (h y ⟨i.le,j.le⟩).symm)

def cornerRun : ℕ → Set (Board k l) → Prop
  | 0, B => B = ∅
  | n+1, B => ∃ (C : Set (Board k l)) (h : isCut C) (x : Rem h), cornerRun n C ∧
      (n = 0 → x.val = (⊤,⊥)) ∧ distributive (Rem h) ∧ straight (gridPos h) ∧
      boundary (gridPos h) false (leftRim h) ∧ x ∈ leftRim h ∧ doubleIrr x ∧
      B = insert x.val C ∧ ∃ h' : isCut B, distributive (Rem h') ∧ straight (gridPos h') ∧
        boundary (gridPos h') false (leftRim h')

theorem peelCut {A : Set (Board k l)} (h : isCut A) : ∃ n, cornerRun n A := by
  rcases A.eq_empty_or_nonempty with q|q
  · exact ⟨0,q⟩
  obtain ⟨x,hx,b⟩ := A.exists_max_image across (toFinite _) q
  let C := A \ {x}
  have c : isCut C := by
    refine ⟨fun e => h.1 e.1,?_⟩
    rintro y ⟨a,m⟩ z i
    refine ⟨h.2 y a z i,?_⟩
    intro e
    change z = x at e
    subst z
    apply m
    have u := b y a
    unfold across at u
    obtain ⟨v,w⟩ := i
    exact Prod.ext (by omega) (by omega)
  have less : C.ncard < A.ncard := ncard_lt_ncard (sdiff_singleton_ssubset.mpr hx)
  obtain ⟨n,t⟩ := peelCut c
  let r : Rem c := ⟨x,fun e => e.2 rfl⟩
  have extreme : outermost r := by
    intro y e
    apply Subtype.ext
    by_contra u
    exact y.property ⟨h.2 x hx y.val e,u⟩
  refine ⟨n+1,C,c,r,t,?_,remDist c,gridStraight c,rimBoundary c,outer_rim extreme,
    outer_double extreme,?_,h,remDist h,gridStraight h,rimBoundary h⟩
  · rintro rfl
    change C = ∅ at t
    have m : (⊤,⊥) ∉ C := by rw [t];simp
    exact (congrArg Subtype.val (extreme ⟨(⊤,⊥),m⟩ ⟨le_top,bot_le⟩)).symm
  · change A = insert x (A \ {x})
    rw [insert_sdiff_singleton,insert_eq_of_mem hx]
termination_by A.ncard
decreasing_by exact less

def pad {k l : ℕ} (x : Board k l) : Board k (l+2) :=
  (x.1,⟨x.2.val + 1,by omega⟩)

theorem pad_le {k l : ℕ} (x y : Board k l) : pad x ≤ pad y ↔ x ≤ y := by
  simp only [pad,Prod.le_def,Fin.le_def,Nat.add_le_add_iff_right]

theorem pad_left {k l : ℕ} (x y : Board k l) : farther (pad x) (pad y) ↔ farther x y := by
  simp only [pad,farther,Fin.le_def,Nat.add_le_add_iff_right]

theorem pad_right {k l : ℕ} (x y : Board k l) : farther (pad x).swap (pad y).swap ↔ farther x.swap y.swap := by
  simp only [pad,farther,Prod.fst_swap,Prod.snd_swap,Fin.le_def,Nat.add_le_add_iff_right]

theorem pad_survive {k l : ℕ} {E : Set (Board k l)} (u : frame E) (x : Board k (l+2))
    (a : x ∉ missing (pad '' E)) (b : x.swap ∉ missing (Prod.swap '' (pad '' E))) :
    ∃ y ∈ E, pad y = x := by
  obtain ⟨_,⟨w,g,rfl⟩,p₁⟩ := not_not.mp a
  obtain ⟨_,⟨_,⟨z,h,rfl⟩,rfl⟩,p₂⟩ := not_not.mp b
  have l' : w.2.val + 1 ≤ x.2.val := p₁.2
  have r' : x.2.val ≤ z.2.val + 1 := p₂.1
  let y : Board k l := (x.1,⟨x.2.val - 1,by omega⟩)
  have e : pad y = x := Prod.ext rfl (Fin.ext (show x.2.val - 1 + 1 = x.2.val by omega))
  refine ⟨y,?_,e⟩
  rw [missing_eq u]
  exact ⟨fun m => m ⟨w,g,(pad_left _ _).mp (e.symm ▸ p₁)⟩,
    fun m => m ⟨z.swap,mem_image_of_mem _ h,(pad_right _ _).mp (e.symm ▸ p₂)⟩⟩

theorem run_pos (h : isCut A) (e : A.Nonempty) : ∃ n, cornerRun (n+1) A := by
  obtain ⟨n,r⟩ := peelCut h
  cases n with
  | zero => exact (e.ne_empty r).elim
  | succ m => exact ⟨m,r⟩

def positiveCorners (L : Type) [Lattice L] (k l : ℕ) [NeZero k] [NeZero l] :=
  ∃ (A : Set (Board k l)) (B : Set (Board l k)) (m n : ℕ),
    cornerRun (m+1) A ∧ cornerRun (n+1) B ∧ (∀ x ∈ A, x.swap ∉ B) ∧
    Nonempty (L ≃o {x : Board k l // x ∉ A ∧ x.swap ∉ B})

theorem bothCorners {l : ℕ} {E : Set (Board k l)} (u : frame E) (e : L ≃o E) : positiveCorners L k (l+2) := by
  let W := pad '' E
  obtain ⟨j,hj⟩ := u.1 ⊥
  have g : W.Nonempty := ⟨_,mem_image_of_mem pad hj⟩
  have p' : (missing W).Nonempty := by
    refine ⟨(⊤,⊥),?_⟩
    rintro ⟨_,⟨x,_,rfl⟩,_,a⟩
    exact Nat.not_succ_le_zero _ (show x.2.val + 1 ≤ 0 from a)
  have q' : (missing (Prod.swap '' W)).Nonempty := by
    refine ⟨(⊤,⊥),?_⟩
    rintro ⟨_,⟨_,⟨x,_,rfl⟩,rfl⟩,a,_⟩
    have t : (⊤ : Fin (l+2)).val ≤ x.2.val + 1 := a
    rw [Fin.val_top] at t
    omega
  obtain ⟨m,r⟩ := run_pos (missing_cut g) p'
  obtain ⟨n,s⟩ := run_pos (missing_cut (g.image Prod.swap)) q'
  let D := {x : Board k (l+2) // x ∉ missing W ∧ x.swap ∉ missing (Prod.swap '' W)}
  let F : E → D := fun x => ⟨pad x.val,
    fun b => b ⟨_,mem_image_of_mem pad x.property,le_rfl,le_rfl⟩,
    fun b => b ⟨_,mem_image_of_mem Prod.swap (mem_image_of_mem pad x.property),le_rfl,le_rfl⟩⟩
  refine ⟨missing W,missing (Prod.swap '' W),m,n,r,s,?_,?_⟩
  · intro x a b
    obtain ⟨v,hv⟩ := u.1 x.1
    rcases le_total (pad (x.1,v)).2 x.2 with j|j
    · exact a ⟨_,mem_image_of_mem pad hv,le_rfl,j⟩
    · exact b ⟨_,mem_image_of_mem Prod.swap (mem_image_of_mem pad hv),j,le_rfl⟩
  · have em (x y : E) : F x ≤ F y ↔ x ≤ y := pad_le _ _
    refine ⟨e.trans (OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff F em) ?_)⟩
    intro x
    obtain ⟨y,hy,t⟩ := pad_survive u x.val x.property.1 x.property.2
    exact ⟨⟨y,hy⟩,Subtype.ext t⟩

-- A run of length zero deletes nothing. For a right corner exchange the
-- coordinates; this reverses horizontal position and preserves height.
def corners (L : Type) [Lattice L] (k l : ℕ) [NeZero k] [NeZero l] :=
  ∃ (A : Set (Board k l)) (B : Set (Board l k)) (m n : ℕ),
    cornerRun m A ∧ cornerRun n B ∧ (∀ x ∈ A, x.swap ∉ B) ∧
    Nonempty (L ≃o {x : Board k l // x ∉ A ∧ x.swap ∉ B})

theorem allowEmpty {K : Type} [Lattice K] {i j : ℕ} [NeZero i] [NeZero j]
    (r : positiveCorners K i j) : corners K i j := by
  obtain ⟨A,B,m,n,a,b,d,e⟩ := r
  exact ⟨A,B,m+1,n+1,a,b,d,e⟩

-- This includes the four-element Boolean lattice: in a 2 by 4 rectangle
-- remove the two extreme columns. After each initial corner point the
-- remaining point of that column is bi-irreducible in the sense of L106.
theorem fourElements : positiveCorners (Board 2 2) 2 4 := by
  let E : Set (Board 2 2) := univ
  have r : frame E := by
    exact ⟨fun _ => ⟨0,trivial⟩,fun _ => ⟨0,trivial⟩,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  let e : Board 2 2 ≃o E :=
    { toFun := fun x => ⟨x,trivial⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact bothCorners r e

-- The proof supplies nonempty corners even when starting with a rectangle.
def positiveVersion : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    planar L → distributive L → ∃ (k l : ℕ) (_ : NeZero k) (_ : NeZero l),
      2 ≤ k ∧ 2 ≤ l ∧ positiveCorners L k l

theorem removeBoth : positiveVersion := by
  intro L _ _ _ _ h d
  obtain ⟨k,l,E,i,j,u,⟨e⟩⟩ := mesh_of_planar h d
  let hk : NeZero k := ⟨by omega⟩
  exact ⟨k,l+2,hk,inferInstance,i,by omega,bothCorners u e⟩

-- [REPAIR] SAFE_GENERALIZATION: L632 starts a corner with one deletion.
-- We allow a zero-step run in the representation. The stronger removeBoth
-- above proves the stated representation even requiring both runs positive.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L],
    planar L → distributive L → ∃ (k l : ℕ) (_ : NeZero k) (_ : NeZero l),
      2 ≤ k ∧ 2 ≤ l ∧ corners L k l ∧ positiveCorners L k l

theorem prove_claim_1 : claim_1 := by
  intro L _ _ _ _ g d
  obtain ⟨k,l,hk,hl,i,j,q⟩ := removeBoth L g d
  exact ⟨k,l,hk,hl,i,j,allowEmpty q,q⟩

end Audit.A9808
