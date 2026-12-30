import Audit.A9808
import Audit.A9808s1
import Mathlib.Order.Cover
import Mathlib.Order.Irreducible
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11159

open Set Audit.A9808 Audit.A9808s1
open scoped Classical
variable {L : Type} [Lattice L]

variable {K : Type} [DistribLattice K] {a b : ℕ}
def picks (g : K → Fin a) (z : K) := SupPrime z ∧ ∀ x, ¬ z ≤ x → g x < g z

theorem line45 {g : K → Fin a} {z w : K} (u : picks g z) (v : picks g w) :
    z ≤ w ∨ w ≤ z := by
  by_contra! e
  exact (u.2 w e.1).not_ge (v.2 z e.2).le

variable [Fintype K]
theorem axis45 (g : K → Fin a) :
    ∃ (k : ℕ) (u : K → Fin k), Function.Surjective u ∧
      (∀ x y, u x ≤ u y ↔ ∀ z, picks g z → z ≤ x → z ≤ y) ∧
      (∀ x y, u (x ⊔ y) = u x ⊔ u y) ∧ (∀ x y, u (x ⊓ y) = u x ⊓ u y) := by
  classical
  let D (x : K) := Finset.univ.filter (fun z => picks g z ∧ z ≤ x)
  have mem (z x) : z ∈ D x ↔ picks g z ∧ z ≤ x := by simp [D]
  have cmp (x y : K) : D x ⊆ D y ∨ D y ⊆ D x := by
    by_cases h : D x ⊆ D y
    · exact .inl h
    obtain ⟨z,hz,hzy⟩ := Finset.not_subset.mp h
    have p := (mem _ _).mp hz
    right
    intro w hw
    have q := (mem _ _).mp hw
    rcases line45 p.1 q.1 with l|l
    · exact (hzy ((mem _ _).mpr ⟨p.1,l.trans q.2⟩)).elim
    · exact (mem _ _).mpr ⟨q.1,l.trans p.2⟩
  let S := Finset.univ.image fun x => (D x).card
  let e := S.orderIsoOfFin rfl
  let v (x : K) : S := ⟨(D x).card, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  let u (x : K) := e.symm (v x)
  have onto : Function.Surjective u := by
    intro i
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (e i).property
    have hh : v x = e i := Subtype.ext hx
    exact ⟨x,by unfold u; rw [hh,e.symm_apply_apply]⟩
  have c (x y : K) : u x ≤ u y ↔ ∀ z, picks g z → z ≤ x → z ≤ y := by
    unfold u
    rw [e.symm.le_iff_le]
    change (D x).card ≤ (D y).card ↔ _
    constructor
    · intro hc z hz hx
      have ss : D x ⊆ D y := by
        by_contra ns
        exact (Finset.card_lt_card (show D y ⊂ D x from ⟨(cmp _ _).resolve_left ns,ns⟩)).not_ge hc
      exact ((mem _ _).mp (ss ((mem _ _).mpr ⟨hz,hx⟩))).2
    · intro h
      apply Finset.card_le_card
      intro z hz
      obtain ⟨a,b⟩ := (mem _ _).mp hz
      exact (mem _ _).mpr ⟨a,h z a b⟩
  have m : Monotone u := fun _ _ h => (c _ _).mpr fun _ _ e => e.trans h
  refine ⟨_,u,onto,c,?_,?_⟩
  · intro x y
    apply le_antisymm _ (sup_le (m le_sup_left) (m le_sup_right))
    obtain ⟨w,hw⟩ := onto (u x ⊔ u y)
    have a := (c x w).mp (by rw [hw]; exact le_sup_left)
    have b := (c y w).mp (by rw [hw]; exact le_sup_right)
    rw [← hw,c]
    intro z hz l
    exact (hz.1.le_sup.mp l).elim (a z hz) (b z hz)
  · intro x y
    apply le_antisymm (le_inf (m inf_le_left) (m inf_le_right))
    obtain ⟨w,hw⟩ := onto (u x ⊓ u y)
    have a := (c w x).mp (by rw [hw]; exact inf_le_left)
    have b := (c w y).mp (by rw [hw]; exact inf_le_right)
    rw [← hw,c]
    exact fun z hz l => le_inf (a z hz l) (b z hz l)

variable [BoundedOrder K]
theorem axes45 (f : K → Fin a × Fin b) (e : ∀ x y, f x ≤ f y ↔ x ≤ y) :
    ∃ (k l : ℕ) (g : K → Fin k × Fin l),
      Function.Surjective (fun x => (g x).1) ∧ Function.Surjective (fun x => (g x).2) ∧
      (∀ x y, g x ≤ g y ↔ x ≤ y) ∧
      (∀ x y, g (x ⊔ y) = g x ⊔ g y) ∧ ∀ x y, g (x ⊓ y) = g x ⊓ g y := by
  obtain ⟨k,u,U,p,S,T⟩ := axis45 (fun x => (f x).1)
  obtain ⟨l,v,V,q,H,I⟩ := axis45 (fun x => (f x).2)
  refine ⟨k,l,fun x => (u x,v x),U,V,?_,fun x y => Prod.ext (S x y) (H x y),
    fun x y => Prod.ext (T x y) (I x y)⟩
  intro x y
  change (u x ≤ u y ∧ v x ≤ v y) ↔ _
  rw [p,q]
  refine ⟨?_,fun h => ⟨fun _ _ j => j.trans h,fun _ _ j => j.trans h⟩⟩
  rintro ⟨h,j⟩
  obtain ⟨s,w,hs⟩ := exists_supIrred_decomposition x
  rw [← w]
  refine Finset.sup_le ?_
  intro z hz
  have a := (hs hz).supPrime
  have l : z ≤ x := (Finset.le_sup (f := id) hz).trans w.le
  let D := {t : K | ¬z ≤ t}
  have nz : D.Nonempty := ⟨⊥,fun b => a.ne_bot (le_bot_iff.mp b)⟩
  obtain ⟨m,hm,hm'⟩ := D.toFinite.exists_maximal nz
  have bound (t : K) (r : ¬z ≤ t) : f t ≤ f m := by
    have ns : m ⊔ t ∈ D := fun h => (a.le_sup.mp h).elim hm r
    exact (e t m).mpr (le_sup_right.trans (hm' ns le_sup_left))
  have n : ¬ ((f z).1 ≤ (f m).1 ∧ (f z).2 ≤ (f m).2) :=
    fun u => hm ((e _ _).mp u)
  by_cases r : (f z).1 ≤ (f m).1
  · exact j z ⟨a,fun t u => (bound t u).2.trans_lt (lt_of_not_ge (fun c => n ⟨r,c⟩))⟩ l
  · exact h z ⟨a,fun t u => (bound t u).1.trans_lt (lt_of_not_ge r)⟩ l

variable {Kf : Type} [Lattice Kf] {kf lf : ℕ}
theorem fill45 (g : Kf → Board kf lf) (U : Function.Surjective (fun x => (g x).1))
    (V : Function.Surjective (fun x => (g x).2))
    (S : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (T : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (x y : Kf) (t : Board kf lf) (p : farther (g x) t) (q : farther t (g y)) :
    t ∈ range g := by
  obtain ⟨r,hr⟩ := U t.1
  obtain ⟨s,hs⟩ := V t.2
  refine ⟨(x ⊔ r) ⊓ (y ⊔ s),?_⟩
  change (g r).1 = _ at hr
  change (g s).2 = _ at hs
  rw [T,S,S]
  apply Prod.ext
  · change ((g x).1 ⊔ (g r).1) ⊓ ((g y).1 ⊔ (g s).1) = _
    rw [hr,sup_eq_right.mpr p.1,inf_eq_left.mpr (q.1.trans le_sup_left)]
  · change ((g x).2 ⊔ (g r).2) ⊓ ((g y).2 ⊔ (g s).2) = _
    rw [hs,sup_eq_right.mpr q.2,inf_eq_right.mpr (p.2.trans le_sup_left)]

def pad45 (g : Kf → Board kf lf) (x : Kf) : Grid kf lf := ((g x).1.succ,(g x).2.succ)
theorem fillPad45 (g : Kf → Board kf lf) (U : Function.Surjective (fun x => (g x).1))
    (V : Function.Surjective (fun x => (g x).2))
    (S : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (T : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (x y : Kf) (t : Grid kf lf) (p : farther (pad45 g x) t) (q : farther t (pad45 g y)) :
    t ∈ range (pad45 g) := by
  rcases t with ⟨a,b⟩
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero
    (ne_of_gt ((Fin.succ_pos _).trans_le p.1))
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero
    (ne_of_gt ((Fin.succ_pos _).trans_le q.2))
  simp only [farther,pad45,Fin.succ_le_succ_iff] at p q
  obtain ⟨z,hz⟩ := fill45 g U V S T x y (i,j) p q
  exact ⟨z,by simp [pad45,hz]⟩

variable {kr lr : ℕ}
theorem far45 {x y z : Board kr lr} (h : farther x y) (j : farther y z) : farther x z :=
  ⟨h.1.trans j.1,j.2.trans h.2⟩
theorem fRefl (x : Board kr lr) : farther x x := ⟨le_rfl,le_rfl⟩
variable [NeZero kr] [NeZero lr]
theorem regions45 {K : Type} [Lattice K] [Nonempty K] (g : K → Board kr lr)
    (e : ∀ x y, g x ≤ g y ↔ x ≤ y)
    (fill : ∀ x y t, farther (g x) t → farther t (g y) → t ∈ range g)
    (m : ∀ x, (⊥:Fin kr) < (g x).1) (n : ∀ x, (⊥:Fin lr) < (g x).2) :
    ∃ (A : Set (Board kr lr)) (B : Set (Board lr kr)), isCut A ∧ A.Nonempty ∧
      isCut B ∧ B.Nonempty ∧ (∀ x ∈ A, x.swap ∉ B) ∧
      Nonempty (K ≃o {x : Board kr lr // x ∉ A ∧ x.swap ∉ B}) := by
  let D (p : Board kr lr) := ∃ x, farther p (g x)
  let A := {p | ¬D p}
  let B := {p : Board lr kr | D p.swap ∧ p.swap ∉ range g}
  obtain ⟨u⟩ := ‹Nonempty K›
  have a : D (⊥,⊤) := ⟨u,bot_le,le_top⟩
  have b : ¬D (⊤,⊥) := fun ⟨x,h⟩ => (n x).not_ge h.2
  refine ⟨A,B,⟨fun h => h a,?_⟩,⟨(⊤,⊥),b⟩,⟨fun h => b h.1,?_⟩,
    ⟨(⊤,⊥),a,?_⟩,fun x hx h => hx h.1,?_⟩
  · exact fun _ hp _ h ⟨x,hx⟩ => hp ⟨x,far45 h hx⟩
  · rintro p ⟨⟨x,hx⟩,h⟩ q hq
    have t : farther q.swap p.swap := ⟨hq.2,hq.1⟩
    refine ⟨⟨x,far45 t hx⟩,?_⟩
    rintro ⟨y,hy⟩
    exact h (fill y x p.swap (hy.symm ▸ t) hx)
  · rintro ⟨x,hx⟩
    exact (m x).ne' (congrArg Prod.fst hx)
  · let F : K ↪o {x : Board kr lr // x ∉ A ∧ x.swap ∉ B} :=
      { toFun := fun x => ⟨g x,fun h => h ⟨x,fRefl _⟩,fun h => h.2 ⟨x,rfl⟩⟩
        inj' := by
          intro x y h
          have t : g x = g y := congrArg Subtype.val h
          exact le_antisymm ((e x y).mp t.le) ((e y x).mp t.ge)
        map_rel_iff' := e _ _ }
    refine ⟨OrderIso.ofSurjective F ?_⟩
    intro p
    have h : D p.val := not_not.mp p.property.1
    obtain ⟨x,hx⟩ := not_not.mp (show ¬p.val ∉ range g from fun u => p.property.2 ⟨h,u⟩)
    exact ⟨x,Subtype.ext hx⟩

variable {k l : ℕ} [NeZero k] [NeZero l] {A : Set (Board k l)} {h : isCut A}
variable {x y z : Rem h}
theorem le45 : x ≤ y ↔ (row x).val ≤ (row y).val ∧ (col x).val ≤ (col y).val := Iff.rfl
theorem lt45 : x < y ↔ x ≤ y ∧ ((row x).val < (row y).val ∨ (col x).val < (col y).val) := by
  rw [lt_iff_le_not_ge,le45,le45]
  omega

theorem unit45 (e : x ⋖ y) :
    (row x).val + (col x).val + 1 = (row y).val + (col y).val := by
  obtain ⟨a,b⟩ := lt45.mp e.1
  rw [le45] at a
  by_cases c : (col x).val < (col y).val
  · let w : Fin l := ⟨(col x).val+1,lt_of_le_of_lt c (col y).isLt⟩
    let z : Rem h := ⟨(row x,w),fun t => x.property (h.2 _ t _ ⟨le_rfl,by exact Nat.le_succ _⟩)⟩
    have r : row z = row x := rfl
    have u : (col z).val = (col x).val+1 := rfl
    have hx : x < z := by rw [lt45,le45,r,u]; omega
    have g := e.2 hx
    rw [lt45,le45,r,u] at g
    omega
  · let w : Fin k := ⟨(row x).val+1,lt_of_le_of_lt (by omega : (row x).val+1 ≤ (row y).val) (row y).isLt⟩
    let z : Rem h := ⟨(w,col y),fun t => y.property (h.2 _ t _ ⟨by change (row x).val+1 ≤ (row y).val;omega,le_rfl⟩)⟩
    have r : (row z).val = (row x).val+1 := rfl
    have u : col z = col y := rfl
    have hx : x < z := by rw [lt45,le45,r,u]; omega
    have g := e.2 hx
    rw [lt45,le45,r,u] at g
    omega

noncomputable def rx45 (x : Rem h) : ℝ := (row x).val
noncomputable def cy45 (x : Rem h) : ℝ := (col x).val
theorem span45 (e : x = y ∨ x ⋖ y) :
    rx45 x ≤ rx45 y ∧ rx45 y ≤ rx45 x + 1 ∧ cy45 x ≤ cy45 y ∧ cy45 y ≤ cy45 x + 1 := by
  rcases e with rfl|e
  · simp
  have u := unit45 e
  have w := le45.mp e.le
  unfold rx45 cy45
  exact_mod_cast (show (row x).val ≤ (row y).val ∧ (row y).val ≤ (row x).val+1 ∧
      (col x).val ≤ (col y).val ∧ (col y).val ≤ (col x).val+1 by omega)

theorem floor45 {a b r : ℝ} (p : a ≤ b) (q : b ≤ a+1) (h : 0 ≤ r) (j : r < 1) :
    a ≤ a + r*(b-a) ∧ a + r*(b-a) < a+1 := by
  constructor <;> nlinarith

def Below45 (x : Rem h) (t u : ℝ) :=
  (rx45 x ≤ (t-u)/2 ∧ (t-u)/2 < rx45 x+1) ∧ (cy45 x ≤ (t+u)/2 ∧ (t+u)/2 < cy45 x+1)

theorem pos45 {t u : ℝ} (s : segment (gridPos h) x y t u) :
    Below45 x t u ∨ Below45 y t u := by
  obtain ⟨e,r,⟨r0,r1⟩,rfl,rfl⟩ := s
  obtain ⟨m,n,v,w⟩ := span45 e
  let a := rx45 x + cy45 x + r * (rx45 y + cy45 y - (rx45 x + cy45 x))
  let b := cy45 x - rx45 x + r * (cy45 y - rx45 y - (cy45 x - rx45 x))
  have f : (a-b)/2 = rx45 x + r*(rx45 y-rx45 x) := by unfold a b;ring
  have g : (a+b)/2 = cy45 x + r*(cy45 y-cy45 x) := by unfold a b;ring
  change Below45 x a b ∨ Below45 y a b
  unfold Below45
  rw [f,g]
  rcases r1.eq_or_lt with e|e
  · right; simp [e]
  · exact .inl ⟨floor45 m n r0 e,floor45 v w r0 e⟩

theorem match45 {t u : ℝ} (a : Below45 x t u) (b : Below45 y t u) : x = y := by
  have c (i j : ℕ) (r : ℝ) (a : i ≤ r ∧ r < i+1) (b : j ≤ r ∧ r < j+1) : i=j := by
    have h₁ : i < j + 1 := by exact_mod_cast a.1.trans_lt b.2
    have h₂ : j < i + 1 := by exact_mod_cast b.1.trans_lt a.2
    omega
  exact Subtype.ext (Prod.ext (Fin.ext (c _ _ _ a.1 b.1)) (Fin.ext (c _ _ _ a.2 b.2)))

theorem straight45 (h : isCut A) : straight (gridPos h) := by
  constructor
  · intro p q e
    rw [lt45,le45] at e
    change ((row p).val:ℝ) + (col p).val < (row q).val + (col q).val
    exact_mod_cast (show (row p).val + (col p).val < (row q).val + (col q).val by omega)
  · intro a b c d t u x y
    rcases pos45 x with f|f <;> rcases pos45 y with g|g <;> have := match45 f g <;> tauto

theorem rim45 {x y : Rem h} (a : x ∈ leftRim h)
    (s : (gridPos h).ht x = (gridPos h).ht y) :
    (gridPos h).hor x ≤ (gridPos h).hor y := by
  by_contra! e
  change rx45 x + cy45 x = rx45 y + cy45 y at s
  change cy45 y - rx45 y < cy45 x - rx45 x at e
  have l : rx45 x < rx45 y := by linarith
  have r : cy45 y < cy45 x := by linarith
  unfold rx45 at l
  unfold cy45 at r
  exact a y (show (row x).val < (row y).val by exact_mod_cast l)
    (show (col y).val < (col x).val by exact_mod_cast r)

def ht45 (x : Rem h) := (row x).val+(col x).val
theorem gh45 (x : Rem h) : (gridPos h).ht x = (ht45 x:ℝ) := (Nat.cast_add ..).symm
theorem end45 {x : Rem h} (m : x ∈ leftRim h) : endpointOutside (gridPos h) false x := by
  rintro a b v ⟨e,r,⟨r0,r1⟩,s,rfl⟩
  change (gridPos h).hor x ≤ _
  rcases e with rfl|e
  · simpa using rim45 m (y:=a) (by simpa using s)
  have w : ht45 b = ht45 a + 1 := (unit45 e).symm
  have q := s
  rw [gh45,gh45,gh45,w,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one] at q
  have de : (ht45 x : ℝ) ≤ (ht45 a:ℝ) ∨ (ht45 a:ℝ)+1 ≤ ht45 x := by
    exact_mod_cast (show ht45 x ≤ ht45 a ∨ ht45 a+1 ≤ ht45 x by omega)
  rcases de with z|z
  · have h0 : r=0 := by linarith
    simp only [h0,zero_mul,add_zero] at s ⊢
    exact rim45 m s
  · have h1 : r=1 := by linarith
    simp only [h1,one_mul,add_sub_cancel] at s ⊢
    exact rim45 m s

theorem sat45 (h : isCut A) : satChain (leftRim h) := by
  refine ⟨fun y _ u => u.not_ge (le45.mp (bot_le (a:=y))).2,
    fun y e => (e.not_ge (le45.mp (le_top (a:=y))).1).elim,?_,?_⟩
  · intro a ha b hb
    have c : (row a).val < (row b).val → ¬ (col b).val < (col a).val := ha b
    have d : (row b).val < (row a).val → ¬ (col a).val < (col b).val := hb a
    rw [le45,le45]; omega
  · intro a ha b hb ab gap
    refine ⟨ab,?_⟩
    intro z az zb
    let D := (Set.Ioo a b).toFinite
    obtain ⟨v,hv,f⟩ := D.toFinset.exists_max_image (fun x => (row x).val)
      ⟨z,D.mem_toFinset.mpr ⟨az,zb⟩⟩
    have u := D.mem_toFinset.mp hv
    apply gap v _ u.1 u.2
    intro y g l
    have e : (row v).val < (row y).val := g
    have t : (col y).val < (col v).val := l
    have r := le45.mp u.1.le
    have s := le45.mp u.2.le
    have j : ¬(col y).val < (col a).val := ha y (r.1.trans_lt e)
    have i : ¬(row b).val < (row y).val := fun h' => hb y h' (t.trans_le s.2)
    apply e.not_ge
    apply f y
    apply D.mem_toFinset.mpr
    constructor <;> rw [lt45,le45] <;> omega

theorem diagram45 (h : isCut A) : distributive (Rem h) ∧ straight (gridPos h) ∧
    boundary (gridPos h) false (leftRim h) := by
  refine ⟨?_,straight45 h,sat45 h,fun _ h => end45 h⟩
  intro a b c
  exact Subtype.ext (inf_sup_left a.val b.val c.val)

theorem edge45 (q : Rem h) (m : ∀ z : Rem h, farther q.val z.val → z=q) :
    q ∈ leftRim h ∧ doubleIrr q := by
  refine ⟨?_,?_,?_⟩
  · intro z h₁ h₂
    have e := m z ⟨h₁.le,h₂.le⟩
    exact h₁.ne (congrArg row e.symm)
  · rintro a b rfl
    rcases le_total (row a) (row b) with t|t
    · exact .inr (m b ⟨sup_le t le_rfl,le_sup_right⟩)
    · exact .inl (m a ⟨sup_le le_rfl t,le_sup_left⟩)
  · rintro a b rfl
    rcases le_total (col a) (col b) with t|t
    · exact .inl (m a ⟨inf_le_left,le_inf le_rfl t⟩)
    · exact .inr (m b ⟨inf_le_right,le_inf t le_rfl⟩)

theorem run45 (h : isCut A) : cornerRun A.ncard A := by
  suffices ∀ n, ∀ B : Set (Board k l), isCut B → B.ncard = n → cornerRun n B from
    this _ _ h rfl
  intro n
  induction n with
  | zero =>
    intro B _ he
    exact ((Set.ncard_eq_zero B.toFinite).mp he : B = ∅)
  | succ n ih =>
    intro B b w
    let F := B.toFinite
    have u : B.Nonempty := (Set.ncard_pos F).mp (by omega)
    let wt (x : Board k l) := x.1.val + (l-x.2.val)
    obtain ⟨x,hx,H⟩ := F.toFinset.exists_min_image wt
      (by obtain ⟨x,hx⟩ := u;exact ⟨x,F.mem_toFinset.mpr hx⟩)
    have z := F.mem_toFinset.mp hx
    let C := B \ {x}
    have c : isCut C := by
      refine ⟨fun i => b.1 i.1,?_⟩
      rintro y ⟨j,v⟩ p a
      refine ⟨b.2 y j p a,?_⟩
      intro ep
      change p = x at ep
      subst p
      have k' := H y (F.mem_toFinset.mpr j)
      change y ≠ x at v
      unfold wt at k'
      have e : y.1.val ≤ x.1.val ∧ x.2.val ≤ y.2.val := a
      exact v (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have wc : C.ncard = n := by
      unfold C
      rw [Set.ncard_sdiff_singleton_of_mem z,w,Nat.add_sub_cancel]
    let p : Rem c := ⟨x,fun i => i.2 rfl⟩
    have m (q : Rem c) (a : farther p.val q.val) : q = p := by
      apply Subtype.ext
      by_contra e
      exact q.property ⟨b.2 _ z _ a,e⟩
    have mc := edge45 p m
    obtain ⟨d,s,r⟩ := diagram45 c
    refine ⟨C,c,p,ih C c wc,?_,d,s,r,mc.1,mc.2,?_,b,diagram45 b⟩
    · intro e
      have h0 := (Set.ncard_eq_zero C.toFinite).mp (wc.trans e)
      exact (congrArg Subtype.val (m ⟨(⊤,⊥),by rw [h0];simp⟩ ⟨le_top,bot_le⟩)).symm
    · exact (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem z)).symm

theorem posCut45 {k l : ℕ} [NeZero k] [NeZero l] {A : Set (Board k l)}
    (h : isCut A) (a : A.Nonempty) : ∃ m, cornerRun (m+1) A := by
  have p := (Set.ncard_pos A.toFinite).mpr a
  refine ⟨A.ncard-1,?_⟩
  rw [Nat.sub_add_cancel p]
  exact run45 h

theorem mapped45 {K : Type} [DistribLattice K] [Fintype K] [BoundedOrder K] [Nonempty K]
    {a b : ℕ} (f : K → Grid a b) (e : ∀ x y, f x ≤ f y ↔ x ≤ y) :
    ∃ (k l : ℕ) (_ : NeZero k) (_ : NeZero l),
      2 ≤ k ∧ 2 ≤ l ∧ corners K k l ∧ positiveCorners K k l := by
  obtain ⟨k,l,g,U,V,j,S,T⟩ := axes45 f e
  have m (x y) : pad45 g x ≤ pad45 g y ↔ x ≤ y := by
    rw [← j]
    simp [pad45,Prod.le_def]
  obtain ⟨A,B,hA,na,hB,nb,d,r⟩ := regions45 (pad45 g) m (fillPad45 g U V S T)
    (fun _ => Fin.succ_pos _) (fun _ => Fin.succ_pos _)
  obtain ⟨v,w⟩ := posCut45 hA na
  obtain ⟨x,y⟩ := posCut45 hB nb
  have ka := (g ⊥).1.isLt
  have la := (g ⊥).2.isLt
  exact ⟨k+1,l+1,inferInstance,inferInstance,by omega,by omega,
    ⟨A,B,v+1,x+1,w,y,d,r⟩, A,B,v,x,w,y,d,r⟩

theorem link45 {a b : L} : link univ a b ↔ a ⋖ b :=
  ⟨fun h => ⟨h.2.2.1,fun x => h.2.2.2 x trivial⟩,
    fun h => ⟨trivial,trivial,h.1,fun _ _ e => h.2 e⟩⟩

theorem up45 [Finite L] (f : L → ℝ) (k : ∀ a b, link univ a b → f a < f b) : StrictMono f := by
  intro x y h
  by_contra! r
  let B := {u | x < u ∧ f u ≤ f x}
  obtain ⟨z,⟨xz,w⟩,m⟩ := B.toFinite.exists_minimal ⟨y,h,r⟩
  obtain ⟨v,⟨xv,vz⟩,j⟩ := (Ico x z).toFinite.exists_maximal ⟨x,le_rfl,xz⟩
  have c : v ⋖ z := ⟨vz,fun u e l => e.not_ge (j ⟨xv.trans e.le,l⟩ e.le)⟩
  have a := (k v z (link45.mpr c)).trans_le w
  have t : x < v := xv.lt_of_ne (fun e => a.ne (congrArg f e.symm))
  exact vz.not_ge (m ⟨t,a.le⟩ vz.le)

def loc45 (p : Positions L) (a : L) := (p.hor a,p.ht a)
def inside45 (P : L → ℝ × ℝ) (a b : L) (q : ℝ × ℝ) :=
  link univ a b ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ betweenPt (P a) (P b) r = q

theorem pieces45 (p : Positions L) {a b : L} {t u : ℝ} (h : segment p a b t u) :
    (u,t) = loc45 p a ∨ (u,t) = loc45 p b ∨ inside45 (loc45 p) a b (u,t) := by
  obtain ⟨e,r,⟨s,v⟩,rfl,rfl⟩ := h
  rcases e with rfl|e
  · left; simp [loc45]
  rcases s.eq_or_lt with j|j
  · left; rw [← j]; simp [loc45]
  rcases v.eq_or_lt with w|w
  · right; left; rw [w]; simp [loc45]
  exact .inr (.inr ⟨link45.mpr e,r,j,w,by apply Prod.ext <;> simp [betweenPt,loc45] <;> ring⟩)

theorem planar45 [Finite L] (h : flat (univ : Set L)) : planar L := by
  obtain ⟨P,I,g,f,d⟩ := h
  let p : Positions L := ⟨fun x => (P x).1,fun x => (P x).2⟩
  refine ⟨p,up45 _ g,?_⟩
  have v {a b c : L} (h : inside45 P a b (P c)) : False := by
    obtain ⟨l,r,r0,r1,e⟩ := h
    exact f a b l c trivial r r0 r1 e
  have inj {a b : L} (h : P a = P b) : a = b := I trivial trivial h
  intro a b c e t u m n
  have q := pieces45 p m
  have r := pieces45 p n
  change (u,t) = P a ∨ (u,t) = P b ∨ inside45 P a b (u,t) at q
  change (u,t) = P c ∨ (u,t) = P e ∨ inside45 P c e (u,t) at r
  rcases q with x|x|x <;> rcases r with y|y|y
  · exact .inl (inj (x.symm.trans y))
  · exact .inr (.inl (inj (x.symm.trans y)))
  · exact (v (x ▸ y : inside45 P c e (P a))).elim
  · exact .inr (.inr (.inl (inj (x.symm.trans y))))
  · exact .inr (.inr (.inr (inj (x.symm.trans y))))
  · exact (v (x ▸ y : inside45 P c e (P b))).elim
  · exact (v (y ▸ x : inside45 P a b (P c))).elim
  · exact (v (y ▸ x : inside45 P a b (P e))).elim
  · obtain ⟨l,s,s0,s1,z⟩ := x
    obtain ⟨j,w,w0,w1,b'⟩ := y
    left
    by_contra ne
    exact d a b c e l j (fun h => ne (congrArg Prod.fst h)) s w s0 s1 w0 w1 (z.trans b'.symm)

theorem interp45 (p : Positions L) {a b : L} (e : a ⋖ b) {r : ℝ}
    (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    let q := betweenPt (loc45 p a) (loc45 p b) r
    segment p a b q.2 q.1 := by
  exact ⟨.inr e,r,⟨r0,r1⟩,by simp [betweenPt,loc45];ring,by simp [betweenPt,loc45];ring⟩

theorem point45 (p : Positions L) (x : L) : segment p x x (p.ht x) (p.hor x) :=
  ⟨.inl rfl,0,⟨le_rfl,zero_le_one⟩,by ring,by ring⟩

theorem incident45 {p : Positions L} (h : straight p) {a b x : L} (e : a ⋖ b)
    {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (v : betweenPt (loc45 p a) (loc45 p b) r = loc45 p x) : x = a ∨ x = b := by
  have j := interp45 p e r0 r1
  dsimp only at j
  rw [v] at j
  have := h.2 x x a b _ _ (point45 p x) j
  tauto

theorem middle45 {p : Positions L} (h : straight p) {a b : L} (e : a ⋖ b)
    {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    let q := betweenPt (loc45 p a) (loc45 p b) r
    p.ht a < q.2 ∧ q.2 < p.ht b := by
  have u := h.1 e.1
  simp only [betweenPt,loc45]
  constructor <;> nlinarith

theorem flip45 (q w : ℝ × ℝ) (r : ℝ) : betweenPt w q (1-r) = betweenPt q w r := by
  apply Prod.ext <;> simp [betweenPt] <;> ring

theorem extend45 {a b c : ℝ × ℝ} {s t : ℝ}
    (h : betweenPt a b s = betweenPt a c t) (p : 0 < s) (l : s ≤ t) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ betweenPt a b r = c := by
  have q := p.trans_le l
  refine ⟨s/t,div_nonneg p.le q.le,(div_le_one q).mpr l,?_⟩
  apply Prod.ext
  · have z := congrArg Prod.fst h
    simp only [betweenPt] at z ⊢
    field_simp;linarith
  · have z := congrArg Prod.snd h
    simp only [betweenPt] at z ⊢
    field_simp;linarith

theorem flat45 (h : planar L) : flat (univ : Set L) := by
  obtain ⟨p,h⟩ := h
  refine ⟨loc45 p,?_,fun _ _ k => h.1 (link45.mp k).1,?_,?_⟩
  · intro x _ y _ k
    have hx : segment p x x (p.ht y) (p.hor y) := by
      have := point45 p x
      rw [show p.ht x = p.ht y from congrArg Prod.snd k,
        show p.hor x = p.hor y from congrArg Prod.fst k] at this
      exact this
    have := h.2 x x y y _ _ hx (point45 p y)
    tauto
  · intro a b l x _ t t0 t1 e
    have k := link45.mp l
    have q := middle45 h k t0 t1
    dsimp only at q
    rw [e] at q
    rcases incident45 h k t0.le t1.le e with rfl|rfl
    · exact (lt_irrefl _) q.1
    · exact (lt_irrefl _) q.2
  · intro a b c d l j ne s t s0 s1 t0 t1 e
    have u := link45.mp l
    have v := link45.mp j
    have g := middle45 h u s0 s1
    have k := middle45 h v t0 t1
    have q := interp45 p u s0.le s1.le
    have r := interp45 p v t0.le t1.le
    dsimp only at g k q r
    rw [e] at g q
    apply ne
    rcases h.2 a b c d _ _ q r with ac|ad|bc|bd
    · subst c
      rcases le_total s t with w|w
      · obtain ⟨m,m0,m1,z⟩ := extend45 e s0 w
        exact Prod.ext rfl ((incident45 h u m0 m1 z).resolve_left v.1.ne').symm
      · obtain ⟨m,m0,m1,z⟩ := extend45 e.symm t0 w
        exact Prod.ext rfl ((incident45 h v m0 m1 z).resolve_left u.1.ne')
    · subst d; exact (g.1.not_ge k.2.le).elim
    · subst c; exact (g.2.not_ge k.1.le).elim
    · subst d
      have z : betweenPt (loc45 p b) (loc45 p a) (1-s) =
          betweenPt (loc45 p b) (loc45 p c) (1-t) := by rw [flip45,flip45,e]
      rcases le_total (1-s) (1-t) with w|w
      · obtain ⟨m,m0,m1,i⟩ := extend45 z (sub_pos.mpr s1) w
        rw [← flip45] at i
        exact Prod.ext ((incident45 h u (sub_nonneg.mpr m1) (by linarith) i).resolve_right v.1.ne).symm rfl
      · obtain ⟨m,m0,m1,i⟩ := extend45 z.symm (sub_pos.mpr t1) w
        rw [← flip45] at i
        exact Prod.ext ((incident45 h v (sub_nonneg.mpr m1) (by linarith) i).resolve_right u.1.ne) rfl

variable {kc lc ac bc : ℕ} [NeZero kc] [NeZero lc]
    (E : Board kc lc ≃o Grid ac bc) {Ac : Set (Board kc lc)}
def rest45 (Ac : Set (Board kc lc)) := {y | E.symm y ∉ Ac}

theorem bi45 {h : isCut Ac} {p : Rem h} (u : doubleIrr p) :
    bi (rest45 E Ac) (E p.val) := by
  refine ⟨by simpa [rest45] using p.property,?_⟩
  intro x hx y hy t
  let r : Rem h := ⟨E.symm x,hx⟩
  let s : Rem h := ⟨E.symm y,hy⟩
  have v : r = p ∨ s = p := by
    rcases t with t|t
    · apply u.1 r s
      apply Subtype.ext
      change E.symm x ⊔ E.symm y = p.val
      rw [← E.symm.map_sup,← t,E.symm_apply_apply]
    · apply u.2 r s
      apply Subtype.ext
      change E.symm x ⊓ E.symm y = p.val
      rw [← E.symm.map_inf,← t,E.symm_apply_apply]
  rcases v with hx|hy
  · left;rw [← hx];exact E.apply_symm_apply x
  · right;rw [← hy];exact E.apply_symm_apply y

theorem edgeLink45 {h : isCut Ac} {x y : Grid ac bc} (v : link (rest45 E Ac) x y) :
    (⟨E.symm x,v.1⟩ : Rem h) ⋖ ⟨E.symm y,v.2.1⟩ := by
  refine ⟨E.symm.strictMono v.2.2.1,?_⟩
  intro z s t
  have wz : E z.val ∈ rest45 E Ac := by simpa [rest45] using z.property
  apply v.2.2.2 _ wz
  · exact (E.symm_apply_lt).mp (show E.symm x < z.val from s)
  · exact (E.lt_symm_apply).mp (show z.val < E.symm y from t)

def start45 (left : Bool) : Grid ac bc :=
  if left then (Fin.last ac,0) else (0,Fin.last bc)
def seq45 (left : Bool) (Ac : Set (Grid ac bc)) :=
  removeAt left (univ : Set (Grid ac bc)) (univ \ {start45 left}) ∧
    Relation.ReflTransGen (removeAt left) (univ \ {start45 left}) Ac

variable (left : Bool)
def align45 : Prop :=
  E (⊤,⊥) = start45 left ∧ ∀ (S : Set (Board kc lc)) (s : isCut S) (p : Rem s),
  (loc (E p.val)).2 = (gridPos s).ht p ∧
  (loc (E p.val)).1 = if left then (gridPos s).hor p else -(gridPos s).hor p

theorem move45 (v : align45 E left) {h : isCut Ac} {p : Rem h}
    (bc' : endpointOutside (gridPos h) false p) (u : doubleIrr p) :
    removeAt left (rest45 E Ac) (rest45 E (insert p.val Ac)) := by
  refine ⟨E p.val,bi45 E u,?_,?_⟩
  · intro x y e r r0 r1
    let i : Rem h := ⟨E.symm x,e.1⟩
    let j : Rem h := ⟨E.symm y,e.2.1⟩
    have c : i ⋖ j := edgeLink45 E (h:=h) e
    have w := v.2 Ac h i
    have z := v.2 Ac h j
    rw [show E i.val = x from E.apply_symm_apply _] at w
    rw [show E j.val = y from E.apply_symm_apply _] at z
    have ac := v.2 Ac h p
    dsimp only [betweenPt]
    rw [w.1,z.1,ac.1,w.2,z.2,ac.2]
    intro he
    have kc : (gridPos h).hor p ≤ (gridPos h).hor i + r * ((gridPos h).hor j - (gridPos h).hor i) :=
      bc' i j _ ⟨.inr c,r,⟨r0,r1⟩,by linear_combination -he,rfl⟩
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  · ext y
    simp only [rest45,Set.mem_ofPred,mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,
       E.symm_apply_eq]
    tauto

theorem follow45 (v : align45 E left) {n : ℕ} (u : cornerRun (n+1) Ac) :
    seq45 left (rest45 E Ac) := by
  induction n generalizing Ac with
  | zero =>
    obtain ⟨C,h,p,c,g,_,_,bc,hp,i,rfl,_⟩ := u
    have y := move45 E left v (bc.2 p hp) i
    have e : C = ∅ := c
    have r : rest45 E C = univ := by ext; simp [rest45,e]
    have z : rest45 E (insert p.val C) = univ \ {start45 left} := by
      ext x
      simp [rest45,e,g rfl,E.symm_apply_eq,v.1]
    rw [z] 
    rw [r,z] at y
    exact ⟨y,Relation.ReflTransGen.refl⟩
  | succ n ih =>
    obtain ⟨C,h,p,c,_,_,_,bc,hp,i,rfl,_⟩ := u
    exact ⟨(ih c).1,(ih c).2.tail (move45 E left v (bc.2 p hp) i)⟩

theorem after45 (v : align45 E left) {n : ℕ} (u : cornerRun n Ac) :
    afterCut left (rest45 E Ac) := by
  cases n with
  | zero =>
    have e : Ac = ∅ := u
    left; ext; simp [rest45,e]
  | succ n => exact .inr (follow45 E left v u)

theorem unpack45 {a b : ℕ} (u : corners L (a+1) (b+1)) :
    ∃ (A B : Set (Grid a b)), afterCut true A ∧ afterCut false B ∧
      ∃ f : L → Grid a b, range f = A ∩ B ∧ ∀ x y, f x ≤ f y ↔ x ≤ y := by
  obtain ⟨A,B,m,n,p,q,_,⟨e⟩⟩ := u
  let F : Grid a b ≃o Grid a b := OrderIso.refl _
  let G : Grid b a ≃o Grid a b := OrderIso.prodComm
  have c : align45 F true := ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  have d : align45 G false := by
    refine ⟨rfl,fun _ h t => ⟨?_,?_⟩⟩
    · exact add_comm ((col t).val : ℝ) ((row t).val : ℝ)
    · change ((row t).val:ℝ) - (col t).val = -((col t).val - (row t).val)
      ring
  refine ⟨_,_,after45 F true c p,after45 G false d q,fun x => (e x).val,?_,fun _ _ => e.le_iff_le⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact (e z).property
  · intro h
    let y : {z : Grid a b // z ∉ A ∧ z.swap ∉ B} := ⟨x,h⟩
    exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

theorem solution : Audit.A9808.claim_1 ↔ Audit.A9808s1.claim_1 := by
  constructor
  · intro h' K _ _ _ h
    let _ : Fintype K := Fintype.ofFinite _
    let _ : BoundedOrder K := Fintype.toBoundedOrder _
    obtain ⟨k,l,hk,hl,p,q,u,_⟩ := h' K (planar45 h) (fun _ _ _ => inf_sup_left _ _ _)
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l => exact ⟨k,l,unpack45 u⟩
  · intro h L a b c d e f
    let _ : Fintype L := Fintype.ofFinite _
    let _ : DistribLattice L := DistribLattice.ofInfSupLe fun x y z => (f x y z).le
    obtain ⟨_,_,_,_,_,_,w,_,j⟩ := h L (flat45 e)
    exact mapped45 w j

end Sub.S11159
