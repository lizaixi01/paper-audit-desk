import Mathlib
import Audit.A4251

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7646

open Audit.A4251

open scoped Classical
open Finset

-- Project to a plane with distinct horizontal coordinates and no vertical lines.
structure Plot (P L : Type) where
  X : P → ℝ
  Y : P → ℝ
  A : L → ℝ
  B : L → ℝ
  injX : Function.Injective X
  distinguish : ∀ l r, A l = A r → B l = B r → l = r

variable {P L : Type} [Fintype P] [Fintype L]

def onPlot (D : Plot P L) (v : P) (l : L) : Prop := D.Y v = D.A l * D.X v + D.B l

noncomputable def value (D : Plot P L) (l : L) (x : ℝ) : ℝ := D.A l*x + D.B l

theorem two_points (D : Plot P L) {l r : L} {x z : ℝ} (ne : x ≠ z)
    (a : value D l x = value D r x) (b : value D l z = value D r z) : l = r := by
  unfold value at a b
  have mul : (D.A l - D.A r)*(x-z) = 0 := by linear_combination a - b
  have s := sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_right (sub_ne_zero.mpr ne))
  exact D.distinguish l r s (by rw [s] at a; exact add_left_cancel a)

noncomputable def marked (D : Plot P L) : Finset (P × L) :=
  Finset.univ.filter fun e => onPlot D e.1 e.2

noncomputable def strokes (D : Plot P L) : Finset (P × L) :=
  (marked D).filter fun e => ∃ w, onPlot D w e.2 ∧ D.X e.1 < D.X w

theorem source_on {D : Plot P L} {e} (he : e ∈ strokes D) : onPlot D e.1 e.2 :=
  (mem_filter.mp (mem_filter.mp he).1).2

theorem successor (D : Plot P L) (e : P × L) (he : e ∈ strokes D) :
    ∃ w, onPlot D w e.2 ∧ D.X e.1 < D.X w ∧
      ∀ v, onPlot D v e.2 → D.X e.1 < D.X v → D.X w ≤ D.X v := by
  let U := Finset.univ.filter fun v => onPlot D v e.2 ∧ D.X e.1 < D.X v
  obtain ⟨u,hu⟩ := (mem_filter.mp he).2
  obtain ⟨w,hw,h⟩ := U.exists_min_image D.X ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  exact ⟨w,(mem_filter.mp hw).2.1,(mem_filter.mp hw).2.2,fun v a b =>
    h v (mem_filter.mpr ⟨mem_univ _,a,b⟩)⟩

noncomputable def finish (D : Plot P L) (e : P × L) :=
  if h : e ∈ strokes D then (successor D e h).choose else e.1

variable {D : Plot P L} {e f : P × L}

theorem endpoint (he : e ∈ strokes D) :
    onPlot D (finish D e) e.2 ∧ D.X e.1 < D.X (finish D e) ∧
    ∀ v, onPlot D v e.2 → D.X e.1 < D.X v → D.X (finish D e) ≤ D.X v := by
  rw [finish,dite_eq_left he]
  exact (successor D e he).choose_spec

theorem edge_lower (D : Plot P L) {k : ℕ}
    (h : ∀ v, k ≤ (Finset.univ.filter (onPlot D v)).card) :
    Fintype.card P * k ≤ (strokes D).card + Fintype.card L := by
  have proj : Set.MapsTo Prod.fst (↑(marked D) : Set (P × L)) (↑(Finset.univ : Finset P) : Set P) :=
    fun _ _ => Finset.mem_univ _
  have total := Finset.card_eq_sum_card_fiberwise proj
  have low (v) (_ : v ∈ Finset.univ) : k ≤ ((marked D).filter fun e => e.1 = v).card := by
    apply (h v).trans
    apply Finset.card_le_card_of_injOn (fun l => (v,l))
    · exact fun _ h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
    exact fun _ _ _ _ e => congrArg Prod.snd e
  have bd := Finset.sum_le_sum low
  rw [← total,sum_const,smul_eq_mul,card_univ] at bd
  have rest : (marked D \ strokes D).card ≤ Fintype.card L := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn Prod.snd (by intro; simp)
    rintro ⟨u,l⟩ a ⟨v,r⟩ b e
    change l = r at e
    subst r
    obtain ⟨ma,na⟩ := mem_sdiff.mp a
    obtain ⟨mb,nb⟩ := mem_sdiff.mp b
    rcases lt_trichotomy (D.X u) (D.X v) with l|l|l
    · exact False.elim (na (mem_filter.mpr ⟨ma,v,(mem_filter.mp mb).2,l⟩))
    · exact Prod.ext (D.injX l) rfl
    exact False.elim (nb (mem_filter.mpr ⟨mb,u,(mem_filter.mp ma).2,l⟩))
  have z := Finset.card_le_card_sdiff_add_card (s:=marked D) (t:=strokes D)
  omega

def interiorX (D : Plot P L) (e : P × L) (s : ℝ) :=
  D.X e.1 < s ∧ s < D.X (finish D e)

def crosses (D : Plot P L) (e f : P × L) :=
  e.2 ≠ f.2 ∧ ∃ s, interiorX D e s ∧ interiorX D f s ∧ value D e.2 s = value D f.2 s

noncomputable def crossSet (D : Plot P L) :=
  ((strokes D) ×ˢ (strokes D)).filter fun p => crosses D p.1 p.2

theorem same_stroke (he : e ∈ strokes D) (hf : f ∈ strokes D) {x}
    (xe : interiorX D e x) (xf : interiorX D f x) (same : e.2 = f.2) : e = f := by
  have me := source_on he
  have mf := source_on hf
  rw [← same] at mf
  rcases lt_trichotomy (D.X e.1) (D.X f.1) with l|l|l
  · exact False.elim ((not_lt.mpr ((endpoint he).2.2 _ mf l)) (xf.1.trans xe.2))
  · exact Prod.ext (D.injX l) same
  rw [same] at me
  exact False.elim ((not_lt.mpr ((endpoint hf).2.2 _ me l)) (xe.1.trans xf.2))

theorem crossing_count (D : Plot P L) : (crossSet D).card ≤ Fintype.card L ^ 2 := by
  have e : (Finset.univ : Finset (L × L)).card = Fintype.card L ^ 2 := by simp [pow_two]
  rw [← e]
  apply Finset.card_le_card_of_injOn (fun p => (p.1.2,p.2.2)) (by intro; simp)
  rintro ⟨u,v⟩ g ⟨w,z⟩ h eq
  obtain ⟨m,ne,x,ux,vx,hx⟩ := mem_filter.mp g
  obtain ⟨n,_,y,wy,zy,hy⟩ := mem_filter.mp h
  obtain ⟨mu,mv⟩ := mem_product.mp m
  obtain ⟨mw,mz⟩ := mem_product.mp n
  change (u.2,v.2) = (w.2,z.2) at eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have e : x = y := by
    by_contra bad
    apply ne
    apply two_points D bad hx
    change value D u.2 y = value D v.2 y
    rw [a,b]; exact hy
  subst y
  exact Prod.ext (same_stroke mu mw ux wy a) (same_stroke mv mz vx zy b)

variable {T : Finset (P × L)} {W : Finset P} {g j : P × L}

def planeEdges (D : Plot P L) (W : Finset P) (T : Finset (P × L)) :=
  (∀ e ∈ T, e ∈ strokes D ∧ e.1 ∈ W ∧ finish D e ∈ W) ∧
    ∀ e ∈ T, ∀ f ∈ T, ¬ crosses D e f

theorem ordered_height (he : e ∈ strokes D) (hf : f ∈ strokes D)
    (same : e.1 = f.1) {x} (hx : D.X e.1 < x) (s : D.A e.2 < D.A f.2) :
    value D e.2 x < value D f.2 x := by
  have l := source_on he
  have r := source_on hf
  rw [← same] at r
  unfold onPlot at l r
  unfold value
  nlinarith [mul_pos (sub_pos.mpr s) (sub_pos.mpr hx)]

theorem same_slope (he : e ∈ strokes D) (hf : f ∈ strokes D)
    (same : e.1 = f.1) (s : D.A e.2 = D.A f.2) : e = f := by
  have l := source_on he
  have r := source_on hf
  unfold onPlot at l r
  rw [← same,← s] at r
  exact Prod.ext same (D.distinguish _ _ s (add_left_cancel (l.symm.trans r)))

structure Wedge (D : Plot P L) (T : Finset (P × L)) (e f : P × L) : Prop where
  low : e ∈ T
  high : f ∈ T
  common : e.1 = f.1
  tilt : D.A e.2 < D.A f.2
  consecutive : ∀ u ∈ T, u.1 = e.1 → D.A e.2 < D.A u.2 → D.A f.2 ≤ D.A u.2

def wedgeVertices (D : Plot P L) (e f : P × L) (v : P) :=
  D.X e.1 < D.X v ∧ D.X v ≤ D.X (finish D e) ∧ D.X v ≤ D.X (finish D f) ∧
    value D e.2 (D.X v) ≤ D.Y v ∧ D.Y v ≤ value D f.2 (D.X v)

def firstVertex (D : Plot P L) (W : Finset P) (e f : P × L) (v : P) :=
  wedgeVertices D e f v ∧ ∀ u ∈ W, wedgeVertices D e f u → D.X v ≤ D.X u

-- Each opening between consecutive segments is charged to the first vertex
-- in its closed vertical interval. One of the two right endpoints qualifies.
theorem wedge_first (plan : planeEdges D W T) (gap : Wedge D T e f) :
    ∃ v ∈ W, firstVertex D W e f v := by
  obtain ⟨he,_,ue⟩ := plan.1 _ gap.low
  obtain ⟨hf,_,uf⟩ := plan.1 _ gap.high
  have eligible : (W.filter (wedgeVertices D e f)).Nonempty := by
    obtain ⟨a,b,_⟩ := endpoint he
    obtain ⟨c,d,_⟩ := endpoint hf
    change D.Y (finish D e) = value D e.2 _ at a
    change D.Y (finish D f) = value D f.2 _ at c
    rw [← gap.common] at d
    rcases le_total (D.X (finish D e)) (D.X (finish D f)) with l|l
    · exact ⟨_,mem_filter.mpr ⟨ue,b,le_rfl,l,a.ge,
        a.le.trans (ordered_height he hf gap.common b gap.tilt).le⟩⟩
    exact ⟨_,mem_filter.mpr ⟨uf,d,l,le_rfl,
      (ordered_height he hf gap.common d gap.tilt).le.trans c.ge,c.le⟩⟩
  obtain ⟨v,hv,min⟩ := Finset.exists_min_image _ D.X eligible
  obtain ⟨vw,inside⟩ := mem_filter.mp hv
  exact ⟨v,vw,inside,fun u hu h => min u (mem_filter.mpr ⟨hu,h⟩)⟩

-- When neither open segment intersects the other, their vertical order
-- cannot reverse over any subinterval of their common horizontal extent.
theorem cannot_pass (no : ¬ crosses D e f) {a b : ℝ} (lt : a < b)
    (ea : D.X e.1 ≤ a) (fa : D.X f.1 ≤ a)
    (eb : b ≤ D.X (finish D e)) (fb : b ≤ D.X (finish D f))
    (s : value D e.2 a < value D f.2 a) : value D e.2 b ≤ value D f.2 b := by
  by_contra! bad
  have cont : Continuous (fun x => value D e.2 x - value D f.2 x) := by unfold value; fun_prop
  obtain ⟨z,hz,h⟩ := intermediate_value_Ioo lt.le cont.continuousOn
    (show 0 ∈ Set.Ioo (value D e.2 a - value D f.2 a) (value D e.2 b - value D f.2 b)
      from ⟨sub_neg.mpr s,sub_pos.mpr bad⟩)
  apply no
  exact ⟨fun eq => by rw [eq] at s; exact lt_irrefl _ s,z,
    ⟨ea.trans_lt hz.1,hz.2.trans_le eb⟩,⟨fa.trans_lt hz.1,hz.2.trans_le fb⟩,sub_eq_zero.mp h⟩

noncomputable def side (D : Plot P L) (e f : P × L) (v : P) : Fin 3 :=
  if value D e.2 (D.X v) = D.Y v then 0 else
  if D.Y v = value D f.2 (D.X v) then 1 else 2

theorem opposite_sides {v : P} (plan : planeEdges D W T) (one : Wedge D T e f)
    (two : Wedge D T g j) (first : firstVertex D W e f v)
    (second : firstVertex D W g j v) (le : value D f.2 (D.X v) ≤ value D g.2 (D.X v)) :
    side D e f v ≠ side D g j v := by
  have a := first.1.2.2.2.2
  have b := second.1.2.2.2.1
  have c := ordered_height (plan.1 _ one.low).1 (plan.1 _ one.high).1 one.common
    first.1.1 one.tilt
  have x : value D e.2 (D.X v) ≠ D.Y v := by linarith
  have y : D.Y v = value D f.2 (D.X v) := by linarith
  have z : value D g.2 (D.X v) = D.Y v := by linarith
  rw [side,ite_eq_right x,ite_eq_left y,side,ite_eq_left z]
  decide

theorem later_source {v : P} (plan : planeEdges D W T) (one : Wedge D T e f)
    (two : Wedge D T g j) (first : firstVertex D W e f v)
    (second : firstVertex D W g j v) (lt : D.X e.1 < D.X g.1) :
    side D e f v ≠ side D g j v := by
  obtain ⟨a,b,c,l,u⟩ := first.1
  obtain ⟨a',b',c',l',u'⟩ := second.1
  by_cases low : D.Y g.1 < value D e.2 (D.X g.1)
  · have same : value D j.2 (D.X g.1) = D.Y g.1 := by
      rw [two.common]; exact (source_on (plan.1 _ two.high).1).symm
    have step := cannot_pass (plan.2 _ two.high _ one.low) a'
      (by rw [two.common]) lt.le c' b (same.trans_lt low)
    exact Ne.symm (opposite_sides plan two one second first step)
  have high : value D f.2 (D.X g.1) < D.Y g.1 := by
    by_contra! k
    exact (not_le.mpr a') (first.2 g.1 (plan.1 _ two.low).2.1
      ⟨lt,a'.le.trans b,a'.le.trans c,le_of_not_gt low,k⟩)
  have same : value D g.2 (D.X g.1) = D.Y g.1 := (source_on (plan.1 _ two.low).1).symm
  have step := cannot_pass (plan.2 _ one.high _ two.low) a'
    (by rw [← one.common];exact lt.le) le_rfl c b' (high.trans_eq same.symm)
  exact opposite_sides plan one two first second step

theorem same_origin {v : P} (plan : planeEdges D W T) (one : Wedge D T e f)
    (two : Wedge D T g j) (first : firstVertex D W e f v)
    (second : firstVertex D W g j v) (same : e.1 = g.1) (lt : D.A e.2 < D.A g.2) :
    side D e f v ≠ side D g j v := by
  apply opposite_sides plan one two first second
  have fg := one.common.symm.trans same
  have he := (plan.1 _ one.high).1
  have hg := (plan.1 _ two.low).1
  rcases (one.consecutive _ two.low same.symm lt).eq_or_lt with eq|le
  · rw [same_slope he hg fg eq]
  have t : D.X f.1 < D.X v := by rw [← one.common]; exact first.1.1
  exact (ordered_height he hg fg t le).le

theorem unique_slot {v : P} (plan : planeEdges D W T) (one : Wedge D T e f)
    (two : Wedge D T g j) (first : firstVertex D W e f v)
    (second : firstVertex D W g j v) (eq : side D e f v = side D g j v) : e = g := by
  rcases lt_trichotomy (D.X e.1) (D.X g.1) with l|l|l
  · exact False.elim (later_source plan one two first second l eq)
  · have s := D.injX l
    rcases lt_trichotomy (D.A e.2) (D.A g.2) with u|u|u
    · exact False.elim (same_origin plan one two first second s u eq)
    · exact same_slope (plan.1 _ one.low).1 (plan.1 _ two.low).1 s u
    exact False.elim (same_origin plan two one second first s.symm u eq.symm)
  exact False.elim (later_source plan two one second first l eq.symm)

theorem plane_bound (plan : planeEdges D W T) : T.card ≤ 4 * W.card := by
  let A := T.filter fun e => ∃ u ∈ T, u.1 = e.1 ∧ D.A e.2 < D.A u.2
  have hgap (e) (he : e ∈ A) : ∃ f, Wedge D T e f := by
    obtain ⟨et,u,ut,ue,ul⟩ := mem_filter.mp he
    let F := T.filter fun v => v.1 = e.1 ∧ D.A e.2 < D.A v.2
    obtain ⟨f,hf,mn⟩ := F.exists_min_image (fun v => D.A v.2)
      ⟨u,mem_filter.mpr ⟨ut,ue,ul⟩⟩
    obtain ⟨ft,fe,l⟩ := mem_filter.mp hf
    exact ⟨f,et,ft,fe.symm,l,fun v vt ve vp => mn v (mem_filter.mpr ⟨vt,ve,vp⟩)⟩
  have many : A.card ≤ W.card * 3 := by
    let loc (e : A) := (hgap e.val e.property).choose
    have ok (e : A) : Wedge D T e.val (loc e) := (hgap e.val e.property).choose_spec
    choose v mem first using fun e : A => wedge_first plan (ok e)
    let mark : ↥A → ↥W × Fin 3 := fun e => (⟨v e,mem e⟩,side D e.val (loc e) (v e))
    have inj : Function.Injective mark := by
      intro a b eq
      have ve : v a = v b := congrArg (fun p : ↥W × Fin 3 => p.1.val) eq
      have se : side D a.val (loc a) (v a) = side D b.val (loc b) (v b) := congrArg Prod.snd eq
      have ha := first a
      rw [ve] at ha se
      exact Subtype.ext (unique_slot plan (ok a) (ok b) ha (first b) se)
    simpa using Fintype.card_le_of_injective mark inj
  have rest : (T \ A).card ≤ W.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun u hu => (plan.1 u (mem_sdiff.mp hu).1).2.1
    intro u hu v hv ev
    obtain ⟨ut,un⟩ := mem_sdiff.mp hu
    obtain ⟨vt,vn⟩ := mem_sdiff.mp hv
    apply same_slope (plan.1 _ ut).1 (plan.1 _ vt).1 ev
    rcases lt_trichotomy (D.A u.2) (D.A v.2) with h|h|h
    · exact False.elim (un (mem_filter.mpr ⟨ut,v,vt,ev.symm,h⟩))
    · exact h
    exact False.elim (vn (mem_filter.mpr ⟨vt,u,ut,ev,h⟩))
  have := Finset.card_le_card_sdiff_add_card (s:=T) (t:=A)
  omega

theorem with_crossings (D : Plot P L) (W : Finset P) (T : Finset (P × L))
    (endpoints : ∀ e ∈ T, e ∈ strokes D ∧ e.1 ∈ W ∧ finish D e ∈ W) :
    T.card ≤ 4 * W.card + ((T ×ˢ T).filter (fun z => crosses D z.1 z.2)).card := by
  let B := (T ×ˢ T).filter (fun z => crosses D z.1 z.2)
  have plane : planeEdges D W (T \ B.image Prod.fst) := by
    refine ⟨fun e he => endpoints e (mem_sdiff.mp he).1,?_⟩
    intro e he f hf c
    have em := (mem_sdiff.mp he).1
    have fm := (mem_sdiff.mp hf).1
    exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨(e,f),mem_filter.mpr
      ⟨mem_product.mpr ⟨em,fm⟩,c⟩,rfl⟩)
  exact Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add (plane_bound plane) Finset.card_image_le)

-- A crossing in the two open segments requires four distinct endpoints.
theorem distinct_cross (he : e ∈ strokes D) (hf : f ∈ strokes D) (c : crosses D e f) :
    ({e.1,finish D e,f.1,finish D f} : Finset P).card = 4 := by
  obtain ⟨ne,t,te,tf,v⟩ := c
  have sep (x y : P) (pe : onPlot D x e.2) (pf : onPlot D y f.2) (l : D.X x ≠ t) :
      x ≠ y := by
    intro eq
    subst y
    exact ne (two_points D l (pe.symm.trans pf) v)
  have a : e.1 ≠ finish D e := fun eq => (endpoint he).2.1.ne (congrArg _ eq)
  have b : f.1 ≠ finish D f := fun eq => (endpoint hf).2.1.ne (congrArg _ eq)
  have u := sep _ _ (source_on he) (source_on hf) te.1.ne
  have w := sep _ _ (source_on he) (endpoint hf).1 te.1.ne
  have x := sep _ _ (endpoint he).1 (source_on hf) te.2.ne'
  have y := sep _ _ (endpoint he).1 (endpoint hf).1 te.2.ne'
  simp [a,b,u,w,x,y]

def colourOK {r : ℕ} (z : Fin r) (f : P → Fin r) (s : Finset P) : Prop :=
  ∀ u ∈ s, f u = z

theorem colour_count {r : ℕ} (z : Fin r) (s : Finset P) :
    (Finset.univ.filter (fun f : P → Fin r => colourOK z f s)).card * r^s.card =
      r^(Fintype.card P) := by
  let U := fun i : P => if i ∈ s then ({z} : Finset (Fin r)) else Finset.univ
  have eq : Finset.univ.filter (fun f : P → Fin r => colourOK z f s) = Fintype.piFinset U := by
    apply Finset.ext
    intro f
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),Fintype.mem_piFinset]
    unfold U colourOK
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [hi,h]
    intro h i hi
    simpa [hi] using h i
  have sizes (i) : (U i).card = if i ∈ s then 1 else r := by
    by_cases hi : i ∈ s <;> simp [U,hi]
  rw [eq,Fintype.card_piFinset]
  simp_rw [sizes]
  rw [Finset.prod_ite,Finset.prod_const,one_pow,one_mul,Finset.prod_const,← pow_add]
  have comp : Finset.univ.filter (fun i => i ∉ s) = sᶜ := by ext; simp
  rw [comp,card_compl,Nat.sub_add_cancel (card_le_univ s)]

theorem colour_avg {r : ℕ} (z : Fin r) {I : Type} (E : Finset I) (slot : I → Finset P)
    (d : ℕ) (cnt : ∀ i ∈ E, (slot i).card = d) :
    (∑ f : P → Fin r, (E.filter (fun i => colourOK z f (slot i))).card) * r^d =
      E.card * r^(Fintype.card P) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm,Finset.sum_mul]
  calc
    _ = ∑ _i ∈ E, r^(Fintype.card P) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.card_filter,← cnt i hi]
      exact colour_count z _
    _ = _ := by rw [sum_const,smul_eq_mul]

noncomputable def ends (D : Plot P L) (e : P × L) : Finset P :=
  {e.1,finish D e}

noncomputable def four (D : Plot P L) (u : (P × L) × (P × L)) : Finset P :=
  {u.1.1,finish D u.1,u.2.1,finish D u.2}

theorem coloured_bound (D : Plot P L) {r : ℕ} (z : Fin r) (f : P → Fin r) :
    ((strokes D).filter (fun e => colourOK z f (ends D e))).card ≤
    4 * (Finset.univ.filter (fun u => colourOK z f {u})).card +
    ((crossSet D).filter (fun p => colourOK z f (four D p))).card := by
  let W := Finset.univ.filter (fun u => colourOK z f {u})
  let T := (strokes D).filter (fun e => colourOK z f (ends D e))
  have endp (e) (he : e ∈ T) : e ∈ strokes D ∧ e.1 ∈ W ∧ finish D e ∈ W := by
    obtain ⟨a,b⟩ := mem_filter.mp he
    simp [W,colourOK,ends] at b ⊢
    exact ⟨a,b⟩
  refine (with_crossings D W T endp).trans (Nat.add_le_add_left (card_le_card ?_) _)
  rintro ⟨e,g⟩ he
  obtain ⟨m,c⟩ := mem_filter.mp he
  obtain ⟨a,b⟩ := mem_product.mp m
  obtain ⟨e1,e2⟩ := mem_filter.mp a
  obtain ⟨g1,g2⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨e1,g1⟩,c⟩,?_⟩
  simp [colourOK,ends,four] at e2 g2 ⊢
  exact ⟨e2.1,e2.2,g2⟩

theorem crossing_lemma (D : Plot P L) {r : ℕ} (hr : 0 < r) :
    (strokes D).card * r^2 ≤ 4 * Fintype.card P * r^3 + Fintype.card L ^ 2 := by
  let z : Fin r := ⟨0,hr⟩
  have e := colour_avg z (strokes D) (ends D) 2 (by
    intro a h
    have ne : a.1 ≠ finish D a := fun eq => (endpoint h).2.1.ne (congrArg _ eq)
    simp [ends,ne])
  have c := colour_avg z (crossSet D) (four D) 4 (by
    rintro ⟨a,b⟩ h
    obtain ⟨k,cr⟩ := mem_filter.mp h
    exact distinct_cross (mem_product.mp k).1 (mem_product.mp k).2 cr)
  have v := colour_avg z (Finset.univ : Finset P) (fun u => ({u} : Finset P)) 1 (by simp)
  rw [card_univ,pow_one] at v
  have tot := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => coloured_bound D z f)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at tot
  have h := Nat.mul_le_mul_right (r^4) tot
  rw [add_mul,c] at h
  have e' : ∀ a : ℕ, a*r^4 = a*r^2*r^2 := fun a => by ring
  have v' : ∀ a : ℕ, 4*a*r^4 = 4*(a*r)*r^3 := fun a => by ring
  rw [e',e,v',v] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hr (Fintype.card P))
  have last := Nat.mul_le_mul_right (r^Fintype.card P) (crossing_count D)
  nlinarith only [last,h]

theorem small_plot {k : ℕ} (high : 2 ≤ k)
    (h : ∀ v, k ≤ (Finset.univ.filter (onPlot D v)).card) :
    Fintype.card P ≤ Fintype.card L ^ 2 := by
  have pair (v) : ∃ l r, onPlot D v l ∧ onPlot D v r ∧ l ≠ r := by
    obtain ⟨l,hl,r,hr,ne⟩ := Finset.one_lt_card.mp (high.trans (h v))
    exact ⟨l,r,(mem_filter.mp hl).2,(mem_filter.mp hr).2,ne⟩
  choose l r good using pair
  let f := fun v => (l v, r v)
  have inj : Function.Injective f := by
    intro u v eq
    by_contra ne
    have e : l u = l v := congrArg Prod.fst eq
    have a : r u = r v := congrArg Prod.snd eq
    exact (good u).2.2 (two_points D (D.injX.ne ne) ((good u).1.symm.trans (good u).2.1)
      (by rw [e,a];exact (good v).1.symm.trans (good v).2.1))
  simpa [pow_two] using Fintype.card_le_of_injective f inj

theorem st_arith {N M E k : ℕ} (hk : 8 ≤ k) (inc : N*k ≤ E+M)
    (cross : E*(k/8)^2 ≤ 4*N*(k/8)^3+M^2) :
    N*k^3 ≤ 512*(M^2+M*k^2) := by
  let r := k/8
  have ge : 8*r ≤ k := by unfold r; omega
  have le : k ≤ 16*r := by unfold r; omega
  have d : N*k*r^2 ≤ 2*(M^2 + M*r^2) := by
    have i := Nat.mul_le_mul_right (r^2) inc
    have g := Nat.mul_le_mul_left (N*r^2) ge
    change E*r^2 ≤ 4*N*r^3+M^2 at cross
    nlinarith only [i,g,cross]
  calc
    N*k^3 = N*k*k^2 := by ring
    _ ≤ N*k*(16*r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = 256 * (N*k*r^2) := by ring
    _ ≤ 256 * (2*(M^2+M*r^2)) := Nat.mul_le_mul_left _ d
    _ = 512*(M^2+M*r^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _)

theorem plot_bound {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ v, k ≤ (Finset.univ.filter (onPlot D v)).card) :
    (Fintype.card P:ℝ) ≤ 512 * ((Fintype.card L:ℝ)^2 / (k:ℝ)^3 + (Fintype.card L:ℝ) / k) := by
  have bound : Fintype.card P * k^3 ≤ 512 * (Fintype.card L^2 + Fintype.card L * k^2) := by
    by_cases hi : 8 ≤ k
    · exact st_arith hi (edge_lower D h) (crossing_lemma D (by omega))
    have l := small_plot hk h
    have m := Nat.mul_le_mul l (Nat.pow_le_pow_left (show k ≤ 8 by omega) 3)
    norm_num at m
    nlinarith
  have cast : (Fintype.card P:ℝ)*(k:ℝ)^3 ≤
      512*((Fintype.card L:ℝ)^2+(Fintype.card L:ℝ)*(k:ℝ)^2) := by exact_mod_cast bound
  have p : 0 < (k:ℝ) := by positivity
  field_simp
  <;> linarith

theorem st_model {n : ℕ} (l : GeoLine n) : ∃ p v : Vec n, v ≠ 0 ∧
    ∀ x, x ∈ l.val ↔ ∃ t : ℝ, x = p+t • v := by
  have nz : l.val.direction ≠ ⊥ := by
    intro z
    have e := l.property
    rw [z] at e
    simp at e
  have ne : l.val ≠ ⊥ := by
    intro e
    apply nz
    rw [e,AffineSubspace.direction_bot]
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot l.val).mpr ne
  obtain ⟨v,hv,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have eq : ℝ ∙ v = l.val.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      ((finrank_span_singleton vn).trans l.property.symm)
  refine ⟨p,v,vn,?_⟩
  intro x
  constructor
  · intro hx
    have d : x-p ∈ l.val.direction := AffineSubspace.vsub_mem_direction hx hp
    rw [← eq] at d
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp d
    exact ⟨t,by rw [ht]; abel⟩
  rintro ⟨t,rfl⟩
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.val.direction.smul_mem t hv) hp

theorem separating_form {n : ℕ} (S : Finset (Vec n)) :
    ∃ f : Vec n →ₗ[ℝ] ℝ, Set.InjOn f ↑S := by
  let U := (S ×ˢ S).filter fun t => t.1 ≠ t.2
  obtain ⟨f,h⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℝ)
    (fun t : U => t.val.1-t.val.2)
    (fun t => sub_ne_zero.mpr (mem_filter.mp t.property).2)
  refine ⟨f,?_⟩
  intro x hx y hy e
  by_contra ne
  have nz := h ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩⟩
  exact nz (by change f (x-y) = 0; rw [map_sub,e,sub_self])

theorem projected_plot {n : ℕ} (V : Finset (Vec n)) (S : Finset (GeoLine n)) :
    ∃ D : Plot (↥V) (↥S), ∀ x : V, ∀ l : S, x.val ∈ l.val.val → onPlot D x l := by
  choose o v ne line using fun l : S => st_model l.val
  let R := insert 0 (V ∪ Finset.univ.image v)
  obtain ⟨X,ix⟩ := separating_form R
  have non (l) : X (v l) ≠ 0 := by
    intro z
    have vl : v l ∈ R := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v (mem_univ _)))
    exact ne l (ix vl (mem_insert_self _ _) (z.trans (map_zero X).symm))
  let w := fun l => (X (v l))⁻¹ • v l
  let p := fun l => o l - X (o l) • w l
  have param (l) (x : Vec n) : x ∈ l.val.val ↔ ∃ t : ℝ, x = p l + t • w l := by
    rw [line]
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨X (o l) + t*X (v l),?_⟩
      unfold p
      rw [add_smul,mul_smul]
      have ident : X (v l) • w l = v l := by
        unfold w; rw [smul_smul,mul_inv_cancel₀ (non l),one_smul]
      rw [ident]; abel
    rintro ⟨t,rfl⟩
    refine ⟨(t-X (o l))*(X (v l))⁻¹,?_⟩
    unfold p w
    rw [mul_smul,sub_smul]
    abel
  have unit (l) : X (w l) = 1 := by
    unfold w;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (non l)]
  let U := Finset.univ.image w ∪ Finset.univ.image p
  obtain ⟨Y,iy⟩ := separating_form U
  have wm (l) : w l ∈ U := mem_union_left _ (mem_image_of_mem w (mem_univ _))
  have pm (l) : p l ∈ U := mem_union_right _ (mem_image_of_mem p (mem_univ _))
  have different (l r) (a : Y (w l) = Y (w r)) (b : Y (p l) = Y (p r)) : l = r := by
    have e := iy (wm l) (wm r) a
    have f := iy (pm l) (pm r) b
    apply Subtype.ext
    apply Subtype.ext
    ext x
    rw [param,param,e,f]
  have inj : Function.Injective (fun x : V => X x.val) := by
    intro a b e
    exact Subtype.ext (ix (mem_insert_of_mem (mem_union_left _ a.property))
      (mem_insert_of_mem (mem_union_left _ b.property)) e)
  refine ⟨⟨fun x => X x.val, fun x => Y x.val, fun l => Y (w l), fun l => Y (p l),
    inj,different⟩,?_⟩
  intro x l hx
  obtain ⟨t,ht⟩ := (param _ _).mp hx
  change Y x.val = Y (w l)*X x.val + Y (p l)
  have zero : X (p l) = 0 := by unfold p; simp [unit]
  rw [ht,map_add,map_add,map_smul Y t (w l),map_smul X t (w l),unit,zero]
  simp [mul_comm,add_comm]

theorem two_on_line {n : ℕ} {a b : Vec n} {l : GeoLine n}
    (ha : a ∈ l.val) (hb : b ∈ l.val) (ne : a ≠ b) (x : Vec n) :
    x ∈ l.val ↔ ∃ t : ℝ, x = a+t • (b-a) := by
  have d : b-a ∈ l.val.direction := AffineSubspace.vsub_mem_direction hb ha
  have e : ℝ ∙ (b-a) = l.val.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr d)
      ((finrank_span_singleton (sub_ne_zero.mpr ne.symm)).trans l.property.symm)
  constructor
  · intro hx
    have di : x-a ∈ l.val.direction := AffineSubspace.vsub_mem_direction hx ha
    rw [← e] at di
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp di
    exact ⟨t,by rw [ht]; abel⟩
  rintro ⟨t,rfl⟩
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.val.direction.smul_mem t d) ha

theorem finite_rich {n k : ℕ} (S : Finset (GeoLine n)) (hk : 2 ≤ k) :
    (richPointSet S k).Finite := by
  let meet := fun a b : GeoLine n => {x | x ∈ a.val ∧ x ∈ b.val ∧ a ≠ b}
  have small (a b) : (meet a b).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra ne
    apply hx.2.2
    apply Subtype.ext
    ext z
    exact (two_on_line hx.1 hy.1 ne z).trans (two_on_line hx.2.1 hy.2.1 ne z).symm
  have f : (⋃ a ∈ (S : Set _), ⋃ b ∈ (S : Set _), meet a b).Finite :=
    S.finite_toSet.biUnion fun a _ => S.finite_toSet.biUnion fun b _ => small a b
  apply f.subset
  intro x hx
  have l : 2 ≤ (S.filter (fun a => x ∈ a.val)).card := hk.trans hx
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp l
  obtain ⟨a1,a2⟩ := mem_filter.mp ha
  obtain ⟨b1,b2⟩ := mem_filter.mp hb
  exact Set.mem_biUnion a1 (Set.mem_biUnion b1 ⟨a2,b2,ne⟩)

theorem st_inequality {n k : ℕ} (S : Finset (GeoLine n)) (hk : 2 ≤ k) :
    richCount S k ≤ 512 * ((S.card:ℝ)^2 / (k:ℝ)^3 + (S.card:ℝ) / k) := by
  have finite := finite_rich S hk
  let V := finite.toFinset
  obtain ⟨D,through⟩ := projected_plot V S
  have high (x : V) : k ≤ (Finset.univ.filter (onPlot D x)).card := by
    have mem : x.val ∈ richPointSet S k := finite.mem_toFinset.mp x.property
    let M := S.filter fun l => x.val ∈ l.val
    have cnt : k ≤ M.card := mem
    have h : M ⊆ S := Finset.filter_subset _ _
    apply cnt.trans
    have le : Fintype.card (↥M) ≤ (Finset.univ.filter (onPlot D x)).card := by
      let f : ↥M → ↥S := fun l => ⟨l.val,h l.property⟩
      have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)
      rw [← card_univ,← Finset.card_image_of_injective _ inj]
      apply Finset.card_le_card
      intro u hu
      obtain ⟨l,_,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_univ _,through x (f l) (mem_filter.mp l.property).2⟩
    simpa using le
  simpa [richCount,Set.ncard_eq_toFinset_card _ finite,V] using plot_bound hk high

-- At k=1 the frozen definition uses Set.ncard on a union of whole
-- real lines. It evaluates to zero for an infinite set. The geometric
-- incidence estimate for all k at least two is proved above.
theorem one_count {n : ℕ} (S : Finset (GeoLine n)) : richCount S 1 = 0 := by
  rcases S.eq_empty_or_nonempty with h|h
  · have e : richPointSet S 1 = ∅ := by
      ext x
      simp [richPointSet,linesThrough,h]
    simp [richCount,e]
  obtain ⟨l,hl⟩ := h
  obtain ⟨p,v,vn,line⟩ := st_model l
  have inf : (richPointSet S 1).Infinite := by
    have f : Function.Injective (fun t : ℝ => p+t • v) := by
      intro a b eq
      have z := add_left_cancel eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a-b) • v = 0 by
        rw [sub_smul,z,sub_self])).resolve_right vn)
    apply (Set.infinite_range_of_injective f).mono
    rintro _ ⟨t,rfl⟩
    exact Finset.card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,(line _).mpr ⟨t,rfl⟩⟩⟩
  rw [richCount,inf.ncard,Nat.cast_zero]

theorem prove_claim_23 : Audit.A4251.claim_23 := by
  refine ⟨512,by norm_num,?_⟩
  intro n S k hk
  rcases hk.eq_or_lt with e|l
  · subst k
    rw [one_count]; positivity
  exact st_inequality S l

theorem prove_claim_5 : Audit.A4251.claim_5 := by
  obtain ⟨C,hc,h⟩ := prove_claim_23
  exact ⟨C,hc,h 2⟩

end Sub.S7646
