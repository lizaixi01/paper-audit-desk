import Mathlib
import Audit.A3555

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8494

open Audit.A3555 Set Filter
open scoped Classical Topology

-- arXiv 1005.1392v1, Lemma 2.3. The complementary gap of an arc
-- has ordered copies on the real line. Track their integer labels
-- along a radial homotopy, using only compactness and connectedness.
abbrev Param := unitInterval
noncomputable def turn := 2 * Real.pi

lemma turnPos : 0 < turn := by unfold turn; positivity

variable {R : ℝ} {J : Set (Disk2 R × Circle2 R)}

noncomputable def direction (R a : ℝ) : Circle2 R :=
  ⟨![R * Real.cos a,R * Real.sin a],by
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination R^2 * Real.sin_sq_add_cos_sq a⟩

lemma directionAdd (R a : ℝ) (k : ℤ) :
    direction R (a+k*turn) = direction R a := by
  apply Subtype.ext
  simp [direction,turn]

lemma directionPhase (hr : 0 < R) {a b : ℝ} (eq : direction R a = direction R b) :
    ∃ k : ℤ, a = b+k*turn := by
  have c : Real.cos a = Real.cos b :=
    mul_left_cancel₀ hr.ne' (congrArg (fun x : Circle2 R => x.val 0) eq)
  have s : Real.sin a = Real.sin b :=
    mul_left_cancel₀ hr.ne' (congrArg (fun x : Circle2 R => x.val 1) eq)
  have u : Real.cos (a-b) = 1 := by
    rw [Real.cos_sub,c,s,← pow_two,← pow_two,add_comm]
    exact Real.sin_sq_add_cos_sq b
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp u
  exact ⟨k,by unfold turn;linarith⟩

lemma directionContinuous (R : ℝ) : Continuous (direction R) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

noncomputable def boundary (R a : ℝ) : Disk2 R :=
  ⟨(direction R a).val, (direction R a).prop.le⟩

noncomputable def sweep (R : ℝ) (u t : Param) : Disk2 R :=
  ⟨(direction (u.val*R) (turn*t.val)).val,by
    apply (direction _ _).prop.le.trans
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ u.prop.1 u.prop.2)⟩

lemma sweepStart (t : Param) : sweep R 0 t = sweep R 0 0 := by
  apply Subtype.ext
  simp [sweep,direction]

lemma sweepFinish (t : Param) : sweep R 1 t = boundary R (turn*t.val) := by
  apply Subtype.ext
  simp [sweep,boundary,direction]

lemma sweepPeriodic (u : Param) : sweep R u 0 = sweep R u 1 := by
  apply Subtype.ext
  simp [sweep,direction,turn]

lemma sweepContinuous (R : ℝ) : Continuous (fun p : Param × Param => sweep R p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp [direction] <;> fun_prop


lemma sweepRow (R : ℝ) (r : Param) : Continuous (sweep R r) := by
  have m : Continuous (fun u : Param => (r,u)) := continuous_const.prodMk continuous_id
  have h := (sweepContinuous R).comp m
  exact h

noncomputable def sheet (a b : ℝ) := ⌊(b-a)/turn⌋
noncomputable def gap (a b c : ℝ) := sheet a c - sheet a b

lemma sheetShift (a b : ℝ) (z : ℤ) :
    sheet a (b + z*turn) = sheet a b + z := by
  have h := turnPos.ne'
  unfold sheet
  rw [show (b+z*turn-a)/turn = (b-a)/turn + z by field_simp; ring, Int.floor_add_intCast]

lemma gapShift (a b c : ℝ) (z : ℤ) :
    gap (a + z*turn) b c = gap a b c := by
  have h := turnPos.ne'
  have shift (t : ℝ) : sheet (a + z*turn) t = sheet a t - z := by
    unfold sheet
    rw [show (t-(a+z*turn))/turn = (t-a)/turn - z by field_simp; ring,
      Int.floor_sub_intCast]
  rw [gap,gap,shift,shift]
  omega

lemma sheetLocal {X : Type} [TopologicalSpace X]
    {a b : X → ℝ} (ca : Continuous a) (cb : Continuous b)
    {x : X} (hx : direction R (a x) ≠ direction R (b x)) :
    ∀ᶠ y in 𝓝 x, sheet (a y) (b y) = sheet (a x) (b x) := by
  let k := sheet (a x) (b x)
  let f (u : X) := (b u-a u)/turn
  have cf : Continuous f := (cb.sub ca).div_const _
  have lo : (k : ℝ) < f x := by
    apply lt_of_le_of_ne (Int.floor_le _)
    intro e
    have l : b x = a x + k*turn := by
      have z := (div_eq_iff turnPos.ne').mp (show (b x-a x)/turn = k from e.symm)
      linarith
    exact hx (by rw [l,directionAdd])
  have hi : f x < (k : ℝ)+1 := Int.lt_floor_add_one _
  filter_upwards [cf.continuousAt.eventually (Ioo_mem_nhds lo hi)] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩

lemma gapLocal {X : Type} [TopologicalSpace X]
    {a b c : X → ℝ} (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    {x : X} (hb : direction R (a x) ≠ direction R (b x))
    (hc : direction R (a x) ≠ direction R (c x)) :
    ∀ᶠ y in 𝓝 x, gap (a y) (b y) (c y) = gap (a x) (b x) (c x) := by
  filter_upwards [sheetLocal ca cb hb,sheetLocal ca cc hc] with y p q
  rw [gap,gap,p,q]

lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {P : X × Y → Prop} (x : X) (h : ∀ y, ∀ᶠ z in 𝓝 (x,y), P z) :
    ∀ᶠ u in 𝓝 x, ∀ y, P (u,y) := by
  have sub : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ interior {z | P z} := by
    rintro ⟨a,b⟩ ⟨e,_⟩
    change a = x at e
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h b)
  obtain ⟨U,V,hU,_,s,t,w⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior sub
  filter_upwards [hU.mem_nhds (s (mem_singleton _))] with u hu
  exact fun y => interior_subset (w ⟨hu,t (mem_univ y)⟩)

structure ArcFamily (R : ℝ) (J : Set (Disk2 R × Circle2 R)) where
  pos : 0 < R
  closed : IsClosed J
  left : Disk2 R → ℝ
  right : Disk2 R → ℝ
  order : ∀ q, left q ≤ right q
  proper : ∀ q, right q - left q < turn
  rep : ∀ q ρ, (q,ρ) ∈ J ↔ ∃ a ∈ Icc (left q) (right q), ρ = direction R a

def allowed (J : Set (Disk2 R × Circle2 R)) (q : Disk2 R) (a : ℝ) :=
  (q,direction R a) ∉ J

lemma allowedNear (h : IsClosed J) {X : Type} [TopologicalSpace X] {q : X → Disk2 R}
    {a : X → ℝ} (cq : Continuous q) (ca : Continuous a)
    {x : X} (w : allowed J (q x) (a x)) : ∀ᶠ y in 𝓝 x, allowed J (q y) (a y) :=
  (cq.prodMk ((directionContinuous R).comp ca)).continuousAt
    (h.isOpen_compl.mem_nhds w)

variable (F : ArcFamily R J)

include F in
lemma hasChoice (q : Disk2 R) : ∃ a : ℝ, allowed J q a := by
  let a := (F.left q + F.right q + turn)/2
  have lo : F.right q < a := by unfold a;linarith [F.proper q]
  have hi : a < F.left q + turn := by unfold a;linarith [F.proper q]
  refine ⟨a,?_⟩
  intro h
  obtain ⟨b,⟨l,u⟩,eq⟩ := (F.rep _ _).mp h
  obtain ⟨z,e⟩ := directionPhase F.pos eq
  by_cases hz : z ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg (show (z : ℝ) ≤ 0 by exact_mod_cast hz) turnPos.le]
  · have v : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith [mul_le_mul_of_nonneg_right v turnPos.le]

noncomputable def changeOf (q : Disk2 R) (b c : ℝ) : ℤ := gap (F.left q) b c

lemma changeAdd (q : Disk2 R) (a b c : ℝ) :
    changeOf F q a b + changeOf F q b c = changeOf F q a c := by
  unfold changeOf gap
  omega

lemma fullTurn (q : Disk2 R) : changeOf F q 0 turn = 1 := by
  have e := sheetShift (F.left q) 0 1
  simp only [Int.cast_one,one_mul,zero_add] at e
  unfold changeOf gap
  omega

-- The integer difference for two allowed directions can be read at
-- any point of the forbidden arc. No continuity of the endpoints is needed.
lemma changeAt {q : Disk2 R} {a b c : ℝ} (ha : (q,direction R a) ∈ J)
    (hb : allowed J q b) (hc : allowed J q c) :
    gap a b c = changeOf F q b c := by
  let I := Icc (F.left q) (F.right q)
  have locally : IsLocallyConstant (fun x : I => gap x.val b c) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have ok : (q,direction R x.val) ∈ J := (F.rep _ _).mpr ⟨x.val,x.prop,rfl⟩
    exact gapLocal (R := R) (a := fun x : I => x.val) (b := fun _ => b)
      (c := fun _ => c) continuous_subtype_val continuous_const continuous_const
      (x := x) (fun e => hb (e ▸ ok)) (fun e => hc (e ▸ ok))
  obtain ⟨z,hz,eq⟩ := (F.rep _ _).mp ha
  obtain ⟨k,hk⟩ := directionPhase F.pos eq
  rw [hk,gapShift]
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact locally.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨F.left q,le_rfl,F.order q⟩

include F in
lemma someForbidden (q : Disk2 R) : ∃ a : Icc 0 turn, (q,direction R a.val) ∈ J := by
  let k := ⌊F.left q / turn⌋
  let b := F.left q - k*turn
  have lo : 0 ≤ b := sub_nonneg.mpr ((le_div_iff₀ turnPos).mp (Int.floor_le _))
  have hi : b ≤ turn := by
    unfold b
    have t : F.left q < (k+1:ℝ)*turn := (div_lt_iff₀ turnPos).mp (Int.lt_floor_add_one _)
    linarith
  refine ⟨⟨b,lo,hi⟩,(F.rep _ _).mpr ⟨F.left q,⟨le_rfl,F.order q⟩,?_⟩⟩
  change direction R b = direction R (F.left q)
  have e : b + k*turn = F.left q := sub_add_cancel _ _
  exact (directionAdd R b k).symm.trans (congrArg _ e)

lemma changeLocal {X : Type} [TopologicalSpace X] {q : X → Disk2 R} {b c : X → ℝ}
    (cq : Continuous q) (cb : Continuous b) (cc : Continuous c) {x : X}
    (hb : allowed J (q x) (b x)) (hc : allowed J (q x) (c x)) :
    ∀ᶠ y in 𝓝 x, changeOf F (q y) (b y) (c y) = changeOf F (q x) (b x) (c x) := by
  let I := Icc 0 turn
  let P (z : X × I) := (q z.1,direction R z.2.val) ∈ J →
    gap z.2.val (b z.1) (c z.1) = changeOf F (q x) (b x) (c x)
  have stable (a : I) : ∀ᶠ z in 𝓝 (x,a), P z := by
    have m : Continuous (fun z : X × I => z.2.val) := continuous_subtype_val.comp continuous_snd
    by_cases ha : (q x,direction R a.val) ∈ J
    · have eq := gapLocal (R := R) m (cb.comp continuous_fst) (cc.comp continuous_fst) (x := (x,a))
        (fun e => hb (e ▸ ha)) (fun e => hc (e ▸ ha))
      filter_upwards [eq] with z h
      exact fun _ => h.trans (changeAt F ha hb hc)
    · have ev := allowedNear F.closed (cq.comp continuous_fst) m (x := (x,a)) ha
      filter_upwards [ev] with z h
      exact fun hz => (h hz).elim
  filter_upwards [tube (P := P) x stable,allowedNear F.closed cq cb hb,
    allowedNear F.closed cq cc hc] with y hy ub uc
  obtain ⟨a,ha⟩ := someForbidden F (q y)
  exact (changeAt F ha ub uc).symm.trans (hy a ha)

-- A consistent numbering of gap components along one circle.
def labelable (r : Param) : Prop :=
  ∃ B : Param → ℝ → ℤ,
    (∀ t b c, B t c = B t b + changeOf F (sweep R r t) b c) ∧
    (∀ b : Param → ℝ, Continuous b → ∀ t, allowed J (sweep R r t) (b t) →
      ∀ᶠ u in 𝓝 t, B u (b u) = B t (b t)) ∧
    ∀ b, B 0 b = B 1 b

lemma centerLabel : labelable F 0 := by
  obtain ⟨a,ha⟩ := hasChoice F (sweep R 0 0)
  refine ⟨fun _ => changeOf F (sweep R 0 0) a,?_,?_,fun _ => rfl⟩
  · intro t b c
    rw [sweepStart t]
    exact (changeAdd _ _ _ _ _).symm
  · intro b cb t ht
    rw [sweepStart t] at ht
    exact changeLocal F (q := fun _ => sweep R 0 0) (b := fun _ => a)
      continuous_const continuous_const cb ha ht

def crossable (J : Set (Disk2 R × Circle2 R)) (p : Param → Param) :=
  ∀ t, ∃ a, ∀ v, allowed J (sweep R (p v) t) a

lemma traverse {p : Param → Param} (cp : Continuous p)
    (cross : crossable J p) (start : labelable F (p 0)) : labelable F (p 1) := by
  obtain ⟨B,rel,reg,per⟩ := start
  choose a ha using cross
  let C (t : Param) (b : ℝ) := B t (a t) + changeOf F (sweep R (p 1) t) (a t) b
  -- Any one direction that works all the way across the strip
  -- computes the same labels, so the auxiliary choices may jump.
  have formula (t : Param) (b c : ℝ) (ok : ∀ v, allowed J (sweep R (p v) t) c) :
      C t b = B t c + changeOf F (sweep R (p 1) t) c b := by
    have constant : IsLocallyConstant (fun v => changeOf F (sweep R (p v) t) (a t) c) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro v
      exact changeLocal F ((sweepContinuous R).comp (cp.prodMk continuous_const))
        continuous_const continuous_const (ha t v) (ok v)
    have eq := constant.apply_eq_of_preconnectedSpace 0 1
    unfold C
    rw [rel t (a t) c,eq,add_assoc,changeAdd]
  refine ⟨C,?_,?_,?_⟩
  · intro t b c
    unfold C
    rw [add_assoc,changeAdd]
  · intro b cb t ht
    have all : ∀ᶠ u in 𝓝 t, ∀ v, allowed J (sweep R (p v) u) (a t) := by
      apply tube (P := fun z : Param × Param => allowed J (sweep R (p z.2) z.1) (a t)) t
      intro v
      exact allowedNear F.closed
        ((sweepContinuous R).comp ((cp.comp continuous_snd).prodMk continuous_fst))
        continuous_const (ha t v)
    have e := reg (fun _ => a t) continuous_const t (ha t 0)
    have d := changeLocal F (q := sweep R (p 1)) (b := fun _ => a t) (c := b)
      (x := t) (sweepRow R (p 1)) continuous_const cb (ha t 1) ht
    filter_upwards [all,e,d] with u hu bu du
    rw [formula u _ _ hu,bu,du]

  · intro b
    have ok : ∀ v, allowed J (sweep R (p v) 1) (a 0) := by
      intro v
      rw [←sweepPeriodic]
      exact ha 0 v
    rw [formula 1 _ _ ok,←per,←sweepPeriodic]

noncomputable def radial (r s v : Param) : Param :=
  ⟨(1-v.val)*r.val + v.val*s.val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr v.prop.2) r.prop.1)
        (mul_nonneg v.prop.1 s.prop.1)
    · have a := mul_le_of_le_one_right (sub_nonneg.mpr v.prop.2) r.prop.2
      have b := mul_le_of_le_one_right v.prop.1 s.prop.2
      linarith⟩

lemma radialZero (r s : Param) : radial r s 0 = r := by
  apply Subtype.ext
  simp [radial]

lemma radialOne (r s : Param) : radial r s 1 = s := by
  apply Subtype.ext
  simp [radial]

lemma radialSame (r v : Param) : radial r r v = r := by
  apply Subtype.ext
  simp only [radial]
  ring

lemma radialContinuous {X : Type} [TopologicalSpace X] (r : Param)
    {s v : X → Param} (cs : Continuous s) (cv : Continuous v) :
    Continuous (fun x => radial r (s x) (v x)) := by
  apply Continuous.subtype_mk
  fun_prop

include F in
lemma crossNear (r : Param) : ∀ᶠ s in 𝓝 r, crossable J (radial r s) := by
  apply tube (P := fun z : Param × Param =>
    ∃ a, ∀ v, allowed J (sweep R (radial r z.1 v) z.2) a) r
  intro t
  obtain ⟨a,ha⟩ := hasChoice F (sweep R r t)
  have ev : ∀ᶠ z in 𝓝 (r,t), ∀ v, allowed J (sweep R (radial r z.1 v) z.2) a := by
    apply tube (P := fun w : (Param × Param) × Param =>
      allowed J (sweep R (radial r w.1.1 w.2) w.1.2) a) (r,t)
    intro v
    have cq : Continuous (fun w : (Param × Param) × Param =>
        sweep R (radial r w.1.1 w.2) w.1.2) :=
      (sweepContinuous R).comp
        ((radialContinuous r (continuous_fst.comp continuous_fst) continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
    apply allowedNear F.closed cq continuous_const
    change allowed J (sweep R (radial r r v) t) a
    rwa [radialSame]
  exact ev.mono fun z hz => ⟨a,hz⟩

lemma rimLabel : labelable F 1 := by
  have constant : IsLocallyConstant (labelable F) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    filter_upwards [crossNear F r] with s hs
    have cp : Continuous (radial r s) := radialContinuous r continuous_const continuous_id
    apply propext
    constructor
    · intro h
      let p := radial r s ∘ unitInterval.symm
      have rev : crossable J p := by
        intro t
        obtain ⟨a,ha⟩ := hs t
        exact ⟨a,fun v => ha (unitInterval.symm v)⟩
      have h0 : labelable F (p 0) := by simpa [p,radialOne] using h
      simpa [p,radialZero] using traverse F (cp.comp unitInterval.continuous_symm) rev h0
    · intro h
      have h0 : labelable F (radial r s 0) := by rwa [radialZero]
      simpa [radialOne] using traverse F cp hs h0
  exact (constant.apply_eq_of_preconnectedSpace 0 1) ▸ centerLabel F

theorem prove_claim_14 : Audit.A3555.claim_14 := by
  intro R hR J closed arcs
  unfold IsProperClosedSubinterval at arcs
  choose a b ord short fibre using arcs
  have rep (q : Disk2 R) (x : Circle2 R) : (q,x) ∈ J ↔
      ∃ s ∈ Icc (a q) (b q), x = direction R s := by
    change x ∈ {ρ : Circle2 R | (q,ρ) ∈ J} ↔ _
    rw [fibre q]
    constructor
    · rintro ⟨s,hs,h₀,h₁⟩
      refine ⟨s,hs,Subtype.ext ?_⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,hs,rfl,rfl⟩
  let F : ArcFamily R J := ⟨hR,closed,a,b,ord,short,rep⟩
  obtain ⟨B,rel,reg,per⟩ := rimLabel F
  by_contra! bad
  have all (t : Param) : allowed J (sweep R 1 t) (turn*t.val) := by
    rw [sweepFinish]
    exact bad _
  have stable : IsLocallyConstant (fun t : Param => B t (turn*t.val)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      fun t => reg (fun u => turn*u.val) (continuous_const.mul continuous_subtype_val) t (all t)
  have eq : B 0 0 = B 1 turn := by
    simpa using stable.apply_eq_of_preconnectedSpace 0 1
  have one := rel 1 0 turn
  rw [fullTurn] at one
  rw [per] at eq
  omega

end Sub.S8494
