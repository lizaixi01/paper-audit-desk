import Audit.A4292
import Audit.A4292s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4396

open Audit.A4292.Friedman0405020LateReadback Audit.A4292s24
open Audit.A4292.Friedman0405020TangleReadback Finset
open scoped ENNReal Classical
open Filter
open scoped Topology

variable {V E : Type}

def intoRoads (G : DirectedVLG V E) : Roads V E :=
  ⟨G.origin,G.destination,G.length,G.positive⟩

def intoGraph (G : Roads V E) : DirectedVLG V E :=
  ⟨G.src,G.dst,G.len,G.positive⟩

theorem run_eq (G : DirectedVLG V E) (u v : V) (es : List E) :
    G.isWalk u es v ↔ runs (intoRoads G) u v es := by
  induction es generalizing u with
  | nil => simp [DirectedVLG.isWalk,runs]
  | cons e l ih =>
    rw [DirectedVLG.isWalk,runs,ih]
    rfl

theorem walks_match (G : DirectedVLG V E) (u v : V) (k : ℕ) :
    G.walkCount u v k = walkCount (intoRoads G) u v k := by
  have p : (fun l => G.isWalk u l v ∧ (l.map G.length).sum = k) =
      (fun l => runs (intoRoads G) u v l ∧ walkSize (intoRoads G) l = k) := by
    funext l
    exact propext (and_congr (run_eq G _ _ _) Iff.rfl)
  unfold DirectedVLG.walkCount walkCount
  rw [p]

def netOf (G : PairedGraph V E) : Net V E := ⟨G.source,G.opposite,G.opposite_involutive⟩

def graphOf (G : Net V E) : PairedGraph V E := ⟨G.tail,G.rev,G.back⟩

theorem mem_square (f : V → ℝ) : Memℓp f 2 ↔ Summable (fun x => (f x)^2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

theorem norm_square (f : GraphL2 V) : ‖f‖ ^ 2 = ∑' x, (f x)^2 := by
  simpa [Real.norm_eq_abs,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f

theorem norm_repr (f : GraphL2 V) : ltwo (fun v => f v) = ‖f‖ := by
  unfold ltwo
  rw [←norm_square,Real.sqrt_sq (norm_nonneg _)]

theorem adj_repr (G : PairedGraph V E) (A : GraphL2 V →L[ℝ] GraphL2 V)
    (h : adjacencyOperator G A) (f : GraphL2 V) :
    (fun v => (A f) v) = adj (netOf G) (fun v => f v) := funext (h f)

abbrev Arcs (G : Net V E) (v : V) := {e : E // G.tail e = v}

noncomputable def reversed (G : Net V E) : (Σ v, Arcs G v) ≃ (Σ v, Arcs G v) :=
  ((Equiv.sigmaFiberEquiv G.tail).trans (G.back.toPerm G.rev)).trans
    (Equiv.sigmaFiberEquiv G.tail).symm

theorem neighbor_bound (G : Net V E) (d : ℕ)
    (hg : ∀ v, Finite (Arcs G v) ∧ degreeN G v ≤ d) (f : GraphL2 V) :
    let T := fun v => ∑' e : Arcs G v, (f (head G e.val))^2
    Summable T ∧ (∑' v, T v) ≤ (d:ℝ) * ‖f‖^2 := by
  let U := fun e : Σ v, Arcs G v => (f e.1)^2
  let Q := fun v => ∑' e : Arcs G v, U ⟨v,e⟩
  have hQ (v) : Q v ≤ (d:ℝ) * (f v)^2 := by
    have := (hg v).1
    let _ := Fintype.ofFinite (Arcs G v)
    have h := (hg v).2
    change Nat.card (Arcs G v) ≤ d at h
    rw [Nat.card_eq_fintype_card] at h
    simp only [Q,tsum_fintype,U,sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  have sm := ((mem_square _).mp (lp.memℓp f)).mul_left (d:ℝ)
  have sumQ : Summable Q :=
    .of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hQ sm
  have su : Summable U := (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun v => by have := (hg v).1; let _ := Fintype.ofFinite (Arcs G v); exact (hasSum_fintype _).summable,sumQ⟩
  have sr := (reversed G).summable_iff.mpr su
  refine ⟨sr.sigma,?_⟩
  refine le_trans sr.tsum_sigma.ge ?_
  change (∑' e, U (reversed G e)) ≤ _
  rw [(reversed G).tsum_eq U,su.tsum_sigma,norm_square,←tsum_mul_left]
  exact sumQ.tsum_le_tsum hQ sm

theorem adj_norm_bound (G : Net V E) (d : ℕ)
    (hg : ∀ v, Finite (Arcs G v) ∧ degreeN G v ≤ d) (f : GraphL2 V) :
    Memℓp (adj G (fun v => f v)) 2 ∧
      ltwo (adj G (fun v => f v)) ≤ (d:ℝ)*‖f‖ := by
  let T := fun v => ∑' e : Arcs G v, (f (head G e.val))^2
  let g := adj G (fun v => f v)
  have row (v) : (g v)^2 ≤ d * T v := by
    have := (hg v).1
    let _ := Fintype.ofFinite (Arcs G v)
    have h := (hg v).2
    change Nat.card (Arcs G v) ≤ d at h
    rw [Nat.card_eq_fintype_card] at h
    have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Arcs G v)) (fun _ => (1:ℝ))
      (fun a => f (head G a.val))
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
    change (∑' e : Arcs G v, f (head G e.val))^2 ≤ d * T v
    unfold T
    rw [tsum_fintype,tsum_fintype]
    exact cs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have nbd : Summable T ∧ (∑' v, T v) ≤ (d:ℝ)*‖f‖^2 := neighbor_bound G d hg f
  have sd := nbd.1.mul_left (d:ℝ)
  have hs : Summable (fun x => (g x)^2) := .of_nonneg_of_le (fun _ => sq_nonneg _) row sd
  refine ⟨(mem_square _).mpr hs,?_⟩
  have sq := hs.tsum_le_tsum row sd
  rw [tsum_mul_left] at sq
  have b := sq.trans (mul_le_mul_of_nonneg_left nbd.2 (Nat.cast_nonneg d))
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,b.trans_eq (by ring)⟩

theorem construct_operator (G : PairedGraph V E) (hb : boundedDegree G) :
    ∃ A : GraphL2 V →L[ℝ] GraphL2 V, adjacencyOperator G A := by
  obtain ⟨d,hg⟩ := hb
  let H := netOf G
  let T : GraphL2 V → GraphL2 V := fun f => ⟨adj H (fun v => f v),(adj_norm_bound H d hg f).1⟩
  let A : GraphL2 V →ₗ[ℝ] GraphL2 V := {
    toFun := T
    map_add' := by
      intro f g
      apply lp.ext
      funext v
      have : Finite (Arcs H v) := (hg v).1
      let _ := Fintype.ofFinite (Arcs H v)
      change adj H (fun u => f u + g u) v = adj H (fun u => f u) v + adj H (fun u => g u) v
      simp only [adj,tsum_fintype,sum_add_distrib]
    map_smul' := by
      intro c f
      apply lp.ext
      funext v
      change adj H (fun u => c * f u) v = c * adj H (fun u => f u) v
      exact tsum_mul_left }
  have ha : ∀ f, ‖A f‖ ≤ (d:ℝ)*‖f‖ := by
    intro f
    rw [←norm_repr]
    exact (adj_norm_bound H d hg f).2
  exact ⟨A.mkContinuous d ha,fun _ _ => rfl⟩

theorem connect_transfer (G : PairedGraph V E) : G.connected ↔ connectedN (netOf G) := by
  have adjEq : G.adjacent = (fun i j => ∃ a, True ∧ (netOf G).tail a = i ∧
      head (netOf G) a = j) := by
    funext i j
    simp only [PairedGraph.adjacent,true_and]
    rfl
  have flip {a b} (h : G.adjacent a b) : G.adjacent b a := by
    obtain ⟨e,h1,h2⟩ := h
    exact ⟨G.opposite e,h2,by rw [PairedGraph.target,G.opposite_involutive];exact h1⟩
  have rev {a b} (h : Relation.ReflTransGen G.adjacent a b) :
      Relation.ReflTransGen G.adjacent b a := by
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact .head (flip hab) ih
  unfold connectedN linked
  rw [←adjEq]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨⟨x⟩,fun i j => (rev (h i)).trans (h j)⟩
  · rintro ⟨⟨x⟩,h⟩
    exact ⟨x,h x⟩

def wordEnds (G : Net V E) (x : V) (k : ℕ) : Set (List E × V) :=
  {p | runs (unitNet G) x p.2 p.1 ∧ p.1.length = k}

theorem finiteWords (G : Net V E) (hb : boundedDeg G) (x : V) (k : ℕ) : (wordEnds G x k).Finite := by
  obtain ⟨d,hg⟩ := hb
  induction k generalizing x with
  | zero =>
    apply (Set.finite_singleton (([] : List E),x)).subset
    rintro ⟨p,y⟩ ⟨h,hp⟩
    change p.length = 0 at hp
    have ep := List.length_eq_zero_iff.mp hp
    subst p
    change runs _ x y [] at h
    simp [runs] at h
    simp [h]
  | succ k ih =>
    have : Finite (Arcs G x) := (hg x).1
    let tailset := fun e : Arcs G x => wordEnds G (head G e.val) k
    let join := fun (e : Arcs G x) (q : List E × V) => (e.val :: q.1,q.2)
    have sf : (⋃ e : Arcs G x, join e '' tailset e).Finite :=
      Set.finite_iUnion fun e => (ih (head G e.val)).image _
    apply sf.subset
    rintro ⟨p,y⟩ ⟨h,hp⟩
    change p.length = k+1 at hp
    cases p with
    | nil => simp at hp
    | cons a p =>
      change runs _ x y (a::p) at h
      rw [runs] at h
      exact Set.mem_iUnion.mpr ⟨⟨a,h.1.symm⟩,⟨p,y⟩,⟨h.2,by simpa using hp⟩,rfl⟩

theorem countable_net (G : Net V E) (hb : boundedDeg G) (hc : connectedN G) :
    Countable V ∧ Countable E := by
  obtain ⟨⟨x⟩,conn⟩ := hc
  have cv : Countable V := by
    have h := (Set.countable_iUnion fun k => (finiteWords G hb x k).countable).image Prod.snd
    refine Set.countable_univ_iff.mp (h.mono ?_)
    intro v _
    have walk : ∃ p, runs (unitNet G) x v p := by
      have e := conn x v
      clear h
      unfold linked at e
      induction e using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[],by simp [runs]⟩
      | head h _ ih =>
        obtain ⟨a,_,h1,h2⟩ := h
        obtain ⟨p,hp⟩ := ih
        exact ⟨a::p,by rw [runs]; exact ⟨h1.symm,by rw [←h2] at hp; exact hp⟩⟩
    obtain ⟨p,hp⟩ := walk
    exact ⟨(p,v),Set.mem_iUnion.mpr ⟨p.length,hp,rfl⟩,rfl⟩
  obtain ⟨d,hg⟩ := hb
  have fibers (v : V) : Finite {a : E // G.tail a = v} := (hg v).1
  exact ⟨cv,(Equiv.sigmaFiberEquiv G.tail).countable_iff.mp inferInstance⟩

abbrev Loops (G : Roads V E) (v : V) (k : ℕ) :=
  {p : List E // runs G v v p ∧ walkSize G p = k}

theorem run_append {G : Roads V E} {a b c : V} {p q : List E}
    (h : runs G a b p) (g : runs G b c q) : runs G a c (p ++ q) := by
  induction p generalizing a with
  | nil =>
    rw [runs] at h
    exact h.symm ▸ g
  | cons e p ih =>
    rw [runs] at h
    rw [List.cons_append,runs]
    exact ⟨h.1,ih h.2⟩

theorem size_add (G : Roads V E) (p q : List E) :
    walkSize G (p ++ q) = walkSize G p + walkSize G q := by
  simp [walkSize]

def appendLoops (G : Roads V E) (v : V) (m k : ℕ)
    (p : Loops G v m × Loops G v k) : Loops G v (m+k) :=
  ⟨p.1.val ++ p.2.val,run_append p.1.property.1 p.2.property.1,by
    rw [size_add,p.1.property.2,p.2.property.2]⟩

theorem size_zero_nil (G : Roads V E) {p : List E} (h : walkSize G p = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons x xs =>
    simp only [walkSize,List.map_cons,List.sum_cons] at h
    have := G.positive x
    omega

theorem concat_inj (G : Roads V E) (v : V) (m k : ℕ) :
    Function.Injective (appendLoops G v m k) := by
  rintro ⟨⟨u,_,a⟩,⟨v',_,_⟩⟩ ⟨⟨w,_,b⟩,⟨z,_,_⟩⟩ h
  have e : u ++ v' = w ++ z := congrArg Subtype.val h
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · rw [size_add,a] at b
    have z0 := size_zero_nil G (p := r) (by omega)
    simp [z0]
  · rw [size_add,b] at a
    have z0 := size_zero_nil G (p := r) (by omega)
    simp [z0]

theorem supermul (G : Roads V E) (v : V) (m k : ℕ) :
    walkCount G v v m * walkCount G v v k ≤ walkCount G v v (m+k) := by
  have le := tsum_comp_le_tsum_of_injective (concat_inj G v m k)
    (fun _ => (1 : ℝ≥0∞))
  have calcSum : (∑' _ : Loops G v m × Loops G v k, (1 : ℝ≥0∞)) =
      walkCount G v v m * walkCount G v v k := by
    rw [tsum_prod (f := fun (_ : Loops G v m) (_ : Loops G v k) => (1 : ℝ≥0∞))]
    change _ = (∑' _ : Loops G v m, (1 : ℝ≥0∞)) * (∑' _ : Loops G v k, (1 : ℝ≥0∞))
    rw [← ENNReal.tsum_mul_right]
    simp only [one_mul]
  exact calcSum.ge.trans le

theorem multiples (G : Roads V E) (v : V) (k : ℕ) :
    ∀ m : ℕ, 0 < m → walkCount G v v k ^ m ≤ walkCount G v v (k*m) := by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul' ih le_rfl).trans (supermul _ _ _ _)

theorem root_identity (G : Roads V E) (v : V) :
    limsup (fun k : ℕ => walkCount G v v k ^ (1 / (k:ℝ))) atTop =
      ⨆ k : ℕ+, walkCount G v v k ^ (1 / (k.val:ℝ)) := by
  apply le_antisymm
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact le_iSup (fun k : ℕ+ => walkCount G v v k ^ (1 / (k.val:ℝ))) ⟨k,hk⟩
  apply iSup_le
  intro k
  refine le_limsup_of_frequently_le ?_
  rw [frequently_atTop]
  intro a
  have pos : 0 < k.val := k.property
  refine ⟨k.val * (a+1),le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_left _ pos),?_⟩
  apply le_trans _ (ENNReal.rpow_le_rpow (multiples G v k.val (a+1) (by omega))
    (show 0 ≤ 1 / ((k.val * (a+1) : ℕ) : ℝ) by positivity))
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  have hp : (0 : ℝ) < k.val := by exact_mod_cast pos
  apply le_of_eq
  congr 1
  push_cast
  field_simp

theorem perron_eq (G : DirectedVLG V E) :
    G.perron = perron (intoRoads G) := by
  unfold DirectedVLG.perron perron
  simp only [walks_match,root_identity]

def region (G : Net V E) (o : V) : Set V :=
  {v | Relation.ReflTransGen (graphOf G).adjacent o v}

theorem home (G : Net V E) (o : V) : o ∈ region G o := Relation.ReflTransGen.refl

theorem steps_in {G : Net V E} {o : V} {e : E} (h : G.tail e ∈ region G o) :
    head G e ∈ region G o := Relation.ReflTransGen.tail h ⟨e,rfl,rfl⟩

abbrev Inside (G : Net V E) (o : V) := {e : E // G.tail e ∈ region G o}

def part (G : Net V E) (o : V) : Net (region G o) (Inside G o) where
  tail e := ⟨G.tail e.val,e.property⟩
  rev e := ⟨G.rev e.val,steps_in e.property⟩
  back e := Subtype.ext (G.back e.val)

theorem part_connected (G : Net V E) (o : V) : connectedN (part G o) := by
  apply (connect_transfer (graphOf (part G o))).mp
  let r : region G o := ⟨o,home G o⟩
  refine ⟨r,?_⟩
  rintro ⟨v,hv⟩
  change Relation.ReflTransGen (graphOf G).adjacent o v at hv
  induction hv with
  | refl => exact .refl
  | @tail u v h hstep ih =>
    obtain ⟨e,hu,hv⟩ := hstep
    change G.tail e = u at hu
    have he : G.tail e ∈ region G o := hu.symm ▸ (show u ∈ region G o from h)
    exact .tail ih ⟨⟨e,he⟩,Subtype.ext hu,Subtype.ext hv⟩

def localArcs (G : Net V E) (o : V) (v : region G o) :
    Arcs (part G o) v ≃ Arcs G v.val where
  toFun a := ⟨a.val.val,congrArg Subtype.val a.property⟩
  invFun a := ⟨⟨a.val,by rw [a.property];exact v.property⟩,Subtype.ext a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem part_bounded (G : Net V E) (o : V) (h : boundedDeg G) : boundedDeg (part G o) := by
  obtain ⟨d,hg⟩ := h
  refine ⟨d,fun v => ?_⟩
  have := (hg v.val).1
  exact ⟨Finite.of_equiv _ (localArcs G o v).symm,
    (Nat.card_congr (localArcs G o v)).le.trans (hg v.val).2⟩

noncomputable def spread {s : Set V} (f : s → ℝ) (v : V) :=
  if h : v ∈ s then f ⟨v,h⟩ else 0

theorem norm_spread {s : Set V} (f : s → ℝ) : ltwo (spread f) = ltwo f := by
  unfold ltwo
  have sub : Function.support (fun v => (spread f v)^2) ⊆ s := by
    intro v h
    by_contra he
    exact h (by simp [spread,he])
  rw [←tsum_subtype_eq_of_support_subset sub]
  simp [spread]

theorem adj_spread (G : Net V E) (o : V) (f : region G o → ℝ) :
    adj G (spread f) = spread (adj (part G o) f) := by
  funext v
  by_cases hv : v ∈ region G o
  · let u : region G o := ⟨v,hv⟩
    change adj G (spread f) v = _
    conv_rhs => unfold spread
    rw [dite_eq_left hv]
    change (∑' a : Arcs G u.val, spread f (head G a.val)) =
      ∑' a : Arcs (part G o) u, f (head (part G o) a.val)
    rw [←(localArcs G o u).tsum_eq]
    refine tsum_congr fun a => ?_
    change spread f (head G a.val.val) = _
    rw [spread,dite_eq_left (steps_in a.val.property)]
    rfl
  · conv_rhs => unfold spread
    rw [dite_eq_right hv]
    unfold adj
    refine Eq.trans (tsum_congr (g:=fun _ => (0:ℝ)) ?_) tsum_zero
    intro a
    have ex : head G a.val ∉ region G o := by
      intro h
      have e := steps_in (G:=G) (e:=G.rev a.val) h
      unfold head at e
      rw [G.back,a.property] at e
      contradiction
    exact dite_eq_right ex

theorem in_part_runs (G : Net V E) (o : V) (x y : region G o) (p : List (Inside G o)) :
    runs (unitNet (part G o)) x y p ↔ runs (unitNet G) x.val y.val (p.map Subtype.val) := by
  induction p generalizing x with
  | nil => simp [runs,Subtype.ext_iff]
  | cons e p ih =>
    rw [List.map_cons,runs,runs,ih]
    exact and_congr Subtype.ext_iff Iff.rfl

theorem lift_runs (G : Net V E) (o : V) (x y : region G o) (p : List E)
    (r : runs (unitNet G) x.val y.val p) :
    ∃ q : List (Inside G o), q.map Subtype.val = p := by
  induction p generalizing x with
  | nil => exact ⟨[],rfl⟩
  | cons e p ih =>
    rw [runs] at r
    have he : G.tail e ∈ region G o := by
      change (unitNet G).src e ∈ _
      rw [←r.1]
      exact x.property
    obtain ⟨q,hq⟩ := ih ⟨head G e,steps_in he⟩ r.2
    exact ⟨⟨e,he⟩::q,by rw [List.map_cons,hq]⟩

theorem part_walk (G : Net V E) (o : V) (x : region G o) (k : ℕ) :
    walkCount (unitNet (part G o)) x x k = walkCount (unitNet G) x.val x.val k := by
  let forget : Loops (unitNet (part G o)) x k → Loops (unitNet G) x.val k :=
    fun p => ⟨p.val.map Subtype.val,(in_part_runs G o _ _ _).mp p.property.1,by
      simpa [walkSize,unitNet] using p.property.2⟩
  have hj : Function.Injective forget := by
    intro p q eq
    apply Subtype.ext
    exact Subtype.val_injective.list_map (congrArg Subtype.val eq)
  have hs : Function.Surjective forget := by
    rintro ⟨p,hp,hk⟩
    obtain ⟨q,rfl⟩ := lift_runs G o _ _ p hp
    exact ⟨⟨q,(in_part_runs G o _ _ _).mpr hp,by simpa [walkSize,unitNet] using hk⟩,rfl⟩
  exact (Equiv.ofBijective forget ⟨hj,hs⟩).tsum_eq (fun _ => (1:ℝ≥0∞))

noncomputable def at_vertex (G : Net V E) (v : V) :=
  limsup (fun k : ℕ => walkCount (unitNet G) v v k^(1/(k:ℝ))) atTop

theorem exact_part (G : Net V E) (o : V) :
    perron (unitNet (part G o)) = ⨆ x : region G o, at_vertex G x.val := by
  unfold perron at_vertex
  simp only [part_walk]

theorem pick_part [Nonempty V] (G : Net V E) (δ : ℝ) (hd : 0 < δ) :
    ∃ o : V, (perron (unitNet G)).toReal - δ ≤ (perron (unitNet (part G o))).toReal := by
  by_cases h : (perron (unitNet G)).toReal ≤ δ
  · exact ⟨Classical.arbitrary V,le_trans (sub_nonpos.mpr h) ENNReal.toReal_nonneg⟩
  have hp : (perron (unitNet G)) ≠ ⊤ := by
    intro he
    rw [he,ENNReal.toReal_top] at h
    exact h hd.le
  have t : ENNReal.ofReal ((perron (unitNet G)).toReal - δ) < ⨆ v, at_vertex G v := by
    change _ < perron (unitNet G)
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hp]
    linarith
  obtain ⟨o,ho⟩ := lt_iSup_iff.mp t
  refine ⟨o,?_⟩
  rw [exact_part]
  have fin : (⨆ x : region G o, at_vertex G x.val) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hp
    exact iSup_le fun x => le_iSup (at_vertex G) x.val
  apply le_of_lt
  rw [←ENNReal.ofReal_lt_iff_lt_toReal (by linarith) fin]
  exact ho.trans_le (le_iSup (fun x : region G o => at_vertex G x.val) ⟨o,home G o⟩)

theorem connected_approx (h : Audit.A4292.claim_24) (G : Net V E) (hb : boundedDeg G)
    (hc : connectedN G) (δ : ℝ) (hd : 0 < δ) :
    ∃ f : V → ℝ, f ≠ 0 ∧ (Function.support f).Finite ∧
      ((perron (unitNet G)).toReal - δ) * ltwo f ≤ ltwo (adj G f) := by
  obtain ⟨cv,ce⟩ := countable_net G hb hc
  obtain ⟨A,hA⟩ := construct_operator (graphOf G) hb
  obtain ⟨f,hf,fs,hi⟩ := h V E (graphOf G) A ((connect_transfer _).mpr hc) hb hA δ hd
  refine ⟨fun x => f x,fun g => hf (lp.ext g),fs,?_⟩
  rw [perron_eq,←norm_repr f,←norm_repr (A f),adj_repr _ _ hA] at hi
  exact hi

theorem solution : Audit.A4292.claim_24 ↔ Audit.A4292s24.claim_1 := by
  constructor
  · intro h U D hn G hb ε he
    obtain ⟨o,ho⟩ := pick_part G (ε/2) (by positivity)
    obtain ⟨f,hf,fs,hi⟩ := connected_approx h _ (part_bounded G o hb) (part_connected G o)
      (ε/2) (by positivity)
    refine ⟨spread f,?_,?_,?_⟩
    · intro eq
      apply hf
      funext x
      simpa [spread] using congrFun eq x.val
    · refine (fs.image Subtype.val).subset ?_
      intro v hv
      by_cases e : v ∈ region G o
      · exact ⟨⟨v,e⟩,by simpa [Function.mem_support,spread,e] using hv,rfl⟩
      · exact (hv (by simp [spread,e])).elim
    · rw [norm_spread,adj_spread,norm_spread]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith)
        (show 0 ≤ ltwo f from Real.sqrt_nonneg _)) hi
  · intro h U D _ _ G A hc hb hA ε he
    have := ((connect_transfer G).mp hc).1
    obtain ⟨f,hf,fs,hi⟩ := h U D (netOf G) hb ε he
    have summ : Summable (fun x => (f x)^2) := by
      refine summable_of_hasFiniteSupport (fs.subset ?_)
      intro x hx e
      exact hx (by simp [e])
    let x : GraphL2 U := ⟨f,(mem_square f).mpr summ⟩
    refine ⟨x,fun e => hf (congrArg Subtype.val e),fs,?_⟩
    rw [perron_eq,←norm_repr x,←norm_repr (A x),adj_repr _ _ hA]
    exact hi

end Sub.S4396
