import Audit.A4292
import Audit.A4292s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4395

open Audit.A4292.Friedman0405020LateReadback Audit.A4292s23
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

theorem norm_operator (G : PairedGraph V E) (A : GraphL2 V →L[ℝ] GraphL2 V)
    (h : adjacencyOperator G A) : opSup (netOf G) = ‖A‖ := by
  let S := {r : ℝ | ∃ f : V → ℝ, Summable (fun v => (f v)^2) ∧ ltwo f = 1 ∧
    ltwo (adj (netOf G) f) = r}
  have bd : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro r ⟨f,hf,hn,rfl⟩
    let x : GraphL2 V := ⟨f,(mem_square f).mpr hf⟩
    have hx : ‖x‖ = 1 := (norm_repr x).symm.trans hn
    have eq : ltwo (adj (netOf G) f) = ‖A x‖ :=
      (congrArg ltwo (adj_repr G A h x).symm).trans (norm_repr _)
    rw [eq]
    simpa [hx] using A.le_opNorm x
  change sSup S = ‖A‖
  refine le_antisymm (Real.sSup_le bd (norm_nonneg _))
    (ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sSup_nonneg ?_) ?_)
  · rintro _ ⟨f,_,_,rfl⟩
    exact Real.sqrt_nonneg _
  · intro x hx
    refine le_csSup ⟨‖A‖,fun r hr => bd r hr⟩ ?_
    exact ⟨fun u => x u,(mem_square _).mp (lp.memℓp x),(norm_repr x).trans hx,
      (congrArg ltwo (adj_repr G A h x).symm).trans (norm_repr _)⟩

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

theorem finiteWalkCount (G : Net V E) (hb : boundedDeg G) (x : V) (k : ℕ) :
    walkCount (unitNet G) x x k ≠ ⊤ := by
  let P := {p : List E // runs (unitNet G) x x p ∧ walkSize (unitNet G) p = k}
  let embedPath : P → wordEnds G x k := fun p =>
    ⟨(p.val,x),p.property.1,by simpa [walkSize,unitNet] using p.property.2⟩
  have := (finiteWords G hb x k).to_subtype
  have : Finite P := Finite.of_injective embedPath (by
    intro a b h; exact Subtype.ext (congrArg (fun q => q.val.1) h))
  let _ := Fintype.ofFinite P
  change (∑' _ : P, (1:ℝ≥0∞)) ≠ ⊤
  simp [tsum_fintype]

theorem limits_real (u : ℕ → ℝ≥0∞) (h : ∀ k, u k ≠ ⊤) (r : ℝ) (hr : 0 ≤ r) :
    ((∀ k : ℕ, 0 < k → u k ≤ ENNReal.ofReal (r^k)) ∧
      Tendsto (fun n : ℕ => u (2*n)^(1/(2*(n:ℝ)))) atTop (𝓝 (ENNReal.ofReal r))) ↔
    ((∀ k : ℕ, 0 < k → (u k).toReal ≤ r^k) ∧
      Tendsto (fun n : ℕ => (u (2*n)).toReal^(1/(2*(n:ℝ)))) atTop (𝓝 r)) := by
  have eq (k) : u k ≤ ENNReal.ofReal (r^k) ↔ (u k).toReal ≤ r^k := by
    rw [←ENNReal.toReal_le_toReal (h k) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (pow_nonneg hr k)]
  simp_rw [eq]
  refine and_congr_right fun _ => ⟨fun t => ?_,fun t => ?_⟩
  · have e := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp t
    simpa only [Function.comp_def,ENNReal.toReal_ofReal hr,ENNReal.toReal_rpow] using e
  · apply (ENNReal.tendsto_ofReal t).congr
    intro n
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (h _)]

theorem solution : Audit.A4292.claim_23 ↔ Audit.A4292s23.claim_1 := by
  constructor
  · intro h U D G hb hc v
    obtain ⟨cv,ce⟩ := countable_net G hb hc
    obtain ⟨A,hA⟩ := construct_operator (graphOf G) hb
    have g := h U D (graphOf G) A ((connect_transfer _).mpr hc) hb hA v
    simp only [walks_match] at g
    have eq : opSup G = ‖A‖ := norm_operator (graphOf G) A hA
    dsimp only
    rw [eq]
    exact (limits_real _ (finiteWalkCount G hb v) _ (norm_nonneg A)).mp g
  · intro h U D _ _ G A hc hb hA v
    have g := h U D (netOf G) hb ((connect_transfer G).mp hc) v
    dsimp only at g
    rw [norm_operator G A hA] at g
    simp only [walks_match]
    exact (limits_real _ (finiteWalkCount (netOf G) hb v) _ (norm_nonneg A)).mpr g

end Sub.S4395
