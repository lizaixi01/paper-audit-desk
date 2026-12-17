import Audit.A4292
import Audit.A4292s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5852

open Audit.A4292s49
open Audit.A4292.Friedman0405020TangleReadback
open Audit.A4292.Friedman0405020LateReadback
open Filter Finset
open scoped Classical Topology ENNReal

variable {V E W F : Type} {k m : ℕ}

abbrev T17 (G : Net V E) := {p : E × E // nextArc G p.1 p.2}
abbrev Path17 (G : Net V E) (a b : E) (k : ℕ) :=
  {p : List (T17 G) // runs (turns G) a b p ∧ walkSize (turns G) p = k}

noncomputable def C17 (G : Net V E) (a b : E) (k : ℕ) := walkCount (turns G) a b k

theorem len17 (G : Net V E) (p : List (T17 G)) : walkSize (turns G) p = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change 1 + walkSize (turns G) p = _
    rw [ih,List.length_cons,add_comm]

theorem join17 (G : Net V E) (a b c : E) (p q : List (T17 G))
    (hp : runs (turns G) a b p) (hq : runs (turns G) b c q) :
    runs (turns G) a c (p ++ q) := by
  induction p generalizing a with
  | nil =>
    rw [runs] at hp
    exact hp.symm ▸ hq
  | cons e p ih =>
    rw [runs] at hp
    rw [List.cons_append,runs]
    exact ⟨hp.1,ih _ hp.2⟩

theorem concat17 (G : Net V E) (a b c : E) (k m : ℕ) :
    C17 G a b k * C17 G b c m ≤ C17 G a c (k+m) := by
  let h : Path17 G a b k × Path17 G b c m → Path17 G a c (k+m) := fun x =>
    ⟨x.1.val ++ x.2.val,join17 G a b c _ _ x.1.property.1 x.2.property.1,by
      rw [len17,List.length_append,← len17,← len17,x.1.property.2,x.2.property.2]⟩
  have hinj : Function.Injective h := by
    intro x y he
    have ht : x.1.val.length = y.1.val.length := by
      rw [← len17,← len17,x.1.property.2,y.1.property.2]
    have hh : x.1.val ++ x.2.val = y.1.val ++ y.2.val := congrArg Subtype.val he
    exact Prod.ext (Subtype.ext (List.append_inj_left hh ht))
      (Subtype.ext (List.append_inj_right hh ht))
  simp only [C17,walkCount,ENNReal.tsum_one,← ENat.toENNReal_mul,← ENat.card_prod]
  exact ENat.toENNReal_mono (ENat.card_le_card_of_injective hinj)

theorem onePath17 (G : Net V E) (a : E) : 1 ≤ C17 G a a 0 := by
  let x : Path17 G a a 0 := ⟨[],by rw [runs],rfl⟩
  have he : Function.Injective (fun _ : Unit => x) := fun _ _ _ => Subsingleton.elim _ _
  simpa [C17,walkCount,ENNReal.tsum_one] using
    ENat.toENNReal_mono (ENat.card_le_card_of_injective he)

-- Repetition works for infinite graphs as well. In particular the
-- supremum over base arcs commutes with restriction to finite sets of walks.
theorem repeat17 (G : Net V E) (a : E) (k m : ℕ) :
    C17 G a a k ^ m ≤ C17 G a a (k*m) := by
  induction m with
  | zero => simpa using onePath17 G a
  | succ m ih =>
    rw [pow_succ,mul_add,mul_one]
    exact (mul_le_mul_left ih _).trans (concat17 G a a a _ _)

theorem lower17 (G : Net V E) (a : E) (k : ℕ) (hk : 0 < k) :
    C17 G a a k ^ (1/(k:ℝ)) ≤ irr G := by
  unfold irr perron
  refine le_iSup_of_le a (le_limsup_of_frequently_le ?_)
  rw [frequently_atTop]
  intro n
  have hm : 0 < n+1 := by omega
  refine ⟨k*(n+1), le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hk),?_⟩
  have ht := ENNReal.rpow_le_rpow (repeat17 G a k (n+1))
    (show 0 ≤ 1/((k*(n+1):ℕ):ℝ) from by positivity)
  have he : ((n+1:ℕ):ℝ) * (1/((k*(n+1):ℕ):ℝ)) = 1/(k:ℝ) := by
    rw [Nat.cast_mul]
    field_simp
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,he] at ht
  exact ht

theorem diag17 (G : Net V E) (a : E) (k : ℕ) (hk : 0 < k) :
    C17 G a a k ≤ irr G ^ k := by
  have hu := ENNReal.rpow_le_rpow (lower17 G a k hk)
    (show 0 ≤ (k:ℝ) from by positivity)
  rw [← ENNReal.rpow_mul,one_div_mul_cancel (by positivity : (k:ℝ) ≠ 0),
    ENNReal.rpow_one,ENNReal.rpow_natCast] at hu
  exact hu

theorem upper17 (G : Net V E) (r : ℝ≥0∞)
    (h : ∀ a : E, ∀ k : ℕ, 0 < k → C17 G a a k ≤ r^k) : irr G ≤ r := by
  refine iSup_le fun a => limsup_le_of_le (h:=?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have ht := ENNReal.rpow_le_rpow (h a k hk)
    (show 0 ≤ 1/(k:ℝ) from by positivity)
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show (k:ℝ) * (1/(k:ℝ)) = 1 from by field_simp,ENNReal.rpow_one] at ht
  exact ht

-- Split a nonempty list at its first transition. The sigma index
-- is the next arc, restricted to the nonbacktracking transitions.
def prepend17 (G : Net V E) (a b : E) (k : ℕ) :
    (Σ u : {j : E // nextArc G a j}, Path17 G u.val b k) → Path17 G a b (k+1) :=
  fun z => ⟨⟨(a,z.1.val),z.1.property⟩ :: z.2.val, by
    rw [runs]
    exact ⟨rfl,z.2.property.1⟩, by
    rw [len17,List.length_cons,← len17,z.2.property.2]⟩

theorem prependBij17 (G : Net V E) (a b : E) (k : ℕ) : Function.Bijective (prepend17 G a b k) := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨p,hp⟩⟩ ⟨⟨w,hw⟩,⟨q,hq⟩⟩ he
    have hh := List.cons.inj (congrArg Subtype.val he)
    have he' : u = w := congrArg (fun z : T17 G => z.val.2) hh.1
    subst w
    obtain rfl : p = q := hh.2
    rfl
  · rintro ⟨l,hl,hk⟩
    rw [len17] at hk
    cases l with
    | nil => simp at hk
    | cons t l =>
      rcases t with ⟨⟨i,j⟩,ht⟩
      rw [runs] at hl
      obtain ⟨he,hu⟩ := hl
      change a = i at he
      subst i
      refine ⟨⟨⟨j,ht⟩,⟨l,hu,?_⟩⟩,rfl⟩
      rw [len17]
      exact Nat.succ.inj hk

theorem rec17 (G : Net V E) (a b : E) (k : ℕ) :
    C17 G a b (k+1) = ∑' u : {j : E // nextArc G a j}, C17 G u.val b k := by
  let e := Equiv.ofBijective _ (prependBij17 G a b k)
  exact (e.tsum_eq (fun _ => (1 : ℝ≥0∞))).symm.trans
    (tsum_sigma (fun _ _ => (1 : ℝ≥0∞)))

theorem nil17 (G : Net V E) (a b : E) :
    C17 G a b 0 = if a = b then 1 else 0 := by
  have hnil (z : Path17 G a b 0) : z.val = [] :=
    List.length_eq_zero_iff.mp ((len17 G z.val).symm.trans z.property.2)
  rw [C17,walkCount,ENNReal.tsum_one]
  split
  next h =>
    have hu : Unique (Path17 G a b 0) :=
      ⟨⟨⟨[],by rwa [runs],rfl⟩⟩,fun z => Subtype.ext (hnil z)⟩
    rw [ENat.card_eq_one_iff_unique.mpr ⟨hu⟩,ENat.toENNReal_one]
  next h =>
    have hu : IsEmpty (Path17 G a b 0) := by
      refine ⟨fun z => ?_⟩
      have hz := z.property.1
      rw [hnil z,runs] at hz
      exact h hz
    rw [(ENat.card_eq_zero_iff_empty _).mpr hu,ENat.toENNReal_zero]

def asNet17 (G : PairedGraph V E) : Net V E :=
  ⟨G.source,G.opposite,G.opposite_involutive⟩

def asPaired17 (G : Net V E) : PairedGraph V E :=
  ⟨G.tail,G.rev,G.back⟩


theorem matrixCount17 [Fintype E] [DecidableEq E] (G : PairedGraph V E) (a b : E) (k : ℕ) :
    C17 (asNet17 G) a b k = (((arcCount67 G)^k) a b : ℝ≥0∞) := by
  induction k generalizing a with
  | zero => rw [nil17,pow_zero,Matrix.one_apply]; simp
  | succ k ih =>
    rw [rec17,tsum_fintype,pow_succ',Matrix.mul_apply,Nat.cast_sum]
    simp_rw [ih]
    rw [← Finset.sum_subtype (univ.filter (nextArc (asNet17 G) a))
      (fun x => by simp) (fun x => (((arcCount67 G)^k) x b : ℝ≥0∞)),sum_filter]
    apply sum_congr rfl
    intro u _
    have he : nextArc (asNet17 G) a u ↔ nonbacktrackingStep G a u := Iff.rfl
    by_cases h : nonbacktrackingStep G a u <;> simp [arcCount67,he,h]

open scoped Matrix.Norms.Operator

theorem matrixNorm17 [Fintype E] [DecidableEq E] (G : PairedGraph V E) (a b : E) (k : ℕ) :
    (((arcCount67 G)^k) a b : ℝ) = ‖(G.nonbacktracking^k) a b‖ := by
  rw [← arcCount_complex67,← Matrix.map_pow]
  exact (Complex.norm_natCast _).symm

theorem radiusUpper17 [Fintype E] [DecidableEq E] (G : PairedGraph V E) :
    irr (asNet17 G) ≤ ENNReal.ofReal G.irredRadius := by
  rw [irredRadius67,ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜:=ℂ) _))]
  refine iSup_le fun a => ?_
  refine le_trans ?_ (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    G.nonbacktracking).limsup_eq.le
  refine limsup_le_limsup ?_
  filter_upwards with k
  apply ENNReal.rpow_le_rpow _ (by positivity)
  change C17 (asNet17 G) a a k ≤ _
  have he := ENNReal.ofReal_le_ofReal
    ((matrixNorm17 G a a k).le.trans (Matrix.norm_apply_le_linfty_opNorm _ _ _))
  rw [matrixCount17]
  rw [ENNReal.ofReal_natCast] at he
  rw [← ENNReal.ofReal_coe_nnreal]
  exact he

theorem radiusNonneg17 [Fintype E] [DecidableEq E] (G : PairedGraph V E) : 0 ≤ G.irredRadius := by
  rw [irredRadius67]
  exact ENNReal.toReal_nonneg

open scoped Matrix

theorem eigenIter17 [Fintype E] [DecidableEq E] (M : Matrix E E ℂ) (f : E → ℂ) (z : ℂ)
    (h : M *ᵥ f = z • f) (k : ℕ) : (M^k) *ᵥ f = z^k • f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,ih,smul_smul,
      mul_comm z,pow_succ]

-- Choose a nonzero coordinate with a minimal reachable set. Every
-- reachable coordinate that matters to the eigenvector can return.
def back17 (G : Net V E) (a b : E) : Prop := ∃ k, 1 ≤ C17 G a b k

theorem pivot17 [Fintype E] (G : Net V E) (f : E → ℂ) (hf : f ≠ 0) :
    ∃ a, f a ≠ 0 ∧ ∀ b, f b ≠ 0 → back17 G a b → back17 G b a := by
  let S := fun a => univ.filter (back17 G a)
  have hn : (univ.filter fun i => f i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image _ (fun i => (S i).card) hn
  refine ⟨a,(mem_filter.mp ha).2,?_⟩
  rintro b hb ⟨k,hk⟩
  have hba : S b ⊆ S a := by
    intro c hc
    obtain ⟨m,hm⟩ := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _,k+m,?_⟩
    exact (one_le_mul_of_one_le_of_one_le hk hm).trans (concat17 G a b c k m)
  have hEq := eq_of_subset_of_card_le hba (hm b (mem_filter.mpr ⟨mem_univ _,hb⟩))
  have haa : a ∈ S a := mem_filter.mpr ⟨mem_univ _,0,onePath17 G a⟩
  rw [← hEq] at haa
  exact (mem_filter.mp haa).2

theorem closed17 (G : PairedGraph V E) (a : E) (k : ℕ) :
    C17 (asNet17 G) a a k ≤ irr (asNet17 G) ^ k := by
  cases k with
  | zero => simp [nil17]
  | succ k => exact diag17 _ _ _ (Nat.succ_pos _)

theorem weight17 [Fintype E] [DecidableEq E] (G : PairedGraph V E) (a b : E) (w : ℂ)
    (hr : w ≠ 0 → back17 (asNet17 G) a b → back17 (asNet17 G) b a) :
    ∃ C : ℝ, ∀ k : ℕ, ‖(G.nonbacktracking^k) a b * w‖ ≤
      (irr (asNet17 G)).toReal ^ k * C := by
  by_cases hw : w = 0
  · exact ⟨0,fun k => by simp [hw]⟩
  by_cases hb : back17 (asNet17 G) a b
  · obtain ⟨m,hm⟩ := hr hw hb
    refine ⟨(irr (asNet17 G)).toReal ^ m * ‖w‖,?_⟩
    intro k
    have he : C17 (asNet17 G) a b k ≤ irr (asNet17 G) ^ (k+m) :=
      (le_mul_of_one_le_right' hm).trans
        ((concat17 (asNet17 G) a b a k m).trans (closed17 G a _))
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (radiusUpper17 G)
    have hu := ENNReal.toReal_mono (ENNReal.pow_ne_top hfin) he
    rw [matrixCount17,ENNReal.toReal_natCast,ENNReal.toReal_pow,pow_add,matrixNorm17] at hu
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · refine ⟨0,?_⟩
    intro k
    have he : (arcCount67 G ^ k) a b = 0 := by
      by_contra hh
      apply hb
      exact ⟨k,by rw [matrixCount17]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh⟩
    rw [norm_mul,← matrixNorm17,he,Nat.cast_zero,zero_mul,mul_zero]

theorem evBound17 [Fintype E] [DecidableEq E] (G : PairedGraph V E) (z : ℂ) (f : E → ℂ)
    (hf : f ≠ 0) (hz : G.nonbacktracking *ᵥ f = z • f) :
    ‖z‖ ≤ (irr (asNet17 G)).toReal := by
  obtain ⟨a,ha,hb⟩ := pivot17 (asNet17 G) f hf
  choose B hB using (fun b => weight17 G a b (f b) (hb b))
  let r := (irr (asNet17 G)).toReal
  have hpow (k : ℕ) : ‖z‖^k * ‖f a‖ ≤ r^k * ∑ b, B b := by
    rw [← norm_pow,← norm_mul]
    have h := congrFun (eigenIter17 _ _ _ hz k) a
    rw [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_apply,dotProduct] at h
    rw [← h,mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun b _ => hB b k)
  by_contra! hu
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hp : 0 < ‖z‖ := hr.trans_lt hu
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hp.le)
    ((div_lt_one hp).mpr hu)).mul_const (∑ b, B b)
  rw [zero_mul] at ht
  apply (not_le.mpr (norm_pos_iff.mpr ha))
  apply ge_of_tendsto ht
  filter_upwards with k
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp k),mul_comm]
  exact hpow k

theorem spectrum17 [Fintype E] (G : PairedGraph V E) :
    irr (asNet17 G) = ENNReal.ofReal G.irredRadius := by
  refine le_antisymm (radiusUpper17 G) ?_
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (radiusUpper17 G)
  have he : G.irredRadius ≤ (irr (asNet17 G)).toReal := by
    apply csSup_le ⟨0,Set.mem_insert _ _⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact ENNReal.toReal_nonneg
    · obtain ⟨z,f,hf,hz,rfl⟩ := hr
      exact evBound17 G z f hf hz
  exact (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_toReal hfin).le


theorem connected17 (G : PairedGraph V E) : G.connected ↔ connectedN (asNet17 G) := by
  have ht (i j : V) : linked (asNet17 G) (fun _ => True) i j ↔
      Relation.ReflTransGen G.adjacent i j := by
    simp only [linked,asNet17,head,true_and]
    rfl
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨⟨r⟩,fun i j => (ht i j).mpr ?_⟩
    have hi : Relation.ReflTransGen G.adjacent i r := by
      refine Relation.ReflTransGen.mono (r:=Function.swap G.adjacent) ?_ i r
        (Relation.ReflTransGen.swap _ _ (hr i))
      rintro a b ⟨e,rfl,rfl⟩
      exact ⟨G.opposite e,rfl,congrArg G.source (G.opposite_involutive e)⟩
    exact hi.trans (hr j)
  · rintro ⟨⟨r⟩,h⟩
    exact ⟨r,fun j => (ht r j).mp (h r j)⟩


open Audit.A4292.Friedman0405020FiniteTypesReadback (Endpoints)
open Audit.A4292.Friedman0405020PolynomialReadback (Tuple below beyond tupleSum)
open Audit.A4292.Friedman0405020WalkReadback (Form FormWalk)
variable {v e s d : ℕ} {T : Typ} {l : SizeT T} {w : Fin T.ne → List (Ltr d)}
def end17 (T : Typ) : Endpoints T.nv T.ne := ⟨T.src,T.dst⟩
def typ17 (T : Endpoints v e) : Typ := ⟨v,e,T.src,T.dst⟩

theorem type17 (T : Typ) :
    Audit.A4292.Friedman0405020FiniteTypesReadback.isType (end17 T) ↔ isType T := by
  constructor
  · rintro ⟨⟨r,hr⟩,h⟩
    refine ⟨r.pos,fun i j => ?_,h⟩
    have hi : Relation.ReflTransGen (neighbors T) i r := by
      refine Relation.ReflTransGen.mono (r:=Function.swap (neighbors T)) ?_ i r
        (Relation.ReflTransGen.swap _ _ (hr i))
      rintro a b ⟨x,hx⟩
      exact ⟨x,Or.symm hx⟩
    exact hi.trans (hr j)
  · rintro ⟨hn,h,g⟩
    exact ⟨⟨⟨0,hn⟩,h _⟩,g⟩

abbrev VV17 (T : Typ) (l : SizeT T) := SubVertex T.nv T.ne l
abbrev EE17 (T : Typ) (l : SizeT T) := SubEdge T.ne l
abbrev words17 (T : Typ) (d : ℕ) := Fin T.ne → List (Ltr d)

def vertex17 (T : Typ) (l : SizeT T) : VV17 T l ↪ Place T where
  toFun x := match x with
    | .inl v => .inl v
    | .inr p => .inr (p.1,p.2.val+1)
  inj' := by
    rintro (x | ⟨i,a⟩) (y | ⟨j,b⟩) h <;> simp at h ⊢
    · exact h
    · obtain ⟨rfl,he⟩ := h
      exact ⟨rfl,heq_of_eq (Fin.ext he)⟩

def edge17 (T : Typ) (l : SizeT T) : EE17 T l ≃ SubArc T l where
  toFun a := (⟨(a.1.1,a.1.2.val),a.1.2.isLt⟩,!a.2)
  invFun a := (⟨a.1.val.1,⟨a.1.val.2,a.1.property⟩⟩,!a.2)
  left_inv := by rintro ⟨⟨e,i⟩,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨⟨⟨e,i⟩,h⟩,b⟩; cases b <;> rfl

def lab17 (w : words17 T d) : ∀ j, Fin (lengths w j) → Sig (d/2) := fun j => (w j).get
def bead17 (w : words17 T d) := beadedGraph (end17 T) (lengths w) (lab17 w)

theorem tail17 (w : words17 T d) (a : EE17 T (lengths w)) :
    vertex17 T (lengths w) ((bead17 w).source a) =
      (subdiv T (lengths w)).tail (edge17 T (lengths w) a) := by
  rcases a with ⟨⟨i,j⟩,b⟩
  have hj : j.val < lengths w i := j.isLt
  cases b
  · simp [bead17,beadedGraph,subdiv,edge17,place,forwardFirst,vertex17,end17]
    split_ifs <;> first | rfl | omega | exact congrArg (fun n => Sum.inr (i,n)) (show j.val - 1 + 1 = j.val by omega)
  · simp [bead17,beadedGraph,subdiv,edge17,place,forwardLast,vertex17,end17]
    split_ifs <;> rfl

theorem letter17 (w : words17 T d) (a : EE17 T (lengths w)) :
    (bead17 w).tag a = letterAt w (edge17 T (lengths w) a) := by
  rcases a with ⟨⟨i,j⟩,b⟩
  cases b <;> rfl

theorem rev17 (w : words17 T d) (a : EE17 T (lengths w)) :
    edge17 T (lengths w) ((bead17 w).opposite a) =
      (subdiv T (lengths w)).rev (edge17 T (lengths w) a) := rfl

def mark17 (T : Typ) (l : SizeT T) (i : Fin T.ne) (r : ℕ) : VV17 T l :=
  if _hr : r = 0 then .inl (T.src i) else
  if h : r < l i then .inr ⟨i,⟨r-1,by omega⟩⟩ else .inl (T.dst i)

theorem markPlace17 (i : Fin T.ne) (r : ℕ) (h : r ≤ l i) :
    vertex17 T l (mark17 T l i r) = place T l i r := by
  unfold mark17 place
  split_ifs <;> first | rfl | omega |
    exact congrArg (fun n => Sum.inr (i,n)) (show r - 1 + 1 = r by omega)

theorem last17 (hl : ∀ i, 0 < l i) (i : Fin T.ne) :
    mark17 T l i (l i) = .inl (T.dst i) := by simp [mark17,(hl i).ne']

def dart17 (i : Fin T.ne) (j : Fin (lengths w i)) (b : Bool) :
    EE17 T (lengths w) := (⟨i,j⟩,b)

theorem src17 (w : words17 T d) (i : Fin T.ne) (j : Fin (lengths w i)) (b : Bool) :
    (bead17 w).source (dart17 (w:=w) i j b) =
      mark17 T (lengths w) i (if b then j.val + 1 else j.val) := by
  apply (vertex17 _ _).injective
  rw [tail17,markPlace17 _ _ (by split <;> omega)]
  cases b <;> rfl

theorem dst17 (w : words17 T d) (i : Fin T.ne) (j : Fin (lengths w i)) (b : Bool) :
    (bead17 w).target (dart17 (w:=w) i j b) =
      mark17 T (lengths w) i (if b then j.val else j.val + 1) := by
  change (bead17 w).source (dart17 (w:=w) i j (!b)) = _
  rw [src17]
  cases b <;> rfl

theorem chain17 (w : words17 T d) (i : Fin T.ne) (r : ℕ) (hr : r ≤ lengths w i) :
    Relation.ReflTransGen (bead17 w).toPairedGraph.adjacent
      (.inl (T.src i)) (mark17 T (lengths w) i r) ∧
    Relation.ReflTransGen (bead17 w).toPairedGraph.adjacent
      (mark17 T (lengths w) i r) (.inl (T.src i)) := by
  induction r with
  | zero => exact ⟨.refl,.refl⟩
  | succ r ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    exact ⟨h1.tail ⟨dart17 (w:=w) i ⟨r,hr⟩ false,src17 _ _ _ _,dst17 _ _ _ _⟩,
      h2.head ⟨dart17 (w:=w) i ⟨r,hr⟩ true,src17 _ _ _ _,dst17 _ _ _ _⟩⟩

theorem beadConn17 (hT : isType T) (hw : ∀ i, 0 < lengths w i) :
    (bead17 w).toPairedGraph.connected := by
  let u : Fin T.nv := ⟨0,hT.1⟩
  have hs (v : Fin T.nv) :
      Relation.ReflTransGen (bead17 w).toPairedGraph.adjacent (.inl u) (.inl v) := by
    refine Relation.ReflTransGen.lift' (p:=(bead17 w).toPairedGraph.adjacent)
      Sum.inl ?_ _ _ (hT.2.1 u v)
    rintro x y ⟨i,hi⟩
    have hh := chain17 w i _ le_rfl
    rw [last17 hw] at hh
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh.1
    · exact hh.2
  refine ⟨.inl u,?_⟩
  rintro (v|⟨i,j⟩)
  · exact hs v
  · have hj : j.val < lengths w i - 1 := j.isLt
    have ht := (chain17 w i (j.val+1) (by omega)).1
    have he : mark17 T (lengths w) i (j.val+1) = Sum.inr ⟨i,j⟩ := by
      simp [mark17, show j.val + 1 < lengths w i by omega]
    rw [he] at ht
    exact (hs _).trans ht

def local17 (G : TaggedGraph s V E) : Prop :=
  ∀ a b, G.source a = G.source b → G.tag a = G.tag b → a = b

theorem locally17 (w : words17 T d) : local17 (bead17 w) ↔ consistent w := by
  constructor
  · intro h a b
    obtain ⟨a,rfl⟩ := (edge17 T (lengths w)).surjective a
    obtain ⟨b,rfl⟩ := (edge17 T (lengths w)).surjective b
    rw [←tail17,←tail17,←letter17,←letter17]
    exact fun ht hl => congrArg _ (h _ _ ((vertex17 _ _).injective ht) hl)
  · intro h a b ht hl
    apply (edge17 T (lengths w)).injective
    apply h
    · rw [←tail17,←tail17,ht]
    · rwa [←letter17,←letter17]
    
theorem deterministic17 (G : TaggedGraph s V E) (hg : G.isPermutationTangle) : local17 G := by
  obtain ⟨_,n,p,_,ι,ρ,_,he⟩ := hg
  intro a b hs ht
  apply ρ.injective
  have hs' : (permutationGraph p).source (ρ a) = (permutationGraph p).source (ρ b) :=
    (he a).2.1.symm.trans (hs ▸ (he b).2.1)
  have ht' := (he a).2.2.2.symm.trans (ht.trans (he b).2.2.2)
  generalize ρ a = i, ρ b = j at hs' ht' ⊢
  rcases i with ⟨⟨x,u⟩,c⟩
  rcases j with ⟨⟨y,v⟩,d⟩
  change (x,c) = (y,d) at ht'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht'
  cases c <;> simp_all only [permutationGraph,Bool.false_eq_true,ite_false,ite_true,
    Equiv.apply_eq_iff_eq]

-- A consistent finite labelling extends, generator by generator, to permutations.
theorem complete17 [Finite V] [Finite E] (G : TaggedGraph s V E)
    (hc : G.toPairedGraph.connected) (hl : local17 G) : G.isPermutationTangle := by
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let ι : V ≃ Fin n := Fintype.equivFin V
  have extend (j : Fin s) : ∃ p : Equiv.Perm (Fin n), ∀ a, G.tag a = (j,false) →
      p (ι (G.source a)) = ι (G.target a) := by
    let D := {a : E // G.tag a = (j,false)}
    have h1 : Function.Injective (fun a : D => ι (G.source a.val)) := by
      intro a b h
      exact Subtype.ext (hl _ _ (ι.injective h) (a.property.trans b.property.symm))
    have h2 : Function.Injective (fun a : D => ι (G.target a.val)) := by
      intro a b h
      refine Subtype.ext (G.opposite_involutive.injective (hl _ _ (ι.injective h) ?_))
      rw [G.tag_opposite,G.tag_opposite,a.property,b.property]
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ h1 h2
    exact ⟨p,fun a ha => hp ⟨a,ha⟩⟩
  choose p hp using extend
  let f := fun a => (((G.tag a).1,
    if (G.tag a).2 then ι (G.target a) else ι (G.source a)),(G.tag a).2)
  have hs (a) : ι (G.source a) = (permutationGraph p).source (f a) := by
    by_cases ha : (G.tag a).2 = true
    · have hh := hp (G.tag a).1 (G.opposite a) (by rw [G.tag_opposite]; simp [inverseSig,ha])
      simpa [permutationGraph,f,ha,PairedGraph.target,G.opposite_involutive _] using hh.symm
    · simp [permutationGraph,f,ha]
  have hi : Function.Injective f := by
    intro a b he
    apply hl
    · apply ι.injective
      rw [hs a,hs b,he]
    · exact congrArg (fun x => (x.1.1,x.2)) he
  obtain ⟨x,hx⟩ := hc
  refine ⟨⟨x,hx⟩,n,p,(ι x).pos,ι.toEmbedding,⟨f,hi⟩,fun _ => Set.mem_univ _,fun a =>
    ⟨Set.mem_univ _,hs a,?_,rfl⟩⟩
  change f (G.opposite a) = (permutationGraph p).opposite (f a)
  simp [f,G.tag_opposite,inverseSig,PairedGraph.target,G.opposite_involutive _,permutationGraph]
  cases (G.tag a).2 <;> rfl

theorem isBead17 (ht : isType T) (hp : ∀ i, 0 < lengths w i) (hw : consistent w) :
    (bead17 w).isPermutationTangle :=
  complete17 _ (beadConn17 ht hp) ((locally17 w).mpr hw)

variable {n : ℕ}

def relabel17 (p : Fin s → Equiv.Perm (Fin n)) :
    ((Fin s × Fin n) × Bool) ≃ (Fin n × Fin s × Bool) where
  toFun e := ((permutationGraph p).source e,e.1.1,!e.2)
  invFun x := ((x.2.1,if x.2.2 then x.1 else (p x.2.1).symm x.1),!x.2.2)
  left_inv := by rintro ⟨⟨j,v⟩,b⟩; cases b <;> simp [permutationGraph]
  right_inv := by rintro ⟨v,j,b⟩; cases b <;> simp [permutationGraph]

def jump17 (p : Fin s → Equiv.Perm (Fin n)) (x : Fin n × Fin s × Bool) :=
  if x.2.2 then p x.2.1 x.1 else (p x.2.1).symm x.1

theorem other17 (p : Fin s → Equiv.Perm (Fin n)) (e : (Fin s × Fin n) × Bool) :
    relabel17 p ((permutationGraph p).opposite e) =
      (jump17 p (relabel17 p e),(relabel17 p e).2.1,!(relabel17 p e).2.2) := by
  rcases e with ⟨⟨j,v⟩,b⟩
  cases b <;> simp [jump17,relabel17,permutationGraph]

def net17 (H : TaggedGraph (d/2) (Fin v) (Fin e)) : SmallNet :=
  ⟨v,e,asNet17 H.toPairedGraph⟩

theorem inModel17 {H : TaggedGraph (d/2) (Fin v) (Fin e)}
    (h : H.isPermutationTangle) : tangle d (net17 (d:=d) H) := by
  refine ⟨(connected17 _).mp h.1,?_⟩
  obtain ⟨n,p,_,ι,g,_,he⟩ := h.2
  let ρ := g.trans (relabel17 p).toEmbedding
  have hs (a) : (ρ a).1 = ι (H.source a) := (he a).2.1.symm
  have ht (a) : ρ (H.opposite a) = (jump17 p (ρ a),(ρ a).2.1,!(ρ a).2.2) := by
    change relabel17 p (g (H.opposite a)) = _
    rw [(he a).2.2.1]
    exact other17 p (g a)
  refine ⟨n,p,ι,ρ,fun a => ⟨hs a,?_⟩⟩
  have hj : jump17 p (ρ a) = ι (H.target a) :=
    (congrArg Prod.fst (ht a)).symm.trans (hs _)
  exact ⟨(ht a).trans (by rw [hj]; rfl),hj⟩

def crit17 (d : ℕ) (U : SmallNet) :=
  ENNReal.ofReal (Real.sqrt ((d:ℝ)-1)) ≤ irr U.G

def F17 (d : ℕ) : Set SmallNet := {U | tangle d U ∧ crit17 d U}
def bans17 (s : ℕ) : TangleSet s := fun _ _ =>
  {H | H.isPermutationTangle ∧ H.toPairedGraph.supercritical (2*s)}

theorem block17 (T : Typ) (d : ℕ) : mustBlock T d (F17 d) :=
  ⟨fun _ h => h.1,fun _ h g _ => ⟨h,g⟩⟩

theorem ban17 (T : Typ) (s : ℕ) :
    (∀ v e ψ, ψ ∈ bans17 s v e → ψ.isPermutationTangle) ∧
      allSupercriticalInType (end17 T) (bans17 s) :=
  ⟨fun _ _ _ h => h.1, fun _ _ _ h g _ => ⟨h,g⟩⟩

theorem super17 (d : ℕ) (H : TaggedGraph (d/2) (Fin v) (Fin e)) :
    H.toPairedGraph.supercritical d ↔ crit17 d (net17 (d:=d) H) := by
  unfold PairedGraph.supercritical crit17 net17
  rw [spectrum17,ENNReal.ofReal_le_ofReal_iff (radiusNonneg17 _)]

theorem incident17 {U : SmallNet} (hd : 4 ≤ d) (hg : U ∈ F17 d) :
    Function.Surjective U.G.tail := by
  let G := asPaired17 U.G
  have hpos : 0 < G.irredRadius := by
    have hh : ENNReal.ofReal (Real.sqrt ((d:ℝ)-1)) ≤ irr (asNet17 G) := hg.2
    rw [spectrum17,ENNReal.ofReal_le_ofReal_iff (radiusNonneg17 _)] at hh
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by have : (4:ℝ) ≤ d := by exact_mod_cast hd
                                                linarith)) hh
  have hn : Nonempty (Fin U.m) := by
    by_contra! h
    apply (not_le_of_gt hpos)
    apply csSup_le ⟨0,Set.mem_insert _ _⟩
    rintro r (rfl | ⟨_,f,hf,_,_⟩)
    · exact le_rfl
    · exact False.elim (hf (funext fun i => isEmptyElim i))
  obtain ⟨a⟩ := hn
  intro x
  have path : Relation.ReflTransGen G.adjacent (G.source a) x := by
    have h := hg.1.1.2 (G.source a) x
    simp only [linked,true_and] at h
    exact h
  cases path with
  | refl => exact ⟨a,rfl⟩
  | tail _ h =>
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨G.opposite b,rfl⟩

def strip17 (T : Typ) (l : SizeT T) (a : EE17 T l) : Segment T := (a.1.1,a.1.2.val)

theorem sameStrip17 (w : words17 T d) (a b : EE17 T (lengths w)) :
    strip17 T (lengths w) a = strip17 T (lengths w) b ↔
    a = b ∨ (bead17 w).opposite a = b := by
  rcases a with ⟨⟨i,j⟩,c⟩
  rcases b with ⟨⟨i',j'⟩,c'⟩
  constructor
  · intro h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj h
    obtain rfl := Fin.ext h'
    cases c <;> cases c' <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rintro (h|h) <;> rw [←h]
    rfl

theorem visit17 {s k : ℕ} {G : TaggedGraph s V E} (X : EdgeWalk V E k)
    (hx : X.isWalk G.toPairedGraph) {a b : ℕ} {y : E}
    (hy : y ∈ X.visitedEdges G.toPairedGraph a b) :
    G.source y ∈ X.visitedVertices a b := by
  obtain ⟨i,h1,h2,rfl|rfl⟩ := hy
  · exact ⟨i.castSucc,h1,h2.le,(hx i).1⟩
  · exact ⟨i.succ,by simp; omega,h2,(hx i).2⟩

theorem slice17 {α β : Type} (p : List α) (f : α → β) (b : β) (i j : ℕ) :
    b ∈ ((p.map f).drop i).take j ↔
    ∃ t : Fin p.length, i ≤ t.val ∧ t.val < i+j ∧ f (p.get t) = b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨r,h,rfl⟩
    simp only [List.length_take,List.length_drop,List.length_map] at h
    refine ⟨⟨i+r,by omega⟩,by simp,by simp; omega,?_⟩
    simp
  · rintro ⟨t,h1,h2,rfl⟩
    refine ⟨t.val-i,by simp only [List.length_take,List.length_drop,List.length_map]; omega,?_⟩
    simp [Nat.add_sub_of_le h1]

def view17 (w : words17 T d) (u : Fin T.nv) (p : List (EE17 T (lengths w))) :=
  listEdgeWalk (bead17 w).toPairedGraph (Sum.inl u) p

theorem window17 (w : words17 T d) (u : Fin T.nv) (p : List (EE17 T (lengths w)))
    (i j : ℕ) (y : EE17 T (lengths w)) :
    strip17 T (lengths w) y ∈ ((p.map (strip17 T (lengths w))).drop i).take j ↔
    y ∈ (view17 w u p).visitedEdges (bead17 w).toPairedGraph i j := by
  rw [slice17]
  simp only [EdgeWalk.visitedEdges,Set.mem_ofPred_eq,sameStrip17 w]
  rfl

theorem liftWindow17 (hd : 4 ≤ d) (hw : consistent w)
    (u : Fin T.nv) (p : List (EE17 T (lengths w))) (i j : ℕ)
    (hx : (view17 w u p).isWalk (bead17 w).toPairedGraph)
    {U : SmallNet} (hu : U ∈ F17 d)
    (h : contained U T (lengths w)
       (· ∈ ((p.map (strip17 T (lengths w))).drop i).take j)) :
    ∃ H : TaggedGraph (d/2) (Fin U.v) (Fin U.m),
      H.isPermutationTangle ∧ H.toPairedGraph.supercritical d ∧
      H.inclusionOn (bead17 w) ((view17 w u p).visitedVertices i j)
        ((view17 w u p).visitedEdges (bead17 w).toPairedGraph i j) := by
  obtain ⟨v,f,hf⟩ := h
  let g := f.trans (edge17 T (lengths w)).symm.toEmbedding
  have ge (a) : edge17 T (lengths w) (g a) = f a := Equiv.apply_symm_apply _ _
  have gr (a) : g (U.G.rev a) = (bead17 w).opposite (g a) := by
    apply (edge17 T _).injective
    rw [rev17,ge,ge,(hf a).2.2]
  have gs (a) : vertex17 T _ ((bead17 w).source (g a)) = v (U.G.tail a) := by
    rw [tail17,ge,(hf a).2.1]
  have gv (a) : g a ∈ (view17 w u p).visitedEdges (bead17 w).toPairedGraph i j := by
    rw [←window17]
    change (edge17 T (lengths w) (g a)).1.val ∈ _
    rw [ge]
    exact (hf a).1
  choose t ht using incident17 hd hu
  let b := fun x => (bead17 w).source (g (t x))
  have bv (x) : vertex17 T _ (b x) = v x := by unfold b; rw [gs,ht]
  have bi : Function.Injective b := fun x y he =>
    v.injective ((bv x).symm.trans ((congrArg _ he).trans (bv y)))
  have bs (a) : b (U.G.tail a) = (bead17 w).source (g a) :=
    (vertex17 T _).injective ((bv _).trans (gs a).symm)
  let H : TaggedGraph (d/2) (Fin U.v) (Fin U.m) := {
    toPairedGraph := asPaired17 U.G
    tag := fun a => (bead17 w).tag (g a)
    tag_opposite := fun a => by
      change (bead17 w).tag (g (U.G.rev a)) = _
      rw [gr,TaggedGraph.tag_opposite]
  }
  refine ⟨H,complete17 _ ((connected17 _).mpr hu.1.1) ?_,(super17 d H).mpr hu.2,
    ⟨b,bi⟩,g,fun x => visit17 _ hx (gv (t x)),fun a => ⟨gv a,bs a,gr a,rfl⟩⟩
  intro a c hs ht'
  exact g.injective ((locally17 w).mpr hw _ _
    ((bs a).symm.trans ((congrArg b hs).trans (bs c))) ht')

theorem readWindow17 (w : words17 T d)
    (u : Fin T.nv) (p : List (EE17 T (lengths w))) (i j : ℕ)
    (H : TaggedGraph (d/2) (Fin v) (Fin e))
    (hi : H.inclusionOn (bead17 w) ((view17 w u p).visitedVertices i j)
        ((view17 w u p).visitedEdges (bead17 w).toPairedGraph i j)) :
    contained (net17 (d:=d) H) T (lengths w)
       (· ∈ ((p.map (strip17 T (lengths w))).drop i).take j) := by
  obtain ⟨r,g,_,h⟩ := hi
  refine ⟨r.trans (vertex17 T _),g.trans (edge17 T _).toEmbedding,fun a => ?_⟩
  refine ⟨(window17 w u p i j (g a)).mpr (h a).1,?_,?_⟩
  · exact (tail17 w (g a)).symm.trans (congrArg (vertex17 T _) (h a).2.1.symm)
  · exact (rev17 w (g a)).symm.trans (congrArg (edge17 T _) (h a).2.2.1.symm)

def safe17 (T : Typ) (l : SizeT T) (F : Set SmallNet) (S : ℕ) (q : List (Segment T)) :=
  ∀ x y z, q = x ++ y ++ z → 0 < y.length → y.length ≤ S →
    ∀ H ∈ F, ¬ contained H T l (· ∈ y)

theorem safeIff17 (T : Typ) (l : SizeT T) (F : Set SmallNet) (S : ℕ)
    (q : List (Segment T)) :
    safe17 T l F S q ↔
    ∀ i j : ℕ, i+j ≤ q.length → 0 < j → j ≤ S →
      ∀ H ∈ F, ¬ contained H T l (· ∈ ((q.drop i).take j)) := by
  constructor
  · intro h i j he hj hs
    have hlen : ((q.drop i).take j).length = j := by
      simp [List.length_take,List.length_drop,Nat.min_eq_left (show j ≤ q.length-i by omega)]
    apply h (q.take i) _ ((q.drop i).drop j)
    · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    · rwa [hlen]
    · rwa [hlen]
  · rintro h x y z rfl hy hs
    have hh := h x.length y.length (by simp) hy hs
    simpa [List.append_assoc] using hh

theorem fromSelect17 (hd : 4 ≤ d) (he : 2*(d/2)=d) (hw : consistent w)
    (u : Fin T.nv) (p : List (EE17 T (lengths w))) {S : ℕ}
    (hp : ∀ i, 0 < lengths w i ∧ irreducibleEdgeLabel (lab17 w i))
    (hg : (bead17 w).isPermutationTangle)
    {Θ : TangleSet (d/2)} (hΘ : allSupercriticalInType (end17 T) Θ)
    (hx : (view17 w u p).isWalk (bead17 w).toPairedGraph)
    (hs : (view17 w u p).selective (bead17 w) S Θ) :
    safe17 T (lengths w) (F17 d) S (p.map (strip17 T (lengths w))) := by
  rw [safeIff17]
  intro i j hl _ hj U hu h
  obtain ⟨H,ht,hc,hsub⟩ := liftWindow17 hd hw u p i j hx hu h
  rw [List.length_map] at hl
  refine hs i j hl hj _ _ H (hΘ _ _ H ht (by rwa [he]) ?_) hsub
  obtain ⟨f,g,_,hh⟩ := hsub
  exact ⟨lengths w,lab17 w,hp,hg,f,g,fun _ => Set.mem_univ _,
    fun a => ⟨Set.mem_univ _,(hh a).2⟩⟩

theorem toSelect17 (hd : 4 ≤ d) (he : 2*(d/2)=d)
    (u : Fin T.nv) (p : List (EE17 T (lengths w))) {S : ℕ}
    (hs : safe17 T (lengths w) (F17 d) S (p.map (strip17 T (lengths w)))) :
    (view17 w u p).selective (bead17 w) S (bans17 (d/2)) := by
  intro i j hl hj v e G hm hsub
  have hc := hm.2
  rw [he] at hc
  have hG : net17 (d:=d) G ∈ F17 d := ⟨inModel17 hm.1,(super17 d G).mp hc⟩
  have h := readWindow17 w u p i j G hsub
  have hj' : 0 < j := by
    obtain ⟨r,f,_,hf⟩ := hsub
    obtain ⟨x,_⟩ := hm.1.1
    obtain ⟨a,_⟩ := incident17 hd hG x
    obtain ⟨t,ht,ht',_⟩ := (hf a).1
    omega
  exact (safeIff17 _ _ _ _ _).mp hs i j (by rwa [List.length_map]) hj' hj _ hG h

-- Exchange the two orientation conventions, and expand one token at a time.
def flip17 (x : Fin e × Bool) := (x.1,!x.2)
theorem flipFlip17 (x : Fin e × Bool) : flip17 (flip17 x) = x := by simp [flip17]

def chainRel17 (T : Typ) (x y : StepT T) :=
  toT T x = fromT T y ∧ y ≠ (x.1,!x.2)

def walkRel17 (G : PairedGraph V E) (x y : E) := G.target x = G.source y ∧ y ≠ G.opposite x

def part17 (w : words17 T d) (x : StepT T) :=
  directedBeads (lengths w) (flip17 x)

theorem mapPart17 (w : words17 T d) (x : StepT T) :
    (part17 w x).map (strip17 T (lengths w)) = stretch T (lengths w) x := by
  rcases x with ⟨i,b⟩
  cases b <;> apply List.ext_getElem <;>
    simp [part17,directedBeads,flip17,strip17,stretch,List.getElem_reverse,Fin.val_rev]
  intros
  omega

def firstArc17 (w : words17 T d) (hp : ∀ i, 0 < lengths w i) (x : StepT T) :=
  dart17 (w:=w) x.1 (if x.2 then ⟨0,hp _⟩ else Fin.rev ⟨0,hp _⟩) (!x.2)
def finalArc17 (w : words17 T d) (hp : ∀ i, 0 < lengths w i) (x : StepT T) :=
  dart17 (w:=w) x.1 (if x.2 then Fin.rev ⟨0,hp _⟩ else ⟨0,hp _⟩) (!x.2)

theorem partInfo17 (w : words17 T d) (hp : ∀ i, 0 < lengths w i) (x : StepT T) :
    (part17 w x).head? = some (firstArc17 w hp x) ∧
    (part17 w x).getLast? = some (finalArc17 w hp x) ∧
    (bead17 w).source (firstArc17 w hp x) = .inl (fromT T x) ∧
    (bead17 w).target (finalArc17 w hp x) = .inl (toT T x) := by
  have h : part17 w x ≠ [] := by
    intro h0
    exact (hp x.1).ne' (List.ofFn_eq_nil_iff.mp h0)
  rw [List.head?_eq_some_head h,List.getLast?_eq_some_getLast h]
  rcases x with ⟨i,b⟩
  have hi := hp i
  have h1 := last17 hp i
  refine ⟨?_,?_,?_,?_⟩
  · cases b <;> simp [part17,flip17,directedBeads,List.head_ofFn,firstArc17,dart17]
  · cases b <;> simp [part17,flip17,directedBeads,List.getLast_ofFn,finalArc17,dart17,
      Fin.ext_iff,Fin.val_rev]
    omega
  · unfold firstArc17
    rw [src17]
    cases b <;> simp [fromT,Fin.val_rev,Nat.sub_add_cancel hi,h1]
    rfl
  · unfold finalArc17
    rw [dst17]
    cases b <;> simp [toT,Fin.val_rev,Nat.sub_add_cancel hi,h1]
    rfl

theorem link17 (w : words17 T d) (hp : ∀ i, 0 < lengths w i) (x y : StepT T) :
    walkRel17 (bead17 w).toPairedGraph (finalArc17 w hp x) (firstArc17 w hp y) ↔
      chainRel17 T x y := by
  unfold walkRel17 chainRel17
  rw [(partInfo17 _ hp x).2.2.2,(partInfo17 _ hp y).2.2.1,Sum.inl.injEq]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · intro h
    exact Prod.ext (congrArg (fun z => z.1.1) h)
      (by simpa [firstArc17,finalArc17,dart17,bead17,beadedGraph] using
        congrArg (fun z => !z.2) h)
  · rintro rfl
    rcases x with ⟨i,b⟩
    cases b <;> rfl

theorem inPart17 (w : words17 T d) (x : StepT T) :
    (part17 w x).IsChain (walkRel17 (bead17 w).toPairedGraph) := by
  rcases x with ⟨i,b⟩
  apply List.isChain_iff_getElem.mpr
  intro k hk
  simp only [part17,directedBeads,flip17,List.length_ofFn] at hk
  simp only [part17,directedBeads,flip17,List.getElem_ofFn]
  let idx := fun j : Fin (lengths w i) => if !b then Fin.rev j else j
  change walkRel17 _ (dart17 (w:=w) i (idx ⟨k,by omega⟩) (!b))
    (dart17 (w:=w) i (idx ⟨k+1,hk⟩) (!b))
  constructor
  · rw [src17,dst17]
    congr 1
    cases b <;> simp [idx,Fin.val_rev]
    omega
  · intro he
    have h : (!b) = !(!b) := congrArg Prod.snd he
    cases b <;> contradiction

theorem expandAdj17 (w : words17 T d) (hp : ∀ i, 0 < lengths w i) (p : List (StepT T)) :
    (p.flatMap (part17 w)).IsChain (walkRel17 (bead17 w).toPairedGraph) ↔
      p.IsChain (chainRel17 T) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons,List.isChain_append,iff_true_intro (inPart17 w a),ih,(partInfo17 w hp a).2.1]
    cases p with
    | nil => simp
    | cons b p =>
      have h : part17 w b ≠ [] := by
        intro he
        have hb := (partInfo17 w hp b).1
        rw [he] at hb
        contradiction
      rw [List.flatMap_cons,List.head?_append_of_ne_nil _ h,(partInfo17 w hp b).1,
        List.isChain_cons_cons]
      simp only [Option.mem_def,Option.some.injEq,forall_eq',link17,true_and]
      exact and_comm

theorem isChain17 {α : Type} (R : α → α → Prop) (p : List α) :
    p.IsChain R ↔ ∀ i j : Fin p.length, j.val = i.val+1 → R (p.get i) (p.get j) := by
  rw [List.isChain_iff_getElem]
  constructor
  · rintro h ⟨i,hi⟩ ⟨j,hj⟩ he
    change j = i+1 at he
    subst j
    exact h _ hj
  · exact fun h i hi => h ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl

theorem edgeWalk17 (G : PairedGraph V E) (x : V) (p : List E) (h : p ≠ []) :
    ((listEdgeWalk G x p).isWalk G ∧ (listEdgeWalk G x p).isIrreducible G ∧
      (listEdgeWalk G x p).isClosed) ↔
      p.head?.map G.source = some x ∧ p.getLast?.map G.target = some x ∧
      p.IsChain (walkRel17 G) := by
  have hp : 0 < p.length := List.length_pos_iff.mpr h
  let z : Fin p.length := ⟨0,hp⟩
  let r : Fin p.length := ⟨p.length-1,by omega⟩
  let X := listEdgeWalk G x p
  have he (a b : Fin p.length) (hab : b.val = a.val+1) :
      a.succ = b.castSucc := Fin.ext hab.symm
  have hx0 : X.1 z.castSucc = x := rfl
  have hxl : X.1 (Fin.last p.length) = G.target (p.get r) := by
    simp [X,listEdgeWalk,hp.ne',r]
  have hxx (i : Fin p.length) : X.1 i.succ = G.target (p.get i) := by
    simp [X,listEdgeWalk]
  rw [List.head?_eq_some_head h,List.getLast?_eq_some_getLast h,isChain17]
  simp only [Option.map_some,Option.some.injEq,List.head_eq_getElem,List.getLast_eq_getElem]
  change (X.isWalk G ∧ X.isIrreducible G ∧ X.isClosed) ↔
    G.source (p.get z) = x ∧ G.target (p.get r) = x ∧ _
  constructor
  · rintro ⟨hw,hi,hc⟩
    refine ⟨(hw z).1.symm.trans hx0,hxl.symm.trans hc.symm,fun i j hij => ?_⟩
    exact ⟨(hxx i).symm.trans ((congrArg X.1 (he i j hij)).trans (hw j).1),hi i j hij⟩
  · rintro ⟨h0,hl,hc⟩
    refine ⟨fun i => ⟨?_,hxx i⟩,fun i j hij => (hc i j hij).2,(hxl.trans hl).symm⟩
    by_cases hi : i.val = 0
    · rw [show i = z from Fin.ext hi]
      exact hx0.trans h0.symm
    · let a : Fin p.length := ⟨i.val-1,by omega⟩
      have ha : i.val = a.val+1 := by simp [a]; omega
      rw [←he a i ha]
      exact (hxx a).trans (hc a i ha).1

def circuit17 (T : Typ) (u : Fin T.nv) (p : List (StepT T)) :=
  p.head?.map (fromT T) = some u ∧ p.getLast?.map (toT T) = some u ∧
    p.IsChain (chainRel17 T)

theorem expand17 (w : words17 T d) (hp : ∀ i, 0 < lengths w i) (u : Fin T.nv)
    (p : List (StepT T)) (h : p ≠ []) :
    let X := view17 w u (p.flatMap (part17 w))
    (X.isWalk (bead17 w).toPairedGraph ∧ X.isIrreducible (bead17 w).toPairedGraph ∧ X.isClosed) ↔
      circuit17 T u p := by
  have h0 : (p.flatMap (part17 w)).head?.map (bead17 w).source =
      p.head?.map (fun x => Sum.inl (fromT T x)) := by
    rw [List.head?_flatMap]
    cases p with
    | nil => rfl
    | cons a p => simp [List.findSome?,(partInfo17 w hp a).1,(partInfo17 w hp a).2.2.1]
  have hl : (p.flatMap (part17 w)).getLast?.map (bead17 w).target =
      p.getLast?.map (fun x => Sum.inl (toT T x)) := by
    rw [List.getLast?_flatMap,←List.head?_reverse]
    cases p.reverse with
    | nil => rfl
    | cons a p => simp [List.findSome?,(partInfo17 w hp a).2.1,(partInfo17 w hp a).2.2.2]
  have hn : p.flatMap (part17 w) ≠ [] := by
    intro hh
    rw [hh,List.head?_eq_some_head h] at h0
    contradiction
  dsimp only [view17]
  rw [edgeWalk17 _ _ _ hn,expandAdj17 _ hp,h0,hl,circuit17,
    List.head?_eq_some_head h,List.getLast?_eq_some_getLast h]
  simp

-- The two records of first visits: sorted first indices and the list
-- obtained by erasing repeated visits from left to right.
def new17 {α : Type} [DecidableEq α] : List α → List α → List α
  | [],_ => []
  | a :: l, seen => if a ∈ seen then new17 l seen else a :: new17 l (a :: seen)

theorem loop17 {α : Type} [DecidableEq α] (l seen : List α) :
    List.eraseDupsBy.loop (· == ·) l seen = seen.reverse ++ new17 l seen := by
  induction l generalizing seen with
  | nil => simp [List.eraseDupsBy.loop,new17]
  | cons a l ih =>
    have hh : (seen.any (a == ·)) = true ↔ a ∈ seen := by simp
    by_cases ha : a ∈ seen
    · simp [List.eraseDupsBy.loop,new17,ha,ih,hh.mpr ha]
    · have h : (seen.any (a == ·)) = false := by simp [← Bool.not_eq_true,hh,ha]
      simp [List.eraseDupsBy.loop,new17,ha,ih,h]

theorem newMem17 {α : Type} [DecidableEq α] (l seen : List α) (x : α) :
    x ∈ new17 l seen ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [new17]
  | cons a l ih =>
    rw [new17]
    by_cases h : x = a
    · subst a
      split <;> simp_all only [List.mem_cons,not_true_eq_false,true_or,and_true,not_false_eq_true,and_false]
    · split <;> simp [h,ih]

theorem firstOrd17 {α : Type} [DecidableEq α] (l seen : List α) :
    (new17 l seen).Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
  induction l generalizing seen with
  | nil => simp [new17]
  | cons a l ih =>
    have h (s : List α) (ha : a ∈ s) :
        (new17 l s).Pairwise (fun x y => (a::l).idxOf x < (a::l).idxOf y) := by
      refine List.Pairwise.imp_of_mem ?_ (ih s)
      intro x y hx hy hh
      have h1 : a ≠ x := fun e => (newMem17 _ _ _ |>.mp hx).2 (e ▸ ha)
      have h2 : a ≠ y := fun e => (newMem17 _ _ _ |>.mp hy).2 (e ▸ ha)
      simpa [List.idxOf_cons,h1,h2] using hh
    rw [new17]
    split
    · exact h _ (by assumption)
    · refine List.pairwise_cons.mpr ⟨?_,h _ (by simp)⟩
      intro y hy
      have hn : a ≠ y := fun e => (newMem17 _ _ _ |>.mp hy).2 (by simp [e])
      simp [hn]

theorem indexLe17 {α : Type} [DecidableEq α] (l : List α) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem_cons_succ,List.idxOf_cons]
      split
      · omega
      · exact Nat.succ_le_succ (ih i _)

def visits17 (f : Fin k → Fin n) : Prop :=
  ∃ p : Fin n → Fin k, StrictMono p ∧ ∀ j, f (p j) = j ∧ ∀ i, f i = j → p j ≤ i

theorem list17 (f : Fin k → Fin n) : (List.ofFn f).eraseDups = List.finRange n ↔ visits17 f := by
  let L := List.ofFn f
  have eq : (List.ofFn f).eraseDups = new17 L [] := by
    simp only [List.eraseDups,List.eraseDupsBy,loop17,List.reverse_nil,List.nil_append,L]
  rw [eq]
  have hidx (i : Fin k) : L.idxOf (f i) ≤ i.val := by
    simpa [L] using indexLe17 L i.val (by simp [L])
  have hv (j : Fin n) (h : j ∈ L) : L.idxOf j < k := by
    simpa [L] using List.idxOf_lt_length_iff.mpr h
  have hval (j : Fin n) (h : j ∈ L) : f ⟨L.idxOf j,hv j h⟩ = j := by
    simpa only [L,List.getElem_ofFn] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)
  constructor
  · intro he
    have hm (j : Fin n) : j ∈ L :=
      ((newMem17 _ _ _).mp (he.symm ▸ List.mem_finRange j)).1
    let p : Fin n → Fin k := fun j => ⟨_,hv j (hm j)⟩
    refine ⟨p,?_,fun j => ⟨hval j (hm j),?_⟩⟩
    · intro i j hij
      have hp := firstOrd17 L []
      rw [he] at hp
      have hij' := List.pairwise_iff_getElem.mp hp i.val j.val
        (by simp) (by simp) hij
      simpa [p,Fin.lt_def] using hij'
    · rintro i rfl
      exact hidx i
  · rintro ⟨p,hp,h⟩
    have key (j : Fin n) : L.idxOf j = (p j).val := by
      have hm : j ∈ L := List.mem_ofFn.mpr ⟨p j,(h j).1⟩
      refine le_antisymm ?_ ((h j).2 _ (hval j hm))
      simpa only [(h j).1] using hidx (p j)
    refine List.Pairwise.eq_of_mem_iff ?_ ((List.sortedLT_finRange n).pairwise) ?_
    · apply (firstOrd17 L []).imp
      intro i j hij
      rw [key,key] at hij
      exact hp.lt_iff_lt.mp hij
    · intro a
      rw [newMem17]
      have hm : a ∈ L := List.mem_ofFn.mpr ⟨p a,(h a).1⟩
      simp [hm]

-- Forget the generator names but retain every edge id, its orientation,
-- the vertex sequence and first-occurrence order.
def trace17 (a b : Fin e → Fin v) (w : FormWalk v e k) : Prop :=
  (w.1 0).val = 0 ∧
  (∀ i, (w.1 i.castSucc = if (w.2 i).2 then b (w.2 i).1 else a (w.2 i).1) ∧
    w.1 i.succ = if (w.2 i).2 then a (w.2 i).1 else b (w.2 i).1) ∧
  visits17 w.1 ∧ visits17 (fun j => (w.2 j).1) ∧
  ∀ i, (∀ j, j < i → (w.2 j).1 ≠ (w.2 i).1) → (w.2 i).2 = false

theorem first17 {w : Fin k → Fin e × Bool} :
    (∃ p : Fin e → Fin k, StrictMono p ∧
      ∀ x, w (p x) = (x,false) ∧ ∀ i, (w i).1 = x → p x ≤ i) ↔
    visits17 (fun j => (w j).1) ∧
      ∀ i, (∀ j, j < i → (w j).1 ≠ (w i).1) → (w i).2 = false := by
  constructor
  · rintro ⟨p,hp,h⟩
    have fst (x) : (w (p x)).1 = x := congrArg Prod.fst (h x).1
    refine ⟨⟨p,hp,fun x => ⟨fst x,(h x).2⟩⟩,?_⟩
    intro i hi
    have he : p (w i).1 = i := le_antisymm ((h _).2 i rfl)
      (le_of_not_gt (fun hlt => hi _ hlt (fst _)))
    exact congrArg Prod.snd (show w i = ((w i).1,false) from
      (congrArg w he.symm).trans (h _).1)
  · rintro ⟨⟨p,hp,h⟩,hs⟩
    refine ⟨p,hp,fun x => ⟨Prod.ext (h x).1 (hs _ ?_),(h x).2⟩⟩
    intro i hi he
    exact hi.not_ge ((h x).2 i (he.trans (h x).1))

abbrev Orig17 := Audit.A4292.Friedman0405020WalkReadback.Form

theorem origLegal17 (F : Orig17 s v e) (w : FormWalk v e k) :
    F.legal w ↔ trace17 F.src F.dst w := by
  unfold Audit.A4292.Friedman0405020WalkReadback.Form.legal trace17
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => first17)))


theorem dropFinal17 (hk : 0 < k) (f : Fin (k+1) → Fin v)
    (hc : f 0 = f (Fin.last k)) : visits17 f ↔ visits17 (fun i : Fin k => f i.castSucc) := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hs (x) : (p x).val < k := by
      by_contra! h1
      have he : p x = Fin.last k := Fin.ext (by simp; omega)
      have hx : f 0 = x := hc.trans (he ▸ (h x).1)
      have : (p x).val ≤ 0 := (h x).2 0 hx
      omega
    let q := fun x => (⟨(p x).val,hs x⟩ : Fin k)
    exact ⟨q,fun i j hij => hp hij,fun x => ⟨(h x).1,fun i he => (h x).2 i.castSucc he⟩⟩
  · rintro ⟨p,hp,h⟩
    refine ⟨fun x => (p x).castSucc, fun i j hij => hp hij, fun x => ⟨(h x).1,?_⟩⟩
    intro i hi
    by_cases hi' : i.val < k
    · exact (h x).2 ⟨i.val,hi'⟩ hi
    · exact Fin.le_def.mpr (by simp; omega)

abbrev Steps17 (T : Typ) (k : ℕ) := Fin k → StepT T
def code17 (T : Typ) (X : FormWalk T.nv T.ne k) : Steps17 T k :=
  fun i => flip17 (X.2 i)

theorem round17 (T : Typ) (a : Steps17 T k) :
    legalRound T (List.ofFn a) ↔
    (∃ u : Fin T.nv, u.val = 0 ∧ circuit17 T u (List.ofFn a)) ∧
    visits17 (fun i => fromT T (a i)) ∧ visits17 (fun i => (a i).1) ∧
    ∀ i, (∀ j, j < i → (a j).1 ≠ (a i).1) → (a i).2 = true := by
  unfold legalRound
  rw [List.map_ofFn,List.map_ofFn,list17,list17]
  have he :
      (∀ i : Fin (List.ofFn a).length, (∀ j : Fin (List.ofFn a).length,
        j < i → ((List.ofFn a).get j).1 ≠ ((List.ofFn a).get i).1) →
         ((List.ofFn a).get i).2 = true) ↔
      ∀ i, (∀ j, j < i → (a j).1 ≠ (a i).1) → (a i).2 = true := by
    simp only [Fin.forall_iff,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,Fin.mk_lt_mk]
  rw [he]
  exact ⟨fun ⟨⟨u,hu,hs,ht⟩,hc,h⟩ => ⟨⟨u,hu,hs,ht,hc⟩,h⟩,
    fun ⟨⟨u,hu,hs,ht,hc⟩,h⟩ => ⟨⟨u,hu,hs,ht⟩,hc,h⟩⟩

theorem ofChain17 (T : Typ) (a : Steps17 T k) :
    (List.ofFn a).IsChain (chainRel17 T) ↔
      ∀ i j : Fin k, j.val = i.val + 1 → chainRel17 T (a i) (a j) := by
  rw [isChain17]
  simp only [Fin.forall_iff,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]

theorem firstLast17 (hk : 0 < k) (T : Typ) (a : Steps17 T k) (u : Fin T.nv) :
    circuit17 T u (List.ofFn a) ↔
      fromT T (a ⟨0,hk⟩) = u ∧ toT T (a ⟨k-1,by omega⟩) = u ∧
      ∀ i j : Fin k, j.val = i.val + 1 → chainRel17 T (a i) (a j) := by
  have hn : List.ofFn a ≠ [] := by simp [hk.ne']
  rw [circuit17,List.head?_eq_some_head hn,List.getLast?_eq_some_getLast hn,
    List.head_ofFn,List.getLast_ofFn,ofChain17]
  simp

def decode17 (T : Typ) (hk : 0 < k) (a : Steps17 T k) : FormWalk T.nv T.ne k :=
  (fun x => fromT T (a (if hx : x.val < k then ⟨x.val,hx⟩ else ⟨0,hk⟩)),fun i => flip17 (a i))

theorem codeDec17 (T : Typ) (hk : 0 < k) (a : Steps17 T k) :
    code17 T (decode17 T hk a) = a := funext fun i => flipFlip17 (a i)

theorem lastDec17 (hk : 0 < k) (a : Steps17 T k) :
    (decode17 T hk a).1 0 = (decode17 T hk a).1 (Fin.last k) := by simp [decode17,hk]

theorem atDec17 (hk : 0 < k) (a : Steps17 T k) (i : Fin k) :
    (decode17 T hk a).1 i.castSucc = fromT T (a i) := by simp [decode17]

theorem finishDec17 (hk : 0 < k) (a : Steps17 T k) (u : Fin T.nv)
    (h : circuit17 T u (List.ofFn a)) (i : Fin k) :
    (decode17 T hk a).1 i.succ = toT T (a i) := by
  obtain ⟨h0,hr,hc⟩ := (firstLast17 hk T a u).mp h
  by_cases hi : i.val+1 < k
  · let j : Fin k := ⟨i.val+1,hi⟩
    rw [show i.succ = j.castSucc from rfl,atDec17]
    exact (hc i j rfl).1.symm
  · rw [show i.succ = Fin.last k from Fin.ext (by simp; omega),←lastDec17]
    have he : i = ⟨k-1,by omega⟩ := Fin.ext (by simp; omega)
    rw [he,hr]
    simpa [decode17,hk] using h0

theorem recover17 (hk : 0 < k) (ℓ : Lettering s T.ne) (X : FormWalk T.nv T.ne k)
    (hx : (compressedForm (end17 T) ℓ).legal X) (hc : X.1 0 = X.1 (Fin.last k)) :
    decode17 T hk (code17 T X) = X := by
  have ht (i : Fin k) : fromT T (code17 T X i) = X.1 i.castSucc := by
    rw [(hx.2.1 i).1]
    cases hb : (X.2 i).2 <;> simp [fromT,code17,flip17,hb,compressedForm,end17]
  apply Prod.ext
  · funext i
    by_cases h : i.val < k
    · exact (show (decode17 T hk (code17 T X)).1 i = _
        from (atDec17 hk (code17 T X) ⟨i.val,h⟩).trans (ht _))
    · have hh : i = Fin.last k := Fin.ext (by simp; omega)
      rw [hh,←lastDec17,←hc]
      exact (atDec17 hk (code17 T X) ⟨0,hk⟩).trans (ht _)
  · exact funext fun _ => flipFlip17 _

theorem decLegal17 (hk : 0 < k) (ℓ : Lettering s T.ne) (a : Steps17 T k) :
    legalRound T (List.ofFn a) ↔
    (compressedForm (end17 T) ℓ).legal (decode17 T hk a) ∧
      circuit17 T ((decode17 T hk a).1 0) (List.ofFn a) := by
  rw [round17,origLegal17,trace17,dropFinal17 hk _ (lastDec17 hk a)]
  have hz : (decode17 T hk a).1 0 = fromT T (a ⟨0,hk⟩) := atDec17 hk a ⟨0,hk⟩
  have hv : (fun i => (decode17 T hk a).1 i.castSucc) = fun i => fromT T (a i) :=
    funext (atDec17 hk a)
  rw [hv]
  constructor
  · rintro ⟨⟨u,hu,hc⟩,hv',hg,hb⟩
    have h0 := hz.trans ((firstLast17 hk _ _ _).mp hc).1
    refine ⟨⟨h0 ▸ hu,fun i => ?_,hv',hg,?_⟩,by rwa [h0]⟩
    · rw [atDec17,finishDec17 hk a _ hc]
      cases he : (a i).2 <;>
        simp [decode17,flip17,he,compressedForm,end17,fromT,toT]
    · intro i hi
      change (!(a i).2) = false
      rw [hb i hi]
      rfl
  · rintro ⟨⟨h0,_,hv',hg,hb⟩,hc⟩
    refine ⟨⟨_,h0,hc⟩,hv',hg,fun i hi => ?_⟩
    have he : (!(a i).2) = false := hb i hi
    simpa using he

theorem expanded17 (w : words17 T d) (X : FormWalk T.nv T.ne k) :
    expandedEdges (lengths w) X.2 = (List.ofFn (code17 T X)).flatMap (part17 w) := by
  have he : code17 T X = flip17 ∘ X.2 := rfl
  rw [he,←List.map_ofFn,List.flatMap_map]
  simp only [part17,flipFlip17,expandedEdges]

-- Group by the vector of edge multiplicities.  All terms in a slice have
-- compressed length M+N, regardless of the number of beads on each edge.
def tuples17 (e t M N : ℕ) : Finset (Fin e → Fin (M+N+1)) :=
  univ.filter fun a => (∀ j, 0 < (a j).val) ∧
    tupleSum (below e t) (fun j => (a j).val) = M ∧
    tupleSum (beyond e t) (fun j => (a j).val) = N

theorem size17 {t M N : ℕ} {a : Fin e → Fin (M+N+1)}
    (ha : a ∈ tuples17 e t M N) : ∑ j, (a j).val = M+N := by
  have h := (mem_filter.mp ha).2
  have h' := sum_filter_add_sum_filter_not (univ : Finset (Fin e))
    (fun j => j.val < t) (fun j => (a j).val)
  simp only [not_lt] at h'
  exact h'.symm.trans (congrArg₂ Nat.add h.2.1 h.2.2)

noncomputable def hist17 (X : FormWalk v e k) (j : Fin e) : Fin (k+1) :=
  ⟨(univ.filter fun i => (X.2 i).1 = j).card,
    Nat.lt_succ_of_le (by
      simpa using (card_filter_le (univ : Finset (Fin k)) (fun i => (X.2 i).1 = j)))⟩

theorem histEq17 (X : FormWalk v e k) (a : Fin e → Fin (k+1)) :
    hist17 X = a ↔ sameMultiplicities X (fun j => (a j).val) := by
  exact ⟨fun h j => congrArg (fun f => (f j).val) h,
    fun h => funext fun j => Fin.ext (h j)⟩

theorem histMem17 {M N : ℕ} {X : FormWalk v e (M+N)} (F : Form s v e)
    (hx : F.legal X) (hM : M=0) : hist17 X ∈ tuples17 e 0 M N := by
  have hh := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin (M+N)))
    univ (fun i => (X.2 i).1)
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_,?_,?_⟩
  · obtain ⟨p,_,hp⟩ := hx.2.2.2
    exact card_pos.mpr ⟨p j,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst (hp j).1⟩⟩
  · simp [tupleSum,below,hM]
  · simpa [tupleSum,beyond,hist17,hM] using hh

def approved17 (T : Endpoints v e) (ℓ : Lettering s e)
    (L : Tuple e) (f : ∀ i, Fin (L i) → Sig s) (S : ℕ) (Θ : TangleSet s)
    (X : FormWalk v e k) :=
  (compressedForm T ℓ).legal X ∧ X.1 0 = X.1 (Fin.last k) ∧
    let G := beadedGraph T L f
    let Y := listEdgeWalk G.toPairedGraph (.inl (X.1 0)) (expandedEdges L X.2)
    Y.isWalk G.toPairedGraph ∧ Y.isIrreducible G.toPairedGraph ∧ Y.isClosed ∧ Y.selective G S Θ

noncomputable def sliceSet17 (T : Endpoints v e) (ℓ : Lettering s e)
    (L : Tuple e) (f : ∀ i, Fin (L i) → Sig s) (S t M N : ℕ) (Θ : TangleSet s) :=
  (univ.filter (approved17 (k:=M+N) T ℓ L f S Θ)).filter fun X => hist17 X ∈ tuples17 e t M N

theorem fiber17 (T : Endpoints v e) (ℓ : Lettering s e)
    (L : Tuple e) (f : ∀ i, Fin (L i) → Sig s) (S : ℕ) (Θ : TangleSet s)
    (r : Tuple e) (hk : ∑ j, r j = k) :
    representativeCount T ℓ L f r S Θ =
      ((univ.filter (approved17 (k:=k) T ℓ L f S Θ)).filter fun X =>
        sameMultiplicities X r).card := by
  subst k
  apply congrArg Finset.card
  ext X
  simp only [mem_filter,approved17,mem_univ,true_and]
  exact ⟨fun ⟨a,b,c,h⟩ => ⟨⟨a,b,h⟩,c⟩,fun ⟨⟨a,b,h⟩,c⟩ => ⟨a,b,c,h⟩⟩

theorem sum17 (T : Endpoints v e) (ℓ : Lettering s e)
    (L : Tuple e) (f : ∀ i, Fin (L i) → Sig s) (S t M N : ℕ) (Θ : TangleSet s) :
    ∑ a ∈ tuples17 e t M N,
      representativeCount T ℓ L f (fun j => (a j).val) S Θ =
    (sliceSet17 T ℓ L f S t M N Θ).card := by
  unfold sliceSet17
  rw [←sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun a ha => ?_
  rw [fiber17 _ _ _ _ _ _ _ (size17 ha)]
  simp only [histEq17]

def has17 (T : Endpoints v e) (ℓ : Lettering s e) (B t : ℕ)
    (fixed : Fin e → List (Sig s)) :=
  ∃ L f, representative T ℓ B t fixed L f

theorem some17 {T : Endpoints v e} {ℓ : Lettering s e} {B t : ℕ}
    {fixed : Fin e → List (Sig s)} (h : has17 T ℓ B t fixed) :
    ∃ L f, representative T ℓ B t fixed L f ∧
    ∀ S M N Θ, countWithTotals T ℓ B t fixed S M N Θ =
      (sliceSet17 T ℓ L f S t M N Θ).card := by
  refine ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec,fun S M N Θ => ?_⟩
  rw [←sum17]
  refine sum_congr rfl fun a ha => ?_
  unfold has17 at h
  rw [newTypeCount,dite_eq_left h]

theorem none17 {T : Endpoints v e} {ℓ : Lettering s e} {B t : ℕ}
    {fixed : Fin e → List (Sig s)} (h : ¬ has17 T ℓ B t fixed) (S M N : ℕ) (Θ : TangleSet s) :
    countWithTotals T ℓ B t fixed S M N Θ = 0 := by
  apply sum_eq_zero
  intro a _
  unfold has17 at h
  rw [newTypeCount,dite_eq_right h]

noncomputable def filtered17 (T : Typ) (d : ℕ) (l : SizeT T) (S k : ℕ) : Finset (Steps17 T k) :=
  univ.filter fun a => legalRound T (List.ofFn a) ∧ selective T l (F17 d) S (List.ofFn a)

theorem total17 (T : Typ) (d : ℕ) (l : SizeT T) (S k : ℕ) :
    countW T l (fun _ => False) (F17 d) S 0 k = (filtered17 T d l S k).card := by
  unfold countW
  rw [Nat.zero_add]
  simp [filtered17]

theorem reduced17 (T : Typ) (d : ℕ) (l : SizeT T) (S M N : ℕ)
    (P : Fin T.ne → Prop) {F : Set SmallNet} (hF : mustBlock T d F)
    (hl : ∀ i, 0 < l i) :
    countW T l P F S M N ≤ (filtered17 T d l S (M+N)).card := by
  apply Finset.card_le_card
  intro a ha
  have h := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,h.1,?_⟩
  intro x y z hq hp hs U hu hsub
  refine h.2.1 x y z hq hp hs U (hF.2 U hu.1 hu.2 ⟨l,hl,?_⟩) hsub
  obtain ⟨r,f,hf⟩ := hsub
  exact ⟨r,f,fun i => ⟨trivial,(hf i).2⟩⟩

theorem expandCode17 (w : words17 T d) (X : FormWalk T.nv T.ne k) :
    (expandedEdges (lengths w) X.2).map (strip17 T (lengths w)) =
      (List.ofFn (code17 T X)).flatMap (stretch T (lengths w)) := by
  rw [expanded17,List.map_flatMap]
  simp only [mapPart17]

noncomputable abbrev slice17w (w : words17 T d) (ℓ : Lettering (d/2) T.ne)
    (S t M N : ℕ) (Θ : TangleSet (d/2)) :=
  sliceSet17 (end17 T) ℓ (lengths w) (lab17 w) S t M N Θ

theorem toFiltered17 {S t M N : ℕ} (hd : 4 ≤ d) (he : 2*(d/2)=d)
    (hk : 0 < M+N) (ℓ : Lettering (d/2) T.ne)
    (hp : ∀ i, 0 < lengths w i ∧ irreducibleEdgeLabel (lab17 w i))
    (hg : (bead17 w).isPermutationTangle)
    {Θ : TangleSet (d/2)} (hΘ : allSupercriticalInType (end17 T) Θ) :
    (slice17w w ℓ S t M N Θ).card ≤ (filtered17 T d (lengths w) S (M+N)).card := by
  have recover (X) (h : X ∈ slice17w w ℓ S t M N Θ) :
      decode17 T hk (code17 T X) = X :=
    recover17 hk ℓ X (mem_filter.mp (mem_filter.mp h).1).2.1
      (mem_filter.mp (mem_filter.mp h).1).2.2.1
  apply card_le_card_of_injOn (code17 T)
  · intro X h
    have hr := recover X h
    obtain ⟨hx,_,hw,hi,hc,hs⟩ := (mem_filter.mp (mem_filter.mp h).1).2
    refine mem_filter.mpr ⟨mem_univ _,(decLegal17 hk ℓ _).mpr ?_,?_⟩
    · rw [hr]
      refine ⟨hx,(expand17 w (fun i => (hp i).1) _ _ (by simp; omega)).mp ?_⟩
      rw [←expanded17]
      exact ⟨hw,hi,hc⟩
    · change safe17 _ _ _ _ ((List.ofFn (code17 T X)).flatMap (stretch T (lengths w)))
      rw [←expandCode17]
      exact fromSelect17 hd he ((locally17 w).mp (deterministic17 _ hg)) (X.1 0)
        _ hp hg hΘ hw hs
  · intro X h Y g heq
    exact (recover X h).symm.trans ((congrArg _ heq).trans (recover Y g))

theorem fromFiltered17 {S M N : ℕ} (hd : 4 ≤ d) (he : 2*(d/2)=d)
    (hM : M=0) (hk : 0 < M+N) (ℓ : Lettering (d/2) T.ne)
    (hp : ∀ i, 0 < lengths w i) :
    (filtered17 T d (lengths w) S (M+N)).card ≤
      (slice17w w ℓ S 0 M N (bans17 (d/2))).card := by
  apply card_le_card_of_injOn (decode17 T hk)
  · intro a h
    obtain ⟨ha,hs⟩ := (mem_filter.mp h).2
    obtain ⟨hx,hc⟩ := (decLegal17 hk ℓ a).mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx,lastDec17 hk a,?_⟩,
      histMem17 _ hx hM⟩
    let X := decode17 T hk a
    have heq : expandedEdges (lengths w) X.2 = (List.ofFn a).flatMap (part17 w) := by
      rw [expanded17,show code17 T X = a from codeDec17 _ _ _]
    have hj := (expand17 w hp (X.1 0) (List.ofFn a) (by simp; omega)).mpr hc
    rw [←heq] at hj
    refine ⟨hj.1,hj.2.1,hj.2.2,toSelect17 (w:=w) hd he (X.1 0)
      (expandedEdges (lengths w) X.2) ?_⟩
    rw [expandCode17,show code17 T X = a from codeDec17 _ _ _]
    exact hs
  · intro a _ b _ hab
    exact (codeDec17 T hk a).symm.trans ((congrArg (code17 T) hab).trans (codeDec17 _ _ b))

-- For the exceptional empty word the original convention allows at most
-- one tour. A legal start vertex has index zero.
theorem tiny17 (T : Endpoints v e) (ℓ : Lettering s e)
    (L : Tuple e) (f : ∀ i, Fin (L i) → Sig s) (S t : ℕ) (Θ : TangleSet s) :
    (sliceSet17 T ℓ L f S t 0 0 Θ).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have hz (X) (h : X ∈ sliceSet17 T ℓ L f S t 0 0 Θ) :
      (X.1 0).val = 0 := (mem_filter.mp (mem_filter.mp h).1).2.1.1
  refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.elim0 i)
  rw [show i = 0 by omega]
  exact Fin.ext ((hz a ha).trans (hz b hb).symm)

-- Convert a vector of dependent labellings into a vector of ordinary lists.
theorem valHEq17 {a b : ℕ} (h : a = b) {i : Fin a} {j : Fin b} (he : HEq i j) :
    i.val = j.val := by
  subst b
  rw [eq_of_heq he]

theorem byWords17 (T : Typ) (d : ℕ)
    (P : ∀ l : SizeT T, (∀ i, Fin (l i) → Sig (d/2)) → Prop)
    (h : ∀ w : words17 T d, P (lengths w) (lab17 w))
    (l : SizeT T) (f : ∀ i, Fin (l i) → Sig (d/2)) : P l f := by
  let w : words17 T d := fun i => List.ofFn (f i)
  have hl : lengths w = l := funext fun i => List.length_ofFn
  have hf : (⟨lengths w,lab17 w⟩ : Σ l : SizeT T, ∀ i, Fin (l i) → Sig (d/2)) =
      ⟨l,f⟩ := by
    apply Sigma.ext hl
    apply Function.hfunext rfl
    intro x y he
    cases eq_of_heq he
    apply Function.hfunext
    · exact congrArg Fin (show lengths w x = l x by rw [hl])
    intro i j hij
    have hv : i.val = j.val := by
      have h' : lengths w x = l x := by rw [hl]
      exact valHEq17 h' hij
    apply heq_of_eq
    have he' (u : Fin (List.ofFn (f x)).length) (v : Fin (l x)) (hh : u.val = v.val) :
        (List.ofFn (f x)).get u = f x v := by
      rw [List.get_eq_getElem,List.getElem_ofFn]
      exact congrArg (f x) (Fin.ext hh)
    exact he' i j hv
  exact (congrArg (fun s => P s.1 s.2) hf).mp (h w)

def ends17 (ℓ : Lettering (d/2) T.ne) (w : words17 T d) :=
  ∀ i, (w i).head? = some (ℓ i).1 ∧ (w i).getLast? = some (ℓ i).2

theorem pos17 {ℓ : Lettering (d/2) T.ne} (h : ends17 ℓ w) (i) : 0 < lengths w i := by
  have he := (h i).1
  exact List.length_pos_iff.mpr (by intro h0; rw [h0] at he; contradiction)

theorem getEnds17 (ℓ : Lettering (d/2) T.ne) (w : words17 T d)
    (i : Fin T.ne) (hp : 0 < lengths w i) :
    ((w i).head? = some (ℓ i).1 ∧ (w i).getLast? = some (ℓ i).2) ↔
    ((∀ j : Fin (lengths w i), j.val = 0 → lab17 w i j = (ℓ i).1) ∧
     (∀ j : Fin (lengths w i), j.val+1 = lengths w i → lab17 w i j = (ℓ i).2)) := by
  have hn : w i ≠ [] := List.length_pos_iff.mp hp
  rw [List.head?_eq_some_head hn,List.getLast?_eq_some_getLast hn]
  simp only [Option.some.injEq,List.head_eq_getElem,List.getLast_eq_getElem]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro j hj
      exact (congrArg (lab17 w i) (show j = ⟨0,hp⟩ from Fin.ext hj)).trans h1
    · intro j hj
      exact (congrArg (lab17 w i) (show j = ⟨lengths w i - 1,by omega⟩ from Fin.ext
        (by simp; omega))).trans h2
  · rintro ⟨h1,h2⟩
    exact ⟨h1 ⟨0,hp⟩ rfl,h2 ⟨lengths w i-1,by omega⟩ (Nat.sub_add_cancel hp)⟩

theorem irred17 (hw : consistent w) (i : Fin T.ne) : irreducibleEdgeLabel (lab17 w i) := by
  intro a b h he
  have hh : dart17 (w:=w) i b false = dart17 (w:=w) i a true := by
    apply (locally17 w).mpr hw
    · rw [src17,src17]
      simp [h]
    · exact he
  exact Bool.noConfusion (congrArg Prod.snd hh)

theorem data17 {ℓ : Lettering (d/2) T.ne} (h : ends17 ℓ w) (hw : consistent w)
    (i) : 0 < lengths w i ∧ compatible (ℓ i) (lab17 w i) :=
  ⟨pos17 h i,irred17 hw i,(getEnds17 ℓ w i (pos17 h i)).mp (h i)⟩

-- Zero long edges is a permitted partition. Raising B above every bead
-- length makes the representative unique without changing S or the walk.
theorem fixed17 {ℓ : Lettering (d/2) T.ne} (hd : 4 ≤ d) (he : 2*(d/2)=d)
    (ht : isType T) (hw : ends17 ℓ w) (hc : consistent w) (S : ℕ) :
    ∃ B, S < B ∧ validFixed B 0 ℓ w ∧
      ∀ k, (filtered17 T d (lengths w) S k).card ≤
        countWithTotals (end17 T) ℓ B 0 w S 0 k (bans17 (d/2)) := by
  let B := S + univ.sup (lengths w) + 1
  have hv : validFixed B 0 ℓ w := by
    intro i _
    have hi : lengths w i ≤ univ.sup (lengths w) := le_sup (mem_univ i)
    exact ⟨(data17 hw hc i).1,show lengths w i < B by unfold B; omega,(data17 hw hc i).2⟩
  have has : has17 (end17 T) ℓ B 0 w := by
    refine ⟨lengths w,lab17 w,data17 hw hc,?_,?_,isBead17 ht (pos17 hw) hc⟩
    · intro i hi
      have := (mem_filter.mp hi).2
      omega
    · intro i _
      exact List.ofFn_get _
  refine ⟨B,by unfold B; omega,hv,?_⟩
  obtain ⟨l,f,hg,h⟩ := some17 has
  have ha : ∀ (l : SizeT T) (f : ∀ i, Fin (l i) → Sig (d/2)),
      representative (end17 T) ℓ B 0 w l f →
      ∀ k, (filtered17 T d (lengths w) S k).card ≤
        (sliceSet17 (end17 T) ℓ l f S 0 0 k (bans17 (d/2))).card := by
    refine byWords17 T d _ ?_
    intro z hz k
    have heq : z = w := by
      funext i
      have hj := hz.2.2.1 i (by simp [beyond])
      exact (List.ofFn_get (z i)).symm.trans hj
    subst z
    by_cases hk : 0 < k
    · have hr := fromFiltered17 (w:=w) (S:=S) (M:=0) (N:=k) hd he rfl
        (by omega) ℓ (pos17 hw)
      exact (congrArg (fun i => (filtered17 T d (lengths w) S i).card)
        (Nat.zero_add k).symm).le.trans hr
    · have hk' : k = 0 := by omega
      subst k
      have hz : filtered17 T d (lengths w) S 0 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a h'
        obtain ⟨_,_,hh,_⟩ := (mem_filter.mp h').2.1.1
        simp at hh
      rw [hz,card_empty]
      exact Nat.zero_le _
  intro k
  rw [h]
  exact ha l f hg k

-- The unrestricted estimate for positive compressed lengths, with the
-- smallest necessary bans, is a common intermediary in the two directions.
def uniform17 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → 2*(d/2)=d → ∀ T : Typ, isType T →
    ∀ ℓ : Lettering (d/2) T.ne, ∃ (C a : ℝ) (r : ℕ),
      1 ≤ C ∧ 1 ≤ a ∧ a < Real.sqrt ((d:ℝ)-1) ∧ 0 < r ∧
      ∀ S, r ≤ S → ∀ w : words17 T d, ends17 ℓ w → consistent w →
      ∀ k : ℕ, ((filtered17 T d (lengths w) S k).card : ℝ) ≤ C*a^k

theorem normalize17 {C a : ℝ} (f : ℕ → ℕ)
    (h : ∀ k, (f k : ℝ) ≤ C * a^k) (k : ℕ) :
    (f k : ℝ) ≤ max 1 C * (max 1 a)^k := by
  have hc : 0 ≤ C := by simpa using (Nat.cast_nonneg (α:=ℝ) (f 0)).trans (h 0)
  rcases hc.eq_or_lt with hc|hc
  · apply (h k).trans
    rw [←hc,zero_mul]
    positivity
  · have ha : 0 ≤ a := nonneg_of_mul_nonneg_right
      (by simpa using (Nat.cast_nonneg (α:=ℝ) (f 1)).trans (h 1)) hc
    exact (h k).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ ha
      (le_max_right _ _) k) (by positivity) (by positivity))

theorem room17 (hd : 4 ≤ d) {ε : ℝ} (he : 0 < ε) :
    max 1 (Real.sqrt ((d:ℝ)-1)-ε) < Real.sqrt ((d:ℝ)-1) := by
  have h : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hr := Real.sq_sqrt (show 0 ≤ (d:ℝ)-1 by linarith)
  have hn := Real.sqrt_nonneg ((d:ℝ)-1)
  exact max_lt (by nlinarith) (by linarith)

theorem originalBound17 (h : Audit.A4292.claim_49) : uniform17 := by
  intro d hd he T ht ℓ
  obtain ⟨C,ε,_,hε,r,hr⟩ := h (d/2) T.nv T.ne 0 (by omega) (by omega) (end17 T)
    ((type17 T).mpr ht) ℓ
  refine ⟨max 1 C,max 1 (Real.sqrt ((d:ℝ)-1)-ε),max 1 r,le_max_left _ _,
    le_max_left _ _,room17 hd hε,by omega,?_⟩
  intro S hs w hw hc k
  obtain ⟨B,hB,hv,hcount⟩ := fixed17 hd he ht hw hc S
  have hh := hr S (by omega) (by omega) (bans17 _) (ban17 T _).1 (ban17 T _).2 B w hB hv
  apply normalize17 (fun j => (filtered17 T d (lengths w) S j).card) _ k
  intro j
  have hj := (hh 0 j).1
  rw [he,mul_zero,zero_add] at hj
  exact (Nat.cast_le.mpr (hcount j)).trans hj

theorem secondaryBound17 (h : Audit.A4292s49.claim_1) : uniform17 := by
  intro d hd he T ht ℓ
  let f := fun i => (ℓ i).1
  let g := fun i => (ℓ i).2
  obtain ⟨C,ε,r,hε,hr,H⟩ := h d hd ⟨d/2,by omega⟩ T ht (fun _ => False) f g
  refine ⟨max 1 C,max 1 (Real.sqrt ((d:ℝ)-1)-ε),r,le_max_left _ _,
    le_max_left _ _,room17 hd hε,hr,?_⟩
  intro S hs w hw hc k
  obtain ⟨B,hB,hv,_⟩ := fixed17 hd he ht hw hc S
  let U : DataB T d := ⟨f,g,fun i => some (w i)⟩
  have hu : newType T d B U := by
    intro i z hz
    have h' := hv i (by simp [beyond])
    have : w i = z := Option.some.inj hz
    subst z
    exact ⟨h'.1,h'.2.1,hw i⟩
  have hh := H S hs (F17 d) (block17 T d) B hB U hu rfl rfl
    (by simp [U]) w (fun i => ⟨(hw i).1,(hw i).2,rfl⟩) hc
  apply normalize17 (fun j => (filtered17 T d (lengths w) S j).card) _ k
  intro j
  simpa only [total17,mul_zero,zero_add] using (hh 0 j).1

theorem adjust17 {C a : ℝ} {r S B M N : ℕ} (hc : 1 ≤ C) (ha : 1 ≤ a)
    (hs : r ≤ S) (hb : S < B) (u : ℝ) (h : u ≤ C*a^(M+N)) :
    u ≤ C*a^((r+1)*M+N) ∧ C*a^((r+1)*M+N) ≤ C*a^(B*M+N) := by
  have hc0 : 0 ≤ C := by linarith
  refine ⟨h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha ?_) hc0),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha ?_) hc0⟩
  · rw [Nat.add_mul,one_mul]
    omega
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right M (by omega)) N

theorem boundSecondary17 (h : uniform17) : Audit.A4292s49.claim_1 := by
  intro d hd he T ht P f g
  let ℓ : Lettering (d/2) T.ne := fun i => (f i,g i)
  have hev : 2 * (d/2) = d := by obtain ⟨k,hk⟩ := he; omega
  obtain ⟨C,a,r,hC,ha,hr,hp,H⟩ := h d hd hev T ht ℓ
  refine ⟨C,Real.sqrt ((d:ℝ)-1)-a,r,by linarith,hp,?_⟩
  intro S hS F hF B hB U _ hf hg _ w hw hc M N
  dsimp only
  rw [sub_sub_cancel]
  have hend : ends17 ℓ w := by
    intro i
    have hi := hw i
    rw [hf,hg] at hi
    exact ⟨hi.1,hi.2.1⟩
  apply adjust17 hC ha hS hB
  exact (Nat.cast_le.mpr (reduced17 T d _ _ _ _ P hF (pos17 hend))).trans (H S hS w hend hc _)

theorem readBound17 (h : uniform17) (hd : 4 ≤ d) (he : 2*(d/2)=d)
    (T : Typ) (ht : isType T) (ℓ : Lettering (d/2) T.ne) (t : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∃ r : ℕ, countEstimate (end17 T) ℓ t r C ε := by
  obtain ⟨C,a,r,hC,ha,hr,_,H⟩ := h d hd he T ht ℓ
  refine ⟨C,Real.sqrt ((d:ℝ)-1)-a,by linarith,by linarith,r,?_⟩
  intro S _ hS Θ _ hΘ B u hB _ M N
  dsimp only
  rw [he,sub_sub_cancel]
  apply adjust17 hC ha hS hB
  by_cases hex : has17 (end17 T) ℓ B t u
  · obtain ⟨l,f,hg,hcnt⟩ := some17 hex
    rw [hcnt]
    clear hcnt
    revert hg
    revert f l
    refine byWords17 T d _ ?_
    intro w hw
    by_cases hk : 0 < M+N
    · have hends : ends17 ℓ w := fun i =>
        (getEnds17 ℓ w i (hw.1 i).1).mpr (hw.1 i).2.2
      have hg : (bead17 w).isPermutationTangle := hw.2.2.2
      have hc := (locally17 w).mp (deterministic17 _ hg)
      have hl := toFiltered17 (S:=S) (t:=t) (w:=w) hd he hk ℓ
        (fun i => ⟨(hw.1 i).1,(hw.1 i).2.1⟩) hg hΘ
      exact (Nat.cast_le.mpr hl).trans (H S hS w hends hc _)
    · have hm : M = 0 := by omega
      have hn : N = 0 := by omega
      subst M N
      rw [show a^(0+0:ℕ) = 1 from pow_zero a,mul_one]
      exact le_trans (by exact_mod_cast tiny17 (end17 T) ℓ (lengths w) (lab17 w) S t Θ) hC
  · rw [none17 hex,Nat.cast_zero]
    have : 0 ≤ C := by linarith
    have : 0 ≤ a := by linarith
    positivity

theorem boundOriginal17 (h : uniform17) : Audit.A4292.claim_49 := by
  intro s v b t hs _
  have ho : ∀ (T : Endpoints v b),
      Audit.A4292.Friedman0405020FiniteTypesReadback.isType T →
      ∀ ℓ : Lettering (2*s/2) b, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∃ r : ℕ, countEstimate T ℓ t r C ε := by
    intro T ht ℓ
    exact readBound17 h (d:=2*s) (by omega) (by omega) (typ17 T)
      ((type17 _).mp ht) ℓ t
  rw [show 2*s/2 = s by omega] at ho
  exact ho

theorem solution : Audit.A4292.claim_49 ↔ Audit.A4292s49.claim_1 :=
  ⟨fun h => boundSecondary17 (originalBound17 h),
    fun h => boundOriginal17 (secondaryBound17 h)⟩

end Sub.S5852
