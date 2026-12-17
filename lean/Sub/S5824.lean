import Audit.A4292
import Audit.A4292s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5824

open Audit.A4292s52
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

theorem twoSpectra17 [Fintype E] [Fintype F] (G : PairedGraph V E) (H : PairedGraph W F) :
    G.irredRadius ≤ H.irredRadius ↔ irr (asNet17 G) ≤ irr (asNet17 H) := by
  rw [spectrum17,spectrum17,ENNReal.ofReal_le_ofReal_iff (radiusNonneg17 H)]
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

theorem orderIso17 (G : PairedGraph V E) : G.order = orderG (asNet17 G) := by
  let f := fun e : E => ({e,G.opposite e} : Set E)
  let u : Quotient G.edgePairSetoid → Set.range f :=
    Quotient.lift (fun e => ⟨f e,e,rfl⟩) (by
      intro a b h
      change b = a ∨ b = G.opposite a at h
      rcases h with rfl|rfl
      · rfl
      · apply Subtype.ext
        change f a = f (G.opposite a)
        ext x
        simp only [f,Set.mem_insert_iff,Set.mem_singleton_iff,G.opposite_involutive a]
        exact or_comm)
  have hu : Function.Bijective u := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          intro he
          have hh : f a = f b := congrArg Subtype.val he
          have hb : b ∈ f a := hh.symm ▸ (show b ∈ f b from Set.mem_insert _ _)
          exact Quotient.sound (show b = a ∨ b = G.opposite a by simpa only
            [f,Set.mem_insert_iff,Set.mem_singleton_iff] using hb)
    · rintro ⟨z,a,rfl⟩
      exact ⟨Quotient.mk G.edgePairSetoid a,rfl⟩
  exact congrArg (fun n : ℕ => (n:ℤ)-Nat.card V) (Nat.card_congr (Equiv.ofBijective u hu))

variable {s n : ℕ}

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

theorem realize17 (d : ℕ) (G : PairedGraph V E) (h : G.connected) :
    realizable .permutations d G ↔ embeds d (asNet17 G) := by
  constructor
  · rintro ⟨n,p,_,ι,g,hv,he⟩
    let ρ := g.trans (relabel17 p).toEmbedding
    have hs (a) : (ρ a).1 = ι (G.source a) := (hv a).symm
    have ht (a) : ρ (G.opposite a) =
        (jump17 p (ρ a),(ρ a).2.1,!(ρ a).2.2) := by
      change relabel17 p (g (G.opposite a)) = _
      rw [he,other17]
      rfl
    refine ⟨n,p,ι,ρ,fun a => ⟨hs a,?_⟩⟩
    have hj : jump17 p (ρ a) = ι (G.target a) :=
      (congrArg Prod.fst (ht a)).symm.trans (hs _)
    exact ⟨(ht a).trans (by rw [hj]; rfl),hj⟩
  · rintro ⟨n,p,ι,ρ,hρ⟩
    let g := ρ.trans (relabel17 p).symm.toEmbedding
    have he (a) : relabel17 p (g a) = ρ a := (relabel17 p).apply_symm_apply _
    obtain ⟨r,_⟩ := h
    refine ⟨n,p,(ι r).pos,ι,g,?_,?_⟩
    · intro a
      exact ((hρ a).1.symm.trans (congrArg Prod.fst (he a).symm))
    · intro a
      apply (relabel17 p).injective
      rw [other17,he,he]
      have hj : jump17 p (ρ a) = ι (G.target a) := (hρ a).2.2
      rw [hj]
      exact (hρ a).2.1

theorem orders17 (d : ℕ) : supercriticalOrders .permutations d = criticalOrders d := by
  ext z
  constructor
  · rintro ⟨v,b,G,hg,hr,hs,ho⟩
    refine ⟨v,b,asNet17 G,(connected17 G).mp hg,(realize17 d G hg).mp hr,?_,
      (orderIso17 G).symm.trans ho⟩
    rw [spectrum17]
    exact ENNReal.ofReal_le_ofReal hs
  · rintro ⟨v,b,G,hg,hr,hs,ho⟩
    let H := asPaired17 G
    have hH : H.connected := (connected17 H).mpr hg
    refine ⟨v,b,H,hH,(realize17 d H hH).mpr hr,?_,(orderIso17 H).trans ho⟩
    change _ ≤ irr (asNet17 H) at hs
    rw [spectrum17,ENNReal.ofReal_le_ofReal_iff (radiusNonneg17 H)] at hs
    exact hs

theorem solution : Audit.A4292.claim_52 ↔ Audit.A4292s52.claim_1 := by
  simp only [Audit.A4292.claim_52,Audit.A4292s52.claim_1,orders17]

end Sub.S5824
