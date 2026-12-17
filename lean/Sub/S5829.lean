import Audit.A4292
import Audit.A4292s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5829

open Audit.A4292s51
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



-- An injective map of states preserving allowed transitions induces
-- an injection on the actual lists counted at every length.
def turnMap17 {G : Net V E} {H : Net W F} (i : E ↪ F)
    (h : ∀ a b, nextArc G a b → nextArc H (i a) (i b)) : T17 G → T17 H :=
  fun z => ⟨(i z.val.1,i z.val.2), h _ _ z.property⟩

theorem runMap17 {G : Net V E} {H : Net W F} (i : E ↪ F)
    (h : ∀ a b, nextArc G a b → nextArc H (i a) (i b))
    (a b : E) (p : List (T17 G)) (hp : runs (turns G) a b p) :
    runs (turns H) (i a) (i b) (p.map (turnMap17 i h)) := by
  induction p generalizing a with
  | nil =>
    rw [runs] at hp
    exact congrArg i hp
  | cons t p ih =>
    rw [runs] at hp
    rw [List.map_cons,runs]
    exact ⟨congrArg i hp.1,ih _ hp.2⟩

theorem mono17 {G : Net V E} {H : Net W F} (i : E ↪ F)
    (h : ∀ a b, nextArc G a b → nextArc H (i a) (i b)) : irr G ≤ irr H := by
  apply upper17
  intro a k hk
  let f : Path17 G a a k → Path17 H (i a) (i a) k :=
    fun p => ⟨p.val.map (turnMap17 i h), runMap17 i h a a p.val p.property.1,
      by rw [len17,List.length_map,← len17,p.property.2]⟩
  have he : Function.Injective (turnMap17 i h) := by
    intro x y hxy
    exact Subtype.ext (Prod.ext (i.injective (congrArg (fun u : T17 H => u.val.1) hxy))
      (i.injective (congrArg (fun u : T17 H => u.val.2) hxy)))
  have hf : Function.Injective f := fun _ _ heq =>
    Subtype.ext (List.map_injective_iff.mpr he (congrArg Subtype.val heq))
  refine le_trans ?_ (diag17 H (i a) k hk)
  simp only [C17,walkCount,ENNReal.tsum_one]
  exact ENat.toENNReal_mono (ENat.card_le_card_of_injective hf)

theorem iso17 {G : Net V E} {H : Net W F} (i : E ≃ F)
    (h : ∀ a b, nextArc G a b ↔ nextArc H (i a) (i b)) : irr G = irr H := by
  refine le_antisymm (mono17 i.toEmbedding (fun a b => (h a b).mp)) ?_
  refine mono17 i.symm.toEmbedding (fun a b hab => (h _ _).mpr ?_)
  simpa using hab

-- Only equality of the merged endpoints matters to future transitions.
def Merge17 (u v x y : V) := x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem merge17 (u v x y : V) :
    (if x = v then u else x) = (if y = v then u else y) ↔ Merge17 u v x y := by
  unfold Merge17
  split <;> split <;> grind

theorem shrinkStep17 (G : Net V E) (u v : V) (e : E) (a b : Kept G e) :
    nextArc (shrink G u v e) a b ↔
      Merge17 u v (head G a.val) (G.tail b.val) ∧ G.rev a.val ≠ b.val := by
  unfold nextArc head
  simp only [shrink,merge17,Ne]
  exact and_congr_right (fun _ => not_congr Subtype.ext_iff)

theorem fold17 {G : PairedGraph V E} {H : PairedGraph W F} {u v : V} {e : E}
    (h : G.foldDeletion H u v e) :
    irr (shrink (asNet17 G) u v e) = irr (asNet17 H) := by
  obtain ⟨q,i,_,hq,hs,hr⟩ := h
  apply iso17 i
  intro a b
  refine (shrinkStep17 (asNet17 G) u v e a b).trans ?_
  let z : {j : E // j ≠ e ∧ j ≠ G.opposite e} := (shrink (asNet17 G) u v e).rev a
  have hrr : H.opposite (i a) = i z := hr a z rfl
  change (Merge17 u v (G.target a.val) (G.source b.val) ∧ G.opposite a.val ≠ b.val) ↔
    H.source (H.opposite (i a)) = H.source (i b) ∧ H.opposite (i a) ≠ i b
  rw [hrr,hs,hs,hq,Ne,Ne,i.injective.eq_iff,Subtype.ext_iff]
  rfl

noncomputable def compress17 (G : Net V E) (u v : V) (e : E) (h : u ≠ v) :
    Net {i : V // i ≠ v} (Kept G e) where
  tail a := ⟨(shrink G u v e).tail a,by simp [shrink]; split <;> assumption⟩
  rev := (shrink G u v e).rev
  back := (shrink G u v e).back

theorem compressed17 (G : PairedGraph V E) (u v : V) (e : E) (h : u ≠ v) :
    G.foldDeletion (asPaired17 (compress17 (asNet17 G) u v e h)) u v e := by
  let q : V → {x : V // x ≠ v} := fun x => ⟨if x = v then u else x,by split <;> assumption⟩
  refine ⟨q,Equiv.refl _,?_,?_,fun _ => rfl,?_⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,Subtype.ext (ite_eq_right hx)⟩
  · intro x y
    rw [Subtype.ext_iff]
    exact merge17 _ _ _ _
  · intro a b he
    exact Subtype.ext he.symm

theorem restriction17 {G : Net V E} {H : Net W F} (p : V ↪ W) (i : E ↪ F)
    (hs : ∀ a, H.tail (i a) = p (G.tail a)) (hr : ∀ a, H.rev (i a) = i (G.rev a))
    (u v : V) (e : E) :
    irr (shrink G u v e) ≤ irr (shrink H (p u) (p v) (i e)) := by
  let j : Kept G e ↪ Kept H (i e) :=
    ⟨fun a => ⟨i a.val,fun h => a.property.1 (i.injective h),by rw [hr]; exact fun h => a.property.2 (i.injective h)⟩,
      fun _ _ h => Subtype.ext (i.injective (congrArg Subtype.val h))⟩
  refine mono17 j ?_
  intro a b
  rw [shrinkStep17,shrinkStep17]
  change _ → Merge17 (p u) (p v) (head H (i a.val)) (H.tail (i b.val)) ∧ H.rev (i a.val) ≠ i b.val
  simp only [head,hr,hs,Merge17,p.injective.eq_iff,Ne,i.injective.eq_iff,imp_self]

def faithful17 {G : Net V E} {H : Net W F} (i : E ↪ F) :=
  ∀ a b, nextArc G a b ↔ nextArc H (i a) (i b)

theorem liftRun17 {G : Net V E} {H : Net W F} (i : E ↪ F)
    (h : faithful17 (G:=G) (H:=H) i)
    (a b : E) (p : List (T17 H)) (hp : runs (turns H) (i a) (i b) p)
    (hi : ∀ u ∈ p, ∃ c, i c = u.val.2) :
    ∃ l : List (T17 G), runs (turns G) a b l ∧
      l.map (turnMap17 i (fun a b => (h a b).mp)) = p := by
  induction p generalizing a with
  | nil =>
    rw [runs] at hp
    exact ⟨[],by rw [runs]; exact i.injective hp,rfl⟩
  | cons t p ih =>
    obtain ⟨c,hc⟩ := hi t List.mem_cons_self
    rw [runs] at hp
    have ht : i a = t.val.1 := hp.1
    have hh : nextArc G a c := (h a c).mpr (by rw [ht,hc]; exact t.property)
    have hu : runs (turns H) (i c) (i b) p := by rw [hc]; exact hp.2
    obtain ⟨l,hl,he⟩ := ih c hu (fun u h => hi u (List.mem_cons_of_mem _ h))
    refine ⟨⟨(a,c),hh⟩ :: l,?_,?_⟩
    · rw [runs]
      exact ⟨rfl,hl⟩
    · rw [List.map_cons,he]
      exact congrArg (fun x => x :: p) (Subtype.ext (Prod.ext ht hc))

theorem finiteCount17 {G : Net V E} {H : Net W F} (i : E ↪ F)
    (h : faithful17 (G:=G) (H:=H) i) (a : E) (b : F) (hab : i a = b)
    (P : Finset (Path17 H b b k))
    (hc : ∀ p ∈ P, ∀ u ∈ p.val, ∃ c, i c = u.val.2) :
    (P.card : ℝ≥0∞) ≤ C17 G a a k := by
  subst b
  have hx (p : P) : ∃ q : Path17 G a a k,
      q.val.map (turnMap17 i (fun a b => (h a b).mp)) = p.val.val := by
    obtain ⟨l,hl,he⟩ := liftRun17 i h a a p.val.val p.val.property.1 (hc p.val p.property)
    refine ⟨⟨l,hl,?_⟩,he⟩
    rw [len17,← List.length_map (f:=turnMap17 i (fun a b => (h a b).mp)),he,
      ← len17,p.val.property.2]
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    rw [← hf x,← hf y,he]
  have hz := ENat.toENNReal_mono (ENat.card_le_card_of_injective hinj)
  rw [ENat.card_eq_coe_fintype_card,Fintype.card_coe] at hz
  simpa only [C17,walkCount,ENNReal.tsum_one,ENat.toENNReal_coe] using hz

-- It is enough to prove an upper bound on every finite subgraph
-- containing a fixed finite list of arcs (the ones to be folded).
theorem exhaust17 (G : Net V E) (L : Finset E) (r : ℝ≥0∞)
    (h : ∀ (W F : Type) [Fintype W] [Fintype F] (H : Net W F) (p : W ↪ V) (i : F ↪ E),
      (∀ a, G.tail (i a) = p (H.tail a)) → (∀ a, G.rev (i a) = i (H.rev a)) →
      (∀ a ∈ L, ∃ b, i b = a) → irr H ≤ r) : irr G ≤ r := by
  refine upper17 G r ?_
  intro a k hk
  unfold C17 walkCount
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro P
  let A : Finset E := insert a (L ∪ P.biUnion (fun z => z.val.toFinset.image (fun u => u.val.2)))
  let B := A ∪ A.image G.rev
  let D := B.image G.tail
  have hba : A ⊆ B := subset_union_left
  have hrev (x : E) (hx : x ∈ B) : G.rev x ∈ B := by
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_right _ (mem_image_of_mem _ hx)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [G.back]
      exact hba hy
  let H : Net D B := ⟨fun x => ⟨G.tail x.val,mem_image_of_mem _ x.property⟩,
    fun x => ⟨G.rev x.val,hrev x.val x.property⟩,fun x => Subtype.ext (G.back _)⟩
  let i : B ↪ E := Function.Embedding.subtype _
  let p : D ↪ V := Function.Embedding.subtype _
  have hi : faithful17 (G:=H) (H:=G) i := by
    intro x y
    exact and_congr Subtype.ext_iff (not_congr Subtype.ext_iff)
  let b : B := ⟨a,hba (mem_insert_self _ _)⟩
  have hu := h _ _ H p i (fun _ => rfl) (fun _ => rfl)
    (fun x hx => ⟨⟨x,hba (mem_insert_of_mem (mem_union_left _ hx))⟩,rfl⟩)
  rw [sum_const,nsmul_eq_mul,mul_one]
  refine le_trans (finiteCount17 i hi b a rfl P ?_)
    ((diag17 H b k hk).trans (pow_le_pow_left' hu k))
  intro z hz u hzu
  exact ⟨⟨u.val.2,hba (mem_insert_of_mem (mem_union_right _
    (mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨u,List.mem_toFinset.mpr hzu,rfl⟩⟩)))⟩,rfl⟩
theorem flipDrop17 (G : Net V E) (u v : V) (e : E) :
    irr (shrink G u v e) = irr (shrink G u v (G.rev e)) := by
  let i : Kept G e ≃ Kept G (G.rev e) := Equiv.subtypeEquivRight (fun a => by rw [G.back]; exact and_comm)
  refine iso17 i ?_
  intro a b
  rw [shrinkStep17,shrinkStep17]
  rfl

theorem finiteStep17 (h : Audit.A4292.claim_51) [Fintype V] [Fintype E]
    (G : Net V E) (u v w : V) (e f z : E) (huv : u ≠ v)
    (hn : ¬ ∃ a, G.tail a = u ∧ head G a = v)
    (he : G.tail e = w) (he' : head G e = u) (hf : G.tail f = w) (hf' : head G f = v)
    (hz : z = e ∨ z = f) : irr G ≤ irr (shrink G u v z) := by
  have huw : u ≠ w := fun hu => hn ⟨f,hf.trans hu.symm,hf'⟩
  have hvw : v ≠ w := by
    intro hv
    refine hn ⟨G.rev e,he',?_⟩
    rw [head,G.back,he,hv]
  let H := asPaired17 (compress17 G u v z huv)
  have hF : (asPaired17 G).foldDeletion H u v z := compressed17 (asPaired17 G) u v z huv
  let : Fintype (Kept G z) := by unfold Kept; infer_instance
  have hd : z = e ∨ z = G.rev e ∨ z = f ∨ z = G.rev f := by tauto
  have hc := (twoSpectra17 (asPaired17 G) H).mp
    (h _ _ _ _ _ _ u v w e f z huv huw hvw hn he he' hf hf' hd hF)
  exact hc.trans (fold17 hF).ge

theorem allStep17 (h : Audit.A4292.claim_51) (G : Net V E) (u v w : V) (e f z : E)
    (huv : u ≠ v) (hn : ¬ ∃ a, G.tail a = u ∧ head G a = v)
    (he : G.tail e = w) (he' : head G e = u) (hf : G.tail f = w) (hf' : head G f = v)
    (hz : z = e ∨ z = f) : irr G ≤ irr (shrink G u v z) := by
  refine exhaust17 G {e,f} _ ?_
  intro W F _ _ H p i hs hr hx
  obtain ⟨a,ha⟩ := hx e (by simp)
  obtain ⟨b,hb⟩ := hx f (by simp)
  have ht (x) : head G (i x) = p (head H x) := by rw [head,hr,hs]; rfl
  have hu : p (head H a) = u := (ht a).symm.trans ((congrArg _ ha).trans he')
  have hv : p (head H b) = v := (ht b).symm.trans ((congrArg _ hb).trans hf')
  have hw : H.tail b = H.tail a := by
    apply p.injective
    rw [← hs,← hs,ha,hb,hf,he]
  have hne : head H a ≠ head H b := by
    intro heq
    exact huv (hu.symm.trans ((congrArg p heq).trans hv))
  have hna : ¬ ∃ c, H.tail c = head H a ∧ head H c = head H b := by
    rintro ⟨c,hx,hy⟩
    exact hn ⟨i c,by rw [hs,hx,hu],by rw [ht,hy,hv]⟩
  have hs' (x : F) (hxe : x = a ∨ x = b) : irr H ≤ irr (shrink G u v (i x)) := by
    have hl := finiteStep17 h H (head H a) (head H b) (H.tail a) a b x hne hna
      rfl rfl hw rfl hxe
    have hh := restriction17 p i hs hr (head H a) (head H b) x
    rw [hu,hv] at hh
    exact hl.trans hh
  rcases hz with hz | hz
  · rw [hz,← ha]
    exact hs' a (Or.inl rfl)
  · rw [hz,← hb]
    exact hs' b (Or.inr rfl)

theorem solution : Audit.A4292.claim_51 ↔ Audit.A4292s51.claim_1 := by
  constructor
  · rintro h V E G u v w huv hn ⟨e,he,he'⟩ ⟨f,hf,hf'⟩ z hz (hzu|hzv)
    · exact allStep17 h G u v w z f z huv hn hz hzu hf hf' (Or.inl rfl)
    · exact allStep17 h G u v w e z z huv hn he he' hz hzv (Or.inr rfl)
  · intro h V E W F _ _ _ _ G H u v w e f z huv _ _ hn he he' hf hf' hz hF
    have hs := h V E (asNet17 G) u v w huv hn ⟨e,he,he'⟩ ⟨f,hf,hf'⟩
    have h1 := hs e he (Or.inl he')
    have h2 := hs f hf (Or.inr hf')
    apply (twoSpectra17 G H).mpr
    refine le_trans ?_ (fold17 hF).le
    rcases hz with rfl|rfl|rfl|rfl
    · exact h1
    · exact h1.trans (flipDrop17 _ _ _ _).le
    · exact h2
    · exact h2.trans (flipDrop17 _ _ _ _).le

end Sub.S5829
