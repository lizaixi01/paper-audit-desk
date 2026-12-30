import Audit.A10806
import Audit.A10806s1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11134

open MeasureTheory Finset ProbabilityTheory Filter Matrix Audit.A10806 Audit.A10806s1
open scoped NNReal Topology Classical RealInnerProductSpace

variable {n p : ℕ}
theorem passing (w : Coord p) (q t : ℝ) :
    t ∈ knockPassing q w ↔ t ∈ candidates w q := by
  simp only [knockPassing,candidates,mem_filter,mem_image,mem_univ,true_and,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j,h⟩,pos,c⟩
    exact ⟨⟨j,h.symm⟩,pos.ne',c⟩
  · rintro ⟨⟨j,rfl⟩,h,c⟩
    exact ⟨⟨j,rfl⟩,lt_of_le_of_ne (abs_nonneg _) h.symm,c⟩

theorem sameThreshold (w : Coord p) (q : ℝ) : knockSelect q w = discoveries w q := by
  unfold knockSelect
  split
  next h =>
    have least : IsLeast (candidates w q) ((knockPassing q w).min' h) :=
      ⟨(passing w q _).mp (min'_mem _ _),fun v hv => min'_le _ _ ((passing w q v).mpr hv)⟩
    ext j
    simp only [knockPos,discoveries,mem_filter,mem_univ,true_and]
    constructor
    · intro b
      exact ⟨_,least,b⟩
    · rintro ⟨v,hv,t⟩
      exact (least.2 hv.1).trans t
  next h =>
    ext j
    simp only [discoveries,mem_filter,mem_univ,true_and,notMem_empty,false_iff]
    rintro ⟨t,ht,_⟩
    exact h ⟨t,(passing w q t).mpr ht.1⟩

theorem sameFraction (w b : Coord p) (q : ℝ) :
    knockFDP (univ.filter fun j => b j = 0) q w = falseFraction b w q := by
  have card : (univ.filter (fun j => b j = 0)).filter (fun i => i ∈ knockSelect q w) =
      (discoveries w q).filter (fun j => b j = 0) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,sameThreshold,and_comm]
  unfold knockFDP knockDen
  rw [card,sameThreshold]
  rfl


theorem sel_iff (w : Coord p) (q : ℝ) (j : Fin p) :
    j ∈ discoveries w q ↔ ∃ i, 0 < |w i| ∧ knockRatio w |w i| ≤ q ∧ |w i| ≤ w j := by
  rw [← sameThreshold]
  unfold knockSelect
  constructor
  · split
    next h =>
      intro hj
      have hm := min'_mem (knockPassing q w) h
      obtain ⟨⟨i,hi⟩,a,b⟩ := (passing w q _).mp hm
      refine ⟨i,?_⟩
      rw [← hi]
      exact ⟨lt_of_le_of_ne (by rw [hi]; exact abs_nonneg _) a.symm,b,(mem_filter.mp hj).2⟩
    next => simp
  · rintro ⟨i,a,b,c⟩
    have hi : |w i| ∈ knockPassing q w :=
      mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,a,b⟩
    have h : (knockPassing q w).Nonempty := ⟨_,hi⟩
    rw [dite_eq_left h]
    exact mem_filter.mpr ⟨mem_univ _,(min'_le _ _ hi).trans c⟩

theorem countMeas {α : Type} [MeasurableSpace α] (P : α → Fin p → Prop)
    [∀ w, DecidablePred (P w)] (h : ∀ j, MeasurableSet {w | P w j}) :
    Measurable (fun w => ((univ.filter (P w)).card : ℝ)) := by
  simp_rw [← sum_boole]
  exact Finset.measurable_fun_sum _ (fun j _ => Measurable.ite (h j) measurable_const measurable_const)

theorem selMeas (q : ℝ) (j : Fin p) : MeasurableSet {w : Coord p | j ∈ discoveries w q} := by
  simp_rw [sel_iff]
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have r (k : Fin p) : Measurable (fun w : Coord p => w k) := measurable_pi_apply k
  have a : Measurable (fun w : Coord p => |w i|) := (continuous_apply i).abs.measurable
  have b : Measurable (fun w : Coord p => knockRatio w |w i|) := by
    have nl := countMeas (fun (w : Coord p) k => w k ≤ -|w i|) (fun k =>
        measurableSet_le (r k) a.neg)
    have pl := countMeas (fun (w : Coord p) k => |w i| ≤ w k) (fun k =>
        measurableSet_le a (r k))
    exact (measurable_const.add nl).div (pl.max measurable_const)
  have z (c : ℝ) : Measurable (fun _ : Coord p => c) := measurable_const
  exact (measurableSet_lt (z 0) a).inter
    ((measurableSet_le b (z q)).inter (measurableSet_le a (r j)))

theorem fracMeas (b : Coord p) (q : ℝ) :
    Measurable (fun w : Coord p => falseFraction b w q) := by
  have re (w : Coord p) :
      (discoveries w q).filter (fun i => b i = 0) =
      univ.filter (fun i => i ∈ discoveries w q ∧ b i = 0) := by ext; simp
  have de (w : Coord p) : discoveries w q = univ.filter (fun i => i ∈ discoveries w q) := by
    ext; simp
  unfold falseFraction
  dsimp only
  apply Measurable.div
  · simp_rw [re]
    apply countMeas
    intro i
    by_cases h : b i = 0
    · simpa only [h,and_true] using selMeas (p := p) q i
    · simp [h]
  · have M := countMeas (fun w : Coord p => fun i => i ∈ discoveries w q) (selMeas q)
    have M' : Measurable (fun w : Coord p => ((discoveries w q).card : ℝ)) := by
      simpa only [← de] using M
    exact M'.max (show Measurable (fun _ : Coord p => (1 : ℝ)) from measurable_const)

theorem fracBounds (b w : Coord p) (q : ℝ) :
    0 ≤ falseFraction b w q ∧ falseFraction b w q ≤ 1 := by
  unfold falseFraction
  dsimp only
  have h := card_filter_le (discoveries w q) (fun i => b i = 0)
  have h' : 0 < max ((discoveries w q).card : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨by positivity,(div_le_iff₀ h').mpr ?_⟩
  rw [one_mul]
  exact (Nat.cast_le.mpr h).trans (le_max_left _ _)

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Col (m r : ℕ) := Fin r → E m

theorem pairMirror {X K : Col n p} {s : Coord p} (h : knockGram X K s)
    (S : Finset (Fin p)) :
    ∃ R : E n ≃ₗᵢ[ℝ] E n, Function.Involutive R ∧
      (∀ j, R (X j) = if j ∈ S then K j else X j) ∧
      ∀ j, R (K j) = if j ∈ S then X j else K j := by
  let L := Submodule.span ℝ ((fun j => X j - K j) '' (S : Set (Fin p)))
  let R := Lᗮ.reflection
  have fix (v : E n) (hv : ∀ i ∈ S, ⟪v, X i - K i⟫ = 0) : R v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,hi,rfl⟩ := hu
      exact hv i hi
    | zero => simp
    | add _ _ _ _ a b => rw [inner_add_right,a,b,add_zero]
    | smul _ _ _ a => rw [inner_smul_right,a,mul_zero]
  obtain ⟨_,g,c⟩ := h
  have d (j i : Fin p) : ⟪K j,X i⟫ = ⟪X j,X i⟫ - (if j=i then s j else 0) := by
    rw [real_inner_comm,c,real_inner_comm (X i)]
    by_cases u : i = j
    · subst i; simp
    · simp [u,Ne.symm u]
  have hx (j : Fin p) : R (X j) = if j ∈ S then K j else X j := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      have e : X j - K j ∈ L := Submodule.subset_span ⟨j,hj,rfl⟩
      have h1 : R (X j - K j) = -(X j - K j) :=
        Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg e
      have h2 : R (X j + K j) = X j + K j := by
        apply fix
        intro i _
        rw [inner_sub_right,inner_add_left,inner_add_left,c,d,g]
        ring
      rw [map_sub] at h1
      rw [map_add] at h2
      apply smul_right_injective (E n) (show (2 : ℝ) ≠ 0 by norm_num)
      change (2 : ℝ) • R (X j) = (2 : ℝ) • K j
      rw [two_smul,two_smul]
      calc
        _ = R (X j) + R (K j) + (R (X j) - R (K j)) := by abel
        _ = _ := by rw [h1,h2]; abel
    · rw [ite_eq_right hj]
      apply fix
      intro i hi
      have ji : j ≠ i := by rintro rfl; exact hj hi
      rw [inner_sub_right,c,ite_eq_right ji,sub_zero,sub_self]
  refine ⟨R,Lᗮ.reflection_involutive,hx,?_⟩
  intro j
  by_cases hj : j ∈ S
  · have e := hx j
    rw [ite_eq_left hj] at e
    rw [ite_eq_left hj,← e]
    exact Lᗮ.reflection_reflection _
  · rw [ite_eq_right hj]
    apply fix
    intro i hi
    have ji : j ≠ i := by rintro rfl; exact hj hi
    rw [inner_sub_right,d,g,ite_eq_right ji,sub_zero,sub_self]

noncomputable def tw (b w : Coord p) (S : Finset (Fin p)) : Coord p :=
  fun j => if j ∈ S ∧ b j = 0 then -w j else w j

def SymLaw (b : Coord p) (U : E n → Coord p) : Prop :=
  ∀ S : Finset (Fin p), ∃ R : E n ≃ₗᵢ[ℝ] E n, ∀ z, U (R z) = tw b (U z) S

theorem symLawOfPair {X K : Col n p} {s : Coord p} {F : knockStat n p}
    (hg : knockGram X K s) (hs : knockSuff F) (ha : knockAnti F X K)
    (b : Coord p) (σ : ℝ) :
    SymLaw b (fun z => F X K (knockY X b σ z)) := by
  intro S
  let T := S.filter (fun j => b j = 0)
  obtain ⟨R,inv,r,u⟩ := pairMirror hg T
  refine ⟨R,fun z => ?_⟩
  have eq : knockY X b σ (R z) = R (knockY X b σ z) := by
    simp only [knockY,map_add,map_sum,map_smul]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [r]
    split
    next hj => rw [(mem_filter.mp hj).2,zero_smul,zero_smul]
    next => rfl
  have sign : F (fun j => R (X j)) (fun j => R (K j)) (knockY X b σ z) =
      tw b (F X K (knockY X b σ z)) S := by
    simp only [r,u]
    rw [ha T]
    ext j
    simp only [tw,T,mem_filter]
  dsimp only
  rw [eq,← sign]
  apply hs
  · exact fun j k => (R.inner_map_map (X j) (X k)).symm
  · exact fun j k => (R.inner_map_map (X j) (K k)).symm
  · exact fun j k => (R.inner_map_map (K j) (K k)).symm
  · intro j
    simpa only [inv (X j)] using R.inner_map_map (R (X j)) (knockY X b σ z)
  · intro j
    simpa only [inv (K j)] using R.inner_map_map (R (K j)) (knockY X b σ z)

abbrev NS (p : ℕ) := Finset (Fin p)

noncomputable def mult (p : ℕ) : ℝ := Fintype.card (NS p)
noncomputable def band (b w : Coord p) (q : ℝ) : ℝ :=
  ∑ S : NS p, falseFraction b (tw b w S) q

def SignBound : Prop :=
  ∀ (p : ℕ) (b w : Coord p) (q : ℝ), 0 ≤ q → q ≤ 1 → band b w q ≤ mult p * q

theorem multPos (p : ℕ) : 0 < mult p := Nat.cast_pos.mpr Fintype.card_pos

theorem symSum {b : Coord p} {W : E n → Coord p} {q : ℝ}
    (law : SymLaw b W) (hi : Integrable (fun z => falseFraction b (W z) q) (stdGaussian (E n))) :
    Integrable (fun z => band b (W z) q) (stdGaussian (E n)) ∧
    (∫ z, band b (W z) q ∂stdGaussian (E n)) =
      mult p * ∫ z, falseFraction b (W z) q ∂stdGaussian (E n) := by
  let f (z : E n) := falseFraction b (W z) q
  let g (S : NS p) (z : E n) := falseFraction b (tw b (W z) S) q
  let μ := stdGaussian (E n)
  have h (S : NS p) : Integrable (g S) μ ∧ (∫ z, g S z ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R,hr⟩ := law S
    have mp : MeasurePreserving R.toMeasurableEquiv μ μ :=
      ⟨R.toMeasurableEquiv.measurable,stdGaussian_map R⟩
    have eq : g S = f ∘ R.toMeasurableEquiv := by
      funext z
      change falseFraction b (tw b (W z) S) q = falseFraction b (W (R z)) q
      rw [hr]
    rw [eq]
    exact ⟨mp.integrable_comp_of_integrable hi,mp.integral_comp' f⟩
  constructor
  · exact integrable_finsetSum (f := g) univ (fun S _ => (h S).1)
  · change (∫ z, ∑ S, g S z ∂μ) = mult p * ∫ z, f z ∂μ
    rw [integral_finsetSum _ (fun S _ => (h S).1)]
    simp_rw [fun S => (h S).2]
    rw [sum_const,card_univ,nsmul_eq_mul]
    rfl

theorem viaSign (a : SignBound) {b : Coord p} {W : E n → Coord p} {q : ℝ}
    (lq : 0 ≤ q) (uq : q ≤ 1) (law : SymLaw b W)
    (hi : Integrable (fun z => falseFraction b (W z) q) (stdGaussian (E n))) :
    (∫ z, falseFraction b (W z) q ∂stdGaussian (E n)) ≤ q := by
  obtain ⟨u,v⟩ := symSum law hi
  apply le_of_mul_le_mul_left _ (multPos p)
  rw [← v]
  have e := integral_mono u (integrable_const (mult p * q)) (fun z => a p b (W z) q lq uq)
  simpa using e

theorem fracInt {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (b : Coord p) (q : ℝ) {W : α → Coord p} (h : Measurable W) :
    Integrable (fun z => falseFraction b (W z) q) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    ((fracMeas b q).comp h).aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  obtain ⟨l,r⟩ := fracBounds b (W z) q
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg l] using r

theorem fromSigns1 (a : SignBound) : Audit.A10806.claim_1 := by
  intro n p X K b σ s F q hg hs ha hm lq uq
  simp_rw [sameFraction]
  exact viaSign a lq uq (symLawOfPair hg hs ha b σ)
    (fracInt b q (hm.comp (show Measurable (knockY X b σ) by unfold knockY; fun_prop)))

noncomputable def noise (σ : ℝ≥0) (z : E n) : Coord n := fun i => σ * z i

theorem mpNoise (σ : ℝ≥0) : MeasurePreserving (noise (n := n) σ) (stdGaussian (E n))
    (Measure.pi (fun _ : Fin n => gaussianReal 0 (σ^2))) := by
  have h : Measurable (noise (n := n) σ) := by unfold noise; fun_prop
  refine ⟨h,?_⟩
  rw [← map_pi_eq_stdGaussian,Measure.map_map h (by fun_prop)]
  let f : Fin n → ℝ → ℝ := fun _ x => (σ : ℝ) * x
  have m (i : Fin n) : (gaussianReal 0 1).map (f i) = gaussianReal 0 (σ^2) := by
    dsimp [f]
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    rfl
  have (i : Fin n) : SigmaFinite ((gaussianReal 0 1).map (f i)) := by rw [m i]; infer_instance
  have e := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1) (f := f)
    (fun i => (show Measurable (f i) by dsimp [f]; fun_prop).aemeasurable)
  simp_rw [m] at e
  exact e

noncomputable def eCol (X : Mat n p) : Col n p := fun j => WithLp.toLp 2 (fun i => X i j)

noncomputable def side (X K : Col n p) : Aug n p :=
  Matrix.of fun i a => (Sum.elim X K a) i

theorem innerDot (u v : E n) :
    ⟪u,v⟫ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [RCLike.inner_apply,mul_comm]

theorem eGram (X K : Mat n p) (i j : Fin p) :
    ⟪eCol X i, eCol K j⟫ = (Xᵀ * K) i j := by
  rw [innerDot]
  rfl

theorem fixedGram {X K : Mat n p} (h : fixedPair X K) :
    ∃ s, knockGram (eCol X) (eCol K) s := by
  obtain ⟨_,_,s,_,_,nonneg,_,_,_,_,_,g,c⟩ := h
  refine ⟨s,nonneg,fun i j => ?_,fun i j => ?_⟩
  · rw [eGram,eGram,g]
  · rw [eGram,eGram,c,Matrix.sub_apply,Matrix.diagonal_apply]

noncomputable def liftW (W : Aug n p → Coord n → Coord p) : knockStat n p :=
  fun X K y => W (side X K) (WithLp.ofLp y)

theorem liftSuff {W : Aug n p → Coord n → Coord p} (hw : allowed W) :
    knockSuff (liftW W) := by
  obtain ⟨⟨f,hf⟩,_⟩ := hw
  intro X K A B y v g h k r u
  unfold liftW
  rw [hf,hf]
  congr 1
  · ext i j
    change (∑ l, (Sum.elim X K i) l * (Sum.elim X K j) l) =
       ∑ l, (Sum.elim A B i) l * (Sum.elim A B j) l
    rw [← innerDot,← innerDot]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact g i j
      | inr j => exact h i j
    | inr i =>
      cases j with
      | inl j => exact (real_inner_comm _ _).trans ((h j i).trans (real_inner_comm _ _))
      | inr j => exact k i j
  · funext i
    change (∑ l, (Sum.elim X K i) l * y l) = ∑ l, (Sum.elim A B i) l * v l
    rw [← innerDot,← innerDot]
    cases i with
    | inl i => exact r i
    | inr i => exact u i

theorem liftAnti {W : Aug n p → Coord n → Coord p} (hw : allowed W) (X K : Col n p) :
    knockAnti (liftW W) X K := by
  intro S y
  have sw : side (fun j => if j ∈ S then K j else X j) (fun j => if j ∈ S then X j else K j) =
      switch (side X K) S := by
    ext i j
    cases j with
    | inl j | inr j => by_cases hj : j ∈ S <;> simp [side,switch,hj]
  funext j
  unfold liftW
  rw [sw,hw.2]
  by_cases hj : j ∈ S <;> simp [hj]

theorem liftEval (W : Aug n p → Coord n → Coord p) (X K : Mat n p) (b : Coord p)
    (σ : ℝ≥0) (z : E n) :
    liftW W (eCol X) (eCol K) (knockY (eCol X) b σ z) =
      W (sideBySide X K) (X *ᵥ b + noise σ z) := by
  have sideEq : side (eCol X) (eCol K) = sideBySide X K := by
    ext i j; cases j <;> rfl
  unfold liftW
  rw [sideEq]
  congr 1
  funext i
  change (knockY (eCol X) b σ z) i = (X *ᵥ b) i + (σ : ℝ) * z i
  let ev : E n →ₗ[ℝ] ℝ := {toFun := fun u => u i, map_add' := by intros; rfl, map_smul' := by intros; rfl}
  change ev (knockY (eCol X) b σ z) = _
  simp only [knockY,map_add,map_smul,map_sum,smul_eq_mul]
  have e (j : Fin p) : ev (eCol X j) = X i j := rfl
  have f : ev z = z i := rfl
  simp [e,f,Matrix.mulVec,dotProduct,mul_comm]

theorem fromSigns2 (a : SignBound) : Audit.A10806s1.claim_1 := by
  intro n p _ _ X K g W hw b σ q lq uq
  dsimp only
  intro hi
  obtain ⟨s,hg⟩ := fixedGram g
  let U (z : E n) := liftW W (eCol X) (eCol K) (knockY (eCol X) b σ z)
  let loss (x : Coord n) := falseFraction b (W (sideBySide X K) (X *ᵥ b + x)) q
  have hmp := mpNoise (n := n) σ
  have i : Integrable loss (Measure.pi (fun _ : Fin n => gaussianReal 0 (σ^2))) := hi
  have eq : (fun z => falseFraction b (U z) q) = loss ∘ noise σ := by
    funext z; dsimp only [U,loss,Function.comp_apply]; rw [liftEval]
  have a' : Integrable (fun z => falseFraction b (U z) q) (stdGaussian (E n)) :=
    by rw [eq]; exact hmp.integrable_comp_of_integrable i
  have H := viaSign a lq uq (symLawOfPair hg (liftSuff hw) (liftAnti hw _ _) b σ) a'
  change (∫ x, loss x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 (σ^2))) ≤ q
  have hm : AEStronglyMeasurable loss ((stdGaussian (E n)).map (noise σ)) := by
    rw [hmp.map_eq]; exact i.aestronglyMeasurable
  rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable hm]
  change (∫ x, (loss ∘ noise σ) x ∂stdGaussian (E n)) ≤ q
  rw [← eq]
  exact H

def leftC (j : Fin p) := Fin.castAdd p j
def rightC (j : Fin p) := Fin.natAdd p j

theorem sep (i j : Fin p) : leftC i ≠ rightC j := by
  intro e
  have := congrArg Fin.val e
  simp [leftC,rightC] at this
  omega

noncomputable def unitMat (v : Fin p → Fin n) : Mat n p :=
  Matrix.of (fun i j => if v j = i then 1 else 0)

theorem unitDot (v : Fin p → Fin n) (j : Fin p) (u : Coord n) :
    (∑ i, unitMat v i j * u i) = u (v j) := by
  simp [unitMat]

theorem unitGram (v : Fin p → Fin n) (hv : Function.Injective v) :
    (unitMat v)ᵀ * unitMat v = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ x, unitMat v x i * (fun x => unitMat v x j) x) = _
  rw [unitDot v i (fun x => unitMat v x j)]
  simp [unitMat,hv.eq_iff,eq_comm]

theorem unitDisjoint :
    (unitMat (leftC (p := p)))ᵀ * unitMat (rightC (p := p)) = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ x, unitMat (leftC (p := p)) x i * (fun x => unitMat (rightC (p := p)) x j) x) = 0
  rw [unitDot leftC i (fun x => unitMat (rightC (p := p)) x j)]
  simp [unitMat,Ne.symm (sep i j)]

theorem orthDesign (p : ℕ) :
    fixedPair (unitMat (leftC (p := p))) (unitMat (rightC (p := p))) := by
  have l : Function.Injective (leftC (p := p)) := Fin.castAdd_injective p p
  have r : Function.Injective (rightC (p := p)) := Fin.natAdd_injective p p
  have x := unitGram _ l
  have k := unitGram _ r
  have xk := unitDisjoint (p := p)
  have kx : (unitMat (rightC (p := p)))ᵀ * unitMat (leftC (p := p)) = 0 := by
    simpa using congrArg Matrix.transpose xk
  unfold fixedPair
  rw [x]
  dsimp only
  refine ⟨isUnit_one,by simp,fun _ => 1,unitMat (rightC (p := p)),1,fun _ => zero_le_one,?_,k,kx,?_,?_,k,?_⟩
  · simpa using Matrix.PosSemidef.one (n := Fin p) (R := ℝ)
  · simp
  · simp
  · simpa using xk

noncomputable def pol (w u : ℝ) := if 0 < u then w else if u < 0 then -w else 0

theorem polOdd (w u : ℝ) : pol w (-u) = -pol w u := by
  rcases lt_trichotomy u 0 with h|h|h
  · simp [pol,h,not_lt.mpr h.le]
  · simp [pol,h]
  · simp [pol,h,not_lt.mpr h.le]

noncomputable def canonW (w : Coord p) (A : Aug n p) (y : Coord n) : Coord p :=
  fun j => pol (w j) ((Aᵀ *ᵥ y) (.inl j) - (Aᵀ *ᵥ y) (.inr j))

theorem canonOk (w : Coord p) : allowed (canonW (n := n) w) := by
  refine ⟨⟨fun _ v j => pol (w j) (v (.inl j) - v (.inr j)),fun _ _ => rfl⟩,?_⟩
  intro A y S j
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj,mul_neg_one]
    unfold canonW
    rw [← polOdd,neg_sub]
    simp [Matrix.mulVec,dotProduct,switch,hj]
  · rw [ite_eq_right hj,mul_one]
    simp [canonW,Matrix.mulVec,dotProduct,switch,hj]

theorem canonMeas (w : Coord p) (A : Aug n p) : Measurable (canonW w A) := by
  apply Measurable.of_eval
  intro j
  have e (i : PairIx p) : Measurable (fun y : Coord n => (Aᵀ *ᵥ y) i) := by
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  have h := (e (.inl j)).sub (e (.inr j))
  exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const
    (Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const)

theorem gaussSep (i j : Fin n) (h : i ≠ j) :
    ∀ᵐ z ∂stdGaussian (E n), z i - z j ≠ 0 := by
  let L : StrongDual ℝ (E n) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j
  have Lnz : L ≠ 0 := by
    let x : E n := WithLp.toLp 2 (fun k => if i = k then (1 : ℝ) else 0)
    intro eq
    have t : x i - x j = 0 := DFunLike.congr_fun eq x
    simp [x,h] at t
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr Lnz
  have mp : NullSingletonClass ((stdGaussian (E n)).map L) := by
    rw [IsGaussian.map_eq_gaussianReal L,variance_dual_stdGaussian]
    exact nullSingletonClass_gaussianReal (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hp)))
  have t := measure_singleton (μ := (stdGaussian (E n)).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at t
  change ∀ᵐ z ∂stdGaussian (E n), L z ≠ 0
  exact ae_iff.mpr (by simpa only [not_not,Set.preimage_singleton] using t)

noncomputable def Z (w b : Coord p) (z : E (p+p)) : Coord p :=
  fun j => pol (w j) (b j + z (leftC j) - z (rightC j))

theorem atUnits (w b : Coord p) (v : Coord (p+p)) (j : Fin p) :
    canonW w (sideBySide (unitMat leftC) (unitMat rightC)) (unitMat leftC *ᵥ b + v) j =
      pol (w j) (b j + v (leftC j) - v (rightC j)) := by
  let u := unitMat leftC *ᵥ b + v
  change pol (w j) ((∑ i, unitMat leftC i j * u i) - ∑ i, unitMat rightC i j * u i) = _
  rw [unitDot,unitDot]
  have lo : u (leftC j) = b j + v (leftC j) := by
    have l : Function.Injective (leftC (p := p)) := Fin.castAdd_injective p p
    simp [u,unitMat,Matrix.mulVec,dotProduct,l.eq_iff]
  have hi : u (rightC j) = v (rightC j) := by
    simp [u,unitMat,Matrix.mulVec,dotProduct,sep]
  rw [lo,hi]

theorem canonEq (w b : Coord p) (z : E (p+p)) :
    liftW (canonW w) (eCol (unitMat leftC)) (eCol (unitMat rightC))
      (knockY (eCol (unitMat leftC)) b (1 : ℝ≥0) z) = Z w b z := by
  rw [liftEval]
  funext j
  rw [atUnits]
  simp [Z,noise]

theorem Zlaw (w b : Coord p) : SymLaw b (Z w b) := by
  obtain ⟨_,hg⟩ := fixedGram (orthDesign p)
  have e := symLawOfPair hg (liftSuff (canonOk w)) (liftAnti (canonOk w) _ _) b (1 : ℝ≥0)
  exact (show (fun z => liftW (canonW w) (eCol (unitMat leftC)) (eCol (unitMat rightC))
    (knockY (eCol (unitMat leftC)) b (1 : ℝ≥0) z)) = Z w b from funext (canonEq w b)) ▸ e

theorem Zmeas (w b : Coord p) : Measurable (Z w b) := by
  apply Measurable.of_eval
  intro j
  have h : Measurable (fun z : E (p+p) => b j + z (leftC j) - z (rightC j)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const
    (Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const)

def TestBound : Prop :=
  ∀ (p : ℕ), 0 < p → ∀ (w b : Coord p) (q : ℝ), 0 ≤ q → q ≤ 1 →
    (∫ z, falseFraction b (Z w b z) q ∂stdGaussian (E (p+p))) ≤ q

theorem test1 (h : Audit.A10806.claim_1) : TestBound := by
  intro p _ w b q lq uq
  obtain ⟨s,hg⟩ := fixedGram (orthDesign p)
  have hm : Measurable (liftW (canonW w) (eCol (unitMat leftC)) (eCol (unitMat rightC))) :=
    (canonMeas w _).comp (show Measurable (fun x : E (p+p) => WithLp.ofLp x) by fun_prop)
  have z := h (p+p) p _ _ b (1 : ℝ≥0) s _ q hg (liftSuff (canonOk w))
    (liftAnti (canonOk w) _ _) hm lq uq
  simp_rw [sameFraction,canonEq] at z
  exact z

theorem test2 (h : Audit.A10806s1.claim_1) : TestBound := by
  intro p hp w b q lq uq
  let X := unitMat (leftC (p := p))
  let K := unitMat (rightC (p := p))
  let V (v : Coord (p+p)) := canonW w (sideBySide X K) (X *ᵥ b + v)
  let μ := Measure.pi (fun _ : Fin (p+p) => gaussianReal 0 ((1 : ℝ≥0)^2))
  have ht : Measurable V := (canonMeas w _).comp
    (show Measurable (fun v : Coord (p+p) => X *ᵥ b + v) by fun_prop)
  have i := fracInt (μ := μ) b q ht
  have z : (∫ v, falseFraction b (V v) q ∂μ) ≤ q :=
    h (p+p) p (by omega) (by omega) X K (orthDesign p) _ (canonOk w) b 1 q lq uq i
  have mp : MeasurePreserving (noise 1) (stdGaussian (E (p+p))) μ := mpNoise 1
  have e (t : E (p+p)) : V (noise 1 t) = Z w b t := by
    funext j
    dsimp only [V,X,K]
    rw [atUnits]
    simp [Z,noise]
  have im : AEStronglyMeasurable (fun v => falseFraction b (V v) q)
      ((stdGaussian (E (p+p))).map (noise 1)) := by
    rw [mp.map_eq]; exact i.aestronglyMeasurable
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable im] at z
  simp_rw [e] at z
  exact z

noncomputable def boost (b : Coord p) (m : ℕ) : Coord p :=
  fun j => if b j = 0 then 0 else (m : ℝ) + 1

theorem boostZero (b : Coord p) (m : ℕ) (j : Fin p) : boost b m j = 0 ↔ b j = 0 := by
  by_cases h : b j = 0
  · simp [boost,h]
  · have z : (m : ℝ) + 1 ≠ 0 := by positivity
    simp [boost,h,z]

theorem loseBoost (b w : Coord p) (m : ℕ) (q : ℝ) :
    falseFraction (boost b m) w q = falseFraction b w q := by
  simp only [falseFraction,boostZero]

theorem bandInvariant (b w : Coord p) (m : ℕ) (q : ℝ) (T : NS p) :
    band (boost b m) (tw b w T) q = band b w q := by
  have xor : Function.Involutive (fun S : NS p => symmDiff S T) := by
    intro S
    ext j
    simp only [Finset.mem_symmDiff]
    tauto
  have eq (S : NS p) : tw (boost b m) (tw b w T) S = tw b w (symmDiff S T) := by
    funext j
    by_cases h : b j = 0
    · by_cases a : j ∈ T <;> by_cases c : j ∈ S <;>
        simp [tw,h,boostZero,Finset.mem_symmDiff,a,c]
    · simp [tw,h,boostZero]
  unfold band
  simp_rw [eq,loseBoost]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ xor) (fun S => falseFraction b (tw b w S) q)

theorem bandLimits (b w : Coord p) (q : ℝ) :
    ∀ᵐ z ∂stdGaussian (E (p+p)), Tendsto
      (fun m : ℕ => band (boost b m) (Z w (boost b m) z) q) atTop (𝓝 (band b w q)) := by
  have nz : ∀ᵐ z ∂stdGaussian (E (p+p)), ∀ j : Fin p, z (leftC j) - z (rightC j) ≠ 0 :=
    ae_all_iff.mpr (fun j => gaussSep _ _ (sep j j))
  filter_upwards [nz] with z hz
  let S := univ.filter (fun j : Fin p => z (leftC j) - z (rightC j) < 0)
  have large : ∀ᶠ m : ℕ in atTop, ∀ j : Fin p,
      z (rightC j) - z (leftC j) < (m : ℝ) := by
    apply eventually_all.mpr
    exact fun j => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  apply tendsto_const_nhds.congr'
  filter_upwards [large] with m hm
  have H : Z w (boost b m) z = tw b w S := by
    funext j
    by_cases h : b j = 0
    · rcases lt_or_gt_of_ne (hz j) with e|e
      · simp only [Z,boost,tw,h,S,pol,mem_filter,mem_univ,ite_true,zero_add,
          e,not_lt.mpr e.le,ite_false,and_self]
      · have d : ¬z (leftC j) - z (rightC j) < 0 := not_lt.mpr e.le
        simp only [Z,boost,tw,h,S,pol,mem_filter,mem_univ,ite_true,zero_add,
          e,d,ite_false,true_and,false_and]
    · have d : 0 < (m : ℝ) + 1 + z (leftC j) - z (rightC j) := by linarith [hm j]
      simp [Z,boost,tw,h,pol,d]
  rw [H,bandInvariant]

theorem bandBound (b w : Coord p) (q : ℝ) : ‖band b w q‖ ≤ mult p := by
  have e : 0 ≤ band b w q := sum_nonneg fun S _ => (fracBounds b (tw b w S) q).1
  rw [Real.norm_eq_abs,abs_of_nonneg e]
  unfold band
  refine (sum_le_sum (fun S (_ : S ∈ (univ : Finset (NS p))) =>
    (fracBounds b (tw b w S) q).2)).trans ?_
  simp [mult]

theorem signOfTest (h : TestBound) : SignBound := by
  intro p b w q lq uq
  by_cases hp : 0 < p
  · let μ := stdGaussian (E (p+p))
    let f (m : ℕ) (z : E (p+p)) := band (boost b m) (Z w (boost b m) z) q
    have hz (m : ℕ) : Integrable (f m) μ ∧ (∫ z, f m z ∂μ) ≤ mult p * q := by
      obtain ⟨i,u⟩ := symSum (Zlaw w (boost b m))
        (fracInt (μ := μ) (boost b m) q (Zmeas w (boost b m)))
      exact ⟨i,u.le.trans (mul_le_mul_of_nonneg_left (h p hp w _ q lq uq) (multPos p).le)⟩
    have lim := tendsto_integral_of_dominated_convergence
      (μ := μ) (F := f) (f := fun _ => band b w q)
      (fun _ => mult p) (fun m => (hz m).1.aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun z => bandBound _ _ _) (bandLimits b w q)
    have t := le_of_tendsto lim (Eventually.of_forall fun m => (hz m).2)
    simpa [μ] using t
  · have pp : p = 0 := by omega
    subst p
    have z (u : Coord 0) : falseFraction b u q = 0 := by
      have a : discoveries u q = ∅ := by ext i; exact Fin.elim0 i
      simp [falseFraction,a]
    have e : band b w q = 0 := by simp [band,z]
    rw [e]
    exact mul_nonneg (multPos 0).le lq

theorem solution : Audit.A10806.claim_1 ↔ Audit.A10806s1.claim_1 :=
  ⟨fun h => fromSigns2 (signOfTest (test1 h)),fun h => fromSigns1 (signOfTest (test2 h))⟩

end Sub.S11134
