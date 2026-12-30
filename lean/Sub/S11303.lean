import Audit.A10715
import Audit.A10715s1
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11303

open Audit.A10715 Audit.A10715s1
open scoped Classical RealInnerProductSpace
variable {n T : ℕ} {Z : Type} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private noncomputable def visited (G : W → Z → W) (x : W) (S : Fin n → Z) :
    {T : ℕ} → (Fin T → ℝ) → (Fin T → Fin n) → Set W
  | 0, _, _ => {x}
  | k+1, a, p =>
    let b := fun i : Fin k => a i.castSucc
    let q := fun i : Fin k => p i.castSucc
    insert (G (runSG G b x S q) (S (p (Fin.last k)))) (visited G x S b q)

private lemma visited_fin (G : W → Z → W) (x : W) (S : Fin n → Z)
    (a : Fin T → ℝ) (p : Fin T → Fin n) : (visited G x S a p).Finite := by
  induction T with
  | zero => exact Set.finite_singleton x
  | succ k ih =>
    rw [visited]
    exact (ih _ _).insert _

variable (K : Submodule ℝ W) [FiniteDimensional ℝ K]
variable {f : W → Z → ℝ} {G : W → Z → W} {L β : ℝ}

private lemma restrict_der (hyp : hypotheses f G L β) (z : Z) (u : K) :
    HasGradientAt (fun v : K => f v z) (K.orthogonalProjectionOnto (G u z)) u := by
  have h := ((hyp z).1 u).comp u K.subtypeL.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1 <;> try rfl
  ext v
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v (G u z)

private lemma restrict_support (hyp : hypotheses f G L β) (z : Z) :
    supports58 (fun v : K => f v z) := by
  intro u v
  rw [(restrict_der K hyp z v).gradient,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (hyp z).2.2.1 u v

private lemma restrict_norm (hyp : hypotheses f G L β) (z : Z) (u : K) :
    ‖gradient (fun v : K => f v z) u‖ ≤ L := by
  rw [(restrict_der K hyp z u).gradient]
  exact (K.norm_orthogonalProjectionOnto_apply_le _).trans ((hyp z).2.1 u)

private lemma restrict_smooth (hyp : hypotheses f G L β) (z : Z) :
    smooth58 β (fun v : K => f v z) := by
  intro u v
  rw [(restrict_der K hyp z u).gradient,(restrict_der K hyp z v).gradient,← map_sub]
  exact (K.norm_orthogonalProjectionOnto_apply_le _).trans ((hyp z).2.2.2 u v)

private lemma run_succ (G : W → Z → W) (a : Fin (T+1) → ℝ) (x : W)
    (S : Fin n → Z) (p : Fin (T+1) → Fin n) :
    let y := runSG G (fun i : Fin T => a i.castSucc) x S (fun i => p i.castSucc)
    runSG G a x S p = y - a (Fin.last T) • G y (S (p (Fin.last T))) := by
  simp only [runSG,List.finRange_succ_last,List.foldl_append,List.foldl_map,
    List.foldl_cons,List.foldl_nil]

private lemma same_run (hyp : hypotheses f G L β) (x : K) (S : Fin n → Z)
    (a : Fin T → ℝ) (p : Fin T → Fin n) (keep : visited G x S a p ⊆ (K : Set W)) :
    ((sgm58 (fun z (v : K) => f v z) x S a p : K) : W) = runSG G a x S p := by
  induction T with
  | zero => rfl
  | succ k ih =>
    rw [visited] at keep
    obtain ⟨inK,sub⟩ := Set.insert_subset_iff.mp keep
    rw [sgm58,run_succ]
    simp only [update58,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      (restrict_der K hyp _ _).gradient,Submodule.coe_orthogonalProjectionOnto_apply,
      ih _ _ sub,Submodule.starProjection_eq_self_iff.mpr inK]

variable {U : Type} [Fintype U] (I : U → Fin T → Fin n)

private noncomputable def pathMass (p : Fin T → Fin n) : ℝ :=
  ∑ u, if I u = p then 1/(Fintype.card U : ℝ) else 0

private lemma path_mean (g : (Fin T → Fin n) → ℝ) :
    mean58 (pathMass I) g = (∑ u : U, g (I u))/(Fintype.card U : ℝ) := by
  unfold mean58 pathMass
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [div_eq_mul_inv,Finset.mul_sum,mul_comm]

private lemma path_sampling [Nonempty U] (hn : 0 < n)
    (relab : ∀ τ : Equiv.Perm (Fin n), ∃ e : Equiv.Perm U, ∀ u t, I (e u) t = τ (I u t)) :
    sampling58 (pathMass I) := by
  have all : (∑ p, pathMass I p) = 1 := by
    have pos : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
    simpa [mean58,pos.ne'] using (path_mean I (fun _ => 1))
  refine ⟨fun p => Finset.sum_nonneg (fun u _ => ?_), all,?_⟩
  · split <;> positivity
  intro t i
  let d := fun j : Fin n => ∑ p, if p t = j then pathMass I p else 0
  have asMean (j : Fin n) :
      d j = (∑ u, if I u t = j then (1:ℝ) else 0) / (Fintype.card U : ℝ) := by
    simpa only [mean58,mul_ite,mul_one,mul_zero,d] using
      path_mean I (fun p => if p t = j then 1 else 0)
  have const (j : Fin n) : d j = d i := by
    obtain ⟨e,he⟩ := relab (Equiv.swap i j)
    rw [asMean,asMean,← Equiv.sum_comp e (fun u => if I u t = j then (1:ℝ) else 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    have eq : I (e u) t = j ↔ I u t = i := by
      rw [he]
      simpa only [Equiv.swap_apply_left] using (Equiv.swap i j).injective.eq_iff (a := I u t) (b := i)
    simp only [eq]
  have total : ∑ j, d j = 1 := by
    simp only [d]
    rw [Finset.sum_comm]
    simpa using all
  change d i = _
  simp only [const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  apply (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
  rwa [mul_comm]

variable [CompleteSpace W]

private lemma rise {β : ℝ} {f : W → ℝ}
    (hd : Differentiable ℝ f) (hs : smooth58 β f) (x u : W) :
    f (x+u) ≤ f x + ⟪gradient f x, u⟫ + β/2 * ‖u‖^2 := by
  let C := β/2 * ‖u‖^2
  let p (t : ℝ) := x + t • u
  let a := ⟪gradient f x,u⟫
  let F (t : ℝ) := t*a + C*t^2 - f (p t)
  have der (t : ℝ) : HasDerivAt F (a + C * (2*t) - ⟪gradient f (p t),u⟫) t := by
    have dp : HasDerivAt p u t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const u).const_add x)
    have df := ((hd (p t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t dp)
    simpa [F,Function.comp_def] using! (((hasDerivAt_id' t).mul_const a).add
      (((hasDerivAt_id' t).pow 2).const_mul C)).sub df
  have fc : Differentiable ℝ F := fun t => (der t).differentiableAt
  have mono : MonotoneOn F (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) fc.continuous.continuousOn fc.differentiableOn
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(der t).deriv]
    have ineq := ((le_abs_self _).trans (abs_real_inner_le_norm (gradient f (p t) - gradient f x) u)).trans
      (mul_le_mul_of_nonneg_right (hs (p t) x) (norm_nonneg _))
    rw [inner_sub_left, show p t - x = t • u by simp [p],norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht0] at ineq
    dsimp only [C,a]
    linarith
  have h := mono (Set.mem_Ici.mpr (le_refl (0:ℝ))) (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ) ≤ 1)) zero_le_one
  simp [F,p,C,a] at h
  simp only [inner_gradient_left]
  linarith

private lemma residual {β : ℝ} {f : W → ℝ} (hb : 0 < β)
    (hd : Differentiable ℝ f) (hs : smooth58 β f) (hc : supports58 f) (x y : W) :
    ‖gradient f x - gradient f y‖^2 ≤
      2*β*(f x - f y - ⟪gradient f y,x-y⟫) := by
  let w := gradient f x - gradient f y
  let u := -(β⁻¹) • w
  have ip : ⟪gradient f x,u⟫ - ⟪gradient f y,u⟫ =
      -(β⁻¹) * ‖w‖^2 := by
    rw [← inner_sub_left]
    change ⟪w,-(β⁻¹) • w⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have normU : ‖u‖^2 = (β⁻¹)^2 * ‖w‖^2 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hb),mul_pow]
  have h := hc (x+u) y
  rw [show x + u - y = x - y + u by abel,inner_add_right] at h
  have aux := rise hd hs x u
  rw [normU] at aux
  have cmp : ‖w‖^2/(2*β) ≤ f x - f y - ⟪gradient f y,x-y⟫ := by
    have t : ‖w‖^2/(2*β) = β⁻¹ * ‖w‖^2 - β/2*((β⁻¹)^2 * ‖w‖^2) := by
      field_simp
      ring
    rw [t]
    linarith only [aux,h,ip]
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < 2*β)).mp cmp

private lemma common_step {β a : ℝ} {f : W → ℝ} (hb : 0 < β)
    (hd : Differentiable ℝ f) (hs : smooth58 β f) (hc : supports58 f)
    (ha : 0 ≤ a ∧ a ≤ 2 / β) (x y : W) :
    ‖update58 f a x - update58 f a y‖ ≤ ‖x-y‖ := by
  let u := x-y
  let w := gradient f x - gradient f y
  have co : ‖w‖^2 ≤ β * ⟪u,w⟫ := by
    have h := residual hb hd hs hc x y
    have k := residual hb hd hs hc y x
    rw [norm_sub_rev (gradient f y),← neg_sub x y,inner_neg_right] at k
    change ‖gradient f x - gradient f y‖^2 ≤ β * ⟪x-y,gradient f x - gradient f y⟫
    rw [real_inner_comm,inner_sub_left]
    linarith
  have ip : 0 ≤ ⟪u,w⟫ := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans co) hb
  have s : a*‖w‖^2 ≤ 2*⟪u,w⟫ := by
    calc
      _ ≤ a * (β * ⟪u,w⟫) := mul_le_mul_of_nonneg_left co ha.1
      _ = a*β * ⟪u,w⟫ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mp ha.2) ip
  have e : update58 f a x - update58 f a y = u - a • w := by
    simp only [update58,u,w,smul_sub]
    abel
  rw [e]
  change ‖u-a • w‖ ≤ ‖u‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
  nlinarith only [mul_le_mul_of_nonneg_left s ha.1]

private lemma probe_step (assumed : Audit.A10715s1.claim_1)
    {L β a : ℝ} (hl : 0 ≤ L) (hb : 0 < β) (ha : 0 ≤ a ∧ a ≤ 2/β)
    {f : Z → W → ℝ} (hd : ∀ z, Differentiable ℝ (f z))
    (hc : ∀ z, supports58 (f z)) (hs : ∀ z, smooth58 β (f z))
    (hm : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    (s t : Z) (w : W) (u : W) (hu : ‖u‖ ≤ L) :
    ⟪u,update58 (f s) a w - update58 (f t) a w⟫ ≤ 2*L^2*a := by
  let F (x : W) := fun item : Option Z => match item with
    | some z => f z x
    | none => ⟪u,x⟫
  let G (x : W) := fun item : Option Z => match item with
    | some z => gradient (f z) x
    | none => u
  have inst : hypotheses F G L β := by
    intro z
    cases z with
    | none =>
      refine ⟨?_,fun _ => hu,?_,?_⟩
      · intro x
        exact (innerSL ℝ u).hasFDerivAt
      · intro x y
        change ⟪u,y⟫ + ⟪u,x - y⟫ ≤ ⟪u,x⟫
        rw [inner_sub_right]
        linarith
      · intro x y
        change ‖u-u‖ ≤ _
        rw [sub_self,norm_zero]
        positivity
    | some z =>
      refine ⟨?_,hm z,hc z,hs z⟩
      intro x
      exact (hd z x).hasGradientAt.hasFDerivAt
  have adj : near (fun _ : Fin 1 => some s) (fun _ => some t) :=
    ⟨0,fun i h => (h (Subsingleton.elim _ _)).elim⟩
  have v := (assumed W (Option Z) F G L β hl hb inst 1 1 (by decide) (fun _ => a)
    (fun _ => ha) w _ _ adj none).2
  rw [inner_sub_right]
  simpa [F,G,meanLossDiff,runSG,List.finRange_succ_last,update58] using! v

private lemma one_change (assumed : Audit.A10715s1.claim_1)
    {L β a : ℝ} (hl : 0 ≤ L) (hb : 0 < β) (ha : 0 ≤ a ∧ a ≤ 2/β)
    {f : Z → W → ℝ} (hd : ∀ z, Differentiable ℝ (f z))
    (hc : ∀ z, supports58 (f z)) (hs : ∀ z, smooth58 β (f z))
    (hm : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    (s t : Z) (w : W) :
    L*‖update58 (f s) a w - update58 (f t) a w‖ ≤ 2*L^2*a := by
  let v := update58 (f s) a w - update58 (f t) a w
  by_cases hv : v = 0
  · change L*‖v‖ ≤ _
    rw [hv,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) ha.1
  have pos := norm_pos_iff.mpr hv
  let u := (L/‖v‖) • v
  have hu : ‖u‖ ≤ L := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        div_mul_cancel₀ L pos.ne']
  have step : ⟪u,v⟫ ≤ 2*L^2*a := probe_step assumed hl hb ha hd hc hs hm s t w u hu
  change L*‖v‖ ≤ _
  calc
    _ = ⟪u,v⟫ := by
      dsimp only [u]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    _ ≤ _ := step

private lemma coupled (assumed : Audit.A10715s1.claim_1)
    {L β : ℝ} (hl : 0 ≤ L) (hb : 0 < β)
    {f : Z → W → ℝ} (hd : ∀ z, Differentiable ℝ (f z))
    (hc : ∀ z, supports58 (f z)) (hs : ∀ z, smooth58 β (f z))
    (hm : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    (w : W) (S S' : Fin n → Z) (j : Fin n) (adj : ∀ i, i ≠ j → S i = S' i)
    (a : Fin T → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2/β) (p : Fin T → Fin n) :
    L * ‖sgm58 f w S a p - sgm58 f w S' a p‖ ≤
      ∑ i, if p i = j then 2*L^2*a i else 0 := by
  induction T with
  | zero => simp [sgm58]
  | succ T ih =>
    let l := Fin.last T
    let u := fun t : Fin T => a t.castSucc
    let q := fun t : Fin T => p t.castSucc
    let x := sgm58 f w S u q
    let y := sgm58 f w S' u q
    let s := S (p l)
    let t := S' (p l)
    let run (z : Z) := update58 (f z) (a l)
    rw [Fin.sum_univ_castSucc]
    change L * ‖run s x - run t y‖ ≤ (∑ i : Fin T, if q i = j then 2*L^2*u i else 0) +
      (if p l = j then 2*L^2*a l else 0)
    have c : L * ‖run s x - run s y‖ ≤ L * ‖x-y‖ :=
      mul_le_mul_of_nonneg_left (common_step hb (hd s) (hs s) (hc s) (ha l) x y) hl
    have d : L * ‖run s y - run t y‖ ≤ (if p l = j then 2*L^2*a l else 0) := by
      split
      · exact one_change assumed hl hb (ha l) hd hc hs hm s t y
      · rename_i h
        have eq : s = t := adj (p l) h
        simp [eq]
    have tri := mul_le_mul_of_nonneg_left (norm_add_le (run s x - run s y) (run s y - run t y)) hl
    rw [sub_add_sub_cancel,mul_add] at tri
    exact tri.trans (add_le_add (c.trans (ih u (fun i => ha i.castSucc) q)) d)

private lemma signed_le {μ : (Fin T → Fin n) → ℝ} (hp : sampling58 μ)
    (u : (Fin T → Fin n) → ℝ) :
    mean58 μ u ≤ mean58 μ (fun p => |u p|) :=
  Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (le_abs_self (u p)) (hp.1 p))

private lemma via_coupling (assumed : Audit.A10715s1.claim_1)
    {L β : ℝ} (hl : 0 ≤ L) (hb : 0 < β)
    {f : Z → W → ℝ} (hd : ∀ z, Differentiable ℝ (f z))
    (hc : ∀ z, supports58 (f z)) (hs : ∀ z, smooth58 β (f z))
    (hm : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    (w : W) (a : Fin T → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2/β)
    (μ : (Fin T → Fin n) → ℝ) (hp : sampling58 μ)
    (S S' : Fin n → Z) (adj : adjacent58 S S') (z : Z) :
    mean58 μ (fun p => |diff58 f w a S S' z p|) ≤
      2 * L ^ 2 / (n : ℝ) * ∑ i, a i := by
  obtain ⟨j,hj⟩ := adj
  have lip (x y : W) : f z x - f z y ≤ L*‖x-y‖ := by
    have h := hc z y x
    have bound := (abs_real_inner_le_norm (gradient (f z) x) (y-x)).trans
      (mul_le_mul_of_nonneg_right (hm z x) (norm_nonneg _))
    rw [norm_sub_rev y] at bound
    linarith only [h,(abs_le.mp bound).1]
  calc
    _ ≤ ∑ p : Fin T → Fin n, μ p * (∑ i, if p i = j then 2*L^2*a i else 0) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (hp.1 p)
      apply le_trans _ (coupled assumed hl hb hd hc hs hm w S S' j hj a ha p)
      unfold diff58
      apply abs_sub_le_iff.mpr
      exact ⟨lip _ _,by rw [norm_sub_rev]; exact lip _ _⟩
    _ = ∑ i : Fin T, (∑ p, if p i = j then μ p else 0) * (2*L^2*a i) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hp.2.2 i j]
      ring

private theorem toStrong (assumed : Audit.A10715s1.claim_1) : Audit.A10715.claim_1 := by
  intro E _ _ _ D _ m N f w β L a μ hn hb hd hc hs hm ha hp
  let z : D := Classical.arbitrary D
  have hl := (norm_nonneg _).trans (hm z w)
  let B := 2*L^2/(m:ℝ) * ∑ i, a i
  have habs := via_coupling assumed hl hb hd hc hs hm w a ha μ hp
  have hu : uniform58 f w a μ B := by
    intro S S' adj
    have bound (r : D) := (signed_le hp _).trans (habs S S' adj r)
    exact ⟨⟨B,Set.forall_mem_range.mpr bound⟩,ciSup_le bound⟩
  refine ⟨habs,hu,csInf_le ?_ hu⟩
  refine ⟨0,?_⟩
  intro ε he
  let S := fun _ : Fin m => z
  have h := he S S (show adjacent58 S S from ⟨⟨0,hn⟩,fun _ _ => rfl⟩)
  have b : mean58 μ (diff58 f w a S S z) ≤ ε := (le_ciSup h.1 z).trans h.2
  simpa [mean58,diff58] using b

private theorem fromStrong (assumed : Audit.A10715.claim_1) : Audit.A10715s1.claim_1 := by
  intro E D _ _ f G L β hl hb hyp m N hn a ha x S S' adj z
  let : NeZero m := ⟨hn.ne'⟩
  let : Nonempty D := ⟨z⟩
  let R : Set E := insert x (⋃ p : Fin N → Fin m, visited G x S a p ∪ visited G x S' a p)
  have fin : R.Finite := (Set.finite_iUnion (fun p : Fin N → Fin m =>
    (visited_fin G x S a p).union (visited_fin G x S' a p))).insert x
  let K := Submodule.span ℝ R
  let : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ fin
  let w : K := ⟨x,Submodule.subset_span (Set.mem_insert x _)⟩
  let F (r : D) (u : K) := f u r
  have hr (p : Fin N → Fin m) :
      visited G x S a p ∪ visited G x S' a p ⊆ (K : Set E) := by
    intro v hv
    exact Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_iUnion.mpr ⟨p,hv⟩))
  have diff (p : Fin N → Fin m) :
      diff58 F w a S S' z p = f (runSG G a x S p) z - f (runSG G a x S' p) z := by
    have d := Set.union_subset_iff.mp (hr p)
    unfold diff58 F
    rw [same_run K hyp w S a p d.1,same_run K hyp w S' a p d.2]
  have bound {U : Type} [Fintype U] [Nonempty U] (I : U → Fin N → Fin m)
      (relab : ∀ τ : Equiv.Perm (Fin m), ∃ e : Equiv.Perm U, ∀ u t, I (e u) t = τ (I u t)) :
      meanLossDiff f G a x S S' z I ≤ 2*L^2/(m:ℝ) * ∑ i, a i := by
    have hp := path_sampling I hn relab
    have hd (r : D) : Differentiable ℝ (F r) :=
      fun u => (restrict_der K hyp r u).hasFDerivAt.differentiableAt
    have main := (assumed K D m N F w β L a (pathMass I) hn hb hd
      (restrict_support K hyp) (restrict_smooth K hyp) (restrict_norm K hyp) ha hp).1 S S' adj z
    have h := (signed_le hp (diff58 F w a S S' z)).trans main
    rw [path_mean] at h
    simpa only [meanLossDiff,diff] using h
  constructor
  · apply bound
    intro τ
    exact ⟨Equiv.arrowCongr (Equiv.refl _) τ,fun _ _ => rfl⟩
  · apply bound
    intro τ
    exact ⟨Equiv.mulLeft τ,fun _ _ => rfl⟩

theorem solution : Audit.A10715.claim_1 ↔ Audit.A10715s1.claim_1 :=
  ⟨fromStrong,toStrong⟩

end Sub.S11303
