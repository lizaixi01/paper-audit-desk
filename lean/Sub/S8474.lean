import Mathlib
import Audit.A3515

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8474

open Audit.A3515

open Matrix Finset
open scoped Classical

variable {R : Type} [CommRing R] {n m : ℕ}

private abbrev Square (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

private def pick (F : Fin n → Square n R) (σ : Equiv.Perm (Fin n)) : Square n R :=
  fun i j => F (σ i) i j

private noncomputable def mix (F : Fin n → Square n R) :=
  ∑ σ : Equiv.Perm (Fin n), (pick F σ).det

omit [CommRing R] in
private lemma pick_replace (F : Fin n → Square n R) (i : Fin n) (X : Square n R)
    (σ : Equiv.Perm (Fin n)) :
    pick (Function.update F i X) σ = (pick F σ).updateRow (σ.symm i) (X (σ.symm i)) := by
  ext j k
  by_cases h : j = σ.symm i
  · subst j
    simp [pick]
  have h' : σ j ≠ i := fun e => h (σ.injective (by simpa using e))
  simp [pick,Function.update_of_ne h',Matrix.updateRow_ne h]

private lemma mix_linear (F : Fin n → Square n R) (i : Fin n) (X Y : Square n R) (a : R) :
    mix (Function.update F i (X + a • Y)) =
      mix (Function.update F i X) + a*mix (Function.update F i Y) := by
  unfold mix
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  simp only [pick_replace]
  exact (det_updateRow_add (pick F σ) _ (X (σ.symm i)) (a • Y (σ.symm i))).trans
    (congrArg (fun r => ((pick F σ).updateRow (σ.symm i) (X (σ.symm i))).det + r)
      (det_updateRow_smul _ _ a _))

private lemma mix_reindex (F : Fin n → Square n R) (τ : Equiv.Perm (Fin n)) :
    mix (F ∘ τ) = mix F :=
  Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => (pick F σ).det)

private lemma mix_same (X : Square n R) :
    mix (fun _ => X) = (Fintype.card (Equiv.Perm (Fin n)) : R) * X.det := by
  change (∑ _σ : Equiv.Perm (Fin n), X.det) = _
  simp

private noncomputable def cplx (A : Square n ℝ) : Square n ℂ :=
  Complex.ofRealHom.mapMatrix A

private lemma cplx_mix (F : Fin n → Square n ℝ) :
    mix (fun i => cplx (F i)) = ((mix F : ℝ) : ℂ) := by
  change _ = Complex.ofRealHom (mix F)
  unfold mix
  rw [map_sum]
  refine sum_congr rfl fun σ _ => ?_
  exact (RingHom.map_det Complex.ofRealHom (pick F σ)).symm

private noncomputable def perturb (F G : Fin n → Square n ℂ) (T : Finset (Fin n)) (z : ℂ) :=
  fun i => if i ∈ T then F i + z • G i else F i

private lemma perturb_poly (F G : Fin n → Square n ℂ) (T : Finset (Fin n)) :
    ∃ p : Polynomial ℂ, (∀ z, p.eval z = mix (perturb F G T z)) ∧
      p.natDegree ≤ T.card ∧
      p.coeff T.card = mix (fun i => if i ∈ T then G i else F i) ∧
      p.derivative.eval 0 = ∑ i ∈ T, mix (Function.update F i (G i)) := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨Polynomial.C (mix F),?_⟩
    unfold perturb
    simp
  | @insert i T hi ih =>
    let H := Function.update F i (G i)
    obtain ⟨p,hp,hd,hc,he⟩ := ih F
    obtain ⟨q,hq,hf,hg,_⟩ := ih H
    refine ⟨p + Polynomial.X*q,?_,?_,?_,?_⟩
    · intro z
      have h0 : perturb F G (insert i T) z =
          Function.update (perturb F G T z) i (F i + z • G i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [perturb]
        simp [perturb,hj]
      have h1 : Function.update (perturb F G T z) i (F i) = perturb F G T z := by
        rw [show F i = perturb F G T z i by simp [perturb,hi]]
        exact Function.update_eq_self _ _
      have h2 : Function.update (perturb F G T z) i (G i) = perturb H G T z := by
        funext j
        by_cases hj : j = i
        · subst j; simp [H,perturb,hi]
        simp [H,perturb,hj]
      rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,hp,hq,h0,
        mix_linear,h1,h2]
    · rw [card_insert_of_notMem hi]
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le (by omega)
      apply (Polynomial.natDegree_mul_le).trans
      rw [Polynomial.natDegree_X]
      omega
    · rw [card_insert_of_notMem hi,Polynomial.coeff_add,Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < T.card+1),
        zero_add,hg]
      apply congrArg mix
      funext j
      by_cases hj : j = i
      · subst j; simp [H]
      simp [H,hj]
    · have h0 : perturb H G T 0 = H := by funext j; simp [perturb]
      simp only [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,
        one_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
        he,hq,h0,sum_insert hi]
      exact add_comm _ _

private lemma derivative_ne {p : Polynomial ℂ} (hp : 0 < p.natDegree)
    (hz : ∀ z : ℂ, 0 ≤ z.re → p.eval z ≠ 0) : p.derivative.eval 0 ≠ 0 := by
  intro h
  have hd : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp
  have hn : p.derivative ≠ 0 := by
    intro he
    have hu := Polynomial.eq_C_of_derivative_eq_zero he
    exact hp.ne' (by rw [hu]; simp)
  have h0 : (0:ℂ) ∈ p.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet,Polynomial.coe_aeval_eq_eval]
    exact ⟨hn,h⟩
  have h1 : p.rootSet ℂ ⊆ {z : ℂ | z.re < 0} := by
    intro z h'
    rw [Polynomial.mem_rootSet,Polynomial.coe_aeval_eq_eval] at h'
    exact lt_of_not_ge (fun hge => hz z hge h'.2)
  have h2 := convexHull_min h1 (convex_halfSpace_lt (Complex.reLm.isLinear) 0)
    (Polynomial.rootSet_derivative_subset_convexHull_rootSet hd h0)
  exact lt_irrefl (0:ℝ) h2

private def good (A : Square n ℂ) : Prop :=
  ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re

private lemma complex_quad (A : Square n ℝ) (hA : A.IsHermitian) (x : Fin n → ℂ) :
    star x ⬝ᵥ cplx A *ᵥ x =
      (((Complex.re ∘ x) ⬝ᵥ A *ᵥ (Complex.re ∘ x) +
        (Complex.im ∘ x) ⬝ᵥ A *ᵥ (Complex.im ∘ x) : ℝ) : ℂ) := by
  have h (i j : Fin n) : cplx A i j = (A i j : ℂ) := rfl
  apply Complex.ext
  · simp only [dotProduct,mulVec,mul_sum,Complex.re_sum,Complex.ofReal_re,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [h,Complex.mul_re,Complex.mul_im]
  have hs : (Complex.re ∘ x) ⬝ᵥ A *ᵥ (Complex.im ∘ x) =
      (Complex.im ∘ x) ⬝ᵥ A *ᵥ (Complex.re ∘ x) := by
    rw [dotProduct_mulVec,← mulVec_transpose,← conjTranspose_eq_transpose_of_trivial,
      hA.eq,dotProduct_comm]
  rw [Complex.ofReal_im,← sub_eq_zero.mpr hs]
  simp only [dotProduct,mulVec,mul_sum,Complex.im_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [h,Complex.mul_re,Complex.mul_im]
  ring

private lemma good_real {A : Square n ℝ} (hA : A.PosDef) : good (cplx A) := by
  intro x hx
  rw [complex_quad A hA.isHermitian,Complex.ofReal_re]
  by_cases h : (Complex.re ∘ x) = 0
  · have hi : (Complex.im ∘ x) ≠ 0 := by
      intro hh
      apply hx
      exact funext fun i => Complex.ext (congrFun h i) (congrFun hh i)
    rw [h,zero_dotProduct,zero_add]
    simpa using hA.dotProduct_mulVec_pos hi
  apply add_pos_of_pos_of_nonneg
  · simpa using hA.dotProduct_mulVec_pos h
  · simpa using hA.posSemidef.dotProduct_mulVec_nonneg (Complex.im ∘ x)

private lemma good_add {A : Square n ℂ} (hA : good A) {P : Square n ℝ}
    (hP : P.PosDef) {z : ℂ} (hz : 0 ≤ z.re) : good (A + z • cplx P) := by
  intro x hx
  have h := good_real hP x hx
  rw [complex_quad P hP.isHermitian,Complex.ofReal_re] at h
  rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    complex_quad P hP.isHermitian,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact add_pos_of_pos_of_nonneg (hA x hx) (mul_nonneg hz h.le)

private lemma good_det {A : Square n ℂ} (hA : good A) : A.det ≠ 0 := by
  intro h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h' := hA x hx
  simp [he] at h'

private noncomputable def fillSlots (P : Fin n → Square n ℝ) (S : Finset (Fin n))
    (A : Square n ℂ) := fun j => if j ∈ S then cplx (P j) else A

private lemma mixed_stable (P : Fin n → Square n ℝ) (hP : ∀ i, (P i).PosDef)
    (S : Finset (Fin n)) (A : Square n ℂ) (hA : good A) :
    mix (fillSlots P S A) ≠ 0 := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have h : fillSlots P ∅ A = fun _ => A := by funext j; simp [fillSlots]
    rw [h,mix_same]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (good_det hA)
  | @insert i S hi ih =>
    let F := fillSlots P S A
    let G := fun _ : Fin n => cplx (P i)
    let T := univ \ S
    obtain ⟨p,hp,hd,hl,he⟩ := perturb_poly F G T
    have h0 : (fun j => if j ∈ T then G j else F j) = fillSlots P S (cplx (P i)) := by
      funext j
      by_cases hj : j ∈ S <;> simp [T,F,G,fillSlots,hj]
    rw [h0] at hl
    have hlead : p.coeff T.card ≠ 0 := hl ▸ ih _ (good_real (hP i))
    have hdeg : 0 < p.natDegree :=
      (card_pos.mpr (show T.Nonempty from ⟨i,by simp [T,hi]⟩)).trans_le
        (Polynomial.le_natDegree_of_ne_zero hlead)
    have hz (z : ℂ) (hz : 0 ≤ z.re) : p.eval z ≠ 0 := by
      have h : perturb F G T z = fillSlots P S (A + z • cplx (P i)) := by
        funext j
        by_cases hj : j ∈ S <;> simp [perturb,T,F,G,fillSlots,hj]
      rw [hp,h]
      exact ih _ (good_add hA (hP i) hz)
    intro h
    apply derivative_ne hdeg hz
    rw [he]
    apply sum_eq_zero
    intro j hj
    have hj' := (mem_sdiff.mp hj).2
    have hs : Function.update F j (G j) =
        (fillSlots P (insert i S) A) ∘ Equiv.swap i j := by
      funext k
      by_cases he : k = j
      · subst k
        simp [G,fillSlots]
      by_cases he' : k = i
      · subst k
        simp [F,fillSlots,hi,hj',he,Ne.symm he]
      simp [Function.update_of_ne he,F,fillSlots,Equiv.swap_apply_of_ne_of_ne he' he,he']
    rw [hs,mix_reindex,h]

private lemma mix_ne_zero (P : Fin n → Square n ℝ) (hP : ∀ i, (P i).PosDef) :
    mix P ≠ 0 := by
  have h := mixed_stable P hP univ _ (good_real (Matrix.PosDef.one (n := Fin n)))
  have he : fillSlots P univ (cplx 1) = fun i => cplx (P i) := by
    funext j
    simp [fillSlots]
  rw [he,cplx_mix] at h
  exact fun hz => h (by rw [hz];simp)

private lemma mix_cont : Continuous (fun F : Fin n → Square n ℝ => mix F) := by
  unfold mix
  apply continuous_finsetSum
  intro σ _
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (σ i)))

private lemma strict_sign (P : Fin n → Square n ℝ) (hP : ∀ i, (P i).PosDef) :
    0 < mix P := by
  let g : ℝ → Fin n → Square n ℝ := fun t i => (1-t) • (1:Square n ℝ) + t • (P i)
  have hc : Continuous fun t => mix (g t) := by
    apply mix_cont.comp
    apply continuous_pi
    intro i
    unfold g
    fun_prop
  have h0 : 0 < mix (g 0) := by
    rw [show g 0 = fun _ => 1 by funext i; simp [g],mix_same,det_one,mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h1 : mix (g 1) = mix P := by
    rw [show g 1 = P by funext i; simp [g]]
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show 0 ∈ Set.Icc (mix (g 1)) (mix (g 0)) from ⟨h1.trans_le h,h0.le⟩)
  refine mix_ne_zero (g t) ?_ he
  intro i
  rcases ht.1.eq_or_lt with ht0|ht0
  · subst t
    simpa [g] using (Matrix.PosDef.one (n := Fin n) (R := ℝ))
  exact Matrix.PosDef.posSemidef_add
    (Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr ht.2)) ((hP i).smul ht0)

private lemma weak_sign (P : Fin n → Square n ℝ) (hP : ∀ i, (P i).PosSemidef) :
    0 ≤ mix P := by
  let g : ℝ → Fin n → Square n ℝ := fun t i => P i + t • (1:Square n ℝ)
  have hc : Continuous fun t => mix (g t) := by
    apply mix_cont.comp
    unfold g
    fun_prop
  have h : 0 ≤ mix (g 0) := by
    apply ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (strict_sign _ (fun i =>
      Matrix.PosDef.posSemidef_add (hP i) (Matrix.PosDef.one.smul (show 0 < t from ht)))).le
  exact (show g 0 = P by funext i; simp [g]) ▸ h

private abbrev Mat (m : ℕ) (R : Type) := Square (m+2) R

private def pack (P : Fin m → Mat m R) (X Y : Mat m R) : Fin (m+2) → Mat m R :=
  Fin.cons X (Fin.cons Y P)

private noncomputable def form (P : Fin m → Mat m R) (X Y : Mat m R) :=
  mix (pack P X Y)

private lemma pack_pd (P : Fin m → Mat m ℝ) {X Y : Mat m ℝ}
    (hP : ∀ i, (P i).PosDef) (hX : X.PosDef) (hY : Y.PosDef) :
    ∀ i, (pack P X Y i).PosDef := by
  intro i
  cases i using Fin.cases with
  | zero => exact hX
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hY
    | succ i => exact hP i

private lemma form_sign (P : Fin m → Mat m ℝ) {X Y : Mat m ℝ}
    (hP : ∀ i, (P i).PosSemidef) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ form P X Y := by
  apply weak_sign
  intro i
  cases i using Fin.cases with
  | zero => exact hX
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hY
    | succ i => exact hP i

private lemma form_symm (P : Fin m → Mat m R) (X Y : Mat m R) :
    form P X Y = form P Y X := by
  let τ := Equiv.swap (0:Fin (m+2)) (Fin.succ 0)
  have he : pack P X Y ∘ τ = pack P Y X := by
    funext i
    cases i using Fin.cases with
    | zero => simp [τ,pack]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [τ,pack]
      | succ i =>
        rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (show i.succ.succ ≠ Fin.succ 0 from fun h => Fin.succ_ne_zero i (Fin.succ_inj.mp h))]
        rfl
  unfold form
  rw [← he,mix_reindex]

private lemma form_linear (P : Fin m → Mat m R) (X Y Z : Mat m R) (a : R) :
    form P (X+a • Y) Z = form P X Z + a*form P Y Z := by
  have he (B : Mat m R) : Function.update (pack P X Z) 0 B = pack P B Z := by
    funext i
    cases i using Fin.cases <;> simp [pack]
  unfold form
  simpa only [he] using mix_linear (pack P X Z) 0 X Y a

private lemma form_linear' (P : Fin m → Mat m R) (X Y Z : Mat m R) (a : R) :
    form P Z (X+a • Y) = form P Z X + a*form P Z Y := by
  rw [form_symm,form_linear,form_symm P X,form_symm P Y]

private lemma form_complex (P : Fin m → Mat m ℝ) (X Y : Mat m ℝ) :
    form (fun i => cplx (P i)) (cplx X) (cplx Y) = ((form P X Y : ℝ) : ℂ) := by
  unfold form
  rw [← cplx_mix]
  apply congrArg mix
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases <;> rfl

private lemma form_ne {P : Fin m → Mat m ℝ} (hP : ∀ i, (P i).PosDef)
    {A : Mat m ℂ} (hA : good A) :
    form (fun i => cplx (P i)) A A ≠ 0 := by
  let S : Finset (Fin (m+2)) := univ.filter fun i => 2 ≤ i.val
  let F := pack P 1 1
  have he : fillSlots F S A = pack (fun i => cplx (P i)) A A := by
    funext i
    cases i using Fin.cases with
    | zero => simp [fillSlots,S,pack]
    | succ i =>
      cases i using Fin.cases <;> simp [fillSlots,S,F,pack]
  unfold form
  rw [← he]
  exact mixed_stable F (pack_pd _ hP Matrix.PosDef.one Matrix.PosDef.one) _ _ hA

private lemma form_cont (X Y : Mat m ℝ) :
    Continuous (fun P : Fin m → Mat m ℝ => form P X Y) := by
  apply mix_cont.comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i

private lemma form_add (P : Fin m → Mat m R) (X Y Z : Mat m R) :
    form P (X+Y) Z = form P X Z + form P Y Z := by
  simpa using form_linear P X Y Z 1

private lemma form_zero (P : Fin m → Mat m R) (Z : Mat m R) : form P 0 Z = 0 := by
  have h := form_add P 0 0 Z
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private lemma form_scale (P : Fin m → Mat m R) (Y Z : Mat m R) (a : R) :
    form P (a • Y) Z = a*form P Y Z := by
  simpa only [zero_add,form_zero] using form_linear P 0 Y Z a

private lemma form_scale' (P : Fin m → Mat m R) (Y Z : Mat m R) (a : R) :
    form P Z (a • Y) = a*form P Z Y := by rw [form_symm,form_scale,form_symm P Y]

private lemma root_good {X : Mat m ℝ} (hX : X.IsHermitian) (a b r : ℝ) (hr : 0 < r) :
    good (((a:ℂ) * Complex.I) • cplx X +
      ((r:ℂ)-(b:ℂ)*Complex.I) • cplx (1:Mat m ℝ)) := by
  intro x hx
  have hp := good_real (Matrix.PosDef.one (n := Fin (m+2))) x hx
  rw [complex_quad _ Matrix.isHermitian_one,Complex.ofReal_re] at hp
  rw [add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul,
    complex_quad _ hX,complex_quad _ Matrix.isHermitian_one]
  simpa [Complex.mul_re,Complex.mul_im] using mul_pos hr hp

private lemma strict_AF {P : Fin m → Mat m ℝ} (hP : ∀ i, (P i).PosDef)
    {X : Mat m ℝ} (hX : X.IsHermitian) :
    form P 1 1 * form P X X ≤ (form P X 1)^2 := by
  let a := form P 1 1
  let b := form P X 1
  let c := form P X X
  change a*c ≤ b^2
  by_contra! h
  let r := Real.sqrt (a*c - b^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have hr2 : (r:ℂ)^2 = (a:ℂ)*c - (b:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (sub_nonneg.mpr h.le))
  apply form_ne hP (root_good hX a b r hr)
  rw [form_linear,form_scale,form_linear',form_linear',
    form_scale',form_scale',form_complex,form_complex,form_complex,form_complex,
    form_symm P 1 X]
  calc
    _ = (a:ℂ)*((r:ℂ)^2 + Complex.I^2*((a:ℂ)*c-(b:ℂ)^2)) := by
      unfold a b c
      ring
    _ = 0 := by rw [Complex.I_sq,hr2]; ring

private lemma weak_AF {P : Fin m → Mat m ℝ} (hP : ∀ i, (P i).PosSemidef)
    {X : Mat m ℝ} (hX : X.IsHermitian) :
    form P 1 1 * form P X X ≤ (form P X 1)^2 := by
  let g : ℝ → Fin m → Mat m ℝ := fun t i => P i + t • (1:Mat m ℝ)
  have hg : Continuous g := by unfold g; fun_prop
  have h := (((form_cont 1 1).mul (form_cont X X)).sub
    ((form_cont X 1).pow 2)).comp hg
  have hle : form (g 0) 1 1 * form (g 0) X X - (form (g 0) X 1)^2 ≤ 0 := by
    apply le_of_tendsto (h.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonpos.mpr (strict_AF (P := g t) (fun i =>
      Matrix.PosDef.posSemidef_add (hP i) (Matrix.PosDef.one.smul (show 0 < t from ht))) hX)
  rw [show g 0 = P by funext i; simp [g]] at hle
  exact sub_nonpos.mp hle

private lemma shift_psd {X : Square n ℝ} (hX : X.IsHermitian) :
    ∃ c : ℝ, (c • (1:Square n ℝ) - X).PosSemidef := by
  obtain ⟨c,hc⟩ := (Set.finite_range hX.eigenvalues).bddAbove
  let U := hX.eigenvectorUnitary
  have hp : (Matrix.diagonal (fun i => c - hX.eigenvalues i)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hc (Set.mem_range_self i)))
  have hq := hp.mul_mul_conjTranspose_same (U : Square n ℝ)
  have hd : Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Square n ℝ) := by
    ext i j
    simp [Matrix.diagonal_apply,Matrix.one_apply]
  have hs : (U : Square n ℝ) * Matrix.diagonal hX.eigenvalues * star (U : Square n ℝ) =
      X := by
    simpa [Unitary.conjStarAlgAut_apply,U] using hX.spectral_theorem.symm
  have he : Matrix.diagonal (fun i => c-hX.eigenvalues i) =
      Matrix.diagonal (fun _ : Fin n => c) - Matrix.diagonal hX.eigenvalues :=
    (Matrix.diagonal_sub _ _).symm
  rw [he,hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,← Matrix.star_eq_conjTranspose,hs,
    ← Unitary.coe_star,Unitary.coe_mul_star_self] at hq
  exact ⟨c,hq⟩

private lemma form_sub (P : Fin m → Mat m ℝ) (X Y Z : Mat m ℝ) :
    form P (X-Y) Z = form P X Z - form P Y Z := by
  simpa [sub_eq_add_neg] using form_linear P X Y Z (-1)

private lemma vanishing {P : Fin m → Mat m ℝ} (hP : ∀ i, (P i).PosSemidef)
    {B : Mat m ℝ} (hb : B.PosSemidef) (h0 : form P 1 B = 0)
    {X : Mat m ℝ} (hx : X.IsHermitian) : form P X B = 0 := by
  obtain ⟨c,hc⟩ := shift_psd hx
  obtain ⟨d,hd⟩ := shift_psd hx.neg
  rw [sub_neg_eq_add] at hd
  have h1 := form_sign P hP hc hb
  have h2 := form_sign P hP hd hb
  rw [form_sub,form_scale,h0] at h1
  rw [form_add,form_scale,h0] at h2
  linarith

private lemma form_positive {P : Fin m → Mat m ℝ} (hP : ∀ i, (P i).PosSemidef)
    {X Y : Mat m ℝ} (hx : X.IsHermitian) (hy : Y.IsHermitian) (h : form P X Y ≠ 0) :
    0 < form P 1 1 := by
  have hI := (Matrix.PosDef.one (n := Fin (m+2)) (R := ℝ)).posSemidef
  apply lt_of_le_of_ne (form_sign P hP hI hI)
  intro he
  have h0 := vanishing hP hI he.symm hx
  obtain ⟨c,hc⟩ := shift_psd hy
  have h1 := vanishing hP hI he.symm hc.isHermitian
  rw [form_symm] at h1
  have h2 := vanishing hP hc h1 hx
  rw [form_symm,form_sub,form_scale,form_symm P 1,h0,form_symm P Y] at h2
  exact h (by linarith)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

private lemma proof_spectrum (hA : A.IsHermitian) (p : ι → ℝ) (hpos : 0 < p ⬝ᵥ A *ᵥ p)
    (b : ι → ℝ) (hn : ∀ x : ι → ℝ, x ⬝ᵥ b = 0 → x ⬝ᵥ A *ᵥ x ≤ 0) :
    ExactlyOnePosEig A := by
  let U := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hu : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  let c := b ᵥ* U
  have hn' (u : ι → ℝ) (hz : c ⬝ᵥ u = 0) (hs : ∀ i, u i ≠ 0 → 0 < hA.eigenvalues i) :
      u = 0 := by
    have h := hn (U *ᵥ u) (by rw [dotProduct_comm,Matrix.dotProduct_mulVec]; exact hz)
    rw [quad_eq hA] at h
    change (∑ i, hA.eigenvalues i * (Uᵀ *ᵥ U *ᵥ u) i * (Uᵀ *ᵥ U *ᵥ u) i) ≤ 0 at h
    rw [mulVec_mulVec,hu,one_mulVec] at h
    have hf (i : ι) : 0 ≤ hA.eigenvalues i*u i*u i := by
      by_cases hi : u i = 0
      · simp [hi]
      rw [mul_assoc]
      exact mul_nonneg (hs i hi).le (mul_self_nonneg _)
    funext i
    by_contra hne
    exact (not_lt_of_ge h) (sum_pos' (fun i _ => hf i)
      ⟨i,mem_univ _,by rw [mul_assoc]; exact mul_pos (hs i hne) (mul_self_pos.mpr hne)⟩)
  have hne (i : ι) (hi : 0 < hA.eigenvalues i) : c i ≠ 0 := by
    intro hz
    have h := hn' (Pi.single i 1) (by simp [hz]) (by
      intro j hj
      by_cases hj' : j = i
      · exact hj' ▸ hi
      · simp [hj'] at hj)
    simpa using congrFun h i
  obtain ⟨i,hi⟩ : ∃ i, 0 < hA.eigenvalues i := by
    by_contra! hh
    rw [quad_eq hA] at hpos
    apply hpos.not_ge
    exact sum_nonpos fun i _ => by
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (hh i) (mul_self_nonneg _)
  refine ⟨hA,card_eq_one.mpr ⟨i,?_⟩⟩
  ext j
  rw [mem_filter,mem_singleton,and_iff_right (mem_univ _)]
  refine ⟨?_,fun h => h ▸ hi⟩
  intro hj
  by_contra hji
  have h := hn' (Pi.single i (c j) - Pi.single j (c i))
    (by rw [dotProduct_sub]; simp [mul_comm]) (by
      intro k hk
      by_cases hki : k = i
      · exact hki ▸ hi
      by_cases hkj : k = j
      · exact hkj ▸ hj
      simp [hki,hkj] at hk)
  apply hne i hi
  simpa [hji] using congrFun h j

private noncomputable def formLinear (P : Fin m → Mat m ℝ) (Y : Mat m ℝ) :
    symmSub (m+2) →ₗ[ℝ] ℝ where
  toFun X := form P X.val Y
  map_add' X Z := form_add P X.val Z.val Y
  map_smul' a X := form_scale P X.val Y a

private noncomputable def total (b : Module.Basis ι ℝ (symmSub (m+2))) (x : ι → ℝ) :
    symmSub (m+2) := ∑ i, x i • b i

omit [DecidableEq ι] in
private lemma expand (P : Fin m → Mat m ℝ) (b : Module.Basis ι ℝ (symmSub (m+2)))
    (x : ι → ℝ) (Y : Mat m ℝ) :
    form P (total b x).val Y = ∑ i, x i * form P (b i).val Y := by
  change formLinear P Y (∑ i, x i • b i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

omit [DecidableEq ι] in
private lemma represent (P : Fin m → Mat m ℝ) (b : Module.Basis ι ℝ (symmSub (m+2)))
    (ha : ∀ i j, A i j = form P (b i).val (b j).val) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = form P (total b x).val (total b y).val := by
  rw [expand]
  refine sum_congr rfl fun i _ => ?_
  rw [form_symm,expand]
  apply congrArg (x i * ·)
  refine sum_congr rfl fun j _ => ?_
  change A i j * y j = _
  rw [ha,form_symm,mul_comm]

omit [DecidableEq ι] in
private lemma total_symm (b : Module.Basis ι ℝ (symmSub (m+2))) (x : ι → ℝ) :
    (total b x).val.IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (total b x).property

theorem prove_claim_1 : Audit.A3515.claim_1 := by
  intro m P hP h ι _ _ b A ha hs
  obtain ⟨X,Y,hxy⟩ := h
  have hx : X.val.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    exact X.property
  have hy : Y.val.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Y.property
  have hp := form_positive hP hx hy hxy
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  let I : symmSub (m+2) := ⟨1,show Matrix.IsSymm (1:Mat m ℝ) from Matrix.isSymm_one⟩
  let p := fun i => b.repr I i
  have hi : (total b p).val = 1 := congrArg Subtype.val (b.sum_repr I)
  have he : ∀ i j, A i j = form P (b i).val (b j).val := ha
  apply proof_spectrum hA p _ (A *ᵥ p)
  · intro x hx
    rw [represent P b he,hi] at hx
    rw [represent P b he]
    have h0 := weak_AF hP (total_symm b x)
    rw [hx,zero_pow (by decide : 2 ≠ 0)] at h0
    exact nonpos_of_mul_nonpos_right h0 hp
  · rwa [represent P b he,hi]

end Sub.S8474
