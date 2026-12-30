import Mathlib
import Audit.A3370

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11051

open Audit.A3370 Finset Filter Topology Matrix
open scoped Classical Matrix

noncomputable def jwExp {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary.val * Matrix.diagonal (fun i => Real.exp (h.eigenvalues i))) *
      h.eigenvectorUnitary.val.transpose
  else 0

def jwPSD {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ dotProduct x (A.mulVec x)

def jwContract {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  A.IsHermitian ∧ jwPSD A ∧ jwPSD (A - A*A)


noncomputable def jzMass {α : Type} [Fintype α] (τ : ℝ) (Ω : Finset α) :=
  τ ^ Ω.card * (1-τ)^(Fintype.card α - Ω.card)

def jzOk {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (μ h : ℝ) : Prop :=
  ∀ x : ι → ℝ, (μ-h) * dotProduct x x ≤ dotProduct x (A.mulVec x) ∧
    dotProduct x (A.mulVec x) ≤ (μ+h) * dotProduct x x

theorem jwSpec {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : A.IsHermitian) :
    let U := ha.eigenvectorUnitary.val
    Uᵀ*U = 1 ∧ U*Uᵀ = 1 ∧ A = U * diagonal ha.eigenvalues * Uᵀ ∧
      jwExp A = U * diagonal (fun i => Real.exp (ha.eigenvalues i)) * Uᵀ := by
  intro U
  refine ⟨?_,?_,?_,by simp only [jwExp, dite_eq_left ha, U]⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using ha.eigenvectorUnitary.property.1
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using ha.eigenvectorUnitary.property.2
  · simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using ha.spectral_theorem

theorem jwEval {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : A.IsHermitian) :
    (jwExp A).trace = ∑ i, Real.exp (ha.eigenvalues i) := by
  obtain ⟨hu,_,_,he⟩ := jwSpec A ha
  rw [he, trace_mul_cycle, hu, one_mul, trace_diagonal]

theorem jwPos {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    0 ≤ (jwExp A).trace := by
  by_cases ha : A.IsHermitian
  · rw [jwEval A ha]
    exact sum_nonneg fun i _ => (Real.exp_pos _).le
  rw [jwExp, dite_eq_right ha, trace_zero]

theorem jwInit {ι : Type} [Fintype ι] [DecidableEq ι] :
    (jwExp (0 : Matrix ι ι ℝ)).trace = Fintype.card ι := by
  have ha : (0 : Matrix ι ι ℝ).IsHermitian := isHermitian_zero
  obtain ⟨hu,_,he,_⟩ := jwSpec _ ha
  have hz := congrArg (fun X : Matrix ι ι ℝ => ha.eigenvectorUnitary.valᵀ*X*ha.eigenvectorUnitary.val) he
  rw [mul_zero, zero_mul, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one] at hz
  have hev (i : ι) : ha.eigenvalues i = 0 := by
    simpa using congrFun (congrFun hz.symm i) i
  rw [jwEval _ ha]
  simp [hev]

theorem jwDiag {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (d : ι → ℝ) (x : ι → ℝ) :
    dotProduct x ((U * diagonal d * Uᵀ).mulVec x) =
      ∑ i, d i * (Uᵀ.mulVec x i)^2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem jwLast {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : A.IsHermitian) (t b : ℝ) (ht : 0 < t)
    (h : (jwExp (t • A)).trace < Real.exp (t*b)) :
    ∀ x : ι → ℝ, dotProduct x (A.mulVec x) ≤ b * dotProduct x x := by
  intro x
  have htA := ha.smul (show IsSelfAdjoint t from by simp [IsSelfAdjoint])
  obtain ⟨_,hu,he,_⟩ := jwSpec _ htA
  let U := htA.eigenvectorUnitary.val
  rw [jwEval _ htA] at h
  have hu' : dotProduct x x = ∑ i, (Uᵀ.mulVec x i)^2 := by
    have hx := jwDiag U (fun _ => 1) x
    simpa only [diagonal_one, mul_one, show U*Uᵀ = 1 from hu, one_mulVec, one_mul] using hx
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = dotProduct x ((t • A).mulVec x) := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = ∑ i, htA.eigenvalues i * (Uᵀ.mulVec x i)^2 :=
      (congrArg (fun M : Matrix ι ι ℝ => dotProduct x (M.mulVec x)) he).trans (jwDiag _ _ _)
    _ ≤ ∑ i, (t*b) * (Uᵀ.mulVec x i)^2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Real.exp_le_exp.mp ((single_le_sum (f := fun i => Real.exp (htA.eigenvalues i))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ i)).trans h.le)
    _ = _ := by rw [← mul_sum, ← hu', mul_assoc]

theorem jwTestPos {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z A : Matrix ι ι ℝ) (hz : jwPSD Z) (ha : A.IsHermitian) :
    0 ≤ (Z * jwExp A).trace := by
  obtain ⟨_,_,_,he⟩ := jwSpec A ha
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc]
  apply sum_nonneg
  intro i _
  rw [diag_apply, mul_diagonal]
  refine mul_nonneg ?_ (Real.exp_pos _).le
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact hz (fun j => ha.eigenvectorUnitary.val j i)

theorem jzTrExp (x y : ℝ) (hxy : y ≤ x) :
    2 * (Real.exp x - Real.exp y) ≤ (x-y) * (Real.exp x + Real.exp y) := by
  let f := fun z : ℝ => (z-2) * Real.exp z + (z+2)
  have hf (z : ℝ) : HasDerivAt f ((z-1)*Real.exp z + 1) z := by
    have hd := (((hasDerivAt_id' z).sub_const 2).mul (Real.hasDerivAt_exp z)).add
      ((hasDerivAt_id' z).add_const 2)
    convert hd using 1
    ring
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun z => (hf z).differentiableAt) (fun z => ?_)
    rw [(hf z).deriv]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith only [h]
  have h := mul_le_mul_of_nonneg_right (hm (sub_nonneg.mpr hxy)) (Real.exp_pos y).le
  unfold f at h
  rw [Real.exp_zero, add_mul _ (x-y+2), mul_assoc _ (Real.exp (x-y)),
    ← Real.exp_add, sub_add_cancel] at h
  linarith only [h]

theorem jzTrScalar (x y w : ℝ) :
    w * (Real.exp x * w - w * Real.exp y) ≤ ((x-y) * w) * (Real.exp x * w) ∧
    2 * (((x-y) * w) * (Real.exp x * w - w * Real.exp y)) ≤
      ((x-y) * w) * (Real.exp x * ((x-y) * w) + ((x-y) * w) * Real.exp y) := by
  have h (u v : ℝ) : Real.exp u - Real.exp v ≤ (u-v)*Real.exp u := by
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, sub_add_cancel] at ht
    linarith only [ht]
  have hs : 2*((x-y)*(Real.exp x - Real.exp y)) ≤ (x-y)^2*(Real.exp x + Real.exp y) := by
    rcases le_total y x with hxy | hxy
    · linarith only [mul_le_mul_of_nonneg_left (jzTrExp x y hxy) (sub_nonneg.mpr hxy)]
    · linarith only [mul_le_mul_of_nonneg_left (jzTrExp y x hxy) (sub_nonneg.mpr hxy)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (h x y) (sq_nonneg w)]
  · linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg w)]

theorem jzTrBasis {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (x : ι → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      A = U * diagonal x * Uᵀ ∧ jwExp A = U * diagonal (fun i => Real.exp (x i)) * Uᵀ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := jwSpec A ha
  exact ⟨ha.eigenvectorUnitary.val, ha.eigenvalues, h₂, h₁, h₃, h₄⟩

theorem jzTrProd {ι : Type} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℝ)
    (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) (A : Matrix ι ι ℝ) (ha : Aᵀ = A)
    (B : Matrix ι ι ℝ) :
    (A*B).trace = ∑ i, ∑ j, (Uᵀ*A*V) i j * (Uᵀ*B*V) i j := by
  calc
    _ = ((Uᵀ*B*V) * (Uᵀ*A*V)ᵀ).trace := by
      rw [transpose_mul, transpose_mul, transpose_transpose, ha,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Uᵀ*B) V, hv, Matrix.mul_one,
        ← Matrix.mul_assoc, trace_mul_comm _ U, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
        hu, Matrix.one_mul, trace_mul_comm B A]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem jzTrTrace {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℝ)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    (jwExp X).trace ≤ (jwExp Y).trace + ((X-Y) * jwExp X).trace ∧
    2 * ((X-Y)*(jwExp X - jwExp Y)).trace ≤
      (((X-Y)*(X-Y))*(jwExp X + jwExp Y)).trace := by
  obtain ⟨U, x, hu, hu', hX, hE⟩ := jzTrBasis X hx
  obtain ⟨V, y, hv, hv', hY, hF⟩ := jzTrBasis Y hy
  let D := X-Y
  let E := jwExp X
  let F := jwExp Y
  let W := Uᵀ * V
  change E.trace ≤ F.trace + (D*E).trace ∧ 2 * (D*(E-F)).trace ≤ (D*D*(E+F)).trace
  have hsym : Dᵀ = D := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hx.sub hy).eq
  have left (A B : Matrix ι ι ℝ) (ha : A = U*B*Uᵀ) : Uᵀ*A = B*Uᵀ := by
    rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul]
  have right (A B : Matrix ι ι ℝ) (ha : A = V*B*Vᵀ) : A*V = V*B := by
    rw [ha, Matrix.mul_assoc (V*B), hv', Matrix.mul_one]
  have hD (i j) : (Uᵀ*D*V) i j = (x i - y j) * W i j := by
    rw [show D = X-Y from rfl, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
      left X _ hX, Matrix.mul_assoc (diagonal x), diagonal_mul,
      Matrix.mul_assoc Uᵀ Y, right Y _ hY, ← Matrix.mul_assoc Uᵀ V, mul_diagonal]
    unfold W
    ring
  have hEv (i j) : (Uᵀ*E*V) i j = Real.exp (x i) * W i j := by
    rw [left E _ hE, Matrix.mul_assoc, diagonal_mul]
  have hDiff (i j) : (Uᵀ*(E-F)*V) i j =
      Real.exp (x i) * W i j - W i j * Real.exp (y j) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hEv, Matrix.mul_assoc Uᵀ F,
      right F _ hF, ← Matrix.mul_assoc Uᵀ V, mul_diagonal]
  have hSum (i j) : (Uᵀ*(E*D+D*F)*V) i j =
      Real.exp (x i) * ((x i - y j) * W i j) + ((x i - y j) * W i j) * Real.exp (y j) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, ← Matrix.mul_assoc Uᵀ E, left E _ hE,
      Matrix.mul_assoc (diagonal _), Matrix.mul_assoc (diagonal _), diagonal_mul,
      Matrix.mul_assoc Uᵀ (D*F), Matrix.mul_assoc D F, right F _ hF,
      ← Matrix.mul_assoc D V, ← Matrix.mul_assoc Uᵀ (D*V), mul_diagonal,
      ← Matrix.mul_assoc Uᵀ D, hD]
  have hid (A : Matrix ι ι ℝ) : A.trace = ∑ i, ∑ j, W i j * (Uᵀ*A*V) i j := by
    simpa only [Matrix.one_mul, Matrix.mul_one] using
      jzTrProd U V hu hv 1 transpose_one A
  have htr := jzTrProd U V hu hv D hsym
  constructor
  · rw [← sub_le_iff_le_add', ← trace_sub, hid, htr]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hDiff, hD, hEv]
    exact (jzTrScalar (x i) (y j) (W i j)).1
  · have hcyc : (D*D*(E+F)).trace = (D*(E*D+D*F)).trace := by
      rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, ← Matrix.mul_assoc D E,
        trace_mul_cycle D E D, Matrix.mul_assoc D D F]
    rw [hcyc, htr, htr, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [hDiff, hD, hSum]
    exact (jzTrScalar (x i) (y j) (W i j)).2

theorem jzTangent {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℝ)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    (jwExp X).trace ≤ (jwExp Y).trace + ((X-Y) * jwExp X).trace := by
  exact (jzTrTrace X Y hx hy).1

theorem jzTrGrowth {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hy : Y.IsHermitian) (hz : jwContract Z)
    (t c : ℝ) (ht : t < 2) (hc : 2 ≤ c*(2-t)) :
    (jwExp (Y + t • Z)).trace ≤
      (jwExp Y).trace + (t+c*t^2) * (Z * jwExp Y).trace ∧
    t * (Z * jwExp (Y + t • Z)).trace ≤ (t+c*t^2) * (Z * jwExp Y).trace := by
  let X := Y + t • Z
  have hx : X.IsHermitian := hy.add (hz.1.smul (by simp [IsSelfAdjoint]))
  have hX : X-Y = t • Z := by simp [X]
  obtain ⟨ha,hb⟩ := jzTrTrace X Y hx hy
  rw [hX, smul_mul_assoc, trace_smul, smul_eq_mul] at ha
  rw [hX, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, smul_mul_assoc, trace_smul, smul_eq_mul,
    mul_sub, trace_sub, mul_add, trace_add] at hb
  have hu := jwTestPos _ X hz.2.2 hx
  have hv := jwTestPos _ Y hz.2.2 hy
  rw [sub_mul, trace_sub] at hu hv
  have h0 := jwTestPos _ Y hz.2.1 hy
  have hw : 2*t*((Z*jwExp X).trace-(Z*jwExp Y).trace) ≤
      t^2*((Z*jwExp X).trace+(Z*jwExp Y).trace) := by
    linarith only [hb, mul_nonneg (sq_nonneg t) (add_nonneg hu hv)]
  have hd : t * (Z * jwExp X).trace ≤ (t+c*t^2) * (Z * jwExp Y).trace := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
    linarith only [hw, mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg t) h0)]
  exact ⟨ha.trans (add_le_add_right hd _), hd⟩

theorem jzTrDouble {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hy : Y.IsHermitian) (hz : jwContract Z)
    (s k c : ℝ) (hs : 0 ≤ s) (hs' : s < 2) (hk : 0 ≤ k)
    (hc : 2 ≤ c*(2-s)) (hkc : 2*k+c+k*c*s ≤ 4)
    (hstep : ∀ A : Matrix ι ι ℝ, A.IsHermitian →
      (jwExp (A + s • Z)).trace ≤
        (jwExp A).trace + (s+k*s^2) * (Z * jwExp A).trace) :
    (jwExp (Y + (s+s) • Z)).trace ≤
      (jwExp Y).trace + ((s+s)+(s+s)^2) * (Z * jwExp Y).trace := by
  have hm : (Y + s • Z).IsHermitian := hy.add (hz.1.smul (by simp [IsSelfAdjoint]))
  have hf := hstep Y hy
  have hg := hstep _ hm
  have h0 := jwTestPos _ Y hz.2.1 hy
  have h₁ := mul_le_mul_of_nonneg_left (jzTrGrowth Y Z hy hz s c hs' hc).2
    (show 0 ≤ 1 + k*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hkc (mul_nonneg (sq_nonneg s) h0)
  rw [add_smul, ← add_assoc]
  linarith only [hf, hg, h₁, h₂]

theorem jzStep {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hy : Y.IsHermitian) (hz : jwContract Z)
    (t : ℝ) (ht : |t| ≤ 1) :
    (jwExp (Y + t • Z)).trace ≤
      (jwExp Y).trace + (t+t^2) * (Z * jwExp Y).trace := by
  rcases le_total t 0 with hn | hp
  · simpa only [one_mul] using (jzTrGrowth Y Z hy hz t 1 (by linarith) (by linarith)).1
  have ht1 := (abs_le.mp ht).2
  have half (A : Matrix ι ι ℝ) (ha : A.IsHermitian) :
      (jwExp (A + (t/2) • Z)).trace ≤
        (jwExp A).trace + (t/2+1*(t/2)^2) * (Z * jwExp A).trace := by
    rw [one_mul, show t/2 = t/4 + t/4 by ring]
    refine jzTrDouble A Z ha hz (t/4) (6/5) (6/5) (by positivity)
      (by linarith) (by norm_num) (by linarith) (by linarith) ?_
    intro B hB
    exact (jzTrGrowth B Z hB hz (t/4) (6/5) (by linarith) (by linarith)).1
  have h := jzTrDouble Y Z hy hz (t/2) 1 (4/3) (by positivity)
    (by linarith) (by norm_num) (by linarith) (by linarith) half
  rwa [show t/2 + t/2 = t by ring] at h

theorem jzMgStep {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hy : Y.IsHermitian) (hz : jwContract Z)
    (τ t : ℝ) (hτ : 0 ≤ τ) (ht : |t| ≤ 1) :
    (1-τ) * (jwExp Y).trace + τ * (jwExp (Y + t • Z)).trace ≤
      (jwExp (Y + (τ*(t+t^2)) • Z)).trace := by
  have h1 := mul_le_mul_of_nonneg_left (jzStep Y Z hy hz t ht) hτ
  have h2 := jzTangent Y (Y + (τ*(t+t^2)) • Z) hy
    (hy.add (hz.1.smul (by simp [IsSelfAdjoint])))
  rw [sub_add_cancel_left, Matrix.neg_mul, Matrix.trace_neg, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul] at h2
  linarith only [h1, h2]

theorem jzMgInd {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : α → Matrix ι ι ℝ) (hz : ∀ i, jwContract (Z i)) (τ t : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (ht : |t| ≤ 1)
    (S : Finset α) (B : Matrix ι ι ℝ) (hb : B.IsHermitian) :
    (∑ Ω ∈ S.powerset, τ^Ω.card * (1-τ)^(S.card-Ω.card) *
      (jwExp (B + t • (∑ i ∈ Ω, Z i))).trace) ≤
      (jwExp (B + (τ*(t+t^2)) • (∑ i ∈ S, Z i))).trace := by
  induction S using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, sum_insert hi, smul_add, ← add_assoc]
    refine le_trans ?_ (ih (B + (τ*(t+t^2)) • Z i)
      (hb.add ((hz i).1.smul (by simp [IsSelfAdjoint]))))
    refine sum_le_sum fun Ω hΩ => ?_
    have hsub := mem_powerset.mp hΩ
    have hiΩ : i ∉ Ω := fun h => hi (hsub h)
    have hcard : S.card+1-Ω.card = S.card-Ω.card+1 := by
      have := card_le_card hsub
      omega
    have hs : (∑ j ∈ Ω, Z j).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sum]
      exact sum_congr rfl fun j _ => (hz j).1
    have hn : 0 ≤ τ^Ω.card * (1-τ)^(S.card-Ω.card) :=
      mul_nonneg (pow_nonneg hτ _) (pow_nonneg (sub_nonneg.mpr hτ') _)
    have hy : (B + t • (∑ j ∈ Ω, Z j)).IsHermitian :=
      hb.add (hs.smul (by simp [IsSelfAdjoint]))
    have hstep := mul_le_mul_of_nonneg_left (jzMgStep _ _ hy (hz i) τ t hτ ht) hn
    rw [card_insert_of_notMem hi, card_insert_of_notMem hiΩ, hcard,
      Nat.add_sub_add_right, pow_succ, pow_succ, sum_insert hiΩ, smul_add,
      add_comm (t • Z i), ← add_assoc, add_right_comm B ((τ*(t+t^2)) • Z i)]
    exact le_trans (le_of_eq (by ring)) hstep

theorem jzMgf {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : α → Matrix ι ι ℝ) (hz : ∀ i, jwContract (Z i)) (τ t : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (ht : |t| ≤ 1) :
    (∑ Ω : Finset α, jzMass τ Ω * (jwExp (t • (∑ i ∈ Ω, Z i))).trace) ≤
      (jwExp ((τ*(t+t^2)) • (∑ i, Z i))).trace := by
  simpa only [powerset_univ, card_univ, zero_add, jzMass] using
    jzMgInd Z hz τ t hτ hτ' ht univ 0 Matrix.isHermitian_zero

theorem jzCxChar {N : ℕ} [NeZero N] (w i j : ZMod N) :
    ZMod.stdAddChar (w * (i-j)) = Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) ((w.val : ℤ) * ((i.val : ℤ) - (j.val : ℤ)))
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc]
    using h

theorem jzC (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (ht : 0 < T.card) :
    ∃ C : ZMod N → Matrix (↥T) (↥T) ℂ,
      (∀ i, (C i).IsHermitian ∧ C i * C i = C i) ∧
      (∑ i, C i) = ((N:ℝ)/T.card) • (1 : Matrix (↥T) (↥T) ℂ) ∧
      ∀ Ω : Finset (ZMod N), H0_mat N T Ω =
        (Ω.card:ℝ) • (1 : Matrix (↥T) (↥T) ℂ) - (T.card:ℝ) • (∑ i ∈ Ω, C i) := by
  let C := fun w : ZMod N => Matrix.of fun i j : ↥T =>
    ZMod.stdAddChar (w * (i.val-j.val)) / (T.card : ℂ)
  have hc : (T.card : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨C, ?_, ?_, ?_⟩
  · intro w
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simp only [C, Matrix.of_apply, Complex.star_def, map_div₀, map_natCast,
        ← AddChar.map_neg_eq_conj, ← mul_neg, neg_sub]
    · ext i j
      rw [Matrix.mul_apply]
      have he : ∀ k : ↥T, C w i k * C w k j =
          ZMod.stdAddChar (w * (i.val-j.val)) / ((T.card : ℂ) * T.card) := by
        intro k
        simp only [C, Matrix.of_apply, div_mul_div_comm, ← AddChar.map_add_eq_mul, ← mul_add,
          sub_add_sub_cancel]
      simp only [he, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      simp only [C, Matrix.of_apply]
      field_simp
  · ext i j
    simp only [Matrix.sum_apply, C, Matrix.of_apply, ← Finset.sum_div,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · have hne : i.val-j.val ≠ 0 := sub_ne_zero.mpr fun h => hij (Subtype.ext h)
      simp [hij, hne]
  · intro Ω
    ext i j
    simp only [H0_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul, Complex.ofReal_natCast, Matrix.sum_apply, C, Matrix.of_apply,
      ← Finset.sum_div, mul_div_cancel₀ _ hc, ← jzCxChar]
    by_cases hij : i = j <;> simp [hij]

noncomputable def jzFoR {I : Type} :
    Matrix I I ℂ →ₗ[ℝ] Matrix (I ⊕ I) (I ⊕ I) ℝ where
  toFun A := Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im))
    (A.map Complex.im) (A.map Complex.re)
  map_add' A B := by
    ext (i|i) (j|j) <;> simp [Matrix.fromBlocks, Matrix.map_apply, add_comm]
  map_smul' a A := by
    ext (i|i) (j|j) <;> simp [Matrix.fromBlocks, Matrix.map_apply]

theorem jzFoOne {I : Type} [DecidableEq I] :
    jzFoR (1 : Matrix I I ℂ) = 1 := by
  ext (i|i) (j|j) <;> simp [jzFoR, Matrix.fromBlocks, Matrix.one_apply, Matrix.map_apply] <;>
    split <;> simp

theorem jzFoMul {I : Type} [Fintype I] (A B : Matrix I I ℂ) :
    jzFoR (A * B) = jzFoR A * jzFoR B := by
  ext (i|i) (j|j) <;>
    simp [jzFoR, Matrix.fromBlocks, Matrix.mul_apply, Matrix.map_apply, Fintype.sum_sum_type,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, sum_sub_distrib, sum_add_distrib]
    <;> ring

theorem jzFoHerm {I : Type} (A : Matrix I I ℂ) (ha : A.IsHermitian) :
    (jzFoR A).IsHermitian := by
  have hr (i j) : (A j i).re = (A i j).re := by
    simpa using congrArg Complex.re (ha.apply i j)
  have hi (i j) : -(A j i).im = (A i j).im := by
    simpa using congrArg Complex.im (ha.apply i j)
  apply Matrix.isHermitian_iff_isSymm.mpr
  unfold Matrix.IsSymm
  ext (i|i) (j|j) <;> simp [jzFoR, Matrix.fromBlocks, Matrix.map_apply]
  · exact hr i j
  · exact (hi j i).symm
  · exact hi i j
  · exact hr i j

theorem jzFoContract {I : Type} [Fintype I] (A : Matrix I I ℂ)
    (ha : A.IsHermitian) (hm : A * A = A) : jwContract (jzFoR A) := by
  have hs := jzFoHerm A ha
  have ht : (jzFoR A).transpose = jzFoR A := Matrix.isHermitian_iff_isSymm.mp hs
  have hi : jzFoR A * jzFoR A = jzFoR A := by rw [← jzFoMul, hm]
  refine ⟨hs, ?_, ?_⟩
  · intro x
    have he : dotProduct x ((jzFoR A).mulVec x) =
        dotProduct ((jzFoR A).mulVec x) ((jzFoR A).mulVec x) := by
      conv_lhs => rw [← hi, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ht]
    rw [he]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  · rw [hi, sub_self]
    intro x
    simp

noncomputable def jzFoV {I : Type} (x : I → ℂ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => (x i).re) (fun i => (x i).im)

theorem jzFoVec {I : Type} [Fintype I] (A : Matrix I I ℂ) (x : I → ℂ) :
    (jzFoR A).mulVec (jzFoV x) = jzFoV (A.mulVec x) := by
  funext i
  cases i <;>
    simp [jzFoR, jzFoV, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Fintype.sum_sum_type, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      sum_sub_distrib, sum_add_distrib] <;> ring

theorem jzFoDot {I : Type} [Fintype I] (x y : I → ℂ) :
    dotProduct (jzFoV x) (jzFoV y) = (dotProduct x (star y)).re := by
  simp [jzFoV, dotProduct, Fintype.sum_sum_type, Complex.re_sum, Complex.mul_re, sum_add_distrib]

theorem jzFoNorm {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (ha : A.IsHermitian) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ z, |dotProduct z ((jzFoR A).mulVec z)| ≤ b * dotProduct z z) :
    euclideanOperatorNorm A ≤ b := by
  let T := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr ha
  change ‖T‖ ≤ b
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hs]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hb
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  have hX := h (jzFoV (WithLp.ofLp x))
  rw [jzFoVec, jzFoDot, jzFoDot] at hX
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact hX

theorem jzFoOk {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (ha : A.IsHermitian) (p q μ h : ℝ) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hok : jzOk (jzFoR A) μ h) :
    euclideanOperatorNorm (q • (1 : Matrix I I ℂ) - p • A) ≤ |q - p*μ| + p*h := by
  have hs : (q • (1 : Matrix I I ℂ) - p • A).IsHermitian :=
    (isHermitian_one.smul (show IsSelfAdjoint q from rfl)).sub
      (ha.smul (show IsSelfAdjoint p from rfl))
  refine jzFoNorm _ hs _ (by positivity) ?_
  intro z
  rw [map_sub, map_smul, map_smul, jzFoOne, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have hz : 0 ≤ dotProduct z z := sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨hl, hu⟩ := hok z
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu hp,
      mul_le_mul_of_nonneg_right (neg_le_abs (q-p*μ)) hz]
  · linarith only [mul_le_mul_of_nonneg_left hl hp,
      mul_le_mul_of_nonneg_right (le_abs_self (q-p*μ)) hz]

theorem jzFourier (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (ht : 0 < T.card) :
    ∃ Z : ZMod N → Matrix (↥T ⊕ ↥T) (↥T ⊕ ↥T) ℝ,
      (∀ i, jwContract (Z i)) ∧
      (∑ i, Z i) = ((N:ℝ)/T.card) • (1 : Matrix (↥T ⊕ ↥T) (↥T ⊕ ↥T) ℝ) ∧
      ∀ (Ω : Finset (ZMod N)) (μ h : ℝ), 0 ≤ h →
      jzOk (∑ i ∈ Ω, Z i) μ h →
      euclideanOperatorNorm (H0_mat N T Ω) ≤ |(Ω.card:ℝ) - T.card * μ| + T.card*h := by
  obtain ⟨C, hc, hsum, hH⟩ := jzC N T ht
  refine ⟨fun i => jzFoR (C i), fun i => jzFoContract _ (hc i).1 (hc i).2, ?_, ?_⟩
  · rw [← map_sum, hsum, map_smul, jzFoOne]
  · intro Ω μ h hh hok
    have hA : (∑ i ∈ Ω, C i).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact sum_congr rfl fun i _ => (hc i).1.eq
    rw [← map_sum] at hok
    rw [hH]
    exact jzFoOk _ hA _ _ μ h (Nat.cast_nonneg _) hh hok

theorem jzSmall (x y τ ε : ℝ) (hx : 441 ≤ x) (hy : Real.exp 1 ≤ y) (h : x ≤ (Real.log y)⁻¹ * y)
    (ht : 0 < τ) (ht' : τ < 1) (he : 0 < ε) :
    Real.log x ≤ y/x ∧ Real.log x ≤ y ∧
    (21/10)*Real.sqrt (Real.log x)*Real.sqrt y +
        x*((21/10)*Real.sqrt (Real.log x)*Real.sqrt (y/x)) ≤
      (1+ε) * Real.sqrt (gamma_sq τ) * Real.sqrt (Real.log x) * Real.sqrt (x*y) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 1 ≤ Real.log y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy
  rw [inv_mul_eq_div, le_div_iff₀ (zero_lt_one.trans_le hlog)] at h
  have hxy := (le_mul_of_one_le_right hx0.le hlog).trans h
  have hlogx := Real.log_le_log hx0 hxy
  refine ⟨hlogx.trans ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hx0, mul_comm]
    exact h
  · linarith only [Real.log_le_sub_one_of_pos hx0, hxy]
  have hs : 21 ≤ Real.sqrt x := by
    nlinarith only [hx, Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  have hs5 : 2 ≤ Real.sqrt 5 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hg : 22/10 ≤ Real.sqrt (gamma_sq τ) := by
    have hg' : (22/10)^2 ≤ gamma_sq τ := by
      rw [gamma_sq, le_div_iff₀ (sub_pos.mpr ht')]
      nlinarith only [ht, hs5, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    exact (Real.le_sqrt (by norm_num) (le_trans (sq_nonneg _) hg')).mpr hg'
  have hgε : 22/10 ≤ (1+ε) * Real.sqrt (gamma_sq τ) :=
    hg.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [he]))
  have hsx : x * Real.sqrt (y/x) = Real.sqrt (x*y) := by
    calc
      _ = Real.sqrt (x^2) * Real.sqrt (y/x) := by rw [Real.sqrt_sq hx0.le]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg x), show x^2*(y/x) = x*y by field_simp]
  have h₁ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg y)
  rw [← Real.sqrt_mul hx0.le] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (Real.log x))
  have h₃ := mul_le_mul_of_nonneg_right hgε
    (mul_nonneg (Real.sqrt_nonneg (Real.log x)) (Real.sqrt_nonneg (x*y)))
  linarith only [h₂, h₃, congrArg (fun z => Real.sqrt (Real.log x) * z) hsx]

theorem jzScalar {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    (jwExp (c • (1 : Matrix ι ι ℝ))).trace = Fintype.card ι * Real.exp c := by
  have ha : (c • (1 : Matrix ι ι ℝ)).IsHermitian :=
    isHermitian_one.smul (by simp [IsSelfAdjoint])
  obtain ⟨hu,_,he,_⟩ := jwSpec _ ha
  have hz := congrArg (fun X : Matrix ι ι ℝ => ha.eigenvectorUnitary.valᵀ*X*ha.eigenvectorUnitary.val) he
  rw [mul_smul_comm, mul_one, smul_mul_assoc, hu, ← mul_assoc, ← mul_assoc, hu, one_mul,
    mul_assoc, hu, mul_one] at hz
  have hev (i : ι) : ha.eigenvalues i = c := by
    simpa using congrFun (congrFun hz.symm i) i
  rw [jwEval _ ha]
  simp [hev]

theorem jzSum {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : α → Matrix ι ι ℝ) (z τ : ℝ) (hz : ∀ i, jwContract (Z i))
    (hZ : (∑ i, Z i) = z • (1 : Matrix ι ι ℝ)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (t b : ℝ) (ht : |t| ≤ 1) :
    (∑ Ω : Finset α, jzMass τ Ω * (jwExp (t • (∑ i ∈ Ω, Z i))).trace / Real.exp (t*b)) ≤
      Fintype.card ι * Real.exp (τ*(t+t^2)*z - t*b) := by
  have h := jzMgf Z hz τ t hτ hτ' ht
  rw [hZ, smul_smul, jzScalar] at h
  rw [← sum_div, Real.exp_sub, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Real.exp_pos _).le

theorem jzBad {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : α → Matrix ι ι ℝ) (z τ : ℝ) (hz : ∀ i, jwContract (Z i))
    (hZ : (∑ i, Z i) = z • (1 : Matrix ι ι ℝ)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (t u : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (∑ Ω : Finset α, if jzOk (∑ i ∈ Ω, Z i) (τ*z) u then 0 else jzMass τ Ω) ≤
      2*Fintype.card ι * Real.exp (τ*z*t^2 - t*u) := by
  have h1 := jzSum Z z τ hz hZ hτ hτ' t (τ*z+u) (by rwa [abs_of_pos ht])
  have h2 := jzSum Z z τ hz hZ hτ hτ' (-t) (τ*z-u) (by rwa [abs_neg,abs_of_pos ht])
  rw [show τ*(t+t^2)*z - t*(τ*z+u) = τ*z*t^2-t*u by ring] at h1
  rw [show τ*(-t+(-t)^2)*z - -t*(τ*z-u) = τ*z*t^2-t*u by ring] at h2
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun Ω _ => ?_
  let A := ∑ i ∈ Ω, Z i
  have ha : A.IsHermitian := by
    unfold A
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun i _ => (hz i).1
  have hp : 0 ≤ jzMass τ Ω := by unfold jzMass; exact mul_nonneg (pow_nonneg hτ _) (pow_nonneg (by linarith) _)
  have hl (s b : ℝ) : 0 ≤ jzMass τ Ω * (jwExp (s • A)).trace / Real.exp (s*b) :=
    div_nonneg (mul_nonneg hp (jwPos _)) (Real.exp_pos _).le
  have hg (s b : ℝ) (hh : Real.exp (s*b) ≤ (jwExp (s • A)).trace) :
      jzMass τ Ω ≤ jzMass τ Ω * (jwExp (s • A)).trace / Real.exp (s*b) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (mul_le_mul_of_nonneg_left hh hp)
  split
  · exact add_nonneg (hl _ _) (hl _ _)
  rename_i hbad
  by_cases hh : Real.exp (t*(τ*z+u)) ≤ (jwExp (t • A)).trace
  · exact le_add_of_le_of_nonneg (hg _ _ hh) (hl _ _)
  by_cases hh' : Real.exp (-t*(τ*z-u)) ≤ (jwExp (-t • A)).trace
  · exact le_add_of_nonneg_of_le (hl _ _) (hg _ _ hh')
  exfalso
  apply hbad
  intro x
  refine ⟨?_,jwLast A ha t _ ht (lt_of_not_ge hh) x⟩
  have hneg : (jwExp (t • (-A))).trace < Real.exp (t*(-(τ*z-u))) := by
    rw [smul_neg, ← neg_smul, mul_neg, ← neg_mul]
    exact lt_of_not_ge hh'
  have hh0 := jwLast (-A) ha.neg t _ ht hneg x
  rw [neg_mulVec,dotProduct_neg,neg_mul,neg_le_neg_iff] at hh0
  exact hh0

theorem jzEstimate {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : α → Matrix ι ι ℝ) (z τ : ℝ) (hz : ∀ i, jwContract (Z i))
    (hZ : (∑ i, Z i) = z • (1 : Matrix ι ι ℝ)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (x : ℝ) (hx : 1 < x) (hm : Real.log x ≤ τ*z) :
    (∑ Ω : Finset α, if jzOk (∑ i ∈ Ω, Z i) (τ*z)
      ((21/10)*Real.sqrt (Real.log x)*Real.sqrt (τ*z)) then 0 else jzMass τ Ω) ≤
      2*Fintype.card ι * Real.exp (-(11/10)*Real.log x) := by
  have hp := Real.log_pos hx
  have hy := hp.trans_le hm
  let t := Real.sqrt (Real.log x) / Real.sqrt (τ*z)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt hm)
  apply (jzBad Z z τ hz hZ hτ hτ' t _ ht ht').trans
  apply le_of_eq
  congr 2
  unfold t
  rw [div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hy.le]
  generalize τ*z = y at *
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

theorem jzOne {α : Type} [Fintype α] [DecidableEq α] (τ x : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hx : 1 < x) (hm : Real.log x ≤ τ*Fintype.card α) :
    (∑ Ω : Finset α, if |(Ω.card:ℝ) - τ*Fintype.card α| ≤
      (21/10)*Real.sqrt (Real.log x)*Real.sqrt (τ*Fintype.card α) then 0 else jzMass τ Ω) ≤
      2 * Real.exp (-(11/10)*Real.log x) := by
  let Z := fun _ : α => (1 : Matrix Unit Unit ℝ)
  have hz : ∀ i, jwContract (Z i) := by
    intro i
    refine ⟨isHermitian_one, ?_, ?_⟩
    · intro y
      rw [show Z i = 1 from rfl, one_mulVec]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    · intro y; simp [Z]
  have hs : ∑ i, Z i = (Fintype.card α : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    simp [Z, Nat.cast_smul_eq_nsmul]
  have hh := jzEstimate Z (Fintype.card α) τ hz hs hτ hτ' x hx hm
  rw [Fintype.card_unit,Nat.cast_one,mul_one] at hh
  refine le_trans (sum_le_sum fun Ω _ => ?_) hh
  have hp : 0 ≤ jzMass τ Ω := mul_nonneg (pow_nonneg hτ _) (pow_nonneg (by linarith) _)
  split_ifs with ha hb
  · exact le_rfl
  · exact hp
  · exfalso
    apply ha
    rename_i hgood
    have ht := hgood (fun _ => 1)
    rw [abs_le]
    simp only [Z,sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_mulVec,one_mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul,Finset.card_univ,Fintype.card_unit,Nat.cast_one,one_mul,mul_one] at ht
    constructor <;> linarith
  · exact le_rfl

theorem jzBound (x : ℝ) (hx : 1 < x) :
    2*Real.exp (-(11/10)*Real.log x)+2*(x+x)*Real.exp (-(11/10)*Real.log x) ≤
      6*Real.exp (-(Real.log x/10)) := by
  have he : Real.exp (-(Real.log x/10)) = x * Real.exp (-(11/10)*Real.log x) := by
    rw [show -(Real.log x/10) = Real.log x + -(11/10)*Real.log x by ring, Real.exp_add,
      Real.exp_log (by linarith : 0 < x)]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hx.le (Real.exp_pos (-(11/10)*Real.log x)).le]

theorem jzFin (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (τ ε : ℝ)
    (ht : (441:ℝ) ≤ T.card) (hy : Real.exp 1 ≤ τ*N)
    (hτ : 0 < τ) (hτ' : τ < 1) (he : 0 < ε)
    (hc : (T.card:ℝ) ≤ (Real.log (τ*N))⁻¹ * (τ*N)) :
    bernoulliProbabilityGeneric τ (fun Ω =>
      (1 + ε) * Real.sqrt (gamma_sq τ) * Real.sqrt (Real.log (T.card : ℝ)) *
        Real.sqrt ((T.card : ℝ) * (τ*N)) < euclideanOperatorNorm (H0_mat N T Ω)) ≤
      6*Real.exp (-(Real.log T.card/10)) := by
  have hd : 0 < (T.card:ℝ) := by linarith
  have hd' : 1 < (T.card:ℝ) := by linarith
  obtain ⟨hμ,hn,hgap⟩ := jzSmall T.card (τ*N) τ ε ht hy hc hτ hτ' he
  obtain ⟨Z,hz,hZ,hfix⟩ := jzFourier N T (by exact_mod_cast hd)
  have hp := jzEstimate Z ((N:ℝ)/T.card) τ hz hZ hτ.le hτ'.le T.card hd'
    (by rw [← mul_div_assoc]; exact hμ)
  simp only [← mul_div_assoc, Fintype.card_sum, Fintype.card_coe, Nat.cast_add] at hp
  have hq := jzOne (α := ZMod N) τ T.card hτ.le hτ'.le hd' (by rw [ZMod.card]; exact hn)
  rw [ZMod.card] at hq
  refine le_trans ?_ ((add_le_add hq hp).trans (jzBound _ hd'))
  rw [← sum_add_distrib]
  unfold bernoulliProbabilityGeneric
  refine sum_le_sum fun Ω _ => ?_
  have hw : 0 ≤ jzMass τ Ω := mul_nonneg (pow_nonneg hτ.le _) (pow_nonneg (by linarith) _)
  split_ifs with hb h1 h2
  · exfalso
    have hg := hfix Ω _ _ (by have := Real.log_pos hd'; positivity) h2
    rw [mul_div_cancel₀ _ hd.ne'] at hg
    exact hb.not_ge (hg.trans ((add_le_add_left h1 _).trans hgap))
  all_goals unfold jzMass at *; linarith only [hw]

-- [NOTE] L1191-1203. Sequences express simultaneous divergence of the support size and expected sample size. We prove a direct tail bound by independent Bernoulli sampling.
theorem prove_claim_18 : claim_18 := by
  intro Ns _ Ts τs h hg hμ ε he
  have hd := (Real.tendsto_log_atTop.comp hg).atTop_div_const (by norm_num : (0:ℝ) < 10)
  have hl := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hd)).const_mul 6
  rw [mul_zero] at hl
  refine squeeze_zero' ?_ ?_ hl
  · refine Eventually.of_forall fun j => ?_
    unfold bernoulliProbabilityGeneric
    refine sum_nonneg fun Ω _ => ?_
    split
    · exact mul_nonneg (pow_nonneg (h j).2.1.le _) (pow_nonneg (sub_nonneg.mpr (h j).2.2.1.le) _)
    · exact le_rfl
  · filter_upwards [hg.eventually_ge_atTop 441, hμ.eventually_ge_atTop (Real.exp 1)] with j hj hk
    exact jzFin (Ns j) (Ts j) (τs j) ε hj hk (h j).2.1 (h j).2.2.1 he (h j).2.2.2

end Sub.S11051
