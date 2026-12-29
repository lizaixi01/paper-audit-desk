import Mathlib
import Audit.A3800

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11046

open Audit.A3800 Finset Filter Topology Matrix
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

noncomputable def jwB {n : ℕ} (G : GrGraph n) : Matrix (GrActualEdge G) (Fin n) ℝ :=
  Matrix.of fun e i => Real.sqrt (G.weight e.val.1 e.val.2) *
    grVertexDifference e.val.1 e.val.2 i

noncomputable def jwF {n : ℕ} (G : GrGraph n) (P : GrMatrix n) :=
  jwB G * P * (jwB G).transpose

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

theorem jwTrScalar (x y w : ℝ) :
    w * (Real.exp x * w - w * Real.exp y) ≤ ((x-y) * w) * (Real.exp x * w) ∧
    ((x-y) * w) * (Real.exp x * w - w * Real.exp y) ≤
      ((x-y) * w) * (Real.exp x * ((x-y) * w) + ((x-y) * w) * Real.exp y) := by
  have h (u v : ℝ) : Real.exp u - Real.exp v ≤ (u-v)*Real.exp u := by
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, sub_add_cancel] at ht
    linarith only [ht]
  have hs : (x-y)*(Real.exp x - Real.exp y) ≤ (x-y)^2*(Real.exp x + Real.exp y) := by
    rcases le_total y x with hxy | hxy
    · have h₁ := mul_le_mul_of_nonneg_left (h x y) (sub_nonneg.mpr hxy)
      have h₂ := mul_nonneg (sq_nonneg (x-y)) (Real.exp_pos y).le
      linarith only [h₁, h₂]
    · have h₁ := mul_le_mul_of_nonneg_left (h y x) (sub_nonneg.mpr hxy)
      have h₂ := mul_nonneg (sq_nonneg (x-y)) (Real.exp_pos x).le
      linarith only [h₁, h₂]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (h x y) (sq_nonneg w)]
  · linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg w)]

theorem jwTrBasis {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (x : ι → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      A = U * diagonal x * Uᵀ ∧ jwExp A = U * diagonal (fun i => Real.exp (x i)) * Uᵀ := by
  refine ⟨ha.eigenvectorUnitary.val, ha.eigenvalues, ?_, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self ha.eigenvectorUnitary
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self ha.eigenvectorUnitary
  · simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using ha.spectral_theorem
  · rw [jwExp, dite_eq_left ha]

theorem jwTrProd {ι : Type} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℝ)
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

theorem jwTrace {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℝ)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    (jwExp X).trace ≤ (jwExp Y).trace + ((X-Y) * jwExp X).trace ∧
    ((X-Y)*(jwExp X - jwExp Y)).trace ≤
      (((X-Y)*(X-Y))*(jwExp X + jwExp Y)).trace := by
  obtain ⟨U, x, hu, hu', hX, hE⟩ := jwTrBasis X hx
  obtain ⟨V, y, hv, hv', hY, hF⟩ := jwTrBasis Y hy
  let D := X-Y
  let E := jwExp X
  let F := jwExp Y
  let W := Uᵀ * V
  change E.trace ≤ F.trace + (D*E).trace ∧ (D*(E-F)).trace ≤ (D*D*(E+F)).trace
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
      jwTrProd U V hu hv 1 transpose_one A
  have htr := jwTrProd U V hu hv D hsym
  constructor
  · rw [← sub_le_iff_le_add', ← trace_sub, hid, htr]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hDiff, hD, hEv]
    exact (jwTrScalar (x i) (y j) (W i j)).1
  · have hcyc : (D*D*(E+F)).trace = (D*(E*D+D*F)).trace := by
      rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, ← Matrix.mul_assoc D E,
        trace_mul_cycle D E D, Matrix.mul_assoc D D F]
    rw [hcyc, htr, htr]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hDiff, hD, hSum]
    exact (jwTrScalar (x i) (y j) (W i j)).2

theorem jwStep {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y Z : Matrix ι ι ℝ) (hy : Y.IsHermitian) (hz : jwContract Z)
    (t : ℝ) (ht : |t| ≤ 1/4) :
    (jwExp (Y + t • Z)).trace ≤
      (jwExp Y).trace + (t+4*t^2) * (Z * jwExp Y).trace := by
  let X := Y + t • Z
  have hx : X.IsHermitian := hy.add (hz.1.smul (by simp [IsSelfAdjoint]))
  have hX : X-Y = t • Z := by simp [X]
  obtain ⟨ha,hb⟩ := jwTrace X Y hx hy
  rw [hX, smul_mul_assoc, trace_smul, smul_eq_mul] at ha
  rw [hX, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, smul_mul_assoc, trace_smul, smul_eq_mul,
    mul_sub, trace_sub, mul_add, trace_add] at hb
  have hu := jwTestPos _ X hz.2.2 hx
  have hv := jwTestPos _ Y hz.2.2 hy
  rw [sub_mul, trace_sub] at hu hv
  have h0 := jwTestPos _ Y hz.2.1 hy
  have hw : t*((Z*jwExp X).trace-(Z*jwExp Y).trace) ≤
      t^2*((Z*jwExp X).trace+(Z*jwExp Y).trace) := by
    linarith only [hb, mul_nonneg (sq_nonneg t) (add_nonneg hu hv)]
  have hl : 1/2 ≤ 1-t := by linarith [(abs_le.mp ht).2]
  have hd : t*((Z*jwExp X).trace-(Z*jwExp Y).trace) ≤ 4*t^2*(Z*jwExp Y).trace := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-t by linarith)
    linarith only [hw, mul_le_mul_of_nonneg_right hl
      (show 0 ≤ 4*t^2*(Z*jwExp Y).trace by positivity)]
  change (jwExp X).trace ≤ _
  linarith only [ha,hd]

theorem jwPrHerm {ι : Type} [Fintype ι] (Z : ι → Matrix ι ι ℝ)
    (hz : ∀ i, jwContract (Z i)) {q : ℕ} (a : Fin q → ι) :
    (∑ j, Z (a j)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact sum_congr rfl fun j _ => (hz (a j)).1

theorem jwPrStep {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → Matrix ι ι ℝ)
    (p : ι → ℝ) (r t : ℝ)
    (hz : ∀ i, jwContract (Z i)) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hmean : ∑ i, p i • Z i = (1/r) • (1 : Matrix ι ι ℝ))
    (ht' : |t| ≤ 1/4) (Y : Matrix ι ι ℝ) (hy : Y.IsHermitian) :
    ∑ i, p i * (jwExp (Y + t • Z i)).trace ≤
      Real.exp ((t+4*t^2)/r) * (jwExp Y).trace := by
  have htr : ∑ i, p i * (Z i * jwExp Y).trace = (1/r) * (jwExp Y).trace := by
    have h := congrArg (fun A => (A * jwExp Y).trace) hmean
    simpa only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul] using h
  calc
    _ ≤ ∑ i, (p i * (jwExp Y).trace + (t+4*t^2) * (p i * (Z i * jwExp Y).trace)) := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (jwStep Y (Z i) hy (hz i) t ht') (hp i)).trans_eq
        (by ring)
    _ = ((t+4*t^2)/r + 1) * (jwExp Y).trace := by
      rw [sum_add_distrib, ← Finset.sum_mul, ht, ← Finset.mul_sum, htr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (jwPos Y)

theorem jwPrMoment {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → Matrix ι ι ℝ)
    (p : ι → ℝ) (r t : ℝ)
    (hz : ∀ i, jwContract (Z i)) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hmean : ∑ i, p i • Z i = (1/r) • (1 : Matrix ι ι ℝ))
    (ht' : |t| ≤ 1/4) (q : ℕ) :
    ∑ a : Fin q → ι, (∏ j, p (a j)) * (jwExp (t • ∑ j, Z (a j))).trace ≤
      (Fintype.card ι : ℝ) * Real.exp ((t+4*t^2)*q/r) := by
  induction q with
  | zero => simp [jwInit]
  | succ q ih =>
    rw [← (Fin.consEquiv (n := q) (fun _ => ι)).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    calc
      _ ≤ Real.exp ((t+4*t^2)/r) * ∑ a : Fin q → ι,
          (∏ j, p (a j)) * (jwExp (t • ∑ j, Z (a j))).trace := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun a _ => ?_
        let Y := t • ∑ j, Z (a j)
        have hy : Y.IsHermitian := (jwPrHerm Z hz a).smul (by simp [IsSelfAdjoint])
        have hw : 0 ≤ ∏ j, p (a j) := prod_nonneg fun j _ => hp _
        calc
          _ = (∏ j, p (a j)) * ∑ i, p i * (jwExp (Y + t • Z i)).trace := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [smul_add, add_comm (t • Z i)]
            unfold Y
            ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left
            (jwPrStep Z p r t hz hp ht hmean ht' Y hy) hw).trans_eq (by unfold Y; ring)
      _ ≤ Real.exp ((t+4*t^2)/r) * ((Fintype.card ι : ℝ) * Real.exp ((t+4*t^2)*q/r)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by
        rw [Nat.cast_succ, mul_left_comm, ← Real.exp_add]
        congr 2
        ring

theorem jwPrTail {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → Matrix ι ι ℝ)
    (p : ι → ℝ) (r ε : ℝ) (q : ℕ)
    (hz : ∀ i, jwContract (Z i)) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hmean : ∑ i, p i • Z i = (1/r) • (1 : Matrix ι ι ℝ))
    (hsmall : (Fintype.card ι:ℝ) ≤ Real.exp (ε^2*q/(16*r))/4)
    (t b : ℝ) (ht' : |t| ≤ 1/4) (hb : ε^2*q/(16*r)+(t+4*t^2)*q/r = b) :
    ∑ a : Fin q → ι, (∏ j, p (a j)) * (jwExp (t • ∑ j, Z (a j))).trace ≤
      Real.exp b / 4 := by
  refine (jwPrMoment Z p r t hz hp ht hmean ht' q).trans ?_
  refine (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le).trans_eq ?_
  rw [← hb, Real.exp_add]
  ring

theorem jwPrGood {Ω : Type} [Fintype Ω] (w a b : Ω → ℝ) (A B : ℝ)
    (P : Ω → Prop) (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hA : 0 < A) (hB : 0 < B)
    (h1 : ∑ i, w i * a i ≤ A/4) (h2 : ∑ i, w i * b i ≤ B/4)
    (h : ∀ i, a i < A → b i < B → P i) :
    (1/2:ℝ) ≤ ∑ i, if P i then w i else 0 := by
  have hfirst : (∑ i, w i * a i) / A ≤ 1/4 :=
    (div_le_iff₀ hA).mpr (by linarith only [h1])
  have hsecond : (∑ i, w i * b i) / B ≤ 1/4 :=
    (div_le_iff₀ hB).mpr (by linarith only [h2])
  have hsum : ∑ i, w i ≤ (∑ i, if P i then w i else 0) +
      (∑ i, w i * a i) / A + (∑ i, w i * b i) / B := by
    rw [sum_div, sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hwa := div_nonneg (mul_nonneg (hw i) (ha i)) hA.le
    have hwb := div_nonneg (mul_nonneg (hw i) (hb i)) hB.le
    by_cases hi : P i
    · rw [ite_eq_left hi]
      exact (le_add_of_nonneg_right hwa).trans (le_add_of_nonneg_right hwb)
    rw [ite_eq_right hi, zero_add]
    by_cases hia : a i < A
    · have hbi : B ≤ b i := le_of_not_gt fun hib => hi (h i hia hib)
      exact ((le_div_iff₀ hB).mpr (mul_le_mul_of_nonneg_left hbi (hw i))).trans
        (le_add_of_nonneg_left hwa)
    · exact ((le_div_iff₀ hA).mpr (mul_le_mul_of_nonneg_left (le_of_not_gt hia) (hw i))).trans
        (le_add_of_nonneg_right hwb)
  linarith only [hfirst, hsecond, hsum, hone]

theorem jwSample {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → Matrix ι ι ℝ)
    (p : ι → ℝ) (r ε : ℝ) (q : ℕ)
    (hz : ∀ i, jwContract (Z i)) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hmean : ∑ i, p i • Z i = (1/r) • (1 : Matrix ι ι ℝ))
    (hr : 1 ≤ r) (he : 0 < ε) (he' : ε ≤ 1)
    (hsmall : (Fintype.card ι:ℝ) ≤ Real.exp (ε^2*q/(16*r))/4) :
    (1/2:ℝ) ≤ ∑ a : Fin q → ι,
      if (∀ x : ι → ℝ, ((1-ε)*q/r) * dotProduct x x ≤
        dotProduct x ((∑ j, Z (a j)).mulVec x) ∧
        dotProduct x ((∑ j, Z (a j)).mulVec x) ≤ ((1+ε)*q/r) * dotProduct x x)
      then ∏ j, p (a j) else 0 := by
  let t : ℝ := ε/8
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : |t| ≤ 1/4 := by
    rw [abs_of_pos ht0]
    unfold t
    linarith only [he']
  have ht2 : |-t| ≤ 1/4 := by rwa [abs_neg]
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let U := (1+ε)*q/r
  let L := (1-ε)*q/r
  have hhigh := jwPrTail Z p r ε q hz hp ht hmean hsmall t (t*U) ht1
    (by unfold t U; field_simp; ring)
  have hlow := jwPrTail Z p r ε q hz hp ht hmean hsmall (-t) (t*(-L)) ht2
    (by unfold t L; field_simp; ring)
  have hone : ∑ a : Fin q → ι, (∏ j, p (a j)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin q => ι) (fun _ => p)]
    simp [ht]
  let S := fun a : Fin q → ι => ∑ j, Z (a j)
  refine jwPrGood (fun a : Fin q → ι => ∏ j, p (a j))
    (fun a => (jwExp (t • S a)).trace) (fun a => (jwExp ((-t) • S a)).trace)
    (Real.exp (t*U)) (Real.exp (t*(-L))) _
    (fun _ => prod_nonneg fun _ _ => hp _) hone
    (fun _ => jwPos _) (fun _ => jwPos _) (Real.exp_pos _) (Real.exp_pos _) hhigh hlow ?_
  intro a hau hal x
  have hs : (S a).IsHermitian := jwPrHerm Z hz a
  refine ⟨?_, jwLast (S a) hs t U ht0 hau x⟩
  have hneg : (jwExp (t • -(S a))).trace < Real.exp (t*(-L)) := by
    rw [smul_neg, ← neg_smul]
    exact hal
  have hl := jwLast (-(S a)) hs.neg t (-L) ht0 hneg x
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_mul, neg_le_neg_iff] at hl
  exact hl

noncomputable def jwP {ι : Type} (F : Matrix ι ι ℝ) (e : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (F i e * F e j) / F e e

noncomputable def jwZ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ) (e : ι) :=
  jwP F e + (1/F.trace) • (1-F)

theorem jwSym {ι : Type} (A : Matrix ι ι ℝ) (h : A.IsHermitian) (i j : ι) :
    A i j = A j i := by
  have hs : Aᵀ = A := isHermitian_iff_isSymm.mp h
  exact congrFun (congrFun hs j) i

theorem jwPprop {ι : Type} [Fintype ι] (F : Matrix ι ι ℝ) (e : ι)
    (hs : F.IsHermitian) (hf : F*F = F) (he : 0 < F e e) :
    (jwP F e).IsHermitian ∧ jwP F e * F = jwP F e ∧ F * jwP F e = jwP F e ∧
    jwP F e * jwP F e = jwP F e ∧ (jwP F e).trace = 1 := by
  have hh (i j : ι) : (∑ k, F i k * F k j) = F i j := by rw [← Matrix.mul_apply, hf]
  refine ⟨isHermitian_iff_isSymm.mpr ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsSymm
    ext i j
    simp only [transpose_apply, jwP, Matrix.of_apply]
    rw [jwSym F hs j e, jwSym F hs i e, mul_comm]
  · ext i j
    simp only [Matrix.mul_apply, jwP, Matrix.of_apply, div_mul_eq_mul_div, mul_assoc,
      ← sum_div, ← mul_sum, hh]
  · ext i j
    simp only [Matrix.mul_apply, jwP, Matrix.of_apply, ← mul_div_assoc, ← mul_assoc,
      ← sum_div, ← sum_mul, hh]
  · ext i j
    simp only [Matrix.mul_apply, jwP, Matrix.of_apply]
    calc
      _ = ∑ k, F i e * (F e k * F k e) * F e j / (F e e)^2 := by
        refine sum_congr rfl fun k _ => ?_
        ring
      _ = _ := by rw [← sum_div, ← sum_mul, ← mul_sum, hh]; field_simp
  · unfold Matrix.trace
    simp only [diag_apply, jwP, Matrix.of_apply, ← sum_div]
    rw [show (∑ i, F i e * F e i) = F e e from by simpa only [mul_comm] using hh e e,
      div_self he.ne']

theorem jwIdem {ι : Type} [Fintype ι] (F : Matrix ι ι ℝ)
    (hs : F.IsHermitian) (hf : F*F = F) : jwPSD F ∧ 0 ≤ F.trace := by
  have hs' : Fᵀ = F := isHermitian_iff_isSymm.mp hs
  constructor
  · intro x
    have hh : dotProduct x (F.mulVec x) = dotProduct (F.mulVec x) (F.mulVec x) := by
      conv_lhs => rw [← hf, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs']
    rw [hh]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  · apply sum_nonneg
    intro i _
    rw [diag_apply, ← hf, Matrix.mul_apply]
    exact sum_nonneg fun j _ => by rw [jwSym F hs j i]; exact mul_self_nonneg _

theorem jwOne {ι : Type} [Fintype ι] (F : Matrix ι ι ℝ) (e : ι)
    (hs : F.IsHermitian) (hf : F*F = F) (he : 0 < F e e) : 1 ≤ F.trace := by
  obtain ⟨hp,ha,hb,hc,ht⟩ := jwPprop F e hs hf he
  have hd : (F-jwP F e)*(F-jwP F e) = F-jwP F e := by
    rw [sub_mul, mul_sub, mul_sub, ha, hb, hc, hf, sub_self, sub_zero]
  have h := (jwIdem _ (hs.sub hp) hd).2
  rwa [trace_sub,ht,sub_nonneg] at h

theorem jwComp {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ)
    (hs : F.IsHermitian) (hf : F*F = F) : jwPSD (1-F) ∧ F.trace ≤ Fintype.card ι := by
  have h := jwIdem _ (isHermitian_one.sub hs)
    (show (1-F)*(1-F) = 1-F by rw [sub_mul,one_mul,mul_sub,mul_one,hf,sub_self,sub_zero])
  rw [trace_sub,trace_one,sub_nonneg] at h
  exact h

theorem jwPad {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ) (e : ι)
    (hs : F.IsHermitian) (hf : F*F = F) (he : 0 < F e e) :
    jwContract (jwZ F e) := by
  obtain ⟨hp,ha,hb,hc,_⟩ := jwPprop F e hs hf he
  have ht := jwOne F e hs hf he
  let a := 1/F.trace
  have ht' : 0 < F.trace := by linarith
  have ha0 : 0 ≤ a := by unfold a; positivity
  have ha1 : a ≤ 1 := by unfold a; rw [div_le_iff₀ ht',one_mul]; exact ht
  have hi := (jwComp F hs hf).1
  refine ⟨hp.add ((isHermitian_one.sub hs).smul (show IsSelfAdjoint a from by simp [IsSelfAdjoint])), ?_, ?_⟩
  · intro x
    rw [jwZ, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg ((jwIdem _ hp hc).1 x) (mul_nonneg ha0 (hi x))
  · have hq : jwZ F e - jwZ F e * jwZ F e = (a-a*a) • (1-F) := by
      change jwP F e + a • (1-F) - (jwP F e + a • (1-F))*(jwP F e + a • (1-F)) = _
      rw [add_mul,mul_add,mul_add,hc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
        mul_sub,mul_one,ha,sub_self,smul_zero,sub_mul,one_mul,hb,sub_self,smul_zero,
        sub_mul,one_mul,mul_sub,mul_one,hf,sub_self,sub_zero,smul_smul,add_zero,zero_add,
        add_sub_add_left_eq_sub,sub_smul]
    rw [hq]
    intro x
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by nlinarith) (hi x)

theorem jwMean {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ)
    (hf : F*F = F) (he : ∀ i, 0 < F i i) (ht : 0 < F.trace) :
    (∑ i, (F i i / F.trace) • jwZ F i) = (1/F.trace) • (1 : Matrix ι ι ℝ) := by
  have hs : (∑ i, F i i • jwP F i) = F := by
    ext i j
    rw [Matrix.sum_apply]
    conv_rhs => rw [← hf, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, jwP, Matrix.of_apply, mul_div_cancel₀ _ (he k).ne']
  simp only [show ∀ i, F i i / F.trace = 1/F.trace * F i i from fun i => by ring,
    jwZ, ← smul_smul, smul_add, sum_add_distrib, ← Finset.smul_sum, hs]
  rw [← sum_smul, show (∑ i, F i i) = F.trace from rfl, smul_smul F.trace,
      mul_one_div_cancel ht.ne', one_smul, ← smul_add, add_sub_cancel]

theorem jwForm {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ)
    (hs : F.IsHermitian) (y : ι → ℝ) (hy : F.mulVec y = y) (e : ι) :
    dotProduct y ((jwZ F e).mulVec y) = y e ^ 2 / F e e := by
  have hi : ∑ j, F e j * y j = y e := congrFun hy e
  have hj : ∑ i, y i * F i e = y e := by
    rw [← hi]
    exact sum_congr rfl fun j _ => by rw [jwSym F hs j e, mul_comm]
  rw [jwZ, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hy, sub_self, smul_zero, add_zero]
  simp only [dotProduct, mulVec, jwP, Matrix.of_apply, div_mul_eq_mul_div, mul_assoc,
    ← sum_div, ← mul_sum, hi, ← mul_div_assoc]
  simp only [← mul_assoc, ← sum_mul, hj, sq]

theorem jwTie {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ)
    (hs : F.IsHermitian) (y : ι → ℝ) (hy : F.mulVec y = y)
    {q : ℕ} (a : Fin q → ι) :
    ∑ j, (y (a j))^2 / ((q:ℝ)*(F (a j) (a j) / F.trace)) =
      (F.trace / q) * dotProduct y ((∑ j, jwZ F (a j)).mulVec y) := by
  rw [Matrix.sum_mulVec, dotProduct_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [jwForm F hs y hy]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

theorem jwLaw {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hdiag : ∀ e : GrActualEdge G, jwF G P e e =
      G.weight e.val.1 e.val.2 * grResistance P e.val.1 e.val.2)
    (e : GrActualEdge G) :
    grDensity G (fun f => grResistance P f.1 f.2) e.val =
      jwF G P e e / (jwF G P).trace := by
  have ht : (jwF G P).trace =
      ∑ f ∈ grEdges G, G.weight f.1 f.2 * grResistance P f.1 f.2 := by
    unfold Matrix.trace
    simp only [diag_apply,hdiag]
    exact (sum_subtype (grEdges G) (p := fun f => f ∈ grEdges G)
      (fun _ => Iff.rfl) (fun f => G.weight f.1 f.2 * grResistance P f.1 f.2)).symm
  rw [grDensity, hdiag, ht]

theorem jwGrSum {n : ℕ} (G : GrGraph n) (T : Fin n → Fin n → ℝ)
    (h0 : ∀ u v, G.weight u v = 0 → T u v = 0) :
    (∑ e ∈ grEdges G, (T e.1 e.2 + T e.2 e.1)) = ∑ u, ∑ v, T u v := by
  let F (u v : Fin n) := if u < v ∧ 0 < G.weight u v then T u v else 0
  let H (u v : Fin n) := if u < v ∧ 0 < G.weight u v then T v u else 0
  have hsplit (u v : Fin n) :
      (if u < v ∧ 0 < G.weight u v then T u v + T v u else 0) = F u v + H u v := by
    unfold F H
    split <;> simp
  rw [grEdges, sum_filter, Fintype.sum_prod_type]
  simp only [hsplit, sum_add_distrib]
  rw [sum_comm (f := H), ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold F H
  rw [← G.symmetric u v]
  rcases (G.nonnegative u v).eq_or_lt with h | h
  · simp [h0 u v h.symm]
  · have hne : u ≠ v := by rintro rfl; exact (G.zeroLoop u).not_gt h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [h, hlt, not_lt.mpr hlt.le]
    · simp [h, hgt, not_lt.mpr hgt.le]

theorem jwGrGram {n : ℕ} (G : GrGraph n) :
    (jwB G).transpose * jwB G = grLaplacian G := by
  ext i j
  let T (u v : Fin n) := if i = u then G.weight u v * grVertexDifference u v j else 0
  have h0 (u v : Fin n) (h : G.weight u v = 0) : T u v = 0 := by simp [T, h]
  have hrow : (∑ u, ∑ v, T u v) = grLaplacian G i j := by
    rw [sum_eq_single i]
    · simp only [T, ite_true, grVertexDifference, mul_sub, mul_ite, mul_one, mul_zero,
        sum_sub_distrib, sum_ite_eq, mem_univ]
      by_cases hij : i = j
      · subst j; simp [grLaplacian, G.zeroLoop]
      · simp [grLaplacian, hij, Ne.symm hij]
    · intro u _ hne
      simp [T, hne.symm]
    · simp
  rw [Matrix.mul_apply, ← hrow, ← jwGrSum G T h0]
  refine Eq.trans ?_ ((grEdges G).sum_coe_sort (fun e => T e.1 e.2 + T e.2 e.1))
  refine sum_congr rfl fun e _ => ?_
  let u := e.val.1
  let v := e.val.2
  change (Real.sqrt (G.weight u v) * grVertexDifference u v i) *
    (Real.sqrt (G.weight u v) * grVertexDifference u v j) = T u v + T v u
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (G.nonnegative u v)]
  unfold T grVertexDifference
  rw [← G.symmetric u v]
  split_ifs <;> ring

theorem jwGrProj {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hp : grMoorePenrose (grLaplacian G) P) : jwF G P * jwB G = jwB G := by
  let L := grLaplacian G
  have hker : (jwB G)ᴴ * jwB G * (P * L - 1) = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, jwGrGram, Matrix.mul_sub,
      ← Matrix.mul_assoc, Matrix.mul_one, show L = grLaplacian G from rfl, hp.1, sub_self]
  have h := (Matrix.conjTranspose_mul_self_mul_eq_zero (jwB G) (P * L - 1)).mp hker
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  rw [jwF, Matrix.mul_assoc, jwGrGram, Matrix.mul_assoc]
  exact h

theorem jwGrSymm {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hp : grMoorePenrose (grLaplacian G) P) : (jwF G P).IsHermitian := by
  have htrans : (jwF G P).transpose = jwB G * (P.transpose * (jwB G).transpose) := by
    rw [jwF, transpose_mul, transpose_mul, transpose_transpose]
  have h : jwF G P * (jwF G P).transpose = (jwF G P).transpose := by
    rw [htrans, ← Matrix.mul_assoc, jwGrProj G P hp]
  have ht := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_transpose, h] at ht
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ht

theorem jwGrDiag {n : ℕ} (G : GrGraph n) (P : GrMatrix n) (e : GrActualEdge G) :
    jwF G P e e = G.weight e.val.1 e.val.2 * grResistance P e.val.1 e.val.2 := by
  simp only [jwF, Matrix.mul_apply, Matrix.transpose_apply, jwB, Matrix.of_apply,
    grResistance, grQuadratic, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let u := e.val.1
  let v := e.val.2
  calc
    _ = (Real.sqrt (G.weight u v))^2 *
        (grVertexDifference u v i * P i j * grVertexDifference u v j) := by dsimp [u, v]; ring
    _ = _ := by rw [Real.sq_sqrt (G.nonnegative u v)]

theorem jwGraph {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hp : grMoorePenrose (grLaplacian G) P) :
    (jwF G P).IsHermitian ∧ jwF G P * jwB G = jwB G ∧
    ∀ e : GrActualEdge G, jwF G P e e =
      G.weight e.val.1 e.val.2 * grResistance P e.val.1 e.val.2 := by
  exact ⟨jwGrSymm G P hp, jwGrProj G P hp, jwGrDiag G P⟩

theorem jwSzEdge {n : ℕ} (G : GrGraph n) (hn : 2 ≤ n) (hG : grGraphConnected G) :
    Nonempty (GrActualEdge G) := by
  let u : Fin n := ⟨0, hG.1⟩
  let v : Fin n := ⟨1, hn⟩
  have huv : u ≠ v := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨w, hw, _⟩ := (hG.2 u v).cases_head.resolve_left huv
  have hne : u ≠ w := by rintro rfl; exact (G.zeroLoop u).not_gt hw
  have hlt : u < w := lt_of_le_of_ne (show u.val ≤ w.val from Nat.zero_le _) hne
  exact ⟨⟨(u,w), mem_filter.mpr ⟨mem_univ _, hlt, hw⟩⟩⟩

theorem jwSzTrace {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hP : grMoorePenrose (grLaplacian G) P) : (jwF G P).trace ≤ n := by
  have hs : (grLaplacian G * P).IsHermitian := isHermitian_iff_isSymm.mpr hP.2.2.1
  have hi : grLaplacian G * P * (grLaplacian G * P) = grLaplacian G * P := by
    rw [← Matrix.mul_assoc, hP.1]
  rw [jwF, Matrix.trace_mul_cycle, jwGrGram]
  simpa only [Fintype.card_fin] using (jwComp _ hs hi).2

theorem jwSzDiag {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hP : grMoorePenrose (grLaplacian G) P) (i : GrActualEdge G) :
    0 < jwF G P i i := by
  have hs := jwGrSymm G P hP
  have hb := jwGrProj G P hP
  have hi : jwF G P * jwF G P = jwF G P := by
    change jwF G P * (jwB G * P * (jwB G).transpose) = jwF G P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb]
    rfl
  have hpos : (jwF G P * jwB G) i i.val.1 ≠ 0 := by
    obtain ⟨hlt, hw⟩ := (mem_filter.mp i.property).2
    rw [hb]
    simpa only [jwB, Matrix.of_apply, grVertexDifference, ite_true, ite_eq_right hlt.ne,
      sub_zero, mul_one] using (Real.sqrt_pos.mpr hw).ne'
  rw [Matrix.mul_apply] at hpos
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hpos
  have hij : jwF G P i j ≠ 0 := left_ne_zero_of_mul hne
  rw [← hi, Matrix.mul_apply]
  refine sum_pos' (fun e _ => ?_) ⟨j, hj, ?_⟩
  · rw [jwSym _ hs e i]
    exact mul_self_nonneg _
  · rw [jwSym _ hs j i]
    exact mul_self_pos.mpr hij

theorem jwSize {n : ℕ} (G : GrGraph n) (P : GrMatrix n) (hn : 2 ≤ n)
    (hG : grGraphConnected G) (hP : grMoorePenrose (grLaplacian G) P) :
    Nonempty (GrActualEdge G) ∧ (jwF G P).trace ≤ n ∧
      ∀ i : GrActualEdge G, 0 < jwF G P i i := by
  exact ⟨jwSzEdge G hn hG, jwSzTrace G P hP, jwSzDiag G P hP⟩

theorem jwEnergy {n q : ℕ} (G : GrGraph n) (p : GrEdge n → ℝ) (a : Fin q → GrActualEdge G)
    (x : Fin n → ℝ) :
    let y := (jwB G).mulVec x
    grEdgeEnergy G (grTrueWeight G) x = dotProduct y y ∧
    grEdgeEnergy G (grReweight G p a) x = ∑ j, (y (a j))^2 / ((q:ℝ) * p (a j).val) := by
  intro y
  have hy : ∀ e : GrActualEdge G, (y e)^2 =
      G.weight e.val.1 e.val.2 * (x e.val.1 - x e.val.2)^2 := by
    intro e
    have h : y e = Real.sqrt (G.weight e.val.1 e.val.2) * (x e.val.1 - x e.val.2) := by
      simp only [y, jwB, Matrix.mulVec, Matrix.of_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
      simp [grVertexDifference, sub_mul, sum_sub_distrib, ite_mul]
    rw [h, mul_pow, Real.sq_sqrt (G.nonnegative _ _)]
  constructor
  · unfold grEdgeEnergy grTrueWeight dotProduct
    rw [Finset.sum_subtype (grEdges G) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun e _ => (hy e).symm.trans (sq _)
  · simp only [grEdgeEnergy, grReweight, Finset.sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq, ite_eq_left (a j).property, hy]
    ring

theorem jwScale {n : ℕ} (G : GrGraph n) (hn : 2 ≤ n) (r ε : ℝ) (q : ℕ)
    (hr : 1 ≤ r) (hr' : r ≤ n) (he : 0 < ε)
    (hq : 9 * (10:ℝ)^2 * n * Real.log n / ε^2 ≤ (q:ℝ)) :
    (Fintype.card (GrActualEdge G):ℝ) ≤ Real.exp (ε^2*q/(16*r))/4 := by
  have hc : Fintype.card (GrActualEdge G) ≤ n^2 := by
    calc
      _ ≤ Fintype.card (GrEdge n) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = n^2 := by simp [GrEdge, sq]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (hr.trans hr')
  have hexp : (n:ℝ)^4 ≤ Real.exp (ε^2*q/(16*r)) := by
    rw [← Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ)^4), Real.log_pow,
      le_div_iff₀ (by positivity : 0 < 16*r)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (sq_nonneg ε))
    rw [mul_div_cancel₀ _ (by positivity : ε^2 ≠ 0)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hr' hlog, mul_nonneg hn0.le hlog]
  have hs : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hn']
  calc
    _ ≤ (n:ℝ)^2 := by exact_mod_cast hc
    _ ≤ (n:ℝ)^4/4 := by linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (n:ℝ))]
    _ ≤ _ := div_le_div_of_nonneg_right hexp (by norm_num)

-- [REPAIR] L160 refers to an absolute constant from L426-434. The displayed auxiliary bound need not hold for every q. We do not assume that lemma. We prove the sampling conclusion for every integer q at least 900*n*log n/ε², including rounding up and all sufficiently large choices of the absolute constant.
-- Both tails are controlled for the same draw. The complement padding vanishes on every vector in the image of the incidence matrix.
theorem jwMany (n : ℕ) (G : GrGraph n) (P : GrMatrix n) (ε : ℝ) (q : ℕ)
    (hn : 2 ≤ n) (hG : grGraphConnected G) (hP : grMoorePenrose (grLaplacian G) P)
    (hq : 0 < q) (he0 : 0 < ε) (he' : ε ≤ 1)
    (hcount : 9 * (10:ℝ)^2 * n * Real.log n / ε^2 ≤ (q:ℝ)) :
    let probabilities := grDensity G (fun e => grResistance P e.1 e.2)
    (1/2 : ℝ) ≤ grSamplingProbability G (q := q) probabilities
      (fun draws => grDirectSpectral G (grReweight G probabilities draws) ε) := by
  let F := jwF G P
  have hf : F*F = F := by
    have hB := (jwGraph G P hP).2.1
    change F * (jwB G * P * (jwB G)ᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show F * jwB G = jwB G from hB]
    rfl
  obtain ⟨hs,hfix,hdiag⟩ := jwGraph G P hP
  obtain ⟨⟨i⟩,hr',hpos⟩ := jwSize G P hn hG hP
  have hr := jwOne F i hs hf (hpos i)
  have ht : 0 < F.trace := zero_lt_one.trans_le hr
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  let p := fun e : GrActualEdge G => F e e / F.trace
  have hp : ∀ e, 0 ≤ p e := fun e => div_nonneg (hpos e).le ht.le
  have hsum : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div]
    exact div_self ht.ne'
  have hsm := jwScale G hn F.trace ε q hr hr' he0 hcount
  have hmain := jwSample (jwZ F) p F.trace ε q (fun e => jwPad F e hs hf (hpos e))
    hp hsum (jwMean F hf hpos ht) hr he0 he' hsm
  apply hmain.trans
  unfold grSamplingProbability
  refine sum_le_sum fun a _ => ?_
  have hm : (∏ j, grDensity G (fun f => grResistance P f.1 f.2) (a j).val) = ∏ j, p (a j) :=
    prod_congr rfl fun j _ => jwLaw G P hdiag (a j)
  rw [hm]
  have hnn : 0 ≤ ∏ j, p (a j) := prod_nonneg fun j _ => hp (a j)
  split_ifs with hgood hbad
  · exact le_rfl
  · exfalso
    apply hbad
    intro x
    let y := (jwB G).mulVec x
    have hy : F.mulVec y = y := by
      unfold F y
      rw [mulVec_mulVec, hfix]
    obtain ⟨htrue,hw⟩ := jwEnergy G (grDensity G fun f => grResistance P f.1 f.2) a x
    have hw' : grEdgeEnergy G (grReweight G
        (grDensity G fun f => grResistance P f.1 f.2) a) x =
        F.trace / q * dotProduct y ((∑ j, jwZ F (a j)).mulVec y) := by
      rw [hw, ← jwTie F hs y hy a]
      refine sum_congr rfl fun j _ => ?_
      rw [jwLaw G P hdiag]
    rw [htrue,hw']
    obtain ⟨hl,hu⟩ := hgood y
    have hmul : ∀ u : ℝ, F.trace/q * (u*q/F.trace * dotProduct y y) = u*dotProduct y y := by
      intro u; field_simp
    exact ⟨(hmul _).symm.le.trans (mul_le_mul_of_nonneg_left hl (by positivity)),
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ F.trace/q)).trans (hmul _).le⟩
  · exact hnn
  · exact le_rfl

-- [REPAIR] L160: an absolute sampling constant, here C = 10, is justified independently in jwMany. The frozen statement uses exact equality for integral q.
theorem prove_claim_1 : claim_1 := by
  change grPrintedSparsification
  refine ⟨10, by norm_num, 2, ?_⟩
  intro n G P ε q hn hG hP hq he he' hcount
  exact jwMany n G P ε q hn hG hP hq (lt_of_le_of_lt (by positivity) he) he' hcount.ge

end Sub.S11046
