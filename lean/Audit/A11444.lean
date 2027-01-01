import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11444

open Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {n m l : ℕ}

abbrev G109 (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
abbrev S109 (n : ℕ) := G109 n n

def h109 (A : S109 n) : Prop :=
  ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0

noncomputable def op109 (A : S109 n) : S109 n →L[ℝ] S109 n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => A * X + X * Aᵀ
      map_add' := by intro X Y; simp only [mul_add, add_mul]; abel
      map_smul' := by intro r X; simp [smul_add] }

theorem op109_apply (A X : S109 n) : op109 A X = A * X + X * Aᵀ := rfl

noncomputable def solve109 (A C : S109 n) := Ring.inverse (op109 A) C

noncomputable def loop109 (A : S109 n) (B : G109 n m) (F : G109 m n) := A - B * F

noncomputable def l109 (A : S109 n) (B : G109 n m) (D : G109 n l) (F : G109 m n) :=
  solve109 (loop109 A B F) (-(D * Dᵀ))

noncomputable def p109 (A : S109 n) (B : G109 n m) (Q : S109 n) (R : S109 m) (F : G109 m n) :=
  solve109 (loop109 A B F)ᵀ (-(Q + Fᵀ * R * F))

noncomputable def j109 (A : S109 n) (B : G109 n m) (D : G109 n l) (Q : S109 n) (R : S109 m)
    (F : G109 m n) := Matrix.trace (Dᵀ * p109 A B Q R F * D)

noncomputable def grad109 (A : S109 n) (B : G109 n m) (D : G109 n l) (Q : S109 n) (R : S109 m)
    (F : G109 m n) := (2 : ℝ) • ((R * F - Bᵀ * p109 A B Q R F) * l109 A B D F)

noncomputable def pair109 (G H : G109 m n) := Matrix.trace (Gᵀ * H)

open Asymptotics

-- [REPAIR] SAFE_GENERALIZATION: Keep symmetry of Q and R. No order, stabilizability or detectability conditions are needed at a stabilizing gain. The sizes may also include zero.
-- [REPAIR] SAFE_GENERALIZATION: Use the stated Lyapunov equations for the Gramians and prove their invertibility as linear systems. Use a real extension of the finite cost only inside the open stable locus.
-- [REPAIR] SAFE_GENERALIZATION: Express the local approximation by a second-order little-o remainder. Prove differentiability of both Gramians and identify their derivatives in the two perturbation equations.
def claim_1 : Prop :=
  ∀ (n m l : ℕ) (A : S109 n) (B : G109 n m) (D : G109 n l)
    (Q : S109 n) (R : S109 m) (F : G109 m n),
    Qᵀ = Q → Rᵀ = R → h109 (loop109 A B F) →
    let C := loop109 A B F
    let P := p109 A B Q R
    let L := l109 A B D
    let J := j109 A B D Q R
    let G := grad109 A B D Q R
    (∀ᶠ Y in 𝓝 F, h109 (loop109 A B Y)) ∧
    IsUnit (op109 C) ∧ IsUnit (op109 Cᵀ) ∧
    C * L F + L F * Cᵀ = -(D * Dᵀ) ∧
    Cᵀ * P F + P F * C = -(Q + Fᵀ * R * F) ∧
    DifferentiableAt ℝ P F ∧ DifferentiableAt ℝ L F ∧
    DifferentiableAt ℝ J F ∧
    (∀ H, fderiv ℝ J F H = pair109 (G F) H) ∧
    DifferentiableAt ℝ G F ∧
    (∀ H : G109 m n,
      let L' := fderiv ℝ L F H
      let P' := fderiv ℝ P F H
      C * L' + L' * Cᵀ = B * H * L F + (B * H * L F)ᵀ ∧
      Cᵀ * P' + P' * C = (P F * B - Fᵀ * R) * H + Hᵀ * (Bᵀ * P F - R * F) ∧
      fderiv ℝ G F H = (2 : ℝ) • ((R * H - Bᵀ * P') * L F +
        (R * F - Bᵀ * P F) * L')) ∧
    (fun H : G109 m n => J (F + H) - J F - pair109 (G F) H -
      (1/2 : ℝ) * pair109 (fderiv ℝ G F H) H) =o[𝓝 0] (fun H : G109 m n => ‖H‖^2)

theorem h109_open (n : ℕ) : IsOpen {A : S109 n | h109 A} := by
  have hc : Continuous fun A : S109 n => A.map Complex.ofReal :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hs := upperHemicontinuous_spectrum ℂ (Matrix (Fin n) (Fin n) ℂ)
  exact upperHemicontinuous_iff_isOpen_preimage_Iic.mp (hs.comp hc)
    {z : ℂ | z.re < 0} (isOpen_lt Complex.continuous_re continuous_const)

theorem l109_syl (A B X : Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ z ∈ spectrum ℂ A, z.re < 0)
    (hb : ∀ z ∈ spectrum ℂ B, z.re < 0)
    (he : A * X + X * B = 0) : X = 0 := by
  have hs : SemiconjBy X (-B) A := by
    rw [SemiconjBy, mul_neg, eq_neg_of_add_eq_zero_left he]
  have hp (p : Polynomial ℂ) :
      SemiconjBy X (Polynomial.aeval (-B) p) (Polynomial.aeval A p) := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add]
      exact ihp.add_right ihq
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      have hc : SemiconjBy X (algebraMap ℂ _ c) (algebraMap ℂ _ c) :=
        (Algebra.commutes c X).symm
      exact hc.mul_right (hs.pow_right k)
  have hu : IsUnit (Polynomial.aeval (-B) A.charpoly) := by
    by_contra h
    rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic] at h
    obtain ⟨z, hz, hroot⟩ :=
      spectrum.exists_mem_of_not_isUnit_aeval_prod (p := A.charpoly) h
    rw [← spectrum.neg_eq, Set.mem_neg] at hz
    have h₁ := ha z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot)
    have h₂ := hb (-z) hz
    rw [Complex.neg_re] at h₂
    exact (not_lt_of_ge (neg_nonneg.mpr h₁.le)) h₂
  apply hu.mul_right_cancel
  rw [(hp A.charpoly).eq, Matrix.aeval_self_charpoly, zero_mul, zero_mul]

theorem l109_trans (A : S109 n) (h : h109 A) : h109 Aᵀ := by
  unfold h109
  rw [Matrix.transpose_map, Matrix.spectrum_transpose]
  exact h

theorem l109_inv (A : S109 n) (h : h109 A)
    (syl : ∀ A B X : Matrix (Fin n) (Fin n) ℂ,
      (∀ z ∈ spectrum ℂ A, z.re < 0) → (∀ z ∈ spectrum ℂ B, z.re < 0) →
      A * X + X * B = 0 → X = 0) : IsUnit (op109 A) := by
  let c : S109 n →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hc : Function.Injective c := Matrix.map_injective Complex.ofReal_injective
  have hi : Function.Injective (op109 A).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    change A * X + X * Aᵀ = 0 at hX
    apply hc
    rw [map_zero]
    apply syl (c A) (c Aᵀ) (c X) h (l109_trans A h)
    rw [← map_mul, ← map_mul, ← map_add, hX, map_zero]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem l109_solve (A C : S109 n) (hu : IsUnit (op109 A)) :
    op109 A (solve109 A C) = C :=
  congrArg (fun T : S109 n →L[ℝ] S109 n => T C) (Ring.mul_inverse_cancel _ hu)

theorem l109_unique (A C X : S109 n) (hu : IsUnit (op109 A)) (he : op109 A X = C) :
    X = solve109 A C := by
  rw [← he]
  exact congrArg (fun T : S109 n →L[ℝ] S109 n => T X) (Ring.inverse_mul_cancel _ hu).symm

theorem l109_diff_solve {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a c : V → S109 n} {x : V} (ha : DifferentiableAt ℝ a x) (hc : DifferentiableAt ℝ c x)
    (hu : IsUnit (op109 (a x))) :
    DifferentiableAt ℝ (fun y => solve109 (a y) (c y)) x := by
  let L : S109 n →ₗ[ℝ] (S109 n →L[ℝ] S109 n) :=
    { toFun := op109
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro X
        change op109 (A + B) X = op109 A X + op109 B X
        simp only [op109_apply, transpose_add, add_mul, mul_add]
        abel
      map_smul' := by
        intro r A
        apply ContinuousLinearMap.ext
        intro X
        change op109 (r • A) X = r • op109 A X
        simp [op109_apply, smul_add] }
  have hop : DifferentiableAt ℝ (fun y => op109 (a y)) x :=
    L.toContinuousLinearMap.differentiableAt.comp x ha
  have diffInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {T : V → E →L[ℝ] E} {b : V → E} (ht : DifferentiableAt ℝ T x)
      (hb : DifferentiableAt ℝ b x) (hunit : IsUnit (T x)) :
      DifferentiableAt ℝ (fun y => Ring.inverse (T y) (b y)) x :=
    (ht.inverse hunit).clm_apply hb
  exact diffInv (E := S109 n) (T := fun y => op109 (a y)) (b := c) hop hc hu

theorem l109_mul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → G109 n m} {b : V → G109 m l} {x : V}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun v => a v * b v) x ∧
      ∀ H : V, fderiv ℝ (fun v => a v * b v) x H =
        fderiv ℝ a x H * b x + a x * fderiv ℝ b x H := by
  let B : G109 n m →L[ℝ] G109 m l →L[ℝ] G109 n l :=
    LinearMap.toContinuousBilinearMap (mulLinearMap ℝ)
  have hd := B.hasFDerivAt_of_bilinear ha.hasFDerivAt hb.hasFDerivAt
  refine ⟨hd.differentiableAt, fun H => ?_⟩
  exact (DFunLike.congr_fun hd.fderiv H).trans
    (add_comm (a x * fderiv ℝ b x H) (fderiv ℝ a x H * b x))

theorem l109_tr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → G109 n m} {x : V} (ha : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (fun v => (a v)ᵀ) x ∧
      ∀ H : V, fderiv ℝ (fun v => (a v)ᵀ) x H = (fderiv ℝ a x H)ᵀ := by
  let L : G109 n m →L[ℝ] G109 m n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hd := L.comp_hasFDerivAt ha.hasFDerivAt
  exact ⟨hd.differentiableAt, fun H => congrArg (fun T : V →L[ℝ] G109 m n => T H) hd.fderiv⟩

theorem l109_trace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → S109 n} {x : V} (ha : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (fun v => Matrix.trace (a v)) x ∧
      ∀ H : V, fderiv ℝ (fun v => Matrix.trace (a v)) x H = Matrix.trace (fderiv ℝ a x H) := by
  let L : S109 n →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have hd := L.comp_hasFDerivAt ha.hasFDerivAt
  exact ⟨hd.differentiableAt, fun H => congrArg (fun T : V →L[ℝ] ℝ => T H) hd.fderiv⟩

theorem l109_implicit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b c : V → S109 n} {x : V}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x)
    (he : ∀ᶠ v in 𝓝 x, op109 (a v) (b v) = c v) (H : V) :
    op109 (a x) (fderiv ℝ b x H) =
      fderiv ℝ c x H - (fderiv ℝ a x H * b x + b x * (fderiv ℝ a x H)ᵀ) := by
  have h : (fun v => a v * b v + b v * (a v)ᵀ) =ᶠ[𝓝 x] c := he
  have ht := l109_tr ha
  have hp := l109_mul ha hb
  have hq := l109_mul hb ht.1
  have hd := hc.hasFDerivAt
  rw [← h.fderiv_eq (𝕜 := ℝ)] at hd
  have hsum := hd.fderiv.trans (fderiv_fun_add hp.1 hq.1)
  have hqH := (hq.2 H).trans
    (congrArg (fun M : S109 n => fderiv ℝ b x H * (a x)ᵀ + b x * M) (ht.2 H))
  have hH : fderiv ℝ c x H =
      (fderiv ℝ a x H * b x + a x * fderiv ℝ b x H) +
      (fderiv ℝ b x H * (a x)ᵀ + b x * (fderiv ℝ a x H)ᵀ) :=
    (DFunLike.congr_fun hsum H).trans
      (congrArg₂ (fun A B : S109 n => A + B) (hp.2 H) hqH)
  rw [op109_apply, hH]
  abel

theorem l109_dual (A L X : S109 n) (D : G109 n l) (G H : G109 m n)
    (hs : Lᵀ = L) (hl : A * L + L * Aᵀ = -(D * Dᵀ))
    (hx : Aᵀ * X + X * A = -(Gᵀ * H + Hᵀ * G)) :
    Matrix.trace (Dᵀ * X * D) = pair109 ((2 : ℝ) • (G * L)) H := by
  have hpair : Matrix.trace (Hᵀ * G * L) = Matrix.trace (L * Gᵀ * H) := by
    rw [← trace_transpose (Hᵀ * G * L), transpose_mul, transpose_mul,
      transpose_transpose, hs, Matrix.mul_assoc]
  calc
    Matrix.trace (Dᵀ * X * D) = Matrix.trace (X * (D * Dᵀ)) := by
      rw [trace_mul_cycle, trace_mul_comm (D * Dᵀ)]
    _ = -Matrix.trace (X * (A * L + L * Aᵀ)) := by
      rw [hl, Matrix.mul_neg, trace_neg, neg_neg]
    _ = -Matrix.trace ((Aᵀ * X + X * A) * L) := by
      rw [Matrix.mul_add, Matrix.add_mul, trace_add, trace_add, trace_mul_cycle' X L Aᵀ,
        ← Matrix.mul_assoc X A L, ← Matrix.mul_assoc Aᵀ X L, add_comm]
    _ = Matrix.trace ((Gᵀ * H + Hᵀ * G) * L) := by
      rw [hx, Matrix.neg_mul, trace_neg, neg_neg]
    _ = pair109 ((2 : ℝ) • (G * L)) H := by
      rw [Matrix.add_mul, trace_add, trace_mul_cycle Gᵀ H L, hpair, pair109,
        transpose_smul, Matrix.smul_mul, trace_smul, transpose_mul, hs, smul_eq_mul, two_mul]

theorem l109_cost (A : S109 n) (B : G109 n m) (D : G109 n l) (Q : S109 n)
    (R : S109 m) (F : G109 m n) (hP : DifferentiableAt ℝ (p109 A B Q R) F)
    (hs : (l109 A B D F)ᵀ = l109 A B D F)
    (hl : op109 (loop109 A B F) (l109 A B D F) = -(D * Dᵀ))
    (hx : ∀ H, op109 (loop109 A B F)ᵀ (fderiv ℝ (p109 A B Q R) F H) =
      -((R * F - Bᵀ * p109 A B Q R F)ᵀ * H + Hᵀ * (R * F - Bᵀ * p109 A B Q R F))) :
    DifferentiableAt ℝ (j109 A B D Q R) F ∧
      ∀ H, fderiv ℝ (j109 A B D Q R) F H = pair109 (grad109 A B D Q R F) H := by
  have hleft := l109_mul (differentiableAt_const Dᵀ) hP
  have hright := l109_mul hleft.1 (differentiableAt_const D)
  have htrace := l109_trace hright.1
  refine ⟨htrace.1, fun H => (htrace.2 H).trans ?_⟩
  rw [hright.2 H, hleft.2 H]
  simp only [fderiv_const_apply, zero_apply, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero]
  refine l109_dual (loop109 A B F) _ _ D (R * F - Bᵀ * p109 A B Q R F) H hs hl ?_
  have hX := hx H
  rw [op109_apply, transpose_transpose] at hX
  exact hX

theorem l109_hessian (A : S109 n) (B : G109 n m) (D : G109 n l) (Q : S109 n)
    (R : S109 m) (F : G109 m n)
    (hP : DifferentiableAt ℝ (p109 A B Q R) F)
    (hL : DifferentiableAt ℝ (l109 A B D) F) :
    DifferentiableAt ℝ (grad109 A B D Q R) F ∧
      ∀ H, fderiv ℝ (grad109 A B D Q R) F H =
        (2 : ℝ) • ((R * H - Bᵀ * fderiv ℝ (p109 A B Q R) F H) * l109 A B D F +
          (R * F - Bᵀ * p109 A B Q R F) * fderiv ℝ (l109 A B D) F H) := by
  obtain ⟨hRF, dRF⟩ := l109_mul (x := F) (b := fun X => X)
    (differentiableAt_const R) differentiableAt_fun_id
  obtain ⟨hBP, dBP⟩ := l109_mul (differentiableAt_const Bᵀ) hP
  obtain ⟨hG, dG⟩ := l109_mul (hRF.fun_sub hBP) hL
  have hd := hG.hasFDerivAt.const_smul (2 : ℝ)
  refine ⟨hd.differentiableAt, fun H => (DFunLike.congr_fun hd.fderiv H).trans ?_⟩
  refine congrArg (fun M : G109 m n => (2 : ℝ) • M) ((dG H).trans ?_)
  refine congrArg (fun M : G109 m n => M * l109 A B D F +
    (R * F - Bᵀ * p109 A B Q R F) * fderiv ℝ (l109 A B D) F H) ?_
  refine (DFunLike.congr_fun (fderiv_fun_sub hRF hBP) H).trans ?_
  refine congrArg₂ (fun X Y : G109 m n => X - Y) ((dRF H).trans ?_) ((dBP H).trans ?_)
  · erw [fderiv_const_apply, fderiv_fun_id]
    change (0 : S109 m) * F + R * H = R * H
    rw [Matrix.zero_mul, zero_add]
  · erw [fderiv_const_apply]
    change (0 : G109 m n) * p109 A B Q R F + Bᵀ * fderiv ℝ (p109 A B Q R) F H = _
    rw [Matrix.zero_mul, zero_add]

open Asymptotics

private theorem l109_taylor_aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : V → ℝ) (p : V → V →L[ℝ] ℝ) (q : V →L[ℝ] V →L[ℝ] ℝ) (F : V)
    (h : ∀ᶠ Y in 𝓝 F, HasFDerivAt j (p Y) Y) (hp : HasFDerivAt p q F) :
    (fun H : V => j (F + H) - j F - p F H - (1/2 : ℝ) * q H H)
      =o[𝓝 0] (fun H : V => ‖H‖^2) := by
  rw [isLittleO_iff]
  intro ε hε
  have hr := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hp) hε
  rw [← map_add_left_nhds_zero F, eventually_map] at h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h.and hr)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
  intro H hH
  rw [dist_zero_right] at hH
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • H‖ ≤ ‖H‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hlocal (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    hb (y := t • H) (by rw [dist_zero_right]; exact (hseg t ht).trans_lt hH)
  let R := fun t : ℝ => j (F + t • H) - j F - t * p F H - (t * t) * ((1/2 : ℝ) * q H H)
  let R' := fun t : ℝ => (p (F + t • H) - p F - q (t • H)) H
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt R (R' t) t := by
    have ha : HasDerivAt (fun s : ℝ => F + s • H) H t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const H).const_add F
    have hj := (hlocal t ht).1.comp_hasDerivAt t ha
    have hi := hasDerivAt_id' t
    have hd₀ := ((hj.sub_const (j F)).sub (hi.mul_const (p F H))).sub
      ((hi.mul hi).mul_const ((1/2 : ℝ) * q H H))
    change HasDerivAt R _ t at hd₀
    convert hd₀ using 1
    simp only [R', sub_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have hu (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖R' t‖ ≤ ε * ‖H‖^2 := by
    have ht' := Set.Ico_subset_Icc_self ht
    have hb' := (hlocal t ht').2
    calc
      ‖R' t‖ ≤ ‖p (F + t • H) - p F - q (t • H)‖ * ‖H‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖H‖) * ‖H‖ := mul_le_mul_of_nonneg_right
        (hb'.trans (mul_le_mul_of_nonneg_left (hseg t ht') hε.le)) (norm_nonneg _)
      _ = _ := by ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := R) (f' := R')
    (fun t ht => (hd t ht).hasDerivWithinAt) hu
  simpa [R, Real.norm_of_nonneg (sq_nonneg ‖H‖)] using hm

theorem l109_taylor (j : G109 m n → ℝ) (g : G109 m n → G109 m n) (F : G109 m n)
    (h : ∀ᶠ Y in 𝓝 F, DifferentiableAt ℝ j Y ∧ ∀ H, fderiv ℝ j Y H = pair109 (g Y) H)
    (hg : DifferentiableAt ℝ g F) :
    (fun H : G109 m n => j (F + H) - j F - pair109 (g F) H -
      (1/2 : ℝ) * pair109 (fderiv ℝ g F H) H) =o[𝓝 0] (fun H : G109 m n => ‖H‖^2) := by
  have hpair : IsBilinearMap ℝ (pair109 (m := m) (n := n)) := by
    constructor
    · intro A B H
      simp [pair109, Matrix.add_mul]
    · intro c A H
      simp [pair109, Matrix.smul_mul]
    · intro A H K
      simp [pair109, Matrix.mul_add]
    · intro c A H
      simp [pair109, Matrix.mul_smul]
  let P : G109 m n →L[ℝ] G109 m n →L[ℝ] ℝ := hpair.toContinuousBilinearMap
  have hp := P.hasFDerivAt.comp F hg.hasFDerivAt
  refine l109_taylor_aux j (P ∘ g) (P.comp (fderiv ℝ g F)) F ?_ hp
  filter_upwards [h] with Y hY
  have he : fderiv ℝ j Y = P (g Y) := ContinuousLinearMap.ext hY.2
  change HasFDerivAt j (P (g Y)) Y
  rw [← he]
  exact hY.1.hasFDerivAt

theorem l109_loop (A : S109 n) (B : G109 n m) (F : G109 m n) :
    DifferentiableAt ℝ (loop109 A B) F ∧
    ∀ H, fderiv ℝ (loop109 A B) F H = -(B * H) := by
  have ha : DifferentiableAt ℝ (fun _ : G109 m n => A) F := differentiableAt_const _
  obtain ⟨hb, db⟩ := l109_mul (x := F) (b := fun X => X)
    (differentiableAt_const B) differentiableAt_fun_id
  refine ⟨ha.fun_sub hb, fun H => ?_⟩
  unfold loop109
  refine (DFunLike.congr_fun (fderiv_fun_sub ha hb) H).trans ?_
  erw [sub_apply, db H, fderiv_const_apply, fderiv_const_apply, fderiv_fun_id]
  change (0 : S109 n) - ((0 : G109 n m) * F + B * H) = _
  rw [Matrix.zero_mul, zero_add, zero_sub]

theorem l109_weight (Q : S109 n) (R : S109 m) (F : G109 m n) :
    DifferentiableAt ℝ (fun Y => -(Q + Yᵀ * R * Y)) F ∧
    ∀ H, fderiv ℝ (fun Y => -(Q + Yᵀ * R * Y)) F H =
      -(Hᵀ * R * F + Fᵀ * R * H) := by
  have hi : DifferentiableAt ℝ (fun Y => Y) F := differentiableAt_fun_id
  have hq : DifferentiableAt ℝ (fun _ : G109 m n => Q) F := differentiableAt_const _
  obtain ⟨ht, dt⟩ := l109_tr hi
  obtain ⟨hr, dr⟩ := l109_mul ht (differentiableAt_const R)
  obtain ⟨hp, dp⟩ := l109_mul hr hi
  refine ⟨(hq.fun_add hp).fun_neg, fun H => ?_⟩
  have hneg := (hq.fun_add hp).hasFDerivAt.fun_neg.fderiv
  refine (DFunLike.congr_fun hneg H).trans ?_
  rw [neg_apply]
  refine congrArg Neg.neg ((DFunLike.congr_fun (fderiv_fun_add hq hp) H).trans ?_)
  erw [add_apply, dp H, dr H, dt H, fderiv_const_apply, fderiv_const_apply, fderiv_fun_id]
  change (0 : S109 n) + ((Hᵀ * R + Fᵀ * (0 : S109 m)) * F + Fᵀ * R * H) = _
  rw [Matrix.mul_zero, add_zero, zero_add]

theorem l109_unit (A : S109 n) (ha : h109 A) : IsUnit (op109 A) :=
  l109_inv A ha l109_syl

theorem l109_safe (A : S109 n) (B : G109 n m) (F : G109 m n)
    (ha : h109 (loop109 A B F)) : ∀ᶠ Y in 𝓝 F, h109 (loop109 A B Y) :=
  (l109_loop A B F).1.continuousAt ((h109_open n).mem_nhds ha)

theorem l109_sym (A C : S109 n) (hu : IsUnit (op109 A)) (hc : Cᵀ = C) :
    (solve109 A C)ᵀ = solve109 A C := by
  apply l109_unique A C _ hu
  have he := congrArg Matrix.transpose (l109_solve A C hu)
  rw [op109_apply, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, hc, add_comm] at he
  exact he

theorem l109_state (A : S109 n) (B : G109 n m) (D : G109 n l) (F : G109 m n)
    (ha : h109 (loop109 A B F)) :
    op109 (loop109 A B F) (l109 A B D F) = -(D * Dᵀ) :=
  l109_solve _ _ (l109_unit _ ha)

theorem l109_observe (A : S109 n) (B : G109 n m) (Q : S109 n) (R : S109 m) (F : G109 m n)
    (ha : h109 (loop109 A B F)) :
    op109 (loop109 A B F)ᵀ (p109 A B Q R F) = -(Q + Fᵀ * R * F) :=
  l109_solve _ _ (l109_unit _ (l109_trans _ ha))

theorem l109_Lsym (A : S109 n) (B : G109 n m) (D : G109 n l) (F : G109 m n)
    (ha : h109 (loop109 A B F)) : (l109 A B D F)ᵀ = l109 A B D F := by
  refine l109_sym _ _ (l109_unit _ ha) ?_
  rw [transpose_neg, transpose_mul, transpose_transpose]

theorem l109_Psym (A : S109 n) (B : G109 n m) (Q : S109 n) (R : S109 m) (F : G109 m n)
    (hq : Qᵀ = Q) (hr : Rᵀ = R) (ha : h109 (loop109 A B F)) :
    (p109 A B Q R F)ᵀ = p109 A B Q R F := by
  refine l109_sym _ _ (l109_unit _ (l109_trans _ ha)) ?_
  rw [transpose_neg, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    hq, hr, Matrix.mul_assoc]

theorem l109_diff_L (A : S109 n) (B : G109 n m) (D : G109 n l) (F : G109 m n)
    (ha : h109 (loop109 A B F)) : DifferentiableAt ℝ (l109 A B D) F :=
  l109_diff_solve (l109_loop A B F).1 (differentiableAt_const (-(D * Dᵀ))) (l109_unit _ ha)

theorem l109_diff_P (A : S109 n) (B : G109 n m) (Q : S109 n) (R : S109 m) (F : G109 m n)
    (ha : h109 (loop109 A B F)) : DifferentiableAt ℝ (p109 A B Q R) F :=
  l109_diff_solve (l109_tr (l109_loop A B F).1).1 (l109_weight Q R F).1
    (l109_unit _ (l109_trans _ ha))

theorem l109_dL (A : S109 n) (B : G109 n m) (D : G109 n l) (F : G109 m n)
    (ha : h109 (loop109 A B F)) (H : G109 m n) :
    op109 (loop109 A B F) (fderiv ℝ (l109 A B D) F H) =
      B * H * l109 A B D F + (B * H * l109 A B D F)ᵀ := by
  have he := (l109_safe A B F ha).mono fun Y h => l109_state A B D Y h
  have hh := l109_implicit (l109_loop A B F).1 (l109_diff_L A B D F ha)
    (differentiableAt_const (-(D * Dᵀ))) he H
  refine hh.trans ?_
  erw [(l109_loop A B F).2 H, fderiv_const_apply]
  simp only [zero_apply, Matrix.neg_mul, transpose_neg,
    Matrix.mul_neg, transpose_mul, l109_Lsym A B D F ha]
  abel

theorem l109_dP (A : S109 n) (B : G109 n m) (Q : S109 n) (R : S109 m) (F : G109 m n)
    (hq : Qᵀ = Q) (hr : Rᵀ = R) (ha : h109 (loop109 A B F)) (H : G109 m n) :
    op109 (loop109 A B F)ᵀ (fderiv ℝ (p109 A B Q R) F H) =
      -((R * F - Bᵀ * p109 A B Q R F)ᵀ * H + Hᵀ * (R * F - Bᵀ * p109 A B Q R F)) := by
  have he := (l109_safe A B F ha).mono fun Y h => l109_observe A B Q R Y h
  obtain ⟨ht, dt⟩ := l109_tr (l109_loop A B F).1
  have hh := l109_implicit ht (l109_diff_P A B Q R F ha) (l109_weight Q R F).1 he H
  refine hh.trans ?_
  erw [dt H, (l109_loop A B F).2 H, (l109_weight Q R F).2 H]
  simp only [transpose_transpose, transpose_neg, transpose_sub, transpose_mul, hr,
    l109_Psym A B Q R F hq hr ha, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

theorem prove_claim_1 : claim_1 := by
  intro n m l A B D Q R F hq hr ha
  dsimp only
  have h := l109_safe A B F ha
  have hp := l109_diff_P A B Q R F ha
  have hl := l109_diff_L A B D F ha
  have hs := l109_state A B D F ha
  have ho := l109_observe A B Q R F ha
  rw [op109_apply, transpose_transpose] at ho
  have hj : ∀ᶠ Y in 𝓝 F, DifferentiableAt ℝ (j109 A B D Q R) Y ∧
      ∀ H, fderiv ℝ (j109 A B D Q R) Y H = pair109 (grad109 A B D Q R Y) H := by
    filter_upwards [h] with Y hy
    exact l109_cost A B D Q R Y (l109_diff_P A B Q R Y hy) (l109_Lsym A B D Y hy)
      (l109_state A B D Y hy) (l109_dP A B Q R Y hq hr hy)
  have hg := l109_hessian A B D Q R F hp hl
  refine ⟨h, l109_unit _ ha, l109_unit _ (l109_trans _ ha), hs, ho, hp, hl,
    hj.self_of_nhds.1, hj.self_of_nhds.2, hg.1, ?_, l109_taylor _ _ F hj hg.1⟩
  intro H
  refine ⟨l109_dL A B D F ha H, ?_, hg.2 H⟩
  have dh := l109_dP A B Q R F hq hr ha H
  rw [op109_apply, transpose_transpose] at dh
  refine dh.trans ?_
  simp only [transpose_sub, transpose_mul, transpose_transpose, hr, l109_Psym A B Q R F hq hr ha,
    Matrix.mul_sub, Matrix.sub_mul]
  abel

end Audit.A11444
