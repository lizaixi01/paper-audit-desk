import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Audit.A10903
import Audit.A10903s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11352

open Audit.A10903 Audit.A10903s14 Matrix Real
open scoped Classical Matrix ContDiff BigOperators
variable {m n d r k : ℕ}

def arcEvent (U : RMat m r) (V : RMat n r) (s : GridV r)
    (μ ε δ lo C : ℝ) (E : Obs m n) : Prop :=
  ∀ g f, localLift U V μ δ g f →
    ∃ G H, grassGrad (energyAt (makeM U s V) E μ ε) (g.X 1) (f.X 1) G H ∧
      C*n*ε^2*lo^4*(vSq g.θ+vSq f.θ) ≤ fSq G+fSq H

def arcBridge : Prop :=
  ∀ {m n r : ℕ} (U : RMat m r) (V : RMat n r) (s : GridV r)
    (μ ε δ lo C : ℝ) (E : Obs m n),
    sizeOK m n r → frame U → frame V → 0 < μ → tube U μ → tube V μ →
    0 ≤ δ → δ ≤ 1 →
    (arcEvent U V s μ ε δ lo C E ↔ gradientEvent U V s μ ε δ lo C E)

theorem arCost (M : RMat m n) (E : Obs m n) (μ ε : ℝ) :
    energyAt (r:=r) M E μ ε = completionCost M E μ ε := by
  funext X Y
  unfold energyAt costF completionCost
  refine congrArg (· + _) (congrArg sInf (congrArg Set.range ?_))
  funext K
  unfold lossF
  ring

theorem Costrow (A : RMat d r) (R : RMat r r) (hR : rotM R) (i : Fin d) :
    vSq ((A*R) i) = vSq (A i) := by
  have h : A*R*(A*R)ᵀ = A*Aᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR.2, Matrix.one_mul]
  simpa only [vSq, pow_two, Matrix.mul_apply, transpose_apply] using
    congrArg (fun B => B i i) h

theorem arInvariant (M : RMat m n) (E : Obs m n) (μ ε : ℝ)
    (R S : RMat r r) (hR : rotM R) (hS : rotM S) (X : RMat m r) (Y : RMat n r) :
    completionCost M E μ ε (X*R) (Y*S) = completionCost M E μ ε X Y := by
  rw [← arCost]
  simp only [energyAt, costF, costG, Costrow X R hR, Costrow Y S hS]
  refine congrArg (· + _) (congrArg sInf ?_)
  have h (K : RMat r r) : lossF M E (X*R) (Y*S) K = lossF M E X Y (R*K*Sᵀ) := by
    simp only [lossF, transpose_mul, Matrix.mul_assoc]
  ext t
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨R*K*Sᵀ, (h K).symm⟩
  · rintro ⟨K, rfl⟩
    refine ⟨Rᵀ*K*S, ?_⟩
    rw [h, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hR.2, Matrix.one_mul,
        Matrix.mul_assoc K, hS.2, Matrix.mul_one]

open Asymptotics Topology in
lemma Curveo (f : ℝ → ℝ) (b : ℝ) :
    errTwo f (f 0) b ↔ (fun t => f t - f 0 - b*t) =O[𝓝 0] (fun t => t^2) := by
  constructor
  · rintro ⟨C, h, _, hh, H⟩
    refine IsBigO.of_bound C (Metric.eventually_nhds_iff_ball.mpr ⟨h, hh, ?_⟩)
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_sq] using H
  · intro H
    obtain ⟨C, hC, h, hh, B⟩ := H.exists_mem_basis Metric.nhds_basis_ball
    refine ⟨C, h, hC, hh, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_sq] using B

open Asymptotics Topology in
lemma Curvet {f : ℝ → ℝ} {b h : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioo (-h) h)) (hd : HasDerivAt f b 0) :
    errTwo f (f 0) b := by
  have hx : (0 : ℝ) ∈ Set.Ioo (-h) h := ⟨neg_lt_zero.mpr hh, hh⟩
  have hn := isOpen_Ioo.mem_nhds hx
  have T := (taylor_isLittleO (convex_Ioo (-h) h) hx (contDiffOn_infty.mp hf 2)).isBigO
  rw [nhdsWithin_eq_nhds.mpr hn] at T
  let c := (2:ℝ)⁻¹ * iteratedDerivWithin 2 f (Set.Ioo (-h) h) 0
  have B := (isBigO_refl (fun t : ℝ => (t-0)^2) (𝓝 0)).const_mul_left c
  apply (Curveo f b).mpr
  refine (T.add B).congr (fun t => ?_) (fun t => by simp)
  rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0]
  simp [c, iteratedDerivWithin_one, derivWithin_of_mem_nhds hn, hd.deriv]
  ring

theorem arCurve (X W : RMat d r) (p : ℝ → RMat d r) :
    pathJet p X W ↔ frameCurve X W p := by
  constructor
  · rintro ⟨h0, hw, ⟨h, hh, H⟩, D⟩
    refine ⟨h0, hw, ?_, h, hh, fun t ht => (H t (abs_lt.mpr ht)).1, ?_⟩
    · intro i j
      rw [← h0] at D
      have B := (Curveo (fun t => p t i j) (W i j)).mp (D i j)
      rw [hasDerivAt_iff_isLittleO]
      simpa only [sub_zero, smul_eq_mul, mul_comm _ (W i j)] using
        B.trans_isLittleO (Asymptotics.isLittleO_pow_id (by decide : 1 < 2))
    · intro i j
      exact isOpen_Ioo.contDiffOn_iff.mpr fun _ ht =>
        contDiffAt_infty.mpr (H _ (abs_lt.mpr ht) |>.2 i j)
  · rintro ⟨h0, hw, D, h, hh, H, S⟩
    refine ⟨h0, hw, ⟨h, hh, fun t ht => ⟨H t (abs_lt.mp ht), ?_⟩⟩, ?_⟩
    · exact fun i j => contDiffAt_infty.mp ((S i j).contDiffAt
        (isOpen_Ioo.mem_nhds (abs_lt.mp ht)))
    · rw [← h0]
      exact fun i j => Curvet hh (S i j) (D i j)

theorem arGrad (F : RMat m r → RMat n r → ℝ) (X : RMat m r) (Y : RMat n r)
    (P : RMat m r) (Q : RMat n r) :
    grassGrad F X Y P Q ↔ pairGradient F X Y P Q := by
  constructor
  · rintro ⟨a, b, H⟩
    exact ⟨a, b, fun W Z x y hx hy =>
      H x y W Z ((arCurve X W x).mpr hx) ((arCurve Y Z y).mpr hy)⟩
  · rintro ⟨a, b, H⟩
    exact ⟨a, b, fun x y W Z hx hy =>
      H W Z x y ((arCurve X W x).mp hx) ((arCurve Y Z y).mp hy)⟩

lemma Covargram (X P : RMat d r) {R : RMat r r} (hR : rotM R) :
    X*R*(P*R)ᵀ = X*Pᵀ := by
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X R, hR.2, Matrix.mul_one]

theorem arPairing (X P : RMat d r) (R : RMat r r) (hR : rotM R) :
    framePairing (X*R) (P*R) = framePairing X P :=
  congrArg Matrix.trace (Covargram X P hR)

theorem arTube (X : RMat d r) (R : RMat r r) (hR : rotM R) (μ : ℝ) :
    tube (X*R) μ ↔ tube X μ := by
  apply forall_congr'
  intro i
  have e := congrArg (fun A : RMat d d => A i i) (Covargram X X hR)
  simp only [Matrix.mul_apply, transpose_apply] at e
  simp only [vSq, sq, Matrix.mul_apply, e]

lemma Covarcurve {X W : RMat d r} {x : ℝ → RMat d r} {R : RMat r r}
    (hR : rotM R) (hx : frameCurve X W x) :
    frameCurve (X*R) (W*R) (fun t => x t*R) := by
  obtain ⟨e,z,D,h,p,N,C⟩ := hx
  refine ⟨by simp only [e], ?_, ?_, h, p, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, z,
      Matrix.zero_mul, Matrix.mul_zero]
  · intro i j
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun a _ => (D i a).mul_const (R a j)
  · intro t ht
    unfold normalizedFrame
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (x t)ᵀ, N t ht,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hR.1]
  · intro i j
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun a _ => (C i a).mul contDiffOn_const

lemma Covarzero {X P : RMat d r} {R : RMat r r} (hR : rotM R)
    (h : Pᵀ * (X*R) = 0) : (P*Rᵀ)ᵀ * X = 0 := by
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, hR.2, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero] using congrArg (fun A => R*A*Rᵀ) h

theorem arCovar (F : RMat m r → RMat n r → ℝ) (R S : RMat r r) (hR : rotM R)
    (hS : rotM S) (hF : ∀ X Y, F (X*R) (Y*S) = F X Y) (X P : RMat m r)
    (Y Q : RMat n r) (hg : pairGradient F (X*R) (Y*S) P Q) :
    pairGradient F X Y (P*Rᵀ) (Q*Sᵀ) := by
  refine ⟨Covarzero hR hg.1, Covarzero hS hg.2.1, ?_⟩
  intro W Z x y hx hy
  rw [← arPairing (P*Rᵀ) W R hR, ← arPairing (Q*Sᵀ) Z S hS,
    Matrix.mul_assoc P, Matrix.mul_assoc Q, hR.1, hS.1, Matrix.mul_one, Matrix.mul_one]
  simpa only [hF] using hg.2.2 _ _ _ _ (Covarcurve hR hx) (Covarcurve hS hy)

theorem Anglesum (T R : RMat r r) (θ : GridV r) (hR : Rᵀ * R = 1) (hb : angleBand θ)
    (ht : T = R * diagonal (fun j => cos (θ j)) * Rᵀ) :
    ∑ j, arccos (√((isHermitian_conjTranspose_mul_self T).eigenvalues j)) ^ 2 = vSq θ := by
  have he : Finset.univ.val.map (isHermitian_conjTranspose_mul_self T).eigenvalues =
      Finset.univ.val.map (fun j => cos (θ j) ^ 2) := by
    refine (isHermitian_conjTranspose_mul_self T).roots_charpoly_eq_eigenvalues.symm.trans ?_
    simp only [ht, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, hR, one_mul, charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, hR, mul_one, diagonal_mul_diagonal, charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, sq]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have hs := congrArg (fun a : Multiset ℝ => (a.map fun x => arccos (√x) ^ 2).sum) he
  simp only [Multiset.map_map] at hs
  refine hs.trans (show ∑ j, arccos (√(cos (θ j) ^ 2)) ^ 2 = vSq θ from ?_)
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨ha, hb'⟩ := hb j
  rw [sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hb'⟩),
    arccos_cos ha (by linarith [pi_pos])]

theorem arAngle (g : Arc d r) (hg : g.valid) :
    frame (g.X 1) ∧ angleSq (g.X 1) g.U = vSq g.θ := by
  obtain ⟨hd, -, -, hU, hL, ⟨hr, hr'⟩, hb, hz⟩ := hg
  unfold frame at hU hL
  let c := fun j => cos (g.θ j)
  let s := fun j => sin (g.θ j)
  let P := g.U * g.R * diagonal c
  let Q := g.L * diagonal s
  have hx : g.X 1 = (P + Q) * g.Rᵀ := by simp [Arc.X, Arc.mix, Arc.axes, Arc.A, P, Q, c, s]
  have hu : g.Uᵀ * Q = 0 := by
    unfold Q
    rw [← Matrix.mul_assoc]
    ext i j
    by_cases h : g.θ j = 0
    · simp [s, h]
    · simp [hz j h i]
  have hm : (P + Q)ᵀ * g.U = (d : ℝ) • (diagonal c * g.Rᵀ) := by
    have hq : Qᵀ * g.U = 0 := by simpa using congrArg Matrix.transpose hu
    rw [transpose_add, Matrix.add_mul, hq, add_zero]
    simp [P, Matrix.mul_assoc, hU]
  have hp : (P + Q)ᵀ * P = (d : ℝ) • (diagonal c * diagonal c) := by
    change (P + Q)ᵀ * (g.U * g.R * diagonal c) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, smul_mul, Matrix.mul_assoc, hr]
    simp
  have hq : (P + Q)ᵀ * Q = (d : ℝ) • (diagonal s * diagonal s) := by
    have hpq : Pᵀ * Q = 0 := by simp [P, Matrix.mul_assoc, hu]
    rw [transpose_add, Matrix.add_mul, hpq, zero_add]
    unfold Q
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.Lᵀ, hL]
    simp
  rw [hx]
  constructor
  · have hf : (P + Q)ᵀ * (P + Q) = (d : ℝ) • (1 : RMat r r) := by
      rw [Matrix.mul_add, hp, hq, ← smul_add, diagonal_mul_diagonal,
        diagonal_mul_diagonal, diagonal_add]
      simp only [c, s, ← sq, cos_sq_add_sin_sq, diagonal_one]
    unfold frame
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc g.R, hf]
    simp [hr']
  · unfold angleSq
    apply Anglesum _ g.R g.θ hr hb
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hm, Matrix.mul_smul,
      inv_smul_smul₀ (by positivity : (d : ℝ) ≠ 0), ← Matrix.mul_assoc]

theorem arSpectral (U X : RMat d r) (hd : 0 < d) (hU : frame U) (hX : frame X)
    (hs : angleSq X U ≤ 1) :
    ∃ (R P : RMat r r) (c : GridV r), rotM R ∧ rotM P ∧ (∀ i, 0 < c i ∧ c i ≤ 1) ∧
      (U * R)ᵀ * (X * P) = (d : ℝ) • diagonal c ∧
      angleSq X U = vSq (fun i => arccos (c i)) := by
  have hd' : 0 < (d : ℝ) := by positivity
  let T := (d : ℝ)⁻¹ • (Xᵀ * U)
  let h := isHermitian_conjTranspose_mul_self T
  let R : RMat r r := h.eigenvectorUnitary
  let c := fun i => √(h.eigenvalues i)
  have hc (i) : 0 < c i := by
    apply arccos_lt_pi_div_two.mp
    have hi : arccos (c i) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun j => arccos (c j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
    exact ((sq_le_one_iff₀ (arccos_nonneg _)).mp hi).trans_lt
      (by simpa using sin_lt pi_div_two_pos)
  have hR : Rᵀ * R = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have ht : (T * R)ᵀ * (T * R) = diagonal c * diagonal c := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    change star R * (Tᴴ * T) * R = diagonal h.eigenvalues at e
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at e
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Rᵀ,
      ← conjTranspose_eq_transpose_of_trivial T, e, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i =>
      (Real.mul_self_sqrt (eigenvalues_conjTranspose_mul_self_nonneg T i)).symm)
  let D := diagonal fun i => (c i)⁻¹
  have hD : diagonal c * D = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    exact funext fun i => mul_inv_cancel₀ (hc i).ne'
  have hD' := mul_eq_one_comm.mp hD
  let P := T * R * D
  have hP : Pᵀ * P = 1 := by
    unfold P
    rw [transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc D, ht,
      ← Matrix.mul_assoc D, hD', Matrix.one_mul, hD]
  have ha : (X * P)ᵀ * (U * R) = (d : ℝ) • diagonal c := by
    have hu : Xᵀ * U = (d : ℝ) • T := (smul_inv_smul₀ hd'.ne' _).symm
    have hp : P * diagonal c = T * R := by
      unfold P
      rw [Matrix.mul_assoc, hD', Matrix.mul_one]
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ, hu, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, ← hp, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hb : (U * R)ᵀ * (X * P) = (d : ℝ) • diagonal c := by
    simpa only [transpose_mul, transpose_transpose, transpose_smul, diagonal_transpose]
      using congrArg Matrix.transpose ha
  refine ⟨R, P, c, ⟨hR, mul_eq_one_comm.mp hR⟩, ⟨hP, mul_eq_one_comm.mp hP⟩,
    fun i => ⟨hc i, ?_⟩, hb, rfl⟩
  have hf (A : RMat d r) (Q : RMat r r) (a : frame A) (q : Qᵀ * Q = 1) :
      (A * Q)ᵀ * (A * Q) = (d : ℝ) • (1 : RMat r r) := by
    unfold frame at a
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Qᵀ, a, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, q]
  have hn : 0 ≤ ((U * R - X * P)ᵀ * (U * R - X * P)) i i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hf U R hU hR,
    hf X P hX hP, ha, hb] at hn
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
    smul_eq_mul, mul_one] at hn
  apply le_of_mul_le_mul_left _ hd'
  linarith

theorem arLift (U X : RMat d r) (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (hU : frame U) (hX : frame X) (R P : RMat r r) (c : GridV r)
    (hR : rotM R) (hP : rotM P) (hc : ∀ i, 0 < c i ∧ c i ≤ 1)
    (hcross : (U * R)ᵀ * (X * P) = (d : ℝ) • diagonal c) :
    ∃ (g : Arc d r) (Q : RMat r r), g.valid ∧ g.U = U ∧
      g.θ = (fun i => arccos (c i)) ∧ rotM Q ∧ g.X 1 = X * Q := by
  let A := U * R
  let B := X * P
  let D := B - A * diagonal c
  let t := fun i => arccos (c i)
  have ht : angleBand t := fun i =>
    ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (hc i).1.le⟩
  have co (i) : cos (t i) = c i := cos_arccos (by linarith [(hc i).1]) (hc i).2
  have sn (i) (h : t i ≠ 0) : sin (t i) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (ht i).1 (Ne.symm h))
      (by linarith [(ht i).2, pi_pos])).ne'
  have fr (Y : RMat d r) (Z : RMat r r) (hy : frame Y) (hz : rotM Z) :
      (Y * Z)ᵀ * (Y * Z) = (d : ℝ) • (1 : RMat r r) := by
    unfold frame at hy
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hy,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hz.1]
  have aa := fr U R hU hR
  change Aᵀ * B = _ at hcross
  have ad : Aᵀ * D = 0 := by
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Aᵀ A, hcross, aa, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have dd (i j) : Dᵀ i ⬝ᵥ Dᵀ j = (d : ℝ) * (1 : RMat r r) i j * sin (t j) ^ 2 := by
    have ba : Bᵀ * A = (d : ℝ) • diagonal c := by
      rw [← transpose_transpose A, ← transpose_mul, hcross, transpose_smul, diagonal_transpose]
    change (Dᵀ * D) i j = _
    rw [show Dᵀ = Bᵀ - diagonal c * Aᵀ by simp [D, transpose_mul], Matrix.sub_mul,
      Matrix.mul_assoc, ad, Matrix.mul_zero, sub_zero]
    unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Bᵀ A, ba, fr X P hX hP, Matrix.smul_mul, sin_sq, co]
    by_cases h : i = j
    · subst i
      simp
      ring
    · simp [h]
  let L : RMat d r := (Matrix.of fun i =>
    if t i = 0 then Aᵀ i else (sin (t i))⁻¹ • Dᵀ i)ᵀ
  have li (i) : Lᵀ i = if t i = 0 then Aᵀ i else (sin (t i))⁻¹ • Dᵀ i := rfl
  have az (i j) : Aᵀ i ⬝ᵥ Dᵀ j = 0 := congrArg (fun M => M i j) ad
  have fl : frame L := by
    ext i j
    change Lᵀ i ⬝ᵥ Lᵀ j = _
    rw [li, li, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hi hj hj
    · exact congrArg (fun M => M i j) aa
    · simp [dotProduct_smul, az, show i ≠ j from fun h => hj (h ▸ hi)]
    · rw [smul_dotProduct, dotProduct_comm, az]
      simp [show i ≠ j from fun h => hi (h.symm ▸ hj)]
    · rw [smul_dotProduct, dotProduct_smul, dd, smul_eq_mul, smul_eq_mul]
      by_cases h : i = j
      · subst i
        field_simp [sn j hj]
      · simp [h]
  refine ⟨⟨U,L,R,t⟩, P * Rᵀ, ⟨hd,hr,hrd,hU,fl,hR,ht,?_⟩, rfl, rfl, ⟨?_,?_⟩, ?_⟩
  · intro j hj i
    have ud : Uᵀ * D = 0 := by
      have e := congrArg (R * ·) ad
      simpa only [A, transpose_mul, ← Matrix.mul_assoc, hR.2, Matrix.one_mul, Matrix.mul_zero] using e
    change Uᵀ i ⬝ᵥ Lᵀ j = 0
    rw [li, ite_eq_right hj, dotProduct_smul, show Uᵀ i ⬝ᵥ Dᵀ j = 0 from
      congrArg (fun M => M i j) ud, smul_zero]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP.1,
      Matrix.one_mul, hR.2]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR.1,
      Matrix.one_mul, hP.2]
  · change (A * diagonal (fun i => cos (t i * 1)) + L * diagonal (fun i => sin (t i * 1))) * Rᵀ = _
    rw [← Matrix.mul_assoc X]
    congr 1
    ext i j
    rw [Matrix.add_apply, mul_diagonal, mul_diagonal, mul_one, co, ← transpose_apply L j i, li]
    split_ifs with h
    · have dz : Dᵀ j = 0 := dotProduct_self_eq_zero.mp (by rw [dd, h]; simp)
      have z := congrFun dz i
      simp only [D, transpose_apply, Matrix.sub_apply, mul_diagonal, Pi.zero_apply] at z
      rw [h, sin_zero, mul_zero, add_zero]
      exact (sub_eq_zero.mp z).symm
    · simp only [Pi.smul_apply, smul_eq_mul, transpose_apply, D, Matrix.sub_apply, mul_diagonal, B]
      rw [mul_comm ((sin _)⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ (sn j h)]
      ring

private theorem Paramμ {V : RMat n r} {μ : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hv : frame V) (ht : tube V μ) : 0 < μ := by
  by_contra! h
  let j : Fin r := ⟨0, hr⟩
  have e := congrArg (fun M : RMat r r => M j j) hv
  simp [Matrix.mul_apply, ← sq] at e
  have hsum : ∑ i, (V i j)^2 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => le_trans ?_
      ((ht i).trans (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))
    exact Finset.single_le_sum (f := fun a => (V i a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [e] at hsum
  exact (not_le.mpr (Nat.cast_pos.mpr hn)) hsum

private theorem Paramaux (hr : 0 < r) (f : Fin m → Fin n → ℝ) :
    ∃ b : ℝ, ∀ i j, |f i j| ≤ b * √r := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun p : Fin m × Fin n => |f p.1 p.2|)).bddAbove
  refine ⟨b / √r, fun i j => ?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  exact h ⟨(i,j), rfl⟩

private theorem Paramorder (m n r : ℕ) (a lo hi μ : ℝ) :
    a*μ*r*√((m:ℝ)/n)*(hi/lo)^2*max (log n) (μ*r*√((m:ℝ)/n)*(hi/lo)^4) =
      a*(hi/lo)^2*regScale m n r lo hi μ := by
  unfold regScale asp
  ac_rfl

private theorem Paramshrink {a lo hi μ δ : ℝ} (sz : sizeOK m n r)
    (ha : 0 < a) (hl : 0 < lo) (lh : lo ≤ hi) (hm : 0 < μ)
    (hd : δ ≤ lo / ((a+1)*hi))
    (ht : (a+1)*(hi/lo)^2*regScale m n r lo hi μ ≤ density m n k) :
    δ ≤ lo/(a*hi) ∧ δ ≤ 1 ∧ 0 < k ∧
      a*(hi/lo)^2*regScale m n r lo hi μ ≤ density m n k := by
  have hh := hl.trans_le lh
  have hn := sz.1.1
  have hp := hn.trans_le sz.1.2
  have hr := sz.2.1
  have hs : 0 < regScale m n r lo hi μ := by
    unfold regScale asp
    exact mul_pos (by positivity) (lt_max_of_lt_right (by positivity))
  refine ⟨hd.trans (div_le_div_of_nonneg_left hl.le (by positivity) ?_),
    hd.trans ((div_le_one (by positivity)).mpr (lh.trans ?_)), ?_, le_trans ?_ ht⟩
  · rw [add_mul, one_mul]
    exact le_add_of_nonneg_right hh.le
  · rw [add_mul, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  · have hε : 0 < density m n k := lt_of_lt_of_le (by positivity) ht
    by_contra! h
    simp [density, Nat.eq_zero_of_le_zero h] at hε
  · gcongr
    exact le_add_of_nonneg_right zero_le_one

private theorem Paramevent (bridge : arcBridge) {U : RMat m r} {V : RMat n r}
    {s : GridV r} {lo hi μ δ : ℝ} (C : ℝ) (p : regParams U s V lo hi μ k)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    pFixed m n k (arcEvent U V s μ (density m n k) δ lo C) =
      pFixed m n k (gradientEvent U V s μ (density m n k) δ lo C) := by
  rcases p with ⟨⟨sz,u,v,_⟩,_,hm,tu,tv,_⟩
  rw [funext fun E => propext (bridge U V s μ (density m n k) δ lo C E sz u v hm tu tv h0 h1)]

theorem arParams (bridge : arcBridge) : Audit.A10903.claim_14 ↔ Audit.A10903s14.claim_1 := by
  constructor
  · rintro ⟨a,C,ha,hC,H⟩
    refine ⟨a+1,C,by positivity,hC,?_⟩
    intro m n r k hn nm hr rn km U V s μ _ lo hi δ u v hs hl h tu tv _
    dsimp only
    intro ht hd
    have sz : sizeOK m n r := ⟨⟨hn,nm⟩,hr,rn⟩
    have lh := (h ⟨0,hr⟩).1.trans (h ⟨0,hr⟩).2
    have hm := Paramμ hn hr v tv
    rw [Paramorder] at ht
    obtain ⟨d,d1,hk,t⟩ := Paramshrink sz ha hl lh hm hd ht
    have p : regParams U s V lo hi μ k :=
      ⟨⟨sz,u,v,hs,fun j => hl.trans_le (h j).1⟩,⟨hl,lh,h⟩,hm,tu,tv,hk,km⟩
    change _ ≤ pFixed m n k (gradientEvent U V s μ (density m n k) δ lo C)
    by_cases d0 : 0 ≤ δ
    · rw [← Paramevent bridge C p d0 d1]
      exact H m n r k U s V lo hi μ δ p d0 d t
    · have all : ∀ E, gradientEvent U V s μ (density m n k) δ lo C E := by
        intro E X Y _ _ _ _ d2 e
        exact (d0 ((sqrt_nonneg _).trans e)).elim
      have pos : 0 < ((Finset.univ : Obs m n).powersetCard k).card := by
        rw [Finset.card_powersetCard]
        simpa using Nat.choose_pos km
      dsimp only [pFixed]
      rw [Finset.filter_true_of_mem (fun E _ => all E), div_self (by positivity)]
      exact sub_le_self _ (by positivity)
  · rintro ⟨a,C,ha,hC,H⟩
    refine ⟨a+1,C,by positivity,hC,?_⟩
    intro m n r k U s V lo hi μ δ p d0 hd ht
    have ep := Paramevent bridge C p d0
    obtain ⟨⟨sz,u,v,hs,_⟩,⟨hl,lh,h⟩,hm,tu,tv,_,km⟩ := p
    obtain ⟨d,d1,_,t⟩ := Paramshrink sz ha hl lh hm hd ht
    change _ ≤ pFixed m n k (arcEvent U V s μ (density m n k) δ lo C)
    rw [ep d1]
    obtain ⟨b,hb⟩ := Paramaux sz.2.1 (fun i : Fin m => fun j : Fin n =>
      ∑ z, U i z * (s z / s ⟨0,sz.2.1⟩) * V j z)
    rw [← Paramorder] at t
    exact H m n r k sz.1.1 sz.1.2 sz.2.1 sz.2.2 km U V s μ b lo hi δ
      u v hs hl h tu tv hb t d

theorem arSquare (X : RMat d r) : framePairing X X = fSq X := by
  simp only [framePairing, fSq, vSq, sq]

theorem arRotT {R : RMat r r} (h : rotM R) : rotM Rᵀ := by
  simpa only [rotM, transpose_transpose] using And.intro h.2 h.1

theorem arNonneg (U X : RMat d r) : 0 ≤ angleSq X U := by
  unfold angleSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem arRep (U X : RMat d r) (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (hU : frame U) (hX : frame X) (hs : angleSq X U ≤ 1) :
    ∃ (g : Arc d r) (Q : RMat r r), g.valid ∧ g.U = U ∧ rotM Q ∧
      g.X 1 = X * Q ∧ vSq g.θ = angleSq X U := by
  obtain ⟨R,P,c,hR,hP,hc,hcr,ha⟩ := arSpectral U X hd hU hX hs
  obtain ⟨g,Q,hg,hu,ht,hQ,hx⟩ := arLift U X hd hr hrd hU hX R P c hR hP hc hcr
  exact ⟨g,Q,hg,hu,hQ,hx,by rw [ha,ht]⟩

theorem arBridge : arcBridge := by
  intro m n r U V s μ ε δ lo C E hsz hU hV hμ tu tv hδ hu
  obtain ⟨⟨hn,hnm⟩,hr,hrn⟩ := hsz
  unfold arcEvent gradientEvent
  dsimp only
  constructor
  · intro ha X Y hx hy tx ty hb
    have hd : angleSq X U + angleSq Y V ≤ δ^2 := (Real.sqrt_le_iff.mp hb).2
    have h1 : angleSq X U + angleSq Y V ≤ 1 := hd.trans (by nlinarith)
    obtain ⟨g,R,hg,gu,hR,gx,ga⟩ := arRep U X (hn.trans_le hnm) hr
      (hrn.trans hnm) hU hx ((le_add_of_nonneg_right (arNonneg V Y)).trans h1)
    obtain ⟨f,S,hf,fv,hS,fy,fa⟩ := arRep V Y hn hr hrn hV hy
      ((le_add_of_nonneg_left (arNonneg U X)).trans h1)
    have tg : tube (g.X 1) (4*μ) := by rw [gx]; exact (arTube X R hR _).mpr tx
    have tf : tube (f.X 1) (4*μ) := by rw [fy]; exact (arTube Y S hS _).mpr ty
    have ok : localLift U V μ δ g f :=
      ⟨gu,fv,hnm,hg,hf,hμ,by rw [ga,fa]; exact hd,gu.symm ▸ tu,fv.symm ▸ tv,tg,tf⟩
    obtain ⟨P,Q,hg',hp⟩ := ha g f ok
    rw [gx,fy,arCost,arGrad] at hg'
    rw [ga,fa] at hp
    refine ⟨P*Rᵀ,Q*Sᵀ,arCovar _ R S hR hS
      (arInvariant (makeM U s V) E μ ε R S hR hS) X P Y Q hg',?_⟩
    rw [arPairing _ _ _ (arRotT hR),arPairing _ _ _ (arRotT hS),arSquare,arSquare]
    exact hp
  · intro hb g f hz
    obtain ⟨gu,fv,_,hg,hf,_,hd,_,_,tg,tf⟩ := hz
    obtain ⟨hx,ga⟩ := arAngle g hg
    obtain ⟨hy,fa⟩ := arAngle f hf
    rw [gu] at ga
    rw [fv] at fa
    obtain ⟨P,Q,hg',hp⟩ := hb (g.X 1) (f.X 1) hx hy tg tf
      (by rw [ga,fa]; exact (Real.sqrt_le_iff.mpr ⟨hδ,hd⟩))
    rw [ga,fa,arSquare,arSquare] at hp
    exact ⟨P,Q,by rw [arCost,arGrad]; exact hg',hp⟩

theorem solution : Audit.A10903.claim_14 ↔ Audit.A10903s14.claim_1 := arParams arBridge

end Sub.S11352
