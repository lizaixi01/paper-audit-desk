import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9133

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=3, max_chunk=546, total_lines=1024)

-- === MODULE: M00_Defs.lean ===
open Filter Topology Real BigOperators
open scoped Classical

/-- Euclidean vector space of dimension d. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Smooth strictly decreasing positive loss with bounded-below negative slope (Assumption 2). -/
def isValidLoss (ℓ : ℝ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧
  Differentiable ℝ ℓ ∧
  (∀ u : ℝ, 0 < ℓ u) ∧
  (∀ u : ℝ, deriv ℓ u < 0) ∧
  Tendsto ℓ atTop (𝓝 0) ∧
  Tendsto (deriv ℓ) atTop (𝓝 0) ∧
  (∀ u v : ℝ, |deriv ℓ u - deriv ℓ v| ≤ β * |u - v|) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∃ U : ℝ, ∀ u : ℝ, u ≤ U → deriv ℓ u ≤ -δ)

/-- Tight exponential tail of the negative loss derivative, normalized to a = c = 1 (Definition 2, Assumption 3). -/
def hasTightExpTail (ℓ : ℝ → ℝ) : Prop :=
  ∃ μp μm : ℝ, 0 < μp ∧ 0 < μm ∧
  ∃ up um : ℝ,
    (∀ u : ℝ, up < u → -deriv ℓ u ≤ (1 + Real.exp (-μp * u)) * Real.exp (-u)) ∧
    (∀ u : ℝ, um < u → Real.exp (-u) * (1 - Real.exp (-μm * u)) ≤ -deriv ℓ u)

/-- Logistic loss log(1 + exp(-u)). -/
noncomputable def logisticLoss (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-u))

/-- Orthogonal projection onto a submodule V of Euc d. -/
noncomputable def projVec {d : ℕ} (V : Submodule ℝ (Euc d)) (v : Euc d) : Euc d :=
  (V.orthogonalProjectionOnto v : Euc d)

/-- Multi-class Euclidean weight space W in R^{K x d} flattened as EuclideanSpace R (Fin K x Fin d). -/
abbrev MCEuc (K d : ℕ) := EuclideanSpace ℝ (Fin K × Fin d)

/-- Extract the k-th class weight vector w_k from flattened w. -/
noncomputable def mcRow {K d : ℕ} (w : MCEuc K d) (k : Fin K) : Euc d :=
  WithLp.equiv 2 (Fin d → ℝ) |>.symm (fun i => w (k, i))

/-- Embedding A_k x in R^{K x d}, so inner w (A_k x) = w_k^T x. -/
noncomputable def mcEmb {K d : ℕ} (k : Fin K) (x : Euc d) : MCEuc K d :=
  WithLp.equiv 2 (Fin K × Fin d → ℝ) |>.symm (fun p => if p.1 = k then x p.2 else 0)

/-- Multi-class difference feature xTilde_{n,k} = (A_{y_n} - A_k) x_n. -/
noncomputable def mcDiff {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (n : Fin N) (k : Fin K) : MCEuc K d :=
  mcEmb (y n) (X n) - mcEmb k (X n)

/-- Multi-class softmax cross-entropy loss (eq. multi loss). -/
noncomputable def mcLoss {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (w : MCEuc K d) : ℝ :=
  ∑ n : Fin N, Real.log (∑ k : Fin K, Real.exp (inner ℝ w (mcEmb k (X n) - mcEmb (y n) (X n))))

/-- Multi-class softmax probability p_{n,k}(w). -/
noncomputable def mcProb {K d : ℕ} (x : Euc d) (w : MCEuc K d) (k : Fin K) : ℝ :=
  Real.exp (inner ℝ w (mcEmb k x)) / ∑ r : Fin K, Real.exp (inner ℝ w (mcEmb r x))

/-- Multi-class softmax cross-entropy gradient. -/
noncomputable def mcGrad {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (w : MCEuc K d) : MCEuc K d :=
  ∑ n : Fin N, ∑ k : Fin K, mcProb (X n) w k • (mcEmb k (X n) - mcEmb (y n) (X n))

/-- Multi-class gradient descent iterates. -/
noncomputable def mcGD {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (η : ℝ) (w0 : MCEuc K d) : ℕ → MCEuc K d
  | 0 => w0
  | t + 1 => mcGD X y η w0 t - η • mcGrad X y (mcGD X y η w0 t)

/-- Multi-class linear separability. -/
def mcIsLinSep {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) : Prop :=
  ∃ wstar : MCEuc K d, ∀ n : Fin N, ∀ k : Fin K, k ≠ y n → inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n)) < 0

/-- K-class hard-margin SVM solution (eq. K-class SVM). -/
def mcIsMaxMargin {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat : MCEuc K d) : Prop :=
  (∀ n : Fin N, ∀ k : Fin K, k ≠ y n → 1 ≤ inner ℝ (mcRow wHat (y n) - mcRow wHat k) (X n)) ∧
  (∀ w : MCEuc K d, (∀ n : Fin N, ∀ k : Fin K, k ≠ y n → 1 ≤ inner ℝ (mcRow w (y n) - mcRow w k) (X n)) →
    ‖wHat‖ ^ 2 ≤ ‖w‖ ^ 2)

/-- Class-k support vector set S_k = {n | (wHat_{y_n} - wHat_k)^T x_n = 1}. -/
noncomputable def mcSupport {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat : MCEuc K d) (k : Fin K) : Finset (Fin N) :=
  Finset.univ.filter (fun n : Fin N => inner ℝ (mcRow wHat (y n) - mcRow wHat k) (X n) = 1)

/-- K-class SVM KKT dual variables (positive on S_k, zero outside S_k). -/
def mcIsKKT {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat : MCEuc K d) (α : Fin N → Fin K → ℝ) : Prop :=
  (∀ n k, n ∈ mcSupport X y wHat k → 0 < α n k) ∧
  (∀ n k, n ∉ mcSupport X y wHat k → α n k = 0) ∧
  wHat = ∑ n : Fin N, ∑ k : Fin K, α n k • mcDiff X y n k

/-- Subspace of R^d spanned by the support vectors of class k. -/
noncomputable def mcClassSub {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K)
    (wHat : MCEuc K d) (k : Fin K) : Submodule ℝ (Euc d) :=
  Submodule.span ℝ ((fun n => X n) '' (mcSupport X y wHat k : Set (Fin N)))

/-- Block-diagonal orthogonal projection P_1 = diag(P_1^1, ..., P_1^K) on R^{Kd},
    where P_1^k projects onto the span of the class-k support vectors in R^d. -/
noncomputable def mcBlockProj {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K)
    (wHat : MCEuc K d) (v : MCEuc K d) : MCEuc K d :=
  WithLp.equiv 2 (Fin K × Fin d → ℝ) |>.symm
    (fun p => projVec (mcClassSub X y wHat p.1) (mcRow v p.1) p.2)

/-- Componentwise ReLU on Euc d. -/
noncomputable def reluVec {d : ℕ} (v : Euc d) : Euc d :=
  WithLp.equiv 2 (Fin d → ℝ) |>.symm (fun i => max (v i) 0)

/-- Apply weight matrix flattened as Euc (m * n) to a vector in Euc n. -/
noncomputable def matVecFlat {m n : ℕ} (w : Euc (m * n)) (x : Euc n) : Euc m :=
  WithLp.equiv 2 (Fin m → ℝ) |>.symm (fun i => ∑ j : Fin n, w ⟨i.1 * n + j.1, by
    have hi : i.1 + 1 ≤ m := i.2
    have hj : j.1 < n := j.2
    calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left hj _
      _ = (i.1 + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n hi⟩ * x j)

/-- Forward activation of a multilayer ReLU network with L layers, layer widths dims : Fin (L + 1) -> Nat,
    evaluated up to layer m (with ReLU applied after every hidden layer 0 < k < L). -/
noncomputable def reluForward {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Euc (dims l.succ * dims l.castSucc)) (x : Euc (dims 0)) :
    (m : ℕ) → (hm : m ≤ L) → Euc (dims ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, _ => x
  | k + 1, hk =>
    let prev := reluForward dims W x k (Nat.le_of_succ_le hk)
    let pre := matVecFlat (W ⟨k, hk⟩) prev
    if k + 1 < L then reluVec pre else pre

/-- Pre-activation vector at layer l (before ReLU). -/
noncomputable def reluPreAct {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Euc (dims l.succ * dims l.castSucc)) (x : Euc (dims 0)) (l : Fin L) :
    Euc (dims l.succ) :=
  matVecFlat (W l) (reluForward dims W x l.1 (Nat.le_of_lt l.2))

/-- Scalar output u(w_l) of an L-layer ReLU net (with dims (Fin.last L) = 1) as a function of layer l weights. -/
noncomputable def reluNetScalar {L : ℕ} (dims : Fin (L + 1) → ℕ) (hOut : dims (Fin.last L) = 1)
    (W : (j : Fin L) → Euc (dims j.succ * dims j.castSucc)) (l : Fin L)
    (wl : Euc (dims l.succ * dims l.castSucc)) (x : Euc (dims 0)) : ℝ :=
  let W' : (j : Fin L) → Euc (dims j.succ * dims j.castSucc) :=
    fun j => if h : j = l then h ▸ wl else W j
  reluForward dims W' x L le_rfl ⟨0, by change 0 < dims (Fin.last L); rw [hOut]; exact Nat.one_pos⟩

/-- Loss L(w_l) = sum_n ℓ(y_n * u_n(w_l)) when optimizing only layer l. -/
noncomputable def reluLayerLoss {N L : ℕ} (dims : Fin (L + 1) → ℕ) (hOut : dims (Fin.last L) = 1)
    (W : (j : Fin L) → Euc (dims j.succ * dims j.castSucc)) (l : Fin L)
    (X : Fin N → Euc (dims 0)) (y : Fin N → ℝ) (ℓ : ℝ → ℝ)
    (wl : Euc (dims l.succ * dims l.castSucc)) : ℝ :=
  ∑ n : Fin N, ℓ (y n * reluNetScalar dims hOut W l wl (X n))

/-- Single-layer gradient descent sequence on a ReLU net using gradient of reluLayerLoss. -/
noncomputable def reluLayerGD {N L : ℕ} (dims : Fin (L + 1) → ℕ) (hOut : dims (Fin.last L) = 1)
    (W : (j : Fin L) → Euc (dims j.succ * dims j.castSucc)) (l : Fin L)
    (X : Fin N → Euc (dims 0)) (y : Fin N → ℝ) (ℓ : ℝ → ℝ) (η : ℝ)
    (w0 : Euc (dims l.succ * dims l.castSucc)) : ℕ → Euc (dims l.succ * dims l.castSucc)
  | 0 => w0
  | t + 1 =>
    let wt := reluLayerGD dims hOut W l X y ℓ η w0 t
    wt - η • gradient (reluLayerLoss dims hOut W l X y ℓ) wt

/-- Corollary 8 (as printed in Section 4.2, ReLU DNN single-layer GD):
    Optimizing a single weight layer w_l of a multilayer ReLU net whose loss converges to 0
    and whose ReLU inputs do not switch signs after t0 makes w_l(t)/‖w_l(t)‖ converge to
    wHat_l = argmin ‖w_l‖^2 s.t. y_n u_n(w_l) ≥ 1 (unnormalized limit, no extra L ≥ 2 or η0). -/
def claim_1 : Prop :=
  ∀ (N L : ℕ), 0 < N → 0 < L →
  ∀ (dims : Fin (L + 1) → ℕ) (hOut : dims (Fin.last L) = 1)
    (W : (j : Fin L) → Euc (dims j.succ * dims j.castSucc))
    (l : Fin L) (X : Fin N → Euc (dims 0)) (y : Fin N → ℝ)
    (ℓ : ℝ → ℝ) (β η : ℝ)
    (w0 : Euc (dims l.succ * dims l.castSucc)),
    (∀ n, y n = 1 ∨ y n = -1) →
    isValidLoss ℓ β → hasTightExpTail ℓ →
    0 < η →
    let w := reluLayerGD dims hOut W l X y ℓ η w0
    (Tendsto (fun t => reluLayerLoss dims hOut W l X y ℓ (w t)) atTop (𝓝 0)) →
    (∃ t0 : ℕ, ∀ n : Fin N, ∀ j : Fin L, l.1 ≤ j.1 → ∀ i : Fin (dims j.succ),
      ∀ t : ℕ, t0 < t →
        let W_t := fun r => if h : r = l then h ▸ w t else W r
        let W_0 := fun r => if h : r = l then h ▸ w (t0 + 1) else W r
        (0 < reluPreAct dims W_0 (X n) j i → 0 < reluPreAct dims W_t (X n) j i) ∧
        (reluPreAct dims W_0 (X n) j i < 0 → reluPreAct dims W_t (X n) j i < 0)) →
    ∃ wHat : Euc (dims l.succ * dims l.castSucc),
      (∀ n : Fin N, 1 ≤ y n * reluNetScalar dims hOut W l wHat (X n)) ∧
      (∀ v, (∀ n : Fin N, 1 ≤ y n * reluNetScalar dims hOut W l v (X n)) → ‖wHat‖ ^ 2 ≤ ‖v‖ ^ 2) ∧
      Tendsto (fun t : ℕ => (‖w t‖)⁻¹ • w t) atTop (𝓝 wHat)

/-- Lemma 20 (lemma:1, Appendix F, as printed):
    Multi-class correlation bound for r(t) = w(t) - wHat log t - wTilde using
    P_1 = diag(P_1^1, ..., P_1^K), where P_1^k projects onto the span of class-k support vectors.
    Since the printed lemma writes ∃ C_2, t_2 while using C_3 in the improved bound,
    C_3 is kept universally quantified (positive) rather than existentially repaired. -/
def claim_2 : Prop :=
  ∀ (N K d : ℕ), 0 < N → 2 ≤ K → 0 < d →
  ∀ (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat : MCEuc K d)
    (α : Fin N → Fin K → ℝ) (θ : ℝ),
    mcIsLinSep X y →
    mcIsMaxMargin X y wHat →
    mcIsKKT X y wHat α →
    1 < θ → (∀ n : Fin N, ∀ k : Fin K, k ≠ y n → n ∉ mcSupport X y wHat k →
      θ ≤ inner ℝ (mcDiff X y n k) wHat) →
    ∃ η0 : ℝ, 0 < η0 ∧
    ∀ (η : ℝ), 0 < η → η < η0 →
      ∀ (wTilde : MCEuc K d),
        (∀ k : Fin K, ∀ n ∈ mcSupport X y wHat k,
          η * Real.exp (-inner ℝ (X n) (mcRow wTilde (y n) - mcRow wTilde k)) = α n k) →
        ∀ (w0 : MCEuc K d),
          let r := fun t : ℕ => mcGD X y η w0 t - Real.log (t : ℝ) • wHat - wTilde
          let P1 := mcBlockProj X y wHat
          (∃ C1 C2 : ℝ, ∃ t1 : ℕ, ∀ t : ℕ, t1 < t →
            inner ℝ (r (t + 1) - r t) (r t) ≤ C1 * (t : ℝ) ^ (-θ) + C2 * (t : ℝ) ^ (-2 : ℝ)) ∧
          (∀ ε1 : ℝ, 0 < ε1 → ∀ C3 : ℝ, 0 < C3 → ∃ C2 : ℝ, ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
            ε1 < ‖P1 (r t)‖ →
            inner ℝ (r (t + 1) - r t) (r t) ≤ -C3 * (t : ℝ) ^ (-1 : ℝ) ∧
            -C3 * (t : ℝ) ^ (-1 : ℝ) < 0)

-- === MODULE: M01_Claim1.lean ===
private lemma logisticLoss_hasDerivAt (u : ℝ) :
    HasDerivAt logisticLoss (-(1 + Real.exp u)⁻¹) u := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
    have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
    simpa using this.const_add 1
  have hpos : 1 + Real.exp (-u) ≠ 0 := ne_of_gt (by positivity)
  have h2 : HasDerivAt logisticLoss ((1 + Real.exp (-u))⁻¹ * (-Real.exp (-u))) u :=
    show HasDerivAt (Real.log ∘ fun x : ℝ => 1 + Real.exp (-x)) _ u from
      (Real.hasDerivAt_log hpos).comp u h1
  have hval : (1 + Real.exp (-u))⁻¹ * (-Real.exp (-u)) = -(1 + Real.exp u)⁻¹ := by
    have hne : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
    rw [Real.exp_neg]; field_simp [hne]; ring
  rwa [hval] at h2

private lemma logisticLoss_valid : isValidLoss logisticLoss (1 / 4) := by
  refine ⟨by norm_num, fun u => (logisticLoss_hasDerivAt u).differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact Real.log_pos (by linarith [Real.exp_pos (-u)])
  · intro u; rw [(logisticLoss_hasDerivAt u).deriv]; exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  · have h1 : Tendsto (fun u : ℝ => 1 + Real.exp (-u)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have h2 : Tendsto (Real.log ∘ fun u : ℝ => 1 + Real.exp (-u)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    change Tendsto (fun u : ℝ => Real.log (1 + Real.exp (-u))) atTop (𝓝 0)
    simpa [Real.log_one, Function.comp_def] using h2
  · have hEq : deriv logisticLoss = fun u : ℝ => -(1 + Real.exp u)⁻¹ :=
      funext (fun u => (logisticLoss_hasDerivAt u).deriv)
    rw [hEq]
    have h1 : Tendsto (fun u : ℝ => 1 + Real.exp u) atTop atTop :=
      tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  · intro u v
    have hEq : deriv logisticLoss = fun x : ℝ => -(1 + Real.exp x)⁻¹ :=
      funext (fun x => (logisticLoss_hasDerivAt x).deriv)
    rw [hEq]
    have hdd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(1 + Real.exp t)⁻¹)
        (Real.exp x / (1 + Real.exp x) ^ 2) x := by
      intro x
      have hp : 1 + Real.exp x ≠ 0 := ne_of_gt (by positivity)
      have h1 := ((Real.hasDerivAt_exp x).const_add 1).inv hp
      have h2 := h1.neg
      convert h2 using 1; ring
    have hbnd : ∀ x : ℝ, ‖Real.exp x / (1 + Real.exp x) ^ 2‖ ≤ 1 / 4 := by
      intro x
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos x) (by positivity)),
        div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - Real.exp x)]
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => -(1 + Real.exp t)⁻¹)
      (f' := fun x => Real.exp x / (1 + Real.exp x) ^ 2) (s := Set.univ) (x := v) (y := u)
      (fun x _ => (hdd x).hasDerivWithinAt) (fun x _ => hbnd x) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  · refine ⟨1 / 2, by norm_num, 0, fun u hu => ?_⟩
    rw [(logisticLoss_hasDerivAt u).deriv]
    have he : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have hinv : (1 / 2 : ℝ) ≤ (1 + Real.exp u)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
    linarith

private lemma logisticLoss_expTail : hasTightExpTail logisticLoss := by
  have hd_eq : ∀ u : ℝ, -deriv logisticLoss u = Real.exp (-u) / (1 + Real.exp (-u)) := by
    intro u
    rw [(logisticLoss_hasDerivAt u).deriv]
    have hne : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
    rw [Real.exp_neg]; field_simp [hne]; ring
  refine ⟨1, 1, one_pos, one_pos, 0, 0, fun u _ => ?_, fun u _ => ?_⟩
  · rw [hd_eq u, div_le_iff₀ (by positivity)]
    have h1 : 0 < Real.exp (-u) := Real.exp_pos _
    have h2 : 0 < Real.exp (-1 * u) := Real.exp_pos _
    have hnn : 0 ≤ Real.exp (-u) * (1 + Real.exp (-u)) := by positivity
    calc Real.exp (-u) ≤ Real.exp (-u) * (1 + Real.exp (-u)) := by nlinarith
      _ = 1 * (Real.exp (-u) * (1 + Real.exp (-u))) := (one_mul _).symm
      _ ≤ (1 + Real.exp (-1 * u)) * (Real.exp (-u) * (1 + Real.exp (-u))) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (1 + Real.exp (-1 * u)) * Real.exp (-u) * (1 + Real.exp (-u)) := by ring
  · rw [hd_eq u, le_div_iff₀ (by positivity)]
    have h1 : Real.exp (-1 * u) = Real.exp (-u) := by ring_nf
    rw [h1]; nlinarith [Real.exp_pos (-u), sq_nonneg (Real.exp (-u))]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let dims : Fin 3 → ℕ := ![1, 1, 1]
  have hOut : dims (Fin.last 2) = 1 := rfl
  let l0 : Fin 2 := ⟨0, by decide⟩
  let one1 : Euc (1 * 1) := WithLp.equiv 2 (Fin (1 * 1) → ℝ) |>.symm (fun _ => 1)
  let W : (j : Fin 2) → Euc (dims j.succ * dims j.castSucc) := fun j =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => one1
  let X : Fin 1 → Euc 1 := fun _ => WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => (1 / 2 : ℝ))
  let y : Fin 1 → ℝ := fun _ => 1
  let w0 : Euc (1 * 1) := one1
  let i0 : Fin (1 * 1) := ⟨0, by decide⟩
  set w : ℕ → Euc (1 * 1) := reluLayerGD dims hOut W l0 X y logisticLoss 1 w0
  have hnet_eq : ∀ v : Euc (1 * 1),
      reluNetScalar dims hOut W l0 v (X 0) = max (v i0 * (1 / 2 : ℝ)) 0 := by
    intro v
    change ∑ j : Fin 1, one1 ⟨0 * 1 + j.1, by have := j.2; omega⟩ *
      max (∑ r : Fin 1, v ⟨j.1 * 1 + r.1, by have := j.2; have := r.2; omega⟩ * (X 0 r)) 0 = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp [one1, X, i0]
  have hloss_eq : ∀ v : Euc (1 * 1),
      reluLayerLoss dims hOut W l0 X y logisticLoss v =
        logisticLoss (max (v i0 * (1 / 2 : ℝ)) 0) := by
    intro v
    change ∑ n : Fin 1, logisticLoss (y n * reluNetScalar dims hOut W l0 v (X n)) = _
    rw [Fin.sum_univ_one]; simp [y, hnet_eq v]
  have hgrad_pos : ∀ v : Euc (1 * 1), 0 < v i0 →
      gradient (reluLayerLoss dims hOut W l0 X y logisticLoss) v =
        (-(1 / 2 : ℝ) * (1 + Real.exp (v i0 / 2))⁻¹) • one1 := by
    intro v hv
    have hev : reluLayerLoss dims hOut W l0 X y logisticLoss =ᶠ[𝓝 v]
        (fun z : Euc (1 * 1) => logisticLoss (z i0 / 2)) := by
      filter_upwards [Metric.ball_mem_nhds v hv] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z i0 - v i0| < v i0 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - v) i0) hz
      have hz0 : 0 ≤ z i0 * (1 / 2 : ℝ) := by linarith [(abs_lt.mp h0).1]
      rw [hloss_eq z, max_eq_left hz0]; ring_nf
    have hsmooth : HasGradientAt (fun z : Euc (1 * 1) => logisticLoss (z i0 / 2))
        ((-(1 / 2 : ℝ) * (1 + Real.exp (v i0 / 2))⁻¹) • one1) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd : HasDerivAt (fun x : ℝ => logisticLoss (x / 2))
          (-(1 / 2 : ℝ) * (1 + Real.exp (v i0 / 2))⁻¹) (v i0) := by
        have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) (v i0) := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id (v i0)).mul_const (2 : ℝ)⁻¹
        have hc := (logisticLoss_hasDerivAt (v i0 / 2)).comp (v i0) hlin
        have hfeq : (logisticLoss ∘ fun x : ℝ => x / 2) = fun x : ℝ => logisticLoss (x / 2) := rfl
        rw [hfeq] at hc
        convert hc using 1; ring
      have hin : HasFDerivAt (fun z : Euc (1 * 1) => z i0) (innerSL ℝ one1) v := by
        have hc : (fun z : Euc (1 * 1) => z i0) = (fun z => innerSL ℝ one1 z) := by
          funext z; simp [one1, PiLp.inner_apply, i0]
        rw [hc]; exact (innerSL ℝ one1).hasFDerivAt
      have hcomp := hd.comp_hasFDerivAt v hin
      have hclm : InnerProductSpace.toDual ℝ (Euc (1 * 1))
          ((-(1 / 2 : ℝ) * (1 + Real.exp (v i0 / 2))⁻¹) • one1) =
          (-(1 / 2 : ℝ) * (1 + Real.exp (v i0 / 2))⁻¹) • innerSL ℝ one1 := by
        apply ContinuousLinearMap.ext; intro z
        simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
          smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [hclm]
      exact hcomp
    have hgrad : HasGradientAt (reluLayerLoss dims hOut W l0 X y logisticLoss)
        ((-(1 / 2 : ℝ) * (1 + Real.exp (v i0 / 2))⁻¹) • one1) v :=
      (hev.hasFDerivAt_iff).mpr hsmooth
    exact hgrad.gradient
  have hstep : ∀ t : ℕ, 1 ≤ w t i0 ∧
      w (t + 1) i0 = w t i0 + (1 / 2 : ℝ) * (1 + Real.exp (w t i0 / 2))⁻¹ := by
    intro t
    induction t with
    | zero =>
      have hw0 : w 0 i0 = 1 := rfl
      have hpos : 0 < w 0 i0 := by linarith
      refine ⟨by linarith, ?_⟩
      let g0 : Euc (1 * 1) := gradient (reluLayerLoss dims hOut W l0 X y logisticLoss) (w 0)
      have hrec : w 1 = w 0 - (1 : ℝ) • g0 := rfl
      have hg0 : g0 = (-(1 / 2 : ℝ) * (1 + Real.exp (w 0 i0 / 2))⁻¹) • one1 := hgrad_pos (w 0) hpos
      rw [hrec, hg0]
      simp [one1, i0]
    | succ t ih =>
      have hw_ge : 1 ≤ w (t + 1) i0 := by
        have hpos : 0 < (1 / 2 : ℝ) * (1 + Real.exp (w t i0 / 2))⁻¹ := by positivity
        linarith [ih.1, ih.2]
      refine ⟨hw_ge, ?_⟩
      let gt : Euc (1 * 1) := gradient (reluLayerLoss dims hOut W l0 X y logisticLoss) (w (t + 1))
      have hrec : w (t + 1 + 1) = w (t + 1) - (1 : ℝ) • gt := rfl
      have hgt : gt = (-(1 / 2 : ℝ) * (1 + Real.exp (w (t + 1) i0 / 2))⁻¹) • one1 :=
        hgrad_pos (w (t + 1)) (by linarith)
      rw [hrec, hgt]
      simp [one1, i0]
  have hmono : Monotone (fun t : ℕ => w t i0) := by
    refine monotone_nat_of_le_succ fun t => ?_
    have hpos : 0 < (1 / 2 : ℝ) * (1 + Real.exp (w t i0 / 2))⁻¹ := by positivity
    linarith [(hstep t).2]
  have htend_top : Tendsto (fun t : ℕ => w t i0) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    by_contra hnot
    push Not at hnot
    have hbd : ∀ t : ℕ, w t i0 ≤ M := by
      intro t
      obtain ⟨s, hts, hsM⟩ := hnot t
      exact le_trans (hmono hts) (le_of_lt hsM)
    set δ := (1 / 2 : ℝ) * (1 + Real.exp (M / 2))⁻¹
    have hδ : 0 < δ := by positivity
    have hlin : ∀ t : ℕ, w 0 i0 + t * δ ≤ w t i0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hle : δ ≤ (1 / 2 : ℝ) * (1 + Real.exp (w t i0 / 2))⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          linarith [Real.exp_le_exp.mpr (by linarith [hbd t] : w t i0 / 2 ≤ M / 2)]
        have hs := (hstep t).2
        push_cast; linarith
    obtain ⟨t, ht⟩ := exists_nat_gt ((M - w 0 i0) / δ)
    have h1 : M - w 0 i0 < t * δ := (div_lt_iff₀ hδ).mp ht
    linarith [hlin t, hbd t]
  have hloss_tend : Tendsto (fun t => reluLayerLoss dims hOut W l0 X y logisticLoss (w t)) atTop (𝓝 0) := by
    have heq : (fun t => reluLayerLoss dims hOut W l0 X y logisticLoss (w t)) =
        (fun t => logisticLoss (w t i0 / 2)) := by
      funext t
      rw [hloss_eq (w t), max_eq_left (by linarith [(hstep t).1])]; ring_nf
    rw [heq]
    have hhalf : Tendsto (fun t : ℕ => w t i0 / 2) atTop atTop := by
      simpa [div_eq_mul_inv] using htend_top.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
    exact logisticLoss_valid.2.2.2.2.1.comp hhalf
  have hnoswitch : ∃ t0 : ℕ, ∀ n : Fin 1, ∀ j : Fin 2, l0.1 ≤ j.1 → ∀ i : Fin (dims j.succ),
      ∀ t : ℕ, t0 < t →
        let W_t := fun r => if h : r = l0 then h ▸ w t else W r
        let W_0 := fun r => if h : r = l0 then h ▸ w (t0 + 1) else W r
        (0 < reluPreAct dims W_0 (X n) j i → 0 < reluPreAct dims W_t (X n) j i) ∧
        (reluPreAct dims W_0 (X n) j i < 0 → reluPreAct dims W_t (X n) j i < 0) := by
    refine ⟨0, fun n j _ i t _ => ?_⟩
    fin_cases n
    fin_cases j
    · have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [dims] at this; omega)
      subst hi
      have hp : ∀ s : ℕ, reluPreAct dims (fun r => if h : r = l0 then h ▸ w s else W r) (X 0)
          ⟨0, by decide⟩ ⟨0, by decide⟩ = w s i0 * (1 / 2 : ℝ) := by
        intro s
        change ∑ r : Fin 1, w s ⟨0 * 1 + r.1, by have := r.2; omega⟩ * (X 0 r) = _
        rw [Fin.sum_univ_one]; simp [X, i0]
      constructor
      · intro _; rw [hp t]; linarith [(hstep t).1]
      · intro hneg; rw [hp 1] at hneg; linarith [(hstep 1).1]
    · have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [dims] at this; omega)
      subst hi
      have hp : ∀ s : ℕ, reluPreAct dims (fun r => if h : r = l0 then h ▸ w s else W r) (X 0)
          ⟨1, by decide⟩ ⟨0, by decide⟩ = max (w s i0 * (1 / 2 : ℝ)) 0 := by
        intro s
        change ∑ r : Fin 1, one1 ⟨0 * 1 + r.1, by have := r.2; omega⟩ *
          max (∑ q : Fin 1, w s ⟨r.1 * 1 + q.1, by have := r.2; have := q.2; omega⟩ * (X 0 q)) 0 = _
        rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp [one1, X, i0]
      constructor
      · intro _; rw [hp t, max_eq_left (by linarith [(hstep t).1])]; linarith [(hstep t).1]
      · intro hneg; rw [hp 1, max_eq_left (by linarith [(hstep 1).1])] at hneg; linarith [(hstep 1).1]
  obtain ⟨wHat, hfeas, _, hconv⟩ :=
    h 1 2 one_pos (by decide) dims hOut W l0 X y logisticLoss (1 / 4) 1 w0
      (fun _ => Or.inl rfl) logisticLoss_valid logisticLoss_expTail one_pos hloss_tend hnoswitch
  have hwHat_ge : 2 ≤ wHat i0 := by
    have hf := hfeas 0
    rw [hnet_eq wHat] at hf
    simp only [y, one_mul] at hf
    by_contra hlt
    push Not at hlt
    have : max (wHat i0 * (1 / 2 : ℝ)) 0 < 1 := max_lt (by linarith) one_pos
    linarith
  have hnorm_ge : 2 ≤ ‖wHat‖ := by
    have h1 : |wHat i0| ≤ ‖wHat‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le wHat i0
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  have hnorm_one : ∀ t : ℕ, ‖(‖w t‖)⁻¹ • w t‖ = 1 := by
    intro t
    have hne : w t ≠ 0 := by
      intro hz
      have h0 : w t i0 = 0 := by simp [hz]
      linarith [(hstep t).1]
    have hnp : 0 < ‖w t‖ := norm_pos_iff.mpr hne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]
  have hnorm_tend : Tendsto (fun t : ℕ => ‖(‖w t‖)⁻¹ • w t‖) atTop (𝓝 ‖wHat‖) :=
    hconv.norm
  have hnorm_eq : ‖wHat‖ = 1 := by
    have hconst : (fun t : ℕ => ‖(‖w t‖)⁻¹ • w t‖) = fun _ => (1 : ℝ) := funext hnorm_one
    rw [hconst] at hnorm_tend
    exact tendsto_nhds_unique hnorm_tend tendsto_const_nhds
  linarith

-- === MODULE: M02_Claim2.lean ===
private lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0]) (n := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have h := (abs_le.mp hb).2
  nlinarith

private lemma sum_inv_range_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_range_succ]
      have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 : 1 - 1 / ((m : ℝ) + 1) ≤ Real.exp (-(1 / ((m : ℝ) + 1))) := by
          linarith [Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))]
        have h2 : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
          field_simp; ring
        rw [h2] at h1
        have h3 := Real.log_le_log (div_pos hmpos hm1pos) h1
        rw [Real.log_exp, Real.log_div (ne_of_gt hmpos) (ne_of_gt hm1pos)] at h3
        linarith
      push_cast
      linarith [ih hm1]

private lemma one_div_exp_recursion_delta_tendsto (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (u : ℕ → ℝ) (hu0 : u 0 = 0)
    (hstep : ∀ t : ℕ, u (t + 1) = u t + a / (1 + Real.exp (u t))) :
    Tendsto (fun t : ℕ => u t - Real.log (t : ℝ) - Real.log a) atTop (𝓝 0) ∧
    (∀ t : ℕ, 1 ≤ t → |(u (t + 1) - Real.log ((t + 1 : ℕ) : ℝ) - Real.log a) -
      (u t - Real.log (t : ℝ) - Real.log a)| ≤ 2 / (t : ℝ)) := by
  let s : ℕ → ℝ := fun t => Real.exp (u t)
  have hs_pos : ∀ t : ℕ, 0 < s t := fun t => Real.exp_pos _
  have hu_nn : ∀ t : ℕ, 0 ≤ u t := by
    intro t
    induction t with
    | zero => rw [hu0]
    | succ t ih =>
      rw [hstep t]
      exact add_nonneg ih (by positivity)
  have hs_ge1 : ∀ t : ℕ, 1 ≤ s t := fun t => Real.one_le_exp (hu_nn t)
  have hs_lo : ∀ t : ℕ, s t + a - a / (1 + s t) ≤ s (t + 1) := by
    intro t
    have heq : s (t + 1) = s t * Real.exp (a / (1 + s t)) := by
      simp only [s, hstep t, Real.exp_add]
    rw [heq]
    have h1 := Real.add_one_le_exp (a / (1 + s t))
    have h2 : s t * (1 + a / (1 + s t)) = s t + a - a / (1 + s t) := by
      have hp : 1 + s t ≠ 0 := by positivity
      field_simp; ring
    have h3 : s t * (1 + a / (1 + s t)) ≤ s t * Real.exp (a / (1 + s t)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hs_pos t))
    linarith
  have hs_hi : ∀ t : ℕ, s (t + 1) ≤ s t + a + a ^ 2 / (1 + s t) := by
    intro t
    have hx0 : 0 ≤ a / (1 + s t) := by positivity
    have hx1 : a / (1 + s t) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hs_ge1 t]
    have heq : s (t + 1) = s t * Real.exp (a / (1 + s t)) := by
      simp only [s, hstep t, Real.exp_add]
    rw [heq]
    have h1 := exp_le_one_add_add_sq hx0 hx1
    have h2 : s t * (1 + a / (1 + s t) + (a / (1 + s t)) ^ 2) ≤
        s t + a + a ^ 2 / (1 + s t) := by
      have hp : (0 : ℝ) < 1 + s t := by positivity
      rw [div_pow]
      have hdiff : s t + a + a ^ 2 / (1 + s t) -
          s t * (1 + a / (1 + s t) + a ^ 2 / (1 + s t) ^ 2) =
          (a + a ^ 2 / (1 + s t)) / (1 + s t) := by
        field_simp; ring
      have : 0 ≤ (a + a ^ 2 / (1 + s t)) / (1 + s t) := by positivity
      linarith
    have h3 : s t * Real.exp (a / (1 + s t)) ≤
        s t * (1 + a / (1 + s t) + (a / (1 + s t)) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (hs_pos t))
    linarith
  have hs_lin : ∀ t : ℕ, 1 + a / 2 * (t : ℝ) ≤ s t := by
    intro t
    induction t with
    | zero => simp [hs_ge1 0]
    | succ t ih =>
      have hdiv : a / (1 + s t) ≤ a / 2 := by
        apply div_le_div_of_nonneg_left (le_of_lt ha0) (by norm_num)
        linarith [hs_ge1 t]
      push_cast
      linarith [hs_lo t, hdiv, ih]
  have hs_lo_sum : ∀ t : ℕ, 1 ≤ t → a * (t : ℝ) - 1 - 2 * Real.log (t : ℝ) ≤ s t := by
    intro t ht
    have htele : ∀ k : ℕ, s k + a - 2 / ((k : ℝ) + 1) ≤ s (k + 1) := by
      intro k
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv : a / (1 + s k) ≤ 2 / ((k : ℝ) + 1) := by
        have hden : a / 2 * ((k : ℝ) + 1) ≤ 1 + s k := by linarith [hs_lin k, ha1]
        calc a / (1 + s k) ≤ a / (a / 2 * ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (le_of_lt ha0) (by positivity) hden
          _ = 2 / ((k : ℝ) + 1) := by field_simp [ne_of_gt ha0, ne_of_gt hkpos]
      linarith [hs_lo k, hdiv]
    have hind : ∀ n : ℕ,
        1 + a * (n : ℝ) - 2 * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ s n := by
      intro n
      induction n with
      | zero => simp [hs_ge1 0]
      | succ m ih =>
        rw [Finset.sum_range_succ]; push_cast
        have h2 := htele m
        have : 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) := by ring
        linarith
    linarith [sum_inv_range_le_one_add_log t ht, hind t]
  have hs_hi_sum : ∀ t : ℕ, 1 ≤ t → s t ≤ 3 + a * (t : ℝ) + 2 * Real.log (t : ℝ) := by
    intro t ht
    have htele : ∀ k : ℕ, s (k + 1) ≤ s k + a + 2 * a / ((k : ℝ) + 1) := by
      intro k
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv : a ^ 2 / (1 + s k) ≤ 2 * a / ((k : ℝ) + 1) := by
        have hden : a / 2 * ((k : ℝ) + 1) ≤ 1 + s k := by linarith [hs_lin k, ha1]
        calc a ^ 2 / (1 + s k) ≤ a ^ 2 / (a / 2 * ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 2 * a / ((k : ℝ) + 1) := by field_simp [ne_of_gt ha0, ne_of_gt hkpos]
      linarith [hs_hi k, hdiv]
    have hind : ∀ n : ℕ,
        s n ≤ s 0 + a * (n : ℝ) + 2 * a * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]; push_cast
        have hstep_m := htele m
        have : 2 * a * (1 / ((m : ℝ) + 1)) = 2 * a / ((m : ℝ) + 1) := by ring
        linarith
    have hs0 : s 0 = 1 := by simp [s, hu0]
    have hlog := sum_inv_range_le_one_add_log t ht
    have hsum_nn : 0 ≤ 1 + Real.log (t : ℝ) := by
      have : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
      linarith
    have h1 := hind t
    rw [hs0] at h1
    nlinarith
  have hlog_div : Tendsto (fun t : ℕ => Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℕ => (2 : ℝ) / Real.sqrt (t : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ => Real.sqrt (t : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (2 : ℝ)
    refine squeeze_zero' ?_ ?_ hsq
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast ht)) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have htpos : (0 : ℝ) < (t : ℝ) := by positivity
      have hsp : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htpos
      have hl : Real.log (t : ℝ) = 2 * Real.log (Real.sqrt (t : ℝ)) := by
        have h1 : (t : ℝ) = Real.sqrt (t : ℝ) ^ 2 := (Real.sq_sqrt (le_of_lt htpos)).symm
        conv_lhs => rw [h1]
        rw [Real.log_pow]; ring
      have hle : Real.log (Real.sqrt (t : ℝ)) ≤ Real.sqrt (t : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hsp]
      calc Real.log (t : ℝ) / (t : ℝ) ≤ (2 * Real.sqrt (t : ℝ)) / (t : ℝ) := by
            rw [hl]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt htpos)
        _ = 2 / Real.sqrt (t : ℝ) := by
            have hsqt : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) :=
              Real.mul_self_sqrt (le_of_lt htpos)
            rw [div_eq_div_iff (ne_of_gt htpos) (ne_of_gt hsp)]
            linarith [hsqt]
  have hinv_t : Tendsto (fun t : ℕ => (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun t => by simp [one_div])
  have hq_tend : Tendsto (fun t : ℕ => s t / (a * (t : ℝ))) atTop (𝓝 1) := by
    let err : ℕ → ℝ := fun t => (3 : ℝ) / a * (1 / (t : ℝ)) + 2 / a * (Real.log (t : ℝ) / (t : ℝ))
    have herr : Tendsto err atTop (𝓝 0) := by
      have h1 := hinv_t.const_mul ((3 : ℝ) / a)
      have h2 := hlog_div.const_mul (2 / a)
      simpa [err] using h1.add h2
    have hlo : Tendsto (fun t : ℕ => 1 - err t) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub herr
    have hhi : Tendsto (fun t : ℕ => 1 + err t) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add herr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have htp : (0 : ℝ) < a * (t : ℝ) := by positivity
      have h1 := hs_lo_sum t ht
      rw [le_div_iff₀ htp]
      have he : (1 - err t) * (a * (t : ℝ)) = a * (t : ℝ) - 3 - 2 * Real.log (t : ℝ) := by
        simp only [err]; field_simp [ne_of_gt ha0, (show (t : ℝ) ≠ 0 by positivity)]; ring
      linarith
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have htp : (0 : ℝ) < a * (t : ℝ) := by positivity
      have h1 := hs_hi_sum t ht
      rw [div_le_iff₀ htp]
      have he : (1 + err t) * (a * (t : ℝ)) = a * (t : ℝ) + 3 + 2 * Real.log (t : ℝ) := by
        simp only [err]; field_simp [ne_of_gt ha0, (show (t : ℝ) ≠ 0 by positivity)]; ring
      linarith
  constructor
  · have hlog_q : Tendsto (fun t : ℕ => Real.log (s t / (a * (t : ℝ)))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq_tend
    rw [Real.log_one] at hlog_q
    refine hlog_q.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htp : (t : ℝ) ≠ 0 := by positivity
    rw [Real.log_div (ne_of_gt (hs_pos t)) (by positivity), Real.log_mul (ne_of_gt ha0) htp,
      Real.log_exp]
    ring
  · intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hdiff_eq : (u (t + 1) - Real.log ((t + 1 : ℕ) : ℝ) - Real.log a) -
        (u t - Real.log (t : ℝ) - Real.log a) =
        a / (1 + s t) - Real.log (1 + 1 / (t : ℝ)) := by
      have h1 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) * (1 + 1 / (t : ℝ)) := by
        push_cast; field_simp [ne_of_gt htpos]
      rw [hstep t, h1, Real.log_mul (ne_of_gt htpos) (by positivity)]
      simp only [s]; ring
    rw [hdiff_eq]
    have hA0 : 0 ≤ a / (1 + s t) := by positivity
    have hA1 : a / (1 + s t) ≤ 2 / (t : ℝ) := by
      have hden : a / 2 * (t : ℝ) ≤ 1 + s t := by linarith [hs_lin t]
      calc a / (1 + s t) ≤ a / (a / 2 * (t : ℝ)) :=
            div_le_div_of_nonneg_left (le_of_lt ha0) (by positivity) hden
        _ = 2 / (t : ℝ) := by field_simp [ne_of_gt ha0, ne_of_gt htpos]
    have hB0 : 0 ≤ Real.log (1 + 1 / (t : ℝ)) :=
      Real.log_nonneg (by linarith [show 0 ≤ 1 / (t : ℝ) by positivity])
    have hB1 : Real.log (1 + 1 / (t : ℝ)) ≤ 2 / (t : ℝ) := by
      have h1 : Real.log (1 + 1 / (t : ℝ)) ≤ 1 / (t : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (t : ℝ) by positivity)]
      have h2 : 1 / (t : ℝ) ≤ 2 / (t : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt htpos)
      linarith
    rw [abs_le]; constructor <;> linarith

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let p0 : Fin 2 × Fin 1 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let p1 : Fin 2 × Fin 1 := (⟨1, by decide⟩, ⟨0, by decide⟩)
  let c0 : Fin 2 := ⟨0, by decide⟩
  let c1 : Fin 2 := ⟨1, by decide⟩
  let i0 : Fin 1 := ⟨0, by decide⟩
  let mkMC : ℝ → ℝ → MCEuc 2 1 := fun a b =>
    WithLp.equiv 2 (Fin 2 × Fin 1 → ℝ) |>.symm (fun p => if p.1 = c0 then a else b)
  let X : Fin 2 → Euc 1 := fun n =>
    WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => if n = ⟨0, by decide⟩ then 1 else -1)
  let y : Fin 2 → Fin 2 := fun n => if n = ⟨0, by decide⟩ then c0 else c1
  let wHat : MCEuc 2 1 := mkMC (1 / 2) (-(1 / 2))
  let α : Fin 2 → Fin 2 → ℝ := fun n k => if k = y n then 0 else 1 / 4
  have hinner_mc : ∀ w v : MCEuc 2 1, inner ℝ w v = w p0 * v p0 + w p1 * v p1 := by
    intro w v
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [p0, p1]; ring
  have hinner_row : ∀ w : MCEuc 2 1, ∀ n : Fin 2, ∀ k : Fin 2,
      inner ℝ (mcRow w (y n) - mcRow w k) (X n) =
        (w (y n, i0) - w (k, i0)) * X n i0 := by
    intro w n k
    simp only [PiLp.inner_apply, Fin.sum_univ_one, mcRow, i0]; simp; ring
  have hlinSep : mcIsLinSep X y := by
    refine ⟨wHat, fun n k hk => ?_⟩
    fin_cases n <;> fin_cases k
    · exact absurd rfl hk
    · rw [hinner_mc]; norm_num [wHat, mkMC, mcEmb, X, y, c0, c1, p0, p1]
    · rw [hinner_mc]; norm_num [wHat, mkMC, mcEmb, X, y, c0, c1, p0, p1]
    · exact absurd rfl hk
  have hmaxM : mcIsMaxMargin X y wHat := by
    constructor
    · intro n k hk
      fin_cases n <;> fin_cases k
      · exact absurd rfl hk
      · rw [hinner_row]; norm_num [wHat, mkMC, X, y, c0, c1, i0]
      · rw [hinner_row]; norm_num [wHat, mkMC, X, y, c0, c1, i0]
      · exact absurd rfl hk
    · intro w hw
      have h01 := hw ⟨0, by decide⟩ c1 (by decide)
      rw [hinner_row] at h01
      simp only [X, y, c0, c1, i0] at h01
      have hdiff : 1 ≤ w p0 - w p1 := by
        simpa [p0, p1, c0, c1, i0] using h01
      have hnw : ‖w‖ ^ 2 = (w p0) ^ 2 + (w p1) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hinner_mc]; ring
      have hnh : ‖wHat‖ ^ 2 = (1 / 2 : ℝ) := by
        rw [← real_inner_self_eq_norm_sq, hinner_mc]; norm_num [wHat, mkMC, p0, p1, c0, c1]
      rw [hnw, hnh]; nlinarith [sq_nonneg (w p0 + w p1), sq_nonneg (w p0 - w p1 - 1)]
  have hsupp0 : mcSupport X y wHat c0 = {⟨1, by decide⟩} := by
    ext n; simp only [mcSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases n
    · constructor
      · intro heq; rw [hinner_row] at heq; norm_num [wHat, mkMC, X, y, c0, c1, i0] at heq
      · intro heq; exact absurd heq (by decide)
    · constructor
      · intro _; rfl
      · intro _; rw [hinner_row]; norm_num [wHat, mkMC, X, y, c0, c1, i0]
  have hsupp1 : mcSupport X y wHat c1 = {⟨0, by decide⟩} := by
    ext n; simp only [mcSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases n
    · constructor
      · intro _; rfl
      · intro _; rw [hinner_row]; norm_num [wHat, mkMC, X, y, c0, c1, i0]
    · constructor
      · intro heq; rw [hinner_row] at heq; norm_num [wHat, mkMC, X, y, c0, c1, i0] at heq
      · intro heq; exact absurd heq (by decide)
  have hkkt : mcIsKKT X y wHat α := by
    refine ⟨?_, ?_, ?_⟩
    · intro n k hn
      fin_cases k
      · rw [hsupp0, Finset.mem_singleton] at hn; subst hn; norm_num [α, y, c0, c1]
      · rw [hsupp1, Finset.mem_singleton] at hn; subst hn; norm_num [α, y, c0, c1]
    · intro n k hn
      fin_cases k <;> fin_cases n
      · simp [α, y, c0]
      · rw [hsupp0, Finset.mem_singleton] at hn; exact absurd rfl hn
      · rw [hsupp1, Finset.mem_singleton] at hn; exact absurd rfl hn
      · simp [α, y, c1]
    · ext p
      rcases p with ⟨k, i⟩
      have hi : i = i0 := Subsingleton.elim _ _
      subst hi
      fin_cases k <;>
        simp [wHat, mkMC, α, mcDiff, mcEmb, X, y, c0, c1, i0, Fin.sum_univ_two] <;>
        norm_num
  have hθ_vac : ∀ n : Fin 2, ∀ k : Fin 2, k ≠ y n → n ∉ mcSupport X y wHat k →
      (2 : ℝ) ≤ inner ℝ (mcDiff X y n k) wHat := by
    intro n k hk hn
    fin_cases n <;> fin_cases k
    · exact absurd rfl hk
    · rw [hsupp1, Finset.mem_singleton] at hn; exact absurd rfl hn
    · rw [hsupp0, Finset.mem_singleton] at hn; exact absurd rfl hn
    · exact absurd rfl hk
  obtain ⟨η0, hη0, hclaim⟩ := h 2 2 1 (by decide) le_rfl one_pos X y wHat α 2 hlinSep hmaxM hkkt
    (by norm_num) hθ_vac
  set η : ℝ := min (η0 / 2) (1 / 4)
  have hηp : 0 < η := lt_min (by linarith) (by norm_num)
  have hηlt : η < η0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set a : ℝ := 4 * η
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    have : η ≤ 1 / 4 := min_le_right _ _
    linarith
  let wTilde : MCEuc 2 1 := mkMC (Real.log a) 0
  have hwTilde_eq : ∀ k : Fin 2, ∀ n ∈ mcSupport X y wHat k,
      η * Real.exp (-inner ℝ (X n) (mcRow wTilde (y n) - mcRow wTilde k)) = α n k := by
    intro k n hn
    have hy0 : y ⟨0, by decide⟩ = c0 := rfl
    have hy1 : y ⟨1, by decide⟩ = c1 := rfl
    have hα01 : α ⟨0, by decide⟩ c1 = 1 / 4 := by norm_num [α, y, c0, c1]
    have hα10 : α ⟨1, by decide⟩ c0 = 1 / 4 := by norm_num [α, y, c0, c1]
    fin_cases k
    · rw [hsupp0, Finset.mem_singleton] at hn; subst hn
      have hip : inner ℝ (X ⟨1, by decide⟩) (mcRow wTilde c1 - mcRow wTilde c0) = Real.log a := by
        simp only [PiLp.inner_apply, Fin.sum_univ_one, mcRow, X, wTilde, mkMC, c0, c1]
        simp
      change η * Real.exp (-inner ℝ (X ⟨1, by decide⟩) (mcRow wTilde (y ⟨1, by decide⟩) - mcRow wTilde c0)) =
        α ⟨1, by decide⟩ c0
      rw [hy1, hα10, hip, Real.exp_neg, Real.exp_log ha0]
      simp only [a]; field_simp [ne_of_gt hηp]
    · rw [hsupp1, Finset.mem_singleton] at hn; subst hn
      have hip : inner ℝ (X ⟨0, by decide⟩) (mcRow wTilde c0 - mcRow wTilde c1) = Real.log a := by
        simp only [PiLp.inner_apply, Fin.sum_univ_one, mcRow, X, wTilde, mkMC, c0, c1]
        simp
      change η * Real.exp (-inner ℝ (X ⟨0, by decide⟩) (mcRow wTilde (y ⟨0, by decide⟩) - mcRow wTilde c1)) =
        α ⟨0, by decide⟩ c1
      rw [hy0, hα01, hip, Real.exp_neg, Real.exp_log ha0]
      simp only [a]; field_simp [ne_of_gt hηp]
  let w0 : MCEuc 2 1 := mkMC (2 + Real.log a / 2) (2 + Real.log a / 2)
  set w : ℕ → MCEuc 2 1 := mcGD X y η w0
  set r : ℕ → MCEuc 2 1 := fun t => w t - Real.log (t : ℝ) • wHat - wTilde
  have hgrad_eq : ∀ v : MCEuc 2 1,
      mcGrad X y v = mkMC (-(2 / (1 + Real.exp (v p0 - v p1)))) (2 / (1 + Real.exp (v p0 - v p1))) := by
    intro v
    have h0_eq : (0 : Fin 2) = c0 := rfl
    have h1_eq : (1 : Fin 2) = c1 := rfl
    have hp0_eq : mcProb (X ⟨0, by decide⟩) v c1 = (1 + Real.exp (v p0 - v p1))⁻¹ := by
      unfold mcProb
      rw [Fin.sum_univ_two, h0_eq, h1_eq]
      have h0 : inner ℝ v (mcEmb c0 (X ⟨0, by decide⟩)) = v p0 := by
        rw [hinner_mc]; simp [mcEmb, X, c0, p0, p1]
      have h1 : inner ℝ v (mcEmb c1 (X ⟨0, by decide⟩)) = v p1 := by
        rw [hinner_mc]; simp [mcEmb, X, c1, p0, p1]
      rw [h0, h1, Real.exp_sub]
      have he0 : Real.exp (v p0) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have he1 : Real.exp (v p1) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [he0, he1]; ring
    have hp1_eq : mcProb (X ⟨1, by decide⟩) v c0 = (1 + Real.exp (v p0 - v p1))⁻¹ := by
      unfold mcProb
      rw [Fin.sum_univ_two, h0_eq, h1_eq]
      have h0 : inner ℝ v (mcEmb c0 (X ⟨1, by decide⟩)) = -v p0 := by
        rw [hinner_mc]; simp [mcEmb, X, c0, p0, p1]
      have h1 : inner ℝ v (mcEmb c1 (X ⟨1, by decide⟩)) = -v p1 := by
        rw [hinner_mc]; simp [mcEmb, X, c1, p0, p1]
      rw [h0, h1, Real.exp_sub, Real.exp_neg, Real.exp_neg]
      have he0 : Real.exp (v p0) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have he1 : Real.exp (v p1) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [he0, he1]
    have hsum_eval : ∀ q : Fin 2 × Fin 1,
        (mcGrad X y v) q =
          mcProb (X ⟨0, by decide⟩) v c1 * ((mcEmb c1 (X ⟨0, by decide⟩)) q - (mcEmb c0 (X ⟨0, by decide⟩)) q) +
          mcProb (X ⟨1, by decide⟩) v c0 * ((mcEmb c0 (X ⟨1, by decide⟩)) q - (mcEmb c1 (X ⟨1, by decide⟩)) q) := by
      intro q
      change (∑ n : Fin 2, ∑ r : Fin 2, mcProb (X n) v r • (mcEmb r (X n) - mcEmb (y n) (X n))) q = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h0_eq, h1_eq]
      have hy0' : y c0 = c0 := rfl
      have hy1' : y c1 = c1 := rfl
      rw [hy0', hy1']
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_self,
        PiLp.zero_apply, mul_zero, zero_add, add_zero]
      rfl
    ext p
    rcases p with ⟨k, i⟩
    have hi : i = i0 := Subsingleton.elim _ _
    subst hi
    fin_cases k
    · change (mcGrad X y v) p0 = (mkMC _ _) p0
      rw [hsum_eval p0]
      have he00 : mcEmb c0 (X ⟨0, by decide⟩) p0 = 1 := rfl
      have he10 : mcEmb c1 (X ⟨0, by decide⟩) p0 = 0 := by simp [mcEmb, p0, c1]
      have he01 : mcEmb c0 (X ⟨1, by decide⟩) p0 = -1 := rfl
      have he11 : mcEmb c1 (X ⟨1, by decide⟩) p0 = 0 := by simp [mcEmb, p0, c1]
      have hm : mkMC (-(2 / (1 + Real.exp (v p0 - v p1)))) (2 / (1 + Real.exp (v p0 - v p1))) p0 =
          -(2 / (1 + Real.exp (v p0 - v p1))) := rfl
      rw [he00, he10, he01, he11, hm, hp0_eq, hp1_eq]; ring
    · change (mcGrad X y v) p1 = (mkMC _ _) p1
      rw [hsum_eval p1]
      have he00 : mcEmb c0 (X ⟨0, by decide⟩) p1 = 0 := by simp [mcEmb, p1, c0]
      have he10 : mcEmb c1 (X ⟨0, by decide⟩) p1 = 1 := rfl
      have he01 : mcEmb c0 (X ⟨1, by decide⟩) p1 = 0 := by simp [mcEmb, p1, c0]
      have he11 : mcEmb c1 (X ⟨1, by decide⟩) p1 = -1 := rfl
      have hm : mkMC (-(2 / (1 + Real.exp (v p0 - v p1)))) (2 / (1 + Real.exp (v p0 - v p1))) p1 =
          2 / (1 + Real.exp (v p0 - v p1)) := rfl
      rw [he00, he10, he01, he11, hm, hp0_eq, hp1_eq]; ring
  let u : ℕ → ℝ := fun t => w t p0 - w t p1
  have hu0 : u 0 = 0 := by simp [u, w, mcGD, w0, mkMC, p0, p1, c0]
  have hmk_p0 : ∀ x y : ℝ, mkMC x y p0 = x := fun _ _ => rfl
  have hmk_p1 : ∀ x y : ℝ, mkMC x y p1 = y := fun _ _ => rfl
  have hw_sum : ∀ t : ℕ, w t p0 + w t p1 = 4 + Real.log a := by
    intro t
    induction t with
    | zero => simp [w, mcGD, w0, hmk_p0, hmk_p1]; ring
    | succ t ih =>
      have hst : w (t + 1) = w t - η • mcGrad X y (w t) := rfl
      rw [hst, hgrad_eq (w t)]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmk_p0, hmk_p1]
      linarith
  have hu_step : ∀ t : ℕ, u (t + 1) = u t + a / (1 + Real.exp (u t)) := by
    intro t
    have hst : w (t + 1) = w t - η • mcGrad X y (w t) := rfl
    change w (t + 1) p0 - w (t + 1) p1 = _
    rw [hst, hgrad_eq (w t)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmk_p0, hmk_p1, a, u]
    ring
  have hsub0 : mcClassSub X y wHat c0 = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hmem : X ⟨1, by decide⟩ ∈ mcClassSub X y wHat c0 :=
      Submodule.subset_span ⟨⟨1, by decide⟩, by simp [hsupp0], rfl⟩
    have hv : v = (-(v i0)) • X ⟨1, by decide⟩ := by
      ext i; have hi : i = i0 := Subsingleton.elim _ _; subst hi
      simp [X, i0]
    rw [hv]; exact Submodule.smul_mem _ _ hmem
  have hsub1 : mcClassSub X y wHat c1 = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hmem : X ⟨0, by decide⟩ ∈ mcClassSub X y wHat c1 :=
      Submodule.subset_span ⟨⟨0, by decide⟩, by simp [hsupp1], rfl⟩
    have hv : v = (v i0) • X ⟨0, by decide⟩ := by
      ext i; have hi : i = i0 := Subsingleton.elim _ _; subst hi
      simp [X, i0]
    rw [hv]; exact Submodule.smul_mem _ _ hmem
  have hP1_id : ∀ v : MCEuc 2 1, mcBlockProj X y wHat v = v := by
    intro v; ext p; rcases p with ⟨k, i⟩
    have hi : i = i0 := Subsingleton.elim _ _; subst hi
    change projVec (mcClassSub X y wHat k) (mcRow v k) i0 = v (k, i0)
    fin_cases k
    · change projVec (mcClassSub X y wHat c0) (mcRow v c0) i0 = v (c0, i0)
      rw [hsub0]; simp [projVec, mcRow, Submodule.starProjection_top]
    · change projVec (mcClassSub X y wHat c1) (mcRow v c1) i0 = v (c1, i0)
      rw [hsub1]; simp [projVec, mcRow, Submodule.starProjection_top]
  have hr_sum : ∀ t : ℕ, r t p0 + r t p1 = 4 := by
    intro t
    change (w t p0 - Real.log (t : ℝ) * wHat p0 - wTilde p0) +
      (w t p1 - Real.log (t : ℝ) * wHat p1 - wTilde p1) = 4
    have hwh : wHat p0 + wHat p1 = 0 := by norm_num [wHat, hmk_p0, hmk_p1]
    have hwt : wTilde p0 + wTilde p1 = Real.log a := by simp [wTilde, hmk_p0, hmk_p1]
    have hlw : Real.log (t : ℝ) * wHat p0 + Real.log (t : ℝ) * wHat p1 = 0 := by
      have : Real.log (t : ℝ) * wHat p0 + Real.log (t : ℝ) * wHat p1 =
          Real.log (t : ℝ) * (wHat p0 + wHat p1) := by ring
      rw [this, hwh, mul_zero]
    linarith [hw_sum t]
  let δ : ℕ → ℝ := fun t => u t - Real.log (t : ℝ) - Real.log a
  have hr_diff : ∀ t : ℕ, r t p0 - r t p1 = δ t := by
    intro t
    change (w t p0 - Real.log (t : ℝ) * wHat p0 - wTilde p0) -
      (w t p1 - Real.log (t : ℝ) * wHat p1 - wTilde p1) = δ t
    have hwh : wHat p0 - wHat p1 = 1 := by norm_num [wHat, hmk_p0, hmk_p1]
    have hwt : wTilde p0 - wTilde p1 = Real.log a := by simp [wTilde, hmk_p0, hmk_p1]
    have hlw : Real.log (t : ℝ) * wHat p0 - Real.log (t : ℝ) * wHat p1 = Real.log (t : ℝ) := by
      have : Real.log (t : ℝ) * wHat p0 - Real.log (t : ℝ) * wHat p1 =
          Real.log (t : ℝ) * (wHat p0 - wHat p1) := by ring
      rw [this, hwh, mul_one]
    simp only [δ, u]; linarith
  have hP1_gt : ∀ t : ℕ, 1 < ‖mcBlockProj X y wHat (r t)‖ := by
    intro t
    rw [hP1_id]
    have hsq : 1 < ‖r t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner_mc]
      have : (r t p0) ^ 2 + (r t p1) ^ 2 = ((r t p0 + r t p1) ^ 2 + (r t p0 - r t p1) ^ 2) / 2 := by ring
      nlinarith [hr_sum t, sq_nonneg (r t p0 - r t p1)]
    nlinarith [norm_nonneg (r t)]
  obtain ⟨hδ_tend, hδ_lip⟩ := one_div_exp_recursion_delta_tendsto a ha0 ha1 u hu0 hu_step
  have hspec := (hclaim η hηp hηlt wTilde hwTilde_eq w0).2 1 one_pos 1 one_pos
  obtain ⟨_, t2, ht2⟩ := hspec
  have hev : ∀ᶠ t : ℕ in atTop, |δ t| < 1 := by
    have := (Metric.tendsto_atTop.mp hδ_tend) 1 one_pos
    filter_upwards [eventually_ge_atTop (Classical.choose this)] with t ht
    simpa [Real.dist_eq] using Classical.choose_spec this t ht
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  set t : ℕ := max (max t2 T) 1 + 1
  have ht_gt_t2 : t2 < t := by omega
  have ht_ge_T : T ≤ t := by omega
  have ht_ge1 : 1 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hbound := (ht2 t ht_gt_t2 (hP1_gt t)).1
  have hip_eq : inner ℝ (r (t + 1) - r t) (r t) = (1 / 2 : ℝ) * (δ (t + 1) - δ t) * δ t := by
    rw [hinner_mc]
    simp only [PiLp.sub_apply]
    have hs1 : (r (t + 1) p0 - r t p0) + (r (t + 1) p1 - r t p1) = 0 := by
      linarith [hr_sum (t + 1), hr_sum t]
    have hd1 : (r (t + 1) p0 - r t p0) - (r (t + 1) p1 - r t p1) = δ (t + 1) - δ t := by
      linarith [hr_diff (t + 1), hr_diff t]
    have hp0 : r (t + 1) p0 - r t p0 = (δ (t + 1) - δ t) / 2 := by linarith
    have hp1 : r (t + 1) p1 - r t p1 = -((δ (t + 1) - δ t) / 2) := by linarith
    rw [hp0, hp1]
    have : (δ (t + 1) - δ t) / 2 * r t p0 + -((δ (t + 1) - δ t) / 2) * r t p1 =
        (1 / 2 : ℝ) * (δ (t + 1) - δ t) * (r t p0 - r t p1) := by ring
    rw [this, hr_diff t]
  rw [hip_eq, Real.rpow_neg_one] at hbound
  have habs_ip : |(1 / 2 : ℝ) * (δ (t + 1) - δ t) * δ t| < 1 / (t : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |δ (t + 1) - δ t| ≤ 2 / (t : ℝ) := hδ_lip t ht_ge1
    have h2 : |δ t| < 1 := hT t ht_ge_T
    calc (1 / 2 : ℝ) * |δ (t + 1) - δ t| * |δ t|
        ≤ (1 / 2 : ℝ) * (2 / (t : ℝ)) * |δ t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg _)
      _ = (1 / (t : ℝ)) * |δ t| := by ring
      _ < (1 / (t : ℝ)) * 1 := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 1 / (t : ℝ) := mul_one _
  have hlow := (abs_lt.mp habs_ip).1
  rw [one_div] at hlow
  linarith

end Audit.A9133
