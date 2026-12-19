import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8189

open Filter Topology Real BigOperators
open scoped Classical

/-- Euclidean vector space of dimension d. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Linear separability of a dataset with all labels absorbed to +1 (Assumption 1). -/
def isLinSep {N d : ℕ} (X : Fin N → Euc d) : Prop :=
  ∃ wstar : Euc d, ∀ n : Fin N, 0 < inner ℝ wstar (X n)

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

/-- Empirical loss sum_n ℓ(w^T x_n). -/
noncomputable def empLoss {N d : ℕ} (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (w : Euc d) : ℝ :=
  ∑ n : Fin N, ℓ (inner ℝ w (X n))

/-- Empirical gradient sum_n ℓ'(w^T x_n) x_n. -/
noncomputable def empGrad {N d : ℕ} (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (w : Euc d) : Euc d :=
  ∑ n : Fin N, deriv ℓ (inner ℝ w (X n)) • X n

/-- Gradient descent iterates with constant step size η starting at w0. -/
noncomputable def gdIter {N d : ℕ} (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (η : ℝ) (w0 : Euc d) : ℕ → Euc d
  | 0 => w0
  | t + 1 => gdIter X ℓ η w0 t - η • empGrad X ℓ (gdIter X ℓ η w0 t)

/-- Squared maximal singular value σ_max^2(X) = sup_{‖v‖ ≤ 1} sum_n (v^T x_n)^2. -/
noncomputable def sigmaMaxSq {N d : ℕ} (X : Fin N → Euc d) : ℝ :=
  sSup {r : ℝ | ∃ v : Euc d, ‖v‖ ≤ 1 ∧ r = ∑ n : Fin N, (inner ℝ v (X n)) ^ 2}

/-- General gradient descent on a differentiable objective L with gradient gL. -/
noncomputable def gdGen {d : ℕ} (gL : Euc d → Euc d) (η : ℝ) (w0 : Euc d) : ℕ → Euc d
  | 0 => w0
  | t + 1 => gdGen gL η w0 t - η • gL (gdGen gL η w0 t)

/-- β-smoothness of an objective L with gradient gL. -/
def isBetaSmooth {d : ℕ} (L : Euc d → ℝ) (gL : Euc d → Euc d) (β : ℝ) : Prop :=
  0 < β ∧
  (∀ w : Euc d, HasGradientAt L (gL w) w) ∧
  (∀ u v : Euc d, ‖gL u - gL v‖ ≤ β * ‖u - v‖)

/-- Hard-margin L2 SVM solution on a dataset X. -/
def isMaxMargin {N d : ℕ} (X : Fin N → Euc d) (wHat : Euc d) : Prop :=
  (∀ n : Fin N, 1 ≤ inner ℝ wHat (X n)) ∧
  (∀ w : Euc d, (∀ n : Fin N, 1 ≤ inner ℝ w (X n)) → ‖wHat‖ ^ 2 ≤ ‖w‖ ^ 2)

/-- Hard-margin L2 SVM solution restricted to an index subset S. -/
def isMaxMarginSub {N d : ℕ} (X : Fin N → Euc d) (S : Finset (Fin N)) (wHat : Euc d) : Prop :=
  (∀ n ∈ S, 1 ≤ inner ℝ wHat (X n)) ∧
  (∀ w : Euc d, (∀ n ∈ S, 1 ≤ inner ℝ w (X n)) → ‖wHat‖ ^ 2 ≤ ‖w‖ ^ 2)

/-- Support vector index set S = {n | wHat^T x_n = 1}. -/
noncomputable def supportFinset {N d : ℕ} (X : Fin N → Euc d) (wHat : Euc d) : Finset (Fin N) :=
  Finset.univ.filter (fun n : Fin N => inner ℝ wHat (X n) = 1)

/-- SVM KKT conditions (eq. 4 / eq. kkt). -/
def isKKTAlpha {N d : ℕ} (X : Fin N → Euc d) (wHat : Euc d) (α : Fin N → ℝ) : Prop :=
  wHat = ∑ n : Fin N, α n • X n ∧
  ∀ n : Fin N, (0 ≤ α n ∧ inner ℝ wHat (X n) = 1) ∨ (α n = 0 ∧ 1 < inner ℝ wHat (X n))

/-- Orthogonal projection onto a submodule V of Euc d. -/
noncomputable def projVec {d : ℕ} (V : Submodule ℝ (Euc d)) (v : Euc d) : Euc d :=
  (V.orthogonalProjectionOnto v : Euc d)

/-- Iterated natural logarithm log^{∘k}(t). -/
noncomputable def iterLog (k : ℕ) (t : ℝ) : ℝ :=
  Nat.iterate Real.log k t

/-- Logistic loss log(1 + exp(-u)). -/
noncomputable def logisticLoss (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-u))

/-- Recursive state for the degenerate-case decomposition (Appendix C):
    (W_{m}, Sbar_{m}), where W_m = (span ⋃_{k ≤ m} {x_n | n ∈ S_k})ᗮ is the range of Pbar_m. -/
noncomputable def stageW_step {N d : ℕ} (X : Fin N → Euc d)
    (W : Submodule ℝ (Euc d)) (Sbar : Finset (Fin N)) : Euc d :=
  if h : ∃ w : Euc d, isMaxMarginSub (fun n => projVec W (X n)) Sbar w
  then Classical.choose h
  else 0

noncomputable def stageS_step {N d : ℕ} (X : Fin N → Euc d)
    (W : Submodule ℝ (Euc d)) (Sbar : Finset (Fin N)) : Finset (Fin N) :=
  let w := stageW_step X W Sbar
  let Seq := Sbar.filter (fun n => inner ℝ w (projVec W (X n)) = 1)
  Seq.filter (fun n =>
    ∃ α : Fin N → ℝ,
      (∀ k, 0 ≤ α k) ∧
      (∀ k, k ∉ Seq → α k = 0) ∧
      0 < α n ∧
      w = ∑ k : Fin N, α k • projVec W (X k))

noncomputable def stageState {N d : ℕ} (X : Fin N → Euc d) : ℕ → Submodule ℝ (Euc d) × Finset (Fin N)
  | 0 => (⊤, Finset.univ)
  | m + 1 =>
    let st := stageState X m
    let W := st.1
    let Sbar := st.2
    let w := stageW_step X W Sbar
    let S := stageS_step X W Sbar
    let Sbar_next := Sbar.filter (fun n => n ∉ S ∧ inner ℝ w (projVec W (X n)) = 1)
    let W_next := W ⊓ (Submodule.span ℝ ((fun n => projVec W (X n)) '' (S : Set (Fin N))))ᗮ
    (W_next, Sbar_next)

/-- Projection range W_m = range(Pbar_m), remaining zero-dual support set Sbar_m,
    non-zero-dual support set S_m, non-support set S_m^+, and stage max-margin vector wHat_m. -/
noncomputable def stageSub {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) : Submodule ℝ (Euc d) :=
  (stageState X m).1

noncomputable def stageSbar {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) : Finset (Fin N) :=
  (stageState X m).2

noncomputable def stageW {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) : Euc d :=
  if m = 0 then 0 else stageW_step X (stageSub X (m - 1)) (stageSbar X (m - 1))

noncomputable def stageS {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) : Finset (Fin N) :=
  if m = 0 then ∅ else stageS_step X (stageSub X (m - 1)) (stageSbar X (m - 1))

noncomputable def stageSplus {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) : Finset (Fin N) :=
  if m = 0 then ∅
  else (stageSbar X (m - 1)).filter (fun n => 1 < inner ℝ (stageW X m) (projVec (stageSub X (m - 1)) (X n)))

noncomputable def stagePbar {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) (v : Euc d) : Euc d :=
  projVec (stageSub X m) v

noncomputable def stageP {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) (v : Euc d) : Euc d :=
  v - projVec (stageSub X m) v

/-- Stopping stage M = min {m : ℕ | Sbar_m = ∅}. -/
noncomputable def stageM {N d : ℕ} (X : Fin N → Euc d) : ℕ :=
  sInf {m : ℕ | stageSbar X m = ∅}

/-- Residual sequence wTilde_m satisfying eqs. (w tilde-1) and (w tilde constraints) of Appendix C. -/
def isWTildeSeq {N d : ℕ} (X : Fin N → Euc d) (η : ℝ) (M : ℕ) (wt : ℕ → Euc d) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ M →
    stageP X (m - 1) (wt m) = 0 ∧
    stagePbar X m (wt m) = 0 ∧
    η • (∑ n ∈ stageS X m, Real.exp (-(∑ k ∈ Finset.Icc 1 m, inner ℝ (wt k) (X n))) • stagePbar X (m - 1) (X n)) = stageW X m

/-- Correction vectors wCheck_{k,m} satisfying eqs. (w check) and (w check constraints) of Appendix C. -/
def isWCheckSystem {N d : ℕ} (X : Fin N → Euc d) (wTilde : Euc d) (m : ℕ) (wc : ℕ → Euc d) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k < m → stageP X (k - 1) (wc k) = 0 ∧ stagePbar X k (wc k) = 0) ∧
  (∑ n ∈ stageS X m, Real.exp (-inner ℝ wTilde (X n)) • stageP X (m - 1) (X n)) =
    ∑ k ∈ Finset.Icc 1 (m - 1), ∑ n ∈ stageS X k, (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (wc k)) • X n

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

/-- Multi-class linear separability (Assumption multi-class separability). -/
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

-- =========================================================================
-- Formal statements of all 19 numbered claims in arXiv:1710.10345
-- =========================================================================

/-- Lemma 1 (lem: convergence of linear classifiers):
    Under Assumptions 1 and 2, with 0 < η < 2 / (β * σ_max^2(X)), GD drives
    (1) L(w(t)) -> 0, (2) ‖w(t)‖ -> ∞, (3) w(t)^T x_n -> ∞ for all n. -/
def claim_1 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
    isLinSep X →
    isValidLoss ℓ β →
    0 < η → η < 2 / (β * sigmaMaxSq X) →
    let w := gdIter X ℓ η w0
    Tendsto (fun t => empLoss X ℓ (w t)) atTop (𝓝 0) ∧
    Tendsto (fun t => ‖w t‖) atTop atTop ∧
    (∀ n : Fin N, Tendsto (fun t => inner ℝ (w t) (X n)) atTop atTop)

/-- Theorem 3 (thm: main theorem):
    For any linearly separable dataset, valid exponential-tailed loss (a=c=1), and
    0 < η < 2 / (β * σ_max^2(X)), w(t) = wHat * log t + ρ(t) with ‖ρ(t)‖ = O(log log t)
    and w(t)/‖w(t)‖ -> wHat/‖wHat‖. Furthermore, for almost all datasets, ρ(t) is bounded. -/
def claim_2 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
    (∀ (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
      isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
      0 < η → η < 2 / (β * sigmaMaxSq X) →
      ∃ wHat : Euc d, isMaxMargin X wHat ∧
        let w := gdIter X ℓ η w0
        let ρ := fun t : ℕ => w t - Real.log (t : ℝ) • wHat
        (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ‖ρ t‖ ≤ C * Real.log (Real.log (t : ℝ))) ∧
        Tendsto (fun t : ℕ => (‖w t‖)⁻¹ • w t) atTop (𝓝 ((‖wHat‖)⁻¹ • wHat))) ∧
    (∀ᵐ X : Fin N → Euc d ∂MeasureTheory.volume,
      ∀ (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
        isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
        0 < η → η < 2 / (β * sigmaMaxSq X) →
        ∃ wHat : Euc d, isMaxMargin X wHat ∧
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ‖gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat‖ ≤ C)

/-- Theorem 4 (thm: refined Theorem):
    For almost all datasets, if the support vectors span the data, then
    ρ(t) = w(t) - wHat * log t -> wTilde solving η exp(-x_n^T wTilde) = α_n for all n in S. -/
def claim_3 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ᵐ X : Fin N → Euc d ∂MeasureTheory.volume,
    ∀ (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d) (wHat : Euc d) (α : Fin N → ℝ),
      isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
      0 < η → η < 2 / (β * sigmaMaxSq X) →
      isMaxMargin X wHat → isKKTAlpha X wHat α →
      Submodule.span ℝ (Set.range (fun n : supportFinset X wHat => X n.1)) =
        Submodule.span ℝ (Set.range X) →
      ∃ wTilde : Euc d,
        (∀ n ∈ supportFinset X wHat, η * Real.exp (-inner ℝ (X n) wTilde) = α n) ∧
        Tendsto (fun t : ℕ => gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat) atTop (𝓝 wTilde)

/-- Theorem 5 (thm: rates):
    Convergence rates for normalized weight error, angle, margin gap, and training loss,
    with the refined a.e. rates for normalized weight error and angle. -/
def claim_4 : Prop :=
  ∀ (N d : ℕ) (hN : 0 < N), 0 < d →
    (∀ (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
      isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
      0 < η → η < 2 / (β * sigmaMaxSq X) →
      ∃ wHat : Euc d, isMaxMargin X wHat ∧
        let w := gdIter X ℓ η w0
        (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
          ‖(‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat‖ ≤ C * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ))) ∧
        (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
          1 - inner ℝ (w t) wHat / (‖w t‖ * ‖wHat‖) ≤ C * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ)) ^ 2) ∧
        (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
          1 / ‖wHat‖ - (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n => inner ℝ (X n) (w t))) / ‖w t‖ ≤ C / Real.log (t : ℝ)) ∧
        (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
          empLoss X ℓ (w t) ≤ C / (t : ℝ))) ∧
    (∀ᵐ X : Fin N → Euc d ∂MeasureTheory.volume,
      ∀ (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
        isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
        0 < η → η < 2 / (β * sigmaMaxSq X) →
        ∃ wHat : Euc d, isMaxMargin X wHat ∧
          let w := gdIter X ℓ η w0
          (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
            ‖(‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat‖ ≤ C / Real.log (t : ℝ)) ∧
          (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
            1 - inner ℝ (w t) wHat / (‖w t‖ * ‖wHat‖) ≤ C / (Real.log (t : ℝ)) ^ 2))

/-- Corollary 6 (unnumbered corollary in Section 3):
    For logistic loss and validation set V with some x in V satisfying x^T wHat < 0,
    the validation loss grows as Ω(log t). -/
def claim_5 : Prop :=
  ∀ (N M d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (V : Fin M → Euc d) (η : ℝ) (w0 wHat : Euc d),
    isLinSep X →
    isMaxMargin X wHat →
    0 < η → η < 2 / ((1 / 4 : ℝ) * sigmaMaxSq X) →
    (∃ j : Fin M, inner ℝ (V j) wHat < 0) →
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      c * Real.log (t : ℝ) ≤ empLoss V logisticLoss (gdIter X logisticLoss η w0 t)

/-- Theorem 7 (thm:mainMulti):
    Multi-class softmax cross-entropy GD on separable data: assuming eq. (13) has a solution,
    for any w0 and small enough step size η, w_k(t) = wHat_k log t + ρ_k(t) with bounded ρ_k(t). -/
def claim_6 : Prop :=
  ∀ (N K d : ℕ), 0 < N → 2 ≤ K → 0 < d →
  ∀ (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat : MCEuc K d) (α : Fin N → Fin K → ℝ),
    mcIsLinSep X y →
    mcIsMaxMargin X y wHat →
    mcIsKKT X y wHat α →
    ∃ η0 : ℝ, 0 < η0 ∧
    ∀ (η : ℝ), 0 < η → η < η0 →
      (∃ wTilde : MCEuc K d, ∀ k : Fin K, ∀ n ∈ mcSupport X y wHat k,
        η * Real.exp (-inner ℝ (X n) (mcRow wTilde (y n) - mcRow wTilde k)) = α n k) →
      ∀ (w0 : MCEuc K d),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ k : Fin K,
          ‖mcRow (mcGD X y η w0 t) k - Real.log (t : ℝ) • mcRow wHat k‖ ≤ C

/-- Corollary 8 (unnumbered corollary in Section 4.2, ReLU DNN single-layer GD):
    Optimizing a single weight layer w_l of a multilayer ReLU net whose loss converges to 0
    and whose ReLU inputs do not switch signs after t0 makes w_l(t)/‖w_l(t)‖ converge to
    the normalized global hard-margin optimum wHat_l = argmin ‖w_l‖^2 s.t. y_n u_n(w_l) ≥ 1. -/
def claim_7 : Prop :=
  ∀ (N L : ℕ), 0 < N → 2 ≤ L →
  ∀ (dims : Fin (L + 1) → ℕ) (hOut : dims (Fin.last L) = 1)
    (W : (j : Fin L) → Euc (dims j.succ * dims j.castSucc))
    (l : Fin L) (X : Fin N → Euc (dims 0)) (y : Fin N → ℝ)
    (ℓ : ℝ → ℝ) (β : ℝ)
    (w0 : Euc (dims l.succ * dims l.castSucc)),
    (∀ n, y n = 1 ∨ y n = -1) →
    isValidLoss ℓ β → hasTightExpTail ℓ →
    (∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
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
        Tendsto (fun t : ℕ => (‖w t‖)⁻¹ • w t) atTop (𝓝 ((‖wHat‖)⁻¹ • wHat)))

/-- Theorem 9 (thm: main theorem almost everywhere):
    For almost every linearly separable dataset, w(t) = wHat log t + ρ(t) with bounded ρ(t)
    and w(t)/‖w(t)‖ -> wHat/‖wHat‖. -/
def claim_8 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ᵐ X : Fin N → Euc d ∂MeasureTheory.volume,
    ∀ (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
      isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
      0 < η → η < 2 / (β * sigmaMaxSq X) →
      ∃ wHat : Euc d, isMaxMargin X wHat ∧
        let w := gdIter X ℓ η w0
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ‖w t - Real.log (t : ℝ) • wHat‖ ≤ C) ∧
        Tendsto (fun t : ℕ => (‖w t‖)⁻¹ • w t) atTop (𝓝 ((‖wHat‖)⁻¹ • wHat))

/-- Lemma 10 (lem: GD convergence):
    For a β-smooth non-negative objective L and 0 < η < 2 / β, gradient descent yields
    sum_u ‖∇L(w(u))‖^2 < ∞ and ‖∇L(w(t))‖^2 -> 0. -/
def claim_9 : Prop :=
  ∀ (d : ℕ) (L : Euc d → ℝ) (gL : Euc d → Euc d) (β η : ℝ) (w0 : Euc d),
    isBetaSmooth L gL β →
    (∀ w : Euc d, 0 ≤ L w) →
    0 < η → η < 2 / β →
    let w := gdGen gL η w0
    Summable (fun u : ℕ => ‖gL (w u)‖ ^ 2) ∧
    Tendsto (fun t : ℕ => ‖gL (w t)‖ ^ 2) atTop (𝓝 0)

/-- Lemma 11 (lem: correlation bound):
    In the setting of Appendix A (with r(t) = w(t) - wHat log t - wTilde, P_1 projecting onto span S),
    (1) ∃ C1 t1, ∀ t > t1, (r(t+1)-r(t))^T r(t) ≤ C1 t^{-min(θ, 1+1.5μ+, 1+0.5μ-)},
    (2) ∀ ε1 > 0, ∃ C2 t2, ∀ t > t2, ‖P_1 r(t)‖ ≥ ε1 → (r(t+1)-r(t))^T r(t) ≤ -C2 t^{-1}. -/
def claim_10 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 wHat wTilde : Euc d) (α : Fin N → ℝ)
    (μp μm up um θ : ℝ),
    isLinSep X → isValidLoss ℓ β →
    0 < μp → 0 < μm →
    (∀ u : ℝ, up < u → -deriv ℓ u ≤ (1 + Real.exp (-μp * u)) * Real.exp (-u)) →
    (∀ u : ℝ, um < u → Real.exp (-u) * (1 - Real.exp (-μm * u)) ≤ -deriv ℓ u) →
    0 < η → η < 2 / (β * sigmaMaxSq X) →
    isMaxMargin X wHat → isKKTAlpha X wHat α →
    (∀ n ∈ supportFinset X wHat, η * Real.exp (-inner ℝ (X n) wTilde) = α n) →
    1 < θ → (∀ n : Fin N, n ∉ supportFinset X wHat → θ ≤ inner ℝ (X n) wHat) →
    let w := gdIter X ℓ η w0
    let r := fun t : ℕ => w t - Real.log (t : ℝ) • wHat - wTilde
    let V1 := Submodule.span ℝ ((fun n => X n) '' (supportFinset X wHat : Set (Fin N)))
    (∃ C1 : ℝ, 0 < C1 ∧ ∃ t1 : ℕ, ∀ t : ℕ, t1 < t →
      inner ℝ (r (t + 1) - r t) (r t) ≤ C1 * (t : ℝ) ^ (-(min θ (min (1 + 1.5 * μp) (1 + 0.5 * μm))))) ∧
    (∀ ε1 : ℝ, 0 < ε1 → ∃ C2 : ℝ, 0 < C2 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
      ε1 ≤ ‖projVec V1 (r t)‖ →
      inner ℝ (r (t + 1) - r t) (r t) ≤ -C2 * (t : ℝ) ^ (-1 : ℝ))

/-- Lemma 12 (lem: alpha):
    For almost all linearly separable datasets, there is a unique KKT dual vector α;
    moreover α_n ≠ 0 for all support vectors n in S, and |S| ≤ d. -/
def claim_11 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ᵐ X : Fin N → Euc d ∂MeasureTheory.volume,
    isLinSep X →
    ∃ wHat : Euc d, isMaxMargin X wHat ∧
    ∃ α : Fin N → ℝ, isKKTAlpha X wHat α ∧
      (∀ α' : Fin N → ℝ, isKKTAlpha X wHat α' → α' = α) ∧
      (∀ n ∈ supportFinset X wHat, α n ≠ 0) ∧
      (supportFinset X wHat).card ≤ d

/-- Theorem 13 (theorem: main2):
    For all linearly separable datasets (including degenerate measure-zero cases),
    w(t) = ∑_{m=1}^M wHat_m log^{∘m}(t) + ρ(t) with bounded residual ρ(t). -/
def claim_12 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d),
    isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
    0 < η → η < 2 / (β * sigmaMaxSq X) →
    let M := stageM X
    let w := gdIter X ℓ η w0
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      ‖w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ ≤ C

/-- Lemma 14 (lem: r correlation):
    In Appendix C's degenerate-case decomposition, with r(t) = w(t) - q(t),
    there exist non-negative summable κ1, κ2 such that
    (r(t+1) - r(t))^T r(t) ≤ κ1(t) ‖r(t)‖ + κ2(t) for all t ≥ t0. -/
def claim_13 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 : Euc d)
    (wt : ℕ → Euc d) (wc : ℕ → ℕ → Euc d),
    isLinSep X → isValidLoss ℓ β → hasTightExpTail ℓ →
    0 < η → η < 2 / (β * sigmaMaxSq X) →
    let M := stageM X
    let wTilde := ∑ m ∈ Finset.Icc 1 M, wt m
    isWTildeSeq X η M wt →
    (∀ m : ℕ, 2 ≤ m → m ≤ M → isWCheckSystem X wTilde m (wc m)) →
    let q := fun t : ℕ =>
      ∑ m ∈ Finset.Icc 1 M,
        (iterLog m (t : ℝ) • stageW X m + wt m +
          ∑ k ∈ Finset.Icc 1 (m - 1), (∏ r ∈ Finset.Icc k (m - 1), iterLog r (t : ℝ))⁻¹ • wc m k)
    let r := fun t : ℕ => gdIter X ℓ η w0 t - q t
    ∃ κ1 κ2 : ℕ → ℝ,
      (∀ t, 0 ≤ κ1 t) ∧ (∀ t, 0 ≤ κ2 t) ∧
      Summable κ1 ∧ Summable κ2 ∧
      ∀ t : ℕ, 1 ≤ t → inner ℝ (r (t + 1) - r t) (r t) ≤ κ1 t * ‖r t‖ + κ2 t

/-- Lemma 15 (lem: PhiSum):
    Given non-negative φ, h, z : N -> R and C1 > 0 with sum_{t=1}^∞ h(t) ≤ C1 and
    φ(t+1)^2 ≤ z(t) + h(t) φ(t) + φ(t)^2 for all t ≥ 1, there exist C2, C3 > 0 such that
    φ(t+1)^2 ≤ C2 + C3 sum_{u=1}^t z(u) for all t ≥ 1. -/
def claim_14 : Prop :=
  ∀ (φ h z : ℕ → ℝ) (C1 : ℝ),
    (∀ t, 0 ≤ φ t) → (∀ t, 0 ≤ h t) → (∀ t, 0 ≤ z t) →
    0 < C1 →
    Summable h → (∑' t : ℕ, h (t + 1)) ≤ C1 →
    (∀ t : ℕ, 1 ≤ t → φ (t + 1) ^ 2 ≤ z t + h t * φ t + φ t ^ 2) →
    ∃ C2 C3 : ℝ, 0 < C2 ∧ 0 < C3 ∧
      ∀ t : ℕ, 1 ≤ t → φ (t + 1) ^ 2 ≤ C2 + C3 * ∑ u ∈ Finset.Icc 1 t, z u

/-- Lemma 16 (lem:logtsum / lem:int):
    For f(t) = ∏_{r=0}^M (log^{∘r} t)^{-ν(r)}, if there exists m0 ≤ M with ν(m0) > 1
    and ν(r) = 1 for all r < m0, then f is summable (over sufficiently large t). -/
def claim_15 : Prop :=
  ∀ (M : ℕ) (ν : Fin (M + 1) → ℝ) (m0 : Fin (M + 1)),
    (∀ r : Fin (M + 1), r < m0 → ν r = 1) →
    1 < ν m0 →
    ∃ T : ℕ, Summable (fun k : ℕ =>
      ∏ r : Fin (M + 1), (iterLog r.1 ((k + T : ℕ) : ℝ)) ^ (-ν r))

/-- Lemma 17 (lem: existence of solutions, Appendix C.4):
    For every strictly positive β on S_1, there exists a unique wTilde_1 orthogonal to
    ker(X_{S_1}^T) such that ∑_{n ∈ S_1} β_n exp(-x_n^T wTilde_1) x_n = wHat_1. -/
def claim_16 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (β : Fin N → ℝ),
    isLinSep X →
    (∀ n ∈ stageS X 1, 0 < β n) →
    ∃! wT : Euc d,
      (∑ n ∈ stageS X 1, (β n * Real.exp (-inner ℝ (X n) wT)) • X n = stageW X 1) ∧
      (∀ z : Euc d, (∀ n ∈ stageS X 1, inner ℝ z (X n) = 0) → inner ℝ wT z = 0)

/-- Lemma 18 (Appendix C.5, existence and uniqueness of wCheck_{k,m}):
    For every m ≥ 2 and every wTilde in R^d, the linear system eq. (w check) with
    constraints P_{k-1} wc_k = 0 and Pbar_k wc_k = 0 has a unique solution. -/
def claim_17 : Prop :=
  ∀ (N d : ℕ), 0 < N → 0 < d →
  ∀ (X : Fin N → Euc d) (wTilde : Euc d) (m : ℕ),
    isLinSep X → 2 ≤ m →
    ∃! wc : ℕ → Euc d,
      (∀ k : ℕ, k ∉ Finset.Icc 1 (m - 1) → wc k = 0) ∧
      isWCheckSystem X wTilde m wc

/-- Lemma 19 (lem: convergence of softmax-cross-entropy):
    For multi-class softmax cross-entropy GD on strictly separable data with small enough η,
    (1) L(w(t)) -> 0, (2) ‖w(t)‖ -> ∞, (3) w(t)^T (A_{y_n} - A_k) x_n -> ∞ for all n and k ≠ y_n. -/
def claim_18 : Prop :=
  ∀ (N K d : ℕ), 0 < N → 2 ≤ K → 0 < d →
  ∀ (X : Fin N → Euc d) (y : Fin N → Fin K),
    mcIsLinSep X y →
    ∃ η0 : ℝ, 0 < η0 ∧
    ∀ (η : ℝ), 0 < η → η < η0 →
    ∀ (w0 : MCEuc K d),
      let w := mcGD X y η w0
      Tendsto (fun t => mcLoss X y (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => ‖w t‖) atTop atTop ∧
      (∀ n : Fin N, ∀ k : Fin K, k ≠ y n →
        Tendsto (fun t => inner ℝ (w t) (mcDiff X y n k)) atTop atTop)

/-- Lemma 20 (lemma:1, Appendix F):
    Multi-class correlation bound for r(t) = w(t) - wHat log t - wTilde. -/
def claim_19 : Prop :=
  ∀ (N K d : ℕ), 0 < N → 2 ≤ K → 0 < d →
  ∀ (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat wTilde : MCEuc K d)
    (α : Fin N → Fin K → ℝ) (θ : ℝ),
    mcIsLinSep X y →
    mcIsMaxMargin X y wHat →
    mcIsKKT X y wHat α →
    1 < θ → (∀ n : Fin N, ∀ k : Fin K, k ≠ y n → n ∉ mcSupport X y wHat k →
      θ ≤ inner ℝ (mcDiff X y n k) wHat) →
    ∃ η0 : ℝ, 0 < η0 ∧
    ∀ (η : ℝ), 0 < η → η < η0 →
      (∀ k : Fin K, ∀ n ∈ mcSupport X y wHat k,
        η * Real.exp (-inner ℝ (X n) (mcRow wTilde (y n) - mcRow wTilde k)) = α n k) →
      ∀ (w0 : MCEuc K d),
        let r := fun t : ℕ => mcGD X y η w0 t - Real.log (t : ℝ) • wHat - wTilde
        let V1 := Submodule.span ℝ {v : MCEuc K d | ∃ k : Fin K, ∃ n ∈ mcSupport X y wHat k, v = mcDiff X y n k}
        (∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∃ t1 : ℕ, ∀ t : ℕ, t1 < t →
          inner ℝ (r (t + 1) - r t) (r t) ≤ C1 * (t : ℝ) ^ (-θ) + C2 * (t : ℝ) ^ (-2 : ℝ)) ∧
        (∀ ε1 : ℝ, 0 < ε1 → ∃ C3 : ℝ, 0 < C3 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
          ε1 < ‖(V1.orthogonalProjectionOnto (r t) : MCEuc K d)‖ →
          inner ℝ (r (t + 1) - r t) (r t) ≤ -C3 * (t : ℝ) ^ (-1 : ℝ))

-- =========================================================================
-- Part 1 Proofs: Lemma 10 (claim_9), Lemma 1 (claim_1), Lemma 15 (claim_14),
-- Lemma 16 (claim_15), Lemma 17 (claim_16)
-- =========================================================================

private lemma tendsto_sum_nhds {α β : Type*} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset β} {f : β → α → E} {g : β → E}
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (g b))) :
    Tendsto (fun a => ∑ b ∈ s, f b a) l (𝓝 (∑ b ∈ s, g b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))

private lemma continuous_sum_finset {X β E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset β) {f : β → X → E}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun x => ∑ b ∈ s, f b x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))


private lemma iterLog_succ_eq (k : ℕ) (x : ℝ) : iterLog (k + 1) x = Real.log (iterLog k x) :=
  Function.iterate_succ_apply' Real.log k x

private lemma iterLog_tendsto_atTop (k : ℕ) : Tendsto (fun t : ℕ => iterLog k (t : ℝ)) atTop atTop := by
  induction k with
  | zero => simpa [iterLog] using tendsto_natCast_atTop_atTop
  | succ r ihr =>
    exact (Real.tendsto_log_atTop.comp ihr).congr (fun t => (iterLog_succ_eq r (t : ℝ)).symm)

private lemma finset_one_le_prod_r {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    nlinarith

private lemma finset_prod_le_one_r {α : Type*} (s : Finset α) {f : α → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun b hb => h0 b (Finset.mem_insert_of_mem hb)) (fun b hb => h1 b (Finset.mem_insert_of_mem hb))
    have hs0 : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg (fun b hb => h0 b (Finset.mem_insert_of_mem hb))
    nlinarith

private lemma finset_prod_le_prod_r {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf0 a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hps : ∏ b ∈ s, f b ≤ ∏ b ∈ s, g b := ih (fun b hb => hf0 b (Finset.mem_insert_of_mem hb)) (fun b hb => hfg b (Finset.mem_insert_of_mem hb))
    have hpf0 : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg (fun b hb => hf0 b (Finset.mem_insert_of_mem hb))
    exact mul_le_mul hfga hps hpf0 (le_trans hfa hfga)

private lemma hasDerivAt_finset_prod_r {α : Type*} [DecidableEq α] (s : Finset α) {f : α → ℝ → ℝ} {f' : α → ℝ} {x : ℝ}
    (hf : ∀ a ∈ s, HasDerivAt (f a) (f' a) x) :
    HasDerivAt (fun t => ∏ a ∈ s, f a t) (∑ a ∈ s, (∏ b ∈ s.erase a, f b x) * f' a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hmul := h1.mul h2
    have hfn : (fun t => ∏ b ∈ insert a s, f b t) = fun t => f a t * ∏ b ∈ s, f b t :=
      funext (fun t => Finset.prod_insert ha)
    have hval : f' a * (∏ b ∈ s, f b x) + f a x * (∑ b ∈ s, (∏ c ∈ s.erase b, f c x) * f' b) =
        ∑ b ∈ insert a s, (∏ c ∈ (insert a s).erase b, f c x) * f' b := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a) _, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [ha])]; ring
    rw [hfn]; exact hval ▸ hmul
private lemma finset_prod_le_prod_nn {β : Type*} (s : Finset β) {f g : β → ℝ}
    (hf : ∀ b ∈ s, 0 ≤ f b) (hfg : ∀ b ∈ s, f b ≤ g b) :
    ∏ b ∈ s, f b ≤ ∏ b ∈ s, g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact mul_le_mul (hfg b (Finset.mem_insert_self b s))
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)) (fun c hc => hfg c (Finset.mem_insert_of_mem hc)))
      (Finset.prod_nonneg (fun c hc => hf c (Finset.mem_insert_of_mem hc)))
      (le_trans (hf b (Finset.mem_insert_self b s)) (hfg b (Finset.mem_insert_self b s)))

private lemma descent_lemma {d : ℕ} {L : Euc d → ℝ} {gL : Euc d → Euc d} {β : ℝ}
    (hs : isBetaSmooth L gL β) (x y : Euc d) :
    L x ≤ L y + inner ℝ (gL y) (x - y) + (β / 2) * ‖x - y‖ ^ 2 := by
  set v := x - y
  let g : ℝ → ℝ := fun s => L (y + s • v)
  let g' : ℝ → ℝ := fun s => inner ℝ (gL (y + s • v)) v
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v |>.const_add y
    have hL := (hs.2.1 (y + s • v)).hasFDerivAt
    have hc : HasDerivAt (L ∘ fun t : ℝ => y + t • v) (inner ℝ (gL (y + s • v)) v) s := by
      simpa [real_inner_comm] using hL.comp_hasDerivAt s hline
    exact hc
  let h : ℝ → ℝ := fun s => (β / 2) * s ^ 2 * ‖v‖ ^ 2 - (g s - g 0 - s * g' 0)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (β * s * ‖v‖ ^ 2 - (g' s - g' 0)) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => (β / 2) * t ^ 2 * ‖v‖ ^ 2) (β * s * ‖v‖ ^ 2) s := by
      convert (((hasDerivAt_pow 2 s).const_mul (β / 2)).mul_const (‖v‖ ^ 2)) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => g t - g 0 - t * g' 0) (g' s - g' 0) s := by
      have h2a : HasDerivAt (fun t : ℝ => g t - g 0) (g' s) s := (hg s).sub_const (g 0)
      have h2b : HasDerivAt (fun t : ℝ => t * g' 0) (1 * g' 0) s := (hasDerivAt_id s).mul_const (g' 0)
      simpa [one_mul] using h2a.fun_sub h2b
    exact h1.fun_sub h2
  have hh_diff : Differentiable ℝ h := fun s => (hh_deriv s).differentiableAt
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hh_diff.continuous.continuousOn
    · exact hh_diff.differentiableOn
    · intro s hs'
      rw [(hh_deriv s).deriv]
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs')
      have hdiff : g' s - g' 0 ≤ β * s * ‖v‖ ^ 2 := by
        calc g' s - g' 0
            = inner ℝ (gL (y + s • v) - gL y) v := by
              simp [g', inner_sub_left]
          _ ≤ ‖gL (y + s • v) - gL y‖ * ‖v‖ := real_inner_le_norm _ _
          _ ≤ (β * ‖(y + s • v) - y‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (hs.2.2 _ _) (norm_nonneg _)
          _ = β * (|s| * ‖v‖) * ‖v‖ := by simp [norm_smul]
          _ = β * s * ‖v‖ ^ 2 := by rw [abs_of_nonneg hs0]; ring
      linarith
  have h10 : h 0 ≤ h 1 := hh_mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num)
  have h0 : h 0 = 0 := by simp [h]
  have h1 : h 1 = (β / 2) * ‖v‖ ^ 2 - (L x - L y - inner ℝ (gL y) v) := by
    simp [h, g, g', v]
  linarith

theorem prove_claim_9 : claim_9 := by
  intro d L gL β η w0 hs hnn hη0 hη1
  set w := gdGen gL η w0
  have hc : 0 < η * (1 - β * η / 2) := by
    apply mul_pos hη0
    have : β * η < 2 := by
      have := (lt_div_iff₀ hs.1).mp hη1
      linarith
    linarith
  have hstep : ∀ u : ℕ, η * (1 - β * η / 2) * ‖gL (w u)‖ ^ 2 ≤ L (w u) - L (w (u + 1)) := by
    intro u
    have hd := descent_lemma hs (w (u + 1)) (w u)
    have hdiff : w (u + 1) - w u = -(η • gL (w u)) := by
      simp [w, gdGen]
    rw [hdiff] at hd
    have h1 : inner ℝ (gL (w u)) (-(η • gL (w u))) = -η * ‖gL (w u)‖ ^ 2 := by
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have h2 : ‖-(η • gL (w u))‖ ^ 2 = η ^ 2 * ‖gL (w u)‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]; ring
    rw [h1, h2] at hd
    linarith
  have hsum_le : ∀ n : ℕ, ∑ u ∈ Finset.range n, ‖gL (w u)‖ ^ 2 ≤ L (w 0) / (η * (1 - β * η / 2)) := by
    intro n
    rw [le_div_iff₀ hc]
    calc (∑ u ∈ Finset.range n, ‖gL (w u)‖ ^ 2) * (η * (1 - β * η / 2))
        = ∑ u ∈ Finset.range n, η * (1 - β * η / 2) * ‖gL (w u)‖ ^ 2 := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ ∑ u ∈ Finset.range n, (L (w u) - L (w (u + 1))) :=
          Finset.sum_le_sum (fun u _ => hstep u)
      _ = L (w 0) - L (w n) := Finset.sum_range_sub' (fun u => L (w u)) n
      _ ≤ L (w 0) := by linarith [hnn (w n)]
  have hsumm : Summable (fun u : ℕ => ‖gL (w u)‖ ^ 2) :=
    summable_of_sum_range_le (fun u => sq_nonneg _) hsum_le
  exact ⟨hsumm, hsumm.tendsto_atTop_zero⟩

private lemma empLoss_hasGrad {N d : ℕ} (X : Fin N → Euc d) {ℓ : ℝ → ℝ} (hd : Differentiable ℝ ℓ)
    (w : Euc d) : HasGradientAt (empLoss X ℓ) (empGrad X ℓ w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ n : Fin N, HasFDerivAt (fun v : Euc d => ℓ (inner ℝ v (X n)))
      (deriv ℓ (inner ℝ w (X n)) • (innerSL ℝ (X n))) w := by
    intro n
    have hin : HasFDerivAt (fun v : Euc d => inner ℝ v (X n)) (innerSL ℝ (X n)) w := by
      have hcomm : (fun v : Euc d => inner ℝ v (X n)) = (fun v : Euc d => innerSL ℝ (X n) v) := by
        ext v; simp [real_inner_comm]
      rw [hcomm]
      exact (innerSL ℝ (X n)).hasFDerivAt
    exact (hd (inner ℝ w (X n))).hasDerivAt.comp_hasFDerivAt w hin
  have hsum : HasFDerivAt (fun v : Euc d => ∑ n : Fin N, ℓ (inner ℝ v (X n)))
      (∑ n : Fin N, deriv ℓ (inner ℝ w (X n)) • (innerSL ℝ (X n))) w :=
    HasFDerivAt.fun_sum (fun n _ => hterm n)
  have hdual : InnerProductSpace.toDual ℝ (Euc d) (empGrad X ℓ w) =
      ∑ n : Fin N, deriv ℓ (inner ℝ w (X n)) • (innerSL ℝ (X n)) := by
    apply ContinuousLinearMap.ext; intro v
    simp only [InnerProductSpace.toDual_apply_apply, empGrad, sum_inner, inner_smul_left,
      RCLike.conj_to_real, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [hdual]; exact hsum

private lemma sigmaMaxSq_bddAbove {N d : ℕ} (X : Fin N → Euc d) :
    BddAbove {r : ℝ | ∃ v : Euc d, ‖v‖ ≤ 1 ∧ r = ∑ n : Fin N, (inner ℝ v (X n)) ^ 2} := by
  refine ⟨∑ n : Fin N, ‖X n‖ ^ 2, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  apply Finset.sum_le_sum
  intro n _
  have h1 : |inner ℝ v (X n)| ≤ ‖X n‖ := by
    calc |inner ℝ v (X n)| ≤ ‖v‖ * ‖X n‖ := abs_real_inner_le_norm v (X n)
      _ ≤ 1 * ‖X n‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = ‖X n‖ := one_mul _
  nlinarith [sq_abs (inner ℝ v (X n)), abs_nonneg (inner ℝ v (X n)), norm_nonneg (X n)]

private lemma sum_inner_sq_le_sigmaMaxSq {N d : ℕ} (X : Fin N → Euc d) (v : Euc d) :
    ∑ n : Fin N, (inner ℝ v (X n)) ^ 2 ≤ sigmaMaxSq X * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := (‖v‖)⁻¹ • v
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]
    have hmem : ∑ n : Fin N, (inner ℝ u (X n)) ^ 2 ≤ sigmaMaxSq X :=
      le_csSup (sigmaMaxSq_bddAbove X) ⟨u, hu, rfl⟩
    have hscale : ∑ n : Fin N, (inner ℝ u (X n)) ^ 2 = (∑ n : Fin N, (inner ℝ v (X n)) ^ 2) / ‖v‖ ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      simp [u, inner_smul_left]
      field_simp
    rw [hscale, div_le_iff₀ (sq_pos_of_pos hnp)] at hmem
    exact hmem

private lemma sigmaMaxSq_pos {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X) :
    0 < sigmaMaxSq X := by
  obtain ⟨wstar, hw⟩ := hsep
  have h0 : 0 < inner ℝ wstar (X ⟨0, hN⟩) := hw ⟨0, hN⟩
  have hwn : wstar ≠ 0 := by
    intro h; simp [h] at h0
  have hle := sum_inner_sq_le_sigmaMaxSq X wstar
  have hsum_pos : 0 < ∑ n : Fin N, (inner ℝ wstar (X n)) ^ 2 := by
    apply Finset.sum_pos' (fun n _ => sq_nonneg _)
    exact ⟨⟨0, hN⟩, Finset.mem_univ _, sq_pos_of_pos h0⟩
  have hnp : 0 < ‖wstar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwn)
  nlinarith

private lemma empGrad_lipschitz {N d : ℕ} (X : Fin N → Euc d) {ℓ : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hlip : ∀ u v : ℝ, |deriv ℓ u - deriv ℓ v| ≤ β * |u - v|)
    (u v : Euc d) :
    ‖empGrad X ℓ u - empGrad X ℓ v‖ ≤ (β * sigmaMaxSq X) * ‖u - v‖ := by
  set g := empGrad X ℓ u - empGrad X ℓ v
  by_cases hg : g = 0
  · rw [hg, norm_zero]
    exact mul_nonneg (mul_nonneg (le_of_lt hβ) (by
      apply Real.sSup_nonneg
      rintro r ⟨z, _, rfl⟩
      exact Finset.sum_nonneg (fun n _ => sq_nonneg _))) (norm_nonneg _)
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hsq : ‖g‖ ^ 2 ≤ (β * sigmaMaxSq X) * ‖u - v‖ * ‖g‖ := by
    have h1 : ‖g‖ ^ 2 = ∑ n : Fin N, (deriv ℓ (inner ℝ u (X n)) - deriv ℓ (inner ℝ v (X n))) * inner ℝ g (X n) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [g, empGrad, ← Finset.sum_sub_distrib, ← sub_smul, inner_sum, inner_smul_right]
    rw [h1]
    have h2 : ∑ n : Fin N, (deriv ℓ (inner ℝ u (X n)) - deriv ℓ (inner ℝ v (X n))) * inner ℝ g (X n)
        ≤ ∑ n : Fin N, (β * |inner ℝ (u - v) (X n)|) * |inner ℝ g (X n)| := by
      apply Finset.sum_le_sum; intro n _
      calc (deriv ℓ (inner ℝ u (X n)) - deriv ℓ (inner ℝ v (X n))) * inner ℝ g (X n)
          ≤ |(deriv ℓ (inner ℝ u (X n)) - deriv ℓ (inner ℝ v (X n))) * inner ℝ g (X n)| := le_abs_self _
        _ = |deriv ℓ (inner ℝ u (X n)) - deriv ℓ (inner ℝ v (X n))| * |inner ℝ g (X n)| := abs_mul _ _
        _ ≤ (β * |inner ℝ u (X n) - inner ℝ v (X n)|) * |inner ℝ g (X n)| :=
            mul_le_mul_of_nonneg_right (hlip _ _) (abs_nonneg _)
        _ = (β * |inner ℝ (u - v) (X n)|) * |inner ℝ g (X n)| := by rw [← inner_sub_left]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun n : Fin N => |inner ℝ (u - v) (X n)|)
      (fun n : Fin N => |inner ℝ g (X n)|)
    have hcs' : ∑ n : Fin N, (β * |inner ℝ (u - v) (X n)|) * |inner ℝ g (X n)|
        ≤ β * (Real.sqrt (∑ n : Fin N, (inner ℝ (u - v) (X n)) ^ 2) *
               Real.sqrt (∑ n : Fin N, (inner ℝ g (X n)) ^ 2)) := by
      calc ∑ n : Fin N, (β * |inner ℝ (u - v) (X n)|) * |inner ℝ g (X n)|
          = β * ∑ n : Fin N, |inner ℝ (u - v) (X n)| * |inner ℝ g (X n)| := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
        _ ≤ β * (Real.sqrt (∑ n : Fin N, |inner ℝ (u - v) (X n)| ^ 2) *
                 Real.sqrt (∑ n : Fin N, |inner ℝ g (X n)| ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (le_of_lt hβ)
        _ = β * (Real.sqrt (∑ n : Fin N, (inner ℝ (u - v) (X n)) ^ 2) *
                 Real.sqrt (∑ n : Fin N, (inner ℝ g (X n)) ^ 2)) := by
            simp_rw [sq_abs]
    have hsig_nn : 0 ≤ sigmaMaxSq X := by
      by_contra hn; push Not at hn
      have := sum_inner_sq_le_sigmaMaxSq X g
      have : 0 ≤ ∑ n : Fin N, (inner ℝ g (X n)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      nlinarith [sq_pos_of_pos hgn]
    have hb1 : Real.sqrt (∑ n : Fin N, (inner ℝ (u - v) (X n)) ^ 2) ≤ Real.sqrt (sigmaMaxSq X) * ‖u - v‖ := by
      calc Real.sqrt (∑ n : Fin N, (inner ℝ (u - v) (X n)) ^ 2)
          ≤ Real.sqrt (sigmaMaxSq X * ‖u - v‖ ^ 2) := Real.sqrt_le_sqrt (sum_inner_sq_le_sigmaMaxSq X (u - v))
        _ = Real.sqrt (sigmaMaxSq X) * ‖u - v‖ := by
            rw [Real.sqrt_mul hsig_nn, Real.sqrt_sq (norm_nonneg _)]
    have hb2 : Real.sqrt (∑ n : Fin N, (inner ℝ g (X n)) ^ 2) ≤ Real.sqrt (sigmaMaxSq X) * ‖g‖ := by
      calc Real.sqrt (∑ n : Fin N, (inner ℝ g (X n)) ^ 2)
          ≤ Real.sqrt (sigmaMaxSq X * ‖g‖ ^ 2) := Real.sqrt_le_sqrt (sum_inner_sq_le_sigmaMaxSq X g)
        _ = Real.sqrt (sigmaMaxSq X) * ‖g‖ := by
            rw [Real.sqrt_mul hsig_nn, Real.sqrt_sq (norm_nonneg _)]
    calc ∑ n : Fin N, (deriv ℓ (inner ℝ u (X n)) - deriv ℓ (inner ℝ v (X n))) * inner ℝ g (X n)
        ≤ β * (Real.sqrt (∑ n : Fin N, (inner ℝ (u - v) (X n)) ^ 2) *
               Real.sqrt (∑ n : Fin N, (inner ℝ g (X n)) ^ 2)) := le_trans h2 hcs'
      _ ≤ β * ((Real.sqrt (sigmaMaxSq X) * ‖u - v‖) * (Real.sqrt (sigmaMaxSq X) * ‖g‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (Real.sqrt_nonneg _) (by positivity)) (le_of_lt hβ)
      _ = (β * (Real.sqrt (sigmaMaxSq X) * Real.sqrt (sigmaMaxSq X))) * ‖u - v‖ * ‖g‖ := by ring
      _ = (β * sigmaMaxSq X) * ‖u - v‖ * ‖g‖ := by rw [Real.mul_self_sqrt hsig_nn]
  nlinarith

private lemma empLoss_betaSmooth {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} {ℓ : ℝ → ℝ} {β : ℝ}
    (hsep : isLinSep X) (hloss : isValidLoss ℓ β) :
    isBetaSmooth (empLoss X ℓ) (empGrad X ℓ) (β * sigmaMaxSq X) := by
  refine ⟨mul_pos hloss.1 (sigmaMaxSq_pos hN hsep), ?_, ?_⟩
  · exact empLoss_hasGrad X hloss.2.1
  · exact empGrad_lipschitz X hloss.1 hloss.2.2.2.2.2.2.1

private lemma tendsto_atTop_of_deriv_tendsto_zero {ℓ : ℝ → ℝ} {β : ℝ} (hloss : isValidLoss ℓ β)
    {a : ℕ → ℝ} (ha : Tendsto (fun t => deriv ℓ (a t)) atTop (𝓝 0)) :
    Tendsto a atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨δ, hδ, U, hU⟩ := hloss.2.2.2.2.2.2.2
  have hcont : Continuous (deriv ℓ) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨β, le_of_lt hloss.1⟩) (fun u v => by
      change |deriv ℓ u - deriv ℓ v| ≤ β * |u - v|
      exact hloss.2.2.2.2.2.2.1 u v)).continuous
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, u ≤ M → deriv ℓ u ≤ -ε := by
    by_cases hUM : U ≤ M
    · obtain ⟨u0, hu0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hUM) hcont.continuousOn
      have hneg : deriv ℓ u0 < 0 := hloss.2.2.2.1 u0
      refine ⟨min δ (-deriv ℓ u0), lt_min hδ (by linarith), fun u hu => ?_⟩
      by_cases h : u ≤ U
      · linarith [hU u h, min_le_left δ (-deriv ℓ u0)]
      · have hmem : u ∈ Set.Icc U M := ⟨le_of_not_ge h, hu⟩
        have hle0 : deriv ℓ u ≤ deriv ℓ u0 := hmax hmem
        linarith [min_le_right δ (-deriv ℓ u0)]
    · refine ⟨δ, hδ, fun u hu => hU u (le_trans hu (le_of_not_ge hUM))⟩
  obtain ⟨ε, hεp, hεle⟩ := hε
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨T, hT⟩ := ha ε hεp
  refine ⟨T, fun t ht => ?_⟩
  by_contra hlt; push Not at hlt
  have h1 : deriv ℓ (a t) ≤ -ε := hεle (a t) (le_of_lt hlt)
  have h2 : |deriv ℓ (a t)| < ε := by simpa [Real.dist_eq] using hT t ht
  have := (abs_lt.mp h2).1
  linarith

theorem prove_claim_1 : claim_1 := by
  intro N d hN hd X ℓ β η w0 hsep hloss hη0 hη1
  have hsm := empLoss_betaSmooth hN hsep hloss
  have hnn : ∀ w : Euc d, 0 ≤ empLoss X ℓ w :=
    fun w => Finset.sum_nonneg (fun n _ => le_of_lt (hloss.2.2.1 _))
  have hgd := prove_claim_9 d (empLoss X ℓ) (empGrad X ℓ) (β * sigmaMaxSq X) η w0 hsm hnn hη0 hη1
  have hEq : gdGen (empGrad X ℓ) η w0 = gdIter X ℓ η w0 := by
    funext t; induction t with
    | zero => rfl
    | succ t ih => simp [gdGen, gdIter, ih]
  rw [hEq] at hgd
  set w := gdIter X ℓ η w0
  have hgrad_norm : Tendsto (fun t => ‖empGrad X ℓ (w t)‖) atTop (𝓝 0) := by
    have := hgd.2.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hgrad_zero : Tendsto (fun t => empGrad X ℓ (w t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_norm
  obtain ⟨wstar, hwstar⟩ := hsep
  have hdot_zero : Tendsto (fun t => inner ℝ wstar (empGrad X ℓ (w t))) atTop (𝓝 0) := by
    have hcomp := ((innerSL ℝ wstar).continuous.tendsto 0).comp hgrad_zero
    simpa [Function.comp_def] using hcomp
  have hmargin : ∀ n : Fin N, Tendsto (fun t => inner ℝ (w t) (X n)) atTop atTop := by
    intro n
    apply tendsto_atTop_of_deriv_tendsto_zero hloss
    have hneg_le : ∀ t : ℕ, 0 ≤ -(deriv ℓ (inner ℝ (w t) (X n)) * inner ℝ wstar (X n)) ∧
        -(deriv ℓ (inner ℝ (w t) (X n)) * inner ℝ wstar (X n)) ≤ -inner ℝ wstar (empGrad X ℓ (w t)) := by
      intro t
      constructor
      · have := mul_neg_of_neg_of_pos (hloss.2.2.2.1 (inner ℝ (w t) (X n))) (hwstar n)
        linarith
      · have hsum : -inner ℝ wstar (empGrad X ℓ (w t)) =
            ∑ m : Fin N, -(deriv ℓ (inner ℝ (w t) (X m)) * inner ℝ wstar (X m)) := by
          simp [empGrad, inner_sum, inner_smul_right, ← Finset.sum_neg_distrib]
        rw [hsum]
        refine Finset.single_le_sum (f := fun m : Fin N => -(deriv ℓ (inner ℝ (w t) (X m)) * inner ℝ wstar (X m)))
          (fun m _ => ?_) (Finset.mem_univ n)
        have hlt := mul_neg_of_neg_of_pos (hloss.2.2.2.1 (inner ℝ (w t) (X m))) (hwstar m)
        linarith
    have hprod_zero : Tendsto (fun t => -(deriv ℓ (inner ℝ (w t) (X n)) * inner ℝ wstar (X n))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hdot_zero.neg)
        (fun t => (hneg_le t).1) (fun t => (hneg_le t).2)
    have hws_ne : inner ℝ wstar (X n) ≠ 0 := ne_of_gt (hwstar n)
    have := (hprod_zero.neg).div_const (inner ℝ wstar (X n))
    simpa [mul_div_cancel_right₀ _ hws_ne] using this
  have hloss_zero : Tendsto (fun t => empLoss X ℓ (w t)) atTop (𝓝 0) := by
    have : (fun t => empLoss X ℓ (w t)) = (fun t => ∑ n : Fin N, ℓ (inner ℝ (w t) (X n))) := rfl
    rw [this]
    have hsum0 : (0 : ℝ) = ∑ _n : Fin N, (0 : ℝ) := by simp
    rw [hsum0]
    exact tendsto_sum_nhds (fun n _ => hloss.2.2.2.2.1.comp (hmargin n))
  have hnorm_inf : Tendsto (fun t => ‖w t‖) atTop atTop := by
    let n0 : Fin N := ⟨0, hN⟩
    have hx_pos : 0 < ‖X n0‖ := by
      have h0 : 0 < inner ℝ wstar (X n0) := hwstar n0
      exact norm_pos_iff.mpr (fun hx => by simp [hx] at h0)
    have hle : ∀ t : ℕ, inner ℝ (w t) (X n0) / ‖X n0‖ ≤ ‖w t‖ := by
      intro t
      rw [div_le_iff₀ hx_pos]
      exact real_inner_le_norm (w t) (X n0)
    exact tendsto_atTop_mono hle ((hmargin n0).atTop_div_const hx_pos)
  exact ⟨hloss_zero, hnorm_inf, hmargin⟩

theorem prove_claim_14 : claim_14 := by
  intro φ h z C1 hφ hh hz hC1 hhs hsum hrec
  refine ⟨(φ 1 ^ 2 + C1) * Real.exp C1, Real.exp C1,
    mul_pos (by nlinarith [sq_nonneg (φ 1)]) (Real.exp_pos _), Real.exp_pos _, ?_⟩
  have hstep : ∀ t : ℕ, 1 ≤ t → φ (t + 1) ^ 2 ≤ (z t + h t) + (1 + h t) * φ t ^ 2 := by
    intro t ht
    have h1 : φ t ≤ 1 + φ t ^ 2 := by nlinarith [sq_nonneg (φ t - 1)]
    have h2 : h t * φ t ≤ h t * (1 + φ t ^ 2) := mul_le_mul_of_nonneg_left h1 (hh t)
    linarith [hrec t ht]
  have hprod_le : ∀ s : Finset ℕ, (∀ u ∈ s, 1 ≤ u) →
      ∏ u ∈ s, (1 + h u) ≤ Real.exp C1 := by
    intro s hs
    calc ∏ u ∈ s, (1 + h u)
        ≤ ∏ u ∈ s, Real.exp (h u) :=
          finset_prod_le_prod_nn s (fun u _ => by linarith [hh u]) (fun u _ => by linarith [Real.add_one_le_exp (h u)])
      _ = Real.exp (∑ u ∈ s, h u) := (Real.exp_sum s h).symm
      _ ≤ Real.exp C1 := by
          apply Real.exp_le_exp.mpr
          have himg : ∑ u ∈ s, h u = ∑ k ∈ s.image (fun u => u - 1), h (k + 1) := by
            symm
            apply Finset.sum_nbij (fun k => k + 1)
            · intro k hk
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
              have := hs u hu
              simpa [Nat.sub_add_cancel this] using hu
            · intro a _ b _ hab; dsimp at hab; omega
            · intro u hu
              exact ⟨u - 1, Finset.mem_image_of_mem _ hu, Nat.sub_add_cancel (hs u hu)⟩
            · intro k _; rfl
          rw [himg]
          have hsh : Summable (fun k : ℕ => h (k + 1)) := hhs.comp_injective Nat.succ_injective
          exact le_trans (hsh.sum_le_tsum _ (fun k _ => hh (k + 1))) hsum
  have hsum_h_le : ∀ t : ℕ, ∑ u ∈ Finset.Icc 1 t, h u ≤ C1 := by
    intro t
    have himg : ∑ u ∈ Finset.Icc 1 t, h u = ∑ k ∈ Finset.range t, h (k + 1) := by
      apply Finset.sum_nbij (fun u => u - 1)
      · intro u hu; have hu' := Finset.mem_Icc.mp hu; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; dsimp at hab; omega
      · intro k hk; have hk' := Finset.mem_range.mp hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
      · intro u hu; have hu' := Finset.mem_Icc.mp hu; exact congrArg h (Nat.sub_add_cancel hu'.1).symm
    rw [himg]
    have hsh : Summable (fun k : ℕ => h (k + 1)) := hhs.comp_injective Nat.succ_injective
    exact le_trans (hsh.sum_le_tsum _ (fun k _ => hh (k + 1))) hsum
  have hind : ∀ t : ℕ, φ (t + 1) ^ 2 ≤
      (∏ u ∈ Finset.Icc 1 t, (1 + h u)) * φ 1 ^ 2 +
      ∑ u ∈ Finset.Icc 1 t, (∏ v ∈ Finset.Icc (u + 1) t, (1 + h v)) * (z u + h u) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := hstep (t + 1) (Nat.succ_pos t)
      have hIcc1 : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
      calc φ (t + 2) ^ 2
          ≤ (z (t + 1) + h (t + 1)) + (1 + h (t + 1)) * φ (t + 1) ^ 2 := hst
        _ ≤ (z (t + 1) + h (t + 1)) + (1 + h (t + 1)) *
            ((∏ u ∈ Finset.Icc 1 t, (1 + h u)) * φ 1 ^ 2 +
             ∑ u ∈ Finset.Icc 1 t, (∏ v ∈ Finset.Icc (u + 1) t, (1 + h v)) * (z u + h u)) := by
            gcongr; linarith [hh (t + 1)]
        _ = (∏ u ∈ Finset.Icc 1 (t + 1), (1 + h u)) * φ 1 ^ 2 +
            ∑ u ∈ Finset.Icc 1 (t + 1), (∏ v ∈ Finset.Icc (u + 1) (t + 1), (1 + h v)) * (z u + h u) := by
            rw [hIcc1, Finset.prod_insert hnot, Finset.sum_insert hnot]
            have hEmpty : Finset.Icc (t + 1 + 1) (t + 1) = ∅ := by ext x; simp
            rw [hEmpty, Finset.prod_empty, one_mul, mul_add, ← mul_assoc, Finset.mul_sum]
            have hsum_eq : ∑ u ∈ Finset.Icc 1 t, (1 + h (t + 1)) *
                  ((∏ v ∈ Finset.Icc (u + 1) t, (1 + h v)) * (z u + h u)) =
                ∑ u ∈ Finset.Icc 1 t, (∏ v ∈ Finset.Icc (u + 1) (t + 1), (1 + h v)) * (z u + h u) := by
              apply Finset.sum_congr rfl; intro u hu
              simp only [Finset.mem_Icc] at hu
              have hIu : Finset.Icc (u + 1) (t + 1) = insert (t + 1) (Finset.Icc (u + 1) t) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIu, Finset.prod_insert (by simp)]
              ring
            rw [hsum_eq]; ring
  intro t _
  calc φ (t + 1) ^ 2
      ≤ (∏ u ∈ Finset.Icc 1 t, (1 + h u)) * φ 1 ^ 2 +
        ∑ u ∈ Finset.Icc 1 t, (∏ v ∈ Finset.Icc (u + 1) t, (1 + h v)) * (z u + h u) := hind t
    _ ≤ Real.exp C1 * φ 1 ^ 2 + ∑ u ∈ Finset.Icc 1 t, Real.exp C1 * (z u + h u) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (hprod_le _ (fun u hu => (Finset.mem_Icc.mp hu).1)) (sq_nonneg _)
        · apply Finset.sum_le_sum; intro u hu
          exact mul_le_mul_of_nonneg_right
            (hprod_le _ (fun v hv => by have := (Finset.mem_Icc.mp hu).1; have := (Finset.mem_Icc.mp hv).1; omega))
            (add_nonneg (hz u) (hh u))
    _ = Real.exp C1 * (φ 1 ^ 2 + ∑ u ∈ Finset.Icc 1 t, h u) +
        Real.exp C1 * ∑ u ∈ Finset.Icc 1 t, z u := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ (φ 1 ^ 2 + C1) * Real.exp C1 + Real.exp C1 * ∑ u ∈ Finset.Icc 1 t, z u := by
        nlinarith [Real.exp_pos C1, hsum_h_le t]

private lemma iterLog_succ (k : ℕ) (t : ℝ) : iterLog (k + 1) t = Real.log (iterLog k t) := by
  simp [iterLog, Function.iterate_succ_apply']

private lemma iterLog_zero (t : ℝ) : iterLog 0 t = t := rfl

private lemma iterLog_add (a b : ℕ) (t : ℝ) : iterLog (a + b) t = iterLog a (iterLog b t) := by
  simp [iterLog, Function.iterate_add_apply]

private lemma exists_iterLog_ge (k : ℕ) (B : ℝ) : ∃ T : ℕ, ∀ t : ℝ, (T : ℝ) ≤ t → B ≤ iterLog k t := by
  induction k generalizing B with
  | zero =>
    obtain ⟨T, hT⟩ := exists_nat_ge B
    exact ⟨T, fun t ht => le_trans hT ht⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih (Real.exp B)
    refine ⟨T, fun t ht => ?_⟩
    rw [iterLog_succ]
    calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ ≤ Real.log (iterLog k t) := Real.log_le_log (Real.exp_pos B) (hT t ht)

private lemma exists_iterLog_all_ge_e (M : ℕ) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℝ, (T : ℝ) ≤ t → ∀ r ≤ M, Real.exp 1 ≤ iterLog r t := by
  induction M with
  | zero =>
    obtain ⟨T, hT⟩ := exists_nat_ge (max 2 (Real.exp 1))
    refine ⟨T, ?_, fun t ht r hr => ?_⟩
    · exact_mod_cast le_trans (le_max_left _ _) hT
    · have : r = 0 := Nat.le_zero.mp hr; subst this
      exact le_trans (le_max_right _ _) (le_trans hT ht)
  | succ M ih =>
    obtain ⟨T1, hT1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := exists_iterLog_ge (M + 1) (Real.exp 1)
    refine ⟨max T1 T2, le_trans hT1 (le_max_left _ _), fun t ht r hr => ?_⟩
    by_cases heq : r = M + 1
    · subst heq
      exact h2 t (le_trans (by exact_mod_cast le_max_right T1 T2) ht)
    · exact h1 t (le_trans (by exact_mod_cast le_max_left T1 T2) ht) r (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hr heq))

private lemma iterLog_mono_sub {k : ℕ} {t : ℝ} (h : ∀ r ≤ k, 1 ≤ iterLog r t) :
    ∀ r ≤ k, iterLog k t ≤ iterLog r t := by
  intro r hr
  induction k with
  | zero => have : r = 0 := Nat.le_zero.mp hr; subst this; exact le_rfl
  | succ k ih =>
    by_cases heq : r = k + 1
    · subst heq; exact le_rfl
    · have hrk : r ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hr heq)
      have h1 : iterLog (k + 1) t ≤ iterLog k t := by
        rw [iterLog_succ]
        have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (h k (Nat.le_succ k)))
        linarith
      exact le_trans h1 (ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ k))) hrk)

private lemma hasDerivAt_iterLog (k : ℕ) {t : ℝ} (h : ∀ r < k, 0 < iterLog r t) :
    HasDerivAt (iterLog k) (∏ r ∈ Finset.range k, (iterLog r t)⁻¹) t := by
  induction k with
  | zero =>
    change HasDerivAt (fun x : ℝ => x) 1 t
    exact hasDerivAt_id t
  | succ k ih =>
    have hk := ih (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self k)))
    have hpos : iterLog k t ≠ 0 := ne_of_gt (h k (Nat.lt_succ_self k))
    have hcomp := (Real.hasDerivAt_log hpos).comp t hk
    have hfn : (Real.log ∘ iterLog k) = iterLog (k + 1) := by
      ext x; simp [iterLog_succ]
    rw [hfn] at hcomp
    convert hcomp using 1
    rw [Finset.prod_range_succ, mul_comm]

private lemma log_rpow_le_const_mul_rpow {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ A ≤ C * x ^ ε := by
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨1, one_pos, fun x hx => ?_⟩
    simp [Real.one_le_rpow hx (le_of_lt hε)]
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  refine ⟨(A / ε) ^ A, Real.rpow_pos_of_pos (div_pos hAp hε) A, fun x hx => ?_⟩
  have hxp : 0 < x := lt_of_lt_of_le one_pos hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ (A / ε) * x ^ (ε / A) := by
    have h2 : Real.log (x ^ (ε / A)) ≤ x ^ (ε / A) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp _)
    rw [Real.log_rpow hxp] at h2
    have h3 : (ε / A) * Real.log x ≤ x ^ (ε / A) := by linarith
    have h4 : 0 < A / ε := div_pos hAp hε
    calc Real.log x = (A / ε) * ((ε / A) * Real.log x) := by field_simp
      _ ≤ (A / ε) * x ^ (ε / A) := mul_le_mul_of_nonneg_left h3 (le_of_lt h4)
  calc (Real.log x) ^ A
      ≤ ((A / ε) * x ^ (ε / A)) ^ A := Real.rpow_le_rpow hlog_nn h1 hA
    _ = (A / ε) ^ A * (x ^ (ε / A)) ^ A := Real.mul_rpow (le_of_lt (div_pos hAp hε)) (Real.rpow_nonneg (le_of_lt hxp) _)
    _ = (A / ε) ^ A * x ^ ε := by rw [← Real.rpow_mul (le_of_lt hxp)]; congr 2; field_simp

private lemma summable_iterLog_tail (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, Summable (fun k : ℕ =>
      (∏ r ∈ Finset.range m, (iterLog r ((k + T : ℕ) : ℝ))⁻¹) * (iterLog m ((k + T : ℕ) : ℝ)) ^ (-(1 + ε))) := by
  obtain ⟨T0, hT0, hall⟩ := exists_iterLog_all_ge_e m
  refine ⟨T0 + 1, ?_⟩
  let F : ℝ → ℝ := fun x => -(ε⁻¹) * (iterLog m x) ^ (-ε)
  let g : ℝ → ℝ := fun x => (∏ r ∈ Finset.range m, (iterLog r x)⁻¹) * (iterLog m x) ^ (-(1 + ε))
  have hF_deriv : ∀ x : ℝ, (T0 : ℝ) ≤ x → HasDerivAt F (g x) x := by
    intro x hx
    have hpos : ∀ r ≤ m, 0 < iterLog r x := fun r hr => lt_of_lt_of_le (Real.exp_pos 1) (hall x hx r hr)
    have hd1 := hasDerivAt_iterLog m (fun r hr => hpos r (le_of_lt hr))
    have hd2 := hd1.rpow_const (p := -ε) (Or.inl (ne_of_gt (hpos m le_rfl)))
    have hd3 := hd2.const_mul (-(ε⁻¹))
    convert hd3 using 1
    simp only [g]
    have hne : ε ≠ 0 := ne_of_gt hε
    have hexp : -ε - 1 = -(1 + ε) := by ring
    rw [hexp]; field_simp
  have hg_anti : ∀ x y : ℝ, (T0 : ℝ) ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hx hxy
    have hmono : ∀ r ≤ m, iterLog r x ≤ iterLog r y := by
      intro r hr; induction r with
      | zero => exact hxy
      | succ r ih =>
        rw [iterLog_succ, iterLog_succ]
        exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (hall x hx r (le_trans (Nat.le_succ r) hr)))
          (ih (le_trans (Nat.le_succ r) hr))
    have hpos_x : ∀ r ≤ m, 0 < iterLog r x := fun r hr => lt_of_lt_of_le (Real.exp_pos 1) (hall x hx r hr)
    apply mul_le_mul
    · exact finset_prod_le_prod_nn _
        (fun r hr => le_of_lt (inv_pos.mpr (lt_of_lt_of_le (hpos_x r (le_of_lt (Finset.mem_range.mp hr))) (hmono r (le_of_lt (Finset.mem_range.mp hr))))))
        (fun r hr => inv_anti₀ (hpos_x r (le_of_lt (Finset.mem_range.mp hr))) (hmono r (le_of_lt (Finset.mem_range.mp hr))))
    · exact Real.rpow_le_rpow_of_nonpos (hpos_x m le_rfl) (hmono m le_rfl) (by linarith)
    · exact Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (hpos_x m le_rfl) (hmono m le_rfl))) _
    · exact Finset.prod_nonneg (fun r hr => le_of_lt (inv_pos.mpr (hpos_x r (le_of_lt (Finset.mem_range.mp hr)))))
  have hg_nn : ∀ k : ℕ, 0 ≤ g ((k + (T0 + 1) : ℕ) : ℝ) := by
    intro k
    have hx : (T0 : ℝ) ≤ ((k + (T0 + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : T0 ≤ k + (T0 + 1))
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun r hr => le_of_lt (inv_pos.mpr (lt_of_lt_of_le (Real.exp_pos 1) (hall _ hx r (le_of_lt (Finset.mem_range.mp hr))))))
    · exact Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (Real.exp_pos 1) (hall _ hx m le_rfl))) _
  have hstep : ∀ k : ℕ, g ((k + (T0 + 1) : ℕ) : ℝ) ≤ F ((k + (T0 + 1) : ℕ) : ℝ) - F ((k + T0 : ℕ) : ℝ) := by
    intro k
    set a : ℝ := ((k + T0 : ℕ) : ℝ)
    set b : ℝ := ((k + (T0 + 1) : ℕ) : ℝ)
    have hba : b = a + 1 := by simp [a, b]; push_cast; ring
    have hab : a < b := by linarith
    have ha_ge : (T0 : ℝ) ≤ a := by
      show (T0 : ℝ) ≤ ((k + T0 : ℕ) : ℝ); exact_mod_cast (by omega : T0 ≤ k + T0)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hab
      (fun x hx => (hF_deriv x (le_trans ha_ge hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hF_deriv x (le_trans ha_ge (le_of_lt hx.1)))
    have hle := hg_anti c b (le_trans ha_ge (le_of_lt hc.1)) (le_of_lt hc.2)
    rw [hslope, hba] at hle
    simpa [hba] using hle
  have hbound : ∀ n : ℕ, ∑ k ∈ Finset.range n, g ((k + (T0 + 1) : ℕ) : ℝ) ≤ -F (T0 : ℝ) := by
    intro n
    calc ∑ k ∈ Finset.range n, g ((k + (T0 + 1) : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range n, (F ((k + 1 + T0 : ℕ) : ℝ) - F ((k + T0 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum; intro k _
          have := hstep k
          have hidx : k + (T0 + 1) = k + 1 + T0 := by omega
          simpa [hidx] using this
      _ = F ((n + T0 : ℕ) : ℝ) - F (T0 : ℝ) := by
          have := Finset.sum_range_sub (fun k : ℕ => F ((k + T0 : ℕ) : ℝ)) n
          simpa using this
      _ ≤ -F (T0 : ℝ) := by
          have hFn : F ((n + T0 : ℕ) : ℝ) ≤ 0 := by
            simp only [F]
            have hge : (T0 : ℝ) ≤ ((n + T0 : ℕ) : ℝ) := by exact_mod_cast (by omega : T0 ≤ n + T0)
            have hpos := lt_of_lt_of_le (Real.exp_pos 1) (hall _ hge m le_rfl)
            have := mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (Real.rpow_nonneg (le_of_lt hpos) (-ε))
            linarith
          linarith
  exact summable_of_sum_range_le hg_nn hbound

theorem prove_claim_15 : claim_15 := by
  intro M ν m0 hlt hgt
  set ε : ℝ := (ν m0 - 1) / 2
  have hε : 0 < ε := by simp [ε]; linarith
  set A : ℝ := ∑ r : Fin (M + 1), if m0 < r then |ν r| else 0
  have hA : 0 ≤ A := Finset.sum_nonneg (fun r _ => by split_ifs <;> positivity)
  obtain ⟨C, hCp, hlogC⟩ := log_rpow_le_const_mul_rpow hA hε
  obtain ⟨T1, hT1, hall⟩ := exists_iterLog_all_ge_e (M + 1)
  obtain ⟨T2, hsum2⟩ := summable_iterLog_tail m0.1 hε
  set T := max T1 T2
  refine ⟨T, ?_⟩
  have hsum_shift : Summable (fun k : ℕ =>
      C * ((∏ r ∈ Finset.range m0.1, (iterLog r ((k + T : ℕ) : ℝ))⁻¹) *
           (iterLog m0.1 ((k + T : ℕ) : ℝ)) ^ (-(1 + ε)))) := by
    have hcomp := hsum2.comp_injective (fun a b (h : a + (T - T2) = b + (T - T2)) => by omega)
    have hmul := hcomp.mul_left C
    refine hmul.congr (fun k => ?_)
    have heq : k + (T - T2) + T2 = k + T := by omega
    simp only [Function.comp_def, heq]
  apply Summable.of_nonneg_of_le _ _ hsum_shift
  · intro k
    have ht : (T1 : ℝ) ≤ ((k + T : ℕ) : ℝ) := by exact_mod_cast (by omega : T1 ≤ k + T)
    exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg
      (le_of_lt (lt_of_lt_of_le (Real.exp_pos 1) (hall _ ht r.1 (by omega)))) _)
  · intro k
    set t : ℝ := ((k + T : ℕ) : ℝ)
    have ht : (T1 : ℝ) ≤ t := by
      show (T1 : ℝ) ≤ ((k + T : ℕ) : ℝ); exact_mod_cast (by omega : T1 ≤ k + T)
    have hpos : ∀ r ≤ M + 1, Real.exp 1 ≤ iterLog r t := hall t ht
    have hge1 : ∀ r ≤ M + 1, 1 ≤ iterLog r t := fun r hr =>
      le_trans (Real.one_le_exp (by norm_num)) (hpos r hr)
    have hmono : ∀ a b : ℕ, a ≤ b → b ≤ M + 1 → iterLog b t ≤ iterLog a t := by
      intro a b hab hb
      have : ∀ r ≤ b, 1 ≤ iterLog r t := fun r hr => hge1 r (le_trans hr hb)
      exact iterLog_mono_sub this a hab
    have hsplit : ∏ r : Fin (M + 1), (iterLog r.1 t) ^ (-ν r) =
        (∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => r < m0), (iterLog r.1 t) ^ (-ν r)) *
        (iterLog m0.1 t) ^ (-ν m0) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r), (iterLog r.1 t) ^ (-ν r)) := by
      have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (M + 1) => r < m0)
        (fun r => (iterLog r.1 t) ^ (-ν r))).symm
      rw [h1, mul_assoc]
      congr 1
      have h2 := (Finset.prod_filter_mul_prod_filter_not
        (Finset.univ.filter (fun r : Fin (M + 1) => ¬ r < m0))
        (fun r : Fin (M + 1) => r = m0)
        (fun r => (iterLog r.1 t) ^ (-ν r))).symm
      rw [h2]
      congr 1
      · have hsing : (Finset.univ.filter (fun r : Fin (M + 1) => ¬ r < m0)).filter (fun r => r = m0) = {m0} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
        rw [hsing, Finset.prod_singleton]
      · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro ⟨h1, h2⟩; exact lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        · intro h; exact ⟨not_lt_of_gt h, ne_of_gt h⟩
    rw [hsplit]
    have hpart1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => r < m0), (iterLog r.1 t) ^ (-ν r) =
        ∏ r ∈ Finset.range m0.1, (iterLog r t)⁻¹ := by
      apply Finset.prod_nbij (fun r => r.1)
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        exact Finset.mem_range.mpr hr
      · intro a _ b _ hab; exact Fin.ext hab
      · intro j hj
        have hj' : j < m0.1 := Finset.mem_range.mp hj
        refine ⟨⟨j, Nat.lt_trans hj' m0.2⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hj'⟩
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hlt r hr, Real.rpow_neg_one]
    have hpart3 : ∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r), (iterLog r.1 t) ^ (-ν r) ≤
        (Real.log (iterLog m0.1 t)) ^ A := by
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r),
          (iterLog r.1 t) ^ (-ν r) ≤ (Real.log (iterLog m0.1 t)) ^ |ν r| := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hm1 : m0.1 + 1 ≤ r.1 := hr
        have hle_log : iterLog r.1 t ≤ iterLog (m0.1 + 1) t := hmono (m0.1 + 1) r.1 hm1 (by omega)
        have hge_1 : 1 ≤ iterLog r.1 t := hge1 r.1 (by omega)
        have hlog_eq : iterLog (m0.1 + 1) t = Real.log (iterLog m0.1 t) := iterLog_succ m0.1 t
        have hlog_ge1 : 1 ≤ Real.log (iterLog m0.1 t) := by rw [← hlog_eq]; exact hge1 (m0.1 + 1) (by omega)
        calc (iterLog r.1 t) ^ (-ν r)
            ≤ (iterLog r.1 t) ^ |ν r| := Real.rpow_le_rpow_of_exponent_le hge_1 (neg_le_abs _)
          _ ≤ (Real.log (iterLog m0.1 t)) ^ |ν r| :=
              Real.rpow_le_rpow (by linarith) (by rwa [← hlog_eq]) (abs_nonneg _)
      calc ∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r), (iterLog r.1 t) ^ (-ν r)
          ≤ ∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r), (Real.log (iterLog m0.1 t)) ^ |ν r| :=
            finset_prod_le_prod_nn _
              (fun r _ => Real.rpow_nonneg (by linarith [hge1 r.1 (by omega)]) _)
              hterm
        _ = (Real.log (iterLog m0.1 t)) ^ (∑ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r), |ν r|) := by
            rw [← Real.rpow_sum_of_pos]
            exact lt_of_lt_of_le (Real.exp_pos 1) (by rw [← iterLog_succ]; exact hpos (m0.1 + 1) (by omega))
        _ = (Real.log (iterLog m0.1 t)) ^ A := by
            congr 1; simp [A, Finset.sum_filter]
    have hlogb := hlogC (iterLog m0.1 t) (hge1 m0.1 (by omega))
    have hcomb : (iterLog m0.1 t) ^ (-ν m0) * (Real.log (iterLog m0.1 t)) ^ A ≤
        C * (iterLog m0.1 t) ^ (-(1 + ε)) := by
      have hp0 : 0 < iterLog m0.1 t := lt_of_lt_of_le one_pos (hge1 m0.1 (by omega))
      calc (iterLog m0.1 t) ^ (-ν m0) * (Real.log (iterLog m0.1 t)) ^ A
          ≤ (iterLog m0.1 t) ^ (-ν m0) * (C * (iterLog m0.1 t) ^ ε) :=
            mul_le_mul_of_nonneg_left hlogb (Real.rpow_nonneg (le_of_lt hp0) _)
        _ = C * ((iterLog m0.1 t) ^ (-ν m0) * (iterLog m0.1 t) ^ ε) := by ring
        _ = C * (iterLog m0.1 t) ^ (-ν m0 + ε) := by rw [← Real.rpow_add hp0]
        _ = C * (iterLog m0.1 t) ^ (-(1 + ε)) := by congr 2; simp [ε]; ring
    rw [hpart1, mul_assoc]
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.range m0.1, (iterLog r t)⁻¹ :=
      Finset.prod_nonneg (fun r hr => inv_nonneg.mpr (by linarith [hge1 r (by have := Finset.mem_range.mp hr; omega)]))
    calc (∏ r ∈ Finset.range m0.1, (iterLog r t)⁻¹) *
         ((iterLog m0.1 t) ^ (-ν m0) * ∏ r ∈ Finset.univ.filter (fun r : Fin (M + 1) => m0 < r), (iterLog r.1 t) ^ (-ν r))
        ≤ (∏ r ∈ Finset.range m0.1, (iterLog r t)⁻¹) *
          ((iterLog m0.1 t) ^ (-ν m0) * (Real.log (iterLog m0.1 t)) ^ A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpart3 (Real.rpow_nonneg (by linarith [hge1 m0.1 (by omega)]) _)) hprod_nn
      _ ≤ (∏ r ∈ Finset.range m0.1, (iterLog r t)⁻¹) * (C * (iterLog m0.1 t) ^ (-(1 + ε))) :=
          mul_le_mul_of_nonneg_left hcomb hprod_nn
      _ = C * ((∏ r ∈ Finset.range m0.1, (iterLog r t)⁻¹) * (iterLog m0.1 t) ^ (-(1 + ε))) := by ring

/-- Helper: existence and uniqueness of the hard-margin SVM vector on a linearly separable subset. -/
private lemma exists_maxMarginSub {N d : ℕ} {X : Fin N → Euc d} {S : Finset (Fin N)}
    (hsep : ∃ wstar : Euc d, ∀ n ∈ S, 0 < inner ℝ wstar (X n)) :
    ∃ wHat : Euc d, isMaxMarginSub X S wHat := by
  by_cases hS : S = ∅
  · subst hS
    exact ⟨0, fun _ h => by simp at h, fun w _ => by simp⟩
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  obtain ⟨wstar, hwstar⟩ := hsep
  set δ := S.inf' hSne (fun n => inner ℝ wstar (X n))
  have hδ : 0 < δ := (Finset.lt_inf'_iff hSne).mpr hwstar
  set w0 := δ⁻¹ • wstar
  have hw0 : ∀ n ∈ S, 1 ≤ inner ℝ w0 (X n) := by
    intro n hn
    simp only [w0, inner_smul_left, RCLike.conj_to_real]
    rw [inv_mul_eq_div, le_div_iff₀ hδ, one_mul]
    exact Finset.inf'_le _ hn
  let K : Set (Euc d) := {w : Euc d | (∀ n ∈ S, 1 ≤ inner ℝ w (X n)) ∧ ‖w‖ ≤ ‖w0‖}
  have hKne : K.Nonempty := ⟨w0, hw0, le_rfl⟩
  have hKclosed : IsClosed K := by
    change IsClosed ({w : Euc d | ∀ n ∈ S, 1 ≤ inner ℝ w (X n)} ∩ {w : Euc d | ‖w‖ ≤ ‖w0‖})
    refine IsClosed.inter ?_ (isClosed_le (continuous_norm : Continuous (fun w : Euc d => ‖w‖)) continuous_const)
    have : {w : Euc d | ∀ n ∈ S, 1 ≤ inner ℝ w (X n)} = ⋂ n ∈ S, {w : Euc d | 1 ≤ inner ℝ w (X n)} := by
      ext w; simp
    rw [this]
    refine isClosed_biInter (fun n _ => ?_)
    have hcont : Continuous (fun w : Euc d => inner ℝ w (X n)) :=
      (innerSL ℝ (X n)).continuous.congr (fun w => real_inner_comm w (X n))
    exact isClosed_le continuous_const hcont
  have hKcompact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc d) ‖w0‖) hKclosed
      (fun w hw => by change w ∈ Metric.closedBall (0 : Euc d) ‖w0‖; rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2)
  obtain ⟨wHat, hwK, hmin⟩ := hKcompact.exists_isMinOn hKne ((continuous_norm : Continuous (fun w : Euc d => ‖w‖)).pow 2).continuousOn
  refine ⟨wHat, hwK.1, fun w hw => ?_⟩
  by_cases hle : ‖w‖ ≤ ‖w0‖
  · exact hmin ⟨hw, hle⟩
  · push Not at hle
    have h0le : ‖wHat‖ ^ 2 ≤ ‖w0‖ ^ 2 := hmin ⟨hw0, le_rfl⟩
    nlinarith [norm_nonneg w, norm_nonneg w0, norm_nonneg wHat]

/-- Helper: KKT conditions for hard-margin SVM via finite-dimensional Farkas / separating hyperplane. -/
private lemma maxMarginSub_kkt {N d : ℕ} {X : Fin N → Euc d} {S : Finset (Fin N)} {wHat : Euc d}
    (hm : isMaxMarginSub X S wHat) :
    let Seq := S.filter (fun n => inner ℝ wHat (X n) = 1)
    ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ Seq → α k = 0) ∧ wHat = ∑ k : Fin N, α k • X k := by
  intro Seq
  let C : Set (Euc d) := {v : Euc d | ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ Seq → α k = 0) ∧ v = ∑ k : Fin N, α k • X k}
  have hC_conv : Convex ℝ C := by
    rintro v1 ⟨α1, h1, hs1, rfl⟩ v2 ⟨α2, h2, hs2, rfl⟩ a b ha hb _
    refine ⟨fun k => a * α1 k + b * α2 k,
      fun k => add_nonneg (mul_nonneg ha (h1 k)) (mul_nonneg hb (h2 k)),
      fun k hk => by simp [hs1 k hk, hs2 k hk], ?_⟩
    simp [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
  have h0C : (0 : Euc d) ∈ C := ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
  have hC_closed : IsClosed C := by
    -- Closedness of finitely generated cone via linear independence reduction (Carathéodory)
    -- Prove by checking membership in finite union of simplicial cones
    let F := {T : Finset (Fin N) // T ⊆ Seq ∧ LinearIndependent ℝ (fun k : T => X k.1)}
    let coneT : F → Set (Euc d) := fun T =>
      {v : Euc d | ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ T.1 → α k = 0) ∧ v = ∑ k : Fin N, α k • X k}
    have hEq : C = ⋃ T : F, coneT T := by
      ext v; constructor
      · rintro ⟨α, hα, hsup, rfl⟩
        -- Reduce support to a linearly independent subset while preserving nonnegativity
        have hred : ∀ n : ℕ, ∀ (T : Finset (Fin N)), T.card = n → T ⊆ Seq →
            (∃ β : Fin N → ℝ, (∀ k, 0 ≤ β k) ∧ (∀ k, k ∉ T → β k = 0) ∧
              ∑ k : Fin N, α k • X k = ∑ k : Fin N, β k • X k) →
            (∑ k : Fin N, α k • X k) ∈ ⋃ T' : F, coneT T' := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro T hcard hTsub ⟨β, hβ, hβsup, heq⟩
            by_cases hli : LinearIndependent ℝ (fun k : T => X k.1)
            · exact Set.mem_iUnion.mpr ⟨⟨T, hTsub, hli⟩, β, hβ, hβsup, heq⟩
            · rw [Fintype.linearIndependent_iff] at hli
              push Not at hli
              obtain ⟨c, hcsum, i0, hci0⟩ := hli
              -- Flip sign so at least one coefficient is positive on active support (or use β=0 if empty)
              by_cases hzero : ∃ i : T, β i.1 = 0
              · obtain ⟨i, hi0⟩ := hzero
                have hT' : (T.erase i.1).card < n := by
                  rw [← hcard]; exact Finset.card_erase_lt_of_mem i.2
                exact ih _ hT' (T.erase i.1) rfl (le_trans (Finset.erase_subset _ _) hTsub)
                  ⟨β, hβ, fun k hk => by
                    by_cases hke : k = i.1
                    · subst hke; exact hi0
                    · exact hβsup k (fun hm => hk (Finset.mem_erase.mpr ⟨hke, hm⟩)), heq⟩
              · push Not at hzero
                have hβpos : ∀ i : T, 0 < β i.1 := fun i => lt_of_le_of_ne (hβ i.1) (Ne.symm (hzero i))
                obtain ⟨c', hc'sum, i1, hc'pos⟩ : ∃ c' : T → ℝ, (∑ i : T, c' i • X i.1 = 0) ∧ ∃ i : T, 0 < c' i := by
                  by_cases hpos : 0 < c i0
                  · exact ⟨c, hcsum, i0, hpos⟩
                  · refine ⟨fun i => -c i, ?_, i0, ?_⟩
                    · simp only [neg_smul, Finset.sum_neg_distrib, hcsum, neg_zero]
                    · linarith [lt_of_le_of_ne (le_of_not_gt hpos) hci0]
                let P : Finset T := Finset.univ.filter (fun i : T => 0 < c' i)
                have hPne : P.Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'pos⟩⟩
                obtain ⟨imin, hminP, hminle⟩ := P.exists_min_image (fun i : T => β i.1 / c' i) hPne
                have hcmin : 0 < c' imin := (Finset.mem_filter.mp hminP).2
                set t := β imin.1 / c' imin
                have ht : 0 < t := div_pos (hβpos imin) hcmin
                let β' : Fin N → ℝ := fun k =>
                  if hk : k ∈ T then β k - t * c' ⟨k, hk⟩ else 0
                have hβ'_nn : ∀ k, 0 ≤ β' k := by
                  intro k; simp only [β']; split_ifs with hk
                  · by_cases hp : 0 < c' ⟨k, hk⟩
                    · have := hminle ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
                      have := (le_div_iff₀ hp).mp this
                      linarith
                    · push Not at hp; nlinarith [hβ k]
                  · exact le_rfl
                have hβ'_zero : β' imin.1 = 0 := by
                  simp [β', imin.2, t, div_mul_cancel₀ _ (ne_of_gt hcmin)]
                have hβ'_eq : ∑ k : Fin N, α k • X k = ∑ k : Fin N, β' k • X k := by
                  rw [heq]
                  have hsub : ∑ k : Fin N, β' k • X k =
                      ∑ k : Fin N, β k • X k - t • ∑ i : T, c' i • X i.1 := by
                    have h1' : ∑ k : Fin N, β' k • X k =
                        (∑ i : T, β i.1 • X i.1) - t • (∑ i : T, c' i • X i.1) := by
                      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                      rw [← Finset.sum_subset (Finset.subset_univ T) (fun k _ hk => by simp [β', hk])]
                      symm
                      rw [← Finset.sum_coe_sort T (fun k => β' k • X k)]
                      apply Finset.sum_congr rfl; intro i _
                      simp [β', i.2, sub_smul, smul_smul]
                    rw [h1']
                    congr 1
                    rw [← Finset.sum_subset (Finset.subset_univ T) (fun k _ hk => by simp [hβsup k hk])]
                    exact Finset.sum_coe_sort T (fun k => β k • X k)
                  rw [hsub, hc'sum, smul_zero, sub_zero]
                have hT' : (T.erase imin.1).card < n := by
                  rw [← hcard]; exact Finset.card_erase_lt_of_mem imin.2
                exact ih _ hT' (T.erase imin.1) rfl (le_trans (Finset.erase_subset _ _) hTsub)
                  ⟨β', hβ'_nn, fun k hk => by
                    by_cases hke : k = imin.1
                    · subst hke; exact hβ'_zero
                    · by_cases hkT : k ∈ T
                      · exfalso; exact hk (Finset.mem_erase.mpr ⟨hke, hkT⟩)
                      · simp [β', hkT], hβ'_eq⟩
        exact hred Seq.card Seq rfl (Finset.Subset.refl _) ⟨α, hα, hsup, rfl⟩
      · rintro ⟨_, ⟨T, rfl⟩, ⟨α, hα, hsup, rfl⟩⟩
        exact ⟨α, hα, fun k hk => hsup k (fun hm => hk (T.2.1 hm)), rfl⟩
    rw [hEq]
    apply isClosed_iUnion_of_finite
    intro T
    let L : (T.1 → ℝ) →ₗ[ℝ] Euc d :=
      { toFun := fun c => ∑ i : T.1, c i • X i.1
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
    have hLinj : Function.Injective L := by
      intro a b hab
      have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hli := Fintype.linearIndependent_iff.mp T.2.2 (a - b) hsub
      ext i; exact sub_eq_zero.mp (hli i)
    let Lclm := L.toContinuousLinearMap
    have hClosedEmb : IsClosedEmbedding Lclm :=
      Lclm.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hLinj)
    have hpos_closed : IsClosed {c : T.1 → ℝ | ∀ i : T.1, 0 ≤ c i} := by
      have : {c : T.1 → ℝ | ∀ i : T.1, 0 ≤ c i} = ⋂ i : T.1, {c : T.1 → ℝ | 0 ≤ c i} := by ext c; simp
      rw [this]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hcone_eq : coneT T = Lclm '' {c : T.1 → ℝ | ∀ i : T.1, 0 ≤ c i} := by
      ext v; constructor
      · rintro ⟨α, hα, hsup, rfl⟩
        refine ⟨fun i => α i.1, fun i => hα i.1, ?_⟩
        change ∑ i : T.1, α i.1 • X i.1 = ∑ k : Fin N, α k • X k
        rw [← Finset.sum_subset (Finset.subset_univ T.1) (fun k _ hk => by simp [hsup k hk])]
        exact Finset.sum_coe_sort T.1 (fun k => α k • X k)
      · rintro ⟨c, hc, rfl⟩
        refine ⟨fun k => if hk : k ∈ T.1 then c ⟨k, hk⟩ else 0,
          fun k => by dsimp only; split_ifs with hk; exact hc ⟨k, hk⟩; exact le_rfl,
          fun k hk => by simp [hk], ?_⟩
        change ∑ i : T.1, c i • X i.1 = _
        rw [← Finset.sum_subset (Finset.subset_univ T.1) (fun k _ hk => by simp [hk])]
        rw [← Finset.sum_coe_sort T.1]
        apply Finset.sum_congr rfl; intro i _; simp [i.2]
    rw [hcone_eq]
    exact hClosedEmb.isClosedMap _ hpos_closed
  by_contra hnot
  obtain ⟨f, u, hfu, hfC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hnot
  let dvec : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm f
  have hdvec : ∀ v : Euc d, inner ℝ dvec v = f v := fun v => by
    simp [dvec, InnerProductSpace.toDual_symm_apply]
  have hdw_lt : inner ℝ dvec wHat < u := by rw [hdvec]; exact hfu
  have hd_ge : ∀ k ∈ Seq, 0 ≤ inner ℝ dvec (X k) := by
    intro k hk
    by_contra hneg; push Not at hneg
    have hmem : ∀ t : ℝ, 0 ≤ t → t • X k ∈ C := fun t ht =>
      ⟨fun j => if j = k then t else 0,
       fun j => by dsimp only; split_ifs <;> linarith,
       fun j hj => by simp [show j ≠ k from fun h => hj (h ▸ hk)],
       by simp⟩
    set t := (|u| + 1) / (-inner ℝ dvec (X k))
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have h1 := hfC (t • X k) (hmem t ht)
    rw [← hdvec, inner_smul_right] at h1
    have hne : inner ℝ dvec (X k) ≠ 0 := ne_of_lt hneg
    have h2 : t * inner ℝ dvec (X k) = -(|u| + 1) := by
      simp only [t]; field_simp [hne]
    linarith [neg_abs_le u]
  -- Perturb wHat -> wHat + ε • dvec? Wait: we want to DECREASE ‖wHat‖^2, so move toward -dvec!
  -- Wait: hfu says f wHat < u < f v for all v in C! So f(-dvec) = -‖dvec‖^2 < 0; moving along -dvec decreases norm?
  -- Check: inner dvec wHat < u < 0? Wait! For C a cone, f v > u and 0 ∈ C gives u < 0, and f(t v) > u for all t ≥ 0 gives f v ≥ 0!
  -- So f(wHat) < u < 0! Thus inner dvec wHat < 0 AND inner dvec (X k) ≥ 0 for all k ∈ Seq!
  have hu_neg : u < 0 := by
    have := hfC 0 h0C; simp at this; exact this
  have hdw_neg : inner ℝ dvec wHat < 0 := lt_trans hdw_lt hu_neg
  -- Wait: fix mistake in h0_lt / hd_ge direction!
  -- hfu : f wHat < u, hfC : ∀ v ∈ C, u < f v. So u < f(0) = 0, and f(t X_k) > u for all t ≥ 0 => f(X_k) ≥ 0!
  have hd_ge' : ∀ k ∈ Seq, 0 ≤ inner ℝ dvec (X k) := hd_ge
  -- So moving w_ε = wHat + ε • dvec has:
  -- 1) inner (w_ε) (X k) = 1 + ε * inner dvec (X k) ≥ 1 for k ∈ Seq!
  -- 2) inner (w_ε) (X k) > 1 for k ∈ S \ Seq if ε > 0 is small!
  -- 3) ‖w_ε‖^2 = ‖wHat‖^2 + 2ε inner dvec wHat + ε^2 ‖dvec‖^2 < ‖wHat‖^2 since inner dvec wHat < 0!!
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ (∀ k ∈ S, k ∉ Seq → 1 ≤ inner ℝ wHat (X k) + ε * inner ℝ dvec (X k)) ∧
      2 * ε * inner ℝ dvec wHat + ε ^ 2 * ‖dvec‖ ^ 2 < 0 := by
    have hd_pos : 0 < ‖dvec‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun hz => by simp [hz] at hdw_neg))
    set ε1 := (-inner ℝ dvec wHat) / ‖dvec‖ ^ 2
    have hε1 : 0 < ε1 := div_pos (by linarith) hd_pos
    let T := S.filter (fun k => k ∉ Seq)
    by_cases hT : T.Nonempty
    · have hgap : ∀ k ∈ T, 0 < inner ℝ wHat (X k) - 1 := by
        intro k hk
        have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
        have hkn : k ∉ Seq := (Finset.mem_filter.mp hk).2
        have h1 : 1 ≤ inner ℝ wHat (X k) := hm.1 k hkS
        have h2 : inner ℝ wHat (X k) ≠ 1 := fun heq => hkn (Finset.mem_filter.mpr ⟨hkS, heq⟩)
        exact sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm h2))
      let bound : Fin N → ℝ := fun k => (inner ℝ wHat (X k) - 1) / (|inner ℝ dvec (X k)| + 1)
      set ε2 := T.inf' hT bound
      have hε2 : 0 < ε2 := (Finset.lt_inf'_iff hT).mpr (fun k hk => div_pos (hgap k hk) (by positivity))
      set ε := min ε1 ε2
      have hε : 0 < ε := lt_min hε1 hε2
      refine ⟨ε, hε, ?_, ?_⟩
      · intro k hkS hkn
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hkS, hkn⟩
        have hle : ε ≤ bound k := le_trans (min_le_right _ _) (Finset.inf'_le _ hkT)
        have hmul := (le_div_iff₀ (show (0 : ℝ) < |inner ℝ dvec (X k)| + 1 by positivity)).mp hle
        have : -(|inner ℝ dvec (X k)| + 1) ≤ inner ℝ dvec (X k) := by linarith [neg_abs_le (inner ℝ dvec (X k))]
        nlinarith
      · have hle : ε ≤ ε1 := min_le_left _ _
        have : ε * ‖dvec‖ ^ 2 ≤ -inner ℝ dvec wHat := (le_div_iff₀ hd_pos).mp hle
        nlinarith
    · refine ⟨ε1, hε1, ?_, ?_⟩
      · intro k hkS hkn; exact absurd ⟨k, Finset.mem_filter.mpr ⟨hkS, hkn⟩⟩ hT
      · have : ε1 * ‖dvec‖ ^ 2 = -inner ℝ dvec wHat := div_mul_cancel₀ _ (ne_of_gt hd_pos)
        nlinarith
  obtain ⟨ε, hε, hfeas_rest, hdec⟩ := hε_ex
  have hfeas : ∀ k ∈ S, 1 ≤ inner ℝ (wHat + ε • dvec) (X k) := by
    intro k hkS
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    by_cases hk : k ∈ Seq
    · have heq : inner ℝ wHat (X k) = 1 := (Finset.mem_filter.mp hk).2
      rw [heq]; nlinarith [hd_ge' k hk]
    · exact hfeas_rest k hkS hk
  have hnorm_lt : ‖wHat + ε • dvec‖ ^ 2 < ‖wHat‖ ^ 2 := by
    have : ‖wHat + ε • dvec‖ ^ 2 = ‖wHat‖ ^ 2 + 2 * ε * inner ℝ dvec wHat + ε ^ 2 * ‖dvec‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε, inner_smul_right, real_inner_comm]
      ring
    linarith
  linarith [hm.2 (wHat + ε • dvec) hfeas]

theorem prove_claim_16 : claim_16 := by
  intro N d hN hd X β hsep hβ
  have hproj_top : ∀ v : Euc d, projVec (stageSub X 0) v = v := by
    intro v
    change ((⊤ : Submodule ℝ (Euc d)).orthogonalProjectionOnto v : Euc d) = v
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := ⊤) ⟨v, trivial⟩)
  have hsep0 : ∃ wstar : Euc d, ∀ n ∈ stageSbar X 0, 0 < inner ℝ wstar (projVec (stageSub X 0) (X n)) := by
    obtain ⟨wstar, hw⟩ := hsep
    refine ⟨wstar, fun n _ => ?_⟩
    rw [hproj_top]; exact hw n
  have hEx1 : ∃ w : Euc d, isMaxMarginSub (fun n => projVec (stageSub X 0) (X n)) (stageSbar X 0) w :=
    exists_maxMarginSub hsep0
  have hW1_eq : stageW X 1 = Classical.choose hEx1 := by
    simp only [stageW, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, stageW_step, dite_eq_left hEx1]
  have hW1_mm : isMaxMarginSub X Finset.univ (stageW X 1) := by
    have h := Classical.choose_spec hEx1
    rw [← hW1_eq] at h
    have hfn : (fun n => projVec (stageSub X 0) (X n)) = X := funext (fun n => hproj_top (X n))
    rw [hfn] at h
    simpa [stageSbar, stageState] using h
  set S1 := stageS X 1
  have hS1_eq : S1 = (Finset.univ.filter (fun n : Fin N => inner ℝ (stageW X 1) (X n) = 1)).filter
      (fun n => ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧
        (∀ k, k ∉ Finset.univ.filter (fun j : Fin N => inner ℝ (stageW X 1) (X j) = 1) → α k = 0) ∧
        0 < α n ∧ stageW X 1 = ∑ k : Fin N, α k • X k) := by
    have hfn : (fun n => projVec (stageSub X 0) (X n)) = X := funext (fun n => hproj_top (X n))
    simp only [S1, stageS, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, stageS_step,
      show stageW_step X (stageSub X 0) (stageSbar X 0) = stageW X 1 by simp [stageW]]
    simp only [hproj_top, show stageSbar X 0 = Finset.univ from rfl]
  -- Existence of strictly positive α* on S1 summing to wHat1
  have hα_pos_ex : ∃ α : Fin N → ℝ, (∀ n ∈ S1, 0 < α n) ∧ (∀ n, n ∉ S1 → α n = 0) ∧
      stageW X 1 = ∑ n ∈ S1, α n • X n := by
    by_cases hS1e : S1 = ∅
    · exfalso
      obtain ⟨α0, hα0_nn, hα0_sup, hα0_eq⟩ := maxMarginSub_kkt hW1_mm
      have hpos_ex : ∃ n : Fin N, 0 < α0 n := by
        by_contra hall; push Not at hall
        have hzero : ∀ n, α0 n = 0 := fun n => le_antisymm (hall n) (hα0_nn n)
        have hw0 : stageW X 1 = 0 := by simp [hα0_eq, hzero]
        have := hW1_mm.1 ⟨0, hN⟩ (Finset.mem_univ _)
        simp [hw0] at this; linarith
      obtain ⟨n, hn⟩ := hpos_ex
      have hnSeq : n ∈ Finset.univ.filter (fun j : Fin N => inner ℝ (stageW X 1) (X j) = 1) := by
        by_contra hnot; exact absurd (hα0_sup n hnot) (ne_of_gt hn)
      have hnS1 : n ∈ S1 := by
        rw [hS1_eq]; exact Finset.mem_filter.mpr ⟨hnSeq, ⟨α0, hα0_nn, hα0_sup, hn, hα0_eq⟩⟩
      simp [hS1e] at hnS1
    have hS1ne : S1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS1e
    have hch : ∀ n ∈ S1, ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧
        (∀ k, k ∉ Finset.univ.filter (fun j : Fin N => inner ℝ (stageW X 1) (X j) = 1) → α k = 0) ∧
        0 < α n ∧ stageW X 1 = ∑ k : Fin N, α k • X k := by
      intro n hn; rw [hS1_eq] at hn; exact (Finset.mem_filter.mp hn).2
    let αfam : Fin N → Fin N → ℝ := fun n => if h : n ∈ S1 then Classical.choose (hch n h) else 0
    have hfam : ∀ n ∈ S1, (∀ k, 0 ≤ αfam n k) ∧
        (∀ k, k ∉ Finset.univ.filter (fun j : Fin N => inner ℝ (stageW X 1) (X j) = 1) → αfam n k = 0) ∧
        0 < αfam n n ∧ stageW X 1 = ∑ k : Fin N, αfam n k • X k := by
      intro n hn; simp only [αfam, dite_eq_left hn]; exact Classical.choose_spec (hch n hn)
    let α : Fin N → ℝ := fun k => (S1.card : ℝ)⁻¹ * ∑ n ∈ S1, αfam n k
    have hcpos : (0 : ℝ) < S1.card := Nat.cast_pos.mpr hS1ne.card_pos
    have hα_zero : ∀ k, k ∉ S1 → α k = 0 := by
      intro k hk
      simp only [α]
      suffices h : ∀ n ∈ S1, αfam n k = 0 by simp [Finset.sum_eq_zero h]
      intro n hn
      by_contra hne
      have hpos : 0 < αfam n k := lt_of_le_of_ne ((hfam n hn).1 k) (Ne.symm hne)
      have hkSeq : k ∈ Finset.univ.filter (fun j : Fin N => inner ℝ (stageW X 1) (X j) = 1) := by
        by_contra hnot; exact hne ((hfam n hn).2.1 k hnot)
      exact hk (by rw [hS1_eq]; exact Finset.mem_filter.mpr ⟨hkSeq, ⟨αfam n, (hfam n hn).1, (hfam n hn).2.1, hpos, (hfam n hn).2.2.2⟩⟩)
    refine ⟨α, ?_, hα_zero, ?_⟩
    · intro k hk
      simp only [α]
      apply mul_pos (inv_pos.mpr hcpos)
      exact Finset.sum_pos' (fun n hn => (hfam n hn).1 k) ⟨k, hk, (hfam k hk).2.2.1⟩
    · calc stageW X 1
          = (S1.card : ℝ)⁻¹ • ∑ _n ∈ S1, stageW X 1 := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hcpos), one_smul]
        _ = (S1.card : ℝ)⁻¹ • ∑ n ∈ S1, ∑ k : Fin N, αfam n k • X k := by
            congr 1; exact Finset.sum_congr rfl (fun n hn => (hfam n hn).2.2.2)
        _ = ∑ k : Fin N, α k • X k := by
            rw [Finset.sum_comm, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.sum_smul, smul_smul]
        _ = ∑ k ∈ S1, α k • X k :=
            (Finset.sum_subset (Finset.subset_univ S1) (fun k _ hk => by simp [hα_zero k hk])).symm
  obtain ⟨α, hα_pos, _, hα_eq⟩ := hα_pos_ex
  have hS1ne : S1.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw0 : stageW X 1 = 0 := by simp [hα_eq, hemp]
    have := hW1_mm.1 ⟨0, hN⟩ (Finset.mem_univ _)
    simp [hw0] at this; linarith
  let V : Submodule ℝ (Euc d) := Submodule.span ℝ ((fun n => X n) '' (S1 : Set (Fin N)))
  have hV_mem_iff : ∀ w : Euc d, w ∈ V ↔ (∀ z : Euc d, (∀ n ∈ S1, inner ℝ z (X n) = 0) → inner ℝ w z = 0) := by
    intro w; constructor
    · intro hw z hz
      have hz_orth : z ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [inner_add_left, ha, hb])
          (fun c a _ ha => by simp [inner_smul_left, ha]) hu
        rintro _ ⟨n, hn, rfl⟩
        rw [real_inner_comm]; exact hz n hn
      exact (Submodule.mem_orthogonal V z).mp hz_orth w hw
    · intro h
      have hperp : w ∈ Vᗮᗮ := by
        rw [Submodule.mem_orthogonal]
        intro z hz
        rw [real_inner_comm]
        exact h z (fun n hn => by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal V z).mp hz (X n) (Submodule.subset_span ⟨n, hn, rfl⟩))
      rwa [Submodule.orthogonal_orthogonal] at hperp
  -- Strictly convex coercive potential F(w) = ∑_{n ∈ S1} (β_n exp(-x_n^T w) + α_n x_n^T w)
  let F : Euc d → ℝ := fun w => ∑ n ∈ S1, (β n * Real.exp (-inner ℝ (X n) w) + α n * inner ℝ (X n) w)
  let gF : Euc d → Euc d := fun w => ∑ n ∈ S1, (-(β n * Real.exp (-inner ℝ (X n) w)) + α n) • X n
  have hF_grad : ∀ w : Euc d, HasGradientAt F (gF w) w := by
    intro w
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ n ∈ S1, HasFDerivAt (fun v : Euc d => β n * Real.exp (-inner ℝ (X n) v) + α n * inner ℝ (X n) v)
        ((-(β n * Real.exp (-inner ℝ (X n) w)) + α n) • innerSL ℝ (X n)) w := by
      intro n _
      have hin : HasFDerivAt (fun v : Euc d => inner ℝ (X n) v) (innerSL ℝ (X n)) w :=
        (innerSL ℝ (X n)).hasFDerivAt
      have he : HasFDerivAt (fun v : Euc d => β n * Real.exp (-inner ℝ (X n) v))
          ((-(β n * Real.exp (-inner ℝ (X n) w))) • innerSL ℝ (X n)) w := by
        have h1 : HasFDerivAt (fun v : Euc d => β n * Real.exp (-inner ℝ (X n) v))
            (β n • (Real.exp (-inner ℝ (X n) w) • -(innerSL ℝ (X n)))) w := by
          have hneg : HasFDerivAt (fun v : Euc d => -inner ℝ (X n) v) (-(innerSL ℝ (X n))) w := hin.neg
          have hexp : HasFDerivAt (Real.exp ∘ fun v : Euc d => -inner ℝ (X n) v)
              (Real.exp (-inner ℝ (X n) w) • -(innerSL ℝ (X n))) w :=
            (Real.hasDerivAt_exp (-inner ℝ (X n) w)).comp_hasFDerivAt w hneg
          have hexp' : HasFDerivAt (fun v : Euc d => Real.exp (-inner ℝ (X n) v)) (Real.exp (-inner ℝ (X n) w) • -(innerSL ℝ (X n))) w := hexp
          exact hexp'.const_mul (β n)
        have hclm : β n • (Real.exp (-inner ℝ (X n) w) • -(innerSL ℝ (X n))) =
            (-(β n * Real.exp (-inner ℝ (X n) w))) • innerSL ℝ (X n) := by
          apply ContinuousLinearMap.ext; intro v
          simp only [smul_apply, neg_apply, smul_eq_mul]; ring
        rwa [hclm] at h1
      have hl := hin.const_mul (α n)
      have hclm2 : (-(β n * Real.exp (-inner ℝ (X n) w))) • innerSL ℝ (X n) + α n • innerSL ℝ (X n) =
          (-(β n * Real.exp (-inner ℝ (X n) w)) + α n) • innerSL ℝ (X n) :=
        (add_smul _ _ _).symm
      rw [← hclm2]
      exact he.add hl
    have hsum : HasFDerivAt F (∑ n ∈ S1, (-(β n * Real.exp (-inner ℝ (X n) w)) + α n) • innerSL ℝ (X n)) w :=
      HasFDerivAt.fun_sum hterm
    have hdual : InnerProductSpace.toDual ℝ (Euc d) (gF w) =
        ∑ n ∈ S1, (-(β n * Real.exp (-inner ℝ (X n) w)) + α n) • innerSL ℝ (X n) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [InnerProductSpace.toDual_apply_apply, gF, sum_inner, inner_smul_left,
        RCLike.conj_to_real, sum_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
    rw [hdual]; exact hsum
  have h1d_min : ∀ n ∈ S1, ∀ u : ℝ, β n * Real.exp (-u) + α n * u ≥ α n * (1 + Real.log (β n / α n)) := by
    intro n hn u
    have hβp := hβ n hn
    have hαp := hα_pos n hn
    set u0 := Real.log (β n / α n)
    have h1 : β n * Real.exp (-u0) = α n := by
      simp only [u0, Real.exp_neg, Real.exp_log (div_pos hβp hαp)]
      field_simp [ne_of_gt hαp, ne_of_gt hβp]
    have h2 : 1 + (u0 - u) ≤ Real.exp (u0 - u) := by linarith [Real.add_one_le_exp (u0 - u)]
    have h3 : Real.exp (-u) = Real.exp (-u0) * Real.exp (u0 - u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3, ← mul_assoc, h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt hαp)]
  -- Norm equivalence on V: ∃ c > 0, ∀ w ∈ V, c * ‖w‖ ≤ ∑_{n ∈ S1} |inner (X n) w|
  have hnorm_V : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ V, c * ‖w‖ ≤ ∑ n ∈ S1, |inner ℝ (X n) w| := by
    by_cases hV0 : V = ⊥
    · refine ⟨1, one_pos, fun w hw => ?_⟩
      rw [hV0, Submodule.mem_bot] at hw; simp [hw]
    let S_unit : Set (Euc d) := {w : Euc d | w ∈ V ∧ ‖w‖ = 1}
    have hSne : S_unit.Nonempty := by
      obtain ⟨w, hwV, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
      have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      exact ⟨(‖w‖)⁻¹ • w, V.smul_mem _ hwV, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]⟩
    have hSclosed : IsClosed S_unit :=
      (Submodule.isClosed_of_finiteDimensional V).inter (isClosed_eq continuous_norm continuous_const)
    have hScomp : IsCompact S_unit :=
      IsCompact.of_isClosed_subset (isCompact_sphere 0 1) hSclosed (fun w hw => by simpa [Metric.mem_sphere] using hw.2)
    have hcont : Continuous (fun w : Euc d => ∑ n ∈ S1, |inner ℝ (X n) w|) :=
      continuous_sum_finset S1 (fun n _ => continuous_abs.comp (innerSL ℝ (X n)).continuous)
    obtain ⟨wmin, hwmS, hmin⟩ := hScomp.exists_isMinOn hSne hcont.continuousOn
    have hc_pos : 0 < ∑ n ∈ S1, |inner ℝ (X n) wmin| := by
      by_contra hnp; push Not at hnp
      have hz : ∀ n ∈ S1, inner ℝ (X n) wmin = 0 := fun n hn => by
        have := Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ S1) => abs_nonneg (inner ℝ (X k) wmin))
        exact abs_eq_zero.mp (this.mp (le_antisymm hnp (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) n hn)
      have hw0 : inner ℝ wmin wmin = 0 := (hV_mem_iff wmin).mp hwmS.1 wmin (fun n hn => by rw [real_inner_comm]; exact hz n hn)
      have : ‖wmin‖ = 0 := norm_eq_zero.mpr (inner_self_eq_zero.mp hw0)
      linarith [hwmS.2]
    refine ⟨∑ n ∈ S1, |inner ℝ (X n) wmin|, hc_pos, fun w hwV => ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hmem : (‖w‖)⁻¹ • w ∈ S_unit := ⟨V.smul_mem _ hwV, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]⟩
    have hle := hmin hmem
    have hsc : ∑ n ∈ S1, |inner ℝ (X n) ((‖w‖)⁻¹ • w)| = (∑ n ∈ S1, |inner ℝ (X n) w|) / ‖w‖ := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro n _
      rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hnp), inv_mul_eq_div]
    change ∑ n ∈ S1, |inner ℝ (X n) wmin| ≤ ∑ n ∈ S1, |inner ℝ (X n) ((‖w‖)⁻¹ • w)| at hle
    rw [hsc] at hle
    exact (le_div_iff₀ hnp).mp hle
  obtain ⟨cV, hcV, hVle⟩ := hnorm_V
  -- Coercivity of F on V
  set B0 : ℝ := ∑ n ∈ S1, α n * (1 + Real.log (β n / α n))
  set αmin : ℝ := S1.inf' hS1ne α
  set βmin : ℝ := S1.inf' hS1ne β
  have hαmin : 0 < αmin := (Finset.lt_inf'_iff hS1ne).mpr hα_pos
  have hβmin : 0 < βmin := (Finset.lt_inf'_iff hS1ne).mpr hβ
  have hcoerc' : ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ V, R < ‖w‖ → F 0 < F w := by
    have h1d_big : ∀ n ∈ S1, ∃ U : ℝ, 0 < U ∧ ∀ u : ℝ, U < |u| →
        F 0 - (B0 - α n * (1 + Real.log (β n / α n))) < β n * Real.exp (-u) + α n * u := by
      intro n hn
      set K := F 0 - (B0 - α n * (1 + Real.log (β n / α n))) + 1
      have hαp := hα_pos n hn
      have hβp := hβ n hn
      have hpos_lim : Tendsto (fun u : ℝ => α n * u) atTop atTop :=
        Tendsto.const_mul_atTop hαp tendsto_id
      have hneg_lim : Tendsto (fun s : ℝ => β n * Real.exp s - α n * s) atTop atTop := by
        have h1 : Tendsto (fun s : ℝ => s * (β n * (Real.exp s / s) - α n)) atTop atTop := by
          have hexp := Real.tendsto_exp_div_pow_atTop 1
          have h2 : Tendsto (fun s : ℝ => β n * (Real.exp s / s) - α n) atTop atTop :=
            (Tendsto.const_mul_atTop hβp (by simpa using hexp)).atTop_add tendsto_const_nhds
          exact tendsto_id.atTop_mul_atTop₀ h2
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hne : s ≠ 0 := ne_of_gt hs
        field_simp
      obtain ⟨U1, hU1⟩ := (Filter.tendsto_atTop_atTop.mp hpos_lim) K
      obtain ⟨U2, hU2⟩ := (Filter.tendsto_atTop_atTop.mp hneg_lim) K
      refine ⟨max (max U1 U2) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u hu => ?_⟩
      by_cases hus : 0 ≤ u
      · rw [abs_of_nonneg hus] at hu
        have h1 := hU1 u (le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu))
        have h2 : 0 < β n * Real.exp (-u) := mul_pos hβp (Real.exp_pos _)
        linarith
      · push Not at hus
        rw [abs_of_neg hus] at hu
        have h1 := hU2 (-u) (le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu))
        have : β n * Real.exp (-u) - α n * (-u) = β n * Real.exp (-u) + α n * u := by ring
        linarith
    let Ufun : Fin N → ℝ := fun n => if h : n ∈ S1 then Classical.choose (h1d_big n h) else 0
    set Umax := S1.sup' hS1ne Ufun
    have hUmax_pos : 0 < Umax := by
      obtain ⟨n0, hn0⟩ := hS1ne
      exact lt_of_lt_of_le (Classical.choose_spec (h1d_big n0 hn0)).1
        (by simpa [Ufun, dite_eq_left hn0] using Finset.le_sup' (f := Ufun) hn0)
    refine ⟨(S1.card : ℝ) * Umax / cV, div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hUmax_pos)) (le_of_lt hcV), fun w hwV hR => ?_⟩
    have hsum_gt : (S1.card : ℝ) * Umax < ∑ n ∈ S1, |inner ℝ (X n) w| := by
      have := (div_lt_iff₀ hcV).mp hR
      linarith [hVle w hwV]
    have hex_n : ∃ n ∈ S1, Umax < |inner ℝ (X n) w| := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum hall
      simp only [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    obtain ⟨n0, hn0, hgtU⟩ := hex_n
    have hbig := (Classical.choose_spec (h1d_big n0 hn0)).2 (inner ℝ (X n0) w)
      (lt_of_le_of_lt (by simpa [Ufun, dite_eq_left hn0] using Finset.le_sup' (f := Ufun) hn0) hgtU)
    have hrest : ∑ n ∈ S1.erase n0, α n * (1 + Real.log (β n / α n)) ≤
        ∑ n ∈ S1.erase n0, (β n * Real.exp (-inner ℝ (X n) w) + α n * inner ℝ (X n) w) :=
      Finset.sum_le_sum (fun n hn => h1d_min n (Finset.mem_of_mem_erase hn) _)
    have hsplitF := (Finset.add_sum_erase S1 (fun n => β n * Real.exp (-inner ℝ (X n) w) + α n * inner ℝ (X n) w) hn0).symm
    have hsplitB := (Finset.add_sum_erase S1 (fun n => α n * (1 + Real.log (β n / α n))) hn0).symm
    simp only [F, B0] at hbig ⊢
    linarith
  obtain ⟨R, hRnn, hRbound⟩ := hcoerc'
  let K : Set (Euc d) := {w : Euc d | w ∈ V ∧ ‖w‖ ≤ R}
  have hKne : K.Nonempty := ⟨0, V.zero_mem, by rw [norm_zero]; exact hRnn⟩
  have hKcomp : IsCompact K := IsCompact.of_isClosed_subset (isCompact_closedBall 0 R)
    ((Submodule.isClosed_of_finiteDimensional V).inter (isClosed_le continuous_norm continuous_const))
    (fun w hw => by change w ∈ Metric.closedBall 0 R; rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2)
  have hFcont' : Continuous F :=
    continuous_sum_finset S1 (fun n _ =>
      (continuous_const.mul (Real.continuous_exp.comp (innerSL ℝ (X n)).continuous.neg)).add
      (continuous_const.mul (innerSL ℝ (X n)).continuous))
  obtain ⟨wT, hwK, hmin⟩ := hKcomp.exists_isMinOn hKne hFcont'.continuousOn
  have hglobal : ∀ w ∈ V, F wT ≤ F w := by
    intro w hwV
    by_cases hle : ‖w‖ ≤ R
    · exact hmin ⟨hwV, hle⟩
    · push Not at hle
      exact le_trans (hmin ⟨V.zero_mem, by rw [norm_zero]; exact hRnn⟩) (le_of_lt (hRbound w hwV hle))
  -- First-order optimality: gF wT = 0
  have hgF_mem : gF wT ∈ V :=
    V.sum_mem (fun n hn => V.smul_mem _ (Submodule.subset_span ⟨n, hn, rfl⟩))
  have hgF_zero : gF wT = 0 := by
    have hdir : ∀ v ∈ V, inner ℝ (gF wT) v = 0 := by
      intro v hvV
      have hg : HasDerivAt (fun s : ℝ => F (wT + s • v)) (inner ℝ (gF wT) v) 0 := by
        have hsum : HasDerivAt (fun s : ℝ => ∑ n ∈ S1, (β n * Real.exp (-inner ℝ (X n) (wT + s • v)) + α n * inner ℝ (X n) (wT + s • v)))
            (∑ n ∈ S1, (β n * (Real.exp (-inner ℝ (X n) (wT + (0 : ℝ) • v)) * (-inner ℝ (X n) v)) + α n * inner ℝ (X n) v)) 0 :=
          HasDerivAt.fun_sum (fun n _ => by
            have hin : HasDerivAt (fun s : ℝ => inner ℝ (X n) (wT + s • v)) (inner ℝ (X n) v) 0 := by
              have he : (fun s : ℝ => inner ℝ (X n) (wT + s • v)) = fun s => inner ℝ (X n) wT + s * inner ℝ (X n) v := by
                funext s; rw [inner_add_right, inner_smul_right]
              rw [he]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ (X n) v)).const_add (inner ℝ (X n) wT)
            exact (((Real.hasDerivAt_exp _).comp (0 : ℝ) hin.neg).const_mul (β n)).fun_add (hin.const_mul (α n)))
        refine hsum.congr_deriv ?_
        simp only [zero_smul, add_zero, gF, sum_inner, inner_smul_left, RCLike.conj_to_real]
        exact Finset.sum_congr rfl (fun n _ => by ring)
      have hloc : IsLocalMin (fun s : ℝ => F (wT + s • v)) 0 := by
        apply Filter.Eventually.of_forall; intro s
        change F (wT + (0 : ℝ) • v) ≤ F (wT + s • v)
        rw [zero_smul, add_zero]
        exact hglobal (wT + s • v) (V.add_mem hwK.1 (V.smul_mem s hvV))
      exact hloc.hasDerivAt_eq_zero hg
    exact inner_self_eq_zero.mp (hdir (gF wT) hgF_mem)
  have hsol : ∑ n ∈ S1, (β n * Real.exp (-inner ℝ (X n) wT)) • X n = stageW X 1 := by
    have h1 : gF wT = stageW X 1 - ∑ n ∈ S1, (β n * Real.exp (-inner ℝ (X n) wT)) • X n := by
      simp only [gF, add_smul, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib, ← hα_eq]
      abel
    rw [hgF_zero] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  refine ⟨wT, ⟨hsol, (hV_mem_iff wT).mp hwK.1⟩, ?_⟩
  -- Uniqueness by strict convexity of F on V
  intro w' ⟨hsol', horth'⟩
  have hw'_V : w' ∈ V := (hV_mem_iff w').mpr horth'
  have hgF' : gF w' = 0 := by
    simp only [gF, add_smul, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib, ← hα_eq, hsol']
    abel
  by_contra hne
  have hdiff_ne : w' - wT ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_V : w' - wT ∈ V := V.sub_mem hw'_V hwK.1
  have hpos_inner : 0 < inner ℝ (gF w' - gF wT) (w' - wT) := by
    have hsum : inner ℝ (gF w' - gF wT) (w' - wT) =
        ∑ n ∈ S1, β n * (Real.exp (-inner ℝ (X n) wT) - Real.exp (-inner ℝ (X n) w')) *
          (inner ℝ (X n) w' - inner ℝ (X n) wT) := by
      simp only [gF, ← Finset.sum_sub_distrib, ← sub_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
      apply Finset.sum_congr rfl; intro n _
      have hsub : inner ℝ (w' - wT) (X n) = inner ℝ (X n) w' - inner ℝ (X n) wT := by
        rw [inner_sub_left, real_inner_comm w' (X n), real_inner_comm wT (X n)]
      have hcomm : inner ℝ (X n) (w' - wT) = inner ℝ (w' - wT) (X n) := real_inner_comm _ _
      rw [hcomm, hsub]; ring
    rw [hsum]
    have hnn : ∀ n ∈ S1, 0 ≤ β n * (Real.exp (-inner ℝ (X n) wT) - Real.exp (-inner ℝ (X n) w')) *
        (inner ℝ (X n) w' - inner ℝ (X n) wT) := by
      intro n hn
      set a := inner ℝ (X n) wT; set b := inner ℝ (X n) w'
      have h1 : 0 ≤ (Real.exp (-a) - Real.exp (-b)) * (b - a) := by
        rcases le_total a b with hab | hba
        · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (sub_nonneg.mpr hab)
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))) (sub_nonpos.mpr hba)
      nlinarith [hβ n hn]
    have hex : ∃ n ∈ S1, inner ℝ (X n) w' - inner ℝ (X n) wT ≠ 0 := by
      by_contra hall; push Not at hall
      have := (hV_mem_iff (w' - wT)).mp hdiff_V (w' - wT) (fun n hn => by
        rw [real_inner_comm, inner_sub_right]; exact hall n hn)
      exact hdiff_ne (inner_self_eq_zero.mp this)
    obtain ⟨n0, hn0, hne0⟩ := hex
    apply Finset.sum_pos' hnn
    refine ⟨n0, hn0, ?_⟩
    set a := inner ℝ (X n0) wT; set b := inner ℝ (X n0) w'
    have h1 : 0 < (Real.exp (-a) - Real.exp (-b)) * (b - a) := by
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))) (by linarith)
      · exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by linarith)
    exact mul_pos (hβ n0 hn0) h1 |> fun h => by rwa [← mul_assoc] at h
  rw [hgF', hgF_zero, sub_self, inner_zero_left] at hpos_inner
  linarith

-- =========================================================================
-- Part 2 Proofs: Lemma 18 (claim_17), Lemma 19 (claim_18),
-- Refutation of Corollary 8 (refute_claim_7)
-- =========================================================================

private lemma projVec_mem {d : ℕ} (V : Submodule ℝ (Euc d)) (v : Euc d) :
    projVec V v ∈ V := (V.orthogonalProjectionOnto v).2

private lemma projVec_self {d : ℕ} (V : Submodule ℝ (Euc d)) {v : Euc d} (hv : v ∈ V) :
    projVec V v = v :=
  congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩)

private lemma projVec_eq_zero_iff {d : ℕ} (V : Submodule ℝ (Euc d)) {v : Euc d} :
    projVec V v = 0 ↔ v ∈ Vᗮ := by
  change (V.orthogonalProjectionOnto v : Euc d) = 0 ↔ v ∈ Vᗮ
  rw [Submodule.coe_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff]

private lemma projVec_sub_mem_orth {d : ℕ} (V : Submodule ℝ (Euc d)) (v : Euc d) :
    v - projVec V v ∈ Vᗮ := by
  simpa [projVec] using Submodule.sub_orthogonalProjectionOnto_mem_orthogonal (K := V) v

private lemma projVec_inner_eq_left {d : ℕ} (V : Submodule ℝ (Euc d)) (u v : Euc d) :
    inner ℝ (projVec V u) v = inner ℝ u (projVec V v) := by
  have h1 : inner ℝ (projVec V u) (v - projVec V v) = 0 :=
    (Submodule.mem_orthogonal V _).mp (projVec_sub_mem_orth V v) _ (projVec_mem V u)
  have h2 : inner ℝ (projVec V v) (u - projVec V u) = 0 :=
    (Submodule.mem_orthogonal V _).mp (projVec_sub_mem_orth V u) _ (projVec_mem V v)
  have h1' : inner ℝ (projVec V u) v - inner ℝ (projVec V u) (projVec V v) = 0 := by
    rwa [inner_sub_right] at h1
  have h2' : inner ℝ u (projVec V v) - inner ℝ (projVec V u) (projVec V v) = 0 := by
    rw [inner_sub_right] at h2
    rwa [real_inner_comm u (projVec V v), real_inner_comm (projVec V u) (projVec V v)] at h2
  linarith

private lemma projVec_nested_eq {d : ℕ} {U V : Submodule ℝ (Euc d)} (hUV : U ≤ V) (v : Euc d) :
    projVec U (projVec V v) = projVec U v := by
  have hsub : v - projVec V v ∈ Uᗮ := Submodule.orthogonal_le hUV (projVec_sub_mem_orth V v)
  have h0 : projVec U (v - projVec V v) = 0 := (projVec_eq_zero_iff U).mpr hsub
  have hlin : projVec U (v - projVec V v) = projVec U v - projVec U (projVec V v) := by
    simp [projVec, map_sub]
  rw [hlin, sub_eq_zero] at h0
  exact h0.symm

private lemma projVec_eq_self_of_orth_eq_zero {d : ℕ} (V : Submodule ℝ (Euc d)) {v : Euc d}
    (h : v - projVec V v = 0) : v ∈ V := by
  have hv : v = projVec V v := sub_eq_zero.mp h
  rw [hv]; exact projVec_mem V v

private lemma stageSub_antitone {N d : ℕ} (X : Fin N → Euc d) {i j : ℕ} (hij : i ≤ j) :
    stageSub X j ≤ stageSub X i := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : stageSub X (m + 1) ≤ stageSub X m := inf_le_left
    exact le_trans hstep ih

private lemma stagePbar_mem_of_le {N d : ℕ} (X : Fin N → Euc d) {k : ℕ} (n : Fin N) (hn : n ∈ stageS X k) :
    stagePbar X k (X n) = 0 := by
  cases k with
  | zero => simp [stageS] at hn
  | succ m =>
    have hmem_span : stagePbar X m (X n) ∈
        Submodule.span ℝ ((fun j => projVec (stageSub X m) (X j)) '' (stageS X (m + 1) : Set (Fin N))) :=
      Submodule.subset_span ⟨n, hn, rfl⟩
    have h1 : projVec (stageSub X (m + 1)) (stagePbar X m (X n)) = 0 := by
      rw [projVec_eq_zero_iff]
      apply Submodule.orthogonal_le (inf_le_right : stageSub X (m + 1) ≤ _)
      exact Submodule.le_orthogonal_orthogonal _ hmem_span
    rw [← h1]
    exact (projVec_nested_eq (stageSub_antitone X (Nat.le_succ m)) (X n)).symm

private lemma stagePbar_eq_zero_of_lt {N d : ℕ} (X : Fin N → Euc d) {k j : ℕ} (hkj : k ≤ j)
    {n : Fin N} (hn : n ∈ stageS X k) : stagePbar X j (X n) = 0 := by
  have h1 := projVec_nested_eq (stageSub_antitone X hkj) (X n)
  change stagePbar X j (stagePbar X k (X n)) = stagePbar X j (X n) at h1
  rw [stagePbar_mem_of_le X n hn] at h1
  simpa [stagePbar, projVec] using h1.symm

private lemma stageP_add_stagePbar {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) (v : Euc d) :
    stageP X m v + stagePbar X m v = v := by
  simp only [stageP, stagePbar]; abel

private lemma stage_constraint_iff {N d : ℕ} (X : Fin N → Euc d) {k : ℕ} (hk : 1 ≤ k) (v : Euc d) :
    (stageP X (k - 1) v = 0 ∧ stagePbar X k v = 0) ↔
    v ∈ stageSub X (k - 1) ⊓ (stageSub X k)ᗮ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨projVec_eq_self_of_orth_eq_zero _ h1, (projVec_eq_zero_iff _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [stageP, projVec_self _ h1], (projVec_eq_zero_iff _).mpr h2⟩

private lemma stage_Vk_eq_span {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) :
    stageSub X m ⊓ (stageSub X (m + 1))ᗮ =
    Submodule.span ℝ ((fun j => stagePbar X m (X j)) '' (stageS X (m + 1) : Set (Fin N))) := by
  set U := stageSub X m
  set T := Submodule.span ℝ ((fun j => stagePbar X m (X j)) '' (stageS X (m + 1) : Set (Fin N)))
  have hTU : T ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    exact projVec_mem U (X j)
  have hnext : stageSub X (m + 1) = U ⊓ Tᗮ := rfl
  rw [hnext]
  apply le_antisymm
  · intro v ⟨hvU, hvOrth⟩
    have hv_decomp : v = projVec T v + (v - projVec T v) := by abel
    have hrem_U : v - projVec T v ∈ U := U.sub_mem hvU (hTU (projVec_mem T v))
    have hrem_Torth : v - projVec T v ∈ Tᗮ := projVec_sub_mem_orth T v
    have h0 : inner ℝ (v - projVec T v) v = 0 :=
      (Submodule.mem_orthogonal (U ⊓ Tᗮ) v).mp hvOrth _ ⟨hrem_U, hrem_Torth⟩
    have h1 : inner ℝ (projVec T v) (v - projVec T v) = 0 :=
      (Submodule.mem_orthogonal T _).mp hrem_Torth _ (projVec_mem T v)
    have hsq : inner ℝ (v - projVec T v) (v - projVec T v) = 0 := by
      have h0' : inner ℝ v (v - projVec T v) = 0 := by rwa [real_inner_comm] at h0
      calc inner ℝ (v - projVec T v) (v - projVec T v)
          = inner ℝ (projVec T v + (v - projVec T v)) (v - projVec T v) := by rw [inner_add_left, h1, zero_add]
        _ = inner ℝ v (v - projVec T v) := by rw [← hv_decomp]
        _ = 0 := h0'
    have hz : v - projVec T v = 0 := inner_self_eq_zero.mp hsq
    rw [sub_eq_zero.mp hz]
    exact projVec_mem T v
  · intro v hvT
    refine ⟨hTU hvT, ?_⟩
    intro w ⟨_, hwT⟩
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal T w).mp hwT v hvT

private lemma stage_orth_decomp {N d : ℕ} (X : Fin N → Euc d) (m : ℕ) :
    ∀ u ∈ (stageSub X m)ᗮ, ∃ f : ℕ → Euc d,
      (∀ k ∈ Finset.Icc 1 m, f k ∈ stageSub X (k - 1) ⊓ (stageSub X k)ᗮ) ∧
      u = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero =>
    intro u hu
    have htop : stageSub X 0 = ⊤ := rfl
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hu
    exact ⟨fun _ => 0, fun _ h => by simp at h, by simp [hu]⟩
  | succ m ih =>
    intro u hu
    have hproj_m : projVec (stageSub X m) u ∈ stageSub X m ⊓ (stageSub X (m + 1))ᗮ := by
      refine ⟨projVec_mem _ u, ?_⟩
      intro w hw
      rw [real_inner_comm, projVec_inner_eq_left, projVec_self _ (stageSub_antitone X (Nat.le_succ m) hw), real_inner_comm]
      exact (Submodule.mem_orthogonal _ u).mp hu w hw
    have hrem : u - projVec (stageSub X m) u ∈ (stageSub X m)ᗮ := projVec_sub_mem_orth _ u
    obtain ⟨f, hf_mem, hf_eq⟩ := ih (u - projVec (stageSub X m) u) hrem
    let g : ℕ → Euc d := fun k => if k = m + 1 then projVec (stageSub X m) u else f k
    refine ⟨g, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      by_cases hke : k = m + 1
      · subst hke; simp [g, hproj_m]
      · simp only [g, hke, ↓reduceIte]
        exact hf_mem k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hrest : ∑ k ∈ Finset.Icc 1 m, g k = ∑ k ∈ Finset.Icc 1 m, f k :=
        Finset.sum_congr rfl (fun k hk => by simp [g, show k ≠ m + 1 by have := (Finset.mem_Icc.mp hk).2; omega])
      rw [hrest, ← hf_eq]
      simp [g]

theorem prove_claim_17 : claim_17 := by
  intro N d hN hd X wTilde m hsep hm2
  let V : ℕ → Submodule ℝ (Euc d) := fun k => stageSub X (k - 1) ⊓ (stageSub X k)ᗮ
  have hVk_span : ∀ k : ℕ, 1 ≤ k →
      V k = Submodule.span ℝ ((fun j => stagePbar X (k - 1) (X j)) '' (stageS X k : Set (Fin N))) := by
    intro k hk; cases k with
    | zero => omega
    | succ r => exact stage_Vk_eq_span X r
  have hQ_lhs_zero : ∀ k j : ℕ, 1 ≤ k → k < j → ∀ n ∈ stageS X k, projVec (V j) (X n) = 0 := by
    intro k j _ hkj n hn
    rw [projVec_eq_zero_iff]
    intro u hu
    have h0 : stagePbar X (j - 1) (X n) = 0 := stagePbar_eq_zero_of_lt X (show k ≤ j - 1 by omega) hn
    have hu_eq : projVec (stageSub X (j - 1)) u = u := projVec_self _ hu.1
    rw [← hu_eq, projVec_inner_eq_left, show projVec (stageSub X (j - 1)) (X n) = 0 from h0, inner_zero_right]
  have hQ_eq_proj : ∀ k : ℕ, 1 ≤ k → ∀ v ∈ V k, ∀ n ∈ stageS X k,
      inner ℝ (X n) v = inner ℝ (stagePbar X (k - 1) (X n)) v := by
    intro k _ v hv n _
    rw [stagePbar, projVec_inner_eq_left, projVec_self _ hv.1]
  have hQ_diag : ∀ k : ℕ, 1 ≤ k → ∀ n ∈ stageS X k, projVec (V k) (X n) = stagePbar X (k - 1) (X n) := by
    intro k hk n hn
    have hmem : stagePbar X (k - 1) (X n) ∈ V k := by
      rw [hVk_span k hk]; exact Submodule.subset_span ⟨n, hn, rfl⟩
    have hdiff : X n - stagePbar X (k - 1) (X n) ∈ (V k)ᗮ :=
      Submodule.orthogonal_le (inf_le_left : V k ≤ stageSub X (k - 1)) (projVec_sub_mem_orth _ (X n))
    have h0 : projVec (V k) (X n - stagePbar X (k - 1) (X n)) = 0 := (projVec_eq_zero_iff _).mpr hdiff
    have hlin : projVec (V k) (X n - stagePbar X (k - 1) (X n)) =
        projVec (V k) (X n) - projVec (V k) (stagePbar X (k - 1) (X n)) := by simp [projVec, map_sub]
    rw [hlin, projVec_self _ hmem, sub_eq_zero] at h0
    exact h0
  have hdiff_orth : ∀ u ∈ (stageSub X (m - 1))ᗮ,
      (∀ j : ℕ, 1 ≤ j → j < m → projVec (V j) u = 0) → u = 0 := by
    intro u hu hproj
    obtain ⟨f, hf_mem, hf_eq⟩ := stage_orth_decomp X (m - 1) u hu
    have hself : inner ℝ u u = 0 := by
      calc inner ℝ u u = inner ℝ (∑ k ∈ Finset.Icc 1 (m - 1), f k) u := by rw [← hf_eq]
        _ = ∑ k ∈ Finset.Icc 1 (m - 1), inner ℝ (f k) u := sum_inner _ _ _
        _ = 0 := Finset.sum_eq_zero (fun k hk => by
            have hk' := Finset.mem_Icc.mp hk
            rw [← projVec_self (V k) (hf_mem k hk), projVec_inner_eq_left, hproj k hk'.1 (by omega), inner_zero_right])
    exact inner_self_eq_zero.mp hself
  let E_blk := (k : Fin (m - 1)) → V (k.1 + 1)
  let evalOp : E_blk → Euc d := fun v =>
    ∑ k : Fin (m - 1), ∑ n ∈ stageS X (k.1 + 1),
      (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (v k).1) • X n
  have heval_mem : ∀ v : E_blk, evalOp v ∈ (stageSub X (m - 1))ᗮ := by
    intro v; apply Submodule.sum_mem; intro k _; apply Submodule.sum_mem; intro n hn
    apply Submodule.smul_mem; intro u hu
    have h0 : stagePbar X (m - 1) (X n) = 0 := stagePbar_eq_zero_of_lt X (by omega) hn
    have hu_eq : projVec (stageSub X (m - 1)) u = u := projVec_self _ hu
    rw [← hu_eq, projVec_inner_eq_left, show projVec (stageSub X (m - 1)) (X n) = 0 from h0, inner_zero_right]
  let Φ : E_blk →ₗ[ℝ] E_blk :=
    { toFun := fun v j => ⟨projVec (V (j.1 + 1)) (evalOp v), projVec_mem _ _⟩
      map_add' := fun a b => by
        funext j; apply Subtype.ext
        have hev : evalOp (a + b) = evalOp a + evalOp b := by
          simp only [evalOp, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro n _
          change (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) ((a k).1 + (b k).1)) • X n = _
          rw [inner_add_right, mul_add, add_smul]
        change projVec (V (j.1 + 1)) (evalOp (a + b)) = projVec (V (j.1 + 1)) (evalOp a) + projVec (V (j.1 + 1)) (evalOp b)
        rw [hev]; simp only [projVec, map_add, Submodule.coe_add]
      map_smul' := fun r a => by
        funext j; apply Subtype.ext
        have hev : evalOp (r • a) = r • evalOp a := by
          simp only [evalOp, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro n _
          change (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (r • (a k).1)) • X n = _
          rw [inner_smul_right, smul_smul]; congr 1; ring
        change projVec (V (j.1 + 1)) (evalOp (r • a)) = r • projVec (V (j.1 + 1)) (evalOp a)
        rw [hev]; simp only [projVec, map_smul, Submodule.coe_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdown : ∀ s : ℕ, ∀ j : Fin (m - 1), m - 1 - j.1 ≤ s → v j = 0 := by
      intro s; induction s with
      | zero => intro j hj; omega
      | succ s ih =>
        intro j hj
        have hproj0 : projVec (V (j.1 + 1)) (evalOp v) = 0 := congrArg Subtype.val (congrFun hv j)
        have hmap : projVec (V (j.1 + 1)) (evalOp v) =
            ∑ k : Fin (m - 1), ∑ n ∈ stageS X (k.1 + 1),
              (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (v k).1) • projVec (V (j.1 + 1)) (X n) := by
          simp [evalOp, projVec, map_sum, map_smul]
        rw [hmap] at hproj0
        have hsingle : ∑ k : Fin (m - 1), ∑ n ∈ stageS X (k.1 + 1),
              (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (v k).1) • projVec (V (j.1 + 1)) (X n) =
            ∑ n ∈ stageS X (j.1 + 1),
              (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (stagePbar X j.1 (X n)) (v j).1) • stagePbar X j.1 (X n) := by
          rw [Finset.sum_eq_single j]
          · apply Finset.sum_congr rfl; intro n hn
            have h1 := hQ_eq_proj (j.1 + 1) (Nat.succ_pos _) (v j).1 (v j).2 n hn
            have h2 := hQ_diag (j.1 + 1) (Nat.succ_pos _) n hn
            simpa [h1, h2]
          · intro k _ hkj
            apply Finset.sum_eq_zero; intro n hn
            rcases lt_or_gt_of_ne (fun h => hkj (Fin.ext h)) with hlt | hgt
            · rw [hQ_lhs_zero (k.1 + 1) (j.1 + 1) (Nat.succ_pos _) (by omega) n hn, smul_zero]
            · have hk0 : v k = 0 := ih k (by omega)
              simp [hk0]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsingle] at hproj0
        have hip0 : inner ℝ (∑ n ∈ stageS X (j.1 + 1),
            (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (stagePbar X j.1 (X n)) (v j).1) • stagePbar X j.1 (X n)) (v j).1 = 0 := by
          rw [hproj0, inner_zero_left]
        rw [sum_inner] at hip0
        have hall0 : ∀ n ∈ stageS X (j.1 + 1), inner ℝ (stagePbar X j.1 (X n)) (v j).1 = 0 := by
          intro n hn
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => by
            rw [inner_smul_left, RCLike.conj_to_real]; nlinarith [Real.exp_pos (-inner ℝ wTilde (X r)), sq_nonneg (inner ℝ (stagePbar X j.1 (X r)) (v j).1)])).mp hip0 n hn
          rw [inner_smul_left, RCLike.conj_to_real] at hterm
          have hsq : Real.exp (-inner ℝ wTilde (X n)) * (inner ℝ (stagePbar X j.1 (X n)) (v j).1) ^ 2 = 0 := by linarith
          rcases mul_eq_zero.mp hsq with he | h0
          · exact absurd he (ne_of_gt (Real.exp_pos _))
          · exact sq_eq_zero_iff.mp h0
        have horth : (v j).1 ∈ (V (j.1 + 1))ᗮ := by
          intro u hu
          rw [hVk_span (j.1 + 1) (Nat.succ_pos _)] at hu
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by simp [inner_add_left, ha, hb])
            (fun c a _ ha => by simp [inner_smul_left, ha]) hu
          rintro _ ⟨n, hn, rfl⟩
          exact hall0 n hn
        exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth (v j).1 (v j).2))
    funext j; exact hdown (m - 1) j (by omega)
  have hΦ_bij : Function.Bijective Φ := ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  let rhsVec : Euc d := ∑ n ∈ stageS X m, Real.exp (-inner ℝ wTilde (X n)) • stageP X (m - 1) (X n)
  have hrhs_mem : rhsVec ∈ (stageSub X (m - 1))ᗮ :=
    Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _ (projVec_sub_mem_orth _ (X n)))
  let rhsBlk : E_blk := fun j => ⟨projVec (V (j.1 + 1)) rhsVec, projVec_mem _ _⟩
  obtain ⟨vSol, hvSol⟩ := hΦ_bij.2 rhsBlk
  let wcSol : ℕ → Euc d := fun k =>
    if hk : 1 ≤ k ∧ k < m then (vSol ⟨k - 1, by omega⟩).1 else 0
  have hwc_to_eval : ∀ (v : E_blk),
      let wc : ℕ → Euc d := fun k => if hk : 1 ≤ k ∧ k < m then (v ⟨k - 1, by omega⟩).1 else 0
      (∑ k ∈ Finset.Icc 1 (m - 1), ∑ n ∈ stageS X k, (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (wc k)) • X n) = evalOp v := by
    intro v wc
    symm
    refine Finset.sum_nbij (fun k : Fin (m - 1) => k.1 + 1) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ hab; dsimp at hab; exact Fin.ext (by omega)
    · intro k hk; have hk' := Finset.mem_Icc.mp hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro k _; simp [wc, show 1 ≤ k.1 + 1 ∧ k.1 + 1 < m by omega]
  have hsol_eq : rhsVec = ∑ k ∈ Finset.Icc 1 (m - 1), ∑ n ∈ stageS X k, (Real.exp (-inner ℝ wTilde (X n)) * inner ℝ (X n) (wcSol k)) • X n := by
    rw [hwc_to_eval vSol]
    symm; apply sub_eq_zero.mp
    apply hdiff_orth (evalOp vSol - rhsVec) (Submodule.sub_mem _ (heval_mem vSol) hrhs_mem)
    intro j hj1 hjm
    have hlin : projVec (V j) (evalOp vSol - rhsVec) = projVec (V j) (evalOp vSol) - projVec (V j) rhsVec := by
      simp [projVec, map_sub]
    rw [hlin]
    have h := congrArg Subtype.val (congrFun hvSol ⟨j - 1, by omega⟩)
    simp only [Φ, rhsBlk, LinearMap.coe_mk, AddHom.coe_mk, Nat.sub_add_cancel hj1] at h
    exact sub_eq_zero.mpr h
  refine ⟨wcSol, ⟨fun k hk => by simp only [Finset.mem_Icc] at hk; simp [wcSol, show ¬ (1 ≤ k ∧ k < m) by omega],
    fun k h1 h2 => (stage_constraint_iff X h1 (wcSol k)).mpr (by
      have hmem : (vSol ⟨k - 1, by omega⟩).1 ∈ V (k - 1 + 1) := (vSol ⟨k - 1, by omega⟩).2
      have heq_idx : V (k - 1 + 1) = V k := congrArg V (by omega)
      have heq : wcSol k = (vSol ⟨k - 1, by omega⟩).1 := by simp [wcSol, h1, h2]
      rw [heq]; exact Eq.mp (congrArg (fun S => (vSol ⟨k - 1, by omega⟩).1 ∈ S) heq_idx) hmem),
    hsol_eq⟩, ?_⟩
  intro wc ⟨hsupp, hcons, heq⟩
  let v : E_blk := fun k => ⟨wc (k.1 + 1), (stage_constraint_iff X (Nat.succ_pos _) _).mp (hcons (k.1 + 1) (Nat.succ_pos _) (by omega))⟩
  have hΦv : Φ v = rhsBlk := by
    funext j; apply Subtype.ext
    have hsum_eq : evalOp v = rhsVec := by
      dsimp only [evalOp, rhsVec]; rw [heq]
      refine Finset.sum_nbij (fun k : Fin (m - 1) => k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ hab; dsimp at hab; exact Fin.ext (by omega)
      · intro k hk; have hk' := Finset.mem_Icc.mp hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _; rfl
    change projVec (V (j.1 + 1)) (evalOp v) = projVec (V (j.1 + 1)) rhsVec
    rw [hsum_eq]
  have hv_eq : v = vSol := hΦ_inj (hΦv.trans hvSol.symm)
  funext k
  by_cases hk : 1 ≤ k ∧ k < m
  · have h1 := congrArg Subtype.val (congrFun hv_eq ⟨k - 1, by omega⟩)
    simp only [v, Nat.sub_add_cancel hk.1] at h1
    simp [wcSol, hk.1, hk.2, h1]
  · simp [wcSol, hk, hsupp k (by simp only [Finset.mem_Icc]; omega)]

-- Multi-class softmax cross-entropy helpers and Lemma 19 (claim_18)
private lemma mc_inner_emb {K d : ℕ} (w : MCEuc K d) (k : Fin K) (x : Euc d) :
    inner ℝ w (mcEmb k x) = inner ℝ (mcRow w k) x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl; intro i _; simp [mcEmb, mcRow, mul_comm]
  · intro j _ hjk; apply Finset.sum_eq_zero; intro i _; simp [mcEmb, hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma mc_prob_pos {K d : ℕ} (x : Euc d) (w : MCEuc K d) (k : Fin K) :
    0 < mcProb x w k := by
  apply div_pos (Real.exp_pos _)
  exact Finset.sum_pos (fun r _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩

private lemma mc_sum_prob {K d : ℕ} (hK : 0 < K) (x : Euc d) (w : MCEuc K d) :
    ∑ k : Fin K, mcProb x w k = 1 := by
  simp only [mcProb, ← Finset.sum_div]
  have hp : 0 < ∑ r : Fin K, Real.exp (inner ℝ w (mcEmb r x)) :=
    Finset.sum_pos (fun r _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact div_self (ne_of_gt hp)

private lemma mc_loss_hasGrad {N K d : ℕ} (X : Fin N → Euc d) (y : Fin N → Fin K)
    (w : MCEuc K d) : HasGradientAt (mcLoss X y) (mcGrad X y w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ n : Fin N,
      HasFDerivAt (fun v : MCEuc K d => Real.log (∑ k : Fin K, Real.exp (inner ℝ v (mcEmb k (X n) - mcEmb (y n) (X n)))))
        (∑ k : Fin K, mcProb (X n) w k • innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n))) w := by
    intro n
    have hZ : 0 < ∑ k : Fin K, Real.exp (inner ℝ w (mcEmb k (X n) - mcEmb (y n) (X n))) :=
      Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨y n, Finset.mem_univ _⟩
    have hsum_d : HasFDerivAt (fun v : MCEuc K d => ∑ k : Fin K, Real.exp (inner ℝ v (mcEmb k (X n) - mcEmb (y n) (X n))))
        (∑ k : Fin K, Real.exp (inner ℝ w (mcEmb k (X n) - mcEmb (y n) (X n))) • innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n))) w := by
      refine HasFDerivAt.fun_sum (fun k _ => ?_)
      have hin : HasFDerivAt (fun v : MCEuc K d => inner ℝ v (mcEmb k (X n) - mcEmb (y n) (X n)))
          (innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n))) w := by
        have hc : (fun v : MCEuc K d => inner ℝ v (mcEmb k (X n) - mcEmb (y n) (X n))) =
            (fun v => innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n)) v) := by
          funext v; change inner ℝ v _ = inner ℝ _ v; exact real_inner_comm _ _
        rw [hc]; exact (innerSL ℝ _).hasFDerivAt
      exact (Real.hasDerivAt_exp _).comp_hasFDerivAt w hin
    have hlog := (Real.hasDerivAt_log (ne_of_gt hZ)).comp_hasFDerivAt w hsum_d
    have hclm : (∑ k : Fin K, Real.exp (inner ℝ w (mcEmb k (X n) - mcEmb (y n) (X n))))⁻¹ •
        (∑ k : Fin K, Real.exp (inner ℝ w (mcEmb k (X n) - mcEmb (y n) (X n))) • innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n))) =
        ∑ k : Fin K, mcProb (X n) w k • innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [smul_smul]; congr 1
      simp only [mcProb, inner_sub_right, Real.exp_sub, div_eq_mul_inv]
      have hy_pos : Real.exp (inner ℝ w (mcEmb (y n) (X n))) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hsum_eq : ∑ r : Fin K, Real.exp (inner ℝ w (mcEmb r (X n))) * (Real.exp (inner ℝ w (mcEmb (y n) (X n))))⁻¹ =
          (∑ r : Fin K, Real.exp (inner ℝ w (mcEmb r (X n)))) * (Real.exp (inner ℝ w (mcEmb (y n) (X n))))⁻¹ :=
        (Finset.sum_mul _ _ _).symm
      rw [hsum_eq]; field_simp [hy_pos]
    exact hclm ▸ hlog
  have hsum := HasFDerivAt.fun_sum (fun n (_ : n ∈ Finset.univ) => hterm n)
  have hdual : InnerProductSpace.toDual ℝ (MCEuc K d) (mcGrad X y w) =
      ∑ n : Fin N, ∑ k : Fin K, mcProb (X n) w k • innerSL ℝ (mcEmb k (X n) - mcEmb (y n) (X n)) := by
    apply ContinuousLinearMap.ext; intro v
    simp only [InnerProductSpace.toDual_apply_apply, mcGrad, sum_inner, inner_smul_left,
      RCLike.conj_to_real, sum_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
  rw [hdual]; exact hsum

private lemma mc_norm_emb_le {K d : ℕ} (k : Fin K) (x : Euc d) : ‖mcEmb k x‖ ≤ ‖x‖ := by
  have hsq : ‖mcEmb k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · apply Finset.sum_congr rfl; intro i _; simp [mcEmb]
    · intro j _ hjk; apply Finset.sum_eq_zero; intro i _; simp [mcEmb, hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  nlinarith [norm_nonneg (mcEmb k x), norm_nonneg x]

private lemma mc_grad_lipschitz_4 {N K d : ℕ} (hK : 0 < K) (X : Fin N → Euc d) (y : Fin N → Fin K)
    (u v : MCEuc K d) :
    ‖mcGrad X y u - mcGrad X y v‖ ≤ (4 * ∑ n : Fin N, ‖X n‖ ^ 2) * ‖u - v‖ := by
  -- Notice ∑_k (p_k(u) - p_k(v)) A_{y_n} x_n = 0 because ∑_k p_k = 1!
  have hcancel : ∀ w : MCEuc K d, ∀ n : Fin N,
      ∑ k : Fin K, mcProb (X n) w k • (mcEmb k (X n) - mcEmb (y n) (X n)) =
      (∑ k : Fin K, mcProb (X n) w k • mcEmb k (X n)) - mcEmb (y n) (X n) := by
    intro w n
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mc_sum_prob hK (X n) w, one_smul]
  have hprob_lip : ∀ x : Euc d,
      ∑ r : Fin K, |mcProb x u r - mcProb x v r| ≤ 2 * ‖x‖ * ‖u - v‖ := by
    intro x
    set dvec := u - v
    let pr : Fin K → ℝ → ℝ := fun r s => mcProb x (v + s • dvec) r
    have hpr_d : ∀ r : Fin K, ∀ s : ℝ, HasDerivAt (pr r)
        (pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x))) s := by
      intro r s
      set ws := v + s • dvec
      have hnum : HasDerivAt (fun t : ℝ => Real.exp (inner ℝ (v + t • dvec) (mcEmb r x)))
          (Real.exp (inner ℝ ws (mcEmb r x)) * inner ℝ dvec (mcEmb r x)) s := by
        have hl : HasDerivAt (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb r x)) (inner ℝ dvec (mcEmb r x)) s := by
          have : (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb r x)) =
              (fun t => inner ℝ v (mcEmb r x) + t * inner ℝ dvec (mcEmb r x)) := by
            ext t; simp [inner_add_left, inner_smul_left]
          rw [this]
          simpa using ((hasDerivAt_id s).mul_const (inner ℝ dvec (mcEmb r x))).const_add (inner ℝ v (mcEmb r x))
        exact (Real.hasDerivAt_exp _).comp s hl
      have hden : HasDerivAt (fun t : ℝ => ∑ j : Fin K, Real.exp (inner ℝ (v + t • dvec) (mcEmb j x)))
          (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x)) * inner ℝ dvec (mcEmb j x)) s :=
        HasDerivAt.fun_sum (fun j _ => by
          have hl : HasDerivAt (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb j x)) (inner ℝ dvec (mcEmb j x)) s := by
            have : (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb j x)) =
                (fun t => inner ℝ v (mcEmb j x) + t * inner ℝ dvec (mcEmb j x)) := by
              ext t; simp [inner_add_left, inner_smul_left]
            rw [this]
            simpa using ((hasDerivAt_id s).mul_const (inner ℝ dvec (mcEmb j x))).const_add (inner ℝ v (mcEmb j x))
          exact (Real.hasDerivAt_exp _).comp s hl)
      have hZ : ∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x)) ≠ 0 :=
        ne_of_gt (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
      have hd := hnum.fun_div hden hZ
      convert hd using 1
      simp only [pr, mcProb]
      have hpull : ∑ x_1 : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb x_1 x)) / (∑ j : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) * inner ℝ dvec (mcEmb x_1 x) =
          (∑ x_1 : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb x_1 x)) * inner ℝ dvec (mcEmb x_1 x)) / (∑ j : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x_1 _; ring
      dsimp only [ws] at hZ ⊢
      have hpull' : (∑ x_1 : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb x_1 x)) / (∑ j : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) * inner ℝ dvec (mcEmb x_1 x)) =
          (∑ x_1 : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb x_1 x)) * inner ℝ dvec (mcEmb x_1 x)) / (∑ j : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) := hpull
      calc (Real.exp (inner ℝ (v + s • dvec) (mcEmb r x)) / ∑ j, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) *
              (inner ℝ dvec (mcEmb r x) - ∑ x_1, Real.exp (inner ℝ (v + s • dvec) (mcEmb x_1 x)) / (∑ j, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) * inner ℝ dvec (mcEmb x_1 x))
          = (Real.exp (inner ℝ (v + s • dvec) (mcEmb r x)) / ∑ j, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) *
              (inner ℝ dvec (mcEmb r x) - (∑ x_1, Real.exp (inner ℝ (v + s • dvec) (mcEmb x_1 x)) * inner ℝ dvec (mcEmb x_1 x)) / ∑ j, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x))) := by rw [hpull']
        _ = _ := by field_simp [hZ]
    let σ : Fin K → ℝ := fun r => if 0 ≤ mcProb x u r - mcProb x v r then 1 else -1
    let g : ℝ → ℝ := fun s => ∑ r : Fin K, σ r * pr r s
    have hgd : ∀ s : ℝ, HasDerivAt g
        (∑ r : Fin K, σ r * (pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x)))) s :=
      fun s => HasDerivAt.fun_sum (fun r _ => (hpr_d r s).const_mul (σ r))
    have hsum_eq : ∀ s : ℝ, ∑ j : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x)) * inner ℝ dvec (mcEmb j x) =
        ∑ j : Fin K, Real.exp (inner ℝ (v + s • dvec) (mcEmb j x)) * inner ℝ dvec (mcEmb j x) := fun _ => rfl
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s => ∑ r : Fin K, σ r * (pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x))))
      (show (0 : ℝ) < 1 by norm_num)
      (fun s _ => (hgd s).continuousAt.continuousWithinAt) (fun s _ => hgd s)
    have hsum_abs : ∑ r : Fin K, |mcProb x u r - mcProb x v r| = g 1 - g 0 := by
      simp only [g, pr, zero_smul, add_zero, one_smul, show v + dvec = u by simp [dvec], ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      simp only [σ]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    rw [hsum_abs, show g 1 - g 0 = (g 1 - g 0) / (1 - 0) by ring, ← hslope]
    calc ∑ r : Fin K, σ r * (pr r c * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)))
        ≤ ∑ r : Fin K, pr r c * (|inner ℝ dvec (mcEmb r x)| + ∑ j : Fin K, pr j c * |inner ℝ dvec (mcEmb j x)|) := by
          apply Finset.sum_le_sum; intro r _
          have hσ : |σ r| = 1 := by simp only [σ]; split_ifs <;> norm_num
          have hpc : 0 ≤ pr r c := le_of_lt (mc_prob_pos x _ r)
          calc σ r * (pr r c * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)))
              ≤ |σ r * (pr r c * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)))| := le_abs_self _
            _ = pr r c * |inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)| := by
                rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg hpc]
            _ ≤ pr r c * (|inner ℝ dvec (mcEmb r x)| + ∑ j : Fin K, pr j c * |inner ℝ dvec (mcEmb j x)|) := by
                gcongr
                calc |inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)|
                    ≤ |inner ℝ dvec (mcEmb r x)| + |∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)| := abs_sub _ _
                  _ ≤ |inner ℝ dvec (mcEmb r x)| + ∑ j : Fin K, |pr j c * inner ℝ dvec (mcEmb j x)| := by
                      gcongr; exact Finset.abs_sum_le_sum_abs _ _
                  _ = |inner ℝ dvec (mcEmb r x)| + ∑ j : Fin K, pr j c * |inner ℝ dvec (mcEmb j x)| := by
                      congr 1; apply Finset.sum_congr rfl; intro j _
                      rw [abs_mul, abs_of_nonneg (le_of_lt (mc_prob_pos x _ j))]
      _ ≤ ∑ r : Fin K, pr r c * (‖x‖ * ‖dvec‖ + ‖x‖ * ‖dvec‖) := by
          apply Finset.sum_le_sum; intro r _
          have hpc : 0 ≤ pr r c := le_of_lt (mc_prob_pos x _ r)
          have hb : ∀ j : Fin K, |inner ℝ dvec (mcEmb j x)| ≤ ‖x‖ * ‖dvec‖ := fun j =>
            calc |inner ℝ dvec (mcEmb j x)| ≤ ‖dvec‖ * ‖mcEmb j x‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖dvec‖ * ‖x‖ := mul_le_mul_of_nonneg_left (mc_norm_emb_le j x) (norm_nonneg _)
              _ = ‖x‖ * ‖dvec‖ := mul_comm _ _
          have hs : ∑ j : Fin K, pr j c * |inner ℝ dvec (mcEmb j x)| ≤ ‖x‖ * ‖dvec‖ :=
            calc ∑ j : Fin K, pr j c * |inner ℝ dvec (mcEmb j x)|
                ≤ ∑ j : Fin K, pr j c * (‖x‖ * ‖dvec‖) :=
                  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (le_of_lt (mc_prob_pos x _ j)))
              _ = (∑ j : Fin K, pr j c) * (‖x‖ * ‖dvec‖) := (Finset.sum_mul _ _ _).symm
              _ = ‖x‖ * ‖dvec‖ := by rw [mc_sum_prob hK x _, one_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add (hb r) hs) hpc
      _ = (∑ r : Fin K, pr r c) * (2 * ‖x‖ * ‖dvec‖) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
      _ = 2 * ‖x‖ * ‖dvec‖ := by rw [mc_sum_prob hK x _, one_mul]
  calc ‖mcGrad X y u - mcGrad X y v‖
      = ‖∑ n : Fin N, ∑ k : Fin K, (mcProb (X n) u k - mcProb (X n) v k) • mcEmb k (X n)‖ := by
        simp only [mcGrad, hcancel, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right, ← sub_smul]
    _ ≤ ∑ n : Fin N, ‖∑ k : Fin K, (mcProb (X n) u k - mcProb (X n) v k) • mcEmb k (X n)‖ := norm_sum_le _ _
    _ ≤ ∑ n : Fin N, (∑ k : Fin K, |mcProb (X n) u k - mcProb (X n) v k|) * ‖X n‖ := by
        apply Finset.sum_le_sum; intro n _
        rw [Finset.sum_mul]
        calc ‖∑ k : Fin K, (mcProb (X n) u k - mcProb (X n) v k) • mcEmb k (X n)‖
            ≤ ∑ k : Fin K, ‖(mcProb (X n) u k - mcProb (X n) v k) • mcEmb k (X n)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin K, |mcProb (X n) u k - mcProb (X n) v k| * ‖X n‖ := by
              apply Finset.sum_le_sum; intro k _
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (mc_norm_emb_le k _) (abs_nonneg _)
    _ ≤ ∑ n : Fin N, (2 * ‖X n‖ * ‖u - v‖) * ‖X n‖ :=
        Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (hprob_lip (X n)) (norm_nonneg _))
    _ = (2 * ∑ n : Fin N, ‖X n‖ ^ 2) * ‖u - v‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; ring
    _ ≤ (4 * ∑ n : Fin N, ‖X n‖ ^ 2) * ‖u - v‖ := by
        gcongr; norm_num

private lemma mc_gd_summable2 {N K d : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    {X : Fin N → Euc d} {y : Fin N → Fin K} (hsep : mcIsLinSep X y) :
    let β := 4 * ∑ n : Fin N, ‖X n‖ ^ 2
    0 < β ∧ ∀ η : ℝ, 0 < η → η < 2 / β → ∀ w0 : MCEuc K d,
      Summable (fun u : ℕ => ‖mcGrad X y (mcGD X y η w0 u)‖ ^ 2) ∧
      Tendsto (fun t : ℕ => mcGrad X y (mcGD X y η w0 t)) atTop (𝓝 0) := by
  intro β
  have hβ : 0 < β := by
    obtain ⟨wstar, hwstar⟩ := hsep
    let n0 : Fin N := ⟨0, hN⟩
    let k0 : Fin K := if y n0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk0 : k0 ≠ y n0 := by
      simp only [k0]; split_ifs with h
      · rw [h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
      · exact Ne.symm h
    have hlt := hwstar n0 k0 hk0
    have hxn : X n0 ≠ 0 := fun h => by simp [mcEmb, h] at hlt
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun n _ => sq_nonneg _) ⟨n0, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hxn)⟩)
  refine ⟨hβ, fun η hη0 hη1 w0 => ?_⟩
  let e : MCEuc K d ≃ₗᵢ[ℝ] Euc (K * d) :=
    { toFun := fun w => WithLp.equiv 2 (Fin (K * d) → ℝ) |>.symm (fun i => w (finProdFinEquiv.symm i))
      invFun := fun z => WithLp.equiv 2 (Fin K × Fin d → ℝ) |>.symm (fun p => z (finProdFinEquiv p))
      left_inv := fun w => by ext p; change w (finProdFinEquiv.symm (finProdFinEquiv p)) = w p; simp
      right_inv := fun z => by ext i; change z.ofLp (finProdFinEquiv (finProdFinEquiv.symm i)) = z.ofLp i; exact congrArg z.ofLp (finProdFinEquiv.apply_symm_apply i)
      map_add' := fun u v => by ext i; simp
      map_smul' := fun r w => by ext i; simp
      norm_map' := fun w => by
        let ew : Euc (K * d) := WithLp.equiv 2 (Fin (K * d) → ℝ) |>.symm (fun i => w (finProdFinEquiv.symm i))
        change ‖ew‖ = ‖w‖
        have hsq : ‖ew‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => by simp [ew])
        nlinarith [norm_nonneg ew, norm_nonneg w] }
  let L' : Euc (K * d) → ℝ := fun z => mcLoss X y (e.symm z)
  let gL' : Euc (K * d) → Euc (K * d) := fun z => e (mcGrad X y (e.symm z))
  have hsm : isBetaSmooth L' gL' β := by
    refine ⟨hβ, fun z => ?_, fun u v => ?_⟩
    · rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := (mc_loss_hasGrad X y (e.symm z)).hasFDerivAt.comp z e.symm.toContinuousLinearMap.hasFDerivAt
      have hdual : InnerProductSpace.toDual ℝ (Euc (K * d)) (gL' z) =
          (InnerProductSpace.toDual ℝ (MCEuc K d) (mcGrad X y (e.symm z))).comp e.symm.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext; intro v
        simp only [InnerProductSpace.toDual_apply_apply, gL', ContinuousLinearMap.comp_apply]
        exact e.inner_map_eq_flip _ _
      rw [hdual]; exact h1
    · rw [show gL' u - gL' v = e (mcGrad X y (e.symm u) - mcGrad X y (e.symm v)) by simp [gL', map_sub]]
      rw [e.norm_map]
      have := mc_grad_lipschitz_4 (by omega) X y (e.symm u) (e.symm v)
      rwa [← map_sub, e.symm.norm_map] at this
  have hnn : ∀ z : Euc (K * d), 0 ≤ L' z := by
    intro z
    apply Finset.sum_nonneg; intro n _
    apply Real.log_nonneg
    have h1 : Real.exp (inner ℝ (e.symm z) (mcEmb (y n) (X n) - mcEmb (y n) (X n))) = 1 := by simp
    calc (1 : ℝ) = Real.exp (inner ℝ (e.symm z) (mcEmb (y n) (X n) - mcEmb (y n) (X n))) := h1.symm
      _ ≤ ∑ k : Fin K, Real.exp (inner ℝ (e.symm z) (mcEmb k (X n) - mcEmb (y n) (X n))) :=
          Finset.single_le_sum (f := fun k : Fin K => Real.exp (inner ℝ (e.symm z) (mcEmb k (X n) - mcEmb (y n) (X n))))
            (fun k _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ (y n))
  have hres := prove_claim_9 (K * d) L' gL' β η (e w0) hsm hnn hη0 hη1
  have hiter : ∀ t : ℕ, gdGen gL' η (e w0) t = e (mcGD X y η w0 t) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp [gdGen, mcGD, ih, gL', map_sub, map_smul]
  have hnorm_eq : ∀ t : ℕ, ‖gL' (gdGen gL' η (e w0) t)‖ = ‖mcGrad X y (mcGD X y η w0 t)‖ := by
    intro t; simp [hiter t, gL', e.norm_map]
  refine ⟨by simpa [hnorm_eq] using hres.1, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun t : ℕ => ‖mcGrad X y (mcGD X y η w0 t)‖ ^ 2) atTop (𝓝 0) := by
    simpa [hnorm_eq] using hres.2
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

theorem prove_claim_18 : claim_18 := by
  intro N K d hN hK hd X y hsep
  obtain ⟨hβ, hgd⟩ := mc_gd_summable2 hN hK hsep
  refine ⟨2 / (4 * ∑ n : Fin N, ‖X n‖ ^ 2), div_pos (by norm_num) hβ, fun η hη0 hη1 w0 => ?_⟩
  set w := mcGD X y η w0
  have hgrad0 : Tendsto (fun t => mcGrad X y (w t)) atTop (𝓝 0) := (hgd η hη0 hη1 w0).2
  obtain ⟨wstar, hwstar⟩ := hsep
  have hdot0 : Tendsto (fun t => inner ℝ wstar (mcGrad X y (w t))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((innerSL ℝ wstar).continuous.tendsto 0).comp hgrad0
  have hp_zero : ∀ n : Fin N, ∀ k : Fin K, k ≠ y n → Tendsto (fun t => mcProb (X n) (w t) k) atTop (𝓝 0) := by
    intro n k hne
    set c := -inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n))
    have hc : 0 < c := by simp [c]; exact hwstar n k hne
    have hle : ∀ t : ℕ, 0 ≤ mcProb (X n) (w t) k * c ∧ mcProb (X n) (w t) k * c ≤ -inner ℝ wstar (mcGrad X y (w t)) := by
      intro t
      refine ⟨mul_nonneg (le_of_lt (mc_prob_pos _ _ _)) (le_of_lt hc), ?_⟩
      have hsum : -inner ℝ wstar (mcGrad X y (w t)) =
          ∑ m : Fin N, ∑ j : Fin K, mcProb (X m) (w t) j * (-inner ℝ wstar (mcEmb j (X m) - mcEmb (y m) (X m))) := by
        simp [mcGrad, inner_sum, inner_smul_right, ← Finset.sum_neg_distrib]
      rw [hsum]
      have hterm_nn : ∀ m : Fin N, ∀ j : Fin K,
          0 ≤ mcProb (X m) (w t) j * (-inner ℝ wstar (mcEmb j (X m) - mcEmb (y m) (X m))) := by
        intro m j
        by_cases hje : j = y m
        · simp [hje]
        · exact mul_nonneg (le_of_lt (mc_prob_pos _ _ _)) (by linarith [hwstar m j hje])
      calc mcProb (X n) (w t) k * c
          ≤ ∑ j : Fin K, mcProb (X n) (w t) j * (-inner ℝ wstar (mcEmb j (X n) - mcEmb (y n) (X n))) :=
            Finset.single_le_sum (fun j _ => hterm_nn n j) (Finset.mem_univ k)
        _ ≤ ∑ m : Fin N, ∑ j : Fin K, mcProb (X m) (w t) j * (-inner ℝ wstar (mcEmb j (X m) - mcEmb (y m) (X m))) :=
            Finset.single_le_sum (fun m _ => Finset.sum_nonneg (fun j _ => hterm_nn m j)) (Finset.mem_univ n)
    have hpc0 : Tendsto (fun t => mcProb (X n) (w t) k * c) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hdot0.neg)
        (fun t => (hle t).1) (fun t => (hle t).2)
    simpa [mul_div_cancel_right₀ _ (ne_of_gt hc)] using hpc0.div_const c
  have hp_one : ∀ n : Fin N, Tendsto (fun t => mcProb (X n) (w t) (y n)) atTop (𝓝 1) := by
    intro n
    have heq : ∀ t : ℕ, mcProb (X n) (w t) (y n) = 1 - ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k := by
      intro t
      have := mc_sum_prob (by omega) (X n) (w t)
      have hsp := (Finset.add_sum_erase Finset.univ (fun k => mcProb (X n) (w t) k) (Finset.mem_univ (y n))).symm
      linarith
    have hsum0 : Tendsto (fun t => ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k) atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ _k ∈ Finset.univ.erase (y n), (0 : ℝ) := by simp
      rw [this]
      exact tendsto_sum_nhds (fun k hk => hp_zero n k (Finset.ne_of_mem_erase hk))
    have : (fun t => mcProb (X n) (w t) (y n)) = (fun t => 1 - ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k) :=
      funext heq
    rw [this]; simpa using tendsto_const_nhds.sub hsum0
  have hmargin : ∀ n : Fin N, ∀ k : Fin K, k ≠ y n →
      Tendsto (fun t => inner ℝ (w t) (mcDiff X y n k)) atTop atTop := by
    intro n k hne
    rw [Filter.tendsto_atTop_atTop]; intro B
    have hrat : Tendsto (fun t => mcProb (X n) (w t) k / mcProb (X n) (w t) (y n)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) / 1 = 0 := by norm_num
      rw [← h0]; exact (hp_zero n k hne).div (hp_one n) one_ne_zero
    have he_pos : 0 < Real.exp (-B) := Real.exp_pos _
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hrat) (Real.exp (-B)) he_pos
    refine ⟨T, fun t ht => ?_⟩
    have hdiv : mcProb (X n) (w t) k / mcProb (X n) (w t) (y n) = Real.exp (-inner ℝ (w t) (mcDiff X y n k)) := by
      simp only [mcProb, mcDiff, inner_sub_right]
      have hZ : ∑ r : Fin K, Real.exp (inner ℝ (w t) (mcEmb r (X n))) ≠ 0 :=
        ne_of_gt (Finset.sum_pos (fun r _ => Real.exp_pos _) ⟨y n, Finset.mem_univ _⟩)
      rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]; congr 1; ring
    have hlt : Real.exp (-inner ℝ (w t) (mcDiff X y n k)) < Real.exp (-B) := by
      have := hT t ht; rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (mc_prob_pos _ _ _) (mc_prob_pos _ _ _)), hdiv] at this
      exact this
    linarith [Real.exp_lt_exp.mp hlt]
  have hloss0 : Tendsto (fun t => mcLoss X y (w t)) atTop (𝓝 0) := by
    have heq : ∀ t : ℕ, mcLoss X y (w t) = ∑ n : Fin N, -Real.log (mcProb (X n) (w t) (y n)) := by
      intro t; apply Finset.sum_congr rfl; intro n _
      simp only [mcProb, Real.log_div (ne_of_gt (Real.exp_pos _))
        (ne_of_gt (Finset.sum_pos (fun r _ => Real.exp_pos _) ⟨y n, Finset.mem_univ _⟩)), Real.log_exp]
      rw [show (∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X n) - mcEmb (y n) (X n)))) =
          (∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X n)))) / Real.exp (inner ℝ (w t) (mcEmb (y n) (X n))) by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; rw [inner_sub_right, Real.exp_sub]]
      rw [Real.log_div (ne_of_gt (Finset.sum_pos (fun r _ => Real.exp_pos _) ⟨y n, Finset.mem_univ _⟩))
        (ne_of_gt (Real.exp_pos _)), Real.log_exp]; ring
    have hsum0 : (0 : ℝ) = ∑ _n : Fin N, (0 : ℝ) := by simp
    rw [funext heq, hsum0]
    refine tendsto_sum_nhds (fun n _ => ?_)
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp (hp_one n)
    simpa [Real.log_one] using this.neg
  have hnorm_inf : Tendsto (fun t => ‖w t‖) atTop atTop := by
    let n0 : Fin N := ⟨0, hN⟩
    let k0 : Fin K := if y n0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk0 : k0 ≠ y n0 := by
      simp only [k0]; split_ifs with h
      · rw [h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
      · exact Ne.symm h
    have hdx_pos : 0 < ‖mcDiff X y n0 k0‖ := by
      have hlt := hwstar n0 k0 hk0
      exact norm_pos_iff.mpr (fun hz => by
        have : inner ℝ wstar (mcEmb k0 (X n0) - mcEmb (y n0) (X n0)) = 0 := by
          rw [show mcEmb k0 (X n0) - mcEmb (y n0) (X n0) = -mcDiff X y n0 k0 by simp [mcDiff], hz, neg_zero, inner_zero_right]
        linarith)
    exact tendsto_atTop_mono (fun t => (div_le_iff₀ hdx_pos).mpr (real_inner_le_norm _ _))
      ((hmargin n0 k0 hk0).atTop_div_const hdx_pos)
  exact ⟨hloss0, hnorm_inf, hmargin⟩

-- Refutation of Corollary 8 (dead neuron counterexample)
private lemma logisticLoss_valid : isValidLoss logisticLoss (1 / 4) := by
  have hd_eq : ∀ u : ℝ, HasDerivAt logisticLoss (-(1 + Real.exp u)⁻¹) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
      have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      simpa using this.const_add 1
    have hpos : 1 + Real.exp (-u) ≠ 0 := ne_of_gt (by positivity)
    have h2 : HasDerivAt logisticLoss ((1 + Real.exp (-u))⁻¹ * (-Real.exp (-u))) u :=
      show HasDerivAt (Real.log ∘ fun x : ℝ => 1 + Real.exp (-x)) _ u from (Real.hasDerivAt_log hpos).comp u h1
    have hval : (1 + Real.exp (-u))⁻¹ * (-Real.exp (-u)) = -(1 + Real.exp u)⁻¹ := by
      have hne : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
      rw [Real.exp_neg]; field_simp [hne]; ring
    rwa [hval] at h2
  refine ⟨by norm_num, fun u => (hd_eq u).differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact Real.log_pos (by linarith [Real.exp_pos (-u)])
  · intro u; rw [(hd_eq u).deriv]; exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  · have h1 : Tendsto (fun u : ℝ => 1 + Real.exp (-u)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have h2 : Tendsto (Real.log ∘ fun u : ℝ => 1 + Real.exp (-u)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have h2' : Tendsto (fun u : ℝ => Real.log (1 + Real.exp (-u))) atTop (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using h2
    exact h2'
  · have hEq : deriv logisticLoss = fun u : ℝ => -(1 + Real.exp u)⁻¹ := funext (fun u => (hd_eq u).deriv)
    rw [hEq]
    have h1 : Tendsto (fun u : ℝ => 1 + Real.exp u) atTop atTop :=
      tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  · intro u v
    have hEq : deriv logisticLoss = fun x : ℝ => -(1 + Real.exp x)⁻¹ := funext (fun x => (hd_eq x).deriv)
    rw [hEq]
    have hdd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(1 + Real.exp t)⁻¹) (Real.exp x / (1 + Real.exp x) ^ 2) x := by
      intro x
      have hp : 1 + Real.exp x ≠ 0 := ne_of_gt (by positivity)
      have h1 := ((Real.hasDerivAt_exp x).const_add 1).inv hp
      have h2 := h1.neg
      convert h2 using 1; ring
    have hbnd : ∀ x : ℝ, ‖Real.exp x / (1 + Real.exp x) ^ 2‖ ≤ 1 / 4 := by
      intro x
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos x) (by positivity)), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - Real.exp x)]
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => -(1 + Real.exp t)⁻¹)
      (f' := fun x => Real.exp x / (1 + Real.exp x) ^ 2) (s := Set.univ) (x := v) (y := u)
      (fun x _ => (hdd x).hasDerivWithinAt) (fun x _ => hbnd x) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  · refine ⟨1 / 2, by norm_num, 0, fun u hu => ?_⟩
    rw [(hd_eq u).deriv]
    have he : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have hinv : (1 / 2 : ℝ) ≤ (1 + Real.exp u)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
    linarith

private lemma logisticLoss_expTail : hasTightExpTail logisticLoss := by
  have hd_eq : ∀ u : ℝ, -deriv logisticLoss u = Real.exp (-u) / (1 + Real.exp (-u)) := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
      have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      simpa using this.const_add 1
    have h2 : HasDerivAt logisticLoss ((1 + Real.exp (-u))⁻¹ * (-Real.exp (-u))) u :=
      show HasDerivAt (Real.log ∘ fun x : ℝ => 1 + Real.exp (-x)) _ u from
        (Real.hasDerivAt_log (ne_of_gt (show 0 < 1 + Real.exp (-u) by positivity))).comp u h1
    rw [h2.deriv]; ring
  refine ⟨1, 1, one_pos, one_pos, 0, 0, fun u _ => ?_, fun u _ => ?_⟩
  · rw [hd_eq u, div_le_iff₀ (by positivity)]
    have h1 : 0 < Real.exp (-u) := Real.exp_pos _
    have h2 : 0 < Real.exp (-1 * u) := Real.exp_pos _
    have hnn : 0 ≤ Real.exp (-u) * (1 + Real.exp (-u)) := by positivity
    calc Real.exp (-u) ≤ Real.exp (-u) * (1 + Real.exp (-u)) := by nlinarith
      _ = 1 * (Real.exp (-u) * (1 + Real.exp (-u))) := (one_mul _).symm
      _ ≤ (1 + Real.exp (-1 * u)) * (Real.exp (-u) * (1 + Real.exp (-u))) := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (1 + Real.exp (-1 * u)) * Real.exp (-u) * (1 + Real.exp (-u)) := by ring
  · rw [hd_eq u, le_div_iff₀ (by positivity)]
    have h1 : Real.exp (-1 * u) = Real.exp (-u) := by ring_nf
    rw [h1]; nlinarith [Real.exp_pos (-u), sq_nonneg (Real.exp (-u))]

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  let dims : Fin 3 → ℕ := ![1, 2, 1]
  have hOut : dims (Fin.last 2) = 1 := rfl
  let l0 : Fin 2 := ⟨0, by decide⟩
  let ones2 : Euc (1 * 2) := WithLp.equiv 2 (Fin (1 * 2) → ℝ) |>.symm (fun _ => 1)
  let W : (j : Fin 2) → Euc (dims j.succ * dims j.castSucc) := fun j =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => ones2
  let X : Fin 1 → Euc 1 := fun _ => WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => 1)
  let y : Fin 1 → ℝ := fun _ => 1
  let w0 : Euc (2 * 1) := WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![1, -1]
  let i0 : Fin (2 * 1) := ⟨0, by decide⟩
  let i1 : Fin (2 * 1) := ⟨1, by decide⟩
  obtain ⟨η0, hη0, hclaim⟩ := h 1 2 one_pos le_rfl dims hOut W l0 X y logisticLoss (1 / 4) w0
    (fun _ => Or.inl rfl) logisticLoss_valid logisticLoss_expTail
  set η := min (η0 / 2) 1
  have hηp : 0 < η := lt_min (by linarith) one_pos
  have hηlt : η < η0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set w : ℕ → Euc (2 * 1) := reluLayerGD dims hOut W l0 X y logisticLoss η w0
  have hnet_eq : ∀ v : Euc (2 * 1), reluNetScalar dims hOut W l0 v (X 0) = max (v i0) 0 + max (v i1) 0 := by
    intro v
    change ∑ j : Fin 2, ones2 ⟨0 * 2 + j.1, by have := j.2; omega⟩ * max (∑ r : Fin 1, v ⟨j.1 * 1 + r.1, by have := j.2; have := r.2; omega⟩ * (X 0 r)) 0 = _
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [ones2, X, i0, i1]
  have hloss_eq : ∀ v : Euc (2 * 1), reluLayerLoss dims hOut W l0 X y logisticLoss v =
      logisticLoss (max (v i0) 0 + max (v i1) 0) := by
    intro v; change ∑ n : Fin 1, logisticLoss (y n * reluNetScalar dims hOut W l0 v (X n)) = _
    rw [Fin.sum_univ_one]; simp [y, hnet_eq v]
  have hgrad_local : ∀ v : Euc (2 * 1), 0 < v i0 → v i1 < 0 →
      gradient (reluLayerLoss dims hOut W l0 X y logisticLoss) v =
        (WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![-(1 + Real.exp (v i0))⁻¹, 0] : Euc (2 * 1)) := by
    intro v hv0 hv1
    set ε := min (v i0) (-v i1)
    have hε : 0 < ε := lt_min hv0 (by linarith)
    have hev : (reluLayerLoss dims hOut W l0 X y logisticLoss) =ᶠ[𝓝 v]
        (fun z : Euc (2 * 1) => logisticLoss (z i0)) := by
      filter_upwards [Metric.ball_mem_nhds v hε] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z i0 - v i0| < ε :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - v) i0) hz
      have h1 : |z i1 - v i1| < ε :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - v) i1) hz
      have hz0 : 0 ≤ z i0 := by linarith [(abs_lt.mp h0).1, min_le_left (v i0) (-v i1)]
      have hz1 : z i1 ≤ 0 := by linarith [(abs_lt.mp h1).2, min_le_right (v i0) (-v i1)]
      rw [hloss_eq z, max_eq_left hz0, max_eq_right hz1, add_zero]
    let e0 : Euc (2 * 1) := WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![1, 0]
    have hsmooth_grad : HasGradientAt (fun z : Euc (2 * 1) => logisticLoss (z i0))
        ((-(1 + Real.exp (v i0))⁻¹) • e0) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd : HasDerivAt logisticLoss (-(1 + Real.exp (v i0))⁻¹) (v i0) := by
        have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-(v i0))) (v i0) := by
          have := (Real.hasDerivAt_exp (-(v i0))).comp (v i0) (hasDerivAt_id _).neg
          simpa using this.const_add 1
        have h2 : HasDerivAt logisticLoss ((1 + Real.exp (-(v i0)))⁻¹ * (-Real.exp (-(v i0)))) (v i0) :=
          show HasDerivAt (Real.log ∘ fun x : ℝ => 1 + Real.exp (-x)) _ (v i0) from
            (Real.hasDerivAt_log (ne_of_gt (show 0 < 1 + Real.exp (-(v i0)) by positivity))).comp (v i0) h1
        have hval : (1 + Real.exp (-(v i0)))⁻¹ * (-Real.exp (-(v i0))) = -(1 + Real.exp (v i0))⁻¹ := by
          have hne : Real.exp (v i0) ≠ 0 := ne_of_gt (Real.exp_pos _)
          rw [Real.exp_neg]; field_simp [hne]; ring
        rwa [hval] at h2
      have hin : HasFDerivAt (fun z : Euc (2 * 1) => z i0) (innerSL ℝ e0) v := by
        have hc : (fun z : Euc (2 * 1) => z i0) = (fun z => innerSL ℝ e0 z) := by
          funext z; simp [e0, PiLp.inner_apply, Fin.sum_univ_two, i0]
        rw [hc]; exact (innerSL ℝ e0).hasFDerivAt
      have hcomp := hd.comp_hasFDerivAt v hin
      have hclm : InnerProductSpace.toDual ℝ (Euc (2 * 1)) ((-(1 + Real.exp (v i0))⁻¹) • e0) =
          (-(1 + Real.exp (v i0))⁻¹) • innerSL ℝ e0 := by
        apply ContinuousLinearMap.ext; intro z
        simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [hclm]; exact hcomp
    have hg : HasGradientAt (reluLayerLoss dims hOut W l0 X y logisticLoss)
        ((-(1 + Real.exp (v i0))⁻¹) • e0) v := hsmooth_grad.congr_of_eventuallyEq hev
    rw [hg.gradient]
    ext i; fin_cases i <;> simp [e0]
  have hinv : ∀ t : ℕ, 1 ≤ w t i0 ∧ w t i1 = -1 ∧
      w (t + 1) i0 = w t i0 + η * (1 + Real.exp (w t i0))⁻¹ := by
    intro t
    induction t with
    | zero =>
      have hw0_0 : w0 i0 = 1 := rfl
      have hw0_1 : w0 i1 = -1 := rfl
      have hg0 := hgrad_local w0 (by rw [hw0_0]; norm_num) (by rw [hw0_1]; norm_num)
      refine ⟨by change (1 : ℝ) ≤ w0 i0; rw [hw0_0], by change w0 i1 = -1; exact hw0_1, ?_⟩
      have hstep : w 1 = w0 - η • (WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![-(1 + Real.exp (w0 i0))⁻¹, 0] : Euc (2 * 1)) := by
        exact congrArg (fun g => w0 - η • g) hg0
      rw [hstep]
      change w0 i0 - η * (-(1 + Real.exp (w0 i0))⁻¹) = w0 i0 + η * (1 + Real.exp (w0 i0))⁻¹
      ring
    | succ t ih =>
      have h0_next : 1 ≤ w (t + 1) i0 := by
        rw [ih.2.2]; linarith [mul_pos hηp (inv_pos.mpr (show 0 < 1 + Real.exp (w t i0) by positivity))]
      have h1_next : w (t + 1) i1 = -1 := by
        have hg := hgrad_local (w t) (by linarith [ih.1]) (by linarith [ih.2.1])
        have hstep : w (t + 1) = w t - η • (WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![-(1 + Real.exp (w t i0))⁻¹, 0] : Euc (2 * 1)) := by
          exact congrArg (fun g => w t - η • g) hg
        rw [hstep]
        change w t i1 - η * 0 = -1
        rw [mul_zero, sub_zero, ih.2.1]
      have hgt := hgrad_local (w (t + 1)) (by linarith) (by linarith)
      refine ⟨h0_next, h1_next, ?_⟩
      have hstep : w (t + 2) = w (t + 1) - η • (WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![-(1 + Real.exp (w (t + 1) i0))⁻¹, 0] : Euc (2 * 1)) := by
        exact congrArg (fun g => w (t + 1) - η • g) hgt
      rw [hstep]; simp [i0]
  have hdiv : Tendsto (fun t : ℕ => w t i0) atTop atTop := by
    have hmono : Monotone (fun t : ℕ => w t i0) := monotone_nat_of_le_succ (fun t => by
      rw [(hinv t).2.2]; linarith [mul_pos hηp (inv_pos.mpr (show 0 < 1 + Real.exp (w t i0) by positivity))])
    rw [Filter.tendsto_atTop_atTop]; intro M
    by_contra hnot; push Not at hnot
    have hbdd : ∀ t : ℕ, w t i0 < M := fun t => by
      by_contra hge; push Not at hge
      obtain ⟨s, hs, hlt⟩ := hnot t
      linarith [hmono hs]
    set δ := η * (1 + Real.exp M)⁻¹
    have hδ : 0 < δ := mul_pos hηp (inv_pos.mpr (by positivity))
    have hgrow : ∀ t : ℕ, 1 + (t : ℝ) * δ ≤ w t i0 := by
      intro t; induction t with
      | zero => simp [(hinv 0).1]
      | succ t ih =>
        rw [(hinv t).2.2]
        have hstep : δ ≤ η * (1 + Real.exp (w t i0))⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hηp)
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          linarith [Real.exp_le_exp.mpr (le_of_lt (hbdd t))]
        push_cast; linarith
    obtain ⟨t, ht⟩ := exists_nat_gt ((M - 1) / δ)
    have := (div_lt_iff₀ hδ).mp ht
    linarith [hgrow t, hbdd t]
  have hloss0 : Tendsto (fun t : ℕ => reluLayerLoss dims hOut W l0 X y logisticLoss (w t)) atTop (𝓝 0) := by
    have heq : (fun t : ℕ => reluLayerLoss dims hOut W l0 X y logisticLoss (w t)) =
        (fun t : ℕ => logisticLoss (w t i0)) := by
      funext t; rw [hloss_eq (w t), max_eq_left (by linarith [(hinv t).1]), max_eq_right (by linarith [(hinv t).2.1]), add_zero]
    rw [heq]; exact logisticLoss_valid.2.2.2.2.1.comp hdiv
  have hnoswitch : ∃ t0 : ℕ, ∀ n : Fin 1, ∀ j : Fin 2, l0.1 ≤ j.1 → ∀ i : Fin (dims j.succ),
      ∀ t : ℕ, t0 < t →
        let W_t := fun r => if h : r = l0 then h ▸ w t else W r
        let W_0 := fun r => if h : r = l0 then h ▸ w (t0 + 1) else W r
        (0 < reluPreAct dims W_0 (X n) j i → 0 < reluPreAct dims W_t (X n) j i) ∧
        (reluPreAct dims W_0 (X n) j i < 0 → reluPreAct dims W_t (X n) j i < 0) := by
    refine ⟨0, fun n j _ i t _ => ?_⟩
    fin_cases n; fin_cases j
    · fin_cases i
      · have h0t : reluPreAct dims (fun r => if h : r = l0 then h ▸ w t else W r) (X 0) ⟨0, by decide⟩ ⟨0, by decide⟩ = w t i0 := by
          change ∑ r : Fin 1, w t ⟨0 * 1 + r.1, by have := r.2; omega⟩ * (X 0 r) = w t i0
          rw [Fin.sum_univ_one]; change w t i0 * 1 = w t i0; exact mul_one _
        have h01 : reluPreAct dims (fun r => if h : r = l0 then h ▸ w 1 else W r) (X 0) ⟨0, by decide⟩ ⟨0, by decide⟩ = w 1 i0 := by
          change ∑ r : Fin 1, w 1 ⟨0 * 1 + r.1, by have := r.2; omega⟩ * (X 0 r) = w 1 i0
          rw [Fin.sum_univ_one]; change w 1 i0 * 1 = w 1 i0; exact mul_one _
        dsimp only; rw [h0t, h01]
        exact ⟨fun _ => by linarith [(hinv t).1], fun h => by linarith [(hinv 1).1]⟩
      · have h1t : reluPreAct dims (fun r => if h : r = l0 then h ▸ w t else W r) (X 0) ⟨0, by decide⟩ ⟨1, by decide⟩ = w t i1 := by
          change ∑ r : Fin 1, w t ⟨1 * 1 + r.1, by have := r.2; omega⟩ * (X 0 r) = w t i1
          rw [Fin.sum_univ_one]; change w t i1 * 1 = w t i1; exact mul_one _
        have h11 : reluPreAct dims (fun r => if h : r = l0 then h ▸ w 1 else W r) (X 0) ⟨0, by decide⟩ ⟨1, by decide⟩ = w 1 i1 := by
          change ∑ r : Fin 1, w 1 ⟨1 * 1 + r.1, by have := r.2; omega⟩ * (X 0 r) = w 1 i1
          rw [Fin.sum_univ_one]; change w 1 i1 * 1 = w 1 i1; exact mul_one _
        dsimp only; rw [h1t, h11]
        exact ⟨fun h => by linarith [(hinv 1).2.1], fun _ => by linarith [(hinv t).2.1]⟩
    · fin_cases i
      have h2t : reluPreAct dims (fun r => if h : r = l0 then h ▸ w t else W r) (X 0) ⟨1, by decide⟩ ⟨0, by decide⟩ = w t i0 := by
        change ∑ j : Fin 2, ones2 ⟨0 * 2 + j.1, by have := j.2; omega⟩ * max (∑ r : Fin 1, w t ⟨j.1 * 1 + r.1, by have := j.2; have := r.2; omega⟩ * (X 0 r)) 0 = w t i0
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
        have h0 : 0 ≤ w t 0 := by change 0 ≤ w t i0; linarith [(hinv t).1]
        have h1 : w t 1 ≤ 0 := by change w t i1 ≤ 0; linarith [(hinv t).2.1]
        change 1 * max (w t 0 * 1) 0 + 1 * max (w t 1 * 1) 0 = w t 0
        simp only [one_mul, mul_one, max_eq_left h0, max_eq_right h1, add_zero]
      have h21 : reluPreAct dims (fun r => if h : r = l0 then h ▸ w 1 else W r) (X 0) ⟨1, by decide⟩ ⟨0, by decide⟩ = w 1 i0 := by
        change ∑ j : Fin 2, ones2 ⟨0 * 2 + j.1, by have := j.2; omega⟩ * max (∑ r : Fin 1, w 1 ⟨j.1 * 1 + r.1, by have := j.2; have := r.2; omega⟩ * (X 0 r)) 0 = w 1 i0
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
        have h0 : 0 ≤ w 1 0 := by change 0 ≤ w 1 i0; linarith [(hinv 1).1]
        have h1 : w 1 1 ≤ 0 := by change w 1 i1 ≤ 0; linarith [(hinv 1).2.1]
        change 1 * max (w 1 0 * 1) 0 + 1 * max (w 1 1 * 1) 0 = w 1 0
        simp only [one_mul, mul_one, max_eq_left h0, max_eq_right h1, add_zero]
      dsimp only; rw [h2t, h21]
      exact ⟨fun _ => by linarith [(hinv t).1], fun h => by linarith [(hinv 1).1]⟩
  obtain ⟨wHat, hfeas, hmin, htend⟩ := hclaim η hηp hηlt hloss0 hnoswitch
  have hfeas_eq : 1 ≤ max (wHat i0) 0 + max (wHat i1) 0 := by
    have := hfeas 0
    rw [show y 0 = 1 from rfl, one_mul, hnet_eq wHat] at this
    exact this
  let vStar : Euc (2 * 1) := WithLp.equiv 2 (Fin (2 * 1) → ℝ) |>.symm ![1 / 2, 1 / 2]
  have hvStar_feas : ∀ n : Fin 1, 1 ≤ y n * reluNetScalar dims hOut W l0 vStar (X n) := by
    intro n; fin_cases n
    change 1 ≤ 1 * reluNetScalar dims hOut W l0 vStar (X 0)
    rw [one_mul, hnet_eq vStar]; simp [vStar, i0, i1]; norm_num
  have hnorm_le : ‖wHat‖ ^ 2 ≤ 1 / 2 := by
    have h1 := hmin vStar hvStar_feas
    have hv_sq : ‖vStar‖ ^ 2 = 1 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [vStar]; norm_num
    change ‖wHat‖ ^ 2 ≤ ‖vStar‖ ^ 2 at h1
    linarith
  have hwHat_sq : ‖wHat‖ ^ 2 = wHat i0 ^ 2 + wHat i1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 2, ‖wHat i‖ ^ 2 = wHat i0 ^ 2 + wHat i1 ^ 2
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; rfl
  set a := max (wHat i0) 0; set b := max (wHat i1) 0
  have ha_le : a ^ 2 ≤ wHat i0 ^ 2 := by
    by_cases h0 : 0 ≤ wHat i0
    · simp [a, max_eq_left h0]
    · simp [a, max_eq_right (le_of_not_ge h0), sq_nonneg]
  have hb_le : b ^ 2 ≤ wHat i1 ^ 2 := by
    by_cases h0 : 0 ≤ wHat i1
    · simp [b, max_eq_left h0]
    · simp [b, max_eq_right (le_of_not_ge h0), sq_nonneg]
  have hb_eq : b = 1 / 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
  have hw1_pos : wHat i1 = 1 / 2 := by
    by_contra hne
    have : wHat i1 < 0 := by
      by_contra hnn; push Not at hnn
      exact hne (by simpa [b, max_eq_left hnn] using hb_eq)
    simp [b, max_eq_right (le_of_lt this)] at hb_eq
  have hlim_pos : 0 < ((‖wHat‖)⁻¹ • wHat) i1 := by
    change 0 < (‖wHat‖)⁻¹ * wHat i1
    rw [hw1_pos]
    have hwn : 0 < ‖wHat‖ := norm_pos_iff.mpr (fun hz => by
      have : (0 : ℝ) = 1 / 2 := by rw [← hw1_pos, hz]; rfl
      norm_num at this)
    exact mul_pos (inv_pos.mpr hwn) (by norm_num)
  have hcoord : Tendsto (fun t : ℕ => ((‖w t‖)⁻¹ • w t) i1) atTop (𝓝 (((‖wHat‖)⁻¹ • wHat) i1)) :=
    ((EuclideanSpace.proj i1).continuous.tendsto _).comp htend
  have hcoord0 : Tendsto (fun t : ℕ => ((‖w t‖)⁻¹ • w t) i1) atTop (𝓝 0) := by
    have hnorm_inf : Tendsto (fun t : ℕ => ‖w t‖) atTop atTop :=
      tendsto_atTop_mono (fun t => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w t) i0)) hdiv
    have heq : (fun t : ℕ => ((‖w t‖)⁻¹ • w t) i1) = (fun t : ℕ => -(‖w t‖)⁻¹) := by
      funext t; simp [(hinv t).2.1]
    rw [heq]; simpa using (tendsto_inv_atTop_zero.comp hnorm_inf).neg
  linarith [tendsto_nhds_unique hcoord hcoord0]


-- =========================================================================
-- Part 3 Proofs: Lemma 12 (claim_11), Lemma 11 (claim_10),
-- Theorem 9 (claim_8), Theorem 4 (claim_3)
-- =========================================================================

private lemma mvPoly_zero_measure_zero :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      MeasureTheory.volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hc : p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
      rw [MvPolynomial.eq_C_of_isEmpty p]; simp
    have hne : MvPolynomial.eval 0 p ≠ 0 := fun h0 => hp (by rw [hc, h0, map_zero])
    have hemp : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim x 0]
    simp [hemp]
  | succ n ih =>
    intro p hp
    let q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p
    have hq_ne : q ≠ 0 := fun h0 => hp ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [q] using h0))
    have hE_zero : MeasureTheory.volume {y : Fin n → ℝ | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
      ih q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let f : ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) := (MeasurableEquiv.prodComm).trans e.symm
    have hmp_f : MeasureTheory.MeasurePreserving f MeasureTheory.volume MeasureTheory.volume :=
      hmp.symm.comp MeasureTheory.Measure.measurePreserving_swap
    have hcons_eq : ∀ z : (Fin n → ℝ) × ℝ, f z = Fin.cons z.2 z.1 := fun z => by
      change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (z.2, z.1) = Fin.cons z.2 z.1
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 z.2 z.1 = Fin.cons z.2 z.1
      rw [Fin.insertNth_zero]; rfl
    have hmeas_ne : MeasurableSet {z : (Fin n → ℝ) × ℝ | MvPolynomial.eval (f z) p ≠ 0} := by
      have hfeq : (fun z : (Fin n → ℝ) × ℝ => MvPolynomial.eval (f z) p) = (fun z => MvPolynomial.eval (Fin.cons z.2 z.1) p) :=
        funext (fun z => congrArg (fun x => MvPolynomial.eval x p) (hcons_eq z))
      have hcont : Continuous (fun z : (Fin n → ℝ) × ℝ => MvPolynomial.eval (f z) p) := by
        rw [hfeq]; exact (MvPolynomial.continuous_eval p).comp (continuous_pi (fun i => Fin.cases continuous_snd (fun j => (continuous_apply j).comp continuous_fst) i))
      exact (isOpen_ne_fun hcont continuous_const).measurableSet
    have hae_prod : ∀ᵐ z : (Fin n → ℝ) × ℝ ∂MeasureTheory.volume, MvPolynomial.eval (f z) p ≠ 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas_ne]
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hE_zero] with y hy
      let py : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hpy_ne : py ≠ 0 := fun h0 => by
        have hc := congrArg (fun g : Polynomial ℝ => g.coeff q.natDegree) h0
        simp only [py, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hc
        exact hy hc
      have hfin : {t : ℝ | Polynomial.eval t py = 0}.Finite := py.finite_setOf_isRoot hpy_ne
      refine (MeasureTheory.ae_iff).mpr ?_
      have hsub : {t : ℝ | ¬ MvPolynomial.eval (f (y, t)) p ≠ 0} = {t : ℝ | Polynomial.eval t py = 0} := by
        ext t; simp only [Set.mem_setOf_eq, not_not, f, MeasurableEquiv.trans_apply, e, py, q]
        have hcons : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, y) = Fin.cons t y :=
          hcons_eq (y, t)
        change MvPolynomial.eval ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, y)) p = 0 ↔ _
        rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
      rw [hsub]; exact hfin.measure_zero MeasureTheory.volume
    have hpre : MeasureTheory.volume (f ⁻¹' {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0}) = 0 := by
      simpa [MeasureTheory.ae_iff] using hae_prod
    have hS_meas : MeasurableSet {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).measurableSet
    rw [← hmp_f.measure_preimage hS_meas.nullMeasurableSet]
    exact hpre

private lemma euc_dataset_measure_zero {N d : ℕ} (p : MvPolynomial (Fin N × Fin d) ℝ) (hp : p ≠ 0) :
    MeasureTheory.volume {X : Fin N → Euc d | MvPolynomial.eval (fun q : Fin N × Fin d => X q.1 q.2) p = 0} = 0 := by
  let eq1 : (Fin N → Euc d) ≃ᵐ (Fin N → Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ : Fin N => (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
  let eq2 : (Fin N → Fin d → ℝ) ≃ᵐ (Fin N × Fin d → ℝ) :=
    (MeasurableEquiv.curry (Fin N) (Fin d) ℝ).symm
  let eq3 : (Fin N × Fin d → ℝ) ≃ᵐ (Fin (N * d) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv
  let eqv_euc : (Fin N → Euc d) ≃ᵐ (Fin (N * d) → ℝ) := eq1.trans (eq2.trans eq3)
  have hmp1 : MeasureTheory.MeasurePreserving eq1 MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ => EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have hmp2 : MeasureTheory.MeasurePreserving eq2 MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨eq2.measurable, ?_⟩
    symm
    refine MeasureTheory.Measure.pi_eq (fun s hs => ?_)
    rw [MeasureTheory.Measure.map_apply eq2.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eq2 ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun n : Fin N => Set.pi Set.univ (fun i : Fin d => s (n, i))) := by
      ext X; simp [eq2, MeasurableEquiv.curry]
    rw [hpre]
    calc MeasureTheory.volume (Set.pi Set.univ (fun n : Fin N => Set.pi Set.univ (fun i : Fin d => s (n, i))))
        = ∏ n : Fin N, MeasureTheory.volume (Set.pi Set.univ (fun i : Fin d => s (n, i))) :=
            MeasureTheory.Measure.pi_pi _ _
      _ = ∏ n : Fin N, ∏ i : Fin d, MeasureTheory.volume (s (n, i)) :=
            Finset.prod_congr rfl (fun n _ => MeasureTheory.Measure.pi_pi _ _)
      _ = ∏ q : Fin N × Fin d, MeasureTheory.volume (s q) := (Fintype.prod_prod_type (fun q => MeasureTheory.volume (s q))).symm
  have hmp3 : MeasureTheory.MeasurePreserving eq3 MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨eq3.measurable, ?_⟩
    symm
    refine MeasureTheory.Measure.pi_eq (fun s hs => ?_)
    rw [MeasureTheory.Measure.map_apply eq3.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eq3 ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun q : Fin N × Fin d => s (finProdFinEquiv q)) := by
      ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eq3]
      constructor
      · intro h q; have hq := h (finProdFinEquiv q); simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using hq
      · intro h i
        have hi := h (finProdFinEquiv.symm i)
        have h' : f (finProdFinEquiv.symm i) ∈ s (finProdFinEquiv (finProdFinEquiv.symm i)) := hi
        rw [finProdFinEquiv.apply_symm_apply] at h'
        simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using h'
    rw [hpre]
    have hpi : (MeasureTheory.volume : MeasureTheory.Measure (Fin N × Fin d → ℝ)) (Set.pi Set.univ (fun q : Fin N × Fin d => s (finProdFinEquiv q))) =
        ∏ q : Fin N × Fin d, MeasureTheory.volume (s (finProdFinEquiv q)) := MeasureTheory.Measure.pi_pi _ _
    rw [hpi]; exact Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)
  have hmp : MeasureTheory.MeasurePreserving eqv_euc MeasureTheory.volume MeasureTheory.volume :=
    (hmp3.comp hmp2).comp hmp1
  let p' : MvPolynomial (Fin (N * d)) ℝ := MvPolynomial.rename finProdFinEquiv p
  have hp' : p' ≠ 0 := fun h0 => hp (by
    have := congrArg (MvPolynomial.rename finProdFinEquiv.symm) h0
    simpa [p', MvPolynomial.rename_rename] using this)
  have hzero := mvPoly_zero_measure_zero (N * d) p' hp'
  have hS_meas : MeasurableSet {z : Fin (N * d) → ℝ | MvPolynomial.eval z p' = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval p') continuous_const).measurableSet
  have hpre : {X : Fin N → Euc d | MvPolynomial.eval (fun q : Fin N × Fin d => X q.1 q.2) p = 0} =
      eqv_euc ⁻¹' {z : Fin (N * d) → ℝ | MvPolynomial.eval z p' = 0} := by
    ext X; simp only [Set.mem_setOf_eq, Set.mem_preimage, p', MvPolynomial.eval_rename]
    have hfun : (fun q : Fin N × Fin d => X q.1 q.2) = (eqv_euc X) ∘ finProdFinEquiv := by
      funext q
      change X q.1 q.2 = eq3 (eq2 (eq1 X)) (finProdFinEquiv q)
      have he3 : eq3 (eq2 (eq1 X)) (finProdFinEquiv q) = eq2 (eq1 X) (finProdFinEquiv.symm (finProdFinEquiv q)) := by
        simp [eq3, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [he3, finProdFinEquiv.symm_apply_apply]; rfl
    rw [hfun]
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  exact hzero

private lemma generic_kkt_ae (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ∀ᵐ X : Fin N → Euc d ∂MeasureTheory.volume,
      isLinSep X →
      ∃ wHat : Euc d, isMaxMargin X wHat ∧
      ∃ α : Fin N → ℝ, isKKTAlpha X wHat α ∧
        (∀ α' : Fin N → ℝ, isKKTAlpha X wHat α' → α' = α) ∧
        (∀ n ∈ supportFinset X wHat, 0 < α n) ∧
        (supportFinset X wHat).card ≤ d ∧
        LinearIndependent ℝ (fun n : supportFinset X wHat => X n.1) := by
  -- 1. Bad set for affine dependence of d+1 points
  let varX : Fin N → Fin d → MvPolynomial (Fin N × Fin d) ℝ := fun n i => MvPolynomial.X (n, i)
  let badAff : (Fin (d + 1) ↪ Fin N) → Set (Fin N → Euc d) := fun f =>
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin N × Fin d) ℝ) :=
      fun i j => if hj : j.1 < d then varX (f i) ⟨j.1, hj⟩ else 1
    {X | MvPolynomial.eval (fun q => X q.1 q.2) M.det = 0}
  have hbadAff : ∀ f : Fin (d + 1) ↪ Fin N, MeasureTheory.volume (badAff f) = 0 := by
    intro f
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin N × Fin d) ℝ) :=
      fun i j => if hj : j.1 < d then varX (f i) ⟨j.1, hj⟩ else 1
    apply euc_dataset_measure_zero M.det
    intro h0
    let val : Fin N × Fin d → ℝ := fun q =>
      if ∃ i : Fin (d + 1), f i = q.1 ∧ i.1 = q.2.1 + 1 then 1 else 0
    have hev := congrArg (MvPolynomial.eval val) h0
    simp only [map_zero, Matrix.det_apply] at hev
    -- Compute eval val M: row 0 = (0,...,0,1), row i+1 = e_i + last col 1
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (MvPolynomial.eval val).mapMatrix M
    have hA_det : A.det = 0 := by
      have := congrArg (MvPolynomial.eval val) h0
      rw [RingHom.map_det] at this
      simpa [A] using this
    have hA_inj : Function.Injective A.mulVec := by
      intro u v huv
      have hsub : A.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have hlast : (u - v) ⟨d, Nat.lt_succ_self d⟩ = 0 := by
        have hr := congrFun hsub ⟨0, Nat.succ_pos d⟩
        simp only [Matrix.mulVec, dotProduct, A, RingHom.mapMatrix_apply, Matrix.map_apply, M,
          Pi.zero_apply] at hr
        rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩] at hr
        · change (MvPolynomial.eval val (if hj : d < d then varX (f ⟨0, Nat.succ_pos d⟩) ⟨d, hj⟩ else 1)) * (u - v) ⟨d, Nat.lt_succ_self d⟩ = 0 at hr
          simp only [lt_irrefl, ↓reduceDIte, map_one, one_mul] at hr; exact hr
        · intro j _ hjd
          have hjlt : j.1 < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hjd (Fin.ext h))
          have hf0 : val (f ⟨0, Nat.succ_pos d⟩, ⟨j.1, hjlt⟩) = 0 := by
            simp only [val, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
            intro i hfi hi
            have hval : i.1 = 0 := congrArg Fin.val (f.injective hfi)
            omega
          change (MvPolynomial.eval val (if hj : j.1 < d then varX (f ⟨0, Nat.succ_pos d⟩) ⟨j.1, hj⟩ else 1)) * (u - v) j = 0
          rw [dif_pos hjlt]; simp only [varX, MvPolynomial.eval_X, mul_eq_zero]
          exact Or.inl hf0
        · intro h; exact absurd (Finset.mem_univ _) h
      ext j
      by_cases hjd : j.1 < d
      · have hr := congrFun hsub ⟨j.1 + 1, Nat.succ_lt_succ hjd⟩
        simp only [Matrix.mulVec, dotProduct, A, RingHom.mapMatrix_apply, Matrix.map_apply, M,
          Pi.zero_apply] at hr
        rw [Finset.sum_eq_single j] at hr
        · have hf1 : val (f ⟨j.1 + 1, Nat.succ_lt_succ hjd⟩, ⟨j.1, hjd⟩) = 1 := by
            simp only [val, ite_eq_left_iff, not_exists, not_and]
            intro hall; exact absurd rfl (hall ⟨j.1 + 1, Nat.succ_lt_succ hjd⟩ rfl)
          change (MvPolynomial.eval val (if hj : j.1 < d then varX (f ⟨j.1 + 1, Nat.succ_lt_succ hjd⟩) ⟨j.1, hj⟩ else 1)) * (u - v) j = 0 at hr
          rw [dif_pos hjd] at hr
          simp only [varX, MvPolynomial.eval_X, hf1, one_mul] at hr; exact sub_eq_zero.mp hr
        · intro k _ hkj
          by_cases hkd : k.1 < d
          · have hf0 : val (f ⟨j.1 + 1, Nat.succ_lt_succ hjd⟩, ⟨k.1, hkd⟩) = 0 := by
              simp only [val, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
              intro i hfi hi
              have hval : i.1 = j.1 + 1 := congrArg Fin.val (f.injective hfi)
              have hkeq : k.1 = j.1 := by omega
              exact absurd (Fin.ext hkeq) hkj
            change (MvPolynomial.eval val (if hj : k.1 < d then varX (f ⟨j.1 + 1, Nat.succ_lt_succ hjd⟩) ⟨k.1, hj⟩ else 1)) * (u - v) k = 0
            rw [dif_pos hkd]; simp [varX, hf0]
          · have hke : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := k.2; dsimp; omega)
            rw [hke, hlast, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hje : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := j.2; dsimp; omega)
        rw [hje]; exact sub_eq_zero.mp hlast
    have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hA_inj)
    exact hunit.ne_zero hA_det
  -- 2. Bad set for singular Gram matrix X_S^T X_S (|S| ≤ d)
  let gramPoly : (S : {S : Finset (Fin N) // S.card ≤ d}) →
      Matrix S.1 S.1 (MvPolynomial (Fin N × Fin d) ℝ) := fun S i j =>
    ∑ r : Fin d, varX i.1 r * varX j.1 r
  let badGram : {S : Finset (Fin N) // S.card ≤ d} → Set (Fin N → Euc d) := fun S =>
    {X | MvPolynomial.eval (fun q => X q.1 q.2) (gramPoly S).det = 0}
  have hbadGram : ∀ S : {S : Finset (Fin N) // S.card ≤ d}, MeasureTheory.volume (badGram S) = 0 := by
    intro S
    apply euc_dataset_measure_zero (gramPoly S).det
    intro h0
    let emb := Fintype.equivFinOfCardEq (show Fintype.card S.1 = S.1.card by simp)
    let val : Fin N × Fin d → ℝ := fun q =>
      if hq : q.1 ∈ S.1 then if (emb ⟨q.1, hq⟩).1 = q.2.1 then 1 else 0 else 0
    have hA_det : ((MvPolynomial.eval val).mapMatrix (gramPoly S)).det = 0 := by
      have := congrArg (MvPolynomial.eval val) h0
      rw [RingHom.map_det] at this; simpa using this
    have hA_eq : (MvPolynomial.eval val).mapMatrix (gramPoly S) = (1 : Matrix S.1 S.1 ℝ) := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      change MvPolynomial.eval val (∑ r : Fin d, varX i.1 r * varX j.1 r) = (1 : Matrix S.1 S.1 ℝ) i j
      simp only [map_sum, map_mul, varX, MvPolynomial.eval_X, val, i.2, j.2, ↓reduceDIte, Matrix.one_apply]
      let ri : Fin d := ⟨(emb i).1, lt_of_lt_of_le (emb i).2 S.2⟩
      rw [Finset.sum_eq_single ri]
      · by_cases hij : i = j
        · subst hij; simp [ri]
        · have hne : (emb i).1 ≠ (emb j).1 := fun h => hij (emb.injective (Fin.ext h))
          simp [ri, hij, Ne.symm hne]
      · intro r _ hr
        have hne : (emb i).1 ≠ r.1 := fun h => hr (Fin.ext (by simp [ri, h]))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ ri) h
    rw [hA_eq, Matrix.det_one] at hA_det
    exact one_ne_zero hA_det
  -- 3. Bad set for zero Cramer numerator on S (|S| ≤ d)
  let badCram : (S : {S : Finset (Fin N) // S.card ≤ d}) → S.1 → Set (Fin N → Euc d) := fun S j =>
    {X | MvPolynomial.eval (fun q => X q.1 q.2) ((gramPoly S).updateCol j (fun _ => 1)).det = 0}
  have hbadCram : ∀ S j, MeasureTheory.volume (badCram S j) = 0 := by
    intro S j
    apply euc_dataset_measure_zero ((gramPoly S).updateCol j (fun _ => 1)).det
    intro h0
    let emb := Fintype.equivFinOfCardEq (show Fintype.card S.1 = S.1.card by simp)
    let val : Fin N × Fin d → ℝ := fun q =>
      if hq : q.1 ∈ S.1 then if (emb ⟨q.1, hq⟩).1 = q.2.1 then 1 else 0 else 0
    have hA_det : ((MvPolynomial.eval val).mapMatrix ((gramPoly S).updateCol j (fun _ => 1))).det = 0 := by
      have := congrArg (MvPolynomial.eval val) h0
      rw [RingHom.map_det] at this; simpa using this
    have hA_eq : (MvPolynomial.eval val).mapMatrix (gramPoly S) = (1 : Matrix S.1 S.1 ℝ) := by
      ext i k
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      change MvPolynomial.eval val (∑ r : Fin d, varX i.1 r * varX k.1 r) = (1 : Matrix S.1 S.1 ℝ) i k
      simp only [map_sum, map_mul, varX, MvPolynomial.eval_X, val, i.2, k.2, ↓reduceDIte, Matrix.one_apply]
      let ri : Fin d := ⟨(emb i).1, lt_of_lt_of_le (emb i).2 S.2⟩
      rw [Finset.sum_eq_single ri]
      · by_cases hik : i = k
        · subst hik; simp [ri]
        · have hne : (emb i).1 ≠ (emb k).1 := fun h => hik (emb.injective (Fin.ext h))
          simp [ri, hik, Ne.symm hne]
      · intro r _ hr
        have hne : (emb i).1 ≠ r.1 := fun h => hr (Fin.ext (by simp [ri, h]))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ ri) h
    have hcram_eq : (MvPolynomial.eval val).mapMatrix ((gramPoly S).updateCol j (fun _ => 1)) =
        (1 : Matrix S.1 S.1 ℝ).updateCol j (fun _ => 1) := by
      ext i k; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply]
      split_ifs with h
      · simp only [map_one]
      · exact congrFun (congrFun hA_eq i) k
    rw [hcram_eq] at hA_det
    have hcram := Matrix.cramer_apply (1 : Matrix S.1 S.1 ℝ) (fun _ => 1) j
    rw [Matrix.cramer_one] at hcram
    have : ((1 : Matrix S.1 S.1 ℝ).updateCol j (fun _ => 1)).det = 1 := by
      simpa using hcram.symm
    linarith
  have hbad_all : MeasureTheory.volume
      ((⋃ f, badAff f) ∪ (⋃ S, badGram S) ∪ (⋃ S, ⋃ j : S.1, badCram S j)) = 0 := by
    apply MeasureTheory.measure_union_null
    · apply MeasureTheory.measure_union_null
      · exact MeasureTheory.measure_iUnion_null hbadAff
      · exact MeasureTheory.measure_iUnion_null hbadGram
    · exact MeasureTheory.measure_iUnion_null (fun S => MeasureTheory.measure_iUnion_null (hbadCram S))
  filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hbad_all] with X hX hsep
  have hnotAff : ∀ f : Fin (d + 1) ↪ Fin N, X ∉ badAff f := fun f hf =>
    hX (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨f, hf⟩)))
  have hnotGram : ∀ S : {S : Finset (Fin N) // S.card ≤ d}, X ∉ badGram S := fun S hS =>
    hX (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨S, hS⟩)))
  have hnotCram : ∀ S : {S : Finset (Fin N) // S.card ≤ d}, ∀ j : S.1, X ∉ badCram S j := fun S j hC =>
    hX (Or.inr (Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨j, hC⟩⟩))
  obtain ⟨wHat, hwHat⟩ := exists_maxMarginSub (S := Finset.univ) (by
    obtain ⟨ws, hws⟩ := hsep; exact ⟨ws, fun n _ => hws n⟩)
  have hMM : isMaxMargin X wHat := ⟨fun n => hwHat.1 n (Finset.mem_univ n), fun w hw => hwHat.2 w (fun n _ => hw n)⟩
  set S := supportFinset X wHat
  have hScard : S.card ≤ d := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hcardT : Fintype.card T = d + 1 := by simpa using hTcard
    let eT : T ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcardT
    let f : Fin (d + 1) ↪ Fin N :=
      ⟨fun i => (eT.symm i).1, fun a b hab => eT.symm.injective (Subtype.ext hab)⟩
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun i j => if hj : j.1 < d then X (f i) ⟨j.1, hj⟩ else 1
    let u : Fin (d + 1) → ℝ := fun j => if hj : j.1 < d then wHat ⟨j.1, hj⟩ else -1
    have hu_ne : u ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨d, Nat.lt_succ_self d⟩
      simp [u] at this
    have hAu : A.mulVec u = 0 := by
      ext i
      have hfiS : f i ∈ S := hTS (eT.symm i).2
      have hmargin : inner ℝ wHat (X (f i)) = 1 := (Finset.mem_filter.mp hfiS).2
      simp only [Matrix.mulVec, dotProduct, A, u, Pi.zero_apply]
      have hsplit : ∑ j : Fin (d + 1), (if hj : j.1 < d then X (f i) ⟨j.1, hj⟩ else 1) * (if hj : j.1 < d then wHat ⟨j.1, hj⟩ else -1) =
          (∑ r : Fin d, X (f i) r * wHat r) - 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl]; ring
      rw [hsplit]
      have hdot : ∑ r : Fin d, X (f i) r * wHat r = inner ℝ wHat (X (f i)) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      linarith
    have hdet_ne : A.det ≠ 0 := by
      intro h0; apply hnotAff f
      let Mf : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin N × Fin d) ℝ) :=
        fun i j => if hj : j.1 < d then varX (f i) ⟨j.1, hj⟩ else 1
      have hmap : (MvPolynomial.eval (fun q => X q.1 q.2)).mapMatrix Mf = A := by
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply]
        dsimp only [Mf, A, varX]
        split_ifs <;> simp
      show MvPolynomial.eval (fun q => X q.1 q.2) Mf.det = 0
      rw [RingHom.map_det, hmap]; exact h0
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet_ne)
    exact hu_ne (Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hAu, Matrix.mulVec_zero]))
  let G : Matrix S S ℝ := fun i j => inner ℝ (X i.1) (X j.1)
  have hG_eq : (MvPolynomial.eval (fun q => X q.1 q.2)).mapMatrix (gramPoly ⟨S, hScard⟩) = G := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    change MvPolynomial.eval (fun q => X q.1 q.2) (∑ r : Fin d, varX i.1 r * varX j.1 r) = inner ℝ (X i.1) (X j.1)
    simp only [map_sum, map_mul, varX, MvPolynomial.eval_X, PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)
  have hG_det_ne : G.det ≠ 0 := by
    intro h0; apply hnotGram ⟨S, hScard⟩
    change MvPolynomial.eval (fun q => X q.1 q.2) (gramPoly ⟨S, hScard⟩).det = 0
    rwa [RingHom.map_det, hG_eq]
  have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (Ne.isUnit hG_det_ne)
  obtain ⟨α, hα_nn, hα_sup, hα_eq⟩ := maxMarginSub_kkt hwHat
  have hSeq_eq : Finset.univ.filter (fun n : Fin N => inner ℝ wHat (X n) = 1) = S := rfl
  have hα_kkt : isKKTAlpha X wHat α := by
    refine ⟨hα_eq, fun n => ?_⟩
    by_cases hn : n ∈ S
    · exact Or.inl ⟨hα_nn n, (Finset.mem_filter.mp hn).2⟩
    · refine Or.inr ⟨hα_sup n hn, ?_⟩
      exact lt_of_le_of_ne (hMM.1 n) (fun heq => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq.symm⟩))
  have hmul_eq : ∀ α' : Fin N → ℝ, isKKTAlpha X wHat α' → G.mulVec (fun j : S => α' j.1) = fun _ => 1 := by
    intro α' ⟨hsum', hcond'⟩; ext i
    simp only [Matrix.mulVec, dotProduct, G]
    have h1 : inner ℝ (X i.1) wHat = 1 := by
      rw [real_inner_comm]; exact (Finset.mem_filter.mp i.2).2
    rw [← h1, hsum', inner_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by
      rcases hcond' k with ⟨_, heq⟩ | ⟨h0, _⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩) hk
      · simp [h0])]
    rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl; intro j _
    rw [inner_smul_right]; ring
  have huniq : ∀ α' : Fin N → ℝ, isKKTAlpha X wHat α' → α' = α := by
    intro α' h'
    have hvec : (fun j : S => α' j.1) = (fun j : S => α j.1) :=
      Matrix.mulVec_injective_iff_isUnit.mpr hG_unit ((hmul_eq α' h').trans (hmul_eq α hα_kkt).symm)
    funext n
    by_cases hn : n ∈ S
    · exact congrFun hvec ⟨n, hn⟩
    · have h0' : α' n = 0 := by
        rcases h'.2 n with ⟨_, heq⟩ | ⟨h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩) hn
        · exact h0
      rw [h0', hα_sup n hn]
  have hα_pos : ∀ n ∈ S, 0 < α n := by
    intro n hn
    apply lt_of_le_of_ne (hα_nn n)
    intro hzero
    have hsol : G.mulVec (fun j : S => α j.1) = fun _ => 1 := hmul_eq α hα_kkt
    have hα_cram : G.det * α n = (G.updateCol ⟨n, hn⟩ (fun _ => 1)).det := by
      have h1 : G.mulVec (G.cramer (fun _ => 1)) = G.mulVec (fun j : S => G.det * α j.1) := by
        change G.mulVec (G.cramer (fun _ => 1)) = G.mulVec (G.det • fun j : S => α j.1)
        rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hsol]
      have h2 := Matrix.mulVec_injective_iff_isUnit.mpr hG_unit h1
      have h3 := congrFun h2 ⟨n, hn⟩
      rw [Matrix.cramer_apply] at h3
      exact h3.symm
    have hdet_upd : (G.updateCol ⟨n, hn⟩ (fun _ => 1)).det = 0 := by
      rw [← hα_cram, ← hzero, mul_zero]
    apply hnotCram ⟨S, hScard⟩ ⟨n, hn⟩
    change MvPolynomial.eval (fun q => X q.1 q.2) ((gramPoly ⟨S, hScard⟩).updateCol ⟨n, hn⟩ (fun _ => 1)).det = 0
    rw [RingHom.map_det]
    have hupd_eq : (MvPolynomial.eval (fun q => X q.1 q.2)).mapMatrix
        ((gramPoly ⟨S, hScard⟩).updateCol ⟨n, hn⟩ (fun _ => 1)) = G.updateCol ⟨n, hn⟩ (fun _ => 1) := by
      ext i k; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply]
      split_ifs with h
      · simp
      · exact congrFun (congrFun hG_eq i) k
    rwa [hupd_eq]
  have hli : LinearIndependent ℝ (fun n : S => X n.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hcsum
    have hGc : G.mulVec c = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, G, Pi.zero_apply]
      have h0 : inner ℝ (X i.1) (∑ j : S, c j • X j.1) = 0 := by rw [hcsum, inner_zero_right]
      simpa [inner_sum, inner_smul_right, mul_comm] using h0
    have hc0 : c = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hG_unit (by rw [hGc, Matrix.mulVec_zero])
    exact fun i => congrFun hc0 i
  exact ⟨wHat, hMM, α, hα_kkt, huniq, hα_pos, hScard, hli⟩

theorem prove_claim_11 : claim_11 := by
  intro N d hN hd
  filter_upwards [generic_kkt_ae N d hN hd] with X hX hsep
  obtain ⟨wHat, hMM, α, hα, huniq, hpos, hcard, _⟩ := hX hsep
  exact ⟨wHat, hMM, α, hα, huniq, fun n hn => ne_of_gt (hpos n hn), hcard⟩

-- Elementary helper inequalities for correlation bounds
private lemma log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun s => Real.log (1 + s) - s + s ^ 2 / 2
    have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt f (s ^ 2 / (1 + s)) s := by
      intro s hs
      have hp : 1 + s ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t) - t) ((1 + s)⁻¹ * 1 - 1) s :=
        (show HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + s)⁻¹ * 1) s from
          (Real.hasDerivAt_log hp).comp s ((hasDerivAt_id s).const_add 1)).fun_sub (hasDerivAt_id s)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      have h3 := h1.fun_add h2
      have hval : (1 + s)⁻¹ * 1 - 1 + s = s ^ 2 / (1 + s) := by field_simp [hp]; ring
      rwa [hval] at h3
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_const (y := (1 : ℝ))).add continuous_id).continuousOn.log
          (fun s hs => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Set.mem_Ici.mp hs))))
          |>.sub continuousOn_id |>.add ((continuousOn_id.pow 2).div_const 2)
      · intro s hs
        exact (hd s (le_of_lt (by simpa [interior_Ici] using hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        rw [(hd s hs0).deriv]; positivity
    have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (Set.mem_Ici.mpr hx) hx
    simp [f] at this; linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

private lemma exp_neg_mul_le_one (z : ℝ) : Real.exp (-z) * z ≤ 1 := by
  have h1 : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-z)))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2

private lemma exp_neg_mul_nonneg_le_const {p : ℝ} (hp : 0 < p) (z : ℝ) :
    Real.exp (-p * z) * z ≤ p⁻¹ := by
  have h := exp_neg_mul_le_one (p * z)
  have h1 : Real.exp (-p * z) * (p * z) ≤ 1 := by rwa [show -p * z = -(p * z) by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hp))
  calc Real.exp (-p * z) * z = p⁻¹ * (Real.exp (-p * z) * (p * z)) := by field_simp [ne_of_gt hp]
    _ ≤ p⁻¹ * 1 := h2
    _ = p⁻¹ := mul_one _

private lemma norm_proj_equiv_finset {N d : ℕ} (X : Fin N → Euc d) (S : Finset (Fin N)) :
    let V := Submodule.span ℝ ((fun n => X n) '' (S : Set (Fin N)))
    ∃ c : ℝ, 0 < c ∧ ∀ v : Euc d, c * ‖projVec V v‖ ≤ ∑ n ∈ S, |inner ℝ (X n) v| := by
  intro V
  by_cases hV0 : V = ⊥
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : projVec V v = 0 := (Submodule.mem_bot ℝ).mp (by rw [← hV0]; exact projVec_mem V v)
    simp [this, Finset.sum_nonneg (fun n _ => abs_nonneg (inner ℝ (X n) v))]
  let U : Set (Euc d) := {u : Euc d | u ∈ V ∧ ‖u‖ = 1}
  have hUne : U.Nonempty := by
    obtain ⟨u, huV, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    have hnp : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    exact ⟨(‖u‖)⁻¹ • u, V.smul_mem _ huV, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]⟩
  have hUcomp : IsCompact U := IsCompact.of_isClosed_subset (isCompact_sphere 0 1)
    ((Submodule.isClosed_of_finiteDimensional V).inter (isClosed_eq (continuous_norm : Continuous (fun u : Euc d => ‖u‖)) continuous_const))
    (fun u hu => by simpa [Metric.mem_sphere] using hu.2)
  have hcont : Continuous (fun u : Euc d => ∑ n ∈ S, |inner ℝ (X n) u|) :=
    continuous_sum_finset S (fun n _ => continuous_abs.comp (innerSL ℝ (X n)).continuous)
  obtain ⟨umin, humU, hmin⟩ := hUcomp.exists_isMinOn hUne hcont.continuousOn
  have hc_pos : 0 < ∑ n ∈ S, |inner ℝ (X n) umin| := by
    by_contra hnp; push Not at hnp
    have hz : ∀ n ∈ S, inner ℝ (X n) umin = 0 := fun n hn =>
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)).mp
        (le_antisymm hnp (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) n hn)
    have horth : umin ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp [inner_add_left, ha, hb])
        (fun r a _ ha => by simp [inner_smul_left, ha]) hw
      rintro _ ⟨n, hn, rfl⟩; exact hz n hn
    have : ‖umin‖ = 0 := norm_eq_zero.mpr (inner_self_eq_zero.mp ((Submodule.mem_orthogonal V umin).mp horth umin humU.1))
    linarith [humU.2]
  refine ⟨∑ n ∈ S, |inner ℝ (X n) umin|, hc_pos, fun v => ?_⟩
  set p := projVec V v
  have hsum_eq : ∑ n ∈ S, |inner ℝ (X n) p| = ∑ n ∈ S, |inner ℝ (X n) v| := by
    apply Finset.sum_congr rfl; intro n hn
    congr 1; rw [real_inner_comm p (X n), projVec_inner_eq_left, projVec_self V (Submodule.subset_span ⟨n, hn, rfl⟩), real_inner_comm]
  rw [← hsum_eq]
  by_cases hp0 : p = 0
  · simp [hp0, Finset.sum_nonneg (fun n _ => abs_nonneg (inner ℝ (X n) p))]
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hle := hmin ⟨V.smul_mem _ (projVec_mem V v), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]⟩
  have hsc : ∑ n ∈ S, |inner ℝ (X n) ((‖p‖)⁻¹ • p)| = (∑ n ∈ S, |inner ℝ (X n) p|) / ‖p‖ := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro n _
    rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hnp), inv_mul_eq_div]
  have hle' : ∑ n ∈ S, |inner ℝ (X n) umin| ≤ ∑ n ∈ S, |inner ℝ (X n) ((‖p‖)⁻¹ • p)| := hle
  rw [hsc, le_div_iff₀ hnp] at hle'
  exact hle'

-- Elementary bound on one support-vector term in the correlation inequality,
-- keeping a fraction -(1/4) t^{-1} e^{-c} z^2 when |z| ≤ 1/2.
private lemma support_term_quad_neg_s_le1 {μp μm c ec em ep t s : ℝ}
    (hμp : 0 < μp) (hμm : 0 < μm) (hec : 0 < ec) (hem : 0 < em)
    (htp : 0 < t) (hs : 0 < s) (hbig : s ≤ 1)
    (hem_eq : em = Real.exp (-μm * c))
    (hrm : t⁻¹ * t ^ (-2 * μm) = t ^ (-(1 + 2 * μm))) :
    t⁻¹ * ec * (((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s))) * s) ≤
      (ec * (16 * ep ^ 2 + 24 * (em * Real.exp μm) ^ 2) + 1) * (t ^ (-(1 + 2 * μp)) + t ^ (-(1 + 2 * μm))) := by
  set δ := t ^ (-μm) * (em * Real.exp μm)
  have hδp : 0 < δ := mul_pos (Real.rpow_pos_of_pos htp _) (mul_pos hem (Real.exp_pos _))
  have hdm : Real.exp (-μm * (Real.log t + c - s)) ≤ δ := by
    have hsplit_e : -μm * (Real.log t + c - s) = Real.log t * (-μm) + (-μm * c) + μm * s := by ring
    rw [hsplit_e, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos htp]
    have hμms : μm * s ≤ μm := by
      have hm := mul_le_mul_of_nonneg_left hbig (le_of_lt hμm)
      simpa only [mul_one] using hm
    have he_s : Real.exp (μm * s) ≤ Real.exp μm := Real.exp_le_exp.mpr hμms
    have hfac_nn : 0 ≤ t ^ (-μm) * Real.exp (-μm * c) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt htp) _) (le_of_lt (Real.exp_pos _))
    have hm := mul_le_mul_of_nonneg_left he_s hfac_nn
    calc t ^ (-μm) * Real.exp (-μm * c) * Real.exp (μm * s)
        ≤ t ^ (-μm) * Real.exp (-μm * c) * Real.exp μm := hm
      _ = δ := by simp only [δ, hem_eq, mul_assoc]
  have he_le3 : Real.exp s ≤ 3 :=
    le_trans (Real.exp_le_exp.mpr hbig) (by linarith only [Real.exp_one_lt_d9])
  have hsq_rpow : (t ^ (-μm)) ^ 2 = t ^ (-2 * μm) := by
    rw [← Real.rpow_natCast (t ^ (-μm)) 2, ← Real.rpow_mul (le_of_lt htp)]
    congr 1; ring
  have hm_bound : ((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s))) * s ≤
      24 * (em * Real.exp μm) ^ 2 * t ^ (-2 * μm) := by
    by_cases hsm : s ≤ 8 * δ
    · have h1 : (1 / 2 : ℝ) * (1 - Real.exp s) ≤ 0 := by
        linarith only [Real.add_one_le_exp s, hs]
      have h2 : Real.exp s * Real.exp (-μm * (Real.log t + c - s)) ≤ 3 * δ :=
        mul_le_mul he_le3 hdm (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hbr : (1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s)) ≤ 3 * δ := by
        linarith only [h1, h2]
      have hsq : δ ^ 2 = (em * Real.exp μm) ^ 2 * t ^ (-2 * μm) := by
        simp only [δ, mul_pow, hsq_rpow]; ring
      have ha : ((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s))) * s ≤ (3 * δ) * s :=
        mul_le_mul_of_nonneg_right hbr (le_of_lt hs)
      have hb : (3 * δ) * s ≤ (3 * δ) * (8 * δ) :=
        mul_le_mul_of_nonneg_left hsm (by linarith only [hδp])
      calc ((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s))) * s
          ≤ (3 * δ) * (8 * δ) := le_trans ha hb
        _ = 24 * δ ^ 2 := by ring
        _ = 24 * (em * Real.exp μm) ^ 2 * t ^ (-2 * μm) := by rw [hsq]; ring
    · push Not at hsm
      have hbr : (1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s)) ≤ 0 := by
        have hdm_e : Real.exp s * Real.exp (-μm * (Real.log t + c - s)) ≤ Real.exp s * δ :=
          mul_le_mul_of_nonneg_left hdm (le_of_lt (Real.exp_pos s))
        have hd_e : Real.exp s * δ ≤ 3 * δ :=
          mul_le_mul_of_nonneg_right he_le3 (le_of_lt hδp)
        have h1s : 1 + s ≤ Real.exp s := by linarith only [Real.add_one_le_exp s]
        linarith only [hdm_e, hd_e, h1s, hsm, hδp]
      have hnp : ((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s))) * s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hbr (le_of_lt hs)
      exact le_trans hnp (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg (le_of_lt htp) _))
  have hm := mul_le_mul_of_nonneg_left hm_bound (mul_nonneg (inv_nonneg.mpr (le_of_lt htp)) (le_of_lt hec))
  have hrp_nn : 0 ≤ t ^ (-(1 + 2 * μp)) := Real.rpow_nonneg (le_of_lt htp) _
  have hrm_nn : 0 ≤ t ^ (-(1 + 2 * μm)) := Real.rpow_nonneg (le_of_lt htp) _
  calc t⁻¹ * ec * (((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log t + c - s))) * s)
      ≤ t⁻¹ * ec * (24 * (em * Real.exp μm) ^ 2 * t ^ (-2 * μm)) := hm
    _ = ec * (24 * (em * Real.exp μm) ^ 2) * (t⁻¹ * t ^ (-2 * μm)) := by ring
    _ = ec * (24 * (em * Real.exp μm) ^ 2) * t ^ (-(1 + 2 * μm)) := by rw [hrm]
    _ ≤ (ec * (16 * ep ^ 2 + 24 * (em * Real.exp μm) ^ 2) + 1) * (t ^ (-(1 + 2 * μp)) + t ^ (-(1 + 2 * μm))) := by
        have h1 : 0 ≤ (ec * (16 * ep ^ 2) + 1) * (t ^ (-(1 + 2 * μp)) + t ^ (-(1 + 2 * μm))) :=
          mul_nonneg (add_nonneg (mul_nonneg (le_of_lt hec) (mul_nonneg (by norm_num) (sq_nonneg _))) zero_le_one) (add_nonneg hrp_nn hrm_nn)
        have h2 : 0 ≤ ec * (24 * (em * Real.exp μm) ^ 2) * t ^ (-(1 + 2 * μp)) :=
          mul_nonneg (mul_nonneg (le_of_lt hec) (mul_nonneg (by norm_num) (sq_nonneg _))) hrp_nn
        linarith only [h1, h2]

private lemma support_term_quad_bound {μp μm c : ℝ} (hμp : 0 < μp) (hμm : 0 < μm) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∃ U0 : ℝ, ∃ T0 : ℕ, 2 ≤ T0 ∧
      ∀ (t : ℕ), T0 ≤ t → ∀ (z g : ℝ),
        U0 ≤ Real.log (t : ℝ) + c + z →
        g < 0 →
        (-g ≤ (1 + Real.exp (-μp * (Real.log (t : ℝ) + c + z))) * Real.exp (-(Real.log (t : ℝ) + c + z))) →
        (Real.exp (-(Real.log (t : ℝ) + c + z)) * (1 - Real.exp (-μm * (Real.log (t : ℝ) + c + z))) ≤ -g) →
        -((t : ℝ)⁻¹ * Real.exp (-c) + g) * z ≤
          (if |z| ≤ (1 / 2 : ℝ) then -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * Real.exp (-c) * z ^ 2 else 0) +
          K1 * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
  set ep := Real.exp (-μp * c)
  set em := Real.exp (-μm * c)
  set ec := Real.exp (-c)
  have hep : 0 < ep := Real.exp_pos _
  have hem : 0 < em := Real.exp_pos _
  have hec : 0 < ec := Real.exp_pos _
  set U0 := Real.log 4 / μm
  -- Thresholds for the sharp 2*μp and 2*μm splits
  obtain ⟨T1, hT1⟩ := exists_nat_ge (max (2 : ℝ) ((16 * ep) ^ (1 / μp)))
  obtain ⟨T2, hT2⟩ := exists_nat_ge (max (2 : ℝ) ((16 * em * Real.exp μm) ^ (1 / μm)))
  set T0 := max T1 T2
  set K1 := ec * (16 * ep ^ 2 + 24 * (em * Real.exp μm) ^ 2) + 1
  have hT0_ge2 : 2 ≤ T0 := by
    have h2 : (2 : ℝ) ≤ (T0 : ℝ) := le_trans (le_max_left _ _) (le_trans hT1 (by exact_mod_cast le_max_left T1 T2))
    exact_mod_cast h2
  refine ⟨K1, by positivity, U0, T0, hT0_ge2, ?_⟩
  intro t ht z g hu_ge hg_neg hup hlo
  have ht1_ge : (T1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_left T1 T2) ht
  have ht2_ge : (T2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_right T1 T2) ht
  have ht2r : (2 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left _ _) (le_trans hT1 ht1_ge)
  have htp : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  have hlog_eq : Real.exp (-(Real.log (t : ℝ) + c + z)) = (t : ℝ)⁻¹ * ec * Real.exp (-z) := by
    rw [show -(Real.log (t : ℝ) + c + z) = -Real.log (t : ℝ) + (-c) + (-z) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log htp]
  have hp_eq : Real.exp (-μp * (Real.log (t : ℝ) + c + z)) = (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) := by
    rw [show -μp * (Real.log (t : ℝ) + c + z) = -μp * Real.log (t : ℝ) + (-μp * c) + (-μp * z) by ring,
      Real.exp_add, Real.exp_add, show -μp * Real.log (t : ℝ) = Real.log (t : ℝ) * (-μp) by ring,
      ← Real.rpow_def_of_pos htp]
  have hm_eq : Real.exp (-μm * (Real.log (t : ℝ) + c + z)) = (t : ℝ) ^ (-μm) * em * Real.exp (-μm * z) := by
    rw [show -μm * (Real.log (t : ℝ) + c + z) = -μm * Real.log (t : ℝ) + (-μm * c) + (-μm * z) by ring,
      Real.exp_add, Real.exp_add, show -μm * Real.log (t : ℝ) = Real.log (t : ℝ) * (-μm) by ring,
      ← Real.rpow_def_of_pos htp]
  have htp_pow : 16 * ep * (t : ℝ) ^ (-μp) ≤ 1 := by
    have hge : (16 * ep) ^ (1 / μp) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hT1 ht1_ge)
    have h1 := Real.rpow_le_rpow (by positivity) hge (le_of_lt hμp)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hμp), Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt htp) (-μp))
    rwa [← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero] at hmul
  have htm_pow : 16 * (em * Real.exp μm) * (t : ℝ) ^ (-μm) ≤ 1 := by
    have hge : (16 * em * Real.exp μm) ^ (1 / μm) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hT2 ht2_ge)
    have h1 := Real.rpow_le_rpow (by positivity) hge (le_of_lt hμm)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hμm), Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt htp) (-μm))
    rw [← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero] at hmul
    linarith
  have hq_ineq : ∀ z' : ℝ, |z'| ≤ 1 / 2 → (1 / 2 : ℝ) * z' ^ 2 ≤ (1 - Real.exp (-z')) * z' := by
    intro z' hz'
    by_cases hzn : 0 ≤ z'
    · have hle : z' ≤ 1 / 2 := by linarith [(abs_le.mp hz').2]
      have h1 : Real.exp (-z') ≤ 1 - z' / 2 := by
        have h2 : 1 + z' ≤ Real.exp z' := by linarith [Real.add_one_le_exp z']
        have h3 : Real.exp (-z') ≤ (1 + z')⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h2
        have h4 : (1 + z')⁻¹ ≤ 1 - z' / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        exact le_trans h3 h4
      nlinarith
    · push Not at hzn
      have h1 : 1 - z' ≤ Real.exp (-z') := by linarith [Real.add_one_le_exp (-z')]
      nlinarith
  have hexp_half : Real.exp (-μm * (Real.log (t : ℝ) + c + z)) ≤ 1 / 4 := by
    have h1 : -μm * (Real.log (t : ℝ) + c + z) ≤ -Real.log 4 := by
      have h2 := mul_le_mul_of_nonneg_left hu_ge (le_of_lt hμm)
      have h3 : μm * U0 = Real.log 4 := by simp [U0]; field_simp [ne_of_gt hμm]
      linarith only [h2, h3]
    calc Real.exp (-μm * (Real.log (t : ℝ) + c + z)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h1
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hmain_p : ∀ (z0 : ℝ), 0 ≤ z0 →
      ((1 / 2 : ℝ) * (Real.exp (-z0) - 1) + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z0) * Real.exp (-z0)) * z0 ≤
      16 * ep ^ 2 * (t : ℝ) ^ (-2 * μp) := by
    intro z0 hz0
    set δ := (t : ℝ) ^ (-μp) * ep
    have hδp : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 16 := by linarith
    have he1 : Real.exp (-z0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : Real.exp (-μp * z0) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    by_cases hsm : z0 ≤ 8 * δ
    · have h1 : (1 / 2 : ℝ) * (Real.exp (-z0) - 1) ≤ 0 := by linarith
      have h2 : δ * Real.exp (-μp * z0) * Real.exp (-z0) ≤ δ := by
        calc δ * Real.exp (-μp * z0) * Real.exp (-z0) ≤ δ * 1 * 1 := by gcongr
          _ = δ := by ring
      have hsq : δ ^ 2 = ep ^ 2 * (t : ℝ) ^ (-2 * μp) := by
        simp only [δ, mul_pow]; rw [← Real.rpow_natCast ((t : ℝ) ^ (-μp)) 2, ← Real.rpow_mul (le_of_lt htp)]
        ring_nf
      calc ((1 / 2 : ℝ) * (Real.exp (-z0) - 1) + δ * Real.exp (-μp * z0) * Real.exp (-z0)) * z0
          ≤ δ * z0 := by nlinarith
        _ ≤ δ * (8 * δ) := mul_le_mul_of_nonneg_left hsm (le_of_lt hδp)
        _ = 8 * δ ^ 2 := by ring
        _ ≤ 16 * δ ^ 2 := by linarith [sq_nonneg δ]
        _ = 16 * ep ^ 2 * (t : ℝ) ^ (-2 * μp) := by rw [hsq]; ring
    · push Not at hsm
      have hbrack : (1 / 2 : ℝ) * (Real.exp (-z0) - 1) + δ * Real.exp (-μp * z0) * Real.exp (-z0) ≤ 0 := by
        by_cases h1 : z0 ≤ 1
        · have hex : Real.exp (-z0) ≤ 1 - z0 / 2 := by
            have ha : 1 + z0 ≤ Real.exp z0 := by linarith [Real.add_one_le_exp z0]
            have hb : Real.exp (-z0) ≤ (1 + z0)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) ha
            have hc : (1 + z0)⁻¹ ≤ 1 - z0 / 2 := by
              rw [inv_le_iff_one_le_mul₀ (show 0 < 1 + z0 by linarith)]
              have hmul_nn : 0 ≤ z0 * (1 - z0) := mul_nonneg hz0 (by linarith)
              linarith
            exact le_trans hb hc
          have hμe : Real.exp (-μp * z0) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz0)
          have h1e : Real.exp (-z0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hmul_le : δ * Real.exp (-μp * z0) * Real.exp (-z0) ≤ δ := by
            rw [mul_assoc]
            exact mul_le_of_le_one_right (le_of_lt hδp) (mul_le_one₀ hμe (le_of_lt (Real.exp_pos _)) h1e)
          linarith
        · push Not at h1
          have hex : Real.exp (-z0) ≤ 1 / 2 := by
            have ha : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hb : Real.exp (-z0) ≤ (Real.exp 1)⁻¹ := by
              rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 1) (Real.exp_le_exp.mpr (le_of_lt h1))
            have hc : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
              simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) ha
            exact le_trans hb hc
          have hμe : Real.exp (-μp * z0) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz0)
          have h1e : Real.exp (-z0) ≤ 1 := le_trans hex (by norm_num)
          have hmul_le : δ * Real.exp (-μp * z0) * Real.exp (-z0) ≤ δ := by
            rw [mul_assoc]
            exact mul_le_of_le_one_right (le_of_lt hδp) (mul_le_one₀ hμe (le_of_lt (Real.exp_pos _)) h1e)
          linarith
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hbrack hz0) (by positivity)
  have hrp : (t : ℝ)⁻¹ * (t : ℝ) ^ (-2 * μp) = (t : ℝ) ^ (-(1 + 2 * μp)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add htp]; congr 1; ring
  have hrm : (t : ℝ)⁻¹ * (t : ℝ) ^ (-2 * μm) = (t : ℝ) ^ (-(1 + 2 * μm)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add htp]; congr 1; ring
  have htail_p_nn : 0 ≤ (t : ℝ) ^ (-(1 + 2 * μp)) := Real.rpow_nonneg (le_of_lt htp) _
  have htail_m_nn : 0 ≤ (t : ℝ) ^ (-(1 + 2 * μm)) := Real.rpow_nonneg (le_of_lt htp) _
  by_cases hz : 0 ≤ z
  · have hbound : -((t : ℝ)⁻¹ * ec + g) * z ≤
        (t : ℝ)⁻¹ * ec * ((Real.exp (-z) - 1) + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) * Real.exp (-z)) * z := by
      have h1' : -g ≤ (1 + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z)) * ((t : ℝ)⁻¹ * ec * Real.exp (-z)) := by
        rwa [hlog_eq, hp_eq] at hup
      have hmul := mul_le_mul_of_nonneg_right h1' hz
      linarith only [hmul]
    have hsplit : (t : ℝ)⁻¹ * ec * ((Real.exp (-z) - 1) + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) * Real.exp (-z)) * z =
        (1 / 2 : ℝ) * (t : ℝ)⁻¹ * ec * ((Real.exp (-z) - 1) * z) +
        (t : ℝ)⁻¹ * ec * (((1 / 2 : ℝ) * (Real.exp (-z) - 1) + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) * Real.exp (-z)) * z) := by ring
    have htec_nn : 0 ≤ (t : ℝ)⁻¹ * ec := by positivity
    have hfirst : (1 / 2 : ℝ) * (t : ℝ)⁻¹ * ec * ((Real.exp (-z) - 1) * z) ≤
        (if |z| ≤ (1 / 2 : ℝ) then -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * ec * z ^ 2 else 0) := by
      split_ifs with hsm
      · have hq := hq_ineq z hsm
        have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ (1 / 2 : ℝ) * ((t : ℝ)⁻¹ * ec) by positivity)
        linarith only [hm]
      · have hle : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hz])
        have hnp : (Real.exp (-z) - 1) * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) hz
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
    have hsecond : (t : ℝ)⁻¹ * ec * (((1 / 2 : ℝ) * (Real.exp (-z) - 1) + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) * Real.exp (-z)) * z) ≤
        K1 * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
      have hm := mul_le_mul_of_nonneg_left (hmain_p z hz) htec_nn
      calc _ ≤ (t : ℝ)⁻¹ * ec * (16 * ep ^ 2 * (t : ℝ) ^ (-2 * μp)) := hm
        _ = ec * (16 * ep ^ 2) * (t : ℝ) ^ (-(1 + 2 * μp)) := by rw [← hrp]; ring
        _ ≤ K1 * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
            have hK1_ge : ec * (16 * ep ^ 2) ≤ K1 := by
              simp only [K1]; linarith only [mul_nonneg (le_of_lt hec) (sq_nonneg (em * Real.exp μm))]
            have hK1_nn : 0 ≤ K1 := by simp only [K1]; positivity
            exact le_trans (mul_le_mul_of_nonneg_right hK1_ge htail_p_nn)
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_m_nn) hK1_nn)
    linarith only [hbound, hsplit, hfirst, hsecond]
  · push Not at hz
    set s := -z
    have hs : 0 < s := by simp [s]; linarith
    have hbound : -((t : ℝ)⁻¹ * ec + g) * z ≤
        (t : ℝ)⁻¹ * ec * ((1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log (t : ℝ) + c - s))) * s := by
      have h1 : (t : ℝ)⁻¹ * ec * Real.exp s * (1 - Real.exp (-μm * (Real.log (t : ℝ) + c - s))) ≤ -g := by
        rw [hlog_eq] at hlo
        simpa [s, show -(Real.log (t : ℝ) + c + z) = -(Real.log (t : ℝ) + c - s) by simp [s]] using hlo
      have h2 : -((t : ℝ)⁻¹ * ec + g) * z = ((t : ℝ)⁻¹ * ec + g) * s := by simp [s]; ring
      rw [h2]
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hs)
      linarith only [hm]
    have hsplit : (t : ℝ)⁻¹ * ec * ((1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log (t : ℝ) + c - s))) * s =
        (1 / 2 : ℝ) * (t : ℝ)⁻¹ * ec * ((1 - Real.exp s) * s) +
        (t : ℝ)⁻¹ * ec * (((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log (t : ℝ) + c - s))) * s) := by ring
    have hfirst : (1 / 2 : ℝ) * (t : ℝ)⁻¹ * ec * ((1 - Real.exp s) * s) ≤
        (if |z| ≤ (1 / 2 : ℝ) then -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * ec * z ^ 2 else 0) := by
      have htec : 0 ≤ (t : ℝ)⁻¹ * ec := by positivity
      split_ifs with hsm
      · have hq := hq_ineq z hsm
        have heq_s : (1 - Real.exp s) * s = (Real.exp (-z) - 1) * z := by simp [s]; ring
        rw [heq_s]
        have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ (1 / 2 : ℝ) * ((t : ℝ)⁻¹ * ec) by positivity)
        linarith only [hm]
      · have h1 : 1 ≤ Real.exp s := by linarith only [Real.add_one_le_exp s, hs]
        have hnp : (1 - Real.exp s) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) (le_of_lt hs)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
    have hsecond : (t : ℝ)⁻¹ * ec * (((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log (t : ℝ) + c - s))) * s) ≤
        K1 * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
      by_cases hbig : 1 < s
      · have hex_m' : Real.exp (-μm * (Real.log (t : ℝ) + c - s)) ≤ 1 / 4 := by
          simpa [s] using hexp_half
        have he_ge : (2 : ℝ) ≤ Real.exp s := by linarith only [Real.add_one_le_exp s, hbig]
        have hbr : (1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log (t : ℝ) + c - s)) ≤ 0 := by
          have hm := mul_le_mul_of_nonneg_left hex_m' (le_of_lt (Real.exp_pos s))
          linarith only [hm, he_ge]
        have hnp : (t : ℝ)⁻¹ * ec * (((1 / 2 : ℝ) * (1 - Real.exp s) + Real.exp s * Real.exp (-μm * (Real.log (t : ℝ) + c - s))) * s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hbr (le_of_lt hs))
        exact le_trans hnp (mul_nonneg (by simp only [K1]; positivity) (add_nonneg htail_p_nn htail_m_nn))
      · push Not at hbig
        exact support_term_quad_neg_s_le1 (ep := ep) hμp hμm hec (Real.exp_pos _)
          htp hs hbig rfl hrm
    linarith

private lemma support_term_neg_bound {μp μm c ε2 : ℝ} (hμp : 0 < μp) (hμm : 0 < μm) (hε2 : 0 < ε2) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∃ U0 : ℝ, ∃ T0 : ℕ, 2 ≤ T0 ∧
      ∀ (t : ℕ), T0 ≤ t → ∀ (z g : ℝ),
        ε2 ≤ |z| →
        U0 ≤ Real.log (t : ℝ) + c + z →
        (-g ≤ (1 + Real.exp (-μp * (Real.log (t : ℝ) + c + z))) * Real.exp (-(Real.log (t : ℝ) + c + z))) →
        (Real.exp (-(Real.log (t : ℝ) + c + z)) * (1 - Real.exp (-μm * (Real.log (t : ℝ) + c + z))) ≤ -g) →
        -((t : ℝ)⁻¹ * Real.exp (-c) + g) * z ≤ -K2 * (t : ℝ)⁻¹ := by
  set ep := Real.exp (-μp * c)
  set ec := Real.exp (-c)
  have hec : 0 < ec := Real.exp_pos _
  set δ := 1 - Real.exp (-(ε2 / 2))
  have hδ : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  set δp := Real.exp (ε2 / 2) - 1
  have hδp : 0 < δp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  set U0 := -Real.log δ / μm
  obtain ⟨T0, hT0⟩ := exists_nat_ge (max (2 : ℝ) ((ep / δp) ^ (1 / μp)))
  set K2 := ec * min δ δp * ε2
  refine ⟨K2, mul_pos (mul_pos hec (lt_min hδ hδp)) hε2, U0, T0, by exact_mod_cast le_trans (le_max_left _ _) hT0, ?_⟩
  intro t ht z g habs hu_ge hup hlo
  have htp : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans (le_max_left _ _) (le_trans hT0 (by exact_mod_cast ht)))
  have hlog_eq : Real.exp (-(Real.log (t : ℝ) + c + z)) = (t : ℝ)⁻¹ * ec * Real.exp (-z) := by
    rw [show -(Real.log (t : ℝ) + c + z) = -Real.log (t : ℝ) + (-c) + (-z) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log htp]
  by_cases hz : 0 ≤ z
  · have hze : ε2 ≤ z := by rwa [abs_of_nonneg hz] at habs
    have htp_le : (t : ℝ) ^ (-μp) * ep ≤ δp := by
      have hge : (ep / δp) ^ (1 / μp) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hT0 (by exact_mod_cast ht))
      have h1 := Real.rpow_le_rpow (by positivity) hge (le_of_lt hμp)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hμp), Real.rpow_one] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt htp) (-μp))
      rw [← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hδp)
      have hne : δp ≠ 0 := ne_of_gt hδp
      calc (t : ℝ) ^ (-μp) * ep = δp * ((ep / δp) * (t : ℝ) ^ (-μp)) := by field_simp [hne]
        _ ≤ δp * 1 := h3
        _ = δp := mul_one _
    have hfac : (1 + Real.exp (-μp * (Real.log (t : ℝ) + c + z))) * Real.exp (-z) ≤ Real.exp (-(ε2 / 2)) := by
      have hp_eq : Real.exp (-μp * (Real.log (t : ℝ) + c + z)) = (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) := by
        rw [show -μp * (Real.log (t : ℝ) + c + z) = -μp * Real.log (t : ℝ) + (-μp * c) + (-μp * z) by ring,
          Real.exp_add, Real.exp_add, show -μp * Real.log (t : ℝ) = Real.log (t : ℝ) * (-μp) by ring,
          ← Real.rpow_def_of_pos htp]
      rw [hp_eq]
      have he1 : Real.exp (-μp * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : 1 + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) ≤ Real.exp (ε2 / 2) := by
        have hprod : (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z) ≤ (t : ℝ) ^ (-μp) * ep := by
          calc _ ≤ (t : ℝ) ^ (-μp) * ep * 1 := mul_le_mul_of_nonneg_left he1 (by positivity)
            _ = _ := mul_one _
        simp only [δp] at htp_le; linarith
      have h2 : Real.exp (-z) ≤ Real.exp (-ε2) := Real.exp_le_exp.mpr (by linarith)
      calc (1 + (t : ℝ) ^ (-μp) * ep * Real.exp (-μp * z)) * Real.exp (-z)
          ≤ Real.exp (ε2 / 2) * Real.exp (-ε2) := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(ε2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hup' : -g ≤ (t : ℝ)⁻¹ * ec * Real.exp (-(ε2 / 2)) := by
      rw [hlog_eq] at hup
      have := mul_le_mul_of_nonneg_right hfac (show 0 ≤ (t : ℝ)⁻¹ * ec by positivity)
      linarith
    have hle_min : min δ δp ≤ δ := min_le_left _ _
    have hdiff : (t : ℝ)⁻¹ * ec * δ ≤ (t : ℝ)⁻¹ * ec - (-g) := by simp only [δ]; linarith
    have hmin_mul : (t : ℝ)⁻¹ * ec * min δ δp ≤ (t : ℝ)⁻¹ * ec * δ := mul_le_mul_of_nonneg_left hle_min (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (le_trans hmin_mul hdiff) (show 0 ≤ z by linarith)
    have h2 : (t : ℝ)⁻¹ * ec * min δ δp * ε2 ≤ (t : ℝ)⁻¹ * ec * min δ δp * z := mul_le_mul_of_nonneg_left hze (by positivity)
    simp only [K2]; linarith
  · push Not at hz
    set s := -z
    have hse : ε2 ≤ s := by simpa [s, abs_of_neg hz] using habs
    have hdm : Real.exp (-μm * (Real.log (t : ℝ) + c + z)) ≤ δ := by
      have h1 : -μm * (Real.log (t : ℝ) + c + z) ≤ Real.log δ := by
        have h2 := mul_le_mul_of_nonneg_left hu_ge (le_of_lt hμm)
        have h3 : μm * U0 = -Real.log δ := by simp [U0]; field_simp [ne_of_gt hμm]
        linarith
      calc Real.exp (-μm * (Real.log (t : ℝ) + c + z)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h1
        _ = δ := Real.exp_log hδ
    have hfac : Real.exp (ε2 / 2) ≤ Real.exp s * (1 - Real.exp (-μm * (Real.log (t : ℝ) + c + z))) := by
      have h1 : Real.exp (-(ε2 / 2)) ≤ 1 - Real.exp (-μm * (Real.log (t : ℝ) + c + z)) := by simp only [δ] at hdm; linarith
      have h2 : Real.exp ε2 ≤ Real.exp s := Real.exp_le_exp.mpr hse
      calc Real.exp (ε2 / 2) = Real.exp ε2 * Real.exp (-(ε2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp s * (1 - Real.exp (-μm * (Real.log (t : ℝ) + c + z))) :=
            mul_le_mul h2 h1 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    have hlo' : (t : ℝ)⁻¹ * ec * Real.exp (ε2 / 2) ≤ -g := by
      rw [hlog_eq] at hlo
      have := mul_le_mul_of_nonneg_left hfac (show 0 ≤ (t : ℝ)⁻¹ * ec by positivity)
      linarith
    have hle_min : min δ δp ≤ δp := min_le_right _ _
    have hdiff : (t : ℝ)⁻¹ * ec * δp ≤ -g - (t : ℝ)⁻¹ * ec := by simp only [δp]; linarith
    have hmin_mul : (t : ℝ)⁻¹ * ec * min δ δp ≤ (t : ℝ)⁻¹ * ec * δp := mul_le_mul_of_nonneg_left hle_min (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (le_trans hmin_mul hdiff) (show 0 ≤ s by linarith)
    have h2 : (t : ℝ)⁻¹ * ec * min δ δp * ε2 ≤ (t : ℝ)⁻¹ * ec * min δ δp * s := mul_le_mul_of_nonneg_left hse (by positivity)
    simp only [K2, s] at h1 h2 ⊢; linarith




-- Weak correlation bound (allowing a t^{-2} term), which directly gives bounded r(t) for Theorem 9 and Theorem 4.
private lemma corr_log_term_le {y c t : ℝ} (htp : 0 < t) (hc : 0 ≤ c) (hy : y ≤ c * t) :
    y * (t⁻¹ - Real.log (1 + t⁻¹)) ≤ c * t⁻¹ := by
  have hlb := log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))
  have hd_nn : 0 ≤ t⁻¹ - Real.log (1 + t⁻¹) := sub_nonneg.mpr hlb.2
  have hd_le : t⁻¹ - Real.log (1 + t⁻¹) ≤ t⁻¹ ^ 2 := by
    have hh : t⁻¹ - Real.log (1 + t⁻¹) ≤ t⁻¹ ^ 2 / 2 := by linarith only [hlb.1]
    linarith only [hh, sq_nonneg t⁻¹]
  have h1 := mul_le_mul_of_nonneg_right hy hd_nn
  have h2 := mul_le_mul_of_nonneg_left hd_le (mul_nonneg hc (le_of_lt htp))
  calc y * (t⁻¹ - Real.log (1 + t⁻¹))
      ≤ (c * t) * t⁻¹ ^ 2 := le_trans h1 h2
    _ = c * t⁻¹ := by field_simp [ne_of_gt htp]

private lemma corr_tau_le {A Kmin τ t : ℝ} (hA : 0 ≤ A) (hKmin : 0 < Kmin) (hτ : 0 < τ) (htp : 0 < t)
    (hge : (4 * A / Kmin) ^ (1 / τ) ≤ t) :
    A * t ^ (-(1 + τ)) ≤ (Kmin / 4) * t⁻¹ := by
  have hbase_nn : 0 ≤ 4 * A / Kmin := div_nonneg (mul_nonneg (by norm_num) hA) (le_of_lt hKmin)
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hge (le_of_lt hτ)
  rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hτ), Real.rpow_one] at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (le_of_lt htp) (-τ))
  rw [← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero] at hm
  have hmul : 4 * A * t ^ (-τ) ≤ Kmin := by
    have hm' := mul_le_mul_of_nonneg_left hm (le_of_lt hKmin)
    calc 4 * A * t ^ (-τ)
        = Kmin * ((4 * A / Kmin) * t ^ (-τ)) := by field_simp [ne_of_gt hKmin]
      _ ≤ Kmin * 1 := hm'
      _ = Kmin := mul_one _
  have hmul2 : A * t ^ (-τ) ≤ Kmin / 4 := by linarith only [hmul]
  rw [show -(1 + τ) = -1 + -τ by ring, Real.rpow_add htp, Real.rpow_neg_one]
  have hr := mul_le_mul_of_nonneg_right hmul2 (inv_nonneg.mpr (le_of_lt htp))
  linarith only [hr]

private lemma corr_wr_small {d : ℕ} (w g : ℕ → Euc d) (w0 wHat wTilde : Euc d) (η : ℝ)
    (hη0 : 0 < η) (hw0 : w 0 = w0) (hw_rec : ∀ k : ℕ, w (k + 1) = w k - η • g k)
    (hg_summ : Summable (fun u : ℕ => ‖g u‖ ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      |inner ℝ wHat (w t - Real.log (t : ℝ) • wHat - wTilde)| ≤ ε * (t : ℝ) := by
  let r : ℕ → Euc d := fun t => w t - Real.log (t : ℝ) • wHat - wTilde
  intro ε hε
  set M := max (‖w0 - wTilde‖) 0
  have hε' : 0 < ε / (2 * (η * ‖wHat‖ + 1)) := by positivity
  have htail_zero : Tendsto (fun m : ℕ => ∑' k : ℕ, ‖g (k + m)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun u => ‖g u‖ ^ 2)
  obtain ⟨m0, hm0⟩ := (Metric.tendsto_atTop.mp htail_zero) ((ε / (2 * (η * ‖wHat‖ + 1))) ^ 2) (by positivity)
  have htail_le : ∑' k : ℕ, ‖g (k + m0)‖ ^ 2 ≤ (ε / (2 * (η * ‖wHat‖ + 1))) ^ 2 := by
    have h1 := hm0 m0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => sq_nonneg _))] at h1
    exact le_of_lt h1
  set B := ‖wHat‖ * (M + η * ∑ u ∈ Finset.range m0, ‖g u‖)
  obtain ⟨T1, hT1⟩ := exists_nat_ge (max 2 (4 * (B + ‖wHat‖ ^ 2) / ε))
  have hlog_sub : ∃ T3 : ℕ, ∀ t : ℕ, T3 ≤ t → ‖wHat‖ ^ 2 * Real.log (t : ℝ) ≤ (ε / 4) * (t : ℝ) := by
    obtain ⟨C, _, hC⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨T3, hT3⟩ := exists_nat_ge (max 1 ((4 * ‖wHat‖ ^ 2 * C / ε) ^ 2))
    refine ⟨T3, fun t ht => ?_⟩
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left _ _) (le_trans hT3 (by exact_mod_cast ht))
    have htp : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le one_pos ht1
    have hl : Real.log (t : ℝ) ≤ C * (t : ℝ) ^ (1 / 2 : ℝ) := by simpa using hC (t : ℝ) ht1
    have hsq : 4 * ‖wHat‖ ^ 2 * C / ε ≤ (t : ℝ) ^ (1 / 2 : ℝ) := by
      have hge : (4 * ‖wHat‖ ^ 2 * C / ε) ^ 2 ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hT3 (by exact_mod_cast ht))
      have := Real.sqrt_le_sqrt hge
      rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at this
      exact this
    have hmul : (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (1 / 2 : ℝ) = (t : ℝ) := by
      rw [← Real.rpow_add htp]; norm_num
    have hstep : ‖wHat‖ ^ 2 * C ≤ (ε / 4) * (t : ℝ) ^ (1 / 2 : ℝ) := by
      have := (div_le_iff₀ hε).mp hsq; linarith
    calc ‖wHat‖ ^ 2 * Real.log (t : ℝ) ≤ ‖wHat‖ ^ 2 * (C * (t : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = (‖wHat‖ ^ 2 * C) * (t : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((ε / 4) * (t : ℝ) ^ (1 / 2 : ℝ)) * (t : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (ε / 4) * (t : ℝ) := by rw [mul_assoc, hmul]
  obtain ⟨T3, hT3⟩ := hlog_sub
  have hw_sum_all : ∀ k : ℕ, w k = w0 - η • ∑ u ∈ Finset.range k, g u := by
    intro k; induction k with
    | zero => simp [hw0]
    | succ k ih =>
      calc w (k + 1) = w k - η • g k := hw_rec k
        _ = (w0 - η • ∑ u ∈ Finset.range k, g u) - η • g k := by rw [ih]
        _ = w0 - (η • ∑ u ∈ Finset.range k, g u + η • g k) := by abel
        _ = w0 - η • ∑ u ∈ Finset.range (k + 1), g u := by rw [Finset.sum_range_succ, smul_add]
  refine ⟨max (max T1 T3) (max m0 2), fun t ht => ?_⟩
  have ht1_ge : (T1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left T1 T3) (le_max_left _ _)) ht
  have ht3_ge : T3 ≤ t := le_trans (le_trans (le_max_right T1 T3) (le_max_left _ _)) ht
  have hm0_le : m0 ≤ t := le_trans (le_trans (le_max_left m0 2) (le_max_right _ _)) ht
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right m0 2) (le_max_right _ _)) ht
  have htp : (0 : ℝ) < (t : ℝ) := by linarith
  have hw_sum := hw_sum_all t
  have hnorm_r : ‖r t‖ ≤ ‖w0 - wTilde‖ + Real.log (t : ℝ) * ‖wHat‖ + η * ∑ u ∈ Finset.range t, ‖g u‖ := by
    have heq : r t = (w0 - wTilde) - Real.log (t : ℝ) • wHat - η • ∑ u ∈ Finset.range t, g u := by
      simp only [r, hw_sum]; abel
    rw [heq]
    calc ‖(w0 - wTilde) - Real.log (t : ℝ) • wHat - η • ∑ u ∈ Finset.range t, g u‖
        ≤ ‖(w0 - wTilde) - Real.log (t : ℝ) • wHat‖ + ‖η • ∑ u ∈ Finset.range t, g u‖ := norm_sub_le _ _
      _ ≤ (‖w0 - wTilde‖ + ‖Real.log (t : ℝ) • wHat‖) + η * ‖∑ u ∈ Finset.range t, g u‖ := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      _ ≤ ‖w0 - wTilde‖ + Real.log (t : ℝ) * ‖wHat‖ + η * ∑ u ∈ Finset.range t, ‖g u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
          gcongr; exact norm_sum_le _ _
  have hsplit_g : ∑ u ∈ Finset.range t, ‖g u‖ =
      (∑ u ∈ Finset.range m0, ‖g u‖) + (∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖) := by
    have h1 := Finset.sum_range_add (fun u => ‖g u‖) m0 (t - m0)
    rw [Nat.add_sub_cancel' hm0_le] at h1
    rw [h1]; congr 1; apply Finset.sum_congr rfl; intro k _; rw [Nat.add_comm m0 k]
  have hcs : ∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖ ≤
      (ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (t - m0)) (fun _ => (1 : ℝ)) (fun k => ‖g (k + m0)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    have h2 : ∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖ ^ 2 ≤ (ε / (2 * (η * ‖wHat‖ + 1))) ^ 2 := by
      have hsh : Summable (fun k : ℕ => ‖g (k + m0)‖ ^ 2) :=
        hg_summ.comp_injective (fun a b (h : a + m0 = b + m0) => by omega)
      exact le_trans (hsh.sum_le_tsum _ (fun _ _ => sq_nonneg _)) htail_le
    have h3 : Real.sqrt (∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖ ^ 2) ≤ ε / (2 * (η * ‖wHat‖ + 1)) := by
      calc _ ≤ Real.sqrt ((ε / (2 * (η * ‖wHat‖ + 1))) ^ 2) := Real.sqrt_le_sqrt h2
        _ = ε / (2 * (η * ‖wHat‖ + 1)) := Real.sqrt_sq (by positivity)
    have h4 : Real.sqrt ((t - m0 : ℕ) : ℝ) ≤ (t : ℝ) := by
      have hle1 : ((t - m0 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t m0
      have : ((t - m0 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      calc _ ≤ Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_le_sqrt this
        _ = (t : ℝ) := Real.sqrt_sq (le_of_lt htp)
    exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity))
  have hB_le : B ≤ (ε / 4) * (t : ℝ) := by
    have hge : 4 * (B + ‖wHat‖ ^ 2) / ε ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hT1 ht1_ge)
    have := (div_le_iff₀ hε).mp hge; nlinarith [sq_nonneg ‖wHat‖]
  have hterm_cs : ‖wHat‖ * η * ((ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ)) ≤ (ε / 2) * (t : ℝ) := by
    have hrat : ‖wHat‖ * η / (η * ‖wHat‖ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ‖wHat‖ * η * ((ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ))
        = (‖wHat‖ * η / (η * ‖wHat‖ + 1)) * ((ε / 2) * (t : ℝ)) := by field_simp [show η * ‖wHat‖ + 1 ≠ 0 by positivity]
      _ ≤ 1 * ((ε / 2) * (t : ℝ)) := mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (ε / 2) * (t : ℝ) := one_mul _
  calc |inner ℝ wHat (r t)| ≤ ‖wHat‖ * ‖r t‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖wHat‖ * (‖w0 - wTilde‖ + Real.log (t : ℝ) * ‖wHat‖ +
          η * ((∑ u ∈ Finset.range m0, ‖g u‖) + (ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ))) := by
        gcongr; rw [hsplit_g] at hnorm_r; linarith [mul_le_mul_of_nonneg_left hcs (le_of_lt hη0)]
    _ ≤ B + ‖wHat‖ ^ 2 * Real.log (t : ℝ) + ‖wHat‖ * η * ((ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ)) := by
        have hM : ‖w0 - wTilde‖ ≤ M := le_max_left _ _
        simp only [B]; nlinarith [norm_nonneg wHat]
    _ ≤ (ε / 4) * (t : ℝ) + (ε / 4) * (t : ℝ) + (ε / 2) * (t : ℝ) :=
        add_le_add (add_le_add hB_le (hT3 t ht3_ge)) hterm_cs
    _ = ε * (t : ℝ) := by ring

private lemma corr_r_bdd {N d : ℕ}
    (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 wHat wTilde : Euc d)
    (w : ℕ → Euc d) (r : ℕ → Euc d)
    (S : Finset (Fin N)) (V1 : Submodule ℝ (Euc d))
    (μp μm θ Cns Ktot : ℝ) (Tbase : ℕ)
    (hθ : 1 < θ) (hμp : 0 < μp) (hμm : 0 < μm) (hη0 : 0 < η)
    (hloss : isValidLoss ℓ β) (hm : isMaxMargin X wHat)
    (hCns : 0 < Cns) (hKtot : 0 < Ktot) (hwHat_V1 : wHat ∈ V1)
    (hw_rec : ∀ k : ℕ, w (k + 1) = w k - η • empGrad X ℓ (w k))
    (hr_eq : ∀ t : ℕ, r t = w t - Real.log (t : ℝ) • wHat - wTilde)
    (hg_summ : Summable (fun t : ℕ => ‖empGrad X ℓ (w t)‖ ^ 2))
    (hdecomp : ∀ t : ℕ, 1 ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) =
      inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) +
      (∑ n ∈ Finset.univ.filter (fun n : Fin N => n ∉ S),
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) +
      (∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)))
    (hns_le : ∀ t : ℕ, Tbase ≤ t →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N => n ∉ S),
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤ Cns * (t : ℝ) ^ (-θ))
    (hsup_le : ∀ t : ℕ, Tbase ≤ t →
      ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
        Ktot * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))))
    (hpart2 : ∀ ε1 : ℝ, 0 < ε1 → ∃ C2 : ℝ, 0 < C2 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
      ε1 ≤ ‖projVec V1 (r t)‖ →
      inner ℝ (r (t + 1) - r t) (r t) ≤ -C2 * (t : ℝ) ^ (-1 : ℝ)) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℕ, 1 ≤ t → ‖r t‖ ≤ C0 := by
  have hdiff_summ : Summable (fun t : ℕ => ‖r (t + 1) - r t‖ ^ 2) := by
    have hmaj : Summable (fun t : ℕ => η ^ 2 * ‖empGrad X ℓ (w t)‖ ^ 2 + ‖wHat‖ ^ 2 * ((t : ℝ) ^ (-2 : ℝ))) :=
      (hg_summ.mul_left _).add ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _)
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hmaj
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      have h1 : r 1 - r 0 = -(η • empGrad X ℓ (w 0)) := by
        rw [hr_eq 1, hr_eq 0, hw_rec 0]
        simp only [Nat.cast_one, Real.log_one, zero_smul, sub_zero, Nat.cast_zero, Real.log_zero]
        abel
      rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow]
      simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), mul_zero, add_zero]
      exact le_rfl
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hlog_sub : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) = Real.log (1 + (t : ℝ)⁻¹) := by
      rw [← Real.log_div (by positivity) (ne_of_gt htp)]; congr 1; push_cast; field_simp [ne_of_gt htp]
    have hstep : r (t + 1) - r t = -(η • empGrad X ℓ (w t)) - Real.log (1 + (t : ℝ)⁻¹) • wHat := by
      rw [hr_eq (t + 1), hr_eq t, hw_rec t, ← hlog_sub, sub_smul]; abel
    have hlog_bd := log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))
    have hlog_nn : 0 ≤ Real.log (1 + (t : ℝ)⁻¹) := Real.log_nonneg (by linarith only [inv_pos.mpr htp])
    have hip_np : inner ℝ (empGrad X ℓ (w t)) wHat ≤ 0 := by
      simp only [empGrad, sum_inner, inner_smul_left, RCLike.conj_to_real]
      apply Finset.sum_nonpos; intro n _
      rw [real_inner_comm wHat (X n)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hloss.2.2.2.1 _)) (by linarith only [hm.1 n])
    have hsq : ‖r (t + 1) - r t‖ ^ 2 = η ^ 2 * ‖empGrad X ℓ (w t)‖ ^ 2 +
        Real.log (1 + (t : ℝ)⁻¹) ^ 2 * ‖wHat‖ ^ 2 +
        2 * η * Real.log (1 + (t : ℝ)⁻¹) * inner ℝ (empGrad X ℓ (w t)) wHat := by
      rw [hstep, show -(η • empGrad X ℓ (w t)) - Real.log (1 + (t : ℝ)⁻¹) • wHat =
          -(η • empGrad X ℓ (w t) + Real.log (1 + (t : ℝ)⁻¹) • wHat) by abel, norm_neg, norm_add_sq_real,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη0, abs_of_nonneg hlog_nn,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hsq]
    have hpow2 : Real.log (1 + (t : ℝ)⁻¹) ^ 2 ≤ (t : ℝ) ^ (-2 : ℝ) := by
      have : (t : ℝ)⁻¹ ^ 2 = (t : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, inv_pow]
      rw [← this]
      exact pow_le_pow_left₀ hlog_nn hlog_bd.2 2
    have hcross_np : 2 * η * Real.log (1 + (t : ℝ)⁻¹) * inner ℝ (empGrad X ℓ (w t)) wHat ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hη0)) hlog_nn) hip_np
    have hw_mul : Real.log (1 + (t : ℝ)⁻¹) ^ 2 * ‖wHat‖ ^ 2 ≤ ‖wHat‖ ^ 2 * (t : ℝ) ^ (-2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpow2 (sq_nonneg ‖wHat‖)
      linarith only [this]
    linarith only [hcross_np, hw_mul]
  obtain ⟨C2, hC2, t2, hneg2⟩ := hpart2 1 one_pos
  set Tstart := max Tbase (max t2 2) + 1
  set p_min := min θ (min 2 (min (1 + 2 * μp) (1 + 2 * μm)))
  have hp_gt1 : 1 < p_min := lt_min hθ (lt_min (by norm_num) (lt_min (by linarith only [hμp]) (by linarith only [hμm])))
  have hstep_bd : ∀ t : ℕ, Tstart ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) ≤ (‖wHat‖ + Cns + 2 * Ktot) * (t : ℝ) ^ (-p_min) := by
    intro t ht
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have hC1_nn : 0 ≤ ‖wHat‖ + Cns + 2 * Ktot := by linarith only [norm_nonneg wHat, hCns, hKtot]
    by_cases hbig : 1 ≤ ‖projVec V1 (r t)‖
    · have hle := hneg2 t (by omega) hbig
      have hnp : -C2 * (t : ℝ) ^ (-1 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hC2]) (Real.rpow_nonneg (le_of_lt htp) _)
      exact le_trans hle (le_trans hnp (mul_nonneg hC1_nn (Real.rpow_nonneg (le_of_lt htp) _)))
    · push Not at hbig
      rw [hdecomp t (by omega)]
      have h1 : inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) ≤ ‖wHat‖ * (t : ℝ) ^ (-2 : ℝ) := by
        have hlb := log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))
        have hd_nn : 0 ≤ (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) := sub_nonneg.mpr hlb.2
        have hd_le : (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, ← inv_pow]
          have hhalf : (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ)⁻¹ ^ 2 / 2 := by linarith only [hlb.1]
          linarith only [hhalf, sq_nonneg (t : ℝ)⁻¹]
        have hip_le : inner ℝ wHat (r t) ≤ ‖wHat‖ := by
          calc inner ℝ wHat (r t)
              = inner ℝ (projVec V1 wHat) (r t) := by rw [projVec_self V1 hwHat_V1]
            _ = inner ℝ wHat (projVec V1 (r t)) := projVec_inner_eq_left V1 wHat (r t)
            _ ≤ ‖wHat‖ * ‖projVec V1 (r t)‖ := real_inner_le_norm _ _
            _ ≤ ‖wHat‖ * 1 := mul_le_mul_of_nonneg_left (le_of_lt hbig) (norm_nonneg _)
            _ = ‖wHat‖ := mul_one _
        calc inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹))
            ≤ ‖wHat‖ * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) := mul_le_mul_of_nonneg_right hip_le hd_nn
          _ ≤ ‖wHat‖ * (t : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hd_le (norm_nonneg _)
      have h2 := hns_le t (by omega)
      have h3 := hsup_le t (by omega)
      have hp1 : (t : ℝ) ^ (-2 : ℝ) ≤ (t : ℝ) ^ (-p_min) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_min]; linarith only [min_le_right θ (min 2 (min (1 + 2 * μp) (1 + 2 * μm))), min_le_left 2 (min (1 + 2 * μp) (1 + 2 * μm))])
      have hp2 : (t : ℝ) ^ (-θ) ≤ (t : ℝ) ^ (-p_min) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_min]; linarith only [min_le_left θ (min 2 (min (1 + 2 * μp) (1 + 2 * μm)))])
      have hp3 : (t : ℝ) ^ (-(1 + 2 * μp)) ≤ (t : ℝ) ^ (-p_min) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_min]; linarith only [min_le_right θ (min 2 (min (1 + 2 * μp) (1 + 2 * μm))), min_le_right 2 (min (1 + 2 * μp) (1 + 2 * μm)), min_le_left (1 + 2 * μp) (1 + 2 * μm)])
      have hp4 : (t : ℝ) ^ (-(1 + 2 * μm)) ≤ (t : ℝ) ^ (-p_min) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_min]; linarith only [min_le_right θ (min 2 (min (1 + 2 * μp) (1 + 2 * μm))), min_le_right 2 (min (1 + 2 * μp) (1 + 2 * μm)), min_le_right (1 + 2 * μp) (1 + 2 * μm)])
      have ha := mul_le_mul_of_nonneg_left hp1 (norm_nonneg wHat)
      have hb := mul_le_mul_of_nonneg_left hp2 (le_of_lt hCns)
      have hc := mul_le_mul_of_nonneg_left (add_le_add hp3 hp4) (le_of_lt hKtot)
      linarith only [h1, h2, h3, ha, hb, hc]
  have hpsumm : Summable (fun t : ℕ => (t : ℝ) ^ (-p_min)) := Real.summable_nat_rpow.mpr (by linarith only [hp_gt1])
  set Btail := ‖r Tstart‖ ^ 2 + (∑' t : ℕ, ‖r (t + 1) - r t‖ ^ 2) +
    2 * (‖wHat‖ + Cns + 2 * Ktot) * (∑' t : ℕ, (t : ℝ) ^ (-p_min))
  have htail_bd : ∀ t : ℕ, Tstart ≤ t → ‖r t‖ ^ 2 ≤ Btail := by
    intro t ht
    have htel : ‖r t‖ ^ 2 - ‖r Tstart‖ ^ 2 = ∑ u ∈ Finset.Ico Tstart t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) :=
      (Finset.sum_Ico_sub (fun u => ‖r u‖ ^ 2) ht).symm
    have hle_sum : ∑ u ∈ Finset.Ico Tstart t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) ≤
        (∑ u ∈ Finset.Ico Tstart t, ‖r (u + 1) - r u‖ ^ 2) +
        2 * (‖wHat‖ + Cns + 2 * Ktot) * (∑ u ∈ Finset.Ico Tstart t, (u : ℝ) ^ (-p_min)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro u hu
      have hu' := Finset.mem_Ico.mp hu
      have hsq : ‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2 = ‖r (u + 1) - r u‖ ^ 2 + 2 * inner ℝ (r (u + 1) - r u) (r u) := by
        have : r (u + 1) = (r (u + 1) - r u) + r u := by abel
        conv_lhs => rw [this, norm_add_sq_real]
        ring
      have hst := hstep_bd u hu'.1
      linarith only [hsq, hst]
    have hs1 := hdiff_summ.sum_le_tsum (Finset.Ico Tstart t) (fun _ _ => sq_nonneg _)
    have hs2 := hpsumm.sum_le_tsum (Finset.Ico Tstart t) (fun u _ => Real.rpow_nonneg (Nat.cast_nonneg u) _)
    have hC1_nn : 0 ≤ 2 * (‖wHat‖ + Cns + 2 * Ktot) := by linarith only [norm_nonneg wHat, hCns, hKtot]
    have hs2' := mul_le_mul_of_nonneg_left hs2 hC1_nn
    simp only [Btail]
    linarith only [htel, hle_sum, hs1, hs2']
  set C0 := max (Real.sqrt (max Btail 1)) (1 + ∑ u ∈ Finset.range Tstart, ‖r u‖)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun u _ => norm_nonneg (r u))))
    (le_max_right _ _)
  refine ⟨C0, hC0_pos, fun t _ => ?_⟩
  by_cases ht : Tstart ≤ t
  · calc ‖r t‖ = Real.sqrt (‖r t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (max Btail 1) := Real.sqrt_le_sqrt (le_trans (htail_bd t ht) (le_max_left _ _))
      _ ≤ C0 := le_max_left _ _
  · push Not at ht
    have h1 : ‖r t‖ ≤ ∑ u ∈ Finset.range Tstart, ‖r u‖ :=
      Finset.single_le_sum (fun u _ => norm_nonneg (r u)) (Finset.mem_range.mpr ht)
    exact le_trans h1 (le_trans (by linarith only []) (le_max_right _ _))

private lemma correlation_bound_base {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 wHat wTilde : Euc d) (α : Fin N → ℝ)
    (μp μm up um θ : ℝ)
    (hsep : isLinSep X) (hloss : isValidLoss ℓ β)
    (hμp : 0 < μp) (hμm : 0 < μm)
    (hup : ∀ u : ℝ, up < u → -deriv ℓ u ≤ (1 + Real.exp (-μp * u)) * Real.exp (-u))
    (hlo : ∀ u : ℝ, um < u → Real.exp (-u) * (1 - Real.exp (-μm * u)) ≤ -deriv ℓ u)
    (hη0 : 0 < η) (hη1 : η < 2 / (β * sigmaMaxSq X))
    (hm : isMaxMargin X wHat) (hkkt : isKKTAlpha X wHat α)
    (hwt : ∀ n ∈ supportFinset X wHat, η * Real.exp (-inner ℝ (X n) wTilde) = α n)
    (hθ : 1 < θ) (hθle : ∀ n : Fin N, n ∉ supportFinset X wHat → θ ≤ inner ℝ (X n) wHat) :
    let w := gdIter X ℓ η w0
    let r := fun t : ℕ => w t - Real.log (t : ℝ) • wHat - wTilde
    let S := supportFinset X wHat
    let V1 := Submodule.span ℝ ((fun n => X n) '' (S : Set (Fin N)))
    (∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℕ, 1 ≤ t → ‖r t‖ ≤ C0) ∧
    (∀ ε1 : ℝ, 0 < ε1 → ∃ C2 : ℝ, 0 < C2 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
      ε1 ≤ ‖projVec V1 (r t)‖ →
      inner ℝ (r (t + 1) - r t) (r t) ≤ -C2 * (t : ℝ) ^ (-1 : ℝ)) := by
  intro w r S V1
  have hconv := prove_claim_1 N d hN hd X ℓ β η w0 hsep hloss hη0 hη1
  have hsm := empLoss_betaSmooth hN hsep hloss
  have hgd := prove_claim_9 d (empLoss X ℓ) (empGrad X ℓ) (β * sigmaMaxSq X) η w0 hsm
    (fun v => Finset.sum_nonneg (fun n _ => le_of_lt (hloss.2.2.1 _))) hη0 hη1
  have hEqGD : gdGen (empGrad X ℓ) η w0 = w := by
    funext t; induction t with
    | zero => rfl
    | succ t ih => simp [gdGen, w, gdIter, ih]
  rw [hEqGD] at hgd
  have hwHat_sum : wHat = η • ∑ n ∈ S, Real.exp (-inner ℝ (X n) wTilde) • X n := by
    rw [hkkt.1, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun n _ hn => by
      rcases hkkt.2 n with ⟨_, heq⟩ | ⟨h0, _⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩) hn
      · simp [h0])]
    apply Finset.sum_congr rfl; intro n hn
    rw [smul_smul, hwt n hn]
  have hwHat_V1 : wHat ∈ V1 := by
    rw [hwHat_sum]
    exact V1.smul_mem _ (V1.sum_mem (fun n hn => V1.smul_mem _ (Submodule.subset_span ⟨n, hn, rfl⟩)))
  -- Key identity: ⟨r(t+1)-r(t), r(t)⟩ = ⟨wHat, r(t)⟩(t⁻¹ - log(1+t⁻¹)) + non-SV + SV
  have hdecomp : ∀ t : ℕ, 1 ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) =
      inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) +
      (∑ n ∈ Finset.univ.filter (fun n : Fin N => n ∉ S),
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) +
      (∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) := by
    intro t ht
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlog_sub : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) = Real.log (1 + (t : ℝ)⁻¹) := by
      rw [← Real.log_div (by positivity) (ne_of_gt htp)]
      congr 1; push_cast; field_simp [ne_of_gt htp]
    have hstep : r (t + 1) - r t = -(η • empGrad X ℓ (w t)) - Real.log (1 + (t : ℝ)⁻¹) • wHat := by
      simp only [r, w, gdIter, ← hlog_sub, sub_smul]; abel
    rw [hstep, inner_sub_left, inner_neg_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    have hgrad_ip : -η * inner ℝ (empGrad X ℓ (w t)) (r t) =
        ∑ n : Fin N, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) := by
      simp only [empGrad, sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [show -(η * inner ℝ (empGrad X ℓ (w t)) (r t)) = -η * inner ℝ (empGrad X ℓ (w t)) (r t) by ring, hgrad_ip]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N => n ∈ S)
      (fun n => η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t))).symm
    have hS_eq : Finset.univ.filter (fun n : Fin N => n ∈ S) = S := by ext n; simp
    rw [hsplit, hS_eq]
    have hw_ip : inner ℝ wHat (r t) * (t : ℝ)⁻¹ =
        ∑ n ∈ S, η * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * inner ℝ (X n) (r t) := by
      rw [hwHat_sum, inner_smul_left, RCLike.conj_to_real, sum_inner, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n _; rw [inner_smul_left, RCLike.conj_to_real]; ring
    have hcomb : ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) =
        (∑ n ∈ S, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) -
        (∑ n ∈ S, η * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * inner ℝ (X n) (r t)) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n _; ring
    rw [hcomb, ← hw_ip]; ring
  have hwr_small : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → |inner ℝ wHat (r t)| ≤ ε * (t : ℝ) :=
    corr_wr_small w (fun u => empGrad X ℓ (w u)) w0 wHat wTilde η hη0 rfl (fun _ => rfl) hgd.1
  -- Helper: non-support vector sum bound ≤ C_ns * t^{-θ}
  have hns_bound : ∃ Cns : ℝ, 0 < Cns ∧ ∃ Tns : ℕ, 2 ≤ Tns ∧ ∀ t : ℕ, Tns ≤ t →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N => n ∉ S),
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤ Cns * (t : ℝ) ^ (-θ) := by
    let Sns := Finset.univ.filter (fun n : Fin N => n ∉ S)
    have hT_margin : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → max up um < inner ℝ (w t) (X n) := by
      intro n; exact (Filter.eventually_atTop.mp ((hconv.2.2 n).eventually_gt_atTop (max up um)))
    let Tfun : Fin N → ℕ := fun n => Classical.choose (hT_margin n)
    set Tns := max 2 (Finset.univ.sup Tfun)
    set Cns := 1 + ∑ n ∈ Sns, η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp))
    refine ⟨Cns, by
      apply add_pos_of_pos_of_nonneg one_pos
      apply Finset.sum_nonneg; intro n _; positivity, Tns, le_max_left _ _, fun t ht => ?_⟩
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans (le_max_left _ _) ht)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_left _ _) ht)
    have hterm : ∀ n ∈ Sns,
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
        η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp)) * (t : ℝ) ^ (-θ) := by
      intro n hn
      have hnS : n ∉ S := (Finset.mem_filter.mp hn).2
      have hθn : θ ≤ inner ℝ (X n) wHat := hθle n hnS
      set z := inner ℝ (X n) (r t)
      by_cases hz : 0 ≤ z
      · have hgt_up : up < inner ℝ (w t) (X n) := by
          have ht_n : Tfun n ≤ t := le_trans (Finset.le_sup (Finset.mem_univ n)) (le_trans (le_max_right _ _) ht)
          exact lt_of_le_of_lt (le_max_left _ _) (Classical.choose_spec (hT_margin n) t ht_n)
        have hu_eq : inner ℝ (w t) (X n) = Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z := by
          simp only [z, r, inner_sub_right, inner_smul_right, real_inner_comm (X n)]; ring
        have h1 := hup _ hgt_up
        rw [hu_eq] at h1
        have he_base : Real.exp (-(Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) =
            (t : ℝ) ^ (-inner ℝ (X n) wHat) * Real.exp (-inner ℝ (X n) wTilde) * Real.exp (-z) := by
          rw [show -(Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z) =
              Real.log (t : ℝ) * (-inner ℝ (X n) wHat) + (-inner ℝ (X n) wTilde) + (-z) by ring,
            Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos htp]
        have he_p : Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) ≤
            Real.exp (-μp * inner ℝ (X n) wTilde) * Real.exp (-μp * z) := by
          have hlog_nn : 0 ≤ Real.log (t : ℝ) * inner ℝ (X n) wHat :=
            mul_nonneg (Real.log_nonneg ht1) (le_trans (by linarith) hθn)
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hpow_le : (t : ℝ) ^ (-inner ℝ (X n) wHat) ≤ (t : ℝ) ^ (-θ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        have hb1 : Real.exp (-z) * z ≤ 1 := exp_neg_mul_le_one z
        have hb2 : Real.exp (-μp * z) * Real.exp (-z) * z ≤ (1 + μp)⁻¹ := by
          rw [← Real.exp_add, show -μp * z + -z = -(1 + μp) * z by ring]
          exact exp_neg_mul_nonneg_le_const (by linarith) z
        calc η * (-deriv ℓ (inner ℝ (w t) (X n))) * z
            = η * (-deriv ℓ (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * z := by rw [hu_eq]
          _ ≤ η * ((1 + Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z))) *
                Real.exp (-(Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z))) * z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt hη0)) hz
          _ = η * Real.exp (-inner ℝ (X n) wTilde) * (t : ℝ) ^ (-inner ℝ (X n) wHat) *
                (Real.exp (-z) * z + Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) *
                  (Real.exp (-z) * z)) := by rw [he_base]; ring
          _ ≤ η * Real.exp (-inner ℝ (X n) wTilde) * (t : ℝ) ^ (-θ) *
                (1 + Real.exp (-μp * inner ℝ (X n) wTilde) * (1 + μp)⁻¹) := by
              have hinner : Real.exp (-z) * z +
                  Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * (Real.exp (-z) * z) ≤
                  1 + Real.exp (-μp * inner ℝ (X n) wTilde) * (1 + μp)⁻¹ := by
                have hnn : 0 ≤ Real.exp (-z) * z := mul_nonneg (le_of_lt (Real.exp_pos _)) hz
                have h2 : Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * (Real.exp (-z) * z) ≤
                    Real.exp (-μp * inner ℝ (X n) wTilde) * (Real.exp (-μp * z) * Real.exp (-z) * z) := by
                  calc _ ≤ (Real.exp (-μp * inner ℝ (X n) wTilde) * Real.exp (-μp * z)) * (Real.exp (-z) * z) :=
                        mul_le_mul_of_nonneg_right he_p hnn
                    _ = _ := by ring
                have h3 := mul_le_mul_of_nonneg_left hb2 (le_of_lt (Real.exp_pos (-μp * inner ℝ (X n) wTilde)))
                linarith only [hb1, h2, h3]
              have hleft : η * Real.exp (-inner ℝ (X n) wTilde) * (t : ℝ) ^ (-inner ℝ (X n) wHat) ≤
                  η * Real.exp (-inner ℝ (X n) wTilde) * (t : ℝ) ^ (-θ) := by gcongr
              have hnn1 : 0 ≤ Real.exp (-z) * z + Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * (Real.exp (-z) * z) := by positivity
              exact mul_le_mul hleft hinner hnn1 (by positivity)
          _ = η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp)) * (t : ℝ) ^ (-θ) := by
              rw [div_eq_mul_inv]; ring
      · push Not at hz
        have hnp : η * (-deriv ℓ (inner ℝ (w t) (X n))) * z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hη0) (by linarith [hloss.2.2.2.1 (inner ℝ (w t) (X n))])) (le_of_lt hz)
        exact le_trans hnp (by positivity)
    calc ∑ n ∈ Sns, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)
        ≤ ∑ n ∈ Sns, η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp)) * (t : ℝ) ^ (-θ) :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Sns, η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp))) * (t : ℝ) ^ (-θ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Cns * (t : ℝ) ^ (-θ) := by simp only [Cns]; nlinarith [Real.rpow_nonneg (le_of_lt htp) (-θ)]
  obtain ⟨Cns, hCns, Tns, hTns, hns_le⟩ := hns_bound
  -- Per-support-vector constants from support_term_quad_bound
  have hsup_data : ∀ n : Fin N, ∃ K1 : ℝ, 0 < K1 ∧ ∃ U0 : ℝ, ∃ T0 : ℕ, 2 ≤ T0 ∧
      ∀ (t : ℕ), T0 ≤ t → ∀ (z g : ℝ),
        U0 ≤ Real.log (t : ℝ) + inner ℝ (X n) wTilde + z → g < 0 →
        (-g ≤ (1 + Real.exp (-μp * (Real.log (t : ℝ) + inner ℝ (X n) wTilde + z))) * Real.exp (-(Real.log (t : ℝ) + inner ℝ (X n) wTilde + z))) →
        (Real.exp (-(Real.log (t : ℝ) + inner ℝ (X n) wTilde + z)) * (1 - Real.exp (-μm * (Real.log (t : ℝ) + inner ℝ (X n) wTilde + z))) ≤ -g) →
        -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + g) * z ≤
          (if |z| ≤ (1 / 2 : ℝ) then -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * z ^ 2 else 0) +
          K1 * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) :=
    fun n => support_term_quad_bound hμp hμm
  let Kfun : Fin N → ℝ := fun n => Classical.choose (hsup_data n)
  let Ufun : Fin N → ℝ := fun n => Classical.choose (Classical.choose_spec (hsup_data n)).2
  let Tfun : Fin N → ℕ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hsup_data n)).2)
  have hTu : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → max (max up um) (Ufun n) < inner ℝ (w t) (X n) :=
    fun n => Filter.eventually_atTop.mp ((hconv.2.2 n).eventually_gt_atTop _)
  let Tufun : Fin N → ℕ := fun n => Classical.choose (hTu n)
  set Tbase := max (max Tns 2) (max (Finset.univ.sup Tfun) (Finset.univ.sup Tufun))
  set Ktot := 1 + ∑ n ∈ S, η * Kfun n
  have hKtot : 0 < Ktot := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun n _ => mul_nonneg (le_of_lt hη0) (le_of_lt (Classical.choose_spec (hsup_data n)).1)))
  have hsup_le : ∀ t : ℕ, Tbase ≤ t →
      ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
      Ktot * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
    intro t ht
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
    calc ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)
        ≤ ∑ n ∈ S, η * (Kfun n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm)))) := by
          apply Finset.sum_le_sum; intro n hn
          have hT1 : Tfun n ≤ t := le_trans (Finset.le_sup (Finset.mem_univ n)) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
          have hT2 : Tufun n ≤ t := le_trans (Finset.le_sup (Finset.mem_univ n)) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
          have hm_n : inner ℝ wHat (X n) = 1 := (Finset.mem_filter.mp hn).2
          have hu_eq : inner ℝ (w t) (X n) = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
            calc inner ℝ (w t) (X n)
                = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (X n) := by congr 1; simp only [r]; abel
              _ = Real.log (t : ℝ) * inner ℝ wHat (X n) + inner ℝ wTilde (X n) + inner ℝ (r t) (X n) := by
                    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
              _ = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
                    rw [hm_n, mul_one, real_inner_comm wTilde (X n), real_inner_comm (r t) (X n)]
          have hu_gt := Classical.choose_spec (hTu n) t hT2
          have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsup_data n)).2)).2 t hT1
            (inner ℝ (X n) (r t)) (deriv ℓ (inner ℝ (w t) (X n)))
            (by rw [← hu_eq]; exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu_gt))
            (hloss.2.2.2.1 _)
            (by rw [← hu_eq]; exact hup _ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu_gt))
            (by rw [← hu_eq]; exact hlo _ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu_gt))
          have hif_np : (if |inner ℝ (X n) (r t)| ≤ (1 / 2 : ℝ) then -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * inner ℝ (X n) (r t) ^ 2 else 0) ≤ 0 := by
            split_ifs
            · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt htp))) (le_of_lt (Real.exp_pos _))) (sq_nonneg _)
            · exact le_rfl
          have h1 : -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
              Kfun n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by linarith
          calc η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)
              = η * (-((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) := by ring
            _ ≤ η * (Kfun n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm)))) :=
                mul_le_mul_of_nonneg_left h1 (le_of_lt hη0)
      _ = (∑ n ∈ S, η * Kfun n) * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; ring
      _ ≤ Ktot * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
          have hK : ∑ n ∈ S, η * Kfun n ≤ Ktot := by simp only [Ktot]; linarith only []
          exact mul_le_mul_of_nonneg_right hK
            (add_nonneg (Real.rpow_nonneg (le_of_lt htp) _) (Real.rpow_nonneg (le_of_lt htp) _))
  -- Part 2: when ‖P1 r(t)‖ ≥ ε1, inner (r(t+1)-r(t)) (r(t)) ≤ -C2 * t^{-1}
  have hpart2 : ∀ ε1 : ℝ, 0 < ε1 → ∃ C2 : ℝ, 0 < C2 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
      ε1 ≤ ‖projVec V1 (r t)‖ →
      inner ℝ (r (t + 1) - r t) (r t) ≤ -C2 * (t : ℝ) ^ (-1 : ℝ) := by
    intro ε1 hε1
    obtain ⟨cV, hcV, hVle⟩ := norm_proj_equiv_finset X S
    have hSne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : wHat = 0 := by simp [hwHat_sum, hemp]
      have h0 := hm.1 ⟨0, hN⟩; simp [this] at h0; linarith
    set ε2 := cV * ε1 / (S.card : ℝ)
    have hε2 : 0 < ε2 := div_pos (mul_pos hcV hε1) (Nat.cast_pos.mpr hSne.card_pos)
    have hneg_d : ∀ n : Fin N, ∃ K2 : ℝ, 0 < K2 ∧ ∃ U0 : ℝ, ∃ T0 : ℕ, 2 ≤ T0 ∧
        ∀ (t : ℕ), T0 ≤ t → ∀ (z g : ℝ),
          ε2 ≤ |z| → U0 ≤ Real.log (t : ℝ) + inner ℝ (X n) wTilde + z →
          (-g ≤ (1 + Real.exp (-μp * (Real.log (t : ℝ) + inner ℝ (X n) wTilde + z))) * Real.exp (-(Real.log (t : ℝ) + inner ℝ (X n) wTilde + z))) →
          (Real.exp (-(Real.log (t : ℝ) + inner ℝ (X n) wTilde + z)) * (1 - Real.exp (-μm * (Real.log (t : ℝ) + inner ℝ (X n) wTilde + z))) ≤ -g) →
          -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + g) * z ≤ -K2 * (t : ℝ)⁻¹ :=
      fun n => support_term_neg_bound hμp hμm hε2
    let K2f : Fin N → ℝ := fun n => Classical.choose (hneg_d n)
    let U2f : Fin N → ℝ := fun n => Classical.choose (Classical.choose_spec (hneg_d n)).2
    let T2f : Fin N → ℕ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hneg_d n)).2)
    have hTu2 : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → max (max up um) (U2f n) < inner ℝ (w t) (X n) :=
      fun n => Filter.eventually_atTop.mp ((hconv.2.2 n).eventually_gt_atTop _)
    let Tu2f : Fin N → ℕ := fun n => Classical.choose (hTu2 n)
    set Kmin := S.inf' hSne (fun n => η * K2f n)
    have hKmin : 0 < Kmin := (Finset.lt_inf'_iff hSne).mpr (fun n _ => mul_pos hη0 (Classical.choose_spec (hneg_d n)).1)
    -- Make first term ≤ (Kmin/4) t^{-1}, non-SV ≤ (Kmin/4) t^{-1}, and SV error ≤ (Kmin/4) t^{-1}
    obtain ⟨Tw, hTw⟩ := hwr_small (Kmin / 4) (by linarith only [hKmin])
    set τ := min θ (min (1 + 2 * μp) (1 + 2 * μm)) - 1
    have hτ : 0 < τ := by simp only [τ]; linarith only [lt_min hθ (lt_min (by linarith only [hμp] : 1 < 1 + 2 * μp) (by linarith only [hμm] : 1 < 1 + 2 * μm))]
    obtain ⟨Tt, hTt⟩ := exists_nat_ge (max 2 ((4 * (Cns + 2 * Ktot) / Kmin) ^ (1 / τ)))
    set t2 := max (max Tbase Tw) (max Tt (max (Finset.univ.sup T2f) (Finset.univ.sup Tu2f)))
    refine ⟨Kmin / 4, by linarith only [hKmin], t2, fun t ht hPge => ?_⟩
    have ht_base : Tbase ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt ht)
    have ht_w : Tw ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt ht)
    have ht_t : Tt ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt ht)
    have ht1_pos : 1 ≤ t := by
      have : 2 ≤ Tt := by exact_mod_cast le_trans (le_max_left _ _) hTt
      omega
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ht1_pos
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1_pos
    have hd_t := hdecomp t ht1_pos
    rw [hd_t, Real.rpow_neg_one]
    -- Bound 1st term
    have h1 : inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) ≤ (Kmin / 4) * (t : ℝ)⁻¹ :=
      corr_log_term_le htp (by linarith only [hKmin]) (le_trans (le_abs_self _) (hTw t ht_w))
    -- Bound 2nd term + SV error
    have hpow_le : (t : ℝ) ^ (-θ) ≤ (t : ℝ) ^ (-(1 + τ)) ∧ (t : ℝ) ^ (-(1 + 2 * μp)) ≤ (t : ℝ) ^ (-(1 + τ)) ∧
        (t : ℝ) ^ (-(1 + 2 * μm)) ≤ (t : ℝ) ^ (-(1 + τ)) :=
      ⟨Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [τ]; linarith [min_le_left θ (min (1 + 2 * μp) (1 + 2 * μm))]),
       Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [τ]; linarith [min_le_right θ (min (1 + 2 * μp) (1 + 2 * μm)), min_le_left (1 + 2 * μp) (1 + 2 * μm)]),
       Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [τ]; linarith [min_le_right θ (min (1 + 2 * μp) (1 + 2 * μm)), min_le_right (1 + 2 * μp) (1 + 2 * μm)])⟩
    have hτ_le : (Cns + 2 * Ktot) * (t : ℝ) ^ (-(1 + τ)) ≤ (Kmin / 4) * (t : ℝ)⁻¹ :=
      corr_tau_le (by linarith only [hCns, hKtot]) hKmin hτ htp
        (le_trans (le_max_right _ _) (le_trans hTt (by exact_mod_cast ht_t)))
    have h2 : ∑ n ∈ Finset.univ.filter (fun n : Fin N => n ∉ S),
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤ Cns * (t : ℝ) ^ (-(1 + τ)) :=
      le_trans (hns_le t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_base))
        (mul_le_mul_of_nonneg_left hpow_le.1 (le_of_lt hCns))
    -- Pick k0 ∈ S with |x_{k0}^T r(t)| ≥ ε2
    have hex_k : ∃ k0 ∈ S, ε2 ≤ |inner ℝ (X k0) (r t)| := by
      have hsum_ge : (S.card : ℝ) * ε2 ≤ ∑ n ∈ S, |inner ℝ (X n) (r t)| := by
        have h1 : (S.card : ℝ) * ε2 = cV * ε1 := mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hSne.card_pos))
        rw [h1]; exact le_trans (mul_le_mul_of_nonneg_left hPge (le_of_lt hcV)) (hVle (r t))
      by_contra hall; push Not at hall
      have := Finset.sum_lt_sum_of_nonempty hSne hall
      simp only [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    obtain ⟨k0, hk0, hge_k0⟩ := hex_k
    have h3_k0 : η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X k0) wTilde) + deriv ℓ (inner ℝ (w t) (X k0))) * inner ℝ (X k0) (r t) ≤
        -Kmin * (t : ℝ)⁻¹ := by
      have hT1 : T2f k0 ≤ t := le_trans (Finset.le_sup (Finset.mem_univ k0)) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_of_lt ht)))
      have hT2 : Tu2f k0 ≤ t := le_trans (Finset.le_sup (Finset.mem_univ k0)) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_of_lt ht)))
      have hm_k : inner ℝ wHat (X k0) = 1 := (Finset.mem_filter.mp hk0).2
      have hu_eq : inner ℝ (w t) (X k0) = Real.log (t : ℝ) + inner ℝ (X k0) wTilde + inner ℝ (X k0) (r t) := by
        calc inner ℝ (w t) (X k0)
            = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (X k0) := by congr 1; simp only [r]; abel
          _ = Real.log (t : ℝ) * inner ℝ wHat (X k0) + inner ℝ wTilde (X k0) + inner ℝ (r t) (X k0) := by
                simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          _ = Real.log (t : ℝ) + inner ℝ (X k0) wTilde + inner ℝ (X k0) (r t) := by
                rw [hm_k, mul_one, real_inner_comm wTilde (X k0), real_inner_comm (r t) (X k0)]
      have hu_gt := Classical.choose_spec (hTu2 k0) t hT2
      have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hneg_d k0)).2)).2 t hT1
        (inner ℝ (X k0) (r t)) (deriv ℓ (inner ℝ (w t) (X k0))) hge_k0
        (by rw [← hu_eq]; exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu_gt))
        (by rw [← hu_eq]; exact hup _ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu_gt))
        (by rw [← hu_eq]; exact hlo _ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu_gt))
      have hmin_le : Kmin ≤ η * K2f k0 := Finset.inf'_le _ hk0
      have hmul := mul_le_mul_of_nonneg_left hspec (le_of_lt hη0)
      have hmr := mul_le_mul_of_nonneg_right hmin_le (inv_nonneg.mpr (le_of_lt htp))
      linarith only [hmul, hmr]
    have h3_rest : ∑ n ∈ S.erase k0,
        η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
        2 * Ktot * (t : ℝ) ^ (-(1 + τ)) := by
      calc _ ≤ ∑ n ∈ S.erase k0, η * (Kfun n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm)))) := by
            apply Finset.sum_le_sum; intro n hn
            have hT1 : Tfun n ≤ t := le_trans (Finset.le_sup (Finset.mem_univ n)) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_base)
            have hT2 : Tufun n ≤ t := le_trans (Finset.le_sup (Finset.mem_univ n)) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_base)
            have hm_n : inner ℝ wHat (X n) = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hn)).2
            have hu_eq : inner ℝ (w t) (X n) = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
              calc inner ℝ (w t) (X n)
                  = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (X n) := by congr 1; simp only [r]; abel
                _ = Real.log (t : ℝ) * inner ℝ wHat (X n) + inner ℝ wTilde (X n) + inner ℝ (r t) (X n) := by
                      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
                _ = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
                      rw [hm_n, mul_one, real_inner_comm wTilde (X n), real_inner_comm (r t) (X n)]
            have hu_gt := Classical.choose_spec (hTu n) t hT2
            have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsup_data n)).2)).2 t hT1
              (inner ℝ (X n) (r t)) (deriv ℓ (inner ℝ (w t) (X n)))
              (by rw [← hu_eq]; exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu_gt))
              (hloss.2.2.2.1 _)
              (by rw [← hu_eq]; exact hup _ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu_gt))
              (by rw [← hu_eq]; exact hlo _ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu_gt))
            have hif_np : (if |inner ℝ (X n) (r t)| ≤ (1 / 2 : ℝ) then -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * inner ℝ (X n) (r t) ^ 2 else 0) ≤ 0 := by
              split_ifs
              · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt htp))) (le_of_lt (Real.exp_pos _))) (sq_nonneg _)
              · exact le_rfl
            have h1 : -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
                Kfun n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by linarith
            calc _ = η * (-((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_of_lt hη0)
        _ ≤ ∑ n ∈ S, η * (Kfun n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun n _ _ => mul_nonneg (le_of_lt hη0) (mul_nonneg (le_of_lt (Classical.choose_spec (hsup_data n)).1) (by positivity)))
        _ = (∑ n ∈ S, η * Kfun n) * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; ring
        _ ≤ Ktot * (2 * (t : ℝ) ^ (-(1 + τ))) := by
            apply mul_le_mul (by simp only [Ktot]; linarith) (by linarith [hpow_le.2.1, hpow_le.2.2]) (by positivity) (le_of_lt hKtot)
        _ = 2 * Ktot * (t : ℝ) ^ (-(1 + τ)) := by ring
    have h3 : ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
        -Kmin * (t : ℝ)⁻¹ + 2 * Ktot * (t : ℝ) ^ (-(1 + τ)) := by
      rw [← Finset.add_sum_erase S _ hk0]; linarith only [h3_k0, h3_rest]
    have hKp : 0 ≤ Kmin * (t : ℝ)⁻¹ := mul_nonneg (le_of_lt hKmin) (inv_nonneg.mpr (le_of_lt htp))
    linarith only [h1, h2, h3, hτ_le, hKp]
  have hrbdd : ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℕ, 1 ≤ t → ‖r t‖ ≤ C0 :=
    corr_r_bdd X ℓ β η w0 wHat wTilde w r S V1 μp μm θ Cns Ktot Tbase
      hθ hμp hμm hη0 hloss hm hCns hKtot hwHat_V1 (fun _ => rfl) (fun _ => rfl)
      hgd.1 hdecomp (fun t ht => hns_le t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht))
      hsup_le hpart2
  exact ⟨hrbdd, hpart2⟩

-- Tail of Part 3: Lemma 11 (claim_10), Theorem 9 (claim_8), Theorem 4 (claim_3)

-- Helper: harmonic sum diverges (∑_{u=T}^{t-1} 1/u → ∞).
private lemma harmonic_tail_diverges (T : ℕ) (B : ℝ) :
    ∃ t : ℕ, T ≤ t ∧ B ≤ ∑ u ∈ Finset.Ico T t, (u : ℝ)⁻¹ := by
  have hnot : ¬ Summable (fun k : ℕ => ((k + max T 1 : ℕ) : ℝ)⁻¹) := by
    intro hsum
    have : Summable (fun n : ℕ => ((n : ℝ) ^ (1 : ℝ))⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n + max T 1 : ℕ) : ℝ)⁻¹) := hsum
      have h2 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹) (max T 1)).mp (by simpa using h1)
      simpa using h2
    exact absurd (Real.summable_nat_rpow_inv.mp this) (by norm_num)
  have h_unbounded : ∃ n : ℕ, B ≤ ∑ k ∈ Finset.range n, ((k + max T 1 : ℕ) : ℝ)⁻¹ := by
    by_contra hall; push Not at hall
    exact hnot (summable_of_sum_range_le (fun k => by positivity) (fun n => le_of_lt (hall n)))
  obtain ⟨n, hn⟩ := h_unbounded
  refine ⟨max T 1 + n, by omega, ?_⟩
  have hsub : ∑ k ∈ Finset.range n, ((k + max T 1 : ℕ) : ℝ)⁻¹ =
      ∑ u ∈ Finset.Ico (max T 1) (max T 1 + n), (u : ℝ)⁻¹ := by
    refine Finset.sum_nbij (fun k => k + max T 1) ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; dsimp at hab; omega
    · intro u hu; have hu' := Finset.mem_Ico.mp hu
      exact ⟨u - max T 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro k _; rfl
  rw [hsub] at hn
  exact le_trans hn (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico (le_max_left T 1) le_rfl) (fun _ _ _ => by positivity))

-- Helper: existence of wTilde in Theorem 9 / Theorem 4 (when α_n > 0 on S and X_S linearly independent).
private lemma exists_wTilde_of_li {N d : ℕ} {X : Fin N → Euc d} {S : Finset (Fin N)}
    (hli : LinearIndependent ℝ (fun n : S => X n.1)) (c : Fin N → ℝ) (wBase : Euc d) :
    ∃ wTilde : Euc d,
      (∀ n ∈ S, inner ℝ (X n) wTilde = c n) ∧
      (∀ z : Euc d, (∀ n ∈ S, inner ℝ z (X n) = 0) → inner ℝ wTilde z = inner ℝ wBase z) := by
  let V := Submodule.span ℝ ((fun n => X n) '' (S : Set (Fin N)))
  let L : V →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v n => inner ℝ (X n.1) v.1
      map_add' := fun a b => by funext n; simp [inner_add_right]
      map_smul' := fun r a => by funext n; simp [inner_smul_right] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have horth : v.1 ∈ Vᗮ := by
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp [inner_add_left, ha, hb])
        (fun r a _ ha => by simp [inner_smul_left, ha]) hu
      rintro _ ⟨n, hn, rfl⟩
      exact congrFun hv ⟨n, hn⟩
    exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal V v.1).mp horth v.1 v.2))
  have hrank : Module.finrank ℝ V = Fintype.card S := by
    have hEq : V = Submodule.span ℝ (Set.range (fun n : S => X n.1)) := by
      change Submodule.span ℝ ((fun n => X n) '' (S : Set (Fin N))) = _
      congr 1; ext v; simp
    rw [hEq, finrank_span_eq_card hli]
  have hsurj : Function.Surjective L := by
    have hdim : Module.finrank ℝ V = Module.finrank ℝ (S → ℝ) := by
      rw [hrank, Module.finrank_pi_fintype]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLinj
  obtain ⟨vSol, hvSol⟩ := hsurj (fun n => c n.1 - inner ℝ (X n.1) (wBase - projVec V wBase))
  let wTilde := vSol.1 + (wBase - projVec V wBase)
  refine ⟨wTilde, ?_, ?_⟩
  · intro n hn
    have h0 : inner ℝ (X n) vSol.1 = c n - inner ℝ (X n) (wBase - projVec V wBase) := congrFun hvSol ⟨n, hn⟩
    simp only [wTilde, inner_add_right]; linarith
  · intro z hz
    have hz_orth : z ∈ Vᗮ := by
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp [inner_add_left, ha, hb])
        (fun r a _ ha => by simp [inner_smul_left, ha]) hu
      rintro _ ⟨n, hn, rfl⟩
      rw [real_inner_comm]; exact hz n hn
    have h1 : inner ℝ vSol.1 z = 0 := (Submodule.mem_orthogonal V z).mp hz_orth vSol.1 vSol.2
    have h2 : inner ℝ (projVec V wBase) z = 0 := (Submodule.mem_orthogonal V z).mp hz_orth _ (projVec_mem V wBase)
    simp only [wTilde, inner_add_left, inner_sub_left, h1, h2]; ring

private lemma cs_wHat_sq {N d : ℕ} (S : Finset (Fin N)) (α : Fin N → ℝ)
    (wHat : Euc d) (X : Fin N → Euc d) (r : Euc d)
    (hα_nn : ∀ n ∈ S, 0 ≤ α n) (hα_sum : ∑ n ∈ S, α n = ‖wHat‖ ^ 2)
    (hw_ip : inner ℝ wHat r = ∑ n ∈ S, Real.sqrt (α n) * (Real.sqrt (α n) * inner ℝ (X n) r)) :
    inner ℝ wHat r ^ 2 ≤ ‖wHat‖ ^ 2 * ∑ n ∈ S, α n * inner ℝ (X n) r ^ 2 := by
  have habs : |inner ℝ wHat r| ≤
      Real.sqrt (∑ n ∈ S, Real.sqrt (α n) ^ 2) *
      Real.sqrt (∑ n ∈ S, |Real.sqrt (α n) * inner ℝ (X n) r| ^ 2) :=
    calc |inner ℝ wHat r|
        ≤ ∑ n ∈ S, |Real.sqrt (α n) * (Real.sqrt (α n) * inner ℝ (X n) r)| := by
          rw [hw_ip]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, Real.sqrt (α n) * |Real.sqrt (α n) * inner ℝ (X n) r| :=
          Finset.sum_congr rfl (fun n _ => by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (α n))])
      _ ≤ Real.sqrt (∑ n ∈ S, Real.sqrt (α n) ^ 2) *
          Real.sqrt (∑ n ∈ S, |Real.sqrt (α n) * inner ℝ (X n) r| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt S (fun n => Real.sqrt (α n)) (fun n => |Real.sqrt (α n) * inner ℝ (X n) r|)
  have hsq : inner ℝ wHat r ^ 2 ≤
      (Real.sqrt (∑ n ∈ S, Real.sqrt (α n) ^ 2) *
       Real.sqrt (∑ n ∈ S, |Real.sqrt (α n) * inner ℝ (X n) r| ^ 2)) ^ 2 := by
    rw [← sq_abs (inner ℝ wHat r)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
  have hs1 : ∑ n ∈ S, Real.sqrt (α n) ^ 2 = ‖wHat‖ ^ 2 := by
    rw [← hα_sum]
    exact Finset.sum_congr rfl (fun n hn => Real.sq_sqrt (hα_nn n hn))
  have hs2 : ∑ n ∈ S, |Real.sqrt (α n) * inner ℝ (X n) r| ^ 2 = ∑ n ∈ S, α n * inner ℝ (X n) r ^ 2 :=
    Finset.sum_congr rfl (fun n hn => by rw [sq_abs, mul_pow, Real.sq_sqrt (hα_nn n hn)])
  rwa [hs1, hs2] at hsq

private lemma claim10_q_ge {N d : ℕ} (hN : 0 < N)
    (X : Fin N → Euc d) (ℓ : ℝ → ℝ) (β η : ℝ) (w0 wHat wTilde : Euc d) (α : Fin N → ℝ)
    (μm um C0 : ℝ)
    (hμm : 0 < μm) (hη0 : 0 < η) (hloss : isValidLoss ℓ β)
    (hlo : ∀ u : ℝ, um < u → Real.exp (-u) * (1 - Real.exp (-μm * u)) ≤ -deriv ℓ u)
    (hm : isMaxMargin X wHat) (hkkt : isKKTAlpha X wHat α)
    (hwt : ∀ n ∈ supportFinset X wHat, η * Real.exp (-inner ℝ (X n) wTilde) = α n)
    (hα_nn : ∀ n ∈ supportFinset X wHat, 0 ≤ α n)
    (hα_sum : ∑ n ∈ supportFinset X wHat, α n = ‖wHat‖ ^ 2)
    (hwHat_pos : 0 < ‖wHat‖) (hwHat_sq_pos : 0 < ‖wHat‖ ^ 2)
    (hCr : ∀ t : ℕ, 1 ≤ t → ‖gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat - wTilde‖ ≤ C0)
    (hconv_m : ∀ n : Fin N, Tendsto (fun t : ℕ => inner ℝ (gdIter X ℓ η w0 t) (X n)) atTop atTop)
    (hμm2 : 2 < μm) :
    ∃ Tq : ℕ, ∀ t : ℕ, Tq ≤ t →
      2 / (t : ℝ) ≤ inner ℝ wHat (gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat - wTilde) / ‖wHat‖ ^ 2 := by
  let w := gdIter X ℓ η w0
  let r : ℕ → Euc d := fun t => w t - Real.log (t : ℝ) • wHat - wTilde
  let S := supportFinset X wHat
  have hT_m : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → um < inner ℝ (w t) (X n) :=
    fun n => Filter.eventually_atTop.mp ((hconv_m n).eventually_gt_atTop um)
  let TmF : Fin N → ℕ := fun n => Classical.choose (hT_m n)
  set Xmax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n : Fin N => ‖X n‖)
  set M := C0 * Xmax + Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n : Fin N => |inner ℝ (X n) wTilde|)
  set D := Real.exp (μm * M)
  have hD : 0 < D := Real.exp_pos _
  let q : ℕ → ℝ := fun t => inner ℝ wHat (r t) / ‖wHat‖ ^ 2
  let v : ℕ → ℝ := fun t => (t : ℝ) * Real.exp (q t)
  set Cq := C0 / ‖wHat‖
  have hv_hi : ∀ t : ℕ, 1 ≤ t → v t ≤ Real.exp Cq * (t : ℝ) := by
    intro t ht
    have hq_hi : q t ≤ Cq := by
      simp only [q, Cq]; rw [div_le_div_iff₀ hwHat_sq_pos hwHat_pos]
      have := le_trans (real_inner_le_norm wHat (r t)) (mul_le_mul_of_nonneg_left (hCr t ht) (norm_nonneg _))
      nlinarith
    calc v t = Real.exp (q t) * (t : ℝ) := by simp [v]; ring
      _ ≤ Real.exp Cq * (t : ℝ) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq_hi) (Nat.cast_nonneg t)
  obtain ⟨Tv0, hTv0⟩ := exists_nat_ge (max (max (2 : ℝ) ((Finset.univ.sup TmF : ℕ) : ℝ)) ((2 * D) ^ (1 / μm)))
  have hstep_v : ∀ t : ℕ, Tv0 ≤ t →
      v (t + 1) ≥ v t + 1 - D * (t : ℝ) ^ (-μm) + (8 * Real.exp Cq)⁻¹ * (t : ℝ)⁻¹ := by
    intro t ht
    have ht_r : (Tv0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht2_r : (2 : ℝ) ≤ (t : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hTv0 ht_r)
    have htp : (0 : ℝ) < (t : ℝ) := by linarith
    have ht1_nat : 1 ≤ t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ))
    have hδ_le : D * (t : ℝ) ^ (-μm) ≤ 1 / 2 := by
      have hge : (2 * D) ^ (1 / μm) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTv0 ht_r)
      have hp := Real.rpow_le_rpow (by positivity) hge (le_of_lt hμm)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hμm), Real.rpow_one] at hp
      have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (le_of_lt htp) (-μm))
      rw [← Real.rpow_add htp, add_neg_cancel, Real.rpow_zero] at hm
      linarith
    -- Lower bound on ⟨wHat, w(t+1) - w(t)⟩ / ‖wHat‖^2 via Jensen
    have hdiff_w : (1 - D * (t : ℝ) ^ (-μm)) / v t ≤ inner ℝ wHat (w (t + 1) - w t) / ‖wHat‖ ^ 2 := by
      have hraw : ∑ n ∈ S, η * (-deriv ℓ (inner ℝ (w t) (X n))) ≤ inner ℝ wHat (w (t + 1) - w t) := by
        have heq : inner ℝ wHat (w (t + 1) - w t) =
            ∑ n : Fin N, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ wHat (X n) := by
          rw [show w (t + 1) - w t = -(η • empGrad X ℓ (w t)) by simp [w, gdIter],
            inner_neg_right, inner_smul_right, empGrad, inner_sum, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro n _
          rw [inner_smul_right]; ring
        rw [heq]
        calc ∑ n ∈ S, η * (-deriv ℓ (inner ℝ (w t) (X n)))
            = ∑ n ∈ S, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ wHat (X n) :=
              Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2, mul_one])
          _ ≤ ∑ n : Fin N, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ wHat (X n) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun n _ _ =>
                mul_nonneg (mul_nonneg (le_of_lt hη0) (by linarith [hloss.2.2.2.1 (inner ℝ (w t) (X n))])) (by linarith [hm.1 n]))
      have htail_n : ∀ n ∈ S, (1 - D * (t : ℝ) ^ (-μm)) * (α n * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) (r t))) ≤
          η * (-deriv ℓ (inner ℝ (w t) (X n))) := by
        intro n hn
        have hgt_um : um < inner ℝ (w t) (X n) :=
          Classical.choose_spec (hT_m n) t (by
            have hsup_r : ((Finset.univ.sup TmF : ℕ) : ℝ) ≤ (t : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hTv0 ht_r)
            have hsup_n : Finset.univ.sup TmF ≤ t := by exact_mod_cast hsup_r
            exact le_trans (Finset.le_sup (f := TmF) (Finset.mem_univ n)) hsup_n)
        have hu_eq : inner ℝ (w t) (X n) = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
          have hm_n : inner ℝ wHat (X n) = 1 := (Finset.mem_filter.mp hn).2
          calc inner ℝ (w t) (X n)
              = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (X n) := by congr 1; simp only [r]; abel
            _ = Real.log (t : ℝ) * inner ℝ wHat (X n) + inner ℝ wTilde (X n) + inner ℝ (r t) (X n) := by
                  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
            _ = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
                  rw [hm_n, mul_one, real_inner_comm wTilde (X n), real_inner_comm (r t) (X n)]
        have hM_n : -M ≤ inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
          have h1 : |inner ℝ (X n) wTilde| ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun k : Fin N => |inner ℝ (X k) wTilde|) :=
            Finset.le_sup' (fun k : Fin N => |inner ℝ (X k) wTilde|) (Finset.mem_univ n)
          have h2 : |inner ℝ (X n) (r t)| ≤ C0 * Xmax :=
            le_trans (abs_real_inner_le_norm _ _) (by
              have hx : ‖X n‖ ≤ Xmax := Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ n)
              have hrt : ‖r t‖ ≤ C0 := hCr t ht1_nat
              rw [mul_comm C0 Xmax]
              exact mul_le_mul hx hrt (norm_nonneg _) (le_trans (norm_nonneg (X n)) hx))
          simp only [M]; linarith [neg_abs_le (inner ℝ (X n) wTilde), neg_abs_le (inner ℝ (X n) (r t))]
        have hexp_dm : Real.exp (-μm * inner ℝ (w t) (X n)) ≤ D * (t : ℝ) ^ (-μm) := by
          rw [hu_eq, show -μm * (Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t)) =
              Real.log (t : ℝ) * (-μm) + (-μm * (inner ℝ (X n) wTilde + inner ℝ (X n) (r t))) by ring,
            Real.exp_add, ← Real.rpow_def_of_pos htp]
          have h1 : Real.exp (-μm * (inner ℝ (X n) wTilde + inner ℝ (X n) (r t))) ≤ D :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc (t : ℝ) ^ (-μm) * Real.exp (-μm * (inner ℝ (X n) wTilde + inner ℝ (X n) (r t)))
              ≤ (t : ℝ) ^ (-μm) * D := by gcongr
            _ = D * (t : ℝ) ^ (-μm) := mul_comm _ _
        have hlow := hlo _ hgt_um
        have he_w : η * Real.exp (-inner ℝ (w t) (X n)) = α n * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) (r t)) := by
          rw [hu_eq, show -(Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t)) =
              -Real.log (t : ℝ) + (-inner ℝ (X n) wTilde) + (-inner ℝ (X n) (r t)) by ring,
            Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log htp, ← hwt n hn]; ring
        calc _ = η * (Real.exp (-inner ℝ (w t) (X n)) * (1 - D * (t : ℝ) ^ (-μm))) := by rw [← he_w]; ring
          _ ≤ η * (Real.exp (-inner ℝ (w t) (X n)) * (1 - Real.exp (-μm * inner ℝ (w t) (X n)))) := by
              gcongr
          _ ≤ η * (-deriv ℓ (inner ℝ (w t) (X n))) := mul_le_mul_of_nonneg_left hlow (le_of_lt hη0)
      -- Jensen on exp with weights α_n / ‖wHat‖^2
      have hjen : Real.exp (-q t) ≤ ∑ n ∈ S, (α n / ‖wHat‖ ^ 2) * Real.exp (-inner ℝ (X n) (r t)) := by
        have hw_sum1 : ∑ n ∈ S, α n / ‖wHat‖ ^ 2 = 1 := by
          rw [← Finset.sum_div, hα_sum, div_self (ne_of_gt hwHat_sq_pos)]
        have hw_avg : ∑ n ∈ S, (α n / ‖wHat‖ ^ 2) • (-inner ℝ (X n) (r t)) = -q t := by
          simp only [smul_eq_mul, q]
          have : inner ℝ wHat (r t) = ∑ n ∈ S, α n * inner ℝ (X n) (r t) := by
            rw [hkkt.1, sum_inner]
            rw [← Finset.sum_subset (Finset.subset_univ S) (fun n _ hn => by
              rcases hkkt.2 n with ⟨_, heq⟩ | ⟨h0, _⟩
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩) hn
              · simp [h0])]
            apply Finset.sum_congr rfl; intro n _; rw [inner_smul_left, RCLike.conj_to_real]
          rw [this, Finset.sum_div, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro n _; ring
        have hjn := convexOn_exp.map_sum_le (t := S) (w := fun n => α n / ‖wHat‖ ^ 2) (p := fun n => -inner ℝ (X n) (r t))
          (fun n hn => div_nonneg (hα_nn n hn) (le_of_lt hwHat_sq_pos)) hw_sum1 (fun _ _ => Set.mem_univ _)
        have hw_avg' : ∑ n ∈ S, (α n / ‖wHat‖ ^ 2) * (-inner ℝ (X n) (r t)) = -q t := by
          simpa only [smul_eq_mul] using hw_avg
        change Real.exp (∑ n ∈ S, (α n / ‖wHat‖ ^ 2) * (-inner ℝ (X n) (r t))) ≤
          ∑ n ∈ S, (α n / ‖wHat‖ ^ 2) * Real.exp (-inner ℝ (X n) (r t)) at hjn
        rwa [hw_avg'] at hjn
      have hsum_le : (1 - D * (t : ℝ) ^ (-μm)) * (‖wHat‖ ^ 2 * (t : ℝ)⁻¹ * Real.exp (-q t)) ≤ inner ℝ wHat (w (t + 1) - w t) := by
        have h1 := Finset.sum_le_sum htail_n
        have h2 : ∑ n ∈ S, (1 - D * (t : ℝ) ^ (-μm)) * (α n * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) (r t))) =
            (1 - D * (t : ℝ) ^ (-μm)) * (‖wHat‖ ^ 2 * (t : ℝ)⁻¹) * ∑ n ∈ S, (α n / ‖wHat‖ ^ 2) * Real.exp (-inner ℝ (X n) (r t)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
          field_simp [ne_of_gt hwHat_sq_pos]
        rw [h2] at h1
        have hcoef_nn : 0 ≤ (1 - D * (t : ℝ) ^ (-μm)) * (‖wHat‖ ^ 2 * (t : ℝ)⁻¹) := mul_nonneg (by linarith) (mul_nonneg (le_of_lt hwHat_sq_pos) (inv_nonneg.mpr (le_of_lt htp)))
        have hmul := mul_le_mul_of_nonneg_left hjen hcoef_nn
        rw [mul_assoc] at hmul
        exact le_trans hmul (le_trans h1 hraw)
      have hvt_eq : (1 - D * (t : ℝ) ^ (-μm)) / v t =
          (1 - D * (t : ℝ) ^ (-μm)) * (‖wHat‖ ^ 2 * (t : ℝ)⁻¹ * Real.exp (-q t)) / ‖wHat‖ ^ 2 := by
        simp only [v, Real.exp_neg]; field_simp [ne_of_gt hwHat_sq_pos, ne_of_gt htp, ne_of_gt (Real.exp_pos (q t))]
      rw [hvt_eq]; exact div_le_div_of_nonneg_right hsum_le (le_of_lt hwHat_sq_pos)
    have hv_rel : v (t + 1) = v t * Real.exp (inner ℝ wHat (w (t + 1) - w t) / ‖wHat‖ ^ 2) := by
      have hq_diff : q (t + 1) = q t + inner ℝ wHat (w (t + 1) - w t) / ‖wHat‖ ^ 2 - (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) := by
        simp only [q, r, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [ne_of_gt hwHat_sq_pos]; ring
      simp only [v, hq_diff, Real.exp_sub, Real.exp_add, Real.exp_log (show (0 : ℝ) < ((t + 1 : ℕ) : ℝ) by positivity), Real.exp_log htp]
      field_simp [ne_of_gt htp]
    set x := (1 - D * (t : ℝ) ^ (-μm)) / v t
    have hvp : 0 < v t := mul_pos htp (Real.exp_pos _)
    have hx_nn : 0 ≤ x := div_nonneg (by linarith) (le_of_lt hvp)
    have hexp3 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have := Real.sum_le_exp_of_nonneg hx_nn 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hvt_step : v t * (1 + x + x ^ 2 / 2) ≤ v (t + 1) := by
      rw [hv_rel]
      exact mul_le_mul_of_nonneg_left (le_trans hexp3 (Real.exp_le_exp.mpr hdiff_w)) (le_of_lt hvp)
    have hterm2 : (8 * Real.exp Cq)⁻¹ * (t : ℝ)⁻¹ ≤ v t * (x ^ 2 / 2) := by
      have hv_eq : v t * (x ^ 2 / 2) = (1 - D * (t : ℝ) ^ (-μm)) ^ 2 / (2 * v t) := by
        simp only [x]; field_simp [ne_of_gt hvp]
      rw [hv_eq]
      have hnum : (1 / 4 : ℝ) ≤ (1 - D * (t : ℝ) ^ (-μm)) ^ 2 := by
        have hhalf : (1 / 2 : ℝ) ≤ 1 - D * (t : ℝ) ^ (-μm) := by linarith only [hδ_le]
        nlinarith only [hhalf]
      have hden : 2 * v t ≤ 2 * Real.exp Cq * (t : ℝ) := by linarith only [hv_hi t ht1_nat]
      calc (8 * Real.exp Cq)⁻¹ * (t : ℝ)⁻¹ = (1 / 4 : ℝ) / (2 * Real.exp Cq * (t : ℝ)) := by
            field_simp [ne_of_gt (Real.exp_pos Cq), ne_of_gt htp]; ring
        _ ≤ (1 - D * (t : ℝ) ^ (-μm)) ^ 2 / (2 * v t) := by
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hvx : v t * x = 1 - D * (t : ℝ) ^ (-μm) := by simp only [x]; field_simp [ne_of_gt hvp]
    linarith only [hvt_step, hterm2, hvx]
  -- Telescope from Tv0 to t
  have hDsumm : Summable (fun u : ℕ => D * (u : ℝ) ^ (-μm)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left D
  set Breq := 8 * Real.exp Cq * (3 - (v Tv0 - (Tv0 : ℝ)) + ∑' u : ℕ, D * (u : ℝ) ^ (-μm))
  obtain ⟨Tq, hTq_ge, hharm⟩ := harmonic_tail_diverges Tv0 Breq
  refine ⟨max Tq 5, fun t ht => ?_⟩
  have htel : (v t - (t : ℝ)) - (v Tv0 - (Tv0 : ℝ)) =
      ∑ u ∈ Finset.Ico Tv0 t, ((v (u + 1) - ((u + 1 : ℕ) : ℝ)) - (v u - (u : ℝ))) :=
    (Finset.sum_Ico_sub (fun u => v u - (u : ℝ)) (le_trans hTq_ge (le_trans (le_max_left _ _) ht))).symm
  have hsum_lb : (8 * Real.exp Cq)⁻¹ * ∑ u ∈ Finset.Ico Tv0 t, (u : ℝ)⁻¹ - ∑' u : ℕ, D * (u : ℝ) ^ (-μm) ≤
      (v t - (t : ℝ)) - (v Tv0 - (Tv0 : ℝ)) := by
    rw [htel]
    have h1 : (8 * Real.exp Cq)⁻¹ * (∑ u ∈ Finset.Ico Tv0 t, (u : ℝ)⁻¹) - (∑ u ∈ Finset.Ico Tv0 t, D * (u : ℝ) ^ (-μm)) ≤
        ∑ u ∈ Finset.Ico Tv0 t, ((v (u + 1) - ((u + 1 : ℕ) : ℝ)) - (v u - (u : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro u hu
      have := hstep_v u (Finset.mem_Ico.mp hu).1
      push_cast; linarith
    have h2 : ∑ u ∈ Finset.Ico Tv0 t, D * (u : ℝ) ^ (-μm) ≤ ∑' u : ℕ, D * (u : ℝ) ^ (-μm) :=
      hDsumm.sum_le_tsum _ (fun u _ => mul_nonneg (le_of_lt hD) (Real.rpow_nonneg (Nat.cast_nonneg u) _))
    linarith
  have hharm_t : Breq ≤ ∑ u ∈ Finset.Ico Tv0 t, (u : ℝ)⁻¹ :=
    le_trans hharm (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (le_trans (le_max_left _ _) ht)) (fun _ _ _ => by positivity))
  have hvt_ge : (t : ℝ) + 3 ≤ v t := by
    have hm := mul_le_mul_of_nonneg_left hharm_t (show 0 ≤ (8 * Real.exp Cq)⁻¹ by positivity)
    have heqB : (8 * Real.exp Cq)⁻¹ * Breq = 3 - (v Tv0 - (Tv0 : ℝ)) + ∑' u : ℕ, D * (u : ℝ) ^ (-μm) := by
      simp only [Breq]; field_simp [ne_of_gt (Real.exp_pos Cq)]
    linarith
  have ht3 : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) ht
  have htp : (0 : ℝ) < (t : ℝ) := by linarith
  have hratio : 1 + 3 / (t : ℝ) ≤ Real.exp (q t) := by
    have h1 : (t : ℝ) * (1 + 3 / (t : ℝ)) ≤ (t : ℝ) * Real.exp (q t) := by
      have h2 : (t : ℝ) * (1 + 3 / (t : ℝ)) = (t : ℝ) + 3 := by field_simp [ne_of_gt htp]
      linarith [show v t = (t : ℝ) * Real.exp (q t) from rfl]
    exact le_of_mul_le_mul_left h1 htp
  have hlog_ge : 2 / (t : ℝ) ≤ Real.log (1 + 3 / (t : ℝ)) := by
    have hlb := (log_one_add_bounds (show 0 ≤ 3 / (t : ℝ) by positivity)).1
    have hsq : (3 / (t : ℝ)) ^ 2 / 2 ≤ 1 / (t : ℝ) := by
      have h9 : 9 / (2 * (t : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hpos : 0 ≤ 1 / (t : ℝ) := by positivity
      calc (3 / (t : ℝ)) ^ 2 / 2 = (9 / (2 * (t : ℝ))) * (1 / (t : ℝ)) := by ring
        _ ≤ 1 * (1 / (t : ℝ)) := mul_le_mul_of_nonneg_right h9 hpos
        _ = 1 / (t : ℝ) := one_mul _
    have h31 : 3 / (t : ℝ) - 1 / (t : ℝ) = 2 / (t : ℝ) := by ring
    linarith
  calc 2 / (t : ℝ) ≤ Real.log (1 + 3 / (t : ℝ)) := hlog_ge
    _ ≤ Real.log (Real.exp (q t)) := Real.log_le_log (by positivity) hratio
    _ = q t := Real.log_exp _

theorem prove_claim_10 : claim_10 := by
  intro N d hN hd X ℓ β η w0 wHat wTilde α μp μm up um θ hsep hloss hμp hμm hup hlo hη0 hη1 hm hkkt hwt hθ hθle
  obtain ⟨hrbdd, hpart2⟩ := correlation_bound_base hN hd X ℓ β η w0 wHat wTilde α μp μm up um θ
    hsep hloss hμp hμm hup hlo hη0 hη1 hm hkkt hwt hθ hθle
  refine ⟨?_, hpart2⟩
  set w := gdIter X ℓ η w0
  set r := fun t : ℕ => w t - Real.log (t : ℝ) • wHat - wTilde
  set S := supportFinset X wHat
  set V1 := Submodule.span ℝ ((fun n => X n) '' (S : Set (Fin N)))
  set p_tgt := min θ (min (1 + 1.5 * μp) (1 + 0.5 * μm))
  have hconv := prove_claim_1 N d hN hd X ℓ β η w0 hsep hloss hη0 hη1
  obtain ⟨C0, hC0, hCr⟩ := hrbdd
  have hwHat_sum : wHat = η • ∑ n ∈ S, Real.exp (-inner ℝ (X n) wTilde) • X n := by
    rw [hkkt.1, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun n _ hn => by
      rcases hkkt.2 n with ⟨_, heq⟩ | ⟨h0, _⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩) hn
      · simp [h0])]
    apply Finset.sum_congr rfl; intro n hn
    rw [smul_smul, hwt n hn]
  have hwHat_V1 : wHat ∈ V1 :=
    hwHat_sum ▸ V1.smul_mem _ (V1.sum_mem (fun n hn => V1.smul_mem _ (Submodule.subset_span ⟨n, hn, rfl⟩)))
  have hα_sum : ∑ n ∈ S, α n = ‖wHat‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hkkt.1, sum_inner]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun n _ hn => by
      rcases hkkt.2 n with ⟨_, heq⟩ | ⟨h0, _⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩) hn
      · simp [h0])]
    apply Finset.sum_congr rfl; intro n hn
    rw [inner_smul_left, RCLike.conj_to_real, ← hkkt.1, real_inner_comm wHat (X n), (Finset.mem_filter.mp hn).2, mul_one]
  have hwHat_pos : 0 < ‖wHat‖ := by
    have h0 := hm.1 ⟨0, hN⟩
    exact norm_pos_iff.mpr (fun hz => by simp [hz] at h0; linarith)
  have hwHat_sq_pos : 0 < ‖wHat‖ ^ 2 := sq_pos_of_pos hwHat_pos
  have hα_nn : ∀ n ∈ S, 0 ≤ α n := fun n hn => by
    rcases hkkt.2 n with ⟨h0, _⟩ | ⟨_, hgt⟩
    · exact h0
    · linarith [(Finset.mem_filter.mp hn).2]
  -- Reuse decomposition and non-SV + SV quadratic bounds
  have hdecomp : ∀ t : ℕ, 1 ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) =
      inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) +
      (∑ n ∈ Finset.univ.filter (fun n : Fin N => n ∉ S),
        η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) +
      (∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) := by
    intro t ht
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlog_sub : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) = Real.log (1 + (t : ℝ)⁻¹) := by
      rw [← Real.log_div (by positivity) (ne_of_gt htp)]; congr 1; push_cast; field_simp [ne_of_gt htp]
    have hstep : r (t + 1) - r t = -(η • empGrad X ℓ (w t)) - Real.log (1 + (t : ℝ)⁻¹) • wHat := by
      simp only [r, w, gdIter, ← hlog_sub, sub_smul]; abel
    rw [hstep, inner_sub_left, inner_neg_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have hgrad_ip : -η * inner ℝ (empGrad X ℓ (w t)) (r t) =
        ∑ n : Fin N, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) := by
      simp only [empGrad, sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [show -(η * inner ℝ (empGrad X ℓ (w t)) (r t)) = -η * inner ℝ (empGrad X ℓ (w t)) (r t) by ring, hgrad_ip]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N => n ∈ S)
      (fun n => η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t))).symm
    have hS_eq : Finset.univ.filter (fun n : Fin N => n ∈ S) = S := by ext n; simp
    rw [hsplit, hS_eq]
    have hw_ip : inner ℝ wHat (r t) * (t : ℝ)⁻¹ =
        ∑ n ∈ S, η * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * inner ℝ (X n) (r t) := by
      rw [hwHat_sum, inner_smul_left, RCLike.conj_to_real, sum_inner, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n _; rw [inner_smul_left, RCLike.conj_to_real]; ring
    have hcomb : ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) =
        (∑ n ∈ S, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) -
        (∑ n ∈ S, η * (t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) * inner ℝ (X n) (r t)) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n _; ring
    rw [hcomb, ← hw_ip]; ring
  -- Non-SV bound ≤ Cns * t^{-θ}
  let Sns := Finset.univ.filter (fun n : Fin N => n ∉ S)
  have hT_m : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → max up um < inner ℝ (w t) (X n) :=
    fun n => Filter.eventually_atTop.mp ((hconv.2.2 n).eventually_gt_atTop _)
  let TmF : Fin N → ℕ := fun n => Classical.choose (hT_m n)
  set Cns := 1 + ∑ n ∈ Sns, η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp))
  have hCns : 0 < Cns := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun _ _ => by positivity))
  have hns_le : ∀ t : ℕ, max 2 (Finset.univ.sup TmF) ≤ t →
      ∑ n ∈ Sns, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤ Cns * (t : ℝ) ^ (-θ) := by
    intro t ht
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans (le_max_left _ _) ht)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_left _ _) ht)
    calc _ ≤ ∑ n ∈ Sns, η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp)) * (t : ℝ) ^ (-θ) := by
          apply Finset.sum_le_sum; intro n hn
          have hθn : θ ≤ inner ℝ (X n) wHat := hθle n (Finset.mem_filter.mp hn).2
          set z := inner ℝ (X n) (r t)
          by_cases hz : 0 ≤ z
          · have hgt_up : up < inner ℝ (w t) (X n) :=
              lt_of_le_of_lt (le_max_left _ _) (Classical.choose_spec (hT_m n) t (le_trans (Finset.le_sup (f := TmF) (Finset.mem_univ n)) (le_trans (le_max_right _ _) ht)))
            have hu_eq : inner ℝ (w t) (X n) = Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z := by
              simp only [z, r, inner_sub_right, inner_smul_right, real_inner_comm (X n)]; ring
            have h1 := hup _ hgt_up; rw [hu_eq] at h1
            have he_base : Real.exp (-(Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) =
                (t : ℝ) ^ (-inner ℝ (X n) wHat) * Real.exp (-inner ℝ (X n) wTilde) * Real.exp (-z) := by
              rw [show -(Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z) =
                  Real.log (t : ℝ) * (-inner ℝ (X n) wHat) + (-inner ℝ (X n) wTilde) + (-z) by ring,
                Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos htp]
            have he_p : Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) ≤
                Real.exp (-μp * inner ℝ (X n) wTilde) * Real.exp (-μp * z) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Real.log_nonneg ht1) (le_trans (by linarith) hθn)])
            have hpow_le : (t : ℝ) ^ (-inner ℝ (X n) wHat) ≤ (t : ℝ) ^ (-θ) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
            have hb1 := exp_neg_mul_le_one z
            have hb2 : Real.exp (-μp * z) * Real.exp (-z) * z ≤ (1 + μp)⁻¹ := by
              rw [← Real.exp_add, show -μp * z + -z = -(1 + μp) * z by ring]
              exact exp_neg_mul_nonneg_le_const (by linarith) z
            calc η * (-deriv ℓ (inner ℝ (w t) (X n))) * z
                = η * (-deriv ℓ (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * z := by rw [hu_eq]
              _ ≤ η * ((1 + Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z))) *
                    Real.exp (-(Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z))) * z :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt hη0)) hz
              _ = η * Real.exp (-inner ℝ (X n) wTilde) * (t : ℝ) ^ (-inner ℝ (X n) wHat) *
                    (Real.exp (-z) * z + Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * (Real.exp (-z) * z)) := by
                  rw [he_base]; ring
              _ ≤ η * Real.exp (-inner ℝ (X n) wTilde) * (t : ℝ) ^ (-θ) *
                    (1 + Real.exp (-μp * inner ℝ (X n) wTilde) * (1 + μp)⁻¹) := by
                  apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
                  have hnn : 0 ≤ Real.exp (-z) * z := mul_nonneg (le_of_lt (Real.exp_pos _)) hz
                  have h2 : Real.exp (-μp * (Real.log (t : ℝ) * inner ℝ (X n) wHat + inner ℝ (X n) wTilde + z)) * (Real.exp (-z) * z) ≤
                      Real.exp (-μp * inner ℝ (X n) wTilde) * (Real.exp (-μp * z) * Real.exp (-z) * z) := by
                    calc _ ≤ (Real.exp (-μp * inner ℝ (X n) wTilde) * Real.exp (-μp * z)) * (Real.exp (-z) * z) :=
                          mul_le_mul_of_nonneg_right he_p hnn
                      _ = _ := by ring
                  have h3 := mul_le_mul_of_nonneg_left hb2 (le_of_lt (Real.exp_pos (-μp * inner ℝ (X n) wTilde)))
                  linarith only [hb1, h2, h3]
              _ = _ := by simp only [div_eq_mul_inv]; ring
          · push Not at hz
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hη0) (by linarith [hloss.2.2.2.1 (inner ℝ (w t) (X n))])) (le_of_lt hz)) (by positivity)
      _ = (∑ n ∈ Sns, η * Real.exp (-inner ℝ (X n) wTilde) * (1 + Real.exp (-μp * inner ℝ (X n) wTilde) / (1 + μp))) * (t : ℝ) ^ (-θ) := (Finset.sum_mul _ _ _).symm
      _ ≤ Cns * (t : ℝ) ^ (-θ) := by simp only [Cns]; nlinarith [Real.rpow_nonneg (le_of_lt htp) (-θ)]
  -- Quadratic SV bound
  have hsd := fun n : Fin N => support_term_quad_bound (c := inner ℝ (X n) wTilde) hμp hμm
  let Kf : Fin N → ℝ := fun n => Classical.choose (hsd n)
  let Uf : Fin N → ℝ := fun n => Classical.choose (Classical.choose_spec (hsd n)).2
  let Tf : Fin N → ℕ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hsd n)).2)
  have hTu : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → max (max up um) (Uf n) < inner ℝ (w t) (X n) :=
    fun n => Filter.eventually_atTop.mp ((hconv.2.2 n).eventually_gt_atTop _)
  let Tuf : Fin N → ℕ := fun n => Classical.choose (hTu n)
  set Ktot := 1 + ∑ n ∈ S, η * Kf n
  have hKtot : 0 < Ktot := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun n _ => mul_nonneg (le_of_lt hη0) (le_of_lt (Classical.choose_spec (hsd n)).1)))
  have hq_ge : 2 < μm → ∃ Tq : ℕ, ∀ t : ℕ, Tq ≤ t → 2 / (t : ℝ) ≤ inner ℝ wHat (r t) / ‖wHat‖ ^ 2 :=
    fun hμm2 => claim10_q_ge hN X ℓ β η w0 wHat wTilde α μm um C0 hμm hη0 hloss hlo hm hkkt hwt
      hα_nn hα_sum hwHat_pos hwHat_sq_pos hCr hconv.2.2 hμm2
  -- Assemble Part 1: exact exponent min(θ, 1 + 1.5*μp, 1 + 0.5*μm) with NO t^{-2}!
  set Xmax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n : Fin N => ‖X n‖)
  have hXmax_nn : 0 ≤ Xmax := le_trans (norm_nonneg (X ⟨0, hN⟩)) (Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ _))
  set ε1 := (2 * (Xmax + 1))⁻¹
  obtain ⟨C2', hC2', t2', hneg2'⟩ := hpart2 ε1 (by positivity)
  -- Clean direct Part 1 proof!
  have hC1_val : 0 < ‖wHat‖ + Cns + 2 * Ktot := by linarith [norm_nonneg wHat, hCns, hKtot]
  refine ⟨‖wHat‖ + Cns + 2 * Ktot, hC1_val, max (max t2' (max 2 (Finset.univ.sup TmF))) (max (Finset.univ.sup Tf) (Finset.univ.sup Tuf)) + (if h : 2 < μm then Classical.choose (hq_ge h) else 0) + 2, fun t ht => ?_⟩
  have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  by_cases hbig : ε1 ≤ ‖projVec V1 (r t)‖
  · have hle := hneg2' t (by omega) hbig
    have hnp : -C2' * (t : ℝ) ^ (-1 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hC2']) (Real.rpow_nonneg (le_of_lt htp) _)
    exact le_trans hle (le_trans hnp (mul_nonneg (le_of_lt hC1_val) (Real.rpow_nonneg (le_of_lt htp) _)))
  · push Not at hbig
    rw [hdecomp t (by omega)]
    have h2 : ∑ n ∈ Sns, η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤ Cns * (t : ℝ) ^ (-p_tgt) :=
      le_trans (hns_le t (by omega)) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_tgt]; linarith [min_le_left θ (min (1 + 1.5 * μp) (1 + 0.5 * μm))])) (le_of_lt hCns))
    have hsmall_z : ∀ n ∈ S, |inner ℝ (X n) (r t)| ≤ 1 / 2 := by
      intro n hn
      have hmemV : X n ∈ V1 := Submodule.subset_span ⟨n, hn, rfl⟩
      rw [← projVec_self V1 hmemV, projVec_inner_eq_left]
      calc |inner ℝ (X n) (projVec V1 (r t))| ≤ ‖X n‖ * ‖projVec V1 (r t)‖ := abs_real_inner_le_norm _ _
        _ ≤ Xmax * ε1 := mul_le_mul (Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ n)) (le_of_lt hbig) (norm_nonneg _) (by
            have := Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ n); linarith [norm_nonneg (X n)])
        _ ≤ 1 / 2 := by
            simp only [ε1]; rw [mul_inv_le_iff₀ (by positivity)]
            have : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ n))
            linarith
    have h3 : ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
        -(1 / 4 : ℝ) * (t : ℝ)⁻¹ * (∑ n ∈ S, α n * inner ℝ (X n) (r t) ^ 2) + 2 * Ktot * (t : ℝ) ^ (-p_tgt) := by
      have hsum_le : ∑ n ∈ S, η * -((t : ℝ)⁻¹ * Real.exp (-inner ℝ (X n) wTilde) + deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t) ≤
          ∑ n ∈ S, (-(1 / 4 : ℝ) * (t : ℝ)⁻¹ * (α n * inner ℝ (X n) (r t) ^ 2) + η * Kf n * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm)))) := by
        apply Finset.sum_le_sum; intro n hn
        have hm_n : inner ℝ wHat (X n) = 1 := (Finset.mem_filter.mp hn).2
        have hu_eq : inner ℝ (w t) (X n) = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
          calc inner ℝ (w t) (X n)
              = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (X n) := by congr 1; simp only [r]; abel
            _ = Real.log (t : ℝ) * inner ℝ wHat (X n) + inner ℝ wTilde (X n) + inner ℝ (r t) (X n) := by
                  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
            _ = Real.log (t : ℝ) + inner ℝ (X n) wTilde + inner ℝ (X n) (r t) := by
                  rw [hm_n, mul_one, real_inner_comm wTilde (X n), real_inner_comm (r t) (X n)]
        have hu_gt := Classical.choose_spec (hTu n) t (le_trans (Finset.le_sup (f := Tuf) (Finset.mem_univ n)) (by omega))
        have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsd n)).2)).2 t
          (le_trans (Finset.le_sup (f := Tf) (Finset.mem_univ n)) (by omega))
          (inner ℝ (X n) (r t)) (deriv ℓ (inner ℝ (w t) (X n)))
          (by rw [← hu_eq]; exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu_gt))
          (hloss.2.2.2.1 _)
          (by rw [← hu_eq]; exact hup _ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu_gt))
          (by rw [← hu_eq]; exact hlo _ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu_gt))
        rw [ite_eq_left (hsmall_z n hn)] at hspec
        have hmul := mul_le_mul_of_nonneg_left hspec (le_of_lt hη0)
        rw [← hwt n hn]
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_le
      have hp1 : (t : ℝ) ^ (-(1 + 2 * μp)) ≤ (t : ℝ) ^ (-p_tgt) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_tgt]; linarith [min_le_right θ (min (1 + 1.5 * μp) (1 + 0.5 * μm)), min_le_left (1 + 1.5 * μp) (1 + 0.5 * μm)])
      have hp2 : (t : ℝ) ^ (-(1 + 2 * μm)) ≤ (t : ℝ) ^ (-p_tgt) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [p_tgt]; linarith [min_le_right θ (min (1 + 1.5 * μp) (1 + 0.5 * μm)), min_le_right (1 + 1.5 * μp) (1 + 0.5 * μm)])
      have hK_le : (∑ n ∈ S, η * Kf n) * ((t : ℝ) ^ (-(1 + 2 * μp)) + (t : ℝ) ^ (-(1 + 2 * μm))) ≤ 2 * Ktot * (t : ℝ) ^ (-p_tgt) := by
        calc _ ≤ Ktot * (2 * (t : ℝ) ^ (-p_tgt)) :=
              mul_le_mul (by simp only [Ktot]; linarith) (by linarith only [hp1, hp2])
                (add_nonneg (Real.rpow_nonneg (le_of_lt htp) _) (Real.rpow_nonneg (le_of_lt htp) _)) (le_of_lt hKtot)
          _ = 2 * Ktot * (t : ℝ) ^ (-p_tgt) := by ring
      linarith
    have h1q : inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) -
        (1 / 4 : ℝ) * (t : ℝ)⁻¹ * (∑ n ∈ S, α n * inner ℝ (X n) (r t) ^ 2) ≤ ‖wHat‖ * (t : ℝ) ^ (-p_tgt) := by
      by_cases hμm2 : 2 < μm
      · have hq_lb : 2 / (t : ℝ) ≤ inner ℝ wHat (r t) / ‖wHat‖ ^ 2 := by
          have ht_q : Classical.choose (hq_ge hμm2) ≤ t := by
            simp only [dite_eq_left hμm2] at ht; omega
          exact Classical.choose_spec (hq_ge hμm2) t ht_q
        have hlb := log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))
        have hd_le : (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ)⁻¹ ^ 2 / 2 := by linarith only [hlb.1]
        have hwr_pos : 0 < inner ℝ wHat (r t) := by
          have := mul_le_mul_of_nonneg_right hq_lb (le_of_lt hwHat_sq_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hwHat_sq_pos)] at this
          linarith only [this, mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) htp) hwHat_sq_pos]
        have hw_ip : inner ℝ wHat (r t) = ∑ n ∈ S, Real.sqrt (α n) * (Real.sqrt (α n) * inner ℝ (X n) (r t)) := by
          rw [hkkt.1, sum_inner]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun n _ hn => by
            rcases hkkt.2 n with ⟨_, heq⟩ | ⟨h0, _⟩
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩) hn
            · simp [h0])]
          apply Finset.sum_congr rfl; intro n hn
          rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, Real.mul_self_sqrt (hα_nn n hn)]
        have hcs : inner ℝ wHat (r t) ^ 2 ≤ ‖wHat‖ ^ 2 * ∑ n ∈ S, α n * inner ℝ (X n) (r t) ^ 2 :=
          cs_wHat_sq S α wHat X (r t) hα_nn hα_sum hw_ip
        have h1' := mul_le_mul_of_nonneg_left hd_le (le_of_lt hwr_pos)
        have hcs_div : inner ℝ wHat (r t) ^ 2 / ‖wHat‖ ^ 2 ≤ ∑ n ∈ S, α n * inner ℝ (X n) (r t) ^ 2 :=
          (div_le_iff₀ hwHat_sq_pos).mpr (by linarith only [hcs])
        have h2' : (1 / 4 : ℝ) * (t : ℝ)⁻¹ * (inner ℝ wHat (r t) ^ 2 / ‖wHat‖ ^ 2) ≤
            (1 / 4 : ℝ) * (t : ℝ)⁻¹ * ∑ n ∈ S, α n * inner ℝ (X n) (r t) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_div (mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt htp)))
        have hnp : inner ℝ wHat (r t) * ((t : ℝ)⁻¹ ^ 2 / 2) - (1 / 4 : ℝ) * (t : ℝ)⁻¹ * (inner ℝ wHat (r t) ^ 2 / ‖wHat‖ ^ 2) ≤ 0 := by
          rw [show inner ℝ wHat (r t) * ((t : ℝ)⁻¹ ^ 2 / 2) - (1 / 4 : ℝ) * (t : ℝ)⁻¹ * (inner ℝ wHat (r t) ^ 2 / ‖wHat‖ ^ 2) =
              (inner ℝ wHat (r t) * (t : ℝ)⁻¹ / 4) * (2 / (t : ℝ) - inner ℝ wHat (r t) / ‖wHat‖ ^ 2) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (mul_nonneg (le_of_lt hwr_pos) (inv_nonneg.mpr (le_of_lt htp))) (by norm_num))
            (sub_nonpos.mpr hq_lb)
        exact le_trans (by linarith only [h1', h2', hnp])
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt htp) _))
      · push Not at hμm2
        have hp_le2 : p_tgt ≤ 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith only [hμm2]))
        have hlb := log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))
        have hd_nn : 0 ≤ (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) := sub_nonneg.mpr hlb.2
        have hd_le : (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, ← inv_pow]
          have hhalf : (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ)⁻¹ ^ 2 / 2 := by linarith only [hlb.1]
          linarith only [hhalf, sq_nonneg (t : ℝ)⁻¹]
        have hpow : (t : ℝ) ^ (-2 : ℝ) ≤ (t : ℝ) ^ (-p_tgt) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        have hip_le : inner ℝ wHat (r t) ≤ ‖wHat‖ := by
          calc inner ℝ wHat (r t)
              = inner ℝ (projVec V1 wHat) (r t) := by rw [projVec_self V1 hwHat_V1]
            _ = inner ℝ wHat (projVec V1 (r t)) := projVec_inner_eq_left V1 wHat (r t)
            _ ≤ ‖wHat‖ * ‖projVec V1 (r t)‖ := real_inner_le_norm _ _
            _ ≤ ‖wHat‖ * ε1 := mul_le_mul_of_nonneg_left (le_of_lt hbig) (norm_nonneg _)
            _ ≤ ‖wHat‖ * 1 := mul_le_mul_of_nonneg_left (by simp only [ε1]; rw [inv_le_one_iff₀]; right; linarith only [hXmax_nn]) (norm_nonneg _)
            _ = ‖wHat‖ := mul_one _
        have hq_nn : 0 ≤ (1 / 4 : ℝ) * (t : ℝ)⁻¹ * ∑ n ∈ S, α n * inner ℝ (X n) (r t) ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg (fun n hn => mul_nonneg (hα_nn n hn) (sq_nonneg _)))
        have h1' := mul_le_mul_of_nonneg_right hip_le hd_nn
        have h2' := mul_le_mul_of_nonneg_left (le_trans hd_le hpow) (norm_nonneg wHat)
        linarith only [h1', h2', hq_nn]
    linarith only [h2, h3, h1q]

private lemma dir_tendsto_of_bdd_residual {d : ℕ} {w : ℕ → Euc d} {wHat : Euc d} {C : ℝ}
    (hwHat : 0 < ‖wHat‖) (hC : ∀ t : ℕ, 1 ≤ t → ‖w t - Real.log (t : ℝ) • wHat‖ ≤ C) :
    Tendsto (fun t : ℕ => (‖w t‖)⁻¹ • w t) atTop (𝓝 ((‖wHat‖)⁻¹ • wHat)) := by
  have hlog : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun t : ℕ => (Real.log (t : ℝ))⁻¹ • w t) atTop (𝓝 wHat) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlog.eventually_gt_atTop (max 1 (C / ε)))
    refine ⟨max T 2, fun t ht => ?_⟩
    have hl : max 1 (C / ε) < Real.log (t : ℝ) := hT t (le_trans (le_max_left _ _) ht)
    have hlp : 0 < Real.log (t : ℝ) := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_of_lt hl))
    rw [dist_eq_norm, show (Real.log (t : ℝ))⁻¹ • w t - wHat = (Real.log (t : ℝ))⁻¹ • (w t - Real.log (t : ℝ) • wHat) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hlp), one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlp)]
    calc (Real.log (t : ℝ))⁻¹ * ‖w t - Real.log (t : ℝ) • wHat‖
        ≤ (Real.log (t : ℝ))⁻¹ * C := mul_le_mul_of_nonneg_left (hC t (by omega)) (inv_nonneg.mpr (le_of_lt hlp))
      _ = C / Real.log (t : ℝ) := by rw [div_eq_inv_mul]
      _ < ε := (div_lt_iff₀ hlp).mpr (by have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hl); linarith)
  have hnorm : Tendsto (fun t : ℕ => ‖(Real.log (t : ℝ))⁻¹ • w t‖⁻¹) atTop (𝓝 (‖wHat‖)⁻¹) :=
    (hdiv.norm).inv₀ (ne_of_gt hwHat)
  have hprod : Tendsto (fun t : ℕ => ‖(Real.log (t : ℝ))⁻¹ • w t‖⁻¹ • ((Real.log (t : ℝ))⁻¹ • w t)) atTop (𝓝 ((‖wHat‖)⁻¹ • wHat)) :=
    hnorm.smul hdiv
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with t ht
  have hlp : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlp), mul_inv, inv_inv, smul_smul]
  congr 1; field_simp [ne_of_gt hlp]

theorem prove_claim_8 : claim_8 := by
  intro N d hN hd
  filter_upwards [generic_kkt_ae N d hN hd] with X hX ℓ β η w0 hsep hloss htail hη0 hη1
  obtain ⟨wHat, hm, α, hkkt, _, hα_pos, _, hli⟩ := hX hsep
  obtain ⟨μp, μm, hμp, hμm, up, um, hup, hlo⟩ := htail
  set S := supportFinset X wHat
  obtain ⟨wTilde, hwt_eq, _⟩ := exists_wTilde_of_li hli (fun n => Real.log (η / α n)) w0
  have hwt : ∀ n ∈ S, η * Real.exp (-inner ℝ (X n) wTilde) = α n := by
    intro n hn; rw [hwt_eq n hn, Real.exp_neg, Real.exp_log (div_pos hη0 (hα_pos n hn))]
    field_simp [ne_of_gt hη0, ne_of_gt (hα_pos n hn)]
  let Sns := Finset.univ.filter (fun n : Fin N => n ∉ S)
  have hθ_ex : ∃ θ : ℝ, 1 < θ ∧ ∀ n : Fin N, n ∉ S → θ ≤ inner ℝ (X n) wHat := by
    by_cases hne : Sns.Nonempty
    · set θ := Sns.inf' hne (fun n => inner ℝ (X n) wHat)
      refine ⟨θ, (Finset.lt_inf'_iff hne).mpr (fun n hn => ?_), fun n hn => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩)⟩
      have h1 := hm.1 n; rw [real_inner_comm] at h1
      exact lt_of_le_of_ne h1 (fun heq => (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ n, by rw [real_inner_comm]; exact heq.symm⟩))
    · exact ⟨2, by norm_num, fun n hn => absurd ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩ hne⟩
  obtain ⟨θ, hθ, hθle⟩ := hθ_ex
  obtain ⟨⟨C0, hC0, hCr⟩, _⟩ := correlation_bound_base hN hd X ℓ β η w0 wHat wTilde α μp μm up um θ
    hsep hloss hμp hμm hup hlo hη0 hη1 hm hkkt hwt hθ hθle
  have hρ : ∀ t : ℕ, 1 ≤ t → ‖gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat‖ ≤ C0 + ‖wTilde‖ := by
    intro t ht
    calc ‖gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat‖
        = ‖(gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat - wTilde) + wTilde‖ := by congr 1; abel
      _ ≤ ‖gdIter X ℓ η w0 t - Real.log (t : ℝ) • wHat - wTilde‖ + ‖wTilde‖ := norm_add_le _ _
      _ ≤ C0 + ‖wTilde‖ := by have hcr := hCr t ht; linarith only [hcr]
  have hwHat_pos : 0 < ‖wHat‖ := norm_pos_iff.mpr (fun hz => by have := hm.1 ⟨0, hN⟩; simp [hz] at this; linarith)
  exact ⟨wHat, hm, ⟨C0 + ‖wTilde‖, by linarith [norm_nonneg wTilde], hρ⟩, dir_tendsto_of_bdd_residual hwHat_pos hρ⟩

theorem prove_claim_3 : claim_3 := by
  intro N d hN hd
  filter_upwards [generic_kkt_ae N d hN hd] with X hX ℓ β η w0 wHat α hsep hloss htail hη0 hη1 hm hkkt hspan
  obtain ⟨wHat', hm', α', hkkt', huniq', hα_pos', _, hli'⟩ := hX hsep
  -- Uniqueness of max-margin vector wHat = wHat'
  have hwHat_eq : wHat = wHat' := by
    have h1 : ‖wHat‖ ^ 2 = ‖wHat'‖ ^ 2 := le_antisymm (hm.2 wHat' hm'.1) (hm'.2 wHat hm.1)
    have hmid : ∀ n : Fin N, 1 ≤ inner ℝ ((1 / 2 : ℝ) • (wHat + wHat')) (X n) := fun n => by
      rw [inner_smul_left, RCLike.conj_to_real, inner_add_left]; linarith [hm.1 n, hm'.1 n]
    have h2 : ‖wHat‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • (wHat + wHat')‖ ^ 2 := hm.2 _ hmid
    have hpar : ‖wHat + wHat'‖ ^ 2 + ‖wHat - wHat'‖ ^ 2 = 2 * (‖wHat‖ ^ 2 + ‖wHat'‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hsq_half : ‖(1 / 2 : ℝ) • (wHat + wHat')‖ ^ 2 = ‖wHat + wHat'‖ ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have hdiff0 : ‖wHat - wHat'‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖wHat - wHat'‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  subst hwHat_eq
  have hα_eq : α = α' := huniq' α hkkt
  subst hα_eq
  obtain ⟨μp, μm, hμp, hμm, up, um, hup, hlo⟩ := htail
  set S := supportFinset X wHat
  set V1 := Submodule.span ℝ ((fun n => X n) '' (S : Set (Fin N)))
  obtain ⟨wTilde, hwt_eq, hwt_orth⟩ := exists_wTilde_of_li hli' (fun n => Real.log (η / α n)) w0
  have hwt : ∀ n ∈ S, η * Real.exp (-inner ℝ (X n) wTilde) = α n := by
    intro n hn; rw [hwt_eq n hn, Real.exp_neg, Real.exp_log (div_pos hη0 (hα_pos' n hn))]
    field_simp [ne_of_gt hη0, ne_of_gt (hα_pos' n hn)]
  let Sns := Finset.univ.filter (fun n : Fin N => n ∉ S)
  have hθ_ex : ∃ θ : ℝ, 1 < θ ∧ ∀ n : Fin N, n ∉ S → θ ≤ inner ℝ (X n) wHat := by
    by_cases hne : Sns.Nonempty
    · set θ := Sns.inf' hne (fun n => inner ℝ (X n) wHat)
      refine ⟨θ, (Finset.lt_inf'_iff hne).mpr (fun n hn => ?_), fun n hn => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩)⟩
      have h1 := hm.1 n; rw [real_inner_comm] at h1
      exact lt_of_le_of_ne h1 (fun heq => (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ n, by rw [real_inner_comm]; exact heq.symm⟩))
    · exact ⟨2, by norm_num, fun n hn => absurd ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩ hne⟩
  obtain ⟨θ, hθ, hθle⟩ := hθ_ex
  set w := gdIter X ℓ η w0
  set r := fun t : ℕ => w t - Real.log (t : ℝ) • wHat - wTilde
  obtain ⟨_, hpart2⟩ := correlation_bound_base hN hd X ℓ β η w0 wHat wTilde α μp μm up um θ
    hsep hloss hμp hμm hup hlo hη0 hη1 hm hkkt hwt hθ hθle
  -- Show r(t) ∈ V1 for all t (since V1 = span X, so GD never moves in V1ᗮ, and w0 - wTilde ∈ V1!)
  have hV1_eq : V1 = Submodule.span ℝ (Set.range X) := by
    have : (fun n => X n) '' (S : Set (Fin N)) = Set.range (fun n : S => X n.1) := by ext v; simp
    simpa [V1, this] using hspan
  have hwHat_V1 : wHat ∈ V1 := by
    rw [hkkt.1]; apply V1.sum_mem; intro n _
    exact V1.smul_mem _ (by rw [hV1_eq]; exact Submodule.subset_span ⟨n, rfl⟩)
  have hr_mem : ∀ t : ℕ, r t ∈ V1 := by
    have hsub_mem : w0 - wTilde ∈ V1 := by
      have hperp : w0 - wTilde ∈ V1ᗮᗮ := by
        intro z hz
        have hzS : ∀ n ∈ S, inner ℝ z (X n) = 0 := fun n hn => by
          rw [real_inner_comm]; exact (Submodule.mem_orthogonal V1 z).mp hz (X n) (Submodule.subset_span ⟨n, hn, rfl⟩)
        rw [real_inner_comm, inner_sub_left, hwt_orth z hzS, sub_self]
      rwa [Submodule.orthogonal_orthogonal] at hperp
    intro t; induction t with
    | zero => simpa [r, w, gdIter, Real.log_zero] using hsub_mem
    | succ t ih =>
      have hg_mem : empGrad X ℓ (w t) ∈ V1 := V1.sum_mem (fun n _ =>
        V1.smul_mem _ (by rw [hV1_eq]; exact Submodule.subset_span ⟨n, rfl⟩))
      have heq : r (t + 1) = r t - η • empGrad X ℓ (w t) - (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) • wHat := by
        simp only [r, w, gdIter, sub_smul]; abel
      rw [heq]; exact V1.sub_mem (V1.sub_mem ih (V1.smul_mem _ hg_mem)) (V1.smul_mem _ hwHat_V1)
  have hproj_r : ∀ t : ℕ, projVec V1 (r t) = r t := fun t => projVec_self V1 (hr_mem t)
  -- Summability of ‖r(t+1) - r(t)‖^2
  have hsm := empLoss_betaSmooth hN hsep hloss
  have hgd := prove_claim_9 d (empLoss X ℓ) (empGrad X ℓ) (β * sigmaMaxSq X) η w0 hsm
    (fun v => Finset.sum_nonneg (fun n _ => le_of_lt (hloss.2.2.1 _))) hη0 hη1
  have hEqGD : gdGen (empGrad X ℓ) η w0 = w := by funext t; induction t with | zero => rfl | succ t ih => simp [gdGen, w, gdIter, ih]
  rw [hEqGD] at hgd
  have hdiff_summ : Summable (fun t : ℕ => ‖r (t + 1) - r t‖ ^ 2) := by
    have hmaj : Summable (fun t : ℕ => η ^ 2 * ‖empGrad X ℓ (w t)‖ ^ 2 + ‖wHat‖ ^ 2 * (t : ℝ) ^ (-2 : ℝ)) :=
      (hgd.1.mul_left _).add ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _)
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hmaj
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp [r, w, gdIter, Real.log_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]; ring_nf; exact le_rfl
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hlog_sub : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) = Real.log (1 + (t : ℝ)⁻¹) := by
      rw [← Real.log_div (by positivity) (ne_of_gt htp)]; congr 1; push_cast; field_simp [ne_of_gt htp]
    have hstep : r (t + 1) - r t = -(η • empGrad X ℓ (w t) + Real.log (1 + (t : ℝ)⁻¹) • wHat) := by
      simp only [r, w, gdIter, ← hlog_sub, sub_smul]; abel
    have hlog_nn : 0 ≤ Real.log (1 + (t : ℝ)⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr htp])
    have hlog_le : Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ)⁻¹ := (log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))).2
    have hip_np : inner ℝ (empGrad X ℓ (w t)) wHat ≤ 0 := by
      simp only [empGrad, sum_inner, inner_smul_left, RCLike.conj_to_real]
      apply Finset.sum_nonpos; intro n _
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hloss.2.2.2.1 _)) (by rw [real_inner_comm]; linarith [hm.1 n])
    have hsq : ‖r (t + 1) - r t‖ ^ 2 = η ^ 2 * ‖empGrad X ℓ (w t)‖ ^ 2 + Real.log (1 + (t : ℝ)⁻¹) ^ 2 * ‖wHat‖ ^ 2 +
        2 * η * Real.log (1 + (t : ℝ)⁻¹) * inner ℝ (empGrad X ℓ (w t)) wHat := by
      rw [hstep, norm_neg, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hη0, abs_of_nonneg hlog_nn, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hsq]
    have hpow2 : Real.log (1 + (t : ℝ)⁻¹) ^ 2 ≤ (t : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, ← inv_pow]
      nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * η * Real.log (1 + (t : ℝ)⁻¹) by positivity) hip_np, sq_nonneg ‖wHat‖]
  -- Prove ‖r(t)‖ → 0 using Appendix A.3 argument!
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    set ε1 := ε / 4
    have hε1 : 0 < ε1 := by positivity
    obtain ⟨C2, hC2, t2, hneg2⟩ := hpart2 ε1 hε1
    have hstep0 : Tendsto (fun t : ℕ => ‖r (t + 1) - r t‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using hdiff_summ.tendsto_atTop_zero.sqrt
    have htail0 : Tendsto (fun m : ℕ => ∑' k : ℕ, ‖r (k + m + 1) - r (k + m)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun u => ‖r (u + 1) - r u‖ ^ 2)
    obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.mp hstep0) ε1 hε1
    obtain ⟨T1, hT1⟩ := (Metric.tendsto_atTop.mp htail0) (ε ^ 2 / 4) (by positivity)
    set Tstart := max (max t2 T0) T1 + 1
    -- Show {t ≥ Tstart | ‖r t‖ < ε1} is unbounded (otherwise harmonic divergence gives contradiction!)
    have hfreq : ∀ N0 : ℕ, ∃ t : ℕ, N0 ≤ t ∧ ‖r t‖ < ε1 := by
      intro N0
      by_contra hall; push Not at hall
      set M0 := max N0 Tstart
      have hge_all : ∀ u : ℕ, M0 ≤ u → ε1 ≤ ‖r u‖ := fun u hu => hall u (le_trans (le_max_left _ _) hu)
      have hstep_dec : ∀ u : ℕ, M0 ≤ u → ‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2 ≤ ‖r (u + 1) - r u‖ ^ 2 - 2 * C2 * (u : ℝ)⁻¹ := by
        intro u hu
        have hsq : ‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2 = ‖r (u + 1) - r u‖ ^ 2 + 2 * inner ℝ (r (u + 1) - r u) (r u) := by
          have hadd : r (u + 1) = (r (u + 1) - r u) + r u := by abel
          have hnorm := norm_add_sq_real (r (u + 1) - r u) (r u)
          rw [← hadd] at hnorm; linarith
        have hneg := hneg2 u (by omega) (by rw [hproj_r u]; exact hge_all u hu)
        rw [Real.rpow_neg_one] at hneg; linarith
      obtain ⟨t, ht_ge, hharm⟩ := harmonic_tail_diverges M0 ((‖r M0‖ ^ 2 + ∑' k : ℕ, ‖r (k + 1) - r k‖ ^ 2 + 1) / (2 * C2))
      have htel : ‖r t‖ ^ 2 - ‖r M0‖ ^ 2 = ∑ u ∈ Finset.Ico M0 t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) :=
        (Finset.sum_Ico_sub (fun u => ‖r u‖ ^ 2) ht_ge).symm
      have hsum_le : ∑ u ∈ Finset.Ico M0 t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) ≤
          (∑ u ∈ Finset.Ico M0 t, ‖r (u + 1) - r u‖ ^ 2) - 2 * C2 * ∑ u ∈ Finset.Ico M0 t, (u : ℝ)⁻¹ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum (fun u hu => hstep_dec u (Finset.mem_Ico.mp hu).1)
      have hs1 := hdiff_summ.sum_le_tsum (Finset.Ico M0 t) (fun _ _ => sq_nonneg _)
      have hmul := (div_le_iff₀ (show 0 < 2 * C2 by linarith)).mp hharm
      nlinarith [sq_nonneg ‖r t‖]
    obtain ⟨t3, ht3_ge, ht3_lt⟩ := hfreq Tstart
    refine ⟨t3, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    -- If ‖r t‖ < ε1, done; else walk back to last s < t with ‖r s‖ < ε1 (so s ≥ t3!)
    by_cases hlt : ‖r t‖ < ε1
    · simp only [ε1] at hlt; linarith
    · have hex_s : ∃ s : ℕ, t3 ≤ s ∧ s < t ∧ ‖r s‖ < ε1 ∧ ∀ u : ℕ, s < u → u ≤ t → ε1 ≤ ‖r u‖ := by
        let G := (Finset.Ico t3 t).filter (fun s => ‖r s‖ < ε1)
        have ht3_lt_t : t3 < t := by
          by_contra h
          have he : t = t3 := Nat.le_antisymm (Nat.le_of_not_lt h) ht
          exact hlt (he ▸ ht3_lt)
        have hGne : G.Nonempty := ⟨t3, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht3_lt_t⟩, ht3_lt⟩⟩
        let s := G.max' hGne
        have hsG := Finset.mem_filter.mp (Finset.max'_mem G hGne)
        refine ⟨s, (Finset.mem_Ico.mp hsG.1).1, (Finset.mem_Ico.mp hsG.1).2, hsG.2, fun u hus hut => ?_⟩
        by_contra hult; push Not at hult
        by_cases hut_eq : u = t
        · subst hut_eq; exact hlt hult
        · have hu_ge_t3 : t3 ≤ u := le_trans (Finset.mem_Ico.mp hsG.1).1 (le_of_lt hus)
          have hu_lt_t : u < t := lt_of_le_of_ne hut hut_eq
          have huG : u ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu_ge_t3, hu_lt_t⟩, hult⟩
          have hle_s : u ≤ s := Finset.le_max' G u huG; omega
      obtain ⟨s, hs_ge, hs_lt, hs_lt1, hmid_ge⟩ := hex_s
      have hsr : ‖r (s + 1)‖ < 2 * ε1 := by
        have hdiff_s := hT0 s (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdiff_s
        calc ‖r (s + 1)‖ = ‖(r (s + 1) - r s) + r s‖ := by congr 1; abel
          _ ≤ ‖r (s + 1) - r s‖ + ‖r s‖ := norm_add_le _ _
          _ < ε1 + ε1 := add_lt_add hdiff_s hs_lt1
          _ = 2 * ε1 := by ring
      have htel : ‖r t‖ ^ 2 - ‖r (s + 1)‖ ^ 2 = ∑ u ∈ Finset.Ico (s + 1) t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) :=
        (Finset.sum_Ico_sub (fun u => ‖r u‖ ^ 2) (by omega : s + 1 ≤ t)).symm
      have hsum_le : ∑ u ∈ Finset.Ico (s + 1) t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) ≤
          ∑ u ∈ Finset.Ico (s + 1) t, ‖r (u + 1) - r u‖ ^ 2 := by
        apply Finset.sum_le_sum; intro u hu
        have hu' := Finset.mem_Ico.mp hu
        have hsq : ‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2 = ‖r (u + 1) - r u‖ ^ 2 + 2 * inner ℝ (r (u + 1) - r u) (r u) := by
          have hadd : r (u + 1) = (r (u + 1) - r u) + r u := by abel
          have hnorm := norm_add_sq_real (r (u + 1) - r u) (r u)
          rw [← hadd] at hnorm; linarith
        have hneg := hneg2 u (by omega) (by rw [hproj_r u]; exact hmid_ge u (by omega) (by omega))
        have htp : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        linarith [mul_nonpos_of_nonpos_of_nonneg (show -C2 ≤ 0 by linarith) (Real.rpow_nonneg (le_of_lt htp) (-1 : ℝ))]
      have htail_s : ∑ u ∈ Finset.Ico (s + 1) t, ‖r (u + 1) - r u‖ ^ 2 < ε ^ 2 / 4 := by
        have hsh : Summable (fun k : ℕ => ‖r (k + (s + 1) + 1) - r (k + (s + 1))‖ ^ 2) :=
          hdiff_summ.comp_injective (fun a b (h : a + (s + 1) = b + (s + 1)) => by omega)
        have h1 : ∑ u ∈ Finset.Ico (s + 1) t, ‖r (u + 1) - r u‖ ^ 2 =
            ∑ k ∈ Finset.range (t - (s + 1)), ‖r (k + (s + 1) + 1) - r (k + (s + 1))‖ ^ 2 := by
          refine Finset.sum_nbij (fun u => u - (s + 1)) ?_ ?_ ?_ ?_
          · intro u hu; have := Finset.mem_Ico.mp hu; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab; have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; dsimp at hab; omega
          · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + (s + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
          · intro u hu
            have hu' := Finset.mem_Ico.mp hu
            have heq_u : u - (s + 1) + (s + 1) = u := Nat.sub_add_cancel hu'.1
            simp only [heq_u]
        rw [h1]
        have h2 := hsh.sum_le_tsum (Finset.range (t - (s + 1))) (fun _ _ => sq_nonneg _)
        have h3 := hT1 (s + 1) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => sq_nonneg _))] at h3
        linarith
      have hsq_lt : ‖r t‖ ^ 2 < ε ^ 2 := by
        have hsr2 : ‖r (s + 1)‖ ^ 2 < (2 * ε1) ^ 2 := by nlinarith only [hsr, norm_nonneg (r (s + 1))]
        have h2e : (2 * ε1) ^ 2 = ε ^ 2 / 4 := by simp only [ε1]; ring
        have hdiff : ‖r t‖ ^ 2 - ‖r (s + 1)‖ ^ 2 < ε ^ 2 / 4 := by linarith only [htel, hsum_le, htail_s]
        nlinarith only [hsr2, h2e, hdiff, hε]
      nlinarith only [hsq_lt, hε, norm_nonneg (r t)]
  refine ⟨wTilde, hwt, ?_⟩
  have hEq : (fun t : ℕ => w t - Real.log (t : ℝ) • wHat) = (fun t : ℕ => r t + wTilde) := by
    funext t; simp [r]
  rw [hEq]; simpa using hr_zero.add tendsto_const_nhds



-- =========================================================================
-- Part 4a: Multi-class Lemma 20 (claim_19) and Theorem 7 (claim_6)
-- =========================================================================

private lemma mc_betaSmooth {N K d : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (X : Fin N → Euc d) (y : Fin N → Fin K) (hsep : mcIsLinSep X y) :
    let β := 4 * ∑ n : Fin N, ‖X n‖ ^ 2
    0 < β ∧
    (∀ w : MCEuc K d, HasGradientAt (mcLoss X y) (mcGrad X y w) w) ∧
    (∀ u v : MCEuc K d, ‖mcGrad X y u - mcGrad X y v‖ ≤ β * ‖u - v‖) := by
  intro β
  have hβ : 0 < β := by
    obtain ⟨wstar, hwstar⟩ := hsep
    let n0 : Fin N := ⟨0, hN⟩
    let k0 : Fin K := if y n0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk0 : k0 ≠ y n0 := by
      simp only [k0]; split_ifs with h
      · rw [h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
      · exact Ne.symm h
    have hlt := hwstar n0 k0 hk0
    have hxn : X n0 ≠ 0 := fun h => by simp [mcEmb, h] at hlt
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun n _ => sq_nonneg _) ⟨n0, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hxn)⟩)
  have hprob_nn : ∀ (x : Euc d) (w : MCEuc K d) (k : Fin K), 0 ≤ mcProb x w k := fun x w k =>
    div_nonneg (le_of_lt (Real.exp_pos _)) (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
  have hprob_sum1 : ∀ (x : Euc d) (w : MCEuc K d), ∑ k : Fin K, mcProb x w k = 1 := fun x w => by
    simp only [mcProb, ← Finset.sum_div]
    exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩))
  have hcancel : ∀ (w : MCEuc K d) (n : Fin N),
      ∑ k : Fin K, mcProb (X n) w k • (mcEmb k (X n) - mcEmb (y n) (X n)) =
      ∑ k : Fin K, mcProb (X n) w k • mcEmb k (X n) - mcEmb (y n) (X n) := by
    intro w n
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hprob_sum1 (X n) w, one_smul]
  have hmcEmb_norm : ∀ (k : Fin K) (x : Euc d), ‖mcEmb k x‖ = ‖x‖ := by
    intro k x
    have hsq : ‖mcEmb k x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · simp [mcEmb]
      · intro r _ hr; simp [mcEmb, hr]
      · intro h; exact absurd (Finset.mem_univ k) h
    nlinarith [norm_nonneg (mcEmb k x), norm_nonneg x]
  have hprob_lip : ∀ (x : Euc d) (u v : MCEuc K d),
      ∑ k : Fin K, |mcProb x u k - mcProb x v k| ≤ 4 * ‖x‖ * ‖u - v‖ := by
    intro x u v
    let dvec : MCEuc K d := u - v
    let pr : Fin K → ℝ → ℝ := fun r s => mcProb x (v + s • dvec) r
    have hpr_d : ∀ (r : Fin K) (s : ℝ),
        HasDerivAt (pr r) (pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x))) s := by
      intro r s
      let ws := v + s • dvec
      have hnum : HasDerivAt (fun t : ℝ => Real.exp (inner ℝ (v + t • dvec) (mcEmb r x)))
          (Real.exp (inner ℝ ws (mcEmb r x)) * inner ℝ dvec (mcEmb r x)) s := by
        have hl : HasDerivAt (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb r x)) (inner ℝ dvec (mcEmb r x)) s := by
          have : (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb r x)) =
              (fun t => inner ℝ v (mcEmb r x) + t * inner ℝ dvec (mcEmb r x)) := by
            ext t; simp [inner_add_left, inner_smul_left]
          rw [this]
          simpa using ((hasDerivAt_id s).mul_const (inner ℝ dvec (mcEmb r x))).const_add (inner ℝ v (mcEmb r x))
        exact (Real.hasDerivAt_exp _).comp s hl
      have hden : HasDerivAt (fun t : ℝ => ∑ j : Fin K, Real.exp (inner ℝ (v + t • dvec) (mcEmb j x)))
          (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x)) * inner ℝ dvec (mcEmb j x)) s :=
        HasDerivAt.fun_sum (fun j _ => by
          have hl : HasDerivAt (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb j x)) (inner ℝ dvec (mcEmb j x)) s := by
            have : (fun t : ℝ => inner ℝ (v + t • dvec) (mcEmb j x)) =
                (fun t => inner ℝ v (mcEmb j x) + t * inner ℝ dvec (mcEmb j x)) := by
              ext t; simp [inner_add_left, inner_smul_left]
            rw [this]
            simpa using ((hasDerivAt_id s).mul_const (inner ℝ dvec (mcEmb j x))).const_add (inner ℝ v (mcEmb j x))
          exact (Real.hasDerivAt_exp _).comp s hl)
      have hZ : ∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x)) ≠ 0 :=
        ne_of_gt (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
      have hd := hnum.fun_div hden hZ
      have hval : (Real.exp (inner ℝ ws (mcEmb r x)) * inner ℝ dvec (mcEmb r x) * (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x))) -
          Real.exp (inner ℝ ws (mcEmb r x)) * (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x)) * inner ℝ dvec (mcEmb j x))) /
          (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x))) ^ 2 =
          pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x)) := by
        have hpull : ∑ x_1 : Fin K, pr x_1 s * inner ℝ dvec (mcEmb x_1 x) =
            (∑ x_1 : Fin K, Real.exp (inner ℝ ws (mcEmb x_1 x)) * inner ℝ dvec (mcEmb x_1 x)) / (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x))) := by
          simp only [pr, mcProb, Finset.sum_div]; apply Finset.sum_congr rfl; intro x_1 _; ring
        rw [hpull]
        change _ = (Real.exp (inner ℝ ws (mcEmb r x)) / (∑ j : Fin K, Real.exp (inner ℝ ws (mcEmb j x)))) * _
        field_simp [hZ]
      change HasDerivAt (fun t : ℝ => Real.exp (inner ℝ (v + t • dvec) (mcEmb r x)) / (∑ j : Fin K, Real.exp (inner ℝ (v + t • dvec) (mcEmb j x)))) _ s
      exact hval ▸ hd
    let σ : Fin K → ℝ := fun r => if 0 ≤ mcProb x u r - mcProb x v r then 1 else -1
    let g : ℝ → ℝ := fun s => ∑ r : Fin K, σ r * pr r s
    have hgd : ∀ s : ℝ, HasDerivAt g
        (∑ r : Fin K, σ r * (pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x)))) s :=
      fun s => HasDerivAt.fun_sum (fun r _ => (hpr_d r s).const_mul (σ r))
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s => ∑ r : Fin K, σ r * (pr r s * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j s * inner ℝ dvec (mcEmb j x))))
      (show (0 : ℝ) < 1 by norm_num)
      (fun s _ => (hgd s).continuousAt.continuousWithinAt) (fun s _ => hgd s)
    have hsum_abs : ∑ r : Fin K, |mcProb x u r - mcProb x v r| = g 1 - g 0 := by
      simp only [g, pr, zero_smul, add_zero, one_smul, show v + dvec = u by simp [dvec], ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      simp only [σ]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have hσ_abs : ∀ r : Fin K, |σ r| = 1 := fun r => by simp only [σ]; split_ifs <;> norm_num
    have hM : ∀ r : Fin K, |inner ℝ dvec (mcEmb r x)| ≤ ‖x‖ * ‖dvec‖ := fun r => by
      calc |inner ℝ dvec (mcEmb r x)| ≤ ‖dvec‖ * ‖mcEmb r x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ * ‖dvec‖ := by rw [hmcEmb_norm, mul_comm]
    have havg : |∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)| ≤ ‖x‖ * ‖dvec‖ := by
      calc |∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)|
          ≤ ∑ j : Fin K, |pr j c * inner ℝ dvec (mcEmb j x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin K, pr j c * |inner ℝ dvec (mcEmb j x)| :=
            Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (hprob_nn x _ j)])
        _ ≤ ∑ j : Fin K, pr j c * (‖x‖ * ‖dvec‖) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hM j) (hprob_nn x _ j))
        _ = ‖x‖ * ‖dvec‖ := by rw [← Finset.sum_mul, hprob_sum1 x _, one_mul]
    rw [hsum_abs, ← show (g 1 - g 0) / (1 - 0) = g 1 - g 0 by ring, ← hslope]
    calc ∑ r : Fin K, σ r * (pr r c * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)))
        ≤ ∑ r : Fin K, |σ r * (pr r c * (inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)))| :=
          Finset.sum_le_sum (fun r _ => le_abs_self _)
      _ = ∑ r : Fin K, pr r c * |inner ℝ dvec (mcEmb r x) - ∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x)| :=
          Finset.sum_congr rfl (fun r _ => by rw [abs_mul, hσ_abs r, one_mul, abs_mul, abs_of_nonneg (hprob_nn x _ r)])
      _ ≤ ∑ r : Fin K, pr r c * (2 * ‖x‖ * ‖dvec‖) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (by
            have htri := abs_sub (inner ℝ dvec (mcEmb r x)) (∑ j : Fin K, pr j c * inner ℝ dvec (mcEmb j x))
            linarith [hM r, havg]) (hprob_nn x _ r))
      _ = 2 * ‖x‖ * ‖dvec‖ := by rw [← Finset.sum_mul, hprob_sum1 x _, one_mul]
      _ ≤ 4 * ‖x‖ * ‖dvec‖ := by nlinarith [norm_nonneg x, norm_nonneg dvec]
  refine ⟨hβ, mc_loss_hasGrad X y, fun u v => ?_⟩
  rw [mcGrad, mcGrad, ← Finset.sum_sub_distrib]
  calc ‖∑ n : Fin N, (∑ k : Fin K, mcProb (X n) u k • (mcEmb k (X n) - mcEmb (y n) (X n)) -
          ∑ k : Fin K, mcProb (X n) v k • (mcEmb k (X n) - mcEmb (y n) (X n)))‖
      ≤ ∑ n : Fin N, ‖∑ k : Fin K, (mcProb (X n) u k - mcProb (X n) v k) • mcEmb k (X n)‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
        rw [hcancel u n, hcancel v n]
        have : (∑ k : Fin K, mcProb (X n) u k • mcEmb k (X n) - mcEmb (y n) (X n)) -
            (∑ k : Fin K, mcProb (X n) v k • mcEmb k (X n) - mcEmb (y n) (X n)) =
            ∑ k : Fin K, (mcProb (X n) u k - mcProb (X n) v k) • mcEmb k (X n) := by
          simp only [sub_smul, Finset.sum_sub_distrib]; abel
        rw [this]
    _ ≤ ∑ n : Fin N, (∑ k : Fin K, |mcProb (X n) u k - mcProb (X n) v k|) * ‖X n‖ := by
        apply Finset.sum_le_sum; intro n _
        refine le_trans (norm_sum_le _ _) ?_
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum; intro k _
        rw [norm_smul, Real.norm_eq_abs, hmcEmb_norm]
    _ ≤ ∑ n : Fin N, (4 * ‖X n‖ * ‖u - v‖) * ‖X n‖ :=
        Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (hprob_lip (X n) u v) (norm_nonneg _))
    _ = β * ‖u - v‖ := by simp only [β, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring

private lemma mc_gd_summable {N K d : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (X : Fin N → Euc d) (y : Fin N → Fin K) (hsep : mcIsLinSep X y)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 2 / (4 * ∑ n : Fin N, ‖X n‖ ^ 2))
    (w0 : MCEuc K d) :
    Summable (fun u : ℕ => ‖mcGrad X y (mcGD X y η w0 u)‖ ^ 2) := by
  set β := 4 * ∑ n : Fin N, ‖X n‖ ^ 2
  obtain ⟨hβ, hgrad, hlip⟩ := mc_betaSmooth hN hK X y hsep
  let e : MCEuc K d ≃ₗᵢ[ℝ] Euc (K * d) :=
    { toFun := fun w => WithLp.equiv 2 (Fin (K * d) → ℝ) |>.symm (fun i => w (finProdFinEquiv.symm i))
      invFun := fun z => WithLp.equiv 2 (Fin K × Fin d → ℝ) |>.symm (fun p => z (finProdFinEquiv p))
      left_inv := fun w => by ext p; change w (finProdFinEquiv.symm (finProdFinEquiv p)) = w p; simp
      right_inv := fun z => by ext i; change z.ofLp (finProdFinEquiv (finProdFinEquiv.symm i)) = z.ofLp i; exact congrArg z.ofLp (finProdFinEquiv.apply_symm_apply i)
      map_add' := fun u v => by ext i; simp
      map_smul' := fun r w => by ext i; simp
      norm_map' := fun w => by
        let ew : Euc (K * d) := WithLp.equiv 2 (Fin (K * d) → ℝ) |>.symm (fun i => w (finProdFinEquiv.symm i))
        change ‖ew‖ = ‖w‖
        have hsq : ‖ew‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => by simp [ew])
        nlinarith [norm_nonneg ew, norm_nonneg w] }
  let L' : Euc (K * d) → ℝ := fun z => mcLoss X y (e.symm z)
  let gL' : Euc (K * d) → Euc (K * d) := fun z => e (mcGrad X y (e.symm z))
  have hsm : isBetaSmooth L' gL' β := by
    refine ⟨hβ, fun z => ?_, fun u v => ?_⟩
    · rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := (hgrad (e.symm z)).hasFDerivAt.comp z e.symm.toContinuousLinearMap.hasFDerivAt
      have hdual : InnerProductSpace.toDual ℝ (Euc (K * d)) (gL' z) =
          (InnerProductSpace.toDual ℝ (MCEuc K d) (mcGrad X y (e.symm z))).comp e.symm.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext; intro v
        simp only [InnerProductSpace.toDual_apply_apply, gL', ContinuousLinearMap.comp_apply]
        exact e.inner_map_eq_flip _ _
      rwa [hdual]
    · rw [show gL' u - gL' v = e (mcGrad X y (e.symm u) - mcGrad X y (e.symm v)) by simp [gL', map_sub], e.norm_map]
      have h := hlip (e.symm u) (e.symm v)
      rwa [← map_sub, e.symm.norm_map] at h
  have hnn : ∀ z : Euc (K * d), 0 ≤ L' z := fun z => Finset.sum_nonneg (fun n _ =>
    Real.log_nonneg (by
      have h1 : Real.exp (inner ℝ (e.symm z) (mcEmb (y n) (X n) - mcEmb (y n) (X n))) = 1 := by simp
      calc (1 : ℝ) = Real.exp (inner ℝ (e.symm z) (mcEmb (y n) (X n) - mcEmb (y n) (X n))) := h1.symm
        _ ≤ ∑ k : Fin K, Real.exp (inner ℝ (e.symm z) (mcEmb k (X n) - mcEmb (y n) (X n))) :=
            Finset.single_le_sum (f := fun k : Fin K => Real.exp (inner ℝ (e.symm z) (mcEmb k (X n) - mcEmb (y n) (X n))))
              (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ (y n))))
  have hres := (prove_claim_9 (K * d) L' gL' β η (e w0) hsm hnn hη0 hη1).1
  have hiter : ∀ t : ℕ, gdGen gL' η (e w0) t = e (mcGD X y η w0 t) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp only [gdGen, mcGD, ih, gL', e.symm_apply_apply, map_sub, map_smul]
  have heq : (fun u : ℕ => ‖gL' (gdGen gL' η (e w0) u)‖ ^ 2) =
      (fun u : ℕ => ‖mcGrad X y (mcGD X y η w0 u)‖ ^ 2) := by
    funext u; simp [hiter u, gL', e.symm_apply_apply, e.norm_map]
  rwa [heq] at hres

private lemma mc_loss_tendsto_zero {N K d : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (X : Fin N → Euc d) (y : Fin N → Fin K) (w : ℕ → MCEuc K d)
    (hsep : mcIsLinSep X y) (hgsumm : Summable (fun u : ℕ => ‖mcGrad X y (w u)‖ ^ 2)) :
    Tendsto (fun t : ℕ => mcLoss X y (w t)) atTop (𝓝 0) := by
  have hg0 : Tendsto (fun t : ℕ => ‖mcGrad X y (w t)‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hgsumm.tendsto_atTop_zero.sqrt
  obtain ⟨wstar, hwstar⟩ := hsep
  have hne : ∃ n : Fin N, ∃ k : Fin K, k ≠ y n := ⟨⟨0, hN⟩, if y ⟨0, hN⟩ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by split_ifs with h <;> simp [h]; exact fun he => by have := congrArg Fin.val he; dsimp at this; omega⟩
  let bad := Finset.univ.filter (fun p : Fin N × Fin K => p.2 ≠ y p.1)
  have hbad_ne : bad.Nonempty := by obtain ⟨n, k, hk⟩ := hne; exact ⟨(n, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  set δ := bad.inf' hbad_ne (fun p => -inner ℝ wstar (mcEmb p.2 (X p.1) - mcEmb (y p.1) (X p.1)))
  have hδ : 0 < δ := (Finset.lt_inf'_iff hbad_ne).mpr (fun p hp => by linarith [hwstar p.1 p.2 (Finset.mem_filter.mp hp).2])
  have hmin_sep : ∀ (n : Fin N) (k : Fin K), k ≠ y n → δ ≤ -inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n)) :=
    fun n k hk => Finset.inf'_le (s := bad) (f := fun p : Fin N × Fin K => -inner ℝ wstar (mcEmb p.2 (X p.1) - mcEmb (y p.1) (X p.1)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (n, k), hk⟩)
  have hprob_sum_le : ∀ t : ℕ, δ * ∑ n : Fin N, (1 - mcProb (X n) (w t) (y n)) ≤ ‖wstar‖ * ‖mcGrad X y (w t)‖ := by
    intro t
    have h1 : -inner ℝ wstar (mcGrad X y (w t)) ≤ ‖wstar‖ * ‖mcGrad X y (w t)‖ :=
      le_trans (le_abs_self _) (by rw [abs_neg]; exact abs_real_inner_le_norm _ _)
    have h2 : -inner ℝ wstar (mcGrad X y (w t)) =
        ∑ n : Fin N, ∑ k : Fin K, mcProb (X n) (w t) k * (-inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n))) := by
      simp only [mcGrad, inner_sum, inner_smul_right, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro k _; ring
    have hstep1 : δ * ∑ n : Fin N, (1 - mcProb (X n) (w t) (y n)) =
        ∑ n : Fin N, ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k * δ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
      rw [← Finset.sum_mul]
      have hp1 : ∑ k : Fin K, mcProb (X n) (w t) k = 1 := by
        simp only [mcProb, ← Finset.sum_div]
        exact div_self (ne_of_gt (Finset.sum_pos (fun k _ => Real.exp_pos (inner ℝ (w t) (mcEmb k (X n)))) ⟨y n, Finset.mem_univ _⟩))
      have hadd := Finset.add_sum_erase Finset.univ (fun k => mcProb (X n) (w t) k) (Finset.mem_univ (y n))
      have hdiff : ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k = 1 - mcProb (X n) (w t) (y n) := by
        linarith only [hp1, hadd]
      rw [hdiff, mul_comm]
    have hstep2 : ∑ n : Fin N, ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k * δ ≤
        ∑ n : Fin N, ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k * (-inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n))) := by
      refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun k hk => ?_))
      exact mul_le_mul_of_nonneg_left (hmin_sep n k (Finset.ne_of_mem_erase hk)) (le_of_lt (mc_prob_pos (X n) (w t) k))
    have hstep3 : ∑ n : Fin N, ∑ k ∈ Finset.univ.erase (y n), mcProb (X n) (w t) k * (-inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n))) =
        ∑ n : Fin N, ∑ k : Fin K, mcProb (X n) (w t) k * (-inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n))) := by
      apply Finset.sum_congr rfl; intro n _
      have hadd := Finset.add_sum_erase Finset.univ (fun k => mcProb (X n) (w t) k * (-inner ℝ wstar (mcEmb k (X n) - mcEmb (y n) (X n)))) (Finset.mem_univ (y n))
      have h0 : mcProb (X n) (w t) (y n) * (-inner ℝ wstar (mcEmb (y n) (X n) - mcEmb (y n) (X n))) = 0 := by simp
      rw [h0, zero_add] at hadd; exact hadd
    rw [hstep1]; exact le_trans hstep2 (by rw [hstep3, ← h2]; exact h1)
  have hp_le1 : ∀ (n : Fin N) (t : ℕ), mcProb (X n) (w t) (y n) ≤ 1 := fun n t => by
    simp only [mcProb]
    exact (div_le_one (Finset.sum_pos (fun k _ => Real.exp_pos (inner ℝ (w t) (mcEmb k (X n)))) ⟨y n, Finset.mem_univ _⟩)).mpr
      (Finset.single_le_sum (f := fun k : Fin K => Real.exp (inner ℝ (w t) (mcEmb k (X n))))
        (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ (y n)))
  have hsum_err : Tendsto (fun t : ℕ => ∑ n : Fin N, (1 - mcProb (X n) (w t) (y n))) atTop (𝓝 0) :=
    squeeze_zero (fun t => Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (hp_le1 n t)))
      (fun t => (le_div_iff₀' hδ).mpr (hprob_sum_le t))
      (by simpa using (hg0.const_mul ‖wstar‖).div_const δ)
  have hprob1 : ∀ n : Fin N, Tendsto (fun t : ℕ => mcProb (X n) (w t) (y n)) atTop (𝓝 1) := fun n => by
    have h0 : Tendsto (fun t : ℕ => 1 - mcProb (X n) (w t) (y n)) atTop (𝓝 0) :=
      squeeze_zero (fun t => sub_nonneg.mpr (hp_le1 n t))
        (fun t => Finset.single_le_sum (f := fun m : Fin N => 1 - mcProb (X m) (w t) (y m))
          (fun m _ => sub_nonneg.mpr (hp_le1 m t)) (Finset.mem_univ n))
        hsum_err
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have heq_loss : (fun t : ℕ => mcLoss X y (w t)) = fun t => ∑ n : Fin N, -Real.log (mcProb (X n) (w t) (y n)) := by
    funext t; apply Finset.sum_congr rfl; intro n _
    have hden_eq : ∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X n) - mcEmb (y n) (X n))) =
        (∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X n)))) / Real.exp (inner ℝ (w t) (mcEmb (y n) (X n))) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; rw [inner_sub_right, Real.exp_sub]
    rw [hden_eq, mcProb,
      Real.log_div (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨y n, Finset.mem_univ _⟩)) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨y n, Finset.mem_univ _⟩))]
    ring
  rw [heq_loss, show (0 : ℝ) = ∑ _n : Fin N, (0 : ℝ) by simp]
  exact tendsto_sum_nhds (fun n _ => by simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp (hprob1 n)).neg)

private lemma mc_corr_decomp {N K d : ℕ}
    (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat wTilde : MCEuc K d) (η : ℝ)
    (w : ℕ → MCEuc K d) (r : ℕ → MCEuc K d)
    (uFn zFn : Fin N → Fin K → ℕ → ℝ) (sFn : Fin N → ℕ → ℝ) (aFn : Fin N → Fin K → ℝ)
    (hw_rec : ∀ t : ℕ, w (t + 1) = w t - η • mcGrad X y (w t))
    (hr_eq : ∀ t : ℕ, r t = w t - Real.log (t : ℝ) • wHat - wTilde)
    (hu_eq : ∀ n k t, uFn n k t = inner ℝ (w t) (mcDiff X y n k))
    (hz_eq : ∀ n k t, zFn n k t = inner ℝ (mcDiff X y n k) (r t))
    (ha_eq : ∀ n k, aFn n k = Real.exp (-inner ℝ wTilde (mcDiff X y n k)))
    (hwHat_sum : wHat = η • ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin K => p.1 ∈ mcSupport X y wHat p.2),
      Real.exp (-inner ℝ wTilde (mcDiff X y p.1 p.2)) • mcDiff X y p.1 p.2)
    (hne_of_mem_S : ∀ n k, n ∈ mcSupport X y wHat k → k ≠ y n)
    (hmargin_S : ∀ n k, n ∈ mcSupport X y wHat k → inner ℝ wHat (mcDiff X y n k) = 1)
    (hmcProb_eq : ∀ n k t, mcProb (X n) (w t) k = Real.exp (-uFn n k t) / (1 + sFn n t)) :
    ∀ t : ℕ, 1 ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) =
      inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) +
      ∑ n : Fin N, η * (
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)) := by
  intro t ht
  have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlog_sub : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) = Real.log (1 + (t : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) (ne_of_gt htp)]; congr 1; push_cast; field_simp [ne_of_gt htp]
  have hstep : r (t + 1) - r t = -(η • mcGrad X y (w t)) - Real.log (1 + (t : ℝ)⁻¹) • wHat := by
    rw [hr_eq (t + 1), hr_eq t, hw_rec t, ← hlog_sub, sub_smul]; abel
  rw [hstep, inner_sub_left, inner_neg_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  have hgrad_ip : -η * inner ℝ (mcGrad X y (w t)) (r t) =
      ∑ n : Fin N, ∑ k ∈ Finset.univ.erase (y n), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t := by
    simp only [mcGrad, sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y n))]
    simp only [sub_self, inner_zero_left, mul_zero, zero_add]
    apply Finset.sum_congr rfl; intro k _
    rw [hmcProb_eq n k t, show mcEmb k (X n) - mcEmb (y n) (X n) = -mcDiff X y n k by simp [mcDiff], inner_neg_left, ← hz_eq n k t]
    ring
  have hmul4 : ∀ (c1 c2 c3 c4 : ℝ), (c1 * (c2 * c3)) * c4 = (c1 * (c4 * c2)) * c3 := fun _ _ _ _ => by ring
  have hw_ip : inner ℝ wHat (r t) * (t : ℝ)⁻¹ =
      ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k), η * ((t : ℝ)⁻¹ * aFn n k) * zFn n k t := by
    set Sset : Finset (Fin N × Fin K) := Finset.univ.filter (fun p => p.1 ∈ mcSupport X y wHat p.2)
    conv_lhs => rw [hwHat_sum]
    rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    have hSset_eq : Sset = Finset.univ.biUnion (fun n => (Finset.univ.filter (fun k => n ∈ mcSupport X y wHat k)).map ⟨fun k => (n, k), fun a b h => (Prod.mk.inj h).2⟩) := by
      ext ⟨n, k⟩
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨n, k, h, rfl⟩
      · rintro ⟨a, b, h, hab⟩; rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; exact h
    rw [hSset_eq]
    rw [Finset.sum_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr (fun p ha hb => by
      simp only [Finset.mem_map] at ha hb; obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := hb; exact hab (Prod.mk.inj h).1.symm))]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.sum_map, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    change η * inner ℝ (Real.exp (-inner ℝ wTilde (mcDiff X y n k)) • mcDiff X y n k) (r t) * (t : ℝ)⁻¹ =
      η * ((t : ℝ)⁻¹ * aFn n k) * zFn n k t
    rw [inner_smul_left, RCLike.conj_to_real, ← ha_eq n k, ← hz_eq n k t]
    exact hmul4 _ _ _ _
  rw [show -(η * inner ℝ (mcGrad X y (w t)) (r t)) = -η * inner ℝ (mcGrad X y (w t)) (r t) by ring, hgrad_ip]
  have hsplit : ∀ n : Fin N,
      ∑ k ∈ Finset.univ.erase (y n), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t =
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) := by
    intro n
    have hU : Finset.univ.erase (y n) =
        Finset.univ.filter (fun k => n ∈ mcSupport X y wHat k) ∪
        Finset.univ.filter (fun k => k ≠ y n ∧ n ∉ mcSupport X y wHat k) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      constructor
      · intro hne; by_cases hm : n ∈ mcSupport X y wHat k; exact Or.inl hm; exact Or.inr ⟨hne, hm⟩
      · rintro (hm | ⟨hne, _⟩); exact hne_of_mem_S n k hm; exact hne
    have hdisj : Disjoint (Finset.univ.filter (fun k => n ∈ mcSupport X y wHat k))
        (Finset.univ.filter (fun k => k ≠ y n ∧ n ∉ mcSupport X y wHat k)) :=
      Finset.disjoint_left.mpr (fun k h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2)
    rw [hU, Finset.sum_union hdisj]
  have hrhs_eq : ∑ n : Fin N, η * (
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)) =
      (∑ n : Fin N, ∑ k ∈ Finset.univ.erase (y n), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) -
      inner ℝ wHat (r t) * (t : ℝ)⁻¹ := by
    rw [hw_ip, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _
    rw [hsplit n, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hS_sub : ∑ k ∈ Finset.univ.filter (fun k => n ∈ mcSupport X y wHat k), η * (((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) =
        (∑ k ∈ Finset.univ.filter (fun k => n ∈ mcSupport X y wHat k), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) -
        (∑ k ∈ Finset.univ.filter (fun k => n ∈ mcSupport X y wHat k), η * ((t : ℝ)⁻¹ * aFn n k) * zFn n k t) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k hk
      have hmk : inner ℝ wHat (mcDiff X y n k) = 1 := hmargin_S n k (Finset.mem_filter.mp hk).2
      have hu_add : uFn n k t = Real.log (t : ℝ) + inner ℝ wTilde (mcDiff X y n k) + zFn n k t := by
        rw [hu_eq n k t, hz_eq n k t]
        calc inner ℝ (w t) (mcDiff X y n k)
            = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (mcDiff X y n k) := by
                congr 1; rw [hr_eq t]; abel
          _ = Real.log (t : ℝ) * inner ℝ wHat (mcDiff X y n k) + inner ℝ wTilde (mcDiff X y n k) + inner ℝ (r t) (mcDiff X y n k) := by
                simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          _ = Real.log (t : ℝ) + inner ℝ wTilde (mcDiff X y n k) + inner ℝ (mcDiff X y n k) (r t) := by
                rw [hmk, mul_one, real_inner_comm (r t) (mcDiff X y n k)]
      have hre : Real.exp (-uFn n k t) = (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) := by
        rw [hu_add, show -(Real.log (t : ℝ) + inner ℝ wTilde (mcDiff X y n k) + zFn n k t) =
            -Real.log (t : ℝ) + (-inner ℝ wTilde (mcDiff X y n k)) + (-zFn n k t) by ring,
          Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log htp, ← ha_eq n k]
      rw [hre]; ring
    rw [hS_sub]
    have hNS_eq : ∑ k ∈ Finset.univ.filter (fun k => k ≠ y n ∧ n ∉ mcSupport X y wHat k), η * (Real.exp (-uFn n k t) / (1 + sFn n t) * zFn n k t) =
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ y n ∧ n ∉ mcSupport X y wHat k), η * (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hNS_eq]; ring
  rw [hrhs_eq]; ring

private lemma mc_sample_bound {N K d : ℕ}
    (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat wTilde : MCEuc K d) (θ : ℝ)
    (w r : ℕ → MCEuc K d)
    (uFn zFn : Fin N → Fin K → ℕ → ℝ) (sFn : Fin N → ℕ → ℝ) (aFn : Fin N → Fin K → ℝ)
    (An Bn : Fin N → ℝ) (Amax Bmax : ℝ) (n : Fin N) (t : ℕ)
    (hθ : 1 < θ)
    (hθle : ∀ n : Fin N, ∀ k : Fin K, k ≠ y n → n ∉ mcSupport X y wHat k → θ ≤ inner ℝ (mcDiff X y n k) wHat)
    (hne_of_mem_S : ∀ n k, n ∈ mcSupport X y wHat k → k ≠ y n)
    (hmargin_S : ∀ n k, n ∈ mcSupport X y wHat k → inner ℝ wHat (mcDiff X y n k) = 1)
    (hr_eq : ∀ t : ℕ, r t = w t - Real.log (t : ℝ) • wHat - wTilde)
    (hu_eq_d : ∀ k, uFn n k t = inner ℝ (w t) (mcDiff X y n k))
    (hz_eq_d : ∀ k, zFn n k t = inner ℝ (mcDiff X y n k) (r t))
    (ha_eq_d : ∀ k, aFn n k = Real.exp (-inner ℝ wTilde (mcDiff X y n k)))
    (hs_eq_d : sFn n t = ∑ k ∈ Finset.univ.erase (y n), Real.exp (-uFn n k t))
    (hAn_eq : An n = ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k), aFn n k)
    (hBn_eq : Bn n = ∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k), aFn n k)
    (hAn_le : An n ≤ Amax) (hBn_le : Bn n ≤ Bmax)
    (hAmax_nn : 0 ≤ Amax) (hBmax_nn : 0 ≤ Bmax)
    (ht2r : (2 : ℝ) ≤ (t : ℝ)) (hsn_le : sFn n t ≤ 1 / 16) (h3A_le : 3 * An n * (t : ℝ)⁻¹ ≤ 1 / 16) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
      ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
    (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
      (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) ≤
    (3 / 4 : ℝ) * (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
      (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) +
    Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ) := by
  have htp : (0 : ℝ) < (t : ℝ) := by linarith only [ht2r]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith only [ht2r]
  have hti_nn : 0 ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt htp)
  have hθp_nn : 0 ≤ (t : ℝ) ^ (-θ) := Real.rpow_nonneg (le_of_lt htp) _
  have h2p_nn : 0 ≤ (t : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (le_of_lt htp) _
  have ha_nn : ∀ k, 0 ≤ aFn n k := fun k => by rw [ha_eq_d k]; exact le_of_lt (Real.exp_pos _)
  have hta_nn : ∀ k, 0 ≤ (t : ℝ)⁻¹ * aFn n k := fun k => mul_nonneg hti_nn (ha_nn k)
  have hsn_nn : 0 ≤ sFn n t := by rw [hs_eq_d]; exact Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
  have h1s_pos : 0 < 1 + sFn n t := by linarith only [hsn_nn]
  let Sn := Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k)
  let Sns := Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k)
  have hu_decomp : ∀ k, uFn n k t = Real.log (t : ℝ) * inner ℝ (mcDiff X y n k) wHat + inner ℝ wTilde (mcDiff X y n k) + zFn n k t := fun k => by
    rw [hu_eq_d k, hz_eq_d k]
    calc inner ℝ (w t) (mcDiff X y n k)
        = inner ℝ (Real.log (t : ℝ) • wHat + wTilde + r t) (mcDiff X y n k) := by
            congr 1; rw [hr_eq t]; abel
      _ = Real.log (t : ℝ) * inner ℝ wHat (mcDiff X y n k) + inner ℝ wTilde (mcDiff X y n k) + inner ℝ (r t) (mcDiff X y n k) := by
            simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      _ = Real.log (t : ℝ) * inner ℝ (mcDiff X y n k) wHat + inner ℝ wTilde (mcDiff X y n k) + inner ℝ (mcDiff X y n k) (r t) := by
            rw [real_inner_comm wHat (mcDiff X y n k), real_inner_comm (r t) (mcDiff X y n k)]
  have hSns_exp : ∀ k ∈ Sns, Real.exp (-uFn n k t) ≤ aFn n k * (t : ℝ) ^ (-θ) * Real.exp (-zFn n k t) := by
    intro k hk
    have hθk : θ ≤ inner ℝ (mcDiff X y n k) wHat := hθle n k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    rw [hu_decomp k, show -(Real.log (t : ℝ) * inner ℝ (mcDiff X y n k) wHat + inner ℝ wTilde (mcDiff X y n k) + zFn n k t) =
        Real.log (t : ℝ) * (-inner ℝ (mcDiff X y n k) wHat) + (-inner ℝ wTilde (mcDiff X y n k)) + (-zFn n k t) by ring,
      Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos htp, ← ha_eq_d k]
    have hpow : (t : ℝ) ^ (-inner ℝ (mcDiff X y n k) wHat) ≤ (t : ℝ) ^ (-θ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hθk])
    have hm1 := mul_le_mul_of_nonneg_right hpow (ha_nn k)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (le_of_lt (Real.exp_pos (-zFn n k t)))
    calc (t : ℝ) ^ (-inner ℝ (mcDiff X y n k) wHat) * aFn n k * Real.exp (-zFn n k t)
        ≤ (t : ℝ) ^ (-θ) * aFn n k * Real.exp (-zFn n k t) := hm2
      _ = aFn n k * (t : ℝ) ^ (-θ) * Real.exp (-zFn n k t) := by ring
  have hSn_exp : ∀ k ∈ Sn, Real.exp (-uFn n k t) = (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) := by
    intro k hk
    have hmk : inner ℝ (mcDiff X y n k) wHat = 1 := by
      rw [real_inner_comm]; exact hmargin_S n k (Finset.mem_filter.mp hk).2
    rw [hu_decomp k, hmk, mul_one,
      show -(Real.log (t : ℝ) + inner ℝ wTilde (mcDiff X y n k) + zFn n k t) =
        -Real.log (t : ℝ) + (-inner ℝ wTilde (mcDiff X y n k)) + (-zFn n k t) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log htp, ← ha_eq_d k]
  let T1 : ℝ := ∑ k ∈ Sn, (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)
  let T2 : ℝ := (sFn n t / (1 + sFn n t)) * ∑ k ∈ Sn, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)
  let T3 : ℝ := ∑ k ∈ Sns, (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t
  have hLHS_eq :
      (∑ k ∈ Sn, ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) + T3 =
      (3 / 4 : ℝ) * T1 + (1 / 4 : ℝ) * T1 + T2 + T3 := by
    have : ∑ k ∈ Sn, ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t = T1 + T2 := by
      simp only [T1, T2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      field_simp [ne_of_gt h1s_pos]; ring
    rw [this]; ring
  let Sn_neg := Sn.filter (fun k => zFn n k t < -1)
  let Sn_mid := Sn.filter (fun k => -1 ≤ zFn n k t ∧ zFn n k t < 0)
  let Sns_neg := Sns.filter (fun k => zFn n k t < -1)
  have hT1_le : (1 / 4 : ℝ) * T1 ≤ -(1 / 8 : ℝ) * ∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) := by
    have hT1_drop : (1 / 4 : ℝ) * T1 ≤ ∑ k ∈ Sn_neg, (1 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) := by
      rw [show (1 / 4 : ℝ) * T1 = ∑ k ∈ Sn, (1 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) by simp only [T1, Finset.mul_sum]]
      rw [← Finset.sum_filter_add_sum_filter_not Sn (fun k => zFn n k t < -1)]
      have hnp : ∑ k ∈ Sn.filter (fun k => ¬ zFn n k t < -1),
          (1 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) ≤ 0 := by
        apply Finset.sum_nonpos; intro k _
        have h1 : (Real.exp (-zFn n k t) - 1) * zFn n k t ≤ 0 := by
          by_cases hz : 0 ≤ zFn n k t
          · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith only [hz]))) hz
          · push Not at hz
            exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_exp (by linarith only [hz]))) (le_of_lt hz)
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos (hta_nn k) h1)
      linarith only [hnp]
    refine le_trans hT1_drop ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k hk
    have hzk : zFn n k t < -1 := (Finset.mem_filter.mp hk).2
    have he2 : (2 : ℝ) ≤ Real.exp (-zFn n k t) := by linarith only [Real.add_one_le_exp (-zFn n k t), hzk]
    have hcoef : (1 / 4 : ℝ) * ((Real.exp (-zFn n k t) - 1) * zFn n k t) ≤ -(1 / 8 : ℝ) * (Real.exp (-zFn n k t) * (-zFn n k t)) := by
      have hpos_nz : 0 ≤ -zFn n k t := by linarith only [hzk]
      have hhalf : (1 / 2 : ℝ) * Real.exp (-zFn n k t) ≤ Real.exp (-zFn n k t) - 1 := by linarith only [he2]
      have hm := mul_le_mul_of_nonneg_right hhalf hpos_nz
      linarith only [hm]
    have hm := mul_le_mul_of_nonneg_left hcoef (hta_nn k)
    linarith only [hm]
  have hT2_le : T2 ≤ (1 / 16 : ℝ) * (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)) +
      sFn n t * (3 * An n * (t : ℝ)⁻¹) := by
    have hfrac_le : sFn n t / (1 + sFn n t) ≤ sFn n t := div_le_self hsn_nn (by linarith only [hsn_nn])
    have hfrac_16 : sFn n t / (1 + sFn n t) ≤ 1 / 16 := le_trans hfrac_le hsn_le
    have hsum_le : ∑ k ∈ Sn, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) ≤
        (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)) +
        (∑ k ∈ Sn_mid, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)) := by
      have hdrop : ∑ k ∈ Sn, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) ≤
          ∑ k ∈ Sn.filter (fun k => zFn n k t < 0), (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) := by
        rw [← Finset.sum_filter_add_sum_filter_not Sn (fun k => zFn n k t < 0)]
        have hnp : ∑ k ∈ Sn.filter (fun k => ¬ zFn n k t < 0), (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) ≤ 0 :=
          Finset.sum_nonpos (fun k hk => mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hta_nn k) (le_of_lt (Real.exp_pos _)))
            (by linarith only [(Finset.mem_filter.mp hk).2]))
        linarith only [hnp]
      have hu : Sn.filter (fun k => zFn n k t < 0) = Sn_neg ∪ Sn_mid := by
        ext k; simp only [Sn_neg, Sn_mid, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hk, hlt⟩; by_cases h : zFn n k t < -1; exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, by linarith only [h], hlt⟩
        · rintro (⟨hk, h⟩ | ⟨hk, _, h⟩); exact ⟨hk, by linarith only [h]⟩; exact ⟨hk, h⟩
      have hdisj : Disjoint Sn_neg Sn_mid := Finset.disjoint_left.mpr (fun k h1 h2 => by linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1])
      rw [hu, Finset.sum_union hdisj] at hdrop; exact hdrop
    have hmid_le : ∑ k ∈ Sn_mid, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) ≤ 3 * An n * (t : ℝ)⁻¹ := by
      calc ∑ k ∈ Sn_mid, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)
          ≤ ∑ k ∈ Sn_mid, (t : ℝ)⁻¹ * aFn n k * 3 * 1 := by
            apply Finset.sum_le_sum; intro k hk
            have hk' := (Finset.mem_filter.mp hk).2
            have he3 : Real.exp (-zFn n k t) ≤ 3 :=
              le_trans (Real.exp_le_exp.mpr (by linarith only [hk'.1] : -zFn n k t ≤ 1)) (by linarith only [Real.exp_one_lt_d9])
            have hprod := mul_le_mul he3 (by linarith only [hk'.1] : -zFn n k t ≤ 1) (by linarith only [hk'.2]) (by norm_num)
            have hm := mul_le_mul_of_nonneg_left hprod (hta_nn k)
            linarith only [hm]
        _ ≤ ∑ k ∈ Sn, (t : ℝ)⁻¹ * aFn n k * 3 * 1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => mul_nonneg (mul_nonneg (hta_nn k) (by norm_num)) zero_le_one)
        _ = 3 * An n * (t : ℝ)⁻¹ := by
            rw [hAn_eq, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
    have hfrac_nn : 0 ≤ sFn n t / (1 + sFn n t) := div_nonneg hsn_nn (le_of_lt h1s_pos)
    have hnn_neg : 0 ≤ ∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (mul_nonneg (hta_nn k) (le_of_lt (Real.exp_pos _))) (by linarith only [(Finset.mem_filter.mp hk).2]))
    have hnn_mid : 0 ≤ ∑ k ∈ Sn_mid, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (mul_nonneg (hta_nn k) (le_of_lt (Real.exp_pos _))) (by linarith only [(Finset.mem_filter.mp hk).2.2]))
    calc T2 ≤ (sFn n t / (1 + sFn n t)) * ((∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)) +
            (∑ k ∈ Sn_mid, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t))) :=
          mul_le_mul_of_nonneg_left hsum_le hfrac_nn
      _ ≤ (1 / 16 : ℝ) * (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)) +
            sFn n t * (3 * An n * (t : ℝ)⁻¹) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hfrac_16 hnn_neg) (mul_le_mul hfrac_le hmid_le hnn_mid hsn_nn)
  have hs_split : sFn n t ≤
      (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t)) + 3 * An n * (t : ℝ)⁻¹ +
      (∑ k ∈ Sns_neg, Real.exp (-uFn n k t)) + 3 * Bn n * (t : ℝ) ^ (-θ) := by
    have hU : Finset.univ.erase (y n) = Sn ∪ Sns := by
      ext k; simp only [Sn, Sns, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      constructor
      · intro hne; by_cases hm : n ∈ mcSupport X y wHat k; exact Or.inl hm; exact Or.inr ⟨hne, hm⟩
      · rintro (hm | ⟨hne, _⟩); exact hne_of_mem_S n k hm; exact hne
    have hdisj : Disjoint Sn Sns := Finset.disjoint_left.mpr (fun k h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2)
    rw [hs_eq_d, hU, Finset.sum_union hdisj]
    have hS1 : ∑ k ∈ Sn, Real.exp (-uFn n k t) ≤
        (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t)) + 3 * An n * (t : ℝ)⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not Sn (fun k => zFn n k t < -1)]
      apply add_le_add
      · exact le_of_eq (Finset.sum_congr rfl (fun k hk => hSn_exp k (Finset.mem_filter.mp hk).1))
      · calc ∑ k ∈ Sn.filter (fun k => ¬ zFn n k t < -1), Real.exp (-uFn n k t)
            ≤ ∑ k ∈ Sn.filter (fun k => ¬ zFn n k t < -1), (t : ℝ)⁻¹ * aFn n k * 3 := by
              apply Finset.sum_le_sum; intro k hk
              rw [hSn_exp k (Finset.mem_filter.mp hk).1]
              have he3 : Real.exp (-zFn n k t) ≤ 3 :=
                le_trans (Real.exp_le_exp.mpr (by linarith only [(Finset.mem_filter.mp hk).2] : -zFn n k t ≤ 1)) (by linarith only [Real.exp_one_lt_d9])
              exact mul_le_mul_of_nonneg_left he3 (hta_nn k)
          _ ≤ ∑ k ∈ Sn, (t : ℝ)⁻¹ * aFn n k * 3 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => mul_nonneg (hta_nn k) (by norm_num))
          _ = 3 * An n * (t : ℝ)⁻¹ := by
              rw [hAn_eq, Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro k _; ring
    have hS2 : ∑ k ∈ Sns, Real.exp (-uFn n k t) ≤
        (∑ k ∈ Sns_neg, Real.exp (-uFn n k t)) + 3 * Bn n * (t : ℝ) ^ (-θ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Sns (fun k => zFn n k t < -1)]
      apply add_le_add le_rfl
      calc ∑ k ∈ Sns.filter (fun k => ¬ zFn n k t < -1), Real.exp (-uFn n k t)
          ≤ ∑ k ∈ Sns.filter (fun k => ¬ zFn n k t < -1), aFn n k * (t : ℝ) ^ (-θ) * 3 := by
            apply Finset.sum_le_sum; intro k hk
            have h1 := hSns_exp k (Finset.mem_filter.mp hk).1
            have he3 : Real.exp (-zFn n k t) ≤ 3 :=
              le_trans (Real.exp_le_exp.mpr (by linarith only [(Finset.mem_filter.mp hk).2] : -zFn n k t ≤ 1)) (by linarith only [Real.exp_one_lt_d9])
            exact le_trans h1 (mul_le_mul_of_nonneg_left he3 (mul_nonneg (ha_nn k) hθp_nn))
        _ ≤ ∑ k ∈ Sns, aFn n k * (t : ℝ) ^ (-θ) * 3 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => mul_nonneg (mul_nonneg (ha_nn k) hθp_nn) (by norm_num))
        _ = 3 * Bn n * (t : ℝ) ^ (-θ) := by
            rw [hBn_eq, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
    linarith only [hS1, hS2]
  have hT3_le : T3 ≤ -(1 / 2 : ℝ) * (∑ k ∈ Sns_neg, Real.exp (-uFn n k t)) + Bn n * (t : ℝ) ^ (-θ) := by
    simp only [T3]
    rw [← Finset.sum_filter_add_sum_filter_not Sns (fun k => zFn n k t < -1)]
    apply add_le_add
    · rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k hk
      have hzk : zFn n k t < -1 := (Finset.mem_filter.mp hk).2
      have hd_ge : (1 / 2 : ℝ) ≤ (1 + sFn n t)⁻¹ := by rw [le_inv_comm₀ (by norm_num) h1s_pos]; linarith only [hsn_le]
      rw [div_eq_mul_inv]
      have h1 : (1 / 2 : ℝ) * 1 ≤ (1 + sFn n t)⁻¹ * (-zFn n k t) :=
        mul_le_mul hd_ge (by linarith only [hzk]) zero_le_one (inv_nonneg.mpr (le_of_lt h1s_pos))
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-uFn n k t)))
      linarith only [hm]
    · calc ∑ k ∈ Sns.filter (fun k => ¬ zFn n k t < -1), Real.exp (-uFn n k t) / (1 + sFn n t) * zFn n k t
          ≤ ∑ k ∈ Sns.filter (fun k => ¬ zFn n k t < -1), aFn n k * (t : ℝ) ^ (-θ) := by
            apply Finset.sum_le_sum; intro k hk
            by_cases hz : 0 ≤ zFn n k t
            · have hd_le : (1 + sFn n t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hsn_nn])
              have h1 := hSns_exp k (Finset.mem_filter.mp hk).1
              have hez : Real.exp (-zFn n k t) * zFn n k t ≤ 1 := exp_neg_mul_le_one _
              rw [div_eq_mul_inv]
              calc Real.exp (-uFn n k t) * (1 + sFn n t)⁻¹ * zFn n k t
                  ≤ Real.exp (-uFn n k t) * 1 * zFn n k t :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (le_of_lt (Real.exp_pos _))) hz
                _ = Real.exp (-uFn n k t) * zFn n k t := by ring
                _ ≤ (aFn n k * (t : ℝ) ^ (-θ) * Real.exp (-zFn n k t)) * zFn n k t :=
                    mul_le_mul_of_nonneg_right h1 hz
                _ = aFn n k * (t : ℝ) ^ (-θ) * (Real.exp (-zFn n k t) * zFn n k t) := by ring
                _ ≤ aFn n k * (t : ℝ) ^ (-θ) * 1 :=
                    mul_le_mul_of_nonneg_left hez (mul_nonneg (ha_nn k) hθp_nn)
                _ = aFn n k * (t : ℝ) ^ (-θ) := mul_one _
            · push Not at hz
              exact le_trans (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt h1s_pos)) (le_of_lt hz)) (mul_nonneg (ha_nn k) hθp_nn)
        _ ≤ Bn n * (t : ℝ) ^ (-θ) := by
            calc ∑ k ∈ Sns.filter (fun k => ¬ zFn n k t < -1), aFn n k * (t : ℝ) ^ (-θ)
                ≤ ∑ k ∈ Sns, aFn n k * (t : ℝ) ^ (-θ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => mul_nonneg (ha_nn k) hθp_nn)
              _ = Bn n * (t : ℝ) ^ (-θ) := by rw [hBn_eq, Finset.sum_mul]
  have hsn_mul : sFn n t * (3 * An n * (t : ℝ)⁻¹) ≤
      (1 / 16 : ℝ) * (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t)) +
      (1 / 16 : ℝ) * (∑ k ∈ Sns_neg, Real.exp (-uFn n k t)) +
      (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ) := by
    have hAn_nn : 0 ≤ An n := by rw [hAn_eq]; exact Finset.sum_nonneg (fun k _ => ha_nn k)
    have hBn_nn : 0 ≤ Bn n := by rw [hBn_eq]; exact Finset.sum_nonneg (fun k _ => ha_nn k)
    have hSn_abs : (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t)) * (3 * An n * (t : ℝ)⁻¹) ≤
        (1 / 16 : ℝ) * ∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) := by
      calc (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t)) * (3 * An n * (t : ℝ)⁻¹)
          ≤ (∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t)) * (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left h3A_le (Finset.sum_nonneg (fun k _ => mul_nonneg (hta_nn k) (le_of_lt (Real.exp_pos _))))
        _ = (1 / 16 : ℝ) * ∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) := mul_comm _ _
        _ ≤ (1 / 16 : ℝ) * ∑ k ∈ Sn_neg, (t : ℝ)⁻¹ * aFn n k * Real.exp (-zFn n k t) * (-zFn n k t) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro k hk
            have hzk : zFn n k t < -1 := (Finset.mem_filter.mp hk).2
            have hm := mul_le_mul_of_nonneg_left (by linarith only [hzk] : (1 : ℝ) ≤ -zFn n k t)
              (mul_nonneg (hta_nn k) (le_of_lt (Real.exp_pos (-zFn n k t))))
            linarith only [hm]
    have hSns_abs : (∑ k ∈ Sns_neg, Real.exp (-uFn n k t)) * (3 * An n * (t : ℝ)⁻¹) ≤
        (1 / 16 : ℝ) * ∑ k ∈ Sns_neg, Real.exp (-uFn n k t) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3A_le (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
    have hpow2 : (t : ℝ)⁻¹ * (t : ℝ)⁻¹ = (t : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, ← inv_pow]; ring
    have hpow_θ : (t : ℝ) ^ (-θ) * (t : ℝ)⁻¹ ≤ (t : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add htp]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hθ])
    have hcross1 : (3 * An n * (t : ℝ)⁻¹) * (3 * An n * (t : ℝ)⁻¹) ≤ 9 * Amax ^ 2 * (t : ℝ) ^ (-2 : ℝ) := by
      have : (3 * An n * (t : ℝ)⁻¹) * (3 * An n * (t : ℝ)⁻¹) = 9 * An n ^ 2 * (t : ℝ) ^ (-2 : ℝ) := by rw [← hpow2]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAn_nn hAn_le 2) (by norm_num)) h2p_nn
    have hcross2 : (3 * Bn n * (t : ℝ) ^ (-θ)) * (3 * An n * (t : ℝ)⁻¹) ≤ 9 * Amax * Bmax * (t : ℝ) ^ (-2 : ℝ) := by
      have : (3 * Bn n * (t : ℝ) ^ (-θ)) * (3 * An n * (t : ℝ)⁻¹) = 9 * An n * Bn n * ((t : ℝ) ^ (-θ) * (t : ℝ)⁻¹) := by ring
      rw [this]
      have h1 : 9 * An n * Bn n ≤ 9 * Amax * Bmax := by
        have := mul_le_mul hAn_le hBn_le hBn_nn hAmax_nn
        linarith only [this]
      exact mul_le_mul h1 hpow_θ (mul_nonneg hθp_nn hti_nn) (mul_nonneg (mul_nonneg (by norm_num) hAmax_nn) hBmax_nn)
    have h3A_nn : 0 ≤ 3 * An n * (t : ℝ)⁻¹ := mul_nonneg (mul_nonneg (by norm_num) hAn_nn) hti_nn
    have hm := mul_le_mul_of_nonneg_right hs_split h3A_nn
    linarith only [hm, hSn_abs, hSns_abs, hcross1, hcross2]
  have hSns_nn : 0 ≤ ∑ k ∈ Sns_neg, Real.exp (-uFn n k t) := Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
  have hBn_mul := mul_le_mul_of_nonneg_right hBn_le hθp_nn
  rw [hLHS_eq]
  linarith only [hT1_le, hT2_le, hT3_le, hsn_mul, hSns_nn, hBn_mul]

private lemma mc_wr_small {K d : ℕ} (w g : ℕ → MCEuc K d) (w0 wHat wTilde : MCEuc K d) (η : ℝ)
    (hηp : 0 < η) (hw0 : w 0 = w0) (hw_rec : ∀ k : ℕ, w (k + 1) = w k - η • g k)
    (hgsumm : Summable (fun u : ℕ => ‖g u‖ ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      |inner ℝ wHat (w t - Real.log (t : ℝ) • wHat - wTilde)| ≤ ε * (t : ℝ) := by
  let r : ℕ → MCEuc K d := fun t => w t - Real.log (t : ℝ) • wHat - wTilde
  intro ε hε
  have htail_zero : Tendsto (fun m : ℕ => ∑' k : ℕ, ‖g (k + m)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun u => ‖g u‖ ^ 2)
  obtain ⟨m0, hm0⟩ := (Metric.tendsto_atTop.mp htail_zero) ((ε / (2 * (η * ‖wHat‖ + 1))) ^ 2) (by positivity)
  have htail_le : ∑' k : ℕ, ‖g (k + m0)‖ ^ 2 ≤ (ε / (2 * (η * ‖wHat‖ + 1))) ^ 2 := by
    have h1 := hm0 m0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => sq_nonneg _))] at h1; exact le_of_lt h1
  set B := ‖wHat‖ * (‖w0 - wTilde‖ + η * ∑ u ∈ Finset.range m0, ‖g u‖)
  obtain ⟨T1, hT1⟩ := exists_nat_ge (max 2 (4 * (B + ‖wHat‖ ^ 2) / ε))
  obtain ⟨C, _, hC⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨T3, hT3⟩ := exists_nat_ge (max 1 ((4 * ‖wHat‖ ^ 2 * C / ε) ^ 2))
  have hw_sum_all : ∀ k : ℕ, w k = w0 - η • ∑ u ∈ Finset.range k, g u := by
    intro k; induction k with
    | zero => simp [hw0]
    | succ k ih =>
      calc w (k + 1) = w k - η • g k := hw_rec k
        _ = (w0 - η • ∑ u ∈ Finset.range k, g u) - η • g k := by rw [ih]
        _ = w0 - (η • ∑ u ∈ Finset.range k, g u + η • g k) := by abel
        _ = w0 - η • ∑ u ∈ Finset.range (k + 1), g u := by rw [Finset.sum_range_succ, smul_add]
  refine ⟨max (max T1 T3) (max m0 2), fun t ht => ?_⟩
  have ht1_ge : (T1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left T1 T3) (le_max_left _ _)) ht
  have ht3_ge : (T3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right T1 T3) (le_max_left _ _)) ht
  have hm0_le : m0 ≤ t := le_trans (le_trans (le_max_left m0 2) (le_max_right _ _)) ht
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right m0 2) (le_max_right _ _)) ht
  have htp : (0 : ℝ) < (t : ℝ) := by linarith only [ht2]
  have hw_sum := hw_sum_all t
  have hsplit_g : ∑ u ∈ Finset.range t, ‖g u‖ =
      (∑ u ∈ Finset.range m0, ‖g u‖) + ∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖ := by
    have h1 := Finset.sum_range_add (fun u => ‖g u‖) m0 (t - m0)
    rw [Nat.add_sub_cancel' hm0_le] at h1; rw [h1]; congr 1
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => ‖g x‖) (Nat.add_comm m0 k))
  have hcs : ∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖ ≤ (ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (t - m0)) (fun _ => (1 : ℝ)) (fun k => ‖g (k + m0)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    have hsh : Summable (fun k : ℕ => ‖g (k + m0)‖ ^ 2) :=
      hgsumm.comp_injective (fun a b (h : a + m0 = b + m0) => by omega)
    have h2 := le_trans (hsh.sum_le_tsum (Finset.range (t - m0)) (fun _ _ => sq_nonneg _)) htail_le
    have h3 : Real.sqrt (∑ k ∈ Finset.range (t - m0), ‖g (k + m0)‖ ^ 2) ≤ ε / (2 * (η * ‖wHat‖ + 1)) :=
      le_trans (Real.sqrt_le_sqrt h2) (le_of_eq (Real.sqrt_sq (by positivity)))
    have h4 : Real.sqrt ((t - m0 : ℕ) : ℝ) ≤ (t : ℝ) := by
      have : ((t - m0 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t m0
      exact le_trans (Real.sqrt_le_sqrt (by nlinarith)) (le_of_eq (Real.sqrt_sq (le_of_lt htp)))
    exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity))
  have hnorm_r : ‖r t‖ ≤ ‖w0 - wTilde‖ + Real.log (t : ℝ) * ‖wHat‖ + η * ((∑ u ∈ Finset.range m0, ‖g u‖) + (ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ)) := by
    rw [show r t = (w0 - wTilde) - Real.log (t : ℝ) • wHat - η • ∑ u ∈ Finset.range t, g u by simp only [r, hw_sum]; abel]
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith only [ht2])
    calc ‖(w0 - wTilde) - Real.log (t : ℝ) • wHat - η • ∑ u ∈ Finset.range t, g u‖
        ≤ ‖(w0 - wTilde) - Real.log (t : ℝ) • wHat‖ + ‖η • ∑ u ∈ Finset.range t, g u‖ := norm_sub_le _ _
      _ ≤ (‖w0 - wTilde‖ + Real.log (t : ℝ) * ‖wHat‖) + η * ∑ u ∈ Finset.range t, ‖g u‖ := by
          apply add_le_add
          · exact le_trans (norm_sub_le _ _) (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlog_nn])
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηp]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt hηp)
      _ ≤ ‖w0 - wTilde‖ + Real.log (t : ℝ) * ‖wHat‖ + η * ((∑ u ∈ Finset.range m0, ‖g u‖) + (ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ)) := by
          rw [hsplit_g]; gcongr
  have hB_le : B ≤ (ε / 4) * (t : ℝ) := by
    have := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) (le_trans hT1 ht1_ge)); nlinarith [sq_nonneg ‖wHat‖]
  have hlog_le : ‖wHat‖ ^ 2 * Real.log (t : ℝ) ≤ (ε / 4) * (t : ℝ) := by
    have hl : Real.log (t : ℝ) ≤ C * (t : ℝ) ^ (1 / 2 : ℝ) := by simpa using hC (t : ℝ) (by linarith only [ht2])
    have hsq : 4 * ‖wHat‖ ^ 2 * C / ε ≤ (t : ℝ) ^ (1 / 2 : ℝ) := by
      have := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) (le_trans hT3 ht3_ge))
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at this
    have hstep : ‖wHat‖ ^ 2 * C ≤ (ε / 4) * (t : ℝ) ^ (1 / 2 : ℝ) := by linarith [(div_le_iff₀ hε).mp hsq]
    calc ‖wHat‖ ^ 2 * Real.log (t : ℝ) ≤ (‖wHat‖ ^ 2 * C) * (t : ℝ) ^ (1 / 2 : ℝ) := by nlinarith [sq_nonneg ‖wHat‖]
      _ ≤ ((ε / 4) * (t : ℝ) ^ (1 / 2 : ℝ)) * (t : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (ε / 4) * (t : ℝ) := by rw [mul_assoc, ← Real.rpow_add htp]; norm_num
  have hcs_le : ‖wHat‖ * η * ((ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ)) ≤ (ε / 2) * (t : ℝ) := by
    have hrat : ‖wHat‖ * η / (η * ‖wHat‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [])
    calc ‖wHat‖ * η * ((ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ))
        = (‖wHat‖ * η / (η * ‖wHat‖ + 1)) * ((ε / 2) * (t : ℝ)) := by field_simp [show η * ‖wHat‖ + 1 ≠ 0 by positivity]
      _ ≤ 1 * ((ε / 2) * (t : ℝ)) := mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (ε / 2) * (t : ℝ) := one_mul _
  calc |inner ℝ wHat (r t)| ≤ ‖wHat‖ * ‖r t‖ := abs_real_inner_le_norm _ _
    _ ≤ B + ‖wHat‖ ^ 2 * Real.log (t : ℝ) + ‖wHat‖ * η * ((ε / (2 * (η * ‖wHat‖ + 1))) * (t : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hnorm_r (norm_nonneg wHat); simp only [B]; linarith
    _ ≤ ε * (t : ℝ) := by linarith only [hB_le, hlog_le, hcs_le]

private lemma mc_proj_equiv {N K d : ℕ}
    (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat : MCEuc K d)
    (Sset : Finset (Fin N × Fin K)) (V1 : Submodule ℝ (MCEuc K d))
    (hSset_eq : Sset = Finset.univ.filter (fun p => p.1 ∈ mcSupport X y wHat p.2))
    (hV1_def : V1 = Submodule.span ℝ {v : MCEuc K d | ∃ k : Fin K, ∃ n ∈ mcSupport X y wHat k, v = mcDiff X y n k}) :
    ∃ cV : ℝ, 0 < cV ∧ ∀ v : MCEuc K d,
      cV * ‖(V1.orthogonalProjectionOnto v : MCEuc K d)‖ ≤ ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) v| := by
  have hV1_eq : V1 = Submodule.span ℝ ((fun p : Fin N × Fin K => mcDiff X y p.1 p.2) '' (Sset : Set (Fin N × Fin K))) := by
    rw [hV1_def, hSset_eq]; congr 1; ext v
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨k, n, h, rfl⟩; exact ⟨n, k, h, rfl⟩
    · rintro ⟨n, k, h, rfl⟩; exact ⟨k, n, h, rfl⟩
  by_cases hV0 : V1 = ⊥
  · exact ⟨1, one_pos, fun v => by
      have : (V1.orthogonalProjectionOnto v : MCEuc K d) = 0 := (Submodule.mem_bot ℝ).mp (by rw [← hV0]; exact (V1.orthogonalProjectionOnto v).2)
      simp only [this, norm_zero, mul_zero]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)⟩
  let U : Set (MCEuc K d) := {u | u ∈ V1 ∧ ‖u‖ = 1}
  have hUne : U.Nonempty := by
    obtain ⟨u, huV, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    exact ⟨(‖u‖)⁻¹ • u, V1.smul_mem _ huV, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu0)), inv_mul_cancel₀ (ne_of_gt (norm_pos_iff.mpr hu0))]⟩
  have hUcomp : IsCompact U := IsCompact.of_isClosed_subset (isCompact_sphere 0 1)
    ((Submodule.isClosed_of_finiteDimensional V1).inter (isClosed_eq (continuous_norm : Continuous (fun u : MCEuc K d => ‖u‖)) continuous_const))
    (fun u hu => by simpa [Metric.mem_sphere] using hu.2)
  have hcont : Continuous (fun u : MCEuc K d => ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) u|) :=
    continuous_sum_finset Sset (fun p _ => continuous_abs.comp (innerSL ℝ (mcDiff X y p.1 p.2)).continuous)
  obtain ⟨umin, humU, hmin⟩ := hUcomp.exists_isMinOn hUne hcont.continuousOn
  have hc_pos : 0 < ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) umin| := by
    by_contra hnp; push Not at hnp
    have hz : ∀ p ∈ Sset, inner ℝ (mcDiff X y p.1 p.2) umin = 0 := fun p hp =>
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp (le_antisymm hnp (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) p hp)
    have horth : umin ∈ V1ᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv; rw [hV1_eq] at hv
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [inner_add_left, ha, hb]) (fun r a _ ha => by simp [inner_smul_left, ha]) hv
      rintro _ ⟨p, hp, rfl⟩; exact hz p hp
    have := norm_eq_zero.mpr (inner_self_eq_zero.mp ((Submodule.mem_orthogonal V1 umin).mp horth umin humU.1))
    linarith only [humU.2, this]
  refine ⟨∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) umin|, hc_pos, fun v => ?_⟩
  set pv : MCEuc K d := (V1.orthogonalProjectionOnto v : MCEuc K d)
  have hsum_eq : ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) pv| = ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) v| := by
    apply Finset.sum_congr rfl; intro p hp; congr 1
    have hmem : mcDiff X y p.1 p.2 ∈ V1 := by
      rw [hV1_def]; rw [hSset_eq] at hp
      exact Submodule.subset_span ⟨p.2, p.1, (Finset.mem_filter.mp hp).2, rfl⟩
    have hperp : inner ℝ (mcDiff X y p.1 p.2) (v - pv) = 0 :=
      (Submodule.mem_orthogonal V1 _).mp (by simp : v - (V1.orthogonalProjectionOnto v : MCEuc K d) ∈ V1ᗮ) _ hmem
    rw [inner_sub_right] at hperp; linarith only [hperp]
  rw [← hsum_eq]
  by_cases hp0 : pv = 0
  · simp only [hp0, norm_zero, mul_zero]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hnp : 0 < ‖pv‖ := norm_pos_iff.mpr hp0
  have hle := hmin ⟨V1.smul_mem _ (V1.orthogonalProjectionOnto v).2, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ (ne_of_gt hnp)]⟩
  have hsc : ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) ((‖pv‖)⁻¹ • pv)| = (∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) pv|) / ‖pv‖ := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro p _; rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hnp), inv_mul_eq_div]
  change ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) umin| ≤ ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) ((‖pv‖)⁻¹ • pv)| at hle
  rw [hsc, le_div_iff₀ hnp] at hle; exact hle

private lemma mc_corr_part2 {N K d : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat wTilde : MCEuc K d) (η θ Amax Bmax : ℝ) (T1_all : ℕ)
    (r : ℕ → MCEuc K d) (uFn zFn : Fin N → Fin K → ℕ → ℝ) (sFn : Fin N → ℕ → ℝ) (aFn : Fin N → Fin K → ℝ)
    (Sset : Finset (Fin N × Fin K)) (V1 : Submodule ℝ (MCEuc K d))
    (hηp : 0 < η) (hθ : 1 < θ) (hAmax_nn : 0 ≤ Amax) (hBmax_nn : 0 ≤ Bmax)
    (hm : mcIsMaxMargin X y wHat)
    (hSset_eq : Sset = Finset.univ.filter (fun p => p.1 ∈ mcSupport X y wHat p.2))
    (hV1_def : V1 = Submodule.span ℝ {v : MCEuc K d | ∃ k : Fin K, ∃ n ∈ mcSupport X y wHat k, v = mcDiff X y n k})
    (hinner_diff : ∀ u n k, inner ℝ u (mcDiff X y n k) = inner ℝ (mcRow u (y n) - mcRow u k) (X n))
    (ha_eq : ∀ n k, aFn n k = Real.exp (-inner ℝ wTilde (mcDiff X y n k)))
    (hwHat_sum : wHat = η • ∑ p ∈ Sset, Real.exp (-inner ℝ wTilde (mcDiff X y p.1 p.2)) • mcDiff X y p.1 p.2)
    (hwr_small : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → |inner ℝ wHat (r t)| ≤ ε * (t : ℝ))
    (hdecomp : ∀ t : ℕ, 1 ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) =
      inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) +
      ∑ n : Fin N, η * (
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)))
    (hFn_bound : ∀ (n : Fin N) (t : ℕ), T1_all ≤ t →
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
        ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
        (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) ≤
      (3 / 4 : ℝ) * (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
        (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) +
      Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ))
    (hz_eq : ∀ n k t, zFn n k t = inner ℝ (mcDiff X y n k) (r t)) :
    ∀ ε1 : ℝ, 0 < ε1 → ∃ C3 : ℝ, 0 < C3 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
      ε1 < ‖(V1.orthogonalProjectionOnto (r t) : MCEuc K d)‖ →
      inner ℝ (r (t + 1) - r t) (r t) ≤ -C3 * (t : ℝ) ^ (-1 : ℝ) := by
  intro ε1 hε1
  obtain ⟨cV, hcV, hVle⟩ := mc_proj_equiv X y wHat Sset V1 hSset_eq hV1_def
  have hSne : Sset.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : wHat = 0 := by simp [hwHat_sum, hemp]
    let n0 : Fin N := ⟨0, hN⟩
    let k0 : Fin K := if y n0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk0 : k0 ≠ y n0 := by simp only [k0]; split_ifs with h; rw [h]; intro he; have := congrArg Fin.val he; dsimp at this; omega; exact Ne.symm h
    have h1 := hm.1 n0 k0 hk0; rw [← hinner_diff, hz, inner_zero_left] at h1; linarith only [h1]
  have ha_pos : ∀ n k, 0 < aFn n k := fun n k => by rw [ha_eq n k]; exact Real.exp_pos _
  set ε2 := cV * ε1 / (Sset.card : ℝ)
  have hε2 : 0 < ε2 := div_pos (mul_pos hcV hε1) (Nat.cast_pos.mpr hSne.card_pos)
  set amin := Sset.inf' hSne (fun p => aFn p.1 p.2)
  have hamin : 0 < amin := (Finset.lt_inf'_iff hSne).mpr (fun p _ => ha_pos p.1 p.2)
  set c2 := (1 - Real.exp (-ε2)) * ε2
  have hc2 : 0 < c2 := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hε2]))) hε2
  set Kmin := (3 / 4 : ℝ) * η * amin * c2
  have hKmin : 0 < Kmin := mul_pos (mul_pos (mul_pos (by norm_num) hηp) hamin) hc2
  set E1 := (N : ℝ) * η * Bmax
  set E2 := (N : ℝ) * η * (9 * Amax ^ 2 + 9 * Amax * Bmax)
  have hE1_nn : 0 ≤ E1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_of_lt hηp)) hBmax_nn
  have hE2_nn : 0 ≤ E2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_of_lt hηp))
    (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) hAmax_nn) hBmax_nn))
  obtain ⟨Tw, hTw⟩ := hwr_small (Kmin / 4) (by linarith only [hKmin])
  set τ := min θ 2 - 1
  have hτ : 0 < τ := by simp only [τ]; linarith only [lt_min hθ (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨Tt, hTt⟩ := exists_nat_ge (max 2 ((4 * (E1 + E2 + 1) / Kmin) ^ (1 / τ)))
  refine ⟨Kmin / 4, by linarith only [hKmin], max (max T1_all Tw) Tt, fun t ht hPgt => ?_⟩
  have htT : T1_all ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt ht)
  have htW : Tw ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt ht)
  have ht_t : Tt ≤ t := le_trans (le_max_right _ _) (le_of_lt ht)
  have hTt2 : 2 ≤ Tt := by exact_mod_cast le_trans (le_max_left (2 : ℝ) _) hTt
  have ht2_nat : 2 ≤ t := le_trans hTt2 ht_t
  have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hti_nn : 0 ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt htp)
  rw [hdecomp t (by omega), Real.rpow_neg_one]
  have h1 : inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) ≤ (Kmin / 4) * (t : ℝ)⁻¹ :=
    corr_log_term_le htp (by linarith only [hKmin]) (le_trans (le_abs_self _) (hTw t htW))
  have hex_p : ∃ p0 ∈ Sset, ε2 ≤ |zFn p0.1 p0.2 t| := by
    have hsum_ge : (Sset.card : ℝ) * ε2 ≤ ∑ p ∈ Sset, |zFn p.1 p.2 t| := by
      have hcard_eq : (Sset.card : ℝ) * ε2 = cV * ε1 :=
        mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hSne.card_pos))
      rw [hcard_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hPgt) (le_of_lt hcV)) (by
        have hV := hVle (r t)
        have hreq : ∑ p ∈ Sset, |inner ℝ (mcDiff X y p.1 p.2) (r t)| = ∑ p ∈ Sset, |zFn p.1 p.2 t| :=
          Finset.sum_congr rfl (fun p _ => by rw [hz_eq p.1 p.2 t])
        rwa [hreq] at hV)
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hSne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith only [hsum_ge, hlt]
  obtain ⟨p0, hp0, hp0_ge⟩ := hex_p
  have hT1_neg : ∑ n : Fin N, η * ((3 / 4 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
        (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) ≤ -Kmin * (t : ℝ)⁻¹ := by
    have hpair_np : ∀ (n : Fin N) (k : Fin K),
        η * ((3 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t))) ≤ 0 := fun n k => by
      have h1 : (Real.exp (-zFn n k t) - 1) * zFn n k t ≤ 0 := by
        by_cases hz : 0 ≤ zFn n k t
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith only [hz]))) hz
        · push Not at hz
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_exp (by linarith only [hz]))) (le_of_lt hz)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hηp)
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hti_nn (le_of_lt (ha_pos n k))) h1))
    have hp0_neg : (Real.exp (-zFn p0.1 p0.2 t) - 1) * zFn p0.1 p0.2 t ≤ -c2 := by
      by_cases hz : 0 ≤ zFn p0.1 p0.2 t
      · have hge : ε2 ≤ zFn p0.1 p0.2 t := by rwa [abs_of_nonneg hz] at hp0_ge
        have he : Real.exp (-zFn p0.1 p0.2 t) ≤ Real.exp (-ε2) := Real.exp_le_exp.mpr (by linarith only [hge])
        have hsub : 1 - Real.exp (-ε2) ≤ 1 - Real.exp (-zFn p0.1 p0.2 t) := by linarith only [he]
        have hm := mul_le_mul hsub hge (le_of_lt hε2) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hz] : -zFn p0.1 p0.2 t ≤ 0)))
        simp only [c2]; linarith only [hm]
      · push Not at hz
        have hge : ε2 ≤ -zFn p0.1 p0.2 t := by simpa [abs_of_neg hz] using hp0_ge
        have h1 : 1 - Real.exp (-ε2) ≤ Real.exp ε2 - 1 := by
          have hm := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith only [hε2] : -ε2 ≤ 0))
            (sub_nonneg.mpr (Real.one_le_exp (le_of_lt hε2)))
          rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
          linarith only [hm]
        have he : Real.exp ε2 - 1 ≤ Real.exp (-zFn p0.1 p0.2 t) - 1 := by
          linarith only [Real.exp_le_exp.mpr hge]
        have hm := mul_le_mul (le_trans h1 he) hge (le_of_lt hε2) (le_trans (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hε2]))) (le_trans h1 he))
        simp only [c2]; linarith only [hm]
    have hstep1 : ∑ n : Fin N, η * ((3 / 4 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
            (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) ≤
        η * ((3 / 4 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K => p0.1 ∈ mcSupport X y wHat k),
            (t : ℝ)⁻¹ * aFn p0.1 k * ((Real.exp (-zFn p0.1 k t) - 1) * zFn p0.1 k t)) := by
      have hle := Finset.single_le_sum (f := fun n : Fin N => -(η * ((3 / 4 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
            (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t))))
        (fun n _ => by rw [neg_nonneg, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_nonpos (fun k _ => hpair_np n k))
        (Finset.mem_univ p0.1)
      rw [Finset.sum_neg_distrib] at hle
      linarith only [hle]
    have hstep2 : η * ((3 / 4 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K => p0.1 ∈ mcSupport X y wHat k),
            (t : ℝ)⁻¹ * aFn p0.1 k * ((Real.exp (-zFn p0.1 k t) - 1) * zFn p0.1 k t)) ≤
        η * ((3 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn p0.1 p0.2 * ((Real.exp (-zFn p0.1 p0.2 t) - 1) * zFn p0.1 p0.2 t))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hp0_f : p0.1 ∈ mcSupport X y wHat p0.2 := by rw [hSset_eq] at hp0; exact (Finset.mem_filter.mp hp0).2
      have hmem : p0.2 ∈ Finset.univ.filter (fun k : Fin K => p0.1 ∈ mcSupport X y wHat k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0_f⟩
      have hle := Finset.single_le_sum (f := fun k => -(η * ((3 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn p0.1 k * ((Real.exp (-zFn p0.1 k t) - 1) * zFn p0.1 k t)))))
        (fun k _ => neg_nonneg.mpr (hpair_np p0.1 k)) hmem
      rw [Finset.sum_neg_distrib] at hle
      linarith only [hle]
    have hstep3 : η * ((3 / 4 : ℝ) * ((t : ℝ)⁻¹ * aFn p0.1 p0.2 * ((Real.exp (-zFn p0.1 p0.2 t) - 1) * zFn p0.1 p0.2 t))) ≤ -Kmin * (t : ℝ)⁻¹ := by
      have ha : amin ≤ aFn p0.1 p0.2 := Finset.inf'_le _ hp0
      have h1 : amin * c2 ≤ aFn p0.1 p0.2 * -((Real.exp (-zFn p0.1 p0.2 t) - 1) * zFn p0.1 p0.2 t) :=
        mul_le_mul ha (by linarith only [hp0_neg]) (le_of_lt hc2) (le_of_lt (ha_pos p0.1 p0.2))
      have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (le_of_lt hηp)) hti_nn)
      simp only [Kmin]; linarith only [hm]
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  have hsum_err : ∑ n : Fin N, η * (Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ)) ≤
      (E1 + E2 + 1) * (t : ℝ) ^ (-(1 + τ)) := by
    have hp1 : (t : ℝ) ^ (-θ) ≤ (t : ℝ) ^ (-(1 + τ)) := Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [τ]; linarith only [min_le_left θ 2])
    have hp2 : (t : ℝ) ^ (-2 : ℝ) ≤ (t : ℝ) ^ (-(1 + τ)) := Real.rpow_le_rpow_of_exponent_le ht1 (by simp only [τ]; linarith only [min_le_right θ 2])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul1 := mul_le_mul_of_nonneg_left hp1 hE1_nn
    have hmul2 := mul_le_mul_of_nonneg_left hp2 hE2_nn
    have h1_nn : 0 ≤ (t : ℝ) ^ (-(1 + τ)) := Real.rpow_nonneg (le_of_lt htp) _
    have heq : (N : ℝ) * (η * (Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ))) =
        E1 * (t : ℝ) ^ (-θ) + E2 * (t : ℝ) ^ (-2 : ℝ) := by simp only [E1, E2]; ring
    rw [heq]; linarith only [hmul1, hmul2, h1_nn]
  have hτ_le : (E1 + E2 + 1) * (t : ℝ) ^ (-(1 + τ)) ≤ (Kmin / 4) * (t : ℝ)⁻¹ :=
    corr_tau_le (by linarith only [hE1_nn, hE2_nn]) hKmin hτ htp
      (le_trans (le_max_right _ _) (le_trans hTt (by exact_mod_cast ht_t)))
  have hsum_fn : ∑ n : Fin N, η * (
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
        ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
        (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)) ≤
      -Kmin * (t : ℝ)⁻¹ + (E1 + E2 + 1) * (t : ℝ) ^ (-(1 + τ)) := by
    have hs := Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hFn_bound n t htT) (le_of_lt hηp))
    simp only [mul_add, Finset.sum_add_distrib, add_assoc] at hs
    have heq : ∑ n : Fin N, η * (Bmax * (t : ℝ) ^ (-θ)) + ∑ n : Fin N, η * ((9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ)) =
        ∑ n : Fin N, η * (Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _; ring
    have hsum_lhs : ∑ n : Fin N, η * (
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)) =
      (∑ n : Fin N, η * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
      (∑ n : Fin N, η * ∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum_lhs]
    linarith only [hs, heq, hT1_neg, hsum_err]
  have hKp : 0 ≤ Kmin * (t : ℝ)⁻¹ := mul_nonneg (le_of_lt hKmin) hti_nn
  linarith only [h1, hsum_fn, hτ_le, hKp]

private lemma mc_corr_sharp {N K d : ℕ} (hN : 0 < N) (hK : 2 ≤ K) (hd : 0 < d)
    (X : Fin N → Euc d) (y : Fin N → Fin K) (wHat wTilde : MCEuc K d)
    (α : Fin N → Fin K → ℝ) (θ : ℝ)
    (hsep : mcIsLinSep X y)
    (hm : mcIsMaxMargin X y wHat)
    (hkkt : mcIsKKT X y wHat α)
    (hθ : 1 < θ) (hθle : ∀ n : Fin N, ∀ k : Fin K, k ≠ y n → n ∉ mcSupport X y wHat k →
      θ ≤ inner ℝ (mcDiff X y n k) wHat) :
    let η0 := 2 / (4 * ∑ n : Fin N, ‖X n‖ ^ 2)
    0 < η0 ∧
    ∀ (η : ℝ), 0 < η → η < η0 →
      (∀ k : Fin K, ∀ n ∈ mcSupport X y wHat k,
        η * Real.exp (-inner ℝ (X n) (mcRow wTilde (y n) - mcRow wTilde k)) = α n k) →
      ∀ (w0 : MCEuc K d),
        let r := fun t : ℕ => mcGD X y η w0 t - Real.log (t : ℝ) • wHat - wTilde
        let V1 := Submodule.span ℝ {v : MCEuc K d | ∃ k : Fin K, ∃ n ∈ mcSupport X y wHat k, v = mcDiff X y n k}
        (∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∃ t1 : ℕ, ∀ t : ℕ, t1 < t →
          inner ℝ (r (t + 1) - r t) (r t) ≤ C1 * (t : ℝ) ^ (-θ) + C2 * (t : ℝ) ^ (-2 : ℝ)) ∧
        (∀ ε1 : ℝ, 0 < ε1 → ∃ C3 : ℝ, 0 < C3 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
          ε1 < ‖(V1.orthogonalProjectionOnto (r t) : MCEuc K d)‖ →
          inner ℝ (r (t + 1) - r t) (r t) ≤ -C3 * (t : ℝ) ^ (-1 : ℝ)) := by
  intro η0
  obtain ⟨hβ, _, _⟩ := mc_betaSmooth hN hK X y hsep
  have hη0_pos : 0 < η0 := div_pos (by norm_num) hβ
  refine ⟨hη0_pos, fun η hηp hηlt hwt w0 => ?_⟩
  set w := mcGD X y η w0
  set r := fun t : ℕ => w t - Real.log (t : ℝ) • wHat - wTilde
  let Sset : Finset (Fin N × Fin K) := Finset.univ.filter (fun p => p.1 ∈ mcSupport X y wHat p.2)
  let Snset : Finset (Fin N × Fin K) := Finset.univ.filter (fun p => p.2 ≠ y p.1 ∧ p.1 ∉ mcSupport X y wHat p.2)
  let V1 : Submodule ℝ (MCEuc K d) :=
    Submodule.span ℝ {v : MCEuc K d | ∃ k : Fin K, ∃ n ∈ mcSupport X y wHat k, v = mcDiff X y n k}
  have hinner_diff : ∀ (u : MCEuc K d) (n : Fin N) (k : Fin K),
      inner ℝ u (mcDiff X y n k) = inner ℝ (mcRow u (y n) - mcRow u k) (X n) := by
    intro u n k
    have he : ∀ r : Fin K, inner ℝ u (mcEmb r (X n)) = inner ℝ (mcRow u r) (X n) := fun r => by
      simp only [mcEmb, mcRow, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · apply Finset.sum_congr rfl; intro i _; simp [mul_comm]
      · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [hj]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp only [mcDiff, inner_sub_right, inner_sub_left, he]
  have hinner_diff_wt : ∀ (n : Fin N) (k : Fin K),
      inner ℝ wTilde (mcDiff X y n k) = inner ℝ (X n) (mcRow wTilde (y n) - mcRow wTilde k) := by
    intro n k; rw [hinner_diff, real_inner_comm]
  have hne_of_mem_S : ∀ n k, n ∈ mcSupport X y wHat k → k ≠ y n := by
    intro n k hn heq; subst heq
    have := (Finset.mem_filter.mp hn).2; simp at this
  have hmargin_S : ∀ n k, n ∈ mcSupport X y wHat k → inner ℝ wHat (mcDiff X y n k) = 1 := by
    intro n k hn; rw [hinner_diff]; exact (Finset.mem_filter.mp hn).2
  have hwHat_sum : wHat = η • ∑ p ∈ Sset, Real.exp (-inner ℝ wTilde (mcDiff X y p.1 p.2)) • mcDiff X y p.1 p.2 := by
    rw [hkkt.2.2, Finset.smul_sum, ← Fintype.sum_prod_type']
    rw [← Finset.sum_subset (Finset.subset_univ Sset) (fun p _ hp => by
      have h0 := hkkt.2.1 p.1 p.2 (by simpa [Sset] using hp); simp [h0])]
    apply Finset.sum_congr rfl; intro p hp
    have hmem : p.1 ∈ mcSupport X y wHat p.2 := (Finset.mem_filter.mp hp).2
    rw [smul_smul, hinner_diff_wt, hwt p.2 p.1 hmem]
  have hwHat_V1 : wHat ∈ V1 := by
    rw [hwHat_sum]
    apply V1.smul_mem; apply V1.sum_mem; intro p hp
    exact V1.smul_mem _ (Submodule.subset_span ⟨p.2, p.1, (Finset.mem_filter.mp hp).2, rfl⟩)
  have hgsumm : Summable (fun u : ℕ => ‖mcGrad X y (w u)‖ ^ 2) :=
    mc_gd_summable hN hK X y hsep hηp hηlt w0
  -- Show margin u_{n,k}(w t) → ∞ for all n and k ≠ y n (using claim_18's exact step bound)
  -- Since mc_betaSmooth holds with β and 0 < η < 2/β, we get mcLoss → 0 from mcGrad → 0 via same proof as claim_18!
  have hloss_zero : Tendsto (fun t : ℕ => mcLoss X y (w t)) atTop (𝓝 0) :=
    mc_loss_tendsto_zero hN hK X y w hsep hgsumm
  -- Express s_n(w) = ∑_{k ≠ y n} exp(-u_{n,k}(w)), show s_n(w t) → 0
  let uFn : Fin N → Fin K → ℕ → ℝ := fun n k t => inner ℝ (w t) (mcDiff X y n k)
  let sFn : Fin N → ℕ → ℝ := fun n t => ∑ k ∈ Finset.univ.erase (y n), Real.exp (-uFn n k t)
  have hmcProb_eq : ∀ (n : Fin N) (k : Fin K) (t : ℕ),
      mcProb (X n) (w t) k = Real.exp (-uFn n k t) / (1 + sFn n t) := by
    intro n k t
    have hy_pos : 0 < Real.exp (inner ℝ (w t) (mcEmb (y n) (X n))) := Real.exp_pos _
    have hnum : Real.exp (-uFn n k t) = Real.exp (inner ℝ (w t) (mcEmb k (X n))) / Real.exp (inner ℝ (w t) (mcEmb (y n) (X n))) := by
      simp only [uFn, mcDiff, inner_sub_right, neg_sub, Real.exp_sub]
    have hden : 1 + sFn n t = (∑ j : Fin K, Real.exp (inner ℝ (w t) (mcEmb j (X n)))) / Real.exp (inner ℝ (w t) (mcEmb (y n) (X n))) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => Real.exp (inner ℝ (w t) (mcEmb j (X n)))) (Finset.mem_univ (y n)),
        add_div, div_self (ne_of_gt hy_pos), Finset.sum_div]
      congr 1; apply Finset.sum_congr rfl; intro j _
      simp only [uFn, mcDiff, inner_sub_right, neg_sub, Real.exp_sub]
    rw [hnum, hden, div_div_div_cancel_right₀ (ne_of_gt hy_pos)]; rfl
  have hs_zero : ∀ n : Fin N, Tendsto (fun t : ℕ => sFn n t) atTop (𝓝 0) := by
    intro n
    have hterm_le : ∀ t : ℕ, Real.log (1 + sFn n t) ≤ mcLoss X y (w t) := by
      intro t
      have h1 : Real.log (1 + sFn n t) = Real.log (∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X n) - mcEmb (y n) (X n)))) := by
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y n))]
        simp only [sub_self, inner_zero_right, Real.exp_zero]; congr 1
        apply Finset.sum_congr rfl; intro k _
        simp only [uFn, mcDiff, inner_sub_right, neg_sub]
      rw [h1]
      have hlog_nn : ∀ m ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ Real.log (∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X m) - mcEmb (y m) (X m)))) := fun m _ =>
        Real.log_nonneg (by
          calc (1 : ℝ) = Real.exp (inner ℝ (w t) (mcEmb (y m) (X m) - mcEmb (y m) (X m))) := by simp
            _ ≤ ∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X m) - mcEmb (y m) (X m))) :=
                Finset.single_le_sum (f := fun k : Fin K => Real.exp (inner ℝ (w t) (mcEmb k (X m) - mcEmb (y m) (X m))))
                  (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ (y m)))
      exact Finset.single_le_sum (f := fun m : Fin N => Real.log (∑ k : Fin K, Real.exp (inner ℝ (w t) (mcEmb k (X m) - mcEmb (y m) (X m)))))
        hlog_nn (Finset.mem_univ n)
    have hlog0 : Tendsto (fun t : ℕ => Real.log (1 + sFn n t)) atTop (𝓝 0) :=
      squeeze_zero (fun t => Real.log_nonneg (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase (y n)) => le_of_lt (Real.exp_pos (-uFn n k t)))])) hterm_le hloss_zero
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog0
    have heq : (fun t : ℕ => Real.exp (Real.log (1 + sFn n t)) - 1) = sFn n := by
      funext t; rw [Real.exp_log (by linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase (y n)) => le_of_lt (Real.exp_pos (-uFn n k t)))])]; ring
    rw [← heq]; simpa [Real.exp_zero] using hexp.sub_const 1
  -- Key decomposition of ⟨r(t+1) - r(t), r(t)⟩
  let aFn : Fin N → Fin K → ℝ := fun n k => Real.exp (-inner ℝ wTilde (mcDiff X y n k))
  let zFn : Fin N → Fin K → ℕ → ℝ := fun n k t => inner ℝ (mcDiff X y n k) (r t)
  have hdecomp : ∀ t : ℕ, 1 ≤ t →
      inner ℝ (r (t + 1) - r t) (r t) =
      inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) +
      ∑ n : Fin N, η * (
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)) :=
    mc_corr_decomp X y wHat wTilde η w r uFn zFn sFn aFn
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      hwHat_sum hne_of_mem_S hmargin_S hmcProb_eq
  -- Per-sample clean bound keeping (3/4) * T1!
  let An : Fin N → ℝ := fun n => ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k), aFn n k
  let Bn : Fin N → ℝ := fun n => ∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k), aFn n k
  have hTs_ex : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → sFn n t ≤ 1 / 16 := fun n => by
    obtain ⟨Tn, hTn⟩ := (Metric.tendsto_atTop.mp (hs_zero n)) (1 / 16) (by norm_num)
    exact ⟨Tn, fun t ht => by
      have := hTn t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))] at this; linarith⟩
  let TsF : Fin N → ℕ := fun n => Classical.choose (hTs_ex n)
  set Amax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ An
  set Bmax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ Bn
  have hAmax_nn : 0 ≤ Amax := le_trans (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))) (Finset.le_sup' An (Finset.mem_univ ⟨0, hN⟩))
  have hBmax_nn : 0 ≤ Bmax := le_trans (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))) (Finset.le_sup' Bn (Finset.mem_univ ⟨0, hN⟩))
  obtain ⟨Tbase, hTbase⟩ := exists_nat_ge (max 2 (48 * Amax))
  set T1_all := max Tbase (Finset.univ.sup TsF)
  have hFn_bound : ∀ (n : Fin N) (t : ℕ), T1_all ≤ t →
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
        ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
        (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t) ≤
      (3 / 4 : ℝ) * (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
        (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t)) +
      Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ) := fun n t ht => by
    have htB : (Tbase : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) ht
    have ht2r : (2 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left (2 : ℝ) (48 * Amax)) (le_trans hTbase htB)
    have htp : (0 : ℝ) < (t : ℝ) := by linarith only [ht2r]
    have hsn_le : sFn n t ≤ 1 / 16 := Classical.choose_spec (hTs_ex n) t (le_trans (Finset.le_sup (f := TsF) (Finset.mem_univ n)) (le_trans (le_max_right _ _) ht))
    have h3A_le : 3 * An n * (t : ℝ)⁻¹ ≤ 1 / 16 := by
      have hAn : An n ≤ Amax := Finset.le_sup' An (Finset.mem_univ n)
      have htA : 48 * Amax ≤ (t : ℝ) := le_trans (le_max_right (2 : ℝ) (48 * Amax)) (le_trans hTbase htB)
      rw [mul_inv_le_iff₀ htp]; linarith only [hAn, htA]
    exact mc_sample_bound X y wHat wTilde θ w r uFn zFn sFn aFn An Bn Amax Bmax n t
      hθ hθle hne_of_mem_S hmargin_S (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
      rfl rfl (Finset.le_sup' An (Finset.mem_univ n)) (Finset.le_sup' Bn (Finset.mem_univ n))
      hAmax_nn hBmax_nn ht2r hsn_le h3A_le
  have hwr_small : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → |inner ℝ wHat (r t)| ≤ ε * (t : ℝ) :=
    mc_wr_small w (fun u => mcGrad X y (w u)) w0 wHat wTilde η hηp rfl (fun _ => rfl) hgsumm
  have hpart2 : ∀ ε1 : ℝ, 0 < ε1 → ∃ C3 : ℝ, 0 < C3 ∧ ∃ t2 : ℕ, ∀ t : ℕ, t2 < t →
      ε1 < ‖(V1.orthogonalProjectionOnto (r t) : MCEuc K d)‖ →
      inner ℝ (r (t + 1) - r t) (r t) ≤ -C3 * (t : ℝ) ^ (-1 : ℝ) :=
    mc_corr_part2 hN hK X y wHat wTilde η θ Amax Bmax T1_all r uFn zFn sFn aFn Sset V1
      hηp hθ hAmax_nn hBmax_nn hm rfl rfl hinner_diff (fun _ _ => rfl) hwHat_sum hwr_small hdecomp hFn_bound (fun _ _ _ => rfl)
  -- Now Part 1 takes 15 lines using hpart2 1!
  refine ⟨?_, hpart2⟩
  obtain ⟨C3, hC3, t2, hneg2⟩ := hpart2 1 one_pos
  set C1 := (N : ℝ) * η * Bmax + 1
  set C2 := ‖wHat‖ + (N : ℝ) * η * (9 * Amax ^ 2 + 9 * Amax * Bmax) + 1
  refine ⟨C1, C2, by positivity, by positivity, max T1_all t2, fun t ht => ?_⟩
  have htT : T1_all ≤ t := le_trans (le_max_left _ _) (le_of_lt ht)
  have ht_2 : t2 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hTbase2 : 2 ≤ Tbase := by exact_mod_cast le_trans (le_max_left (2 : ℝ) (48 * Amax)) hTbase
  have ht2_nat : 2 ≤ t := le_trans hTbase2 (le_trans (le_max_left _ _) htT)
  have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  by_cases hbig : 1 < ‖(V1.orthogonalProjectionOnto (r t) : MCEuc K d)‖
  · exact le_trans (hneg2 t ht_2 hbig) (le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt htp) _)) (by positivity))
  · push Not at hbig
    rw [hdecomp t (by omega : 1 ≤ t)]
    have h1 : inner ℝ wHat (r t) * ((t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹)) ≤ ‖wHat‖ * (t : ℝ) ^ (-2 : ℝ) := by
      have hlb := log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))
      have hd_nn : 0 ≤ (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) := by linarith [hlb.2]
      have hd_le : (t : ℝ)⁻¹ - Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, ← inv_pow]
        nlinarith [hlb.1, sq_nonneg (t : ℝ)⁻¹]
      have hip : inner ℝ wHat (r t) ≤ ‖wHat‖ := by
        have hperp : inner ℝ wHat (r t - (V1.orthogonalProjectionOnto (r t) : MCEuc K d)) = 0 :=
          (Submodule.mem_orthogonal V1 _).mp (by simp : r t - (V1.orthogonalProjectionOnto (r t) : MCEuc K d) ∈ V1ᗮ) wHat hwHat_V1
        rw [inner_sub_right] at hperp
        calc inner ℝ wHat (r t) = inner ℝ wHat (V1.orthogonalProjectionOnto (r t) : MCEuc K d) := by linarith
          _ ≤ ‖wHat‖ * ‖(V1.orthogonalProjectionOnto (r t) : MCEuc K d)‖ := real_inner_le_norm _ _
          _ ≤ ‖wHat‖ * 1 := mul_le_mul_of_nonneg_left hbig (norm_nonneg _)
          _ = ‖wHat‖ := mul_one _
      exact le_trans (mul_le_mul_of_nonneg_right hip hd_nn) (mul_le_mul_of_nonneg_left hd_le (norm_nonneg _))
    have hsum_fn : ∑ n : Fin N, η * (
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
          ((Real.exp (-zFn n k t) / (1 + sFn n t) - 1) * ((t : ℝ)⁻¹ * aFn n k)) * zFn n k t) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => k ≠ y n ∧ n ∉ mcSupport X y wHat k),
          (Real.exp (-uFn n k t) / (1 + sFn n t)) * zFn n k t)) ≤
        (N : ℝ) * η * Bmax * (t : ℝ) ^ (-θ) + (N : ℝ) * η * (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ) := by
      calc _ ≤ ∑ n : Fin N, η * (Bmax * (t : ℝ) ^ (-θ) + (9 * Amax ^ 2 + 9 * Amax * Bmax) * (t : ℝ) ^ (-2 : ℝ)) := by
            apply Finset.sum_le_sum; intro n _
            have hT1_np : ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ∈ mcSupport X y wHat k),
                (t : ℝ)⁻¹ * aFn n k * ((Real.exp (-zFn n k t) - 1) * zFn n k t) ≤ 0 :=
              Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (inv_nonneg.mpr (le_of_lt htp)) (le_of_lt (Real.exp_pos _))) (by
                by_cases hz : 0 ≤ zFn n k t
                · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))) hz
                · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (by linarith)))
            exact mul_le_mul_of_nonneg_left (by linarith [hFn_bound n t htT]) (le_of_lt hηp)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hθ_nn : 0 ≤ (t : ℝ) ^ (-θ) := Real.rpow_nonneg (le_of_lt htp) (-θ)
    have h2_nn : 0 ≤ (t : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (le_of_lt htp) (-2 : ℝ)
    simp only [C1, C2]
    linarith only [h1, hsum_fn, hθ_nn, h2_nn]

theorem prove_claim_19 : claim_19 := by
  intro N K d hN hK hd X y wHat wTilde α θ hsep hm hkkt hθ hθle
  exact ⟨2 / (4 * ∑ n : Fin N, ‖X n‖ ^ 2), mc_corr_sharp hN hK hd X y wHat wTilde α θ hsep hm hkkt hθ hθle⟩

theorem prove_claim_6 : claim_6 := by
  intro N K d hN hK hd X y wHat α hsep hm hkkt
  set β := 4 * ∑ n : Fin N, ‖X n‖ ^ 2
  obtain ⟨hβ, _, _⟩ := mc_betaSmooth hN hK X y hsep
  refine ⟨2 / β, div_pos (by norm_num) hβ, fun η hηp hηlt hwT w0 => ?_⟩
  obtain ⟨wTilde, hwt⟩ := hwT
  let Sns := Finset.univ.filter (fun p : Fin N × Fin K => p.2 ≠ y p.1 ∧ p.1 ∉ mcSupport X y wHat p.2)
  have hθ_ex : ∃ θ : ℝ, 1 < θ ∧ ∀ n : Fin N, ∀ k : Fin K, k ≠ y n → n ∉ mcSupport X y wHat k →
      θ ≤ inner ℝ (mcDiff X y n k) wHat := by
    have hinner_diff : ∀ (u : MCEuc K d) (n : Fin N) (k : Fin K),
        inner ℝ u (mcDiff X y n k) = inner ℝ (mcRow u (y n) - mcRow u k) (X n) := by
      intro u n k
      have he : ∀ r : Fin K, inner ℝ u (mcEmb r (X n)) = inner ℝ (mcRow u r) (X n) := fun r => by
        simp only [mcEmb, mcRow, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · apply Finset.sum_congr rfl; intro i _; simp [mul_comm]
        · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [hj]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp only [mcDiff, inner_sub_right, inner_sub_left, he]
    by_cases hne : Sns.Nonempty
    · refine ⟨Sns.inf' hne (fun p => inner ℝ (mcDiff X y p.1 p.2) wHat),
        (Finset.lt_inf'_iff hne).mpr (fun p hp => by
          have hp' := (Finset.mem_filter.mp hp).2
          rw [real_inner_comm, hinner_diff]
          exact lt_of_le_of_ne (hm.1 p.1 p.2 hp'.1) (fun heq => hp'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩))),
        fun n k hne' hnS => Finset.inf'_le (f := fun p : Fin N × Fin K => inner ℝ (mcDiff X y p.1 p.2) wHat)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (n, k), hne', hnS⟩)⟩
    · exact ⟨2, by norm_num, fun n k hne' hnS => absurd ⟨(n, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne', hnS⟩⟩ hne⟩
  obtain ⟨θ, hθ, hθle⟩ := hθ_ex
  obtain ⟨_, hcorr⟩ := mc_corr_sharp hN hK hd X y wHat wTilde α θ hsep hm hkkt hθ hθle
  obtain ⟨⟨C1, C2, hC1, hC2, t1, hle⟩, _⟩ := hcorr η hηp hηlt hwt w0
  set w := mcGD X y η w0
  set r := fun t : ℕ => w t - Real.log (t : ℝ) • wHat - wTilde
  have hgsumm := mc_gd_summable hN hK X y hsep hηp hηlt w0
  have hdiff_summ : Summable (fun t : ℕ => ‖r (t + 1) - r t‖ ^ 2) := by
    have hmaj : Summable (fun t : ℕ => 2 * η ^ 2 * ‖mcGrad X y (w t)‖ ^ 2 + 2 * ‖wHat‖ ^ 2 * (t : ℝ) ^ (-2 : ℝ)) :=
      (hgsumm.mul_left _).add ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _)
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hmaj
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp [r, w, mcGD, Real.log_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηp]
      nlinarith only [sq_nonneg (η * ‖mcGrad X y w0‖)]
    have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hlog_sub : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) = Real.log (1 + (t : ℝ)⁻¹) := by
      rw [← Real.log_div (by positivity) (ne_of_gt htp)]; congr 1; push_cast; field_simp [ne_of_gt htp]
    have hstep : r (t + 1) - r t = -(η • mcGrad X y (w t)) - Real.log (1 + (t : ℝ)⁻¹) • wHat := by
      simp only [r, w, mcGD, ← hlog_sub, sub_smul]; abel
    have hlog_nn : 0 ≤ Real.log (1 + (t : ℝ)⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr htp])
    have hlog_le : Real.log (1 + (t : ℝ)⁻¹) ≤ (t : ℝ)⁻¹ := (log_one_add_bounds (inv_nonneg.mpr (le_of_lt htp))).2
    have htri : ‖r (t + 1) - r t‖ ≤ η * ‖mcGrad X y (w t)‖ + (t : ℝ)⁻¹ * ‖wHat‖ := by
      rw [hstep]
      calc _ ≤ ‖η • mcGrad X y (w t)‖ + ‖Real.log (1 + (t : ℝ)⁻¹) • wHat‖ := by simpa [norm_neg] using norm_sub_le (-(η • mcGrad X y (w t))) _
        _ = η * ‖mcGrad X y (w t)‖ + Real.log (1 + (t : ℝ)⁻¹) * ‖wHat‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hηp, abs_of_nonneg hlog_nn]
        _ ≤ _ := by gcongr
    have hpow2 : (t : ℝ)⁻¹ ^ 2 = (t : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, inv_pow]
    nlinarith [norm_nonneg (r (t + 1) - r t), sq_nonneg (η * ‖mcGrad X y (w t)‖ - (t : ℝ)⁻¹ * ‖wHat‖), hpow2]
  have hs1 : Summable (fun t : ℕ => (t : ℝ) ^ (-θ)) := Real.summable_nat_rpow.mpr (by linarith)
  have hs2 : Summable (fun t : ℕ => (t : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  set Tstart := t1 + 1
  set Btail := ‖r Tstart‖ ^ 2 + (∑' t : ℕ, ‖r (t + 1) - r t‖ ^ 2) +
    2 * C1 * (∑' t : ℕ, (t : ℝ) ^ (-θ)) + 2 * C2 * (∑' t : ℕ, (t : ℝ) ^ (-2 : ℝ))
  have htail_bd : ∀ t : ℕ, Tstart ≤ t → ‖r t‖ ^ 2 ≤ Btail := by
    intro t ht
    have htel : ‖r t‖ ^ 2 - ‖r Tstart‖ ^ 2 = ∑ u ∈ Finset.Ico Tstart t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) :=
      (Finset.sum_Ico_sub (fun u => ‖r u‖ ^ 2) ht).symm
    have hsum : ∑ u ∈ Finset.Ico Tstart t, (‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2) ≤
        (∑ u ∈ Finset.Ico Tstart t, ‖r (u + 1) - r u‖ ^ 2) +
        2 * C1 * (∑ u ∈ Finset.Ico Tstart t, (u : ℝ) ^ (-θ)) +
        2 * C2 * (∑ u ∈ Finset.Ico Tstart t, (u : ℝ) ^ (-2 : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro u hu
      have hsq : ‖r (u + 1)‖ ^ 2 - ‖r u‖ ^ 2 = ‖r (u + 1) - r u‖ ^ 2 + 2 * inner ℝ (r (u + 1) - r u) (r u) := by
        have hadd : r (u + 1) = (r (u + 1) - r u) + r u := by abel
        have hn := norm_add_sq_real (r (u + 1) - r u) (r u)
        rw [← hadd] at hn; linarith only [hn]
      linarith [hle u (by have := (Finset.mem_Ico.mp hu).1; omega)]
    have ha := hdiff_summ.sum_le_tsum (Finset.Ico Tstart t) (fun _ _ => sq_nonneg _)
    have hb := hs1.sum_le_tsum (Finset.Ico Tstart t) (fun u _ => Real.rpow_nonneg (Nat.cast_nonneg u) _)
    have hc := hs2.sum_le_tsum (Finset.Ico Tstart t) (fun u _ => Real.rpow_nonneg (Nat.cast_nonneg u) _)
    simp only [Btail]; nlinarith
  set C0 := max (Real.sqrt (max Btail 1)) (1 + ∑ u ∈ Finset.range Tstart, ‖r u‖)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))) (le_max_left _ _)
  refine ⟨C0 + ‖wTilde‖, by linarith only [hC0_pos, norm_nonneg wTilde], fun t _ k => ?_⟩
  have hr_bd : ‖r t‖ ≤ C0 := by
    by_cases ht : Tstart ≤ t
    · exact le_trans (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (le_trans (htail_bd t ht) (le_max_left _ _))) (le_max_left _ _)
    · have hsing := Finset.single_le_sum (f := fun u => ‖r u‖) (fun u _ => norm_nonneg (r u)) (Finset.mem_range.mpr (lt_of_not_ge ht))
      exact le_trans hsing (le_trans (by linarith only []) (le_max_right _ _))
  have hrow_le : ∀ v : MCEuc K d, ‖mcRow v k‖ ≤ ‖v‖ := fun v => by
    have hsq : ‖mcRow v k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simpa [mcRow] using Finset.single_le_sum (f := fun r : Fin K => ∑ i : Fin d, ‖v (r, i)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ k)
    nlinarith [norm_nonneg (mcRow v k), norm_nonneg v]
  have hrow_sub : mcRow (w t) k - Real.log (t : ℝ) • mcRow wHat k = mcRow (r t + wTilde) k := by
    ext i; simp [mcRow, r]
  rw [hrow_sub]
  exact le_trans (hrow_le _) (le_trans (norm_add_le _ _) (by linarith))


-- =========================================================================
-- Part 4b: Degenerate case structure, Lemma 14 (claim_13), Theorem 13 (claim_12)
-- =========================================================================

-- Convex hull separation helper (elementary proof without separate Farkas API):
-- If there is no u with ∀ n ∈ S, 0 < ⟨u, v n⟩, then 0 ∈ conv {v n | n ∈ S}.
private lemma zero_in_conv_of_not_sep {N d : ℕ} {S : Finset (Fin N)} (hSne : S.Nonempty)
    (v : Fin N → Euc d) (hnot : ¬ ∃ u : Euc d, ∀ n ∈ S, 0 < inner ℝ u (v n)) :
    ∃ lams : Fin N → ℝ, (∀ n, 0 ≤ lams n) ∧ (∀ n, n ∉ S → lams n = 0) ∧
      (∑ n ∈ S, lams n = 1) ∧ (∑ n ∈ S, lams n • v n = 0) := by
  let Δ : Set (Fin N → ℝ) := {lams | (∀ n, 0 ≤ lams n) ∧ (∀ n, n ∉ S → lams n = 0) ∧ ∑ n ∈ S, lams n = 1}
  have hΔ_ne : Δ.Nonempty := by
    obtain ⟨n0, hn0⟩ := hSne
    refine ⟨fun n => if n = n0 then 1 else 0, fun n => by dsimp only; split_ifs <;> norm_num,
      fun n hn => by simp [show n ≠ n0 from fun h => hn (h ▸ hn0)], ?_⟩
    simp [hn0]
  have hΔ_closed : IsClosed Δ := by
    change IsClosed ({lams : Fin N → ℝ | ∀ n, 0 ≤ lams n} ∩
      ({lams : Fin N → ℝ | ∀ n, n ∉ S → lams n = 0} ∩ {lams : Fin N → ℝ | ∑ n ∈ S, lams n = 1}))
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · rw [show {lams : Fin N → ℝ | ∀ n, 0 ≤ lams n} = ⋂ n : Fin N, {lams | 0 ≤ lams n} by ext; simp]
      exact isClosed_iInter (fun n => isClosed_le continuous_const (continuous_apply n))
    · rw [show {lams : Fin N → ℝ | ∀ n, n ∉ S → lams n = 0} = ⋂ n ∈ Finset.univ.filter (fun n => n ∉ S), {lams | lams n = 0} by ext; simp]
      exact isClosed_biInter (fun n _ => isClosed_eq (continuous_apply n) continuous_const)
    · exact isClosed_eq (continuous_sum_finset S (fun n _ => continuous_apply n)) continuous_const
  have hΔ_compact : IsCompact Δ := by
    have hbdd : Δ ⊆ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1) := fun lams hlam n _ => by
      refine ⟨hlam.1 n, ?_⟩
      by_cases hn : n ∈ S
      · linarith [Finset.single_le_sum (fun m _ => hlam.1 m) hn, hlam.2.2]
      · simp [hlam.2.1 n hn]
    exact IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) hΔ_closed hbdd
  let f : (Fin N → ℝ) → ℝ := fun lams => ‖∑ n ∈ S, lams n • v n‖ ^ 2
  have hf_cont : Continuous f :=
    ((continuous_norm : Continuous (fun w : Euc d => ‖w‖)).comp
      (continuous_sum_finset S (fun n _ => (continuous_apply n).smul continuous_const))).pow 2
  obtain ⟨lam0, hlam0, hmin⟩ := hΔ_compact.exists_isMinOn hΔ_ne hf_cont.continuousOn
  set u := ∑ n ∈ S, lam0 n • v n
  have hu0 : u = 0 := by
    by_contra hne
    have hup : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    apply hnot; refine ⟨u, fun n hn => ?_⟩
    have hstep : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ‖u‖ ^ 2 ≤ ‖u + s • (v n - u)‖ ^ 2 := fun s hs0 hs1 => by
      let lams : Fin N → ℝ := fun m => (1 - s) * lam0 m + s * (if m = n then 1 else 0)
      have hlams : lams ∈ Δ := by
        refine ⟨fun m => by simp only [lams]; split_ifs <;> nlinarith [hlam0.1 m],
          fun m hm => by simp [lams, hlam0.2.1 m hm, show m ≠ n from fun h => hm (h ▸ hn)], ?_⟩
        simp only [lams, Finset.sum_add_distrib, ← Finset.mul_sum, hlam0.2.2, mul_one]
        simp [hn]
      have hvec : ∑ m ∈ S, lams m • v m = u + s • (v n - u) := by
        simp only [lams, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        have hsing : ∑ m ∈ S, (if m = n then (1 : ℝ) else 0) • v m = v n := by simp [hn]
        rw [hsing, show (1 - s) • u + s • v n = u + s • (v n - u) by rw [sub_smul, one_smul, smul_sub]; abel]
      simpa [f, hvec] using hmin hlams
    have hquad : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2 * inner ℝ u (v n - u) + s * ‖v n - u‖ ^ 2 := fun s hs0 hs1 => by
      have h1 := hstep s (le_of_lt hs0) hs1
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at h1
      nlinarith
    have hge : 0 ≤ inner ℝ u (v n - u) := by
      by_contra hlt; push Not at hlt
      let s0 := min 1 ((-inner ℝ u (v n - u)) / (‖v n - u‖ ^ 2 + 1))
      have hs0_pos : 0 < s0 := lt_min one_pos (div_pos (by linarith) (by positivity))
      have hq := hquad s0 hs0_pos (min_le_left _ _)
      have hs0_le : s0 ≤ (-inner ℝ u (v n - u)) / (‖v n - u‖ ^ 2 + 1) := min_le_right _ _
      have hm := (le_div_iff₀ (show 0 < ‖v n - u‖ ^ 2 + 1 by positivity)).mp hs0_le
      nlinarith [sq_nonneg ‖v n - u‖]
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hge
    linarith
  exact ⟨lam0, hlam0.1, hlam0.2.1, hlam0.2.2, hu0⟩

-- If Sbar is strictly linearly separable in W, then stageW_step is max-margin in W,
-- stageS_step is nonempty, |Sbar_next| < |Sbar|, and Sbar_next is strictly linearly separable in W_next!
private lemma stage_step_invariants {N d : ℕ} (X : Fin N → Euc d)
    (W : Submodule ℝ (Euc d)) (Sbar : Finset (Fin N))
    (hsep : Sbar.Nonempty → ∃ ws : Euc d, ∀ n ∈ Sbar, 0 < inner ℝ ws (projVec W (X n))) :
    let w := stageW_step X W Sbar
    let S := stageS_step X W Sbar
    let Sbar_next := Sbar.filter (fun n => n ∉ S ∧ inner ℝ w (projVec W (X n)) = 1)
    let W_next := W ⊓ (Submodule.span ℝ ((fun n => projVec W (X n)) '' (S : Set (Fin N))))ᗮ
    (Sbar.Nonempty →
      isMaxMarginSub (fun n => projVec W (X n)) Sbar w ∧
      w ∈ W ∧
      S ⊆ Sbar ∧
      S.Nonempty ∧
      (∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ S → α k = 0) ∧
        (∀ k ∈ S, 0 < α k) ∧ w = ∑ k ∈ S, α k • projVec W (X k)) ∧
      Sbar_next ⊆ Sbar ∧
      Sbar_next.card < Sbar.card ∧
      (Sbar_next.Nonempty → ∃ ws : Euc d, ∀ n ∈ Sbar_next, 0 < inner ℝ ws (projVec W_next (X n)))) := by
  intro w S Sbar_next W_next hne
  have hex : ∃ v : Euc d, isMaxMarginSub (fun n => projVec W (X n)) Sbar v :=
    exists_maxMarginSub (hsep hne)
  have hMM : isMaxMarginSub (fun n => projVec W (X n)) Sbar w := by
    simp only [w, stageW_step, dif_pos hex]; exact Classical.choose_spec hex
  have hw_mem : w ∈ W := by
    have hfeas : ∀ n ∈ Sbar, 1 ≤ inner ℝ (projVec W w) (projVec W (X n)) := fun n hn => by
      rw [projVec_inner_eq_left, projVec_self W (projVec_mem W _)]; exact hMM.1 n hn
    have hle : ‖w‖ ^ 2 ≤ ‖projVec W w‖ ^ 2 := hMM.2 (projVec W w) hfeas
    have hpyth : ‖w‖ ^ 2 = ‖projVec W w‖ ^ 2 + ‖w - projVec W w‖ ^ 2 := by
      have : w = projVec W w + (w - projVec W w) := by abel
      conv_lhs => rw [this, norm_add_sq_real]
      have h0 : inner ℝ (projVec W w) (w - projVec W w) = 0 :=
        (Submodule.mem_orthogonal W _).mp (projVec_sub_mem_orth W w) _ (projVec_mem W w)
      rw [h0]; ring
    have hz : w - projVec W w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w - projVec W w‖]))
    exact projVec_eq_self_of_orth_eq_zero W hz
  let Seq := Sbar.filter (fun n => inner ℝ w (projVec W (X n)) = 1)
  have hS_sub_Seq : S ⊆ Seq := Finset.filter_subset _ _
  have hSeq_sub_Sbar : Seq ⊆ Sbar := Finset.filter_subset _ _
  have hS_sub_Sbar : S ⊆ Sbar := Finset.Subset.trans hS_sub_Seq hSeq_sub_Sbar
  obtain ⟨α0, hα0_nn, hα0_sup, hα0_eq⟩ := maxMarginSub_kkt hMM
  have hS_ne : S.Nonempty := by
    obtain ⟨n0, hn0⟩ := hne
    have hw_ne : w ≠ 0 := fun hz => by have := hMM.1 n0 hn0; simp [hz] at this; linarith
    have hex_pos : ∃ k ∈ Seq, 0 < α0 k := by
      by_contra hall; push Not at hall
      have hz : w = 0 := by
        rw [hα0_eq]; apply Finset.sum_eq_zero; intro k _
        by_cases hk : k ∈ Seq
        · have : α0 k = 0 := le_antisymm (hall k hk) (hα0_nn k); simp [this]
        · simp [hα0_sup k hk]
      exact hw_ne hz
    obtain ⟨k0, hk0, hpos⟩ := hex_pos
    exact ⟨k0, Finset.mem_filter.mpr ⟨hk0, α0, hα0_nn, hα0_sup, hpos, hα0_eq⟩⟩
  -- Average per-element witness dual vectors to obtain α* strictly positive on ALL of S!
  have hα_star : ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ S → α k = 0) ∧
      (∀ k ∈ S, 0 < α k) ∧ w = ∑ k ∈ S, α k • projVec W (X k) := by
    let αw : Fin N → Fin N → ℝ := fun n =>
      if h : ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ Seq → α k = 0) ∧ 0 < α n ∧ w = ∑ k : Fin N, α k • projVec W (X k)
      then Classical.choose h else 0
    have hαw_spec : ∀ n ∈ S, (∀ k, 0 ≤ αw n k) ∧ (∀ k, k ∉ Seq → αw n k = 0) ∧ 0 < αw n n ∧
        w = ∑ k : Fin N, αw n k • projVec W (X k) := fun n hn => by
      have hexn : ∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ Seq → α k = 0) ∧ 0 < α n ∧ w = ∑ k : Fin N, α k • projVec W (X k) := (Finset.mem_filter.mp hn).2
      simp only [αw, dif_pos hexn]; exact Classical.choose_spec hexn
    let α : Fin N → ℝ := fun k => (S.card : ℝ)⁻¹ * ∑ n ∈ S, αw n k
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hα_nn : ∀ k, 0 ≤ α k := fun k => mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos)) (Finset.sum_nonneg (fun n hn => (hαw_spec n hn).1 k))
    have hα_sup : ∀ k, k ∉ S → α k = 0 := fun k hk => by
      apply mul_eq_zero_of_right; apply Finset.sum_eq_zero; intro n hn
      by_contra hne0
      have hk_pos : 0 < αw n k := lt_of_le_of_ne ((hαw_spec n hn).1 k) (Ne.symm hne0)
      have hk_Seq : k ∈ Seq := by by_contra hns; exact hne0 ((hαw_spec n hn).2.1 k hns)
      exact hk (Finset.mem_filter.mpr ⟨hk_Seq, αw n, (hαw_spec n hn).1, (hαw_spec n hn).2.1, hk_pos, (hαw_spec n hn).2.2.2⟩)
    have hα_pos : ∀ k ∈ S, 0 < α k := fun k hk =>
      mul_pos (inv_pos.mpr hcard_pos) (Finset.sum_pos' (fun n hn => (hαw_spec n hn).1 k) ⟨k, hk, (hαw_spec k hk).2.2.1⟩)
    have hα_eq : w = ∑ k ∈ S, α k • projVec W (X k) := by
      have h1 : (S.card : ℝ) • w = ∑ n ∈ S, ∑ k : Fin N, αw n k • projVec W (X k) := by
        calc (S.card : ℝ) • w = ∑ _n ∈ S, w := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ]
          _ = ∑ n ∈ S, ∑ k : Fin N, αw n k • projVec W (X k) := Finset.sum_congr rfl (fun n hn => (hαw_spec n hn).2.2.2)
      rw [Finset.sum_comm] at h1
      have h2 : w = ∑ k : Fin N, α k • projVec W (X k) := by
        calc w = (S.card : ℝ)⁻¹ • ((S.card : ℝ) • w) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_smul]
          _ = (S.card : ℝ)⁻¹ • ∑ k : Fin N, ∑ n ∈ S, αw n k • projVec W (X k) := by rw [h1]
          _ = ∑ k : Fin N, α k • projVec W (X k) := by
              rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _; rw [← Finset.sum_smul, smul_smul]
      rw [h2]; exact (Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by simp [hα_sup k hk])).symm
    exact ⟨α, hα_nn, hα_sup, hα_pos, hα_eq⟩
  have hSbar_next_sub : Sbar_next ⊆ Sbar := Finset.filter_subset _ _
  have hcard_lt : Sbar_next.card < Sbar.card := by
    obtain ⟨k0, hk0⟩ := hS_ne
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hSbar_next_sub, fun heq => by
      have hk_in : k0 ∈ Sbar_next := heq ▸ hS_sub_Sbar hk0
      exact (Finset.mem_filter.mp hk_in).2.1 hk0⟩
  -- Strict linear separability of Sbar_next in W_next by contradiction + zero_in_conv_of_not_sep!
  have hsep_next : Sbar_next.Nonempty → ∃ ws : Euc d, ∀ n ∈ Sbar_next, 0 < inner ℝ ws (projVec W_next (X n)) := by
    intro hne_next
    by_contra hnot
    obtain ⟨lams, hlam_nn, hlam_sup, hlam_sum, hlam_zero⟩ := zero_in_conv_of_not_sep hne_next (fun n => projVec W_next (X n)) hnot
    let T := Submodule.span ℝ ((fun n => projVec W (X n)) '' (S : Set (Fin N)))
    have hsum_T : ∑ n ∈ Sbar_next, lams n • projVec W (X n) ∈ T := by
      have hproj_eq : projVec W_next (∑ n ∈ Sbar_next, lams n • projVec W (X n)) = 0 := by
        calc projVec W_next (∑ n ∈ Sbar_next, lams n • projVec W (X n))
            = ∑ n ∈ Sbar_next, lams n • projVec W_next (projVec W (X n)) := by simp [projVec, map_sum, map_smul]
          _ = ∑ n ∈ Sbar_next, lams n • projVec W_next (X n) := by
              apply Finset.sum_congr rfl; intro n _; rw [projVec_nested_eq (inf_le_left : W_next ≤ W)]
          _ = 0 := hlam_zero
      have hW_mem : ∑ n ∈ Sbar_next, lams n • projVec W (X n) ∈ W :=
        W.sum_mem (fun n _ => W.smul_mem _ (projVec_mem W (X n)))
      have horth : ∑ n ∈ Sbar_next, lams n • projVec W (X n) ∈ W_nextᗮ := (projVec_eq_zero_iff W_next).mp hproj_eq
      have hTU : T ≤ W := Submodule.span_le.mpr (by rintro _ ⟨j, _, rfl⟩; exact projVec_mem W (X j))
      have hrem_W : (∑ n ∈ Sbar_next, lams n • projVec W (X n)) - projVec T (∑ n ∈ Sbar_next, lams n • projVec W (X n)) ∈ W :=
        W.sub_mem hW_mem (hTU (projVec_mem T _))
      have hrem_T : (∑ n ∈ Sbar_next, lams n • projVec W (X n)) - projVec T (∑ n ∈ Sbar_next, lams n • projVec W (X n)) ∈ Tᗮ :=
        projVec_sub_mem_orth T _
      set u := ∑ n ∈ Sbar_next, lams n • projVec W (X n)
      have h0 : inner ℝ (u - projVec T u) u = 0 := (Submodule.mem_orthogonal W_next u).mp horth _ ⟨hrem_W, hrem_T⟩
      have h1 : inner ℝ (projVec T u) (u - projVec T u) = 0 := (Submodule.mem_orthogonal T _).mp hrem_T _ (projVec_mem T u)
      have hsq : inner ℝ (u - projVec T u) (u - projVec T u) = 0 := by
        have h0' : inner ℝ u (u - projVec T u) = 0 := by rwa [real_inner_comm] at h0
        calc _ = inner ℝ (projVec T u + (u - projVec T u)) (u - projVec T u) := by rw [inner_add_left, h1, zero_add]
          _ = inner ℝ u (u - projVec T u) := by rw [show projVec T u + (u - projVec T u) = u by abel]
          _ = 0 := h0'
      rw [sub_eq_zero.mp (inner_self_eq_zero.mp hsq)]; exact projVec_mem T u
    -- Express u = ∑_{k ∈ S} c_k P̄_W(X_k)
    have hex_c : ∃ c : Fin N → ℝ, ∑ n ∈ Sbar_next, lams n • projVec W (X n) = ∑ k ∈ S, c k • projVec W (X k) := by
      rw [Finsupp.mem_span_image_iff_linearCombination] at hsum_T
      obtain ⟨l, hl_sup, hl_eq⟩ := hsum_T
      refine ⟨fun k => l k, ?_⟩
      rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_subset (fun k hk => by
        have hmem := hl_sup (Finset.mem_coe.mpr hk)
        exact Finset.mem_coe.mp hmem) (fun k _ hk => by
        have : l k = 0 := Finsupp.notMem_support_iff.mp hk; simp [this])
    obtain ⟨c, hc_eq⟩ := hex_c
    obtain ⟨α, hα_nn, hα_sup, hα_pos, hα_eq⟩ := hα_star
    set ε := S.inf' hS_ne (fun k => α k / (|c k| + 1))
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_ne).mpr (fun k hk => div_pos (hα_pos k hk) (by positivity))
    have hdisj : Disjoint S Sbar_next := Finset.disjoint_left.mpr (fun k h1 h2 => (Finset.mem_filter.mp h2).2.1 h1)
    let α' : Fin N → ℝ := fun k =>
      if k ∈ S then α k - ε * c k else if k ∈ Sbar_next then ε * lams k else 0
    have hα'_nn : ∀ k, 0 ≤ α' k := fun k => by
      simp only [α']; split_ifs with h1 h2
      · have hle : ε ≤ α k / (|c k| + 1) := Finset.inf'_le _ h1
        have hm := (le_div_iff₀ (show 0 < |c k| + 1 by positivity)).mp hle
        nlinarith [le_abs_self (c k)]
      · exact mul_nonneg (le_of_lt hε_pos) (hlam_nn k)
      · exact le_rfl
    have hα'_sup : ∀ k, k ∉ Seq → α' k = 0 := fun k hk => by
      simp only [α']; split_ifs with h1 h2
      · exact absurd (hS_sub_Seq h1) hk
      · have hk' := Finset.mem_filter.mp h2
        exact absurd (Finset.mem_filter.mpr ⟨hk'.1, hk'.2.2⟩) hk
      · rfl
    have hα'_eq : w = ∑ k : Fin N, α' k • projVec W (X k) := by
      have hsub : ∑ k : Fin N, α' k • projVec W (X k) = ∑ k ∈ S ∪ Sbar_next, α' k • projVec W (X k) :=
        (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
          simp only [Finset.mem_union, not_or] at hk; simp [α', hk.1, hk.2])).symm
      rw [hsub, Finset.sum_union hdisj]
      have hs1 : ∑ k ∈ S, α' k • projVec W (X k) = (∑ k ∈ S, α k • projVec W (X k)) - ε • ∑ k ∈ S, c k • projVec W (X k) := by
        simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k hk; simp [α', hk, sub_smul, mul_smul]
      have hs2 : ∑ k ∈ Sbar_next, α' k • projVec W (X k) = ε • ∑ k ∈ Sbar_next, lams k • projVec W (X k) := by
        rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k hk
        have hns : k ∉ S := (Finset.mem_filter.mp hk).2.1
        simp [α', hns, hk, mul_smul]
      rw [hs1, hs2, ← hc_eq, ← hα_eq]; abel
    obtain ⟨n0, hn0, hlamn0⟩ : ∃ n0 ∈ Sbar_next, 0 < lams n0 := by
      by_contra hall; push Not at hall
      have : ∑ n ∈ Sbar_next, lams n = 0 := Finset.sum_eq_zero (fun n hn => le_antisymm (hall n hn) (hlam_nn n))
      linarith
    have hn0_notS : n0 ∉ S := (Finset.mem_filter.mp hn0).2.1
    have hn0_Seq : n0 ∈ Seq := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn0).1, (Finset.mem_filter.mp hn0).2.2⟩
    have hn0_pos : 0 < α' n0 := by simp [α', hn0_notS, hn0]; exact mul_pos hε_pos hlamn0
    exact hn0_notS (Finset.mem_filter.mpr ⟨hn0_Seq, α', hα'_nn, hα'_sup, hn0_pos, hα'_eq⟩)
  exact ⟨hMM, hw_mem, hS_sub_Sbar, hS_ne, hα_star, hSbar_next_sub, hcard_lt, hsep_next⟩

private lemma stage_all_invariants {N d : ℕ} {X : Fin N → Euc d} (hsep : isLinSep X) (m : ℕ) :
    (stageSbar X m).Nonempty → ∃ ws : Euc d, ∀ n ∈ stageSbar X m, 0 < inner ℝ ws (projVec (stageSub X m) (X n)) := by
  induction m with
  | zero =>
    intro _; obtain ⟨ws, hws⟩ := hsep
    exact ⟨ws, fun n _ => by simpa [stageSub, stageState, projVec_self ⊤ (Submodule.mem_top)] using hws n⟩
  | succ m ih =>
    intro hne_next
    have hne : (stageSbar X m).Nonempty := by
      obtain ⟨n, hn⟩ := hne_next
      exact ⟨n, (Finset.mem_filter.mp hn).1⟩
    exact (stage_step_invariants X (stageSub X m) (stageSbar X m) ih hne).2.2.2.2.2.2.2 hne_next

private lemma stage_props {N d : ℕ} {X : Fin N → Euc d} (hsep : isLinSep X) {m : ℕ}
    (hm1 : 1 ≤ m) (hne : (stageSbar X (m - 1)).Nonempty) :
    isMaxMarginSub (fun n => stagePbar X (m - 1) (X n)) (stageSbar X (m - 1)) (stageW X m) ∧
    stageW X m ∈ stageSub X (m - 1) ∧
    stageS X m ⊆ stageSbar X (m - 1) ∧
    (stageS X m).Nonempty ∧
    (∃ α : Fin N → ℝ, (∀ k, 0 ≤ α k) ∧ (∀ k, k ∉ stageS X m → α k = 0) ∧
      (∀ k ∈ stageS X m, 0 < α k) ∧ stageW X m = ∑ k ∈ stageS X m, α k • stagePbar X (m - 1) (X k)) ∧
    stageSbar X m ⊆ stageSbar X (m - 1) ∧
    (stageSbar X m).card < (stageSbar X (m - 1)).card := by
  cases m with
  | zero => omega
  | succ r =>
    have h := stage_step_invariants X (stageSub X r) (stageSbar X r) (stage_all_invariants hsep r) hne
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private lemma stageSbar_empty_at_N {N d : ℕ} {X : Fin N → Euc d} (hsep : isLinSep X) :
    stageSbar X N = ∅ := by
  have hcard : ∀ m : ℕ, (stageSbar X m).card ≤ N - m := by
    intro m; induction m with
    | zero => simp [stageSbar, stageState]
    | succ m ih =>
      by_cases hemp : stageSbar X m = ∅
      · change ((stageSbar X m).filter _).card ≤ N - (m + 1); simp [hemp]
      · have hne : (stageSbar X m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hlt := (stage_props hsep (Nat.succ_pos m) hne).2.2.2.2.2.2
        change (stageSbar X (m + 1)).card < (stageSbar X m).card at hlt; omega
  exact Finset.card_eq_zero.mp (by have := hcard N; omega)

private lemma stageM_props {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X) :
    1 ≤ stageM X ∧ stageM X ≤ N ∧ stageSbar X (stageM X) = ∅ ∧
    (∀ m : ℕ, m < stageM X → (stageSbar X m).Nonempty) := by
  have hne_set : {m : ℕ | stageSbar X m = ∅}.Nonempty := ⟨N, stageSbar_empty_at_N hsep⟩
  have hmem : stageSbar X (stageM X) = ∅ := Nat.sInf_mem hne_set
  have hle : stageM X ≤ N := Nat.sInf_le (stageSbar_empty_at_N hsep)
  have hge1 : 1 ≤ stageM X := by
    by_contra h0; push Not at h0
    have heq : stageM X = 0 := by omega
    rw [heq] at hmem; simp [stageSbar, stageState] at hmem
    have : (⟨0, hN⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [hmem] at this; exact Finset.notMem_empty _ this
  refine ⟨hge1, hle, hmem, fun m hm => ?_⟩
  by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
  exact absurd (Nat.sInf_le hnot) (not_le_of_gt hm)

private lemma stageM_pos {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X) :
    1 ≤ stageM X := (stageM_props hN hsep).1

private lemma stageW1_isMaxMargin {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X) :
    isMaxMargin X (stageW X 1) := by
  have hne : (stageSbar X 0).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have h := (stage_props hsep le_rfl hne).1
  have htop : ∀ n : Fin N, stagePbar X 0 (X n) = X n := fun n => projVec_self ⊤ Submodule.mem_top
  exact ⟨fun n => by simpa [htop, stageSbar, stageState] using h.1 n (Finset.mem_univ n),
    fun w hw => h.2 w (fun n _ => by simpa [htop] using hw n)⟩

private lemma stageW_orth {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    inner ℝ (stageW X k) (stageW X m) = 0 := by
  by_cases hle : m ≤ stageM X
  · have hnek := (stageM_props hN hsep).2.2.2 (k - 1) (by omega)
    have hnem := (stageM_props hN hsep).2.2.2 (m - 1) (by omega)
    obtain ⟨α, _, _, _, hα_eq⟩ := (stage_props hsep hk hnek).2.2.2.2.1
    have hwm_mem : stageW X m ∈ stageSub X (m - 1) := (stage_props hsep (by omega) hnem).2.1
    rw [hα_eq, sum_inner]
    apply Finset.sum_eq_zero; intro n hn
    rw [inner_smul_left, RCLike.conj_to_real]
    have h0 : stagePbar X (m - 1) (X n) = 0 := stagePbar_eq_zero_of_lt X (by omega) hn
    have heq : inner ℝ (stagePbar X (k - 1) (X n)) (stageW X m) = 0 := by
      have h1 : stagePbar X (k - 1) (stageW X m) = stageW X m :=
        projVec_self _ (stageSub_antitone X (by omega) hwm_mem)
      have h2 : stagePbar X (m - 1) (stageW X m) = stageW X m := projVec_self _ hwm_mem
      rw [stagePbar, projVec_inner_eq_left, ← stagePbar, h1, ← h2, stagePbar,
        ← projVec_inner_eq_left, ← stagePbar, h0, inner_zero_left]
    rw [heq, mul_zero]
  · -- If m > stageM X, stageSbar X (m-1) = ∅ so stageW X m = 0!
    have hemp : stageSbar X (m - 1) = ∅ := by
      have hsub : ∀ j : ℕ, stageM X ≤ j → stageSbar X j = ∅ := fun j hj => by
        induction hj with
        | refl => exact (stageM_props hN hsep).2.2.1
        | @step k _ ih =>
          change ((stageSbar X k).filter _) = ∅
          rw [ih]; exact Finset.filter_empty _
      exact hsub (m - 1) (by omega)
    have h0 : stageW X m = 0 := by
      have h1 : isMaxMarginSub (fun n => projVec (stageSub X (m - 1)) (X n)) ∅ (stageW X m) := by
        simp only [stageW, show m ≠ 0 by omega, ↓reduceIte, stageW_step, hemp]
        have hex : ∃ w : Euc d, isMaxMarginSub (fun n => projVec (stageSub X (m - 1)) (X n)) ∅ w :=
          ⟨0, fun _ h => by simp at h, fun _ _ => by simp⟩
        rw [dif_pos hex]; exact Classical.choose_spec hex
      have hsq := h1.2 0 (fun _ h => by simp at h)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by simpa using hsq) (sq_nonneg _)))
    rw [h0, inner_zero_right]

private lemma stage_partition {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X) (n : Fin N) :
    ∃! m : ℕ, 1 ≤ m ∧ m ≤ stageM X ∧ (n ∈ stageS X m ∨ n ∈ stageSplus X m) := by
  have hmem0 : n ∈ stageSbar X 0 := Finset.mem_univ n
  have hnotM : n ∉ stageSbar X (stageM X) := by rw [(stageM_props hN hsep).2.2.1]; simp
  let S_miss := (Finset.Icc 1 (stageM X)).filter (fun m => n ∉ stageSbar X m)
  have hSne : S_miss.Nonempty := ⟨stageM X, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stageM_pos hN hsep, le_rfl⟩, hnotM⟩⟩
  let m0 := S_miss.min' hSne
  have hm0_in := Finset.mem_filter.mp (Finset.min'_mem S_miss hSne)
  have hm0_Icc := Finset.mem_Icc.mp hm0_in.1
  have hprev : n ∈ stageSbar X (m0 - 1) := by
    by_cases h1 : m0 = 1
    · rw [h1]; exact hmem0
    · by_contra hnot
      have := Finset.min'_le S_miss (m0 - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩)
      omega
  have hm0_hit : n ∈ stageS X m0 ∨ n ∈ stageSplus X m0 := by
    have hp := stage_props hsep hm0_Icc.1 ⟨n, hprev⟩
    have hge1 : 1 ≤ inner ℝ (stageW X m0) (stagePbar X (m0 - 1) (X n)) := hp.1.1 n hprev
    by_cases hS : n ∈ stageS X m0
    · exact Or.inl hS
    · right
      have hgt1 : 1 < inner ℝ (stageW X m0) (stagePbar X (m0 - 1) (X n)) :=
        lt_of_le_of_ne hge1 (fun heq => by
          apply hm0_in.2
          cases hm : m0 with
          | zero => omega
          | succ r =>
            have hr : m0 - 1 = r := by omega
            have hprev_r : n ∈ stageSbar X r := by rw [← hr]; exact hprev
            have hnotS_r : n ∉ stageS_step X (stageSub X r) (stageSbar X r) := by
              intro hs; apply hS; rw [hm]
              show n ∈ if r + 1 = 0 then ∅ else stageS_step X (stageSub X (r + 1 - 1)) (stageSbar X (r + 1 - 1))
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hs
            have heq_r : inner ℝ (stageW_step X (stageSub X r) (stageSbar X r)) (projVec (stageSub X r) (X n)) = 1 := by
              rw [hm] at heq
              simpa only [stageW, stagePbar, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using heq.symm
            have hm_eq : S_miss.min' hSne = r + 1 := hm
            rw [hm_eq]
            change n ∈ (stageSbar X r).filter (fun j => j ∉ stageS_step X (stageSub X r) (stageSbar X r) ∧ inner ℝ (stageW_step X (stageSub X r) (stageSbar X r)) (projVec (stageSub X r) (X j)) = 1)
            exact Finset.mem_filter.mpr ⟨hprev_r, hnotS_r, heq_r⟩)
      show n ∈ if m0 = 0 then ∅ else (stageSbar X (m0 - 1)).filter (fun j => 1 < inner ℝ (stageW X m0) (projVec (stageSub X (m0 - 1)) (X j)))
      rw [if_neg (show m0 ≠ 0 by omega)]
      exact Finset.mem_filter.mpr ⟨hprev, hgt1⟩
  refine ⟨m0, ⟨hm0_Icc.1, hm0_Icc.2, hm0_hit⟩, fun m' ⟨h1', h2', hhit'⟩ => ?_⟩
  have hsub_anti : ∀ i j : ℕ, i ≤ j → stageSbar X j ⊆ stageSbar X i := fun i j hij => by
    induction hij with
    | refl => exact Finset.Subset.refl _
    | @step k _ ih => exact Finset.Subset.trans (Finset.filter_subset _ _) ih
  have hdisj_self : ∀ m : ℕ, 1 ≤ m → m ≤ stageM X → (n ∈ stageS X m ∨ n ∈ stageSplus X m) → n ∉ stageSbar X m := by
    intro m hm1 hm2 hh
    cases m with
    | zero => omega
    | succ r =>
      rcases hh with hS | hSp
      · intro hin
        have hS' : n ∈ stageS_step X (stageSub X r) (stageSbar X r) := by
          simpa only [stageS, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hS
        exact (Finset.mem_filter.mp hin).2.1 hS'
      · intro hin
        have hSp' : n ∈ (stageSbar X r).filter (fun j => 1 < inner ℝ (stageW X (r + 1)) (projVec (stageSub X r) (X j))) := by
          simpa only [stageSplus, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hSp
        have hgt := (Finset.mem_filter.mp hSp').2
        have heq := (Finset.mem_filter.mp hin).2.2
        change inner ℝ (stageW_step X (stageSub X r) (stageSbar X r)) (projVec (stageSub X r) (X n)) = 1 at heq
        simp only [stageW, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hgt
        linarith only [hgt, heq]
  have hprev' : n ∈ stageSbar X (m' - 1) := by
    rcases hhit' with hS | hSp
    · exact (stage_props hsep h1' (by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        cases m' with
        | zero => omega
        | succ r =>
          have hS' : n ∈ stageS_step X (stageSub X r) (stageSbar X r) := by
            simpa only [stageS, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hS
          simp only [Nat.add_sub_cancel] at he
          simp [stageS_step, he] at hS')).2.2.1 hS
    · have hSp' : n ∈ (stageSbar X (m' - 1)).filter (fun j => 1 < inner ℝ (stageW X m') (projVec (stageSub X (m' - 1)) (X j))) := by
        simpa only [stageSplus, show m' ≠ 0 by omega, ↓reduceIte] using hSp
      exact (Finset.mem_filter.mp hSp').1
  have hnot_m' : n ∉ stageSbar X m' := hdisj_self m' h1' h2' hhit'
  have hle1 : m0 ≤ m' := Finset.min'_le S_miss m' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1', h2'⟩, hnot_m'⟩)
  by_contra hne
  have hlt : m0 < m' := lt_of_le_of_ne hle1 (Ne.symm hne)
  exact hm0_in.2 (hsub_anti m0 (m' - 1) (by omega) hprev')

private lemma stage_inner_w {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X)
    {m k : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ stageM X) (hk1 : 1 ≤ k) (hk2 : k ≤ stageM X)
    {n : Fin N} (hn : n ∈ stageS X m ∨ n ∈ stageSplus X m) :
    (k < m → inner ℝ (X n) (stageW X k) = 1) ∧
    (k = m → (n ∈ stageS X m → inner ℝ (X n) (stageW X k) = 1) ∧ (n ∈ stageSplus X m → 1 < inner ℝ (X n) (stageW X k))) ∧
    (m < k → n ∈ stageS X m → inner ℝ (X n) (stageW X k) = 0) := by
  have hsub_anti : ∀ i j : ℕ, i ≤ j → stageSbar X j ⊆ stageSbar X i := fun i j hij => by
    induction hij with
    | refl => exact Finset.Subset.refl _
    | @step r _ ih => exact Finset.Subset.trans (Finset.filter_subset _ _) ih
  have hn_prev : n ∈ stageSbar X (m - 1) := by
    rcases hn with hS | hSp
    · exact (stage_props hsep hm1 ((stageM_props hN hsep).2.2.2 (m - 1) (by omega))).2.2.1 hS
    · have hSp' : n ∈ (stageSbar X (m - 1)).filter (fun j => 1 < inner ℝ (stageW X m) (projVec (stageSub X (m - 1)) (X j))) := by
        simpa only [stageSplus, show m ≠ 0 by omega, ↓reduceIte] using hSp
      exact (Finset.mem_filter.mp hSp').1
  have hwk_mem : ∀ j : ℕ, 1 ≤ j → j ≤ stageM X → stageW X j ∈ stageSub X (j - 1) := fun j hj1 hj2 =>
    (stage_props hsep hj1 ((stageM_props hN hsep).2.2.2 (j - 1) (by omega))).2.1
  have hip_eq : ∀ j : ℕ, 1 ≤ j → j ≤ stageM X →
      inner ℝ (X n) (stageW X j) = inner ℝ (stageW X j) (stagePbar X (j - 1) (X n)) := fun j hj1 hj2 => by
    calc inner ℝ (X n) (stageW X j)
        = inner ℝ (X n) (projVec (stageSub X (j - 1)) (stageW X j)) := by rw [projVec_self _ (hwk_mem j hj1 hj2)]
      _ = inner ℝ (projVec (stageSub X (j - 1)) (X n)) (stageW X j) := by rw [← projVec_inner_eq_left]
      _ = inner ℝ (stageW X j) (stagePbar X (j - 1) (X n)) := real_inner_comm _ _
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt hS => ?_⟩
  · have hmem_k : n ∈ stageSbar X k := hsub_anti k (m - 1) (by omega) hn_prev
    rw [hip_eq k hk1 hk2]
    cases k with
    | zero => omega
    | succ r =>
      have h := (Finset.mem_filter.mp (show n ∈ (stageSbar X r).filter (fun j => j ∉ stageS_step X (stageSub X r) (stageSbar X r) ∧ inner ℝ (stageW_step X (stageSub X r) (stageSbar X r)) (projVec (stageSub X r) (X j)) = 1) from hmem_k)).2.2
      simpa only [stageW, stagePbar, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h
  · subst heq; rw [hip_eq k hk1 hk2]
    refine ⟨fun hS => ?_, fun hSp => ?_⟩
    · cases k with
      | zero => omega
      | succ r =>
        have hS' : n ∈ stageS_step X (stageSub X r) (stageSbar X r) := by
          simpa only [stageS, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hS
        have hsub : n ∈ (stageSbar X r).filter (fun j => inner ℝ (stageW X (r + 1)) (projVec (stageSub X r) (X j)) = 1) := by
          have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hS').1
          exact Finset.mem_filter.mpr ⟨h1.1, by simpa only [stageW, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h1.2⟩
        exact (Finset.mem_filter.mp hsub).2
    · have hSp' : n ∈ (stageSbar X (k - 1)).filter (fun j => 1 < inner ℝ (stageW X k) (projVec (stageSub X (k - 1)) (X j))) := by
        simpa only [stageSplus, show k ≠ 0 by omega, ↓reduceIte] using hSp
      exact (Finset.mem_filter.mp hSp').2
  · have h0 : stagePbar X (k - 1) (X n) = 0 := stagePbar_eq_zero_of_lt X (by omega) hS
    rw [hip_eq k hk1 hk2, h0, inner_zero_right]

private lemma iterLog_nonneg_all (M : ℕ) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t → ∀ k : ℕ, k ≤ M → 1 ≤ iterLog k (t : ℝ) := by
  have hdiv : ∀ k : ℕ, Tendsto (fun t : ℕ => iterLog k (t : ℝ)) atTop atTop := iterLog_tendsto_atTop
  have hex : ∀ k : ℕ, ∃ Tk : ℕ, ∀ t : ℕ, Tk ≤ t → 1 ≤ iterLog k (t : ℝ) := fun k =>
    Filter.eventually_atTop.mp ((hdiv k).eventually_ge_atTop 1)
  let Tf : ℕ → ℕ := fun k => Classical.choose (hex k)
  refine ⟨max 3 ((Finset.range (M + 1)).sup Tf), le_max_left _ _, fun t ht k hk =>
    Classical.choose_spec (hex k) t (le_trans (Finset.le_sup (f := Tf) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (le_trans (le_max_right _ _) ht))⟩

-- Wait: for n ∈ stageSplus X m0, ⟨x_n, ŵ_m⟩ for m > m0 can be negative, so we only need the
-- EVENTUALLY-true bound `∃ T, ∀ t ≥ T, ∀ n, log t ≤ ∑_{m=1}^M iterLog m t * ⟨x_n, ŵ_m⟩`!
-- (For n ∈ S_m0, it holds for all t with iterLog m t ≥ 1; for n ∈ S_m0^+, (θ_n - 1) * iterLog m0 t
-- dominates ∑_{m > m0} iterLog m t * |⟨x_n, ŵ_m⟩| for all large t!)
private lemma iterLog_succ_div_zero (k : ℕ) :
    Tendsto (fun t : ℕ => iterLog (k + 1) (t : ℝ) / iterLog k (t : ℝ)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℕ => iterLog k (t : ℝ)) atTop atTop := iterLog_tendsto_atTop k
  obtain ⟨C, _, hC⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℕ => C * (iterLog k (t : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hdiv).const_mul C)
  · filter_upwards [hdiv.eventually_ge_atTop 1] with t ht
    rw [iterLog_succ_eq]; exact div_nonneg (Real.log_nonneg ht) (by linarith)
  · filter_upwards [hdiv.eventually_ge_atTop 1] with t ht
    have hp : 0 < iterLog k (t : ℝ) := by linarith
    have hb := hC (iterLog k (t : ℝ)) ht; simp only [Real.rpow_one] at hb
    rw [div_le_iff₀ hp]
    rw [iterLog_succ_eq]
    calc Real.log (iterLog k (t : ℝ)) ≤ C * (iterLog k (t : ℝ)) ^ (1 / 2 : ℝ) := hb
      _ = C * (iterLog k (t : ℝ)) ^ (-(1 / 2 : ℝ)) * iterLog k (t : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hp)]; norm_num

private lemma iterLog_div_zero_of_lt {k m : ℕ} (hkm : k < m) :
    Tendsto (fun t : ℕ => iterLog m (t : ℝ) / iterLog k (t : ℝ)) atTop (𝓝 0) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h1 := iterLog_succ_div_zero m
    by_cases he : k = m
    · subst he; exact h1
    · have h2 := ih (by omega)
      have hdiv : Tendsto (fun t : ℕ => iterLog m (t : ℝ)) atTop atTop := iterLog_tendsto_atTop m
      have hprod : Tendsto (fun t : ℕ => (iterLog (m + 1) (t : ℝ) / iterLog m (t : ℝ)) * (iterLog m (t : ℝ) / iterLog k (t : ℝ))) atTop (𝓝 0) := by
        simpa using h1.mul h2
      refine hprod.congr' ?_
      filter_upwards [hdiv.eventually_gt_atTop 0] with t ht
      field_simp [ne_of_gt ht]

private lemma stage_margin_ge_log_ev {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t → ∀ n : Fin N,
      Real.log (t : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (stageM X), iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) := by
  set M := stageM X
  obtain ⟨T0, hT0, hiter⟩ := iterLog_nonneg_all M
  have hex_n : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t →
      Real.log (t : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) := by
    intro n
    obtain ⟨m0, ⟨hm1, hm2, hhit⟩, _⟩ := stage_partition hN hsep n
    rcases hhit with hS | hSp
    · refine ⟨T0, fun t ht => ?_⟩
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 m0 ∪ Finset.Icc (m0 + 1) M := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 m0) (Finset.Icc (m0 + 1) M) :=
        Finset.disjoint_left.mpr (fun x h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
      rw [hsplit, Finset.sum_union hdisj]
      have htail0 : ∑ m ∈ Finset.Icc (m0 + 1) M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) = 0 :=
        Finset.sum_eq_zero (fun m hm => by
          have hm' := Finset.mem_Icc.mp hm
          rw [(stage_inner_w hN hsep hm1 hm2 (by omega) hm'.2 (Or.inl hS)).2.2 (by omega) hS, mul_zero])
      rw [htail0, add_zero]
      have hsum_eq : ∑ m ∈ Finset.Icc 1 m0, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) = ∑ m ∈ Finset.Icc 1 m0, iterLog m (t : ℝ) :=
        Finset.sum_congr rfl (fun m hm => by
          have hm' := Finset.mem_Icc.mp hm
          have hi := stage_inner_w hN hsep hm1 hm2 hm'.1 (by omega) (Or.inl hS)
          by_cases he : m = m0
          · subst he; rw [(hi.2.1 rfl).1 hS, mul_one]
          · rw [hi.1 (by omega), mul_one])
      rw [hsum_eq]
      exact Finset.single_le_sum (f := fun m => iterLog m (t : ℝ)) (fun m hm => by linarith [hiter t ht m (by have := (Finset.mem_Icc.mp hm).2; omega)]) (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩)
    · have hθ : 1 < inner ℝ (X n) (stageW X m0) := ((stage_inner_w hN hsep hm1 hm2 hm1 hm2 (Or.inr hSp)).2.1 rfl).2 hSp
      set δ := inner ℝ (X n) (stageW X m0) - 1
      have hδ : 0 < δ := by linarith
      have hratio0 : Tendsto (fun t : ℕ => ∑ m ∈ Finset.Icc (m0 + 1) M,
          (iterLog m (t : ℝ) / iterLog m0 (t : ℝ)) * |inner ℝ (X n) (stageW X m)|) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _m ∈ Finset.Icc (m0 + 1) M, (0 : ℝ) by simp]
        exact tendsto_sum_nhds (fun m hm => by simpa using (iterLog_div_zero_of_lt (by have := (Finset.mem_Icc.mp hm).1; omega)).mul_const _)
      obtain ⟨Tn, hTn⟩ := (Metric.tendsto_atTop.mp hratio0) δ hδ
      refine ⟨max T0 Tn, fun t ht => ?_⟩
      have ht0 := le_trans (le_max_left _ _) ht
      have hsum_err : ∑ m ∈ Finset.Icc (m0 + 1) M, iterLog m (t : ℝ) * |inner ℝ (X n) (stageW X m)| ≤ δ * iterLog m0 (t : ℝ) := by
        have h1 := hTn t (le_trans (le_max_right _ _) ht)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun m hm => mul_nonneg (div_nonneg (by linarith [hiter t ht0 m (Finset.mem_Icc.mp hm).2]) (by linarith [hiter t ht0 m0 hm2])) (abs_nonneg _)))] at h1
        have hp : 0 < iterLog m0 (t : ℝ) := by linarith [hiter t ht0 m0 hm2]
        have hm := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hp)
        have hrew : (∑ m ∈ Finset.Icc (m0 + 1) M, iterLog m (t : ℝ) / iterLog m0 (t : ℝ) * |inner ℝ (X n) (stageW X m)|) * iterLog m0 (t : ℝ) =
            ∑ m ∈ Finset.Icc (m0 + 1) M, iterLog m (t : ℝ) * |inner ℝ (X n) (stageW X m)| := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; field_simp [ne_of_gt hp]
        linarith
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 m0 ∪ Finset.Icc (m0 + 1) M := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 m0) (Finset.Icc (m0 + 1) M) :=
        Finset.disjoint_left.mpr (fun x h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
      rw [hsplit, Finset.sum_union hdisj]
      have hhead : ∑ m ∈ Finset.Icc 1 m0, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) =
          (∑ m ∈ Finset.Icc 1 m0, iterLog m (t : ℝ)) + δ * iterLog m0 (t : ℝ) := by
        have h1 : Finset.Icc 1 m0 = insert m0 (Finset.Icc 1 (m0 - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hrest : ∑ m ∈ Finset.Icc 1 (m0 - 1), iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) =
            ∑ m ∈ Finset.Icc 1 (m0 - 1), iterLog m (t : ℝ) :=
          Finset.sum_congr rfl (fun m hm => by
            have hm' := Finset.mem_Icc.mp hm
            rw [(stage_inner_w hN hsep hm1 hm2 hm'.1 (by omega) (Or.inr hSp)).1 (by omega), mul_one])
        rw [hrest]; simp only [δ]; ring
      have htail_lb : -δ * iterLog m0 (t : ℝ) ≤ ∑ m ∈ Finset.Icc (m0 + 1) M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) := by
        have h1 : ∑ m ∈ Finset.Icc (m0 + 1) M, -(iterLog m (t : ℝ) * |inner ℝ (X n) (stageW X m)|) ≤
            ∑ m ∈ Finset.Icc (m0 + 1) M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) :=
          Finset.sum_le_sum (fun m hm => by
            have hnn : 0 ≤ iterLog m (t : ℝ) := by linarith [hiter t ht0 m (Finset.mem_Icc.mp hm).2]
            nlinarith [neg_abs_le (inner ℝ (X n) (stageW X m))])
        rw [Finset.sum_neg_distrib] at h1; linarith
      have hlog_le : Real.log (t : ℝ) ≤ ∑ m ∈ Finset.Icc 1 m0, iterLog m (t : ℝ) :=
        Finset.single_le_sum (f := fun m => iterLog m (t : ℝ)) (fun m hm => by linarith [hiter t ht0 m (by have := (Finset.mem_Icc.mp hm).2; omega)]) (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩)
      linarith
  let Tf : Fin N → ℕ := fun n => Classical.choose (hex_n n)
  exact ⟨max T0 (Finset.univ.sup Tf), le_trans hT0 (le_max_left _ _), fun t ht n =>
    Classical.choose_spec (hex_n n) t (le_trans (Finset.le_sup (f := Tf) (Finset.mem_univ n)) (le_trans (le_max_right _ _) ht))⟩

-- General existence of wTilde_m ∈ V_m solving ∑_{n ∈ S_m} β_n exp(-⟨X_n, w⟩) P̄_{m-1}(X_n) = ŵ_m
private lemma exists_wTilde_stage {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ stageM X) (β : Fin N → ℝ) (hβ : ∀ n ∈ stageS X m, 0 < β n) :
    ∃ wm : Euc d,
      stageP X (m - 1) wm = 0 ∧
      stagePbar X m wm = 0 ∧
      ∑ n ∈ stageS X m, (β n * Real.exp (-inner ℝ (X n) wm)) • stagePbar X (m - 1) (X n) = stageW X m := by
  set Sm := stageS X m
  set Xp : Fin N → Euc d := fun n => stagePbar X (m - 1) (X n)
  have hne := (stageM_props hN hsep).2.2.2 (m - 1) (by omega)
  have hp := stage_props hsep hm1 hne
  obtain ⟨α, _, _, hα_pos, hα_eq⟩ := hp.2.2.2.2.1
  let V : Submodule ℝ (Euc d) := Submodule.span ℝ (Xp '' (Sm : Set (Fin N)))
  have hV_eq : V = stageSub X (m - 1) ⊓ (stageSub X m)ᗮ := by
    cases m with
    | zero => omega
    | succ r => exact (stage_Vk_eq_span X r).symm
  have hS_ne : Sm.Nonempty := hp.2.2.2.1
  let F : Euc d → ℝ := fun w => ∑ n ∈ Sm, (β n * Real.exp (-inner ℝ (Xp n) w) + α n * inner ℝ (Xp n) w)
  let gF : Euc d → Euc d := fun w => ∑ n ∈ Sm, (-(β n * Real.exp (-inner ℝ (Xp n) w)) + α n) • Xp n
  have hF_grad : ∀ w : Euc d, HasGradientAt F (gF w) w := fun w => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ n ∈ Sm, HasFDerivAt (fun v : Euc d => β n * Real.exp (-inner ℝ (Xp n) v) + α n * inner ℝ (Xp n) v)
        ((-(β n * Real.exp (-inner ℝ (Xp n) w)) + α n) • innerSL ℝ (Xp n)) w := fun n _ => by
      have hin : HasFDerivAt (fun v : Euc d => inner ℝ (Xp n) v) (innerSL ℝ (Xp n)) w := (innerSL ℝ (Xp n)).hasFDerivAt
      have he : HasFDerivAt (fun v : Euc d => β n * Real.exp (-inner ℝ (Xp n) v)) ((-(β n * Real.exp (-inner ℝ (Xp n) w))) • innerSL ℝ (Xp n)) w := by
        have h1 : HasFDerivAt (fun v : Euc d => Real.exp (-inner ℝ (Xp n) v)) (Real.exp (-inner ℝ (Xp n) w) • -(innerSL ℝ (Xp n))) w :=
          (Real.hasDerivAt_exp _).comp_hasFDerivAt w hin.neg
        have h2 := h1.const_mul (β n)
        have hclm : β n • (Real.exp (-inner ℝ (Xp n) w) • -(innerSL ℝ (Xp n))) = (-(β n * Real.exp (-inner ℝ (Xp n) w))) • innerSL ℝ (Xp n) := by
          apply ContinuousLinearMap.ext; intro v; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
        rwa [hclm] at h2
      have hclm2 : (-(β n * Real.exp (-inner ℝ (Xp n) w))) • innerSL ℝ (Xp n) + α n • innerSL ℝ (Xp n) =
          (-(β n * Real.exp (-inner ℝ (Xp n) w)) + α n) • innerSL ℝ (Xp n) := (add_smul _ _ _).symm
      rw [← hclm2]; exact he.add (hin.const_mul (α n))
    have hsum := HasFDerivAt.fun_sum hterm
    have hdual : InnerProductSpace.toDual ℝ (Euc d) (gF w) = ∑ n ∈ Sm, (-(β n * Real.exp (-inner ℝ (Xp n) w)) + α n) • innerSL ℝ (Xp n) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [InnerProductSpace.toDual_apply_apply, gF, sum_inner, inner_smul_left, RCLike.conj_to_real, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rwa [hdual]
  -- Clean exact coercivity lemma: ∀ a b > 0, ∃ B, ∀ u, B ≤ a*e^{-u} + b*u - (b/2)*|u|!
  have hcoerc_clean : ∀ a b : ℝ, 0 < a → 0 < b → ∃ B : ℝ, ∀ u : ℝ, B + (b / 2) * |u| ≤ a * Real.exp (-u) + b * u := by
    intro a b ha hb
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp ((Filter.Tendsto.const_mul_atTop ha (Real.tendsto_exp_div_pow_atTop 1)).eventually_ge_atTop ((3 / 2) * b))
    set M := max M0 1
    refine ⟨-(3 / 2) * b * M, fun u => ?_⟩
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]; nlinarith [Real.exp_pos (-u), show 0 ≤ M by positivity]
    · push Not at hu; rw [abs_of_neg hu]
      by_cases hs : M ≤ -u
      · have hsp : 0 < -u := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hs)
        have h := hM0 (-u) (le_trans (le_max_left _ _) hs); simp only [pow_one] at h
        have hmul' : (3 / 2) * b * (-u) ≤ a * Real.exp (-u) := by
          have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hsp)
          rw [mul_assoc a, div_mul_cancel₀ _ (ne_of_gt hsp)] at h1; exact h1
        have hM_nn : 0 ≤ (3 / 2) * b * M := by positivity
        linarith only [hmul', hM_nn]
      · nlinarith [Real.exp_pos (-u)]
  have hper_n : ∀ n : Fin N, ∃ Bn : ℝ, n ∈ Sm → ∀ u : ℝ, Bn + (α n / 2) * |u| ≤ β n * Real.exp (-u) + α n * u := fun n => by
    by_cases hn : n ∈ Sm
    · obtain ⟨Bn, hBn⟩ := hcoerc_clean (β n) (α n) (hβ n hn) (hα_pos n hn)
      exact ⟨Bn, fun _ => hBn⟩
    · exact ⟨0, fun h => absurd h hn⟩
  let Bf : Fin N → ℝ := fun n => Classical.choose (hper_n n)
  set Btot := ∑ n ∈ Sm, Bf n
  set αmin := Sm.inf' hS_ne α
  have hαmin : 0 < αmin := (Finset.lt_inf'_iff hS_ne).mpr hα_pos
  obtain ⟨cV, hcV, hVle⟩ := norm_proj_equiv_finset Xp Sm
  have hF_lb : ∀ w ∈ V, Btot + (αmin * cV / 2) * ‖w‖ ≤ F w := fun w hw => by
    have h1 : Btot + (αmin / 2) * ∑ n ∈ Sm, |inner ℝ (Xp n) w| ≤ F w := by
      simp only [Btot, F, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro n hn
      have hmin_le : αmin ≤ α n := Finset.inf'_le _ hn
      nlinarith [Classical.choose_spec (hper_n n) hn (inner ℝ (Xp n) w), abs_nonneg (inner ℝ (Xp n) w)]
    have h2 : cV * ‖w‖ ≤ ∑ n ∈ Sm, |inner ℝ (Xp n) w| := by
      have hv := hVle w
      change cV * ‖projVec V w‖ ≤ ∑ n ∈ Sm, |inner ℝ (Xp n) w| at hv
      rwa [projVec_self V hw] at hv
    nlinarith
  set R := max 1 ((F 0 - Btot + 1) / (αmin * cV / 2))
  let K : Set (Euc d) := {w ∈ V | ‖w‖ ≤ R}
  have hKcomp : IsCompact K := IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc d) R)
    ((Submodule.isClosed_of_finiteDimensional V).inter (isClosed_le (continuous_norm : Continuous (fun w : Euc d => ‖w‖)) continuous_const))
    (fun w hw => by change w ∈ Metric.closedBall 0 R; rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2)
  have hF_cont : Continuous F := continuous_sum_finset Sm (fun n _ =>
    (continuous_const.mul (Real.continuous_exp.comp (innerSL ℝ (Xp n)).continuous.neg)).add (continuous_const.mul (innerSL ℝ (Xp n)).continuous))
  obtain ⟨wm, hwmK, hmin⟩ := hKcomp.exists_isMinOn ⟨0, V.zero_mem, by rw [norm_zero]; exact le_trans zero_le_one (le_max_left _ _)⟩ hF_cont.continuousOn
  have hglobal : ∀ w ∈ V, F wm ≤ F w := fun w hw => by
    by_cases hle : ‖w‖ ≤ R
    · exact hmin ⟨hw, hle⟩
    · have hgt : (F 0 - Btot + 1) / (αmin * cV / 2) < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hle)
      have hmul := (div_lt_iff₀ (show 0 < αmin * cV / 2 by positivity)).mp hgt
      exact le_trans (hmin ⟨V.zero_mem, by rw [norm_zero]; exact le_trans zero_le_one (le_max_left _ _)⟩) (by linarith [hF_lb w hw])
  have hgF_mem : gF wm ∈ V := V.sum_mem (fun n hn => V.smul_mem _ (Submodule.subset_span ⟨n, hn, rfl⟩))
  have hgF_zero : gF wm = 0 := by
    have hdir : ∀ v ∈ V, inner ℝ (gF wm) v = 0 := fun v hv => by
      have hline : HasDerivAt (fun s : ℝ => wm + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add wm
      have hL : HasFDerivAt F (InnerProductSpace.toDual ℝ (Euc d) (gF wm)) (wm + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact (hF_grad wm).hasFDerivAt
      have hg := hL.comp_hasDerivAt (0 : ℝ) hline
      have hval : InnerProductSpace.toDual ℝ (Euc d) (gF wm) v = inner ℝ (gF wm) v :=
        InnerProductSpace.toDual_apply_apply
      rw [hval] at hg
      have hloc : IsLocalMin (fun s : ℝ => F (wm + s • v)) 0 := Filter.Eventually.of_forall (fun s => by
        change F (wm + (0 : ℝ) • v) ≤ F (wm + s • v); rw [zero_smul, add_zero]
        exact hglobal (wm + s • v) (V.add_mem hwmK.1 (V.smul_mem s hv)))
      exact hloc.hasDerivAt_eq_zero hg
    exact inner_self_eq_zero.mp (hdir (gF wm) hgF_mem)
  have hcons : stageP X (m - 1) wm = 0 ∧ stagePbar X m wm = 0 :=
    (stage_constraint_iff X hm1 wm).mpr (by
      have hm_in : wm ∈ stageSub X (m - 1) ⊓ (stageSub X m)ᗮ := by
        have := hwmK.1; rwa [hV_eq] at this
      exact hm_in)
  have hsol : ∑ n ∈ Sm, (β n * Real.exp (-inner ℝ (X n) wm)) • Xp n = stageW X m := by
    have h1 : gF wm = stageW X m - ∑ n ∈ Sm, (β n * Real.exp (-inner ℝ (Xp n) wm)) • Xp n := by
      simp only [gF, add_smul, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib]
      rw [show (∑ n ∈ Sm, α n • Xp n) = stageW X m from hα_eq.symm]; abel
    rw [hgF_zero] at h1
    have h2 : ∑ n ∈ Sm, (β n * Real.exp (-inner ℝ (Xp n) wm)) • Xp n = stageW X m := (sub_eq_zero.mp h1.symm).symm
    have hwm_sub : wm ∈ stageSub X (m - 1) := by
      have hm_in : wm ∈ stageSub X (m - 1) ⊓ (stageSub X m)ᗮ := by
        have := hwmK.1; rwa [hV_eq] at this
      exact hm_in.1
    have hEq_ip : ∀ n : Fin N, inner ℝ (Xp n) wm = inner ℝ (X n) wm := fun n => by
      simp only [Xp, stagePbar]
      rw [projVec_inner_eq_left, projVec_self _ hwm_sub]
    simpa only [hEq_ip] using h2
  exact ⟨wm, hcons.1, hcons.2, hsol⟩

-- Iterated-log product f_m(x) = ∏_{r=0}^{m-1} (iterLog r x)^{-1} and derivatives
private noncomputable def iterLogProd (m : ℕ) (x : ℝ) : ℝ :=
  ∏ r ∈ Finset.range m, (iterLog r x)⁻¹

private lemma iterLog_deriv {m : ℕ} {x : ℝ} (hpos : ∀ r : ℕ, r < m → 0 < iterLog r x) :
    HasDerivAt (iterLog m) (iterLogProd m x) x := by
  induction m with
  | zero =>
    have h0 : iterLog 0 = id := rfl
    have hp0 : iterLogProd 0 x = 1 := by simp [iterLogProd]
    rw [h0, hp0]; exact hasDerivAt_id x
  | succ m ih =>
    have hm_pos : 0 < iterLog m x := hpos m (Nat.lt_succ_self m)
    have hprev := ih (fun r hr => hpos r (Nat.lt_succ_of_lt hr))
    have hlog : HasDerivAt (Real.log ∘ iterLog m) ((iterLog m x)⁻¹ * iterLogProd m x) x :=
      (Real.hasDerivAt_log (ne_of_gt hm_pos)).comp x hprev
    have heq : (iterLog m x)⁻¹ * iterLogProd m x = iterLogProd (m + 1) x := by
      simp only [iterLogProd, Finset.prod_range_succ]; ring
    rw [show iterLog (m + 1) = Real.log ∘ iterLog m from funext (iterLog_succ_eq m)]
    exact heq ▸ hlog

private lemma iterLogProd_deriv {m : ℕ} {x : ℝ} (hpos : ∀ r : ℕ, r < m → 0 < iterLog r x) :
    HasDerivAt (iterLogProd m) (-iterLogProd m x * ∑ r ∈ Finset.range m, iterLogProd (r + 1) x) x := by
  induction m with
  | zero =>
    have h0 : iterLogProd 0 = fun _ : ℝ => (1 : ℝ) := funext (fun _ => by simp [iterLogProd])
    rw [h0]; simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hm_pos : 0 < iterLog m x := hpos m (Nat.lt_succ_self m)
    have hprev := ih (fun r hr => hpos r (Nat.lt_succ_of_lt hr))
    have hd_m := iterLog_deriv (fun r hr => hpos r (Nat.lt_succ_of_lt hr))
    have hinv : HasDerivAt (fun t : ℝ => (iterLog m t)⁻¹) (-(iterLogProd m x) / (iterLog m x) ^ 2) x :=
      hd_m.inv (ne_of_gt hm_pos)
    have hprod := hprev.mul hinv
    have hsucc : ∀ k : ℕ, iterLogProd (k + 1) x = iterLogProd k x * (iterLog k x)⁻¹ := fun k => by
      simp only [iterLogProd, Finset.prod_range_succ]
    have hval : (-iterLogProd m x * ∑ r ∈ Finset.range m, iterLogProd (r + 1) x) * (iterLog m x)⁻¹ +
        iterLogProd m x * (-(iterLogProd m x) / (iterLog m x) ^ 2) =
        -iterLogProd (m + 1) x * ∑ r ∈ Finset.range (m + 1), iterLogProd (r + 1) x := by
      rw [Finset.sum_range_succ, hsucc m]; field_simp [ne_of_gt hm_pos]; ring
    have hfn : iterLogProd (m + 1) = fun t => iterLogProd m t * (iterLog m t)⁻¹ := by
      funext t; simp only [iterLogProd, Finset.prod_range_succ]
    have hprod' : HasDerivAt (fun t => iterLogProd m t * (iterLog m t)⁻¹)
        (-iterLogProd (m + 1) x * ∑ r ∈ Finset.range (m + 1), iterLogProd (r + 1) x) x :=
      hval ▸ hprod
    exact hprod'.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hfn))

private lemma iterLog_mono_ge1 {m : ℕ} {x y : ℝ} (hxy : x ≤ y) (hge : ∀ r : ℕ, r < m → 1 ≤ iterLog r x) :
    iterLog m x ≤ iterLog m y := by
  induction m with
  | zero => simpa [iterLog] using hxy
  | succ m ih =>
    have h1 := ih (fun r hr => hge r (Nat.lt_succ_of_lt hr))
    have hpos : 0 < iterLog m x := by linarith [hge m (Nat.lt_succ_self m)]
    rw [iterLog_succ_eq, iterLog_succ_eq]; exact Real.log_le_log hpos h1

private lemma iterLogProd_anti {m : ℕ} {x y : ℝ} (hxy : x ≤ y) (hge : ∀ r : ℕ, r < m → 1 ≤ iterLog r x) :
    0 < iterLogProd m y ∧ iterLogProd m y ≤ iterLogProd m x := by
  have hle_r : ∀ r ∈ Finset.range m, 0 < iterLog r x ∧ iterLog r x ≤ iterLog r y := fun r hr =>
    ⟨by linarith [hge r (Finset.mem_range.mp hr)], iterLog_mono_ge1 hxy (fun j hj => hge j (lt_trans hj (Finset.mem_range.mp hr)))⟩
  refine ⟨Finset.prod_pos (fun r hr => inv_pos.mpr (lt_of_lt_of_le (hle_r r hr).1 (hle_r r hr).2)), ?_⟩
  exact finset_prod_le_prod_r _ (fun r hr => inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le (hle_r r hr).1 (hle_r r hr).2)))
    (fun r hr => inv_anti₀ (hle_r r hr).1 (hle_r r hr).2)

private lemma iterLogProd_le_inv {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hge : ∀ r : ℕ, r < m → 1 ≤ iterLog r x) :
    iterLogProd m x ≤ x⁻¹ := by
  have hsplit : iterLogProd m x = x⁻¹ * ∏ r ∈ Finset.Ico 1 m, (iterLog r x)⁻¹ := by
    simp only [iterLogProd]
    have hu : Finset.range m = insert 0 (Finset.Ico 1 m) := by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hu, Finset.prod_insert (by simp)]; simp [iterLog]
  rw [hsplit]
  have hp : ∏ r ∈ Finset.Ico 1 m, (iterLog r x)⁻¹ ≤ 1 :=
    finset_prod_le_one_r _ (fun r hr => inv_nonneg.mpr (by linarith [hge r (Finset.mem_Ico.mp hr).2]))
      (fun r hr => inv_le_one_of_one_le₀ (hge r (Finset.mem_Ico.mp hr).2))
  have hx : 0 ≤ x⁻¹ := inv_nonneg.mpr (by have := hge 0 (by omega); simp [iterLog] at this; linarith)
  calc x⁻¹ * ∏ r ∈ Finset.Ico 1 m, (iterLog r x)⁻¹ ≤ x⁻¹ * 1 := mul_le_mul_of_nonneg_left hp hx
    _ = x⁻¹ := mul_one _

private lemma iterLog_diff_bound {m : ℕ} (hm : 1 ≤ m) {t : ℕ}
    (hge : ∀ r : ℕ, r ≤ m → 1 ≤ iterLog r (t : ℝ)) :
    |iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ) - iterLogProd m (t : ℝ)| ≤ (m : ℝ) * ((t : ℝ) ^ (-2 : ℝ)) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by simpa [iterLog] using hge 0 (Nat.zero_le m)
  have htp : (0 : ℝ) < (t : ℝ) := by linarith
  have hpos_on : ∀ s : ℝ, (t : ℝ) ≤ s → ∀ r : ℕ, r ≤ m → 1 ≤ iterLog r s := fun s hs r hr =>
    le_trans (hge r hr) (iterLog_mono_ge1 hs (fun j hj => hge j (le_trans (le_of_lt hj) hr)))
  obtain ⟨ξ, ⟨hξ_l, hξ_r⟩, hslope1⟩ := exists_hasDerivAt_eq_slope (iterLog m) (iterLogProd m)
    (show (t : ℝ) < ((t + 1 : ℕ) : ℝ) by push_cast; linarith)
    (fun s hs => (iterLog_deriv (fun r hr => by linarith [hpos_on s hs.1 r (le_of_lt hr)])).continuousAt.continuousWithinAt)
    (fun s hs => iterLog_deriv (fun r hr => by linarith [hpos_on s (le_of_lt hs.1) r (le_of_lt hr)]))
  have hdiff1 : iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ) = iterLogProd m ξ := by
    have : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
    rw [this, div_one] at hslope1; exact hslope1.symm
  rw [hdiff1]
  obtain ⟨ζ, ⟨hζ_l, hζ_r⟩, hslope2⟩ := exists_hasDerivAt_eq_slope (iterLogProd m)
    (fun s => -iterLogProd m s * ∑ r ∈ Finset.range m, iterLogProd (r + 1) s) hξ_l
    (fun s hs => (iterLogProd_deriv (fun r hr => by linarith [hpos_on s hs.1 r (le_of_lt hr)])).continuousAt.continuousWithinAt)
    (fun s hs => iterLogProd_deriv (fun r hr => by linarith [hpos_on s (le_of_lt hs.1) r (le_of_lt hr)]))
  have hdiff2 : iterLogProd m ξ - iterLogProd m (t : ℝ) =
      (-iterLogProd m ζ * ∑ r ∈ Finset.range m, iterLogProd (r + 1) ζ) * (ξ - (t : ℝ)) := by
    have := (eq_div_iff (show ξ - (t : ℝ) ≠ 0 by linarith)).mp hslope2; linarith
  rw [hdiff2, abs_mul, abs_of_pos (by linarith : 0 < ξ - (t : ℝ)), abs_mul, abs_neg]
  have hζ_ge : ∀ r : ℕ, r ≤ m → 1 ≤ iterLog r ζ := hpos_on ζ (le_of_lt hζ_l)
  have hf_le : iterLogProd m ζ ≤ (t : ℝ)⁻¹ :=
    le_trans (iterLogProd_le_inv hm (fun r hr => hζ_ge r (le_of_lt hr))) (inv_anti₀ htp (by linarith))
  have hf_pos : 0 < iterLogProd m ζ := (iterLogProd_anti le_rfl (fun r hr => hζ_ge r (le_of_lt hr))).1
  have hsum_le : ∑ r ∈ Finset.range m, iterLogProd (r + 1) ζ ≤ (m : ℝ) * (t : ℝ)⁻¹ := by
    calc _ ≤ ∑ _r ∈ Finset.range m, (t : ℝ)⁻¹ := Finset.sum_le_sum (fun r hr =>
            le_trans (iterLogProd_le_inv (Nat.succ_pos r) (fun j hj => hζ_ge j (by have := Finset.mem_range.mp hr; omega))) (inv_anti₀ htp (by linarith)))
      _ = (m : ℝ) * (t : ℝ)⁻¹ := by simp
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range m, iterLogProd (r + 1) ζ :=
    Finset.sum_nonneg (fun r hr => le_of_lt (iterLogProd_anti le_rfl (fun j hj => hζ_ge j (by have := Finset.mem_range.mp hr; omega))).1)
  have hpow2 : (t : ℝ)⁻¹ * (t : ℝ)⁻¹ = (t : ℝ) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, ← inv_pow]; ring
  rw [abs_of_pos hf_pos, abs_of_nonneg hsum_nn]
  have hξ_le1 : ξ - (t : ℝ) ≤ 1 := by push_cast at hξ_r; linarith
  calc iterLogProd m ζ * (∑ r ∈ Finset.range m, iterLogProd (r + 1) ζ) * (ξ - (t : ℝ))
      ≤ (t : ℝ)⁻¹ * ((m : ℝ) * (t : ℝ)⁻¹) * 1 := by gcongr
    _ = (m : ℝ) * (t : ℝ) ^ (-2 : ℝ) := by rw [mul_one, ← hpow2]; ring

-- Tail-product g_{k,m}(x) = (∏_{r=k}^{m-1} iterLog r x)^{-1}, difference is summable!
private noncomputable def iterLogTail (k m : ℕ) (x : ℝ) : ℝ :=
  (∏ r ∈ Finset.Ico k m, iterLog r x)⁻¹

private lemma iterLogTail_deriv {k m : ℕ} (hkm : k < m) {x : ℝ} (hpos : ∀ r : ℕ, r < m → 0 < iterLog r x) :
    HasDerivAt (iterLogTail k m) (-iterLogTail k m x * ∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) x) x := by
  have hprod_d : HasDerivAt (fun t : ℝ => ∏ r ∈ Finset.Ico k m, iterLog r t)
      (∑ r ∈ Finset.Ico k m, (∏ j ∈ (Finset.Ico k m).erase r, iterLog j x) * iterLogProd r x) x :=
    hasDerivAt_finset_prod_r (f := fun r t => iterLog r t) (f' := fun r => iterLogProd r x) (Finset.Ico k m)
      (fun r hr => iterLog_deriv (fun j hj => hpos j (lt_trans hj (Finset.mem_Ico.mp hr).2)))
  have hP_pos : 0 < ∏ r ∈ Finset.Ico k m, iterLog r x := Finset.prod_pos (fun r hr => hpos r (Finset.mem_Ico.mp hr).2)
  have hinv := hprod_d.inv (ne_of_gt hP_pos)
  have hval : -(∑ r ∈ Finset.Ico k m, (∏ j ∈ (Finset.Ico k m).erase r, iterLog j x) * iterLogProd r x) /
      (∏ r ∈ Finset.Ico k m, iterLog r x) ^ 2 =
      -iterLogTail k m x * ∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) x := by
    have hterm : ∀ r ∈ Finset.Ico k m,
        (∏ j ∈ (Finset.Ico k m).erase r, iterLog j x) * iterLogProd r x =
        (∏ j ∈ Finset.Ico k m, iterLog j x) * iterLogProd (r + 1) x := fun r hr => by
      have hrp : iterLog r x ≠ 0 := ne_of_gt (hpos r (Finset.mem_Ico.mp hr).2)
      have hsucc : iterLogProd (r + 1) x = iterLogProd r x * (iterLog r x)⁻¹ := by simp only [iterLogProd, Finset.prod_range_succ]
      rw [hsucc, ← Finset.mul_prod_erase (Finset.Ico k m) (fun j => iterLog j x) hr]; field_simp [hrp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; simp only [iterLogTail]; field_simp [ne_of_gt hP_pos]
  exact hval ▸ hinv

private lemma iterLogTail_diff_bound {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) {t : ℕ}
    (hge : ∀ r : ℕ, r ≤ m → 1 ≤ iterLog r (t : ℝ)) :
    |iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ)| ≤
      (m : ℝ) * iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ) := by
  have hpos_on : ∀ s : ℝ, (t : ℝ) ≤ s → ∀ r : ℕ, r ≤ m → 1 ≤ iterLog r s := fun s hs r hr =>
    le_trans (hge r hr) (iterLog_mono_ge1 hs (fun j hj => hge j (le_trans (le_of_lt hj) hr)))
  obtain ⟨ξ, ⟨hξ_l, hξ_r⟩, hslope⟩ := exists_hasDerivAt_eq_slope (iterLogTail k m)
    (fun s => -iterLogTail k m s * ∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) s)
    (show (t : ℝ) < ((t + 1 : ℕ) : ℝ) by push_cast; linarith)
    (fun s hs => (iterLogTail_deriv hkm (fun r hr => by linarith [hpos_on s hs.1 r (le_of_lt hr)])).continuousAt.continuousWithinAt)
    (fun s hs => iterLogTail_deriv hkm (fun r hr => by linarith [hpos_on s (le_of_lt hs.1) r (le_of_lt hr)]))
  have hdiff : iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ) =
      -iterLogTail k m ξ * ∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) ξ := by
    have : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
    rw [this, div_one] at hslope; exact hslope.symm
  rw [hdiff, abs_mul, abs_neg]
  have hξ_ge : ∀ r : ℕ, r ≤ m → 1 ≤ iterLog r ξ := hpos_on ξ (le_of_lt hξ_l)
  have htail_le : iterLogTail k m ξ ≤ (iterLog k (t : ℝ))⁻¹ := by
    simp only [iterLogTail]
    have hk_le : iterLog k (t : ℝ) ≤ iterLog k ξ := iterLog_mono_ge1 (le_of_lt hξ_l) (fun j hj => hge j (by omega))
    have hprod_ge : iterLog k ξ ≤ ∏ r ∈ Finset.Ico k m, iterLog r ξ :=
      calc iterLog k ξ = iterLog k ξ * 1 := (mul_one _).symm
        _ ≤ iterLog k ξ * ∏ r ∈ (Finset.Ico k m).erase k, iterLog r ξ :=
            mul_le_mul_of_nonneg_left (finset_one_le_prod_r _ (fun r hr => hξ_ge r (by have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hr)).2; omega))) (by linarith [hξ_ge k (le_of_lt hkm)])
        _ = ∏ r ∈ Finset.Ico k m, iterLog r ξ := Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hkm⟩)
    exact inv_anti₀ (by linarith [hge k (le_of_lt hkm)]) (le_trans hk_le hprod_ge)
  have htail_pos : 0 < iterLogTail k m ξ := inv_pos.mpr (Finset.prod_pos (fun r hr => by linarith [hξ_ge r (le_of_lt (Finset.mem_Ico.mp hr).2)]))
  have hterm_le : ∀ r ∈ Finset.Ico k m, iterLogProd (r + 1) ξ ≤ iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹ := fun r hr => by
    have hr' := Finset.mem_Ico.mp hr
    have h1 : iterLogProd (r + 1) ξ ≤ iterLogProd (k + 1) ξ := by
      have heq : iterLogProd (r + 1) ξ = iterLogProd (k + 1) ξ * ∏ j ∈ Finset.Ico (k + 1) (r + 1), (iterLog j ξ)⁻¹ := by
        simp only [iterLogProd]
        rw [← Finset.prod_union (Finset.disjoint_left.mpr (fun j h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega))]
        congr 1; ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [heq]
      have hp : ∏ j ∈ Finset.Ico (k + 1) (r + 1), (iterLog j ξ)⁻¹ ≤ 1 :=
        finset_prod_le_one_r _ (fun j hj => inv_nonneg.mpr (by linarith [hξ_ge j (by have := (Finset.mem_Ico.mp hj).2; omega)]))
          (fun j hj => inv_le_one_of_one_le₀ (hξ_ge j (by have := (Finset.mem_Ico.mp hj).2; omega)))
      exact mul_le_of_le_one_right (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hξ_ge j (by omega))).1) hp
    have h2 : iterLogProd (k + 1) ξ ≤ iterLogProd (k + 1) (t : ℝ) :=
      (iterLogProd_anti (le_of_lt hξ_l) (fun j hj => hge j (by omega))).2
    have h3 : iterLogProd (k + 1) (t : ℝ) = iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹ := by
      simp only [iterLogProd, Finset.prod_range_succ]
    linarith
  have hsum_le : ∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) ξ ≤ (m : ℝ) * (iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹) := by
    calc _ ≤ ∑ _r ∈ Finset.Ico k m, iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹ := Finset.sum_le_sum hterm_le
      _ = ((Finset.Ico k m).card : ℝ) * (iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹) := by simp
      _ ≤ (m : ℝ) * (iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge j (by omega))).1) (inv_nonneg.mpr (by linarith [hge k (le_of_lt hkm)])))
          exact_mod_cast (show (Finset.Ico k m).card ≤ m by rw [Nat.card_Ico]; omega)
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) ξ :=
    Finset.sum_nonneg (fun r hr => le_of_lt (iterLogProd_anti le_rfl (fun j hj => hξ_ge j (by have := (Finset.mem_Ico.mp hr).2; omega))).1)
  have hpow : (iterLog k (t : ℝ))⁻¹ * (iterLog k (t : ℝ))⁻¹ = (iterLog k (t : ℝ)) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith [hge k (le_of_lt hkm)]), Real.rpow_natCast, ← inv_pow]; ring
  rw [abs_of_pos htail_pos, abs_of_nonneg hsum_nn]
  calc iterLogTail k m ξ * (∑ r ∈ Finset.Ico k m, iterLogProd (r + 1) ξ)
      ≤ (iterLog k (t : ℝ))⁻¹ * ((m : ℝ) * (iterLogProd k (t : ℝ) * (iterLog k (t : ℝ))⁻¹)) :=
          mul_le_mul htail_le hsum_le hsum_nn (inv_nonneg.mpr (by linarith [hge k (le_of_lt hkm)]))
    _ = (m : ℝ) * iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ) := by rw [← hpow]; ring

-- Convenience wrappers around prove_claim_15 (Lemma 16)
private lemma summable_iterLog_at {M : ℕ} (ν : Fin (M + 1) → ℝ) (m0 : Fin (M + 1))
    (h1 : ∀ r : Fin (M + 1), r < m0 → ν r = 1) (h2 : 1 < ν m0) :
    ∃ T : ℕ, Summable (fun t : ℕ => if T ≤ t then ∏ r : Fin (M + 1), (iterLog r.1 (t : ℝ)) ^ (-ν r) else 0) := by
  obtain ⟨T, hT⟩ := prove_claim_15 M ν m0 h1 h2
  refine ⟨T, ?_⟩
  rw [← summable_nat_add_iff T]
  refine hT.congr (fun k => ?_)
  simp [show T ≤ k + T by omega]

private lemma summable_iterLogProd_rpow {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ) :
    ∃ T : ℕ, Summable (fun t : ℕ => if T ≤ t then (iterLogProd m (t : ℝ)) ^ (1 + μ) else 0) := by
  obtain ⟨T, _, hT⟩ := iterLog_nonneg_all m
  refine ⟨T, Summable.of_nonneg_of_le (fun t => by
    split_ifs with h
    · exact Real.rpow_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hT t h j (le_of_lt hj))).1) _
    · exact le_rfl) (fun t => ?_) (Real.summable_nat_rpow.mpr (by linarith : -(1 + μ) < -1))⟩
  split_ifs with h
  · have hge := hT t h
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by simpa [iterLog] using hge 0 (Nat.zero_le m)
    have htp : (0 : ℝ) < (t : ℝ) := by linarith
    calc (iterLogProd m (t : ℝ)) ^ (1 + μ)
        ≤ ((t : ℝ)⁻¹) ^ (1 + μ) := Real.rpow_le_rpow (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge j (le_of_lt hj))).1)
            (iterLogProd_le_inv hm (fun j hj => hge j (le_of_lt hj))) (by linarith)
      _ = (t : ℝ) ^ (-(1 + μ)) := by rw [← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt htp)]; congr 1; ring
  · exact Real.rpow_nonneg (Nat.cast_nonneg t) _

private lemma summable_iterLogProd_theta {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 1 < θ) :
    ∃ T : ℕ, Summable (fun t : ℕ => if T ≤ t then iterLogProd (m - 1) (t : ℝ) * (iterLog (m - 1) (t : ℝ)) ^ (-θ) else 0) := by
  let ν : Fin (m - 1 + 1) → ℝ := fun r => if r.1 < m - 1 then 1 else θ
  let m0 : Fin (m - 1 + 1) := ⟨m - 1, Nat.lt_succ_self _⟩
  obtain ⟨T1, hT1⟩ := prove_claim_15 (m - 1) ν m0
    (fun r hr => by simp [ν, show r.1 < m - 1 from hr])
    (by simp [ν, m0, hθ])
  obtain ⟨T2, _, hT2⟩ := iterLog_nonneg_all m
  set T := max T1 T2
  have hT1_le : T1 ≤ T := le_max_left _ _
  refine ⟨T, ?_⟩
  rw [← summable_nat_add_iff T]
  have hsh : Summable (fun k : ℕ => ∏ r : Fin (m - 1 + 1), (iterLog r.1 ((k + T : ℕ) : ℝ)) ^ (-ν r)) := by
    have := hT1.comp_injective (fun a b (h : a + (T - T1) = b + (T - T1)) => by omega)
    exact this.congr (fun k => by dsimp only [Function.comp_def]; rw [Nat.add_assoc, Nat.sub_add_cancel hT1_le])
  refine hsh.congr (fun k => ?_)
  have hge := hT2 (k + T) (by omega)
  simp only [show T ≤ k + T by omega, ↓reduceIte]
  have hm_eq : m - 1 + 1 = m := by omega
  have hk_in : (⟨m - 1, by omega⟩ : Fin (m - 1 + 1)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ hk_in]
  rw [show (iterLog (m - 1) ((k + T : ℕ) : ℝ)) ^ (-ν ⟨m - 1, by omega⟩) = (iterLog (m - 1) ((k + T : ℕ) : ℝ)) ^ (-θ) by simp [ν]]
  rw [mul_comm]; congr 1
  simp only [iterLogProd]
  refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
  · intro r hr; have hne : r.1 ≠ m - 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h); exact Finset.mem_range.mpr (by have := r.2; omega)
  · intro a _ b _ h; exact Fin.ext h
  · intro r hr; exact ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; have := Finset.mem_range.mp hr; omega, Finset.mem_univ _⟩, rfl⟩
  · intro r hr; have hne : r.1 ≠ m - 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    simp [ν, show r.1 < m - 1 by have := r.2; omega, Real.rpow_neg_one]

-- Note: clean up summable_iterLogProd_sq via the exact same summable_nat_add_iff shift (zero negative-log issues!).
private lemma summable_iterLogProd_sq_clean {k l : ℕ} (hl : l ≤ k) :
    ∃ T : ℕ, Summable (fun t : ℕ => if T ≤ t then iterLogProd k (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ) else 0) := by
  let ν : Fin (k + 1) → ℝ := fun r => if r.1 < l then 1 else if r.1 = l then (if l < k then 3 else 2) else if r.1 < k then 1 else 0
  let m0 : Fin (k + 1) := ⟨l, by omega⟩
  obtain ⟨T1, hT1⟩ := prove_claim_15 k ν m0
    (fun r hr => by have : r.1 < l := hr; simp [ν, this])
    (by simp only [ν, m0, lt_irrefl, ↓reduceIte]; split_ifs <;> norm_num)
  obtain ⟨T2, _, hT2⟩ := iterLog_nonneg_all k
  set T := max T1 T2
  have hT1_le : T1 ≤ T := le_max_left _ _
  refine ⟨T, ?_⟩
  rw [← summable_nat_add_iff T]
  have hsh : Summable (fun j : ℕ => ∏ r : Fin (k + 1), (iterLog r.1 ((j + T : ℕ) : ℝ)) ^ (-ν r)) := by
    have := hT1.comp_injective (fun a b (h : a + (T - T1) = b + (T - T1)) => by omega)
    exact this.congr (fun j => by dsimp only [Function.comp_def]; rw [Nat.add_assoc, Nat.sub_add_cancel hT1_le])
  refine hsh.congr (fun j => ?_)
  set t := j + T
  have hge := hT2 t (by omega)
  simp only [show T ≤ t by omega, ↓reduceIte]
  have hpos_l : 0 < iterLog l (t : ℝ) := by linarith [hge l hl]
  by_cases hlt : l < k
  · have hl_in : (⟨l, by omega⟩ : Fin (k + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hl_in,
      show (iterLog l (t : ℝ)) ^ (-ν ⟨l, by omega⟩) = (iterLog l (t : ℝ))⁻¹ * (iterLog l (t : ℝ)) ^ (-2 : ℝ) by
        simp only [ν, lt_irrefl, ↓reduceIte, hlt, ← Real.rpow_neg_one, ← Real.rpow_add hpos_l]; norm_num]
    have hrest : ∏ r ∈ Finset.univ.erase (⟨l, by omega⟩ : Fin (k + 1)), (iterLog r.1 (t : ℝ)) ^ (-ν r) =
        ∏ r ∈ (Finset.range k).erase l, (iterLog r (t : ℝ))⁻¹ := by
      have hk_in : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ Finset.univ.erase ⟨l, by omega⟩ :=
        Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hk_in, show (iterLog k (t : ℝ)) ^ (-ν ⟨k, Nat.lt_succ_self k⟩) = 1 by
        simp [ν, show ¬ k < l by omega, show k ≠ l by omega], one_mul]
      refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r hr
        have h1 : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have h2 : r.1 ≠ l := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1 (Fin.ext h)
        exact Finset.mem_erase.mpr ⟨h2, Finset.mem_range.mpr (by have := r.2; omega)⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro r hr; have hr' := Finset.mem_erase.mp hr
        have hlt_k := Finset.mem_range.mp hr'.2
        exact ⟨⟨r, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_erase.mpr ⟨fun h => hr'.1 (congrArg Fin.val h), Finset.mem_univ _⟩⟩, rfl⟩
      · intro r hr
        have h1 : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have h2 : r.1 ≠ l := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1 (Fin.ext h)
        have hrk : r.1 < k := by have := r.2; omega
        by_cases hrl : r.1 < l <;> simp [ν, hrl, h2, hrk, Real.rpow_neg_one]
    rw [hrest]
    have hmul : (iterLog l (t : ℝ))⁻¹ * (iterLog l (t : ℝ)) ^ (-2 : ℝ) *
          ∏ r ∈ (Finset.range k).erase l, (iterLog r (t : ℝ))⁻¹ =
        ((iterLog l (t : ℝ))⁻¹ * ∏ r ∈ (Finset.range k).erase l, (iterLog r (t : ℝ))⁻¹) *
          (iterLog l (t : ℝ)) ^ (-2 : ℝ) := by ring
    rw [hmul, Finset.mul_prod_erase (Finset.range k) (fun r => (iterLog r (t : ℝ))⁻¹) (Finset.mem_range.mpr hlt)]; rfl
  · have he : l = k := by omega
    subst l
    have hk_in : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hk_in,
      show (iterLog k (t : ℝ)) ^ (-ν ⟨k, Nat.lt_succ_self k⟩) = (iterLog k (t : ℝ)) ^ (-2 : ℝ) by simp [ν],
      mul_comm]
    congr 1; simp only [iterLogProd]
    refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr; have hne : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h); exact Finset.mem_range.mpr (by have := r.2; omega)
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr; exact ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; have := Finset.mem_range.mp hr; omega, Finset.mem_univ _⟩, rfl⟩
    · intro r hr; have hne : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [ν, show r.1 < k by have := r.2; omega, Real.rpow_neg_one]

private lemma summable_iterLogProd_mix {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) :
    ∃ T : ℕ, Summable (fun t : ℕ => if T ≤ t then iterLogProd k (t : ℝ) * (iterLog l (t : ℝ))⁻¹ else 0) := by
  obtain ⟨T1, hT1⟩ := summable_iterLogProd_sq_clean (k := k) (l := l) (le_of_lt hlk)
  -- Wait: for l < k, f_k(t) * (iterLog l t)^{-1} has ν(l) = 2 > 1, NOT 3!
  let ν : Fin (k + 1) → ℝ := fun r => if r.1 < l then 1 else if r.1 = l then 2 else if r.1 < k then 1 else 0
  let m0 : Fin (k + 1) := ⟨l, by omega⟩
  obtain ⟨T0, hT0⟩ := prove_claim_15 k ν m0
    (fun r hr => by simp [ν, show r.1 < l from hr])
    (by simp [ν, m0])
  obtain ⟨T2, _, hT2⟩ := iterLog_nonneg_all k
  set T := max T0 T2
  have hT0_le : T0 ≤ T := le_max_left _ _
  refine ⟨T, ?_⟩
  rw [← summable_nat_add_iff T]
  have hsh : Summable (fun j : ℕ => ∏ r : Fin (k + 1), (iterLog r.1 ((j + T : ℕ) : ℝ)) ^ (-ν r)) := by
    have := hT0.comp_injective (fun a b (h : a + (T - T0) = b + (T - T0)) => by omega)
    exact this.congr (fun j => by dsimp only [Function.comp_def]; rw [Nat.add_assoc, Nat.sub_add_cancel hT0_le])
  refine hsh.congr (fun j => ?_)
  set t := j + T
  have hge := hT2 t (by omega)
  have hpos_l : 0 < iterLog l (t : ℝ) := by linarith [hge l (le_of_lt hlk)]
  simp only [show T ≤ t by omega, ↓reduceIte]
  have hl_in : (⟨l, by omega⟩ : Fin (k + 1)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ hl_in,
    show (iterLog l (t : ℝ)) ^ (-ν ⟨l, by omega⟩) = (iterLog l (t : ℝ))⁻¹ * (iterLog l (t : ℝ))⁻¹ by
      simp only [ν, lt_irrefl, ↓reduceIte]; rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hpos_l), Real.rpow_natCast, ← inv_pow]; ring]
  have hrest : ∏ r ∈ Finset.univ.erase (⟨l, by omega⟩ : Fin (k + 1)), (iterLog r.1 (t : ℝ)) ^ (-ν r) =
      ∏ r ∈ (Finset.range k).erase l, (iterLog r (t : ℝ))⁻¹ := by
    have hk_in : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ Finset.univ.erase ⟨l, by omega⟩ :=
      Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hk_in, show (iterLog k (t : ℝ)) ^ (-ν ⟨k, Nat.lt_succ_self k⟩) = 1 by
      simp [ν, show ¬ k < l by omega, show k ≠ l by omega], one_mul]
    refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr
      have h1 : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have h2 : r.1 ≠ l := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1 (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨h2, Finset.mem_range.mpr (by have := r.2; omega)⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr; have hr' := Finset.mem_erase.mp hr
      have hlt_k := Finset.mem_range.mp hr'.2
      exact ⟨⟨r, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        Finset.mem_erase.mpr ⟨fun h => hr'.1 (congrArg Fin.val h), Finset.mem_univ _⟩⟩, rfl⟩
    · intro r hr
      have h1 : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have h2 : r.1 ≠ l := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1 (Fin.ext h)
      have hrk : r.1 < k := by have := r.2; omega
      by_cases hrl : r.1 < l <;> simp [ν, hrl, h2, hrk, Real.rpow_neg_one]
  rw [hrest]
  have hmul : (iterLog l (t : ℝ))⁻¹ * (iterLog l (t : ℝ))⁻¹ *
        ∏ r ∈ (Finset.range k).erase l, (iterLog r (t : ℝ))⁻¹ =
      ((iterLog l (t : ℝ))⁻¹ * ∏ r ∈ (Finset.range k).erase l, (iterLog r (t : ℝ))⁻¹) *
        (iterLog l (t : ℝ))⁻¹ := by ring
  rw [hmul, Finset.mul_prod_erase (Finset.range k) (fun r => (iterLog r (t : ℝ))⁻¹) (Finset.mem_range.mpr hlk)]; rfl

-- Clean direct version using summable_nat_add_iff so there is zero negative-log nuisance!
private lemma summable_mono_tail {f : ℕ → ℝ} {T1 T2 : ℕ} (hle : T1 ≤ T2)
    (hf : Summable (fun t : ℕ => if T1 ≤ t then f t else 0))
    (hnn : ∀ t : ℕ, T2 ≤ t → 0 ≤ f t) :
    Summable (fun t : ℕ => if T2 ≤ t then f t else 0) := by
  rw [← summable_nat_add_iff T2]
  have hsh := (summable_nat_add_iff T2).mpr hf
  exact hsh.congr (fun k => by simp [show T2 ≤ k + T2 by omega, show T1 ≤ k + T2 by omega])

private lemma summable_q_err_basis_clean (M : ℕ) :
    ∃ T : ℕ, 3 ≤ T ∧
    (∀ t : ℕ, T ≤ t → ∀ r : ℕ, r ≤ M → 1 ≤ iterLog r (t : ℝ)) ∧
    (∀ k : ℕ, k ≤ M → ∀ l : ℕ, l ≤ k → Summable (fun t : ℕ => if T ≤ t then iterLogProd k (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ) else 0)) ∧
    (∀ k : ℕ, k ≤ M → ∀ l : ℕ, 1 ≤ l → l < k → Summable (fun t : ℕ => if T ≤ t then iterLogProd k (t : ℝ) * (iterLog l (t : ℝ))⁻¹ else 0)) := by
  obtain ⟨T0, hT0, hge⟩ := iterLog_nonneg_all M
  have hs1 : ∀ k l : ℕ, ∃ T : ℕ, l ≤ k → Summable (fun t : ℕ => if T ≤ t then iterLogProd k (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ) else 0) := fun k l => by
    by_cases h : l ≤ k
    · obtain ⟨T, hT⟩ := summable_iterLogProd_sq_clean h; exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have hs2 : ∀ k l : ℕ, ∃ T : ℕ, 1 ≤ l → l < k → Summable (fun t : ℕ => if T ≤ t then iterLogProd k (t : ℝ) * (iterLog l (t : ℝ))⁻¹ else 0) := fun k l => by
    by_cases h : 1 ≤ l ∧ l < k
    · obtain ⟨T, hT⟩ := summable_iterLogProd_mix h.1 h.2; exact ⟨T, fun _ _ => hT⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  let f1 : ℕ → ℕ → ℕ := fun k l => Classical.choose (hs1 k l)
  let f2 : ℕ → ℕ → ℕ := fun k l => Classical.choose (hs2 k l)
  set T := max T0 (max ((Finset.range (M + 1)).sup (fun k => (Finset.range (M + 1)).sup (fun l => f1 k l)))
    ((Finset.range (M + 1)).sup (fun k => (Finset.range (M + 1)).sup (fun l => f2 k l))))
  refine ⟨T, le_trans hT0 (le_max_left _ _), fun t ht r hr => hge t (le_trans (le_max_left _ _) ht) r hr,
    fun k hk l hl => ?_, fun k hk l hl1 hlk => ?_⟩
  · have hle : f1 k l ≤ T := le_trans (Finset.le_sup (f := fun l => f1 k l) (Finset.mem_range.mpr (by omega)))
      (le_trans (Finset.le_sup (f := fun k => (Finset.range (M + 1)).sup (fun l => f1 k l)) (Finset.mem_range.mpr (by omega))) (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact summable_mono_tail hle (Classical.choose_spec (hs1 k l) hl) (fun t ht =>
      mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge t (le_trans (le_max_left _ _) ht) j (by omega))).1)
        (Real.rpow_nonneg (by linarith [hge t (le_trans (le_max_left _ _) ht) l (by omega)]) _))
  · have hle : f2 k l ≤ T := le_trans (Finset.le_sup (f := fun l => f2 k l) (Finset.mem_range.mpr (by omega)))
      (le_trans (Finset.le_sup (f := fun k => (Finset.range (M + 1)).sup (fun l => f2 k l)) (Finset.mem_range.mpr (by omega))) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact summable_mono_tail hle (Classical.choose_spec (hs2 k l) hl1 hlk) (fun t ht =>
      mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge t (le_trans (le_max_left _ _) ht) j (by omega))).1)
        (inv_nonneg.mpr (by linarith [hge t (le_trans (le_max_left _ _) ht) l (by omega)])))

-- Helper: ∑_{m=1}^M ∑_{n ∈ S_m} f_m(t) a_n exp(-δ_{m,n}(t)) x_n matches ∑_{m=1}^M f_m(t) ŵ_m up to L1!
private lemma stage_residual_L1 {N d : ℕ} (hN : 0 < N) {X : Fin N → Euc d} (hsep : isLinSep X)
    {η : ℝ} (hη0 : 0 < η) {wt : ℕ → Euc d} {wc : ℕ → ℕ → Euc d}
    (hwt : isWTildeSeq X η (stageM X) wt)
    (hwc : ∀ m : ℕ, 2 ≤ m → m ≤ stageM X → isWCheckSystem X (∑ k ∈ Finset.Icc 1 (stageM X), wt k) m (wc m)) :
    let M := stageM X
    let wTilde := ∑ k ∈ Finset.Icc 1 M, wt k
    let a : Fin N → ℝ := fun n => η * Real.exp (-inner ℝ wTilde (X n))
    let q : ℕ → Euc d := fun t => ∑ m ∈ Finset.Icc 1 M,
      (iterLog m (t : ℝ) • stageW X m + wt m +
        ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k)
    ∃ κ : ℕ → ℝ, (∀ t, 0 ≤ κ t) ∧ Summable κ ∧
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        ‖(∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m) -
          (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n)‖ ≤ κ t := by
  intro M wTilde a q
  -- 1. WTilde orthogonality: for n ∈ S_m, ∑_{k=1}^m ⟨wt k, x_n⟩ = ⟨wTilde, x_n⟩
  have hwt_eq : ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ n ∈ stageS X m,
      ∑ k ∈ Finset.Icc 1 m, inner ℝ (wt k) (X n) = inner ℝ wTilde (X n) := fun m hm1 hm2 n hn => by
    simp only [wTilde, sum_inner]
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 m ∪ Finset.Icc (m + 1) M := by ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) M) :=
      Finset.disjoint_left.mpr (fun x h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ k ∈ Finset.Icc (m + 1) M, inner ℝ (wt k) (X n) = 0 := Finset.sum_eq_zero (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      have hmem : wt k ∈ stageSub X (k - 1) := projVec_eq_self_of_orth_eq_zero _ (hwt k (by omega) hk'.2).1
      rw [← projVec_self _ hmem, projVec_inner_eq_left,
        show projVec (stageSub X (k - 1)) (X n) = 0 from stagePbar_eq_zero_of_lt X (by omega) hn, inner_zero_right])
    rw [hzero, add_zero]
  have ha_w : ∀ m : ℕ, 1 ≤ m → m ≤ M →
      ∑ n ∈ stageS X m, a n • stagePbar X (m - 1) (X n) = stageW X m := fun m hm1 hm2 => by
    have h := (hwt m hm1 hm2).2.2
    rw [Finset.smul_sum] at h
    rw [← h]; apply Finset.sum_congr rfl; intro n hn
    rw [smul_smul]; congr 1; simp only [a, hwt_eq m hm1 hm2 n hn]
  -- 2. δ_{m,n}(t) = ∑_{j=1}^M ∑_{l=1}^{j-1} iterLogTail l j t * ⟨wc j l, x_n⟩
  let δFn : Fin N → ℕ → ℝ := fun n t =>
    ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), iterLogTail l j (t : ℝ) * inner ℝ (wc j l) (X n)
  have hwc_zero_gt : ∀ m j l : ℕ, 1 ≤ m → m ≤ M → 2 ≤ j → j ≤ M → 1 ≤ l → l < j →
      m < l → ∀ n ∈ stageS X m, inner ℝ (wc j l) (X n) = 0 := fun m j l hm1 hm2 hj2 hjM hl1 hlj hml n hn => by
    have hmem : wc j l ∈ stageSub X (l - 1) := projVec_eq_self_of_orth_eq_zero _ ((hwc j hj2 hjM).1 l hl1 hlj).1
    rw [← projVec_self _ hmem, projVec_inner_eq_left,
      show projVec (stageSub X (l - 1)) (X n) = 0 from stagePbar_eq_zero_of_lt X (by omega) hn, inner_zero_right]
  have hq_exp : ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ n ∈ stageS X m, ∀ t : ℕ,
      (∀ r : ℕ, r ≤ M → 1 ≤ iterLog r (t : ℝ)) →
      η * Real.exp (-inner ℝ (q t) (X n)) = iterLogProd m (t : ℝ) * a n * Real.exp (-δFn n t) := fun m hm1 hm2 n hn t hge => by
    have hip : inner ℝ (q t) (X n) = (∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ)) + inner ℝ wTilde (X n) + δFn n t := by
      simp only [q, sum_inner, inner_add_left, inner_smul_left, RCLike.conj_to_real, Finset.sum_add_distrib, δFn, wTilde]
      congr 1; congr 1
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 m ∪ Finset.Icc (m + 1) M := by ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) M) :=
        Finset.disjoint_left.mpr (fun x h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ j ∈ Finset.Icc (m + 1) M, iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          rw [real_inner_comm, (stage_inner_w hN hsep hm1 hm2 (by omega) hj'.2 (Or.inl hn)).2.2 (by omega) hn, mul_zero])
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have h1 : inner ℝ (stageW X j) (X n) = 1 := by
        rw [real_inner_comm]
        by_cases he : j = m
        · subst he; exact ((stage_inner_w hN hsep hm1 hm2 hm1 hm2 (Or.inl hn)).2.1 rfl).1 hn
        · exact (stage_inner_w hN hsep hm1 hm2 hj'.1 (by omega) (Or.inl hn)).1 (by omega)
      rw [h1, mul_one]
    have hfp : Real.exp (-(∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ))) = iterLogProd m (t : ℝ) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      simp only [iterLogProd]
      refine Finset.prod_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; have hj' := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy; have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hy).1; dsimp at hxy; omega
      · intro r hr; exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel r 1⟩
      · intro j hj; have hj1 := (Finset.mem_Icc.mp hj).1
        have hpos : 0 < iterLog (j - 1) (t : ℝ) := by linarith [hge (j - 1) (by have := (Finset.mem_Icc.mp hj).2; omega)]
        rw [Real.exp_neg, show iterLog j (t : ℝ) = Real.log (iterLog (j - 1) (t : ℝ)) by cases j with | zero => omega | succ r => exact iterLog_succ_eq r (t : ℝ), Real.exp_log hpos]
    rw [hip, show -((∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ)) + inner ℝ wTilde (X n) + δFn n t) =
        -(∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ)) + (-inner ℝ wTilde (X n)) + (-δFn n t) by ring,
      Real.exp_add, Real.exp_add, hfp]; simp only [a]; ring
  -- 3. Exact algebraic cancellation of stageP (m-1) X_n against the l = m part of δ_{m,n}(t)!
  have hcancel_P : ∀ t : ℕ, (∀ r : ℕ, r ≤ M → 1 ≤ iterLog r (t : ℝ)) →
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n) • stageP X (m - 1) (X n)) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n *
        (∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n))) • X n := fun t hge => by
    have hmul_tail : ∀ m j : ℕ, 1 ≤ m → m < j → j ≤ M →
        iterLogProd j (t : ℝ) = iterLogProd m (t : ℝ) * iterLogTail m j (t : ℝ) := fun m j _ hmj hjM => by
      simp only [iterLogProd, iterLogTail, ← Finset.prod_inv_distrib]
      rw [← Finset.prod_union (Finset.disjoint_left.mpr (fun r h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega))]
      congr 1; ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hlhs : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n) • stageP X (m - 1) (X n) =
        ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Icc 1 (m - 1), ∑ n ∈ stageS X k,
          (iterLogProd m (t : ℝ) * a n * inner ℝ (X n) (wc m k)) • X n := by
      have hm1_zero : ∑ n ∈ stageS X 1, (iterLogProd 1 (t : ℝ) * a n) • stageP X 0 (X n) = 0 :=
        Finset.sum_eq_zero (fun n _ => by simp [stageP, stageSub, stageState, projVec_self ⊤ Submodule.mem_top])
      have hM1_r : 1 ≤ M := stageM_pos hN hsep
      have hdrop : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdrop, Finset.sum_insert (by simp), hm1_zero, zero_add]
      apply Finset.sum_congr rfl; intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have h1 := (hwc m hm'.1 hm'.2).2
      have h2 := congrArg (fun v : Euc d => (η * iterLogProd m (t : ℝ)) • v) h1
      simp only [Finset.smul_sum, smul_smul] at h2
      have hl : ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n) • stageP X (m - 1) (X n) =
          ∑ n ∈ stageS X m, (η * iterLogProd m (t : ℝ) * Real.exp (-inner ℝ wTilde (X n))) • stageP X (m - 1) (X n) :=
        Finset.sum_congr rfl (fun n _ => by congr 1; simp only [a]; ring)
      rw [hl, h2]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro n _; congr 1; simp only [a]; ring
    rw [hlhs]
    -- Swap sums (m, k) with 2 ≤ m ≤ M, 1 ≤ k ≤ m-1  <-->  (k, m) with 1 ≤ k ≤ M, k+1 ≤ m ≤ M
    calc ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Icc 1 (m - 1), ∑ n ∈ stageS X k, (iterLogProd m (t : ℝ) * a n * inner ℝ (X n) (wc m k)) • X n
        = ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Icc 1 M, if k < m then
            ∑ n ∈ stageS X k, (iterLogProd m (t : ℝ) * a n * inner ℝ (X n) (wc m k)) • X n else 0 := by
          apply Finset.sum_congr rfl; intro m hm; have hm' := Finset.mem_Icc.mp hm
          rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 2 M, if k < m then
            ∑ n ∈ stageS X k, (iterLogProd m (t : ℝ) * a n * inner ℝ (X n) (wc m k)) • X n else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc (k + 1) M,
            ∑ n ∈ stageS X k, (iterLogProd m (t : ℝ) * a n * inner ℝ (X n) (wc m k)) • X n := by
          apply Finset.sum_congr rfl; intro k hk; have hk' := Finset.mem_Icc.mp hk
          rw [← Finset.sum_filter]; congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ n ∈ stageS X k, (iterLogProd k (t : ℝ) * a n *
            ∑ j ∈ Finset.Icc (k + 1) M, iterLogTail k j (t : ℝ) * inner ℝ (wc j k) (X n)) • X n := by
          apply Finset.sum_congr rfl; intro k hk; have hk' := Finset.mem_Icc.mp hk
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n _
          rw [Finset.mul_sum, Finset.sum_smul]
          apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_Icc.mp hj
          congr 1; rw [hmul_tail k j hk'.1 (by omega) hj'.2, real_inner_comm (X n) (wc j k)]; ring
  -- 4. Gather basis summability and bound remaining error terms
  obtain ⟨T, hT3, hge, hsq_s, hmix_s⟩ := summable_q_err_basis_clean M
  set Wc_max := 1 + ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), ‖wc j l‖
  set Xmax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n : Fin N => ‖X n‖)
  set amax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ a
  have hWc_pos : 0 < Wc_max := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  have hamax_pos : 0 < amax := lt_of_lt_of_le (mul_pos hη0 (Real.exp_pos _)) (Finset.le_sup' a (Finset.mem_univ ⟨0, hN⟩))
  -- |exp(-δ) - (1 - δ)| ≤ δ^2 when |δ| ≤ 1
  have hexp_rem : ∀ δ : ℝ, |δ| ≤ 1 → |Real.exp (-δ) - (1 - δ)| ≤ δ ^ 2 := fun δ hδ => by
    have h1 := Real.exp_bound (show |-δ| ≤ 1 by simpa using hδ) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    rw [show 1 + -δ = 1 - δ by ring] at h1
    have h3 : (3 : ℝ) / (2 : ℝ) * |δ| ^ 2 ≤ 2 * |δ| ^ 2 := by nlinarith [sq_nonneg |δ|]
    have h4 : |δ| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ)) : ℝ) = (3 / 4 : ℝ) * δ ^ 2 := by
      simp [Nat.factorial, sq_abs]; ring
    linarith [h1, h4]
  -- Bound |δ_{m,n}(t)| ≤ 1 for t ≥ T_big (since each tail → 0)
  have hδ_le_sum : ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ n ∈ stageS X m, ∀ t : ℕ, T ≤ t →
      |δFn n t| ≤ (Wc_max * Xmax) * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ))⁻¹ := fun m hm1 hm2 n hn t ht => by
    have h1 : |δFn n t| ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1),
        if l ≤ m then iterLogTail l j (t : ℝ) * (‖wc j l‖ * Xmax) else 0 := by
      calc |δFn n t| ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), |iterLogTail l j (t : ℝ) * inner ℝ (wc j l) (X n)| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ _ := Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun l hl => by
            have hj' := Finset.mem_Icc.mp hj; have hl' := Finset.mem_Icc.mp hl
            split_ifs with hlm
            · have hpos : 0 < iterLogTail l j (t : ℝ) := inv_pos.mpr (Finset.prod_pos (fun r hr => by linarith [hge t ht r (by have := (Finset.mem_Ico.mp hr).2; omega)]))
              rw [abs_mul, abs_of_pos hpos]
              exact mul_le_mul_of_nonneg_left (le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n)) (norm_nonneg _))) (le_of_lt hpos)
            · have hj2 : 2 ≤ j := by omega
              rw [hwc_zero_gt m j l hm1 hm2 hj2 hj'.2 hl'.1 (by omega) (by omega) n hn, mul_zero, abs_zero]))
    calc |δFn n t| ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1),
            if l ≤ m then (∑ r ∈ Finset.Icc 1 m, (iterLog r (t : ℝ))⁻¹) * (‖wc j l‖ * Xmax) else 0 :=
          le_trans h1 (Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun l hl => by
            split_ifs with hlm
            · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n))))
              have htail_le : iterLogTail l j (t : ℝ) ≤ (iterLog l (t : ℝ))⁻¹ := by
                simp only [iterLogTail]
                have hp : iterLog l (t : ℝ) ≤ ∏ r ∈ Finset.Ico l j, iterLog r (t : ℝ) :=
                  calc iterLog l (t : ℝ) = iterLog l (t : ℝ) * 1 := (mul_one _).symm
                    _ ≤ iterLog l (t : ℝ) * ∏ r ∈ (Finset.Ico l j).erase l, iterLog r (t : ℝ) :=
                        mul_le_mul_of_nonneg_left (finset_one_le_prod_r _ (fun r hr => hge t ht r (by have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hr)).2; have := (Finset.mem_Icc.mp hj).2; omega))) (by linarith [hge t ht l (by omega)])
                    _ = ∏ r ∈ Finset.Ico l j, iterLog r (t : ℝ) :=
                        Finset.mul_prod_erase (Finset.Ico l j) (fun r : ℕ => iterLog r (t : ℝ)) (Finset.mem_Ico.mpr ⟨le_rfl, by have := (Finset.mem_Icc.mp hl).1; have := (Finset.mem_Icc.mp hl).2; omega⟩)
                exact inv_anti₀ (by linarith [hge t ht l (by omega)]) hp
              exact le_trans htail_le (Finset.single_le_sum (f := fun r : ℕ => (iterLog r (t : ℝ))⁻¹) (fun r hr => inv_nonneg.mpr (by linarith [hge t ht r (by have := (Finset.mem_Icc.mp hr).2; omega)])) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, hlm⟩))
            · exact le_rfl)))
      _ ≤ (Wc_max * Xmax) * ∑ r ∈ Finset.Icc 1 m, (iterLog r (t : ℝ))⁻¹ := by
          have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 m, (iterLog r (t : ℝ))⁻¹ := Finset.sum_nonneg (fun r hr => inv_nonneg.mpr (by linarith [hge t ht r (by have := (Finset.mem_Icc.mp hr).2; omega)]))
          have hxnn : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n))
          have hstep : ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1),
              (if l ≤ m then (∑ r ∈ Finset.Icc 1 m, (iterLog r (t : ℝ))⁻¹) * (‖wc j l‖ * Xmax) else 0) ≤
              ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), (∑ r ∈ Finset.Icc 1 m, (iterLog r (t : ℝ))⁻¹) * (‖wc j l‖ * Xmax) :=
            Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by split_ifs; exact le_rfl; exact mul_nonneg hnn (mul_nonneg (norm_nonneg _) hxnn)))
          refine le_trans hstep ?_
          simp only [← Finset.mul_sum, ← Finset.sum_mul, Wc_max]; nlinarith
  have hdiv_all : Tendsto (fun t : ℕ => (Wc_max * Xmax) * ∑ l ∈ Finset.Icc 1 M, (iterLog l (t : ℝ))⁻¹) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (Wc_max * Xmax) * ∑ _l ∈ Finset.Icc 1 M, (0 : ℝ) by simp]
    refine (tendsto_sum_nhds (fun l _ => tendsto_inv_atTop_zero.comp ?_)).const_mul _
    exact iterLog_tendsto_atTop l
  obtain ⟨Tδ, hTδ⟩ := (Metric.tendsto_atTop.mp hdiv_all) 1 one_pos
  set T' := max T Tδ
  set Cerr := (N : ℝ) * amax * Xmax * (Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) + 1
  let κ : ℕ → ℝ := fun t => if T' ≤ t then Cerr * (
      (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m, iterLogProd m (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ)) +
      (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (m - 1), iterLogProd m (t : ℝ) * (iterLog l (t : ℝ))⁻¹)) else 0
  have hκ_nn : ∀ t, 0 ≤ κ t := fun t => by
    simp only [κ]; split_ifs with ht
    · have hXnn : 0 ≤ Xmax := le_trans (norm_nonneg (X ⟨0, hN⟩)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ _))
      have hCerr_nn : 0 ≤ Cerr := by simp only [Cerr]; positivity
      apply mul_nonneg hCerr_nn
      apply add_nonneg
      · exact Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge t (le_trans (le_max_left _ _) ht) j (by have := (Finset.mem_Icc.mp hm).2; omega))).1) (Real.rpow_nonneg (by linarith [hge t (le_trans (le_max_left _ _) ht) l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).2; omega)]) _)))
      · exact Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge t (le_trans (le_max_left _ _) ht) j (by have := (Finset.mem_Icc.mp hm).2; omega))).1) (inv_nonneg.mpr (by linarith [hge t (le_trans (le_max_left _ _) ht) l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).2; omega)]))))
    · exact le_rfl
  have hκ_summ : Summable κ := by
    have hsA : Summable (fun t : ℕ => ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m, if T' ≤ t then iterLogProd m (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ) else 0) :=
      summable_sum (fun m hm => summable_sum (fun l hl => summable_mono_tail (le_max_left T Tδ) (hsq_s m (Finset.mem_Icc.mp hm).2 l (Finset.mem_Icc.mp hl).2)
        (fun t ht => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge t (le_trans (le_max_left _ _) ht) j (by have := (Finset.mem_Icc.mp hm).2; omega))).1) (Real.rpow_nonneg (by linarith [hge t (le_trans (le_max_left _ _) ht) l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).2; omega)]) _))))
    have hsB : Summable (fun t : ℕ => ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (m - 1), if T' ≤ t then iterLogProd m (t : ℝ) * (iterLog l (t : ℝ))⁻¹ else 0) :=
      summable_sum (fun m hm => summable_sum (fun l hl => summable_mono_tail (le_max_left T Tδ) (hmix_s m (Finset.mem_Icc.mp hm).2 l (Finset.mem_Icc.mp hl).1 (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).1; omega))
        (fun t ht => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge t (le_trans (le_max_left _ _) ht) j (by have := (Finset.mem_Icc.mp hm).2; omega))).1) (inv_nonneg.mpr (by linarith [hge t (le_trans (le_max_left _ _) ht) l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).2; omega)])))))
    refine ((hsA.add hsB).mul_left Cerr).congr (fun t => ?_)
    simp only [κ]; split_ifs <;> simp
  refine ⟨κ, hκ_nn, hκ_summ, T', fun t ht => ?_⟩
  have hge_t := hge t (le_trans (le_max_left _ _) ht)
  have hδ_le1 : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ stageS X m, |δFn n t| ≤ 1 := fun m hm n hn => by
    have h1 := hδ_le_sum m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 n hn t (le_trans (le_max_left _ _) ht)
    have h2 : ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ))⁻¹ ≤ ∑ l ∈ Finset.Icc 1 M, (iterLog l (t : ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2) (fun l hl _ => inv_nonneg.mpr (by linarith [hge_t l (Finset.mem_Icc.mp hl).2]))
    have h3 := hTδ t (le_trans (le_max_right _ _) ht)
    have hXnn0 : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hWc_pos) hXnn0) (Finset.sum_nonneg (fun l hl => inv_nonneg.mpr (by linarith [hge_t l (Finset.mem_Icc.mp hl).2]))))] at h3
    have hxnn : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n))
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ Wc_max * Xmax by positivity)]
  -- Exact identity: difference equals ∑_m ∑_{n ∈ S_m} f_m(t) a_n (-(e^{-δ} - (1-δ)) + δ_rest) • X_n
  have hmain_eq : ∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m =
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n) • X n) -
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n) • stageP X (m - 1) (X n)) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m hm
    have hm' := Finset.mem_Icc.mp hm
    rw [← ha_w m hm'.1 hm'.2, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _
    rw [smul_smul, ← smul_sub, show stagePbar X (m - 1) (X n) = X n - stageP X (m - 1) (X n) by
      simp only [stageP, stagePbar]; abel]
  have hrew : (∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m) -
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (iterLogProd m (t : ℝ) * a n *
        ((1 - δFn n t - Real.exp (-δFn n t)) +
         (δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n)))) • X n := by
    rw [hmain_eq, hcancel_P t hge_t, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m hm; have hm' := Finset.mem_Icc.mp hm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n hn
    rw [hq_exp m hm'.1 hm'.2 n hn t hge_t, ← sub_smul, ← sub_smul]; congr 1; ring
  rw [hrew]
  -- Bound each (m, n) term using |1-δ-e^{-δ}| ≤ δ^2 and |δ_rest| ≤ Wc_max * Xmax * ∑_{l=1}^{m-1} (iterLog l t)^{-1}!
  have hrest_bd : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ stageS X m,
      |δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n)| ≤
      (Wc_max * Xmax) * ∑ l ∈ Finset.Icc 1 (m - 1), (iterLog l (t : ℝ))⁻¹ := fun m hm n hn => by
    have hm' := Finset.mem_Icc.mp hm
    have hδ_eq : δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n) =
        ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1),
          if l < m then iterLogTail l j (t : ℝ) * inner ℝ (wc j l) (X n) else 0 := by
      have hpart : δFn n t = (∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), if l < m then iterLogTail l j (t : ℝ) * inner ℝ (wc j l) (X n) else 0) +
          (∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), if l = m then iterLogTail l j (t : ℝ) * inner ℝ (wc j l) (X n) else 0) := by
        simp only [δFn, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j hj
        apply Finset.sum_congr rfl; intro l hl
        have hj' := Finset.mem_Icc.mp hj; have hl' := Finset.mem_Icc.mp hl
        by_cases h1 : l < m
        · simp [h1, show l ≠ m by omega]
        · by_cases h2 : l = m
          · simp [h1, h2]
          · have hj2 : 2 ≤ j := by omega
            simp [h1, h2, hwc_zero_gt m j l hm'.1 hm'.2 hj2 hj'.2 hl'.1 (by omega) (by omega) n hn]
      have hmid : ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), (if l = m then iterLogTail l j (t : ℝ) * inner ℝ (wc j l) (X n) else 0) =
          ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n) := by
        calc _ = ∑ j ∈ (Finset.Icc 1 M).filter (fun j => m ∈ Finset.Icc 1 (j - 1)), iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n) := by
              rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _
              by_cases hmem : m ∈ Finset.Icc 1 (j - 1)
              · rw [if_pos hmem, Finset.sum_eq_single m (fun l _ hl => by simp [hl]) (fun h => absurd hmem h)]; simp
              · rw [if_neg hmem]; exact Finset.sum_eq_zero (fun l hl => by simp [show l ≠ m from fun h => hmem (h ▸ hl)])
          _ = _ := by congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      linarith
    rw [hδ_eq]
    have hxnn : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n))
    have hnn_s : 0 ≤ ∑ r ∈ Finset.Icc 1 (m - 1), (iterLog r (t : ℝ))⁻¹ :=
      Finset.sum_nonneg (fun r hr => inv_nonneg.mpr (by linarith [hge_t r (by have := (Finset.mem_Icc.mp hr).2; omega)]))
    calc _ ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1),
            if l < m then (∑ r ∈ Finset.Icc 1 (m - 1), (iterLog r (t : ℝ))⁻¹) * (‖wc j l‖ * Xmax) else 0 := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j hj => le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun l hl => ?_))))
          split_ifs with hlm
          · have hpos : 0 < iterLogTail l j (t : ℝ) := inv_pos.mpr (Finset.prod_pos (fun r hr => by linarith [hge_t r (by have := (Finset.mem_Ico.mp hr).2; have := (Finset.mem_Icc.mp hj).2; omega)]))
            rw [abs_mul, abs_of_pos hpos]
            have htail_le : iterLogTail l j (t : ℝ) ≤ (iterLog l (t : ℝ))⁻¹ := by
              simp only [iterLogTail]
              have hp : iterLog l (t : ℝ) ≤ ∏ r ∈ Finset.Ico l j, iterLog r (t : ℝ) :=
                calc iterLog l (t : ℝ) = iterLog l (t : ℝ) * 1 := (mul_one _).symm
                  _ ≤ iterLog l (t : ℝ) * ∏ r ∈ (Finset.Ico l j).erase l, iterLog r (t : ℝ) :=
                      mul_le_mul_of_nonneg_left (finset_one_le_prod_r _ (fun r hr => hge_t r (by have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hr)).2; have := (Finset.mem_Icc.mp hj).2; omega))) (by linarith [hge_t l (by omega)])
                  _ = ∏ r ∈ Finset.Ico l j, iterLog r (t : ℝ) :=
                      Finset.mul_prod_erase (Finset.Ico l j) (fun r : ℕ => iterLog r (t : ℝ)) (Finset.mem_Ico.mpr ⟨le_rfl, by have := (Finset.mem_Icc.mp hl).1; have := (Finset.mem_Icc.mp hl).2; omega⟩)
              exact inv_anti₀ (by linarith [hge_t l (by omega)]) hp
            have hsingle : (iterLog l (t : ℝ))⁻¹ ≤ ∑ r ∈ Finset.Icc 1 (m - 1), (iterLog r (t : ℝ))⁻¹ :=
              Finset.single_le_sum (f := fun r : ℕ => (iterLog r (t : ℝ))⁻¹) (fun r hr => inv_nonneg.mpr (by linarith [hge_t r (by have := (Finset.mem_Icc.mp hr).2; omega)])) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, by omega⟩)
            exact mul_le_mul (le_trans htail_le hsingle) (le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n)) (norm_nonneg _))) (abs_nonneg _) hnn_s
          · simp
      _ ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), (∑ r ∈ Finset.Icc 1 (m - 1), (iterLog r (t : ℝ))⁻¹) * (‖wc j l‖ * Xmax) :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by split_ifs; exact le_rfl; exact mul_nonneg hnn_s (mul_nonneg (norm_nonneg _) hxnn)))
      _ ≤ (Wc_max * Xmax) * ∑ r ∈ Finset.Icc 1 (m - 1), (iterLog r (t : ℝ))⁻¹ := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, Wc_max]; nlinarith
  -- Apply triangle inequality + Cauchy-Schwarz on (∑_{l=1}^m u_l)^2 ≤ m * ∑_{l=1}^m u_l^2
  have hS_disj_card : ∑ m ∈ Finset.Icc 1 M, (stageS X m).card ≤ N := by
    have hsub : (Finset.Icc 1 M).biUnion (stageS X) ⊆ Finset.univ := Finset.subset_univ _
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (stageS X) := fun m1 hm1 m2 hm2 hne =>
      Finset.disjoint_left.mpr (fun n h1 h2 => by
        obtain ⟨_, _, huniq⟩ := stage_partition hN hsep n
        exact hne ((huniq m1 ⟨(Finset.mem_Icc.mp hm1).1, (Finset.mem_Icc.mp hm1).2, Or.inl h1⟩).trans
          (huniq m2 ⟨(Finset.mem_Icc.mp hm2).1, (Finset.mem_Icc.mp hm2).2, Or.inl h2⟩).symm))
    calc ∑ m ∈ Finset.Icc 1 M, (stageS X m).card = ((Finset.Icc 1 M).biUnion (stageS X)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card hsub
      _ = N := by simp
  set Ssum := (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m, iterLogProd m (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ)) +
      (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (m - 1), iterLogProd m (t : ℝ) * (iterLog l (t : ℝ))⁻¹)
  have hSsum_nn : 0 ≤ Ssum := add_nonneg
    (Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_t j (by have := (Finset.mem_Icc.mp hm).2; omega))).1) (Real.rpow_nonneg (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).2; omega)]) _))))
    (Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_t j (by have := (Finset.mem_Icc.mp hm).2; omega))).1) (inv_nonneg.mpr (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hm).2; omega)])))))
  have hper_mn : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ stageS X m,
      ‖(iterLogProd m (t : ℝ) * a n * ((1 - δFn n t - Real.exp (-δFn n t)) +
        (δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n)))) • X n‖ ≤
      amax * Xmax * (Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) * Ssum := fun m hm n hn => by
    have hm' := Finset.mem_Icc.mp hm
    have hfp : 0 < iterLogProd m (t : ℝ) := (iterLogProd_anti le_rfl (fun j hj => hge_t j (by omega))).1
    have hap : 0 < a n := mul_pos hη0 (Real.exp_pos _)
    have hδ1 := hδ_le1 m hm n hn
    have hsq_bd : |1 - δFn n t - Real.exp (-δFn n t)| ≤ (M : ℝ) * (Wc_max * Xmax) ^ 2 * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) := by
      have h1 : |1 - δFn n t - Real.exp (-δFn n t)| ≤ δFn n t ^ 2 := by rw [abs_sub_comm]; exact hexp_rem _ hδ1
      have h2 := hδ_le_sum m hm'.1 hm'.2 n hn t (le_trans (le_max_left _ _) ht)
      have hcs : (∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ))⁻¹) ^ 2 ≤ (m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 m) (fun _ => (1 : ℝ)) (fun l => (iterLog l (t : ℝ))⁻¹)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
        have hs_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ))⁻¹ :=
          Finset.sum_nonneg (fun l hl => inv_nonneg.mpr (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; omega)]))
        have hsq : (∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ))⁻¹) ^ 2 ≤
            (Real.sqrt ((Finset.Icc 1 m).card : ℝ) * Real.sqrt (∑ l ∈ Finset.Icc 1 m, ((iterLog l (t : ℝ))⁻¹) ^ 2)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hs_nn, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; exact h)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
        have hcard_le : ((Finset.Icc 1 m).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by simp : (Finset.Icc 1 m).card ≤ m)
        have hpow_eq : ∑ l ∈ Finset.Icc 1 m, ((iterLog l (t : ℝ))⁻¹) ^ 2 = ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) :=
          Finset.sum_congr rfl (fun l hl => by rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; omega)]), Real.rpow_natCast, inv_pow])
        rw [hpow_eq] at hsq; exact le_trans hsq (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg (fun l hl => Real.rpow_nonneg (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; omega)]) _)))
      have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm'.2
      have hsq_d : δFn n t ^ 2 ≤ (Wc_max * Xmax) ^ 2 * (∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ))⁻¹) ^ 2 := by
        have hab := abs_le.mp h2; nlinarith [abs_nonneg (δFn n t)]
      calc _ ≤ (Wc_max * Xmax) ^ 2 * ((m : ℝ) * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ)) := le_trans h1 (le_trans hsq_d (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)))
        _ = (m : ℝ) * (Wc_max * Xmax) ^ 2 * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) := by ring
        _ ≤ (M : ℝ) * (Wc_max * Xmax) ^ 2 * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) := by
            have hsn : 0 ≤ ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) :=
              Finset.sum_nonneg (fun l hl => Real.rpow_nonneg (le_trans zero_le_one (hge_t l (le_trans (Finset.mem_Icc.mp hl).2 hm'.2))) (-2 : ℝ))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)) hsn
    have hr_bd := hrest_bd m hm n hn
    have hS1_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 j, iterLogProd j (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ) :=
      Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun r hr => hge_t r (by have := (Finset.mem_Icc.mp hj).2; omega))).1) (Real.rpow_nonneg (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hj).2; omega)]) _)))
    have hS2_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (j - 1), iterLogProd j (t : ℝ) * (iterLog l (t : ℝ))⁻¹ :=
      Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun r hr => hge_t r (by have := (Finset.mem_Icc.mp hj).2; omega))).1) (inv_nonneg.mpr (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hj).2; omega)]))))
    have hf_le1 : iterLogProd m (t : ℝ) * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ) ≤ Ssum := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.single_le_sum (f := fun j => ∑ l ∈ Finset.Icc 1 j, iterLogProd j (t : ℝ) * (iterLog l (t : ℝ)) ^ (-2 : ℝ))
        (fun j hj => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun r hr => hge_t r (by have := (Finset.mem_Icc.mp hj).2; omega))).1) (Real.rpow_nonneg (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hj).2; omega)]) _))) hm)
        (le_add_of_nonneg_right hS2_nn)
    have hf_le2 : iterLogProd m (t : ℝ) * ∑ l ∈ Finset.Icc 1 (m - 1), (iterLog l (t : ℝ))⁻¹ ≤ Ssum := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.single_le_sum (f := fun j => ∑ l ∈ Finset.Icc 1 (j - 1), iterLogProd j (t : ℝ) * (iterLog l (t : ℝ))⁻¹)
        (fun j hj => Finset.sum_nonneg (fun l hl => mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun r hr => hge_t r (by have := (Finset.mem_Icc.mp hj).2; omega))).1) (inv_nonneg.mpr (by linarith [hge_t l (by have := (Finset.mem_Icc.mp hl).2; have := (Finset.mem_Icc.mp hj).2; omega)])))) hm)
        (le_add_of_nonneg_left hS1_nn)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hfp, abs_of_pos hap]
    have htri := abs_add_le (1 - δFn n t - Real.exp (-δFn n t)) (δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n))
    have hbr : iterLogProd m (t : ℝ) * |(1 - δFn n t - Real.exp (-δFn n t)) + (δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n))| ≤
        (Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) * Ssum := by
      have hxnn : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n))
      have ht1 := mul_le_mul_of_nonneg_left htri (le_of_lt hfp)
      have ht2 := mul_le_mul_of_nonneg_left hsq_bd (le_of_lt hfp)
      have ht3 := mul_le_mul_of_nonneg_left hr_bd (le_of_lt hfp)
      have hterm1 : iterLogProd m (t : ℝ) * |1 - δFn n t - Real.exp (-δFn n t)| ≤ (M : ℝ) * (Wc_max * Xmax) ^ 2 * Ssum :=
        calc _ ≤ (M : ℝ) * (Wc_max * Xmax) ^ 2 * (iterLogProd m (t : ℝ) * ∑ l ∈ Finset.Icc 1 m, (iterLog l (t : ℝ)) ^ (-2 : ℝ)) := by linarith [ht2]
          _ ≤ (M : ℝ) * (Wc_max * Xmax) ^ 2 * Ssum := mul_le_mul_of_nonneg_left hf_le1 (by positivity)
      have hterm2 : iterLogProd m (t : ℝ) * |δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n)| ≤ Wc_max * Xmax * Ssum :=
        calc _ ≤ Wc_max * Xmax * (iterLogProd m (t : ℝ) * ∑ l ∈ Finset.Icc 1 (m - 1), (iterLog l (t : ℝ))⁻¹) := by linarith [ht3]
          _ ≤ Wc_max * Xmax * Ssum := mul_le_mul_of_nonneg_left hf_le2 (by positivity)
      linarith [ht1, hterm1, hterm2]
    have ha_le : a n ≤ amax := Finset.le_sup' a (Finset.mem_univ n)
    have hx_le : ‖X n‖ ≤ Xmax := Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ n)
    have hxnn : 0 ≤ Xmax := le_trans (norm_nonneg (X n)) hx_le
    calc _ = a n * ‖X n‖ * (iterLogProd m (t : ℝ) * |(1 - δFn n t - Real.exp (-δFn n t)) + (δFn n t - ∑ j ∈ Finset.Icc (m + 1) M, iterLogTail m j (t : ℝ) * inner ℝ (wc j m) (X n))|) := by ring
      _ ≤ amax * Xmax * ((Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) * Ssum) :=
          mul_le_mul (mul_le_mul ha_le hx_le (norm_nonneg _) (le_of_lt hamax_pos)) hbr (by positivity) (by positivity)
      _ = _ := by ring
  simp only [κ, if_pos ht]
  calc ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, _‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, ‖_‖ := le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ _n ∈ stageS X m, amax * Xmax * (Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) * Ssum :=
        Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hper_mn m hm n hn))
    _ = (∑ m ∈ Finset.Icc 1 M, ((stageS X m).card : ℝ)) * (amax * Xmax * (Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) * Ssum) := by
        simp [Finset.sum_mul]
    _ ≤ (N : ℝ) * (amax * Xmax * (Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2) * Ssum) := by
        have hXnn0 : 0 ≤ Xmax := le_trans (norm_nonneg (X ⟨0, hN⟩)) (Finset.le_sup' (fun k => ‖X k‖) (Finset.mem_univ _))
        have hfac : 0 ≤ Wc_max * Xmax + (M : ℝ) * (Wc_max * Xmax) ^ 2 :=
          add_nonneg (mul_nonneg (le_of_lt hWc_pos) hXnn0) (mul_nonneg (Nat.cast_nonneg M) (sq_nonneg _))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_disj_card) (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hamax_pos) hXnn0) hfac) hSsum_nn)
    _ ≤ Cerr * Ssum := by simp only [Cerr]; nlinarith

theorem prove_claim_13 : claim_13 := by
  intro N d hN hd X ℓ β η w0 wt wc hsep hloss htail hη0 hη1 M wTilde hwt hwc
  have hM1 : 1 ≤ M := stageM_pos hN hsep
  set w := gdIter X ℓ η w0
  set q : ℕ → Euc d := fun t => ∑ m ∈ Finset.Icc 1 M,
    (iterLog m (t : ℝ) • stageW X m + wt m +
      ∑ k ∈ Finset.Icc 1 (m - 1), (∏ r ∈ Finset.Icc k (m - 1), iterLog r (t : ℝ))⁻¹ • wc m k)
  set r := fun t : ℕ => w t - q t
  obtain ⟨μp, μm, hμp, hμm, up, um, hup, hlo⟩ := htail
  have hconv := prove_claim_1 N d hN hd X ℓ β η w0 hsep hloss hη0 hη1
  obtain ⟨κ_res, hκ_res_nn, hκ_res_s, T_res, hres_bd⟩ := stage_residual_L1 hN hsep hη0 hwt hwc
  obtain ⟨T_b, hTb3, hge_b, hsq_b, _⟩ := summable_q_err_basis_clean M
  -- Build summable κ_q ≥ ‖q(t+1) - q(t) - ∑ f_m(t) ŵ_m‖ for t ≥ T_b
  let κ_q : ℕ → ℝ := fun t => if T_b ≤ t then
      (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ‖stageW X m‖) * (t : ℝ) ^ (-2 : ℝ) +
      ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1),
        (m : ℝ) * ‖wc m k‖ * (iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ))
    else 0
  have hκq_nn : ∀ t, 0 ≤ κ_q t := fun t => by
    simp only [κ_q]; split_ifs with ht
    · apply add_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg t) _))
      exact Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun k hk => mul_nonneg (by positivity)
        (mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t ht j (by have := (Finset.mem_Icc.mp hm).2; have := (Finset.mem_Icc.mp hk).2; omega))).1)
          (Real.rpow_nonneg (by linarith [hge_b t ht k (by have := (Finset.mem_Icc.mp hm).2; have := (Finset.mem_Icc.mp hk).2; omega)]) _))))
    · exact le_rfl
  have hκq_s : Summable κ_q := by
    have h1 : Summable (fun t : ℕ => if T_b ≤ t then (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ‖stageW X m‖) * (t : ℝ) ^ (-2 : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun t => by split_ifs; exact mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg t) _); exact le_rfl)
        (fun t => by split_ifs; exact le_rfl; exact mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg t) _))
        ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _)
    have h2 : Summable (fun t : ℕ => ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1),
        if T_b ≤ t then (m : ℝ) * ‖wc m k‖ * (iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ)) else 0) := by
      refine summable_sum (fun m hm => summable_sum (fun k hk => ?_))
      have hkm : k ≤ M := by have := (Finset.mem_Icc.mp hm).2; have := (Finset.mem_Icc.mp hk).2; omega
      exact ((hsq_b k hkm k le_rfl).mul_left ((m : ℝ) * ‖wc m k‖)).congr (fun t => by split_ifs <;> ring)
    refine (h1.add h2).congr (fun t => ?_); simp only [κ_q]; split_ifs <;> simp
  have hq_diff_bd : ∀ t : ℕ, T_b ≤ t →
      ‖(q (t + 1) - q t) - ∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m‖ ≤ κ_q t := fun t ht => by
    have heq : (q (t + 1) - q t) - ∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m =
        (∑ m ∈ Finset.Icc 1 M, (iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ) - iterLogProd m (t : ℝ)) • stageW X m) +
        (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), (iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ)) • wc m k) := by
      have hico : ∀ k m : ℕ, 1 ≤ m → Finset.Icc k (m - 1) = Finset.Ico k m := fun k m hm => by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      simp only [q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have htail_eq : ∀ s : ℝ, ∑ k ∈ Finset.Icc 1 (m - 1), (∏ r ∈ Finset.Icc k (m - 1), iterLog r s)⁻¹ • wc m k =
          ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m s • wc m k := fun s =>
        Finset.sum_congr rfl (fun k _ => by simp only [iterLogTail, hico k m hm1])
      rw [htail_eq ((t + 1 : ℕ) : ℝ), htail_eq (t : ℝ)]
      have hsub_tail : (∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m ((t + 1 : ℕ) : ℝ) • wc m k) -
          (∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k) =
          ∑ k ∈ Finset.Icc 1 (m - 1), (iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ)) • wc m k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => (sub_smul _ _ _).symm)
      rw [← hsub_tail]; simp only [sub_smul]; abel
    rw [heq]; simp only [κ_q, if_pos ht]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · calc _ ≤ ∑ m ∈ Finset.Icc 1 M, |iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ) - iterLogProd m (t : ℝ)| * ‖stageW X m‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun m _ => by rw [norm_smul, Real.norm_eq_abs]))
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (t : ℝ) ^ (-2 : ℝ) * ‖stageW X m‖ :=
            Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (iterLog_diff_bound (Finset.mem_Icc.mp hm).1 (fun r hr => hge_b t ht r (le_trans hr (Finset.mem_Icc.mp hm).2))) (norm_nonneg _))
        _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
    · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun m hm => le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))))
      have hm' := Finset.mem_Icc.mp hm; have hk' := Finset.mem_Icc.mp hk
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (m : ℝ) * iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ) * ‖wc m k‖ :=
            mul_le_mul_of_nonneg_right (iterLogTail_diff_bound hk'.1 (by omega) (fun r hr => hge_b t ht r (le_trans hr hm'.2))) (norm_nonneg _)
        _ = _ := by ring
  -- Summable upper bounds for S_m tail errors and S_m^+ errors!
  set U_cut := max (max up um) (max 0 (Real.log 4 / μm))
  have hTu : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → U_cut < inner ℝ (w t) (X n) :=
    fun n => Filter.eventually_atTop.mp ((hconv.2.2 n).eventually_gt_atTop U_cut)
  let TuF : Fin N → ℕ := fun n => Classical.choose (hTu n)
  -- For each n, exp(-⟨q(t), x_n⟩) ≤ C_n * (f_m(t) if n ∈ S_m, else f_{m-1}(t) * (iterLog (m-1) t)^{-θ_n})
  have hq_exp_lb : ∀ (n : Fin N) (m : ℕ), 1 ≤ m → m ≤ M →
      (n ∈ stageS X m → ∃ C : ℝ, 0 < C ∧ ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t →
        Real.exp (-inner ℝ (q t) (X n)) ≤ C * iterLogProd m (t : ℝ)) ∧
      (n ∈ stageSplus X m → ∃ C θ : ℝ, 0 < C ∧ 1 < θ ∧ ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t →
        Real.exp (-inner ℝ (q t) (X n)) ≤ C * (iterLogProd (m - 1) (t : ℝ) * (iterLog (m - 1) (t : ℝ)) ^ (-θ))) := by
    intro n m hm1 hm2
    have hwc_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, T_b ≤ t →
        |∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (j - 1), iterLogTail k j (t : ℝ) * inner ℝ (wc j k) (X n)| ≤ B := by
      refine ⟨∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (j - 1), |inner ℝ (wc j k) (X n)|, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)), fun t ht => ?_⟩
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j hj => le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k hk => ?_))))
      have hj' := Finset.mem_Icc.mp hj; have hk' := Finset.mem_Icc.mp hk
      have hpos : 0 < iterLogTail k j (t : ℝ) := inv_pos.mpr (Finset.prod_pos (fun r hr => by linarith [hge_b t ht r (by have := (Finset.mem_Ico.mp hr).2; omega)]))
      have hle1 : iterLogTail k j (t : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (finset_one_le_prod_r _ (fun r hr => hge_b t ht r (by have := (Finset.mem_Ico.mp hr).2; omega)))
      rw [abs_mul, abs_of_pos hpos]; exact mul_le_of_le_one_left (abs_nonneg _) hle1
    obtain ⟨Bwc, hBwc, hBwc_bd⟩ := hwc_bdd
    set B0 := |inner ℝ wTilde (X n)| + Bwc
    constructor
    · intro hS
      refine ⟨Real.exp B0, Real.exp_pos _, T_b, fun t ht => ?_⟩
      have hge := hge_b t ht
      have hlog_sum : ∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ) = -Real.log (iterLogProd m (t : ℝ)) := by
        have hfp : Real.exp (-(∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ))) = iterLogProd m (t : ℝ) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]; simp only [iterLogProd]
          refine Finset.prod_nbij (fun j => j - 1) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun a ha b hb h => by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; dsimp at h; omega)
            (fun r hr => ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel r 1⟩)
            (fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              rw [Real.exp_neg, show iterLog j (t : ℝ) = Real.log (iterLog (j - 1) (t : ℝ)) by cases j with | zero => omega | succ r => exact iterLog_succ_eq r (t : ℝ),
                Real.exp_log (by linarith [hge (j - 1) (by omega)])])
        rw [← hfp, Real.log_exp]; ring
      have hip_lb : (∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ)) - B0 ≤ inner ℝ (q t) (X n) := by
        simp only [q, sum_inner, inner_add_left, inner_smul_left, RCLike.conj_to_real, Finset.sum_add_distrib]
        have hsplit : Finset.Icc 1 M = Finset.Icc 1 m ∪ Finset.Icc (m + 1) M := by ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) M) := Finset.disjoint_left.mpr (fun x h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
        have hw_sum : ∑ j ∈ Finset.Icc 1 M, iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) = ∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ) := by
          rw [hsplit, Finset.sum_union hdisj]
          have hz : ∑ j ∈ Finset.Icc (m + 1) M, iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) = 0 :=
            Finset.sum_eq_zero (fun j hj => by rw [real_inner_comm, (stage_inner_w hN hsep hm1 hm2 (by have := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2 (Or.inl hS)).2.2 (by have := (Finset.mem_Icc.mp hj).1; omega) hS, mul_zero])
          rw [hz, add_zero]; apply Finset.sum_congr rfl; intro j hj
          have hi := stage_inner_w hN hsep hm1 hm2 (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega) (Or.inl hS)
          rw [real_inner_comm]; by_cases he : j = m; subst he; rw [(hi.2.1 rfl).1 hS, mul_one]; rw [hi.1 (by have := (Finset.mem_Icc.mp hj).2; omega), mul_one]
        have hwT_eq : ∑ j ∈ Finset.Icc 1 M, inner ℝ (wt j) (X n) = inner ℝ wTilde (X n) := by simp [wTilde, sum_inner]
        have hwc_eq : ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (j - 1), (∏ r ∈ Finset.Icc k (j - 1), iterLog r (t : ℝ))⁻¹ * inner ℝ (wc j k) (X n) =
            ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (j - 1), iterLogTail k j (t : ℝ) * inner ℝ (wc j k) (X n) :=
          Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k _ => by
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hico : Finset.Icc k (j - 1) = Finset.Ico k j := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            simp only [iterLogTail, hico]))
        rw [hw_sum, hwT_eq, hwc_eq]; simp only [B0]; linarith [neg_abs_le (inner ℝ wTilde (X n)), (abs_le.mp (hBwc_bd t ht)).1]
      calc Real.exp (-inner ℝ (q t) (X n)) ≤ Real.exp (B0 - ∑ j ∈ Finset.Icc 1 m, iterLog j (t : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp B0 * iterLogProd m (t : ℝ) := by
            rw [sub_eq_add_neg, Real.exp_add, hlog_sum, neg_neg, Real.exp_log (iterLogProd_anti le_rfl (fun j hj => hge j (by omega))).1]
    · intro hSp
      have hθ_gt : 1 < inner ℝ (X n) (stageW X m) := ((stage_inner_w hN hsep hm1 hm2 hm1 hm2 (Or.inr hSp)).2.1 rfl).2 hSp
      set θ := (1 + inner ℝ (X n) (stageW X m)) / 2
      have hθ : 1 < θ := by simp only [θ]; linarith
      have hδ : 0 < inner ℝ (X n) (stageW X m) - θ := by simp only [θ]; linarith
      have hrat0 : Tendsto (fun t : ℕ => ∑ j ∈ Finset.Icc (m + 1) M, (iterLog j (t : ℝ) / iterLog m (t : ℝ)) * |inner ℝ (X n) (stageW X j)|) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _j ∈ Finset.Icc (m + 1) M, (0 : ℝ) by simp]
        exact tendsto_sum_nhds (fun j hj => by simpa using (iterLog_div_zero_of_lt (by have := (Finset.mem_Icc.mp hj).1; omega)).mul_const _)
      obtain ⟨Tn, hTn⟩ := (Metric.tendsto_atTop.mp hrat0) (inner ℝ (X n) (stageW X m) - θ) hδ
      refine ⟨Real.exp B0, θ, Real.exp_pos _, hθ, max T_b Tn, fun t ht => ?_⟩
      have hge := hge_b t (le_trans (le_max_left _ _) ht)
      have hpm : 0 < iterLog m (t : ℝ) := by linarith [hge m hm2]
      have htail_err : ∑ j ∈ Finset.Icc (m + 1) M, iterLog j (t : ℝ) * |inner ℝ (X n) (stageW X j)| ≤ (inner ℝ (X n) (stageW X m) - θ) * iterLog m (t : ℝ) := by
        have h1 := hTn t (le_trans (le_max_right _ _) ht)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun j hj => mul_nonneg (div_nonneg (by linarith [hge j (Finset.mem_Icc.mp hj).2]) (le_of_lt hpm)) (abs_nonneg _)))] at h1
        have hm := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hpm)
        have hrew : (∑ j ∈ Finset.Icc (m + 1) M, iterLog j (t : ℝ) / iterLog m (t : ℝ) * |inner ℝ (X n) (stageW X j)|) * iterLog m (t : ℝ) =
            ∑ j ∈ Finset.Icc (m + 1) M, iterLog j (t : ℝ) * |inner ℝ (X n) (stageW X j)| := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; field_simp [ne_of_gt hpm]
        linarith
      have hip_lb : (∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ)) + θ * iterLog m (t : ℝ) - B0 ≤ inner ℝ (q t) (X n) := by
        simp only [q, sum_inner, inner_add_left, inner_smul_left, RCLike.conj_to_real, Finset.sum_add_distrib]
        have hsplit : Finset.Icc 1 M = Finset.Icc 1 (m - 1) ∪ insert m (Finset.Icc (m + 1) M) := by ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (insert m (Finset.Icc (m + 1) M)) := Finset.disjoint_left.mpr (fun x h1 h2 => by simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega)
        have hw_sum : ∑ j ∈ Finset.Icc 1 M, iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) ≥ (∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ)) + θ * iterLog m (t : ℝ) := by
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hhead : ∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) = ∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ) :=
            Finset.sum_congr rfl (fun j hj => by rw [real_inner_comm, (stage_inner_w hN hsep hm1 hm2 (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega) (Or.inr hSp)).1 (by have := (Finset.mem_Icc.mp hj).2; omega), mul_one])
          have htail : -(inner ℝ (X n) (stageW X m) - θ) * iterLog m (t : ℝ) ≤ ∑ j ∈ Finset.Icc (m + 1) M, iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) := by
            have hsum := Finset.sum_le_sum (s := Finset.Icc (m + 1) M) (fun j hj => by
              have hnn : 0 ≤ iterLog j (t : ℝ) := le_trans zero_le_one (hge j (Finset.mem_Icc.mp hj).2)
              calc -(iterLog j (t : ℝ) * |inner ℝ (X n) (stageW X j)|)
                  ≤ iterLog j (t : ℝ) * inner ℝ (X n) (stageW X j) := by
                    have := mul_le_mul_of_nonneg_left (neg_abs_le (inner ℝ (X n) (stageW X j))) hnn
                    linarith only [this]
                _ = iterLog j (t : ℝ) * inner ℝ (stageW X j) (X n) := by rw [real_inner_comm])
            rw [Finset.sum_neg_distrib] at hsum; linarith only [hsum, htail_err]
          rw [hhead, show inner ℝ (stageW X m) (X n) = inner ℝ (X n) (stageW X m) from real_inner_comm _ _]
          linarith only [htail]
        have hwT_eq : ∑ j ∈ Finset.Icc 1 M, inner ℝ (wt j) (X n) = inner ℝ wTilde (X n) := by simp [wTilde, sum_inner]
        have hwc_eq : ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (j - 1), (∏ r ∈ Finset.Icc k (j - 1), iterLog r (t : ℝ))⁻¹ * inner ℝ (wc j k) (X n) =
            ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (j - 1), iterLogTail k j (t : ℝ) * inner ℝ (wc j k) (X n) :=
          Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k _ => by
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hico : Finset.Icc k (j - 1) = Finset.Ico k j := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            simp only [iterLogTail, hico]))
        rw [hwT_eq, hwc_eq]; simp only [B0]; linarith only [hw_sum, neg_abs_le (inner ℝ wTilde (X n)), (abs_le.mp (hBwc_bd t (le_trans (le_max_left _ _) ht))).1]
      have hlog_sum : -(∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ)) = Real.log (iterLogProd (m - 1) (t : ℝ)) := by
        have hfp : Real.exp (-(∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ))) = iterLogProd (m - 1) (t : ℝ) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]; simp only [iterLogProd]
          refine Finset.prod_nbij (fun j => j - 1) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun a ha b hb h => by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; dsimp at h; omega)
            (fun r hr => ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel r 1⟩)
            (fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              rw [Real.exp_neg, show iterLog j (t : ℝ) = Real.log (iterLog (j - 1) (t : ℝ)) by cases j with | zero => omega | succ r => exact iterLog_succ_eq r (t : ℝ),
                Real.exp_log (by linarith [hge (j - 1) (by omega)])])
        rw [← hfp, Real.log_exp]
      have hiter_eq : Real.exp (-θ * iterLog m (t : ℝ)) = (iterLog (m - 1) (t : ℝ)) ^ (-θ) := by
        have hpos : 0 < iterLog (m - 1) (t : ℝ) := by linarith [hge (m - 1) (by omega)]
        rw [show iterLog m (t : ℝ) = Real.log (iterLog (m - 1) (t : ℝ)) by cases m with | zero => omega | succ r => exact iterLog_succ_eq r (t : ℝ),
          mul_comm (-θ), ← Real.rpow_def_of_pos hpos]
      calc Real.exp (-inner ℝ (q t) (X n)) ≤ Real.exp (B0 + (-(∑ j ∈ Finset.Icc 1 (m - 1), iterLog j (t : ℝ))) + (-θ * iterLog m (t : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp B0 * (iterLogProd (m - 1) (t : ℝ) * (iterLog (m - 1) (t : ℝ)) ^ (-θ)) := by
            rw [Real.exp_add, Real.exp_add, hlog_sum, Real.exp_log (iterLogProd_anti le_rfl (fun j hj => hge j (by omega))).1, hiter_eq]; ring
  -- Per-sample summable κ2_n bounding the exponential-tail error on sample n
  have hκn_ex : ∀ n : Fin N, ∃ κn : ℕ → ℝ, (∀ t, 0 ≤ κn t) ∧ Summable κn ∧ ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t →
      (if ∃ m, 1 ≤ m ∧ m ≤ M ∧ n ∈ stageS X m
        then η * (-deriv ℓ (inner ℝ (w t) (X n)) - Real.exp (-inner ℝ (q t) (X n))) * inner ℝ (X n) (r t)
        else η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) ≤ κn t := by
    intro n
    obtain ⟨m, ⟨hm1, hm2, hhit⟩, huniq⟩ := stage_partition hN hsep n
    rcases hhit with hS | hSp
    · obtain ⟨Cn, hCn, Tqn, hqn⟩ := (hq_exp_lb n m hm1 hm2).1 hS
      obtain ⟨Tp, hTp⟩ := summable_iterLogProd_rpow hm1 hμp
      obtain ⟨Tm, hTm⟩ := summable_iterLogProd_rpow hm1 hμm
      set Ts := max (max Tp Tm) T_b
      have hTp' : Summable (fun t : ℕ => if Ts ≤ t then (iterLogProd m (t : ℝ)) ^ (1 + μp) else 0) :=
        summable_mono_tail (le_trans (le_max_left _ _) (le_max_left _ _)) hTp (fun t ht =>
          Real.rpow_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht) j (by omega))).1) _)
      have hTm' : Summable (fun t : ℕ => if Ts ≤ t then (iterLogProd m (t : ℝ)) ^ (1 + μm) else 0) :=
        summable_mono_tail (le_trans (le_max_right _ _) (le_max_left _ _)) hTm (fun t ht =>
          Real.rpow_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht) j (by omega))).1) _)
      set A := η * Cn ^ (1 + μp) * (1 + μp)⁻¹ + η * Real.exp (1 + μm) * Cn ^ (1 + μm)
      have hA_nn : 0 ≤ A := by positivity
      let κn : ℕ → ℝ := fun t => if Ts ≤ t then A * ((iterLogProd m (t : ℝ)) ^ (1 + μp) + (iterLogProd m (t : ℝ)) ^ (1 + μm)) else 0
      refine ⟨κn, fun t => by
          simp only [κn]; split_ifs with ht
          · exact mul_nonneg hA_nn (add_nonneg
              (Real.rpow_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht) j (by omega))).1) _)
              (Real.rpow_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht) j (by omega))).1) _))
          · exact le_rfl,
        ((hTp'.add hTm').mul_left A).congr (fun t => by simp only [κn]; split_ifs <;> simp),
        max (max Tqn (TuF n)) Ts, fun t ht => ?_⟩
      have ht_q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
      have ht_u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
      have ht_s := le_trans (le_max_right _ _) ht
      have ht_b := le_trans (le_max_right _ _) ht_s
      have hq_pos : 0 < Real.exp (-inner ℝ (q t) (X n)) := Real.exp_pos _
      have hq_le := hqn t ht_q
      have hu_gt : U_cut < inner ℝ (w t) (X n) := Classical.choose_spec (hTu n) t ht_u
      have hu_eq : inner ℝ (w t) (X n) = inner ℝ (q t) (X n) + inner ℝ (X n) (r t) := by
        simp only [r, inner_sub_right, real_inner_comm (X n)]; ring
      have hex_m : ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ n ∈ stageS X m' := ⟨m, hm1, hm2, hS⟩
      simp only [if_pos hex_m, κn, if_pos ht_s]
      set z := inner ℝ (X n) (r t)
      have hfp : 0 < iterLogProd m (t : ℝ) := (iterLogProd_anti le_rfl (fun j hj => hge_b t ht_b j (by omega))).1
      have hpow_p_nn : 0 ≤ (iterLogProd m (t : ℝ)) ^ (1 + μp) := Real.rpow_nonneg (le_of_lt hfp) _
      have hpow_m_nn : 0 ≤ (iterLogProd m (t : ℝ)) ^ (1 + μm) := Real.rpow_nonneg (le_of_lt hfp) _
      by_cases hz : 0 ≤ z
      · have h1 := hup _ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu_gt)
        have hdiff : -deriv ℓ (inner ℝ (w t) (X n)) - Real.exp (-inner ℝ (q t) (X n)) ≤
            Real.exp (-(1 + μp) * inner ℝ (w t) (X n)) := by
          have he1 : Real.exp (-inner ℝ (w t) (X n)) ≤ Real.exp (-inner ℝ (q t) (X n)) := Real.exp_le_exp.mpr (by rw [hu_eq]; linarith)
          have he2 : Real.exp (-μp * inner ℝ (w t) (X n)) * Real.exp (-inner ℝ (w t) (X n)) = Real.exp (-(1 + μp) * inner ℝ (w t) (X n)) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
        have hsplit : Real.exp (-(1 + μp) * inner ℝ (w t) (X n)) =
            (Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μp) * Real.exp (-(1 + μp) * z) := by
          rw [← Real.exp_mul, hu_eq, ← Real.exp_add]; congr 1; ring
        have hpow_le : (Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μp) ≤ Cn ^ (1 + μp) * (iterLogProd m (t : ℝ)) ^ (1 + μp) := by
          rw [← Real.mul_rpow (le_of_lt hCn) (le_of_lt hfp)]; exact Real.rpow_le_rpow (le_of_lt hq_pos) hq_le (by linarith)
        have hz_bd : Real.exp (-(1 + μp) * z) * z ≤ (1 + μp)⁻¹ := exp_neg_mul_nonneg_le_const (by linarith) z
        calc η * (-deriv ℓ (inner ℝ (w t) (X n)) - Real.exp (-inner ℝ (q t) (X n))) * z
            ≤ η * (Real.exp (-(1 + μp) * inner ℝ (w t) (X n)) * z) := by nlinarith [mul_nonneg (le_of_lt hη0) hz]
          _ = η * ((Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μp) * (Real.exp (-(1 + μp) * z) * z)) := by rw [hsplit]; ring
          _ ≤ η * ((Cn ^ (1 + μp) * (iterLogProd m (t : ℝ)) ^ (1 + μp)) * (1 + μp)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hpow_le hz_bd (mul_nonneg (le_of_lt (Real.exp_pos _)) hz) (by positivity)) (le_of_lt hη0)
          _ = (η * Cn ^ (1 + μp) * (1 + μp)⁻¹) * (iterLogProd m (t : ℝ)) ^ (1 + μp) := by ring
          _ ≤ A * ((iterLogProd m (t : ℝ)) ^ (1 + μp) + (iterLogProd m (t : ℝ)) ^ (1 + μm)) := by
              have hA1 : η * Cn ^ (1 + μp) * (1 + μp)⁻¹ ≤ A := by
                simp only [A]; exact le_add_of_nonneg_right (by positivity)
              exact le_trans (mul_le_mul_of_nonneg_right hA1 hpow_p_nn)
                (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpow_m_nn) hA_nn)
      · push Not at hz; set s := -z; have hs : 0 < s := by linarith
        have h1 := hlo _ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu_gt)
        have hstep : η * (-deriv ℓ (inner ℝ (w t) (X n)) - Real.exp (-inner ℝ (q t) (X n))) * z ≤
            η * Real.exp (-inner ℝ (q t) (X n)) * (1 - Real.exp s * (1 - Real.exp (-μm * inner ℝ (w t) (X n)))) * s := by
          have he_w : Real.exp (-inner ℝ (w t) (X n)) = Real.exp (-inner ℝ (q t) (X n)) * Real.exp s := by
            rw [← Real.exp_add, hu_eq]; congr 1; simp only [s, z]; ring
          rw [he_w] at h1
          have hsub : -deriv ℓ (inner ℝ (w t) (X n)) - Real.exp (-inner ℝ (q t) (X n)) ≥
              -Real.exp (-inner ℝ (q t) (X n)) * (1 - Real.exp s * (1 - Real.exp (-μm * inner ℝ (w t) (X n)))) := by
            linarith only [h1]
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (le_of_lt hη0)) (le_of_lt hs)
          rw [show z = -s by simp [s]]; linarith only [hmul]
        by_cases hbig : 1 < s
        · have he_small : Real.exp (-μm * inner ℝ (w t) (X n)) ≤ 1 / 4 := by
            have hge4 : Real.log 4 / μm < inner ℝ (w t) (X n) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu_gt
            have hmul : -μm * inner ℝ (w t) (X n) ≤ -Real.log 4 := by
              have := mul_le_mul_of_nonneg_left (le_of_lt hge4) (le_of_lt hμm); field_simp [ne_of_gt hμm] at this; linarith
            calc _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr hmul
              _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
          have he_ge2 : (2 : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
          have hbr_np : 1 - Real.exp s * (1 - Real.exp (-μm * inner ℝ (w t) (X n))) ≤ 0 := by nlinarith [Real.exp_pos s]
          exact le_trans hstep (le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hη0) (le_of_lt hq_pos)) hbr_np) (le_of_lt hs)) (by positivity))
        · push Not at hbig
          have hbr_le : 1 - Real.exp s * (1 - Real.exp (-μm * inner ℝ (w t) (X n))) ≤ Real.exp s * Real.exp (-μm * inner ℝ (w t) (X n)) := by linarith [Real.add_one_le_exp s]
          have hprod_le : Real.exp (-inner ℝ (q t) (X n)) * (Real.exp s * Real.exp (-μm * inner ℝ (w t) (X n))) =
              (Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μm) * Real.exp ((1 + μm) * s) := by
            calc Real.exp (-inner ℝ (q t) (X n)) * (Real.exp s * Real.exp (-μm * inner ℝ (w t) (X n)))
                = Real.exp (-inner ℝ (q t) (X n) + (s + -μm * inner ℝ (w t) (X n))) := by rw [← Real.exp_add, ← Real.exp_add]
              _ = Real.exp (-inner ℝ (q t) (X n) * (1 + μm) + (1 + μm) * s) := by congr 1; rw [hu_eq]; simp only [s, z]; ring
              _ = (Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μm) * Real.exp ((1 + μm) * s) := by rw [Real.exp_add, Real.exp_mul]
          have hpow_le : (Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μm) ≤ Cn ^ (1 + μm) * (iterLogProd m (t : ℝ)) ^ (1 + μm) := by
            rw [← Real.mul_rpow (le_of_lt hCn) (le_of_lt hfp)]; exact Real.rpow_le_rpow (le_of_lt hq_pos) hq_le (by linarith)
          have hes : Real.exp ((1 + μm) * s) ≤ Real.exp (1 + μm) := Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 1 + μm by linarith); linarith only [this])
          refine le_trans hstep ?_
          calc η * Real.exp (-inner ℝ (q t) (X n)) * (1 - Real.exp s * (1 - Real.exp (-μm * inner ℝ (w t) (X n)))) * s
              ≤ η * (Real.exp (-inner ℝ (q t) (X n)) * (Real.exp s * Real.exp (-μm * inner ℝ (w t) (X n)))) * s :=
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_le (mul_nonneg (le_of_lt hη0) (le_of_lt hq_pos))) (le_of_lt hs)).trans_eq' (by ring) |>.trans_eq (by ring)
            _ = η * ((Real.exp (-inner ℝ (q t) (X n))) ^ (1 + μm) * Real.exp ((1 + μm) * s)) * s := by rw [hprod_le]
            _ ≤ η * ((Cn ^ (1 + μm) * (iterLogProd m (t : ℝ)) ^ (1 + μm)) * Real.exp (1 + μm)) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hpow_le hes (le_of_lt (Real.exp_pos _)) (by positivity)) (le_of_lt hη0)) hbig (le_of_lt hs) (by positivity)
            _ = (η * Real.exp (1 + μm) * Cn ^ (1 + μm)) * (iterLogProd m (t : ℝ)) ^ (1 + μm) := by ring
            _ ≤ A * ((iterLogProd m (t : ℝ)) ^ (1 + μp) + (iterLogProd m (t : ℝ)) ^ (1 + μm)) := by
                have hA2 : η * Real.exp (1 + μm) * Cn ^ (1 + μm) ≤ A := by
                  simp only [A]; exact le_add_of_nonneg_left (by positivity)
                exact le_trans (mul_le_mul_of_nonneg_right hA2 hpow_m_nn)
                  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpow_p_nn) hA_nn)
    · obtain ⟨Cn, θ, hCn, hθ, Tqn, hqn⟩ := (hq_exp_lb n m hm1 hm2).2 hSp
      obtain ⟨Tθ, hTθ⟩ := summable_iterLogProd_theta hm1 hθ
      set Ts := max Tθ T_b
      have hTθ' : Summable (fun t : ℕ => if Ts ≤ t then iterLogProd (m - 1) (t : ℝ) * (iterLog (m - 1) (t : ℝ)) ^ (-θ) else 0) :=
        summable_mono_tail (le_max_left _ _) hTθ (fun t ht =>
          mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht) j (by omega))).1)
            (Real.rpow_nonneg (le_trans zero_le_one (hge_b t (le_trans (le_max_right _ _) ht) (m - 1) (by omega))) _))
      let κn : ℕ → ℝ := fun t => if Ts ≤ t then (2 * η * Cn) * (iterLogProd (m - 1) (t : ℝ) * (iterLog (m - 1) (t : ℝ)) ^ (-θ)) else 0
      refine ⟨κn, fun t => by
          simp only [κn]; split_ifs with ht
          · exact mul_nonneg (by positivity) (mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht) j (by omega))).1)
              (Real.rpow_nonneg (le_trans zero_le_one (hge_b t (le_trans (le_max_right _ _) ht) (m - 1) (by omega))) _))
          · exact le_rfl,
        (hTθ'.mul_left (2 * η * Cn)).congr (fun t => by simp only [κn]; split_ifs <;> simp),
        max (max Tqn (TuF n)) Ts, fun t ht => ?_⟩
      have ht_q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
      have ht_u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
      have ht_s := le_trans (le_max_right _ _) ht
      have hnot_ex : ¬ ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ n ∈ stageS X m' := by
        rintro ⟨m', hm1', hm2', hS'⟩
        have heq := huniq m' ⟨hm1', hm2', Or.inl hS'⟩; subst heq
        have h1 := ((stage_inner_w hN hsep hm1 hm2 hm1 hm2 (Or.inl hS')).2.1 rfl).1 hS'
        have h2 := ((stage_inner_w hN hsep hm1 hm2 hm1 hm2 (Or.inr hSp)).2.1 rfl).2 hSp
        linarith
      simp only [if_neg hnot_ex, κn, if_pos ht_s]
      set z := inner ℝ (X n) (r t)
      by_cases hz : 0 ≤ z
      · have hu_gt := Classical.choose_spec (hTu n) t ht_u
        have hu_eq : inner ℝ (w t) (X n) = inner ℝ (q t) (X n) + z := by simp only [z, r, inner_sub_right, real_inner_comm (X n)]; ring
        have h1 := hup _ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu_gt)
        have hwnn : 0 ≤ inner ℝ (w t) (X n) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hu_gt)
        have hep1 : Real.exp (-μp * inner ℝ (w t) (X n)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hμp]) hwnn)
        have h2 : -deriv ℓ (inner ℝ (w t) (X n)) ≤ 2 * Real.exp (-inner ℝ (q t) (X n)) * Real.exp (-z) := by
          have he : Real.exp (-inner ℝ (w t) (X n)) = Real.exp (-inner ℝ (q t) (X n)) * Real.exp (-z) := by
            rw [hu_eq, neg_add, Real.exp_add]
          have hle2 : (1 + Real.exp (-μp * inner ℝ (w t) (X n))) * Real.exp (-inner ℝ (w t) (X n)) ≤ 2 * Real.exp (-inner ℝ (w t) (X n)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hep1]) (le_of_lt (Real.exp_pos _))
          linarith only [h1, hle2, he]
        calc η * (-deriv ℓ (inner ℝ (w t) (X n))) * z
            ≤ η * (2 * Real.exp (-inner ℝ (q t) (X n)) * (Real.exp (-z) * z)) := by
              have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (le_of_lt hη0)) hz
              linarith only [hm]
          _ ≤ 2 * η * Real.exp (-inner ℝ (q t) (X n)) := by
              have hm := mul_le_mul_of_nonneg_left (exp_neg_mul_le_one z) (show 0 ≤ 2 * η * Real.exp (-inner ℝ (q t) (X n)) by positivity)
              linarith only [hm]
          _ ≤ (2 * η * Cn) * (iterLogProd (m - 1) (t : ℝ) * (iterLog (m - 1) (t : ℝ)) ^ (-θ)) := by
              have hm := mul_le_mul_of_nonneg_left (hqn t ht_q) (show 0 ≤ 2 * η by positivity)
              linarith only [hm]
      · have hnp : η * (-deriv ℓ (inner ℝ (w t) (X n))) * z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hη0) (by linarith [hloss.2.2.2.1 (inner ℝ (w t) (X n))])) (by linarith)
        exact le_trans hnp (mul_nonneg (by positivity) (mul_nonneg (le_of_lt (iterLogProd_anti le_rfl (fun j hj => hge_b t (le_trans (le_max_right _ _) ht_s) j (by omega))).1)
          (Real.rpow_nonneg (le_trans zero_le_one (hge_b t (le_trans (le_max_right _ _) ht_s) (m - 1) (by omega))) _)))
  -- Assemble global κ1, κ2 (absorbing finite t < T_all into κ2!)
  let κ2f : Fin N → ℕ → ℝ := fun n => Classical.choose (hκn_ex n)
  let TnF : Fin N → ℕ := fun n => Classical.choose (Classical.choose_spec (hκn_ex n)).2.2
  set T_all := max (max T_res T_b) (Finset.univ.sup TnF)
  let κ1 : ℕ → ℝ := fun t => κ_res t + κ_q t
  let κ2 : ℕ → ℝ := fun t => (∑ n : Fin N, κ2f n t) + if t < T_all then max (inner ℝ (r (t + 1) - r t) (r t)) 0 else 0
  have hκ1_nn : ∀ t, 0 ≤ κ1 t := fun t => add_nonneg (hκ_res_nn t) (hκq_nn t)
  have hκ2_nn : ∀ t, 0 ≤ κ2 t := fun t => add_nonneg (Finset.sum_nonneg (fun n _ => (Classical.choose_spec (hκn_ex n)).1 t)) (by split_ifs; exact le_max_right _ _; exact le_rfl)
  have hκ1_s : Summable κ1 := hκ_res_s.add hκq_s
  have hfin_s : Summable (fun t : ℕ => if t < T_all then max (inner ℝ (r (t + 1) - r t) (r t)) 0 else 0) :=
    summable_of_ne_finset_zero (s := Finset.range T_all) (fun t ht => by simp [show ¬ t < T_all by simpa using ht])
  have hκ2_s : Summable κ2 := (summable_sum (fun n _ => (Classical.choose_spec (hκn_ex n)).2.1)).add hfin_s
  refine ⟨κ1, κ2, hκ1_nn, hκ2_nn, hκ1_s, hκ2_s, fun t _ => ?_⟩
  by_cases ht : T_all ≤ t
  · have ht_res := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht_b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have hstep_eq : inner ℝ (r (t + 1) - r t) (r t) =
        inner ℝ ((∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m) - (q (t + 1) - q t)) (r t) +
        inner ℝ ((∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n) -
          (∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m)) (r t) +
        ∑ n : Fin N, (if ∃ m, 1 ≤ m ∧ m ≤ M ∧ n ∈ stageS X m
          then η * (-deriv ℓ (inner ℝ (w t) (X n)) - Real.exp (-inner ℝ (q t) (X n))) * inner ℝ (X n) (r t)
          else η * (-deriv ℓ (inner ℝ (w t) (X n))) * inner ℝ (X n) (r t)) := by
      have hvec : r (t + 1) - r t =
          ((∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m) - (q (t + 1) - q t)) +
          ((∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n) -
            (∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m)) +
          ((-(η • empGrad X ℓ (w t))) - ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n) := by
        simp only [r, w, gdIter]; abel
      rw [hvec, inner_add_left, inner_add_left]; congr 1
      have hdisj_S : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (stageS X) := fun m1 hm1 m2 hm2 hne =>
        Finset.disjoint_left.mpr (fun n h1 h2 => by
          obtain ⟨_, _, hu⟩ := stage_partition hN hsep n
          exact hne ((hu m1 ⟨(Finset.mem_Icc.mp hm1).1, (Finset.mem_Icc.mp hm1).2, Or.inl h1⟩).trans
            (hu m2 ⟨(Finset.mem_Icc.mp hm2).1, (Finset.mem_Icc.mp hm2).2, Or.inl h2⟩).symm))
      have hbi_eq : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n =
          ∑ n : Fin N, if ∃ m, 1 ≤ m ∧ m ≤ M ∧ n ∈ stageS X m then (η * Real.exp (-inner ℝ (q t) (X n))) • X n else 0 := by
        rw [← Finset.sum_biUnion hdisj_S, ← Finset.sum_filter]; congr 1; ext n; simp [Finset.mem_biUnion, Finset.mem_Icc, and_assoc]
      rw [hbi_eq, inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real, empGrad, sum_inner, sum_inner, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; split_ifs <;> simp [inner_smul_left, RCLike.conj_to_real] <;> ring
    rw [hstep_eq]
    have h1 : inner ℝ ((∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m) - (q (t + 1) - q t)) (r t) ≤ κ_q t * ‖r t‖ :=
      le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hq_diff_bd t ht_b) (norm_nonneg _))
    have hq_tail_eq : q t = ∑ m ∈ Finset.Icc 1 M, (iterLog m (t : ℝ) • stageW X m + wt m +
        ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k) := by
      apply Finset.sum_congr rfl; intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      congr 1; apply Finset.sum_congr rfl; intro k _
      have hico : Finset.Icc k (m - 1) = Finset.Ico k m := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      simp only [iterLogTail, hico]
    have h2 : inner ℝ ((∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (q t) (X n))) • X n) -
        (∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m)) (r t) ≤ κ_res t * ‖r t‖ := by
      have hres : ‖(∑ m ∈ Finset.Icc 1 M, iterLogProd m (t : ℝ) • stageW X m) -
          (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ stageS X m, (η * Real.exp (-inner ℝ (∑ m ∈ Finset.Icc 1 M,
            (iterLog m (t : ℝ) • stageW X m + wt m + ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k)) (X n))) • X n)‖ ≤ κ_res t :=
        hres_bd t ht_res
      rw [← hq_tail_eq] at hres
      exact le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hres) (norm_nonneg _))
    have h3 : ∑ n : Fin N, _ ≤ ∑ n : Fin N, κ2f n t := Finset.sum_le_sum (fun n _ =>
      (Classical.choose_spec (Classical.choose_spec (hκn_ex n)).2.2) t (le_trans (Finset.le_sup (f := TnF) (Finset.mem_univ n)) (le_trans (le_max_right _ _) ht)))
    simp only [κ1, κ2, show ¬ t < T_all by omega, ↓reduceIte, add_zero]; linarith
  · have hlt : t < T_all := lt_of_not_ge ht
    simp only [κ2, if_pos hlt]
    linarith [le_max_left (inner ℝ (r (t + 1) - r t) (r t)) 0, mul_nonneg (hκ1_nn t) (norm_nonneg (r t)),
      Finset.sum_nonneg (fun n (_ : n ∈ Finset.univ) => (Classical.choose_spec (hκn_ex n)).1 t)]

theorem prove_claim_12 : claim_12 := by
  intro N d hN hd X ℓ β η w0 hsep hloss htail hη0 hη1
  set M := stageM X
  have hM1 : 1 ≤ M := stageM_pos hN hsep
  -- 1. Construct wt : ℕ → Euc d satisfying isWTildeSeq X η M wt by recursion on m!
  have hwt_ex : ∃ wt : ℕ → Euc d, isWTildeSeq X η M wt := by
    have hbuild : ∀ k : ℕ, k ≤ M → ∃ wt : ℕ → Euc d, isWTildeSeq X η k wt := by
      intro k; induction k with
      | zero => exact fun _ => ⟨fun _ => 0, fun _ h1 h2 => by omega⟩
      | succ k ih =>
        intro hkM
        obtain ⟨wt0, hwt0⟩ := ih (by omega)
        let βk : Fin N → ℝ := fun n => η * Real.exp (-(∑ j ∈ Finset.Icc 1 k, inner ℝ (wt0 j) (X n)))
        obtain ⟨wm, hp0, hpb0, hsol⟩ := exists_wTilde_stage hN hsep (Nat.succ_pos k) hkM βk (fun n _ => mul_pos hη0 (Real.exp_pos _))
        let wt1 : ℕ → Euc d := fun j => if j = k + 1 then wm else wt0 j
        refine ⟨wt1, fun m hm1 hm2 => ?_⟩
        by_cases hme : m = k + 1
        · subst hme
          refine ⟨by simpa [wt1] using hp0, by simpa [wt1] using hpb0, ?_⟩
          rw [Finset.smul_sum, ← hsol]
          apply Finset.sum_congr rfl; intro n _
          rw [smul_smul]; congr 1
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hrest : ∑ j ∈ Finset.Icc 1 k, inner ℝ (wt1 j) (X n) = ∑ j ∈ Finset.Icc 1 k, inner ℝ (wt0 j) (X n) :=
            Finset.sum_congr rfl (fun j hj => by simp [wt1, show j ≠ k + 1 by have := (Finset.mem_Icc.mp hj).2; omega])
          simp only [wt1, ↓reduceIte, hrest, βk, neg_add, Real.exp_add, real_inner_comm (X n) wm]; ring
        · have hm_le : m ≤ k := by omega
          have hprev := hwt0 m hm1 hm_le
          refine ⟨by simp [wt1, hme, hprev.1], by simp [wt1, hme, hprev.2.1], ?_⟩
          have hsum_eq : ∀ n : Fin N, ∑ j ∈ Finset.Icc 1 m, inner ℝ (wt1 j) (X n) = ∑ j ∈ Finset.Icc 1 m, inner ℝ (wt0 j) (X n) :=
            fun n => Finset.sum_congr rfl (fun j hj => by simp [wt1, show j ≠ k + 1 by have := (Finset.mem_Icc.mp hj).2; omega])
          simpa [hsum_eq] using hprev.2.2
    exact hbuild M le_rfl
  obtain ⟨wt, hwt⟩ := hwt_ex
  set wTilde := ∑ m ∈ Finset.Icc 1 M, wt m
  -- 2. Construct wc : ℕ → ℕ → Euc d using prove_claim_17!
  have hwc_ex : ∀ m : ℕ, ∃ wcm : ℕ → Euc d, 2 ≤ m → m ≤ M → isWCheckSystem X wTilde m wcm := fun m => by
    by_cases hm : 2 ≤ m ∧ m ≤ M
    · obtain ⟨wcm, huniq, _⟩ := prove_claim_17 N d hN hd X wTilde m hsep hm.1
      exact ⟨wcm, fun _ _ => huniq.2⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  let wc : ℕ → ℕ → Euc d := fun m => Classical.choose (hwc_ex m)
  have hwc : ∀ m : ℕ, 2 ≤ m → m ≤ M → isWCheckSystem X wTilde m (wc m) := fun m h1 h2 => Classical.choose_spec (hwc_ex m) h1 h2
  -- 3. Apply prove_claim_13 + prove_claim_14 (lem: PhiSum)!
  set w := gdIter X ℓ η w0
  set q : ℕ → Euc d := fun t => ∑ m ∈ Finset.Icc 1 M,
    (iterLog m (t : ℝ) • stageW X m + wt m +
      ∑ k ∈ Finset.Icc 1 (m - 1), (∏ r ∈ Finset.Icc k (m - 1), iterLog r (t : ℝ))⁻¹ • wc m k)
  set r := fun t : ℕ => w t - q t
  obtain ⟨κ1, κ2, hκ1_nn, hκ2_nn, hκ1_s, hκ2_s, hcorr⟩ := prove_claim_13 N d hN hd X ℓ β η w0 wt wc hsep hloss htail hη0 hη1 hwt hwc
  -- Show ‖r(t+1) - r(t)‖^2 is summable (from claim_9 + ‖q(t+1) - q(t)‖ = O(1/t))
  have hsm := empLoss_betaSmooth hN hsep hloss
  have hgd := prove_claim_9 d (empLoss X ℓ) (empGrad X ℓ) (β * sigmaMaxSq X) η w0 hsm
    (fun v => Finset.sum_nonneg (fun n _ => le_of_lt (hloss.2.2.1 _))) hη0 hη1
  have hEqGD : gdGen (empGrad X ℓ) η w0 = w := by funext t; induction t with | zero => rfl | succ t ih => simp [gdGen, w, gdIter, ih]
  rw [hEqGD] at hgd
  obtain ⟨Tq, hTq3, hge_q, _, _⟩ := summable_q_err_basis_clean M
  set Cq := (∑ m ∈ Finset.Icc 1 M, ((m : ℝ) + 1) * ‖stageW X m‖) +
      (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), (m : ℝ) * ‖wc m k‖)
  have hq_step_le : ∀ t : ℕ, Tq ≤ t → ‖q (t + 1) - q t‖ ≤ Cq * (t : ℝ)⁻¹ := fun t ht => by
    have hge := hge_q t ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by simpa [iterLog] using hge 0 (Nat.zero_le M)
    have htp : (0 : ℝ) < (t : ℝ) := by linarith
    have heq : q (t + 1) - q t =
        (∑ m ∈ Finset.Icc 1 M, (iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ)) • stageW X m) +
        (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), (iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ)) • wc m k) := by
      have hico : ∀ k m : ℕ, 1 ≤ m → Finset.Icc k (m - 1) = Finset.Ico k m := fun k m hm => by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      simp only [q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have htail_eq : ∀ s : ℝ, ∑ k ∈ Finset.Icc 1 (m - 1), (∏ r ∈ Finset.Icc k (m - 1), iterLog r s)⁻¹ • wc m k =
          ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m s • wc m k := fun s =>
        Finset.sum_congr rfl (fun k _ => by simp only [iterLogTail, hico k m hm1])
      rw [htail_eq ((t + 1 : ℕ) : ℝ), htail_eq (t : ℝ)]
      have hsub_tail : (∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m ((t + 1 : ℕ) : ℝ) • wc m k) -
          (∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k) =
          ∑ k ∈ Finset.Icc 1 (m - 1), (iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ)) • wc m k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => (sub_smul _ _ _).symm)
      rw [← hsub_tail]; simp only [sub_smul]; abel
    rw [heq]; refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖∑ m ∈ Finset.Icc 1 M, (iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ)) • stageW X m‖ ≤
        (∑ m ∈ Finset.Icc 1 M, ((m : ℝ) + 1) * ‖stageW X m‖) * (t : ℝ)⁻¹ := by
      rw [Finset.sum_mul]; refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun m hm => ?_))
      have hm' := Finset.mem_Icc.mp hm
      rw [norm_smul, Real.norm_eq_abs]
      have hd := iterLog_diff_bound hm'.1 (fun r hr => hge r (le_trans hr hm'.2))
      have hf := iterLogProd_le_inv hm'.1 (fun r hr => hge r (by omega))
      have hf_pos : 0 < iterLogProd m (t : ℝ) := (iterLogProd_anti (m := m) le_rfl (fun r hr => hge r (by omega))).1
      have hpow2 : (t : ℝ) ^ (-2 : ℝ) ≤ (t : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have habs : |iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ)| ≤ ((m : ℝ) + 1) * (t : ℝ)⁻¹ := by
        have htri := abs_sub_abs_le_abs_sub (iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ)) (iterLogProd m (t : ℝ))
        rw [abs_of_pos hf_pos] at htri
        have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        calc |iterLog m ((t + 1 : ℕ) : ℝ) - iterLog m (t : ℝ)|
            ≤ iterLogProd m (t : ℝ) + (m : ℝ) * (t : ℝ) ^ (-2 : ℝ) := by linarith
          _ ≤ (t : ℝ)⁻¹ + (m : ℝ) * (t : ℝ)⁻¹ := add_le_add hf (mul_le_mul_of_nonneg_left hpow2 hm_nn)
          _ = ((m : ℝ) + 1) * (t : ℝ)⁻¹ := by ring
      calc _ ≤ ((m : ℝ) + 1) * (t : ℝ)⁻¹ * ‖stageW X m‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        _ = _ := by ring
    have h2 : ‖∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), (iterLogTail k m ((t + 1 : ℕ) : ℝ) - iterLogTail k m (t : ℝ)) • wc m k‖ ≤
        (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), (m : ℝ) * ‖wc m k‖) * (t : ℝ)⁻¹ := by
      simp only [Finset.sum_mul]; refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun m hm => le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))))
      have hm' := Finset.mem_Icc.mp hm; have hk' := Finset.mem_Icc.mp hk
      rw [norm_smul, Real.norm_eq_abs]
      have hd := iterLogTail_diff_bound hk'.1 (by omega) (fun r hr => hge r (le_trans hr hm'.2))
      have hf := iterLogProd_le_inv hk'.1 (fun r hr => hge r (by omega))
      have hpow2 : (iterLog k (t : ℝ)) ^ (-2 : ℝ) ≤ 1 := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith [hge k (by omega)]), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (by nlinarith [hge k (by omega)])
      have hle : iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ) ≤ (t : ℝ)⁻¹ :=
        le_trans (mul_le_of_le_one_right (le_of_lt (iterLogProd_anti le_rfl (fun r hr => hge r (by omega))).1) hpow2) hf
      have hprod_le : (m : ℝ) * iterLogProd k (t : ℝ) * (iterLog k (t : ℝ)) ^ (-2 : ℝ) ≤ (m : ℝ) * (t : ℝ)⁻¹ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)
      calc _ ≤ (m : ℝ) * (t : ℝ)⁻¹ * ‖wc m k‖ := mul_le_mul_of_nonneg_right (le_trans hd hprod_le) (norm_nonneg _)
        _ = _ := by ring
    simp only [Cq]; linarith
  have hdiff_summ : Summable (fun t : ℕ => ‖r (t + 1) - r t‖ ^ 2) := by
    have hmaj : Summable (fun t : ℕ => 2 * η ^ 2 * ‖empGrad X ℓ (w t)‖ ^ 2 + 2 * Cq ^ 2 * (t : ℝ) ^ (-2 : ℝ) +
        if t < Tq then ‖r (t + 1) - r t‖ ^ 2 else 0) :=
      ((hgd.1.mul_left _).add ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _)).add
        (summable_of_ne_finset_zero (s := Finset.range Tq) (fun t ht => by simp [show ¬ t < Tq by simpa using ht]))
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun t => ?_) hmaj
    by_cases ht : Tq ≤ t
    · simp only [show ¬ t < Tq by omega, ↓reduceIte, add_zero]
      have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 3) (le_trans hTq3 ht)
      have htri : ‖r (t + 1) - r t‖ ≤ η * ‖empGrad X ℓ (w t)‖ + Cq * (t : ℝ)⁻¹ := by
        rw [show r (t + 1) - r t = -(η • empGrad X ℓ (w t)) - (q (t + 1) - q t) by simp only [r, w, gdIter]; abel]
        calc _ ≤ ‖η • empGrad X ℓ (w t)‖ + ‖q (t + 1) - q t‖ := by simpa [norm_neg] using norm_sub_le (-(η • empGrad X ℓ (w t))) _
          _ ≤ η * ‖empGrad X ℓ (w t)‖ + Cq * (t : ℝ)⁻¹ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]; exact add_le_add le_rfl (hq_step_le t ht)
      have hpow2 : (t : ℝ)⁻¹ ^ 2 = (t : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt htp), Real.rpow_natCast, inv_pow]
      nlinarith [norm_nonneg (r (t + 1) - r t), sq_nonneg (η * ‖empGrad X ℓ (w t)‖ - Cq * (t : ℝ)⁻¹), hpow2]
    · simp only [if_pos (lt_of_not_ge ht)]; nlinarith [sq_nonneg ‖empGrad X ℓ (w t)‖, Real.rpow_nonneg (Nat.cast_nonneg t) (-2 : ℝ), sq_nonneg Cq]
  let φ : ℕ → ℝ := fun t => ‖r t‖
  let h : ℕ → ℝ := fun t => 2 * κ1 t
  let z : ℕ → ℝ := fun t => 2 * κ2 t + ‖r (t + 1) - r t‖ ^ 2
  have hh_s : Summable h := hκ1_s.mul_left 2
  have hz_s : Summable z := (hκ2_s.mul_left 2).add hdiff_summ
  set C1 := max 1 (∑' t : ℕ, h (t + 1))
  obtain ⟨C2, C3, hC2, hC3, hphi_bd⟩ := prove_claim_14 φ h z C1
    (fun _ => norm_nonneg _) (fun t => by simp [h]; linarith [hκ1_nn t]) (fun t => add_nonneg (by linarith [hκ2_nn t]) (sq_nonneg _))
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hh_s (le_max_right _ _) (fun t ht => by
      have hsq : ‖r (t + 1)‖ ^ 2 = ‖r (t + 1) - r t‖ ^ 2 + 2 * inner ℝ (r (t + 1) - r t) (r t) + ‖r t‖ ^ 2 := by
        have hadd : r (t + 1) = (r (t + 1) - r t) + r t := by abel
        have hn := norm_add_sq_real (r (t + 1) - r t) (r t)
        rw [← hadd] at hn; linarith
      simp only [φ, h, z]; linarith [hcorr t ht])
  set Br := max ‖r 1‖ (Real.sqrt (C2 + C3 * ∑' u : ℕ, z u))
  have hr_bd : ∀ t : ℕ, 1 ≤ t → ‖r t‖ ≤ Br := fun t ht => by
    cases t with
    | zero => omega
    | succ k =>
      by_cases hk0 : k = 0
      · subst hk0; exact le_max_left _ _
      · have h1 := hphi_bd k (by omega)
        have hsum_le : ∑ u ∈ Finset.Icc 1 k, z u ≤ ∑' u : ℕ, z u :=
          hz_s.sum_le_tsum _ (fun u _ => add_nonneg (by linarith [hκ2_nn u]) (sq_nonneg _))
        have hsq_le : ‖r (k + 1)‖ ^ 2 ≤ C2 + C3 * ∑' u : ℕ, z u := by
          simp only [φ] at h1
          linarith only [h1, mul_le_mul_of_nonneg_left hsum_le (le_of_lt hC3)]
        exact le_trans (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq_le) (le_max_right _ _)
  -- 4. Bound ‖q(t) - ∑ iterLog m t • stageW X m‖ uniformly for all t ≥ 1!
  set Bq_tail := (∑ m ∈ Finset.Icc 1 M, ‖wt m‖) + ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), ‖wc m k‖
  set Bq_fin := ∑ t ∈ Finset.range Tq, ‖q t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖
  refine ⟨Br + Bq_tail + Bq_fin + 1, by
    have : 0 ≤ Br := le_trans (norm_nonneg (r 1)) (le_max_left _ _)
    have : 0 ≤ Bq_tail := add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
    have : 0 ≤ Bq_fin := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith, fun t ht => ?_⟩
  have htri : ‖w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ ≤
      ‖r t‖ + ‖q t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ := by
    rw [show w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m = r t + (q t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m) by simp only [r]; abel]
    exact norm_add_le _ _
  have hq_bd : ‖q t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ ≤ Bq_tail + Bq_fin := by
    by_cases htq : Tq ≤ t
    · have hge := hge_q t htq
      have hdiff : q t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m =
          (∑ m ∈ Finset.Icc 1 M, wt m) + ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k := by
        simp only [q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have htail_eq : ∑ k ∈ Finset.Icc 1 (m - 1), (∏ r ∈ Finset.Icc k (m - 1), iterLog r (t : ℝ))⁻¹ • wc m k =
            ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k :=
          Finset.sum_congr rfl (fun k _ => by
            have hico : Finset.Icc k (m - 1) = Finset.Ico k m := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            simp only [iterLogTail, hico])
        rw [htail_eq]; abel
      rw [hdiff]
      have h1 : ‖∑ m ∈ Finset.Icc 1 M, wt m‖ ≤ ∑ m ∈ Finset.Icc 1 M, ‖wt m‖ := norm_sum_le _ _
      have h2 : ‖∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k‖ ≤
          ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), ‖wc m k‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun m hm => le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))))
        have hm' := Finset.mem_Icc.mp hm; have hk' := Finset.mem_Icc.mp hk
        have hpos : 0 < iterLogTail k m (t : ℝ) := inv_pos.mpr (Finset.prod_pos (fun r hr => by linarith [hge r (by have := (Finset.mem_Ico.mp hr).2; omega)]))
        have hle1 : iterLogTail k m (t : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (finset_one_le_prod_r _ (fun r hr => hge r (by have := (Finset.mem_Ico.mp hr).2; omega)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]; exact mul_le_of_le_one_left (norm_nonneg _) hle1
      have hfin_nn : 0 ≤ Bq_fin := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      simp only [Bq_tail]; linarith [norm_add_le (∑ m ∈ Finset.Icc 1 M, wt m) (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), iterLogTail k m (t : ℝ) • wc m k)]
    · have hle := Finset.single_le_sum (f := fun s => ‖q s - ∑ m ∈ Finset.Icc 1 M, iterLog m (s : ℝ) • stageW X m‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge htq))
      have htail_nn : 0 ≤ Bq_tail := add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
      linarith
  linarith [hr_bd t ht]


-- =========================================================================
-- Part 4c: Theorem 3 (claim_2), Theorem 5 (claim_4), Corollary 6 (claim_5)
-- =========================================================================

private lemma norm_unit_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {v u : E} (hv : 0 < ‖v‖) (hu : 0 < ‖u‖) :
    ‖(‖v‖)⁻¹ • v - (‖u‖)⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have heq : (‖v‖)⁻¹ • v - (‖u‖)⁻¹ • u = (‖u‖)⁻¹ • (v - u) + ((‖v‖)⁻¹ - (‖u‖)⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [heq]
  have h1 : ‖(‖u‖)⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), div_eq_inv_mul]
  have h2 : ‖((‖v‖)⁻¹ - (‖u‖)⁻¹) • v‖ = |‖u‖ - ‖v‖| / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, show (‖v‖)⁻¹ - (‖u‖)⁻¹ = (‖u‖ - ‖v‖) / (‖v‖ * ‖u‖) by field_simp [ne_of_gt hv, ne_of_gt hu],
      abs_div, abs_of_pos (mul_pos hv hu)]
    field_simp [ne_of_gt hv, ne_of_gt hu]
  have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le v u
  calc _ ≤ ‖(‖u‖)⁻¹ • (v - u)‖ + ‖((‖v‖)⁻¹ - (‖u‖)⁻¹) • v‖ := norm_add_le _ _
    _ = ‖v - u‖ / ‖u‖ + |‖u‖ - ‖v‖| / ‖u‖ := by rw [h1, h2]
    _ ≤ ‖v - u‖ / ‖u‖ + ‖v - u‖ / ‖u‖ := by gcongr
    _ = 2 * ‖v - u‖ / ‖u‖ := by ring

private lemma one_sub_cos_eq_half_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v u : E} (hv : 0 < ‖v‖) (hu : 0 < ‖u‖) :
    1 - inner ℝ v u / (‖v‖ * ‖u‖) = (1 / 2 : ℝ) * ‖(‖v‖)⁻¹ • v - (‖u‖)⁻¹ • u‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hv), abs_of_pos (inv_pos.mpr hu),
    inv_mul_cancel₀ (ne_of_gt hv), inv_mul_cancel₀ (ne_of_gt hu),
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp [ne_of_gt hv, ne_of_gt hu]; ring

private lemma loss_exp_upper {ℓ : ℝ → ℝ} {β : ℝ} (hloss : isValidLoss ℓ β) (htail : hasTightExpTail ℓ) :
    ∃ U : ℝ, ∀ u : ℝ, U ≤ u → ℓ u ≤ 2 * Real.exp (-u) := by
  obtain ⟨μp, _, hμp, _, up, _, hup, _⟩ := htail
  set U := max up 0
  refine ⟨U, fun u hu => ?_⟩
  have hbnd : ∀ x : ℝ, u ≤ x → -deriv ℓ x ≤ 2 * Real.exp (-x) := fun x hx => by
    by_cases hgt : up < x
    · have h1 := hup x hgt
      have h2 : Real.exp (-μp * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [le_max_right up 0])
      nlinarith [Real.exp_pos (-x)]
    · -- Only happens if x = up = u, use continuity of deriv ℓ
      have hxe : x = up := le_antisymm (le_of_not_gt hgt) (le_trans (le_max_left up 0) (le_trans hu hx))
      have hlim : Tendsto (fun n : ℕ => up + ((n : ℝ) + 1)⁻¹) atTop (𝓝 up) := by
        have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using tendsto_const_nhds.add this
      have hcont : Continuous (deriv ℓ) := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal β) (fun a b => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal β (le_of_lt hloss.1)]
        exact hloss.2.2.2.2.2.2.1 a b)).continuous
      have hle_seq : ∀ n : ℕ, -deriv ℓ (up + ((n : ℝ) + 1)⁻¹) ≤ 2 * Real.exp (-(up + ((n : ℝ) + 1)⁻¹)) := fun n => by
        have hp : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have h1 := hup (up + ((n : ℝ) + 1)⁻¹) (lt_add_of_pos_right up hp)
        have h2 : Real.exp (-μp * (up + ((n : ℝ) + 1)⁻¹)) ≤ 1 := by
          have hnn : 0 ≤ up + ((n : ℝ) + 1)⁻¹ := by linarith [le_trans (le_max_right up 0) (le_trans (le_trans hu hx) (le_of_eq hxe))]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hμp]) hnn)
        exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith only [h2]) (le_of_lt (Real.exp_pos _)))
      rw [hxe]
      exact le_of_tendsto_of_tendsto ((hcont.continuousAt.tendsto.comp hlim).neg)
        (((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hlim).const_mul 2)
        (Filter.Eventually.of_forall hle_seq)
  have hmono : ∀ x : ℝ, u ≤ x → ℓ u - ℓ x ≤ 2 * Real.exp (-u) - 2 * Real.exp (-x) := fun x hx => by
    let g : ℝ → ℝ := fun s => ℓ s - 2 * Real.exp (-s)
    have hgd : ∀ s : ℝ, HasDerivAt g (deriv ℓ s + 2 * Real.exp (-s)) s := fun s => by
      have h1 := (hloss.2.1 s).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => 2 * Real.exp (-t)) (-2 * Real.exp (-s)) s := by
        simpa [mul_neg] using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).const_mul 2
      have := h1.fun_sub h2; simpa [sub_neg_eq_add] using this
    have hmn : MonotoneOn g (Set.Ici u) := monotoneOn_of_deriv_nonneg (convex_Ici u)
      (fun s _ => (hgd s).continuousAt.continuousWithinAt)
      (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hgd s).deriv]; linarith [hbnd s (le_of_lt (by simpa [interior_Ici] using hs))])
    have := hmn (Set.self_mem_Ici) hx hx
    simp only [g] at this; linarith
  have hlim_rhs : Tendsto (fun x : ℝ => 2 * Real.exp (-u) - 2 * Real.exp (-x)) atTop (𝓝 (2 * Real.exp (-u))) := by
    simpa using tendsto_const_nhds.sub ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2)
  have hlim_lhs : Tendsto (fun x : ℝ => ℓ u - ℓ x) atTop (𝓝 (ℓ u)) := by
    simpa using tendsto_const_nhds.sub hloss.2.2.2.2.1
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by filter_upwards [eventually_ge_atTop u] with x hx; exact hmono x hx)

private lemma iterLog_le_iterLog2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 ≤ iterLog m (t : ℝ) ∧ iterLog m (t : ℝ) ≤ iterLog 2 (t : ℝ) := by
  have hmono_step : ∀ k : ℕ, ∀ x : ℝ, 1 ≤ iterLog k x → iterLog (k + 1) x ≤ iterLog k x := fun k x hx => by
    rw [iterLog_succ_eq]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < iterLog k x)]
  have hex : ∀ k : ℕ, ∃ Tk : ℕ, ∀ t : ℕ, Tk ≤ t → 1 ≤ iterLog k (t : ℝ) := fun k => by
    induction k with
    | zero => exact ⟨1, fun t ht => by simp [iterLog]; exact_mod_cast ht⟩
    | succ k ih =>
      obtain ⟨Tk, hTk⟩ := ih
      have hdiv : Tendsto (fun t : ℕ => iterLog k (t : ℝ)) atTop atTop := iterLog_tendsto_atTop k
      obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp (hdiv.eventually_ge_atTop (Real.exp 1))
      refine ⟨max Tk T', fun t ht => ?_⟩
      rw [iterLog_succ_eq]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hT' t (le_trans (le_max_right _ _) ht))
  obtain ⟨Tm, hTm⟩ := hex m
  have hstep_all : ∀ k : ℕ, ∃ Tk : ℕ, ∀ t : ℕ, Tk ≤ t →
      (2 ≤ k → iterLog k (t : ℝ) ≤ iterLog 2 (t : ℝ)) := by
    intro k; induction k with
    | zero => exact ⟨0, fun _ _ h => by omega⟩
    | succ k ih =>
      obtain ⟨Tk, hTk⟩ := ih
      obtain ⟨Tg, hTg⟩ := hex k
      refine ⟨max Tk Tg, fun t ht hge => ?_⟩
      by_cases hk2 : k + 1 = 2
      · rw [hk2]
      · have h2k : 2 ≤ k := by omega
        exact le_trans (hmono_step k (t : ℝ) (hTg t (le_trans (le_max_right _ _) ht)))
          (hTk t (le_trans (le_max_left _ _) ht) h2k)
  obtain ⟨Ts, hTs⟩ := hstep_all m
  exact ⟨max Tm Ts, fun t ht => ⟨by linarith [hTm t (le_trans (le_max_left _ _) ht)], hTs t (le_trans (le_max_right _ _) ht) hm⟩⟩

theorem prove_claim_2 : claim_2 := by
  intro N d hN hd
  refine ⟨?_, ?_⟩
  · intro X ℓ β η w0 hsep hloss htail hη0 hη1
    set M := stageM X
    have hM1 : 1 ≤ M := stageM_pos hN hsep
    have hm1 : isMaxMargin X (stageW X 1) := stageW1_isMaxMargin hN hsep
    obtain ⟨C, hC, hbd⟩ := prove_claim_12 N d hN hd X ℓ β η w0 hsep hloss htail hη0 hη1
    set w := gdIter X ℓ η w0
    have hiter_ex : ∀ m : ℕ, ∃ Tm : ℕ, ∀ t : ℕ, Tm ≤ t → 2 ≤ m → 0 ≤ iterLog m (t : ℝ) ∧ iterLog m (t : ℝ) ≤ Real.log (Real.log (t : ℝ)) := fun m => by
      by_cases hm : 2 ≤ m
      · obtain ⟨Tm, hTm⟩ := iterLog_le_iterLog2 hm
        exact ⟨Tm, fun t ht _ => by simpa [iterLog] using hTm t ht⟩
      · exact ⟨0, fun _ _ h => absurd h hm⟩
    let Tf : ℕ → ℕ := fun m => Classical.choose (hiter_ex m)
    set T0 := max 16 ((Finset.Icc 2 M).sup Tf)
    set Ctot := C + ∑ m ∈ Finset.Icc 2 M, ‖stageW X m‖
    have hCtot : 0 < Ctot := by linarith [Finset.sum_nonneg (fun m (_ : m ∈ Finset.Icc 2 M) => norm_nonneg (stageW X m))]
    obtain ⟨Tll, hTll⟩ := exists_nat_ge (max 3 (Real.exp (Real.exp 1)))
    set T1 := max Tll ((Finset.Icc 2 M).sup Tf)
    have hρ_bd : ∀ t : ℕ, T1 ≤ t → ‖w t - Real.log (t : ℝ) • stageW X 1‖ ≤ Ctot * Real.log (Real.log (t : ℝ)) := by
      intro t ht
      have hll_ge1 : 1 ≤ Real.log (Real.log (t : ℝ)) := by
        have he : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
        have h1 : Real.exp 1 ≤ Real.log (t : ℝ) := by
          rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1
      have hsplit : ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m =
          Real.log (t : ℝ) • stageW X 1 + ∑ m ∈ Finset.Icc 2 M, iterLog m (t : ℝ) • stageW X m := by
        have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; simp [iterLog]
      have hrew : w t - Real.log (t : ℝ) • stageW X 1 =
          (w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m) + ∑ m ∈ Finset.Icc 2 M, iterLog m (t : ℝ) • stageW X m := by
        rw [hsplit]; abel
      rw [hrew]
      have htail_bd : ‖∑ m ∈ Finset.Icc 2 M, iterLog m (t : ℝ) • stageW X m‖ ≤ (∑ m ∈ Finset.Icc 2 M, ‖stageW X m‖) * Real.log (Real.log (t : ℝ)) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 2 M, ‖iterLog m (t : ℝ) • stageW X m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc 2 M, Real.log (Real.log (t : ℝ)) * ‖stageW X m‖ := by
              apply Finset.sum_le_sum; intro m hm
              have hm' := Classical.choose_spec (hiter_ex m) t (le_trans (Finset.le_sup (f := Tf) hm) (le_trans (le_max_right _ _) ht)) (Finset.mem_Icc.mp hm).1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm'.1]; exact mul_le_mul_of_nonneg_right hm'.2 (norm_nonneg _)
          _ = _ := by rw [← Finset.mul_sum, mul_comm]
      have ht1_nat : 1 ≤ t := by
        have h3 : (3 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left (3 : ℝ) _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ))
      have h1 : ‖w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ ≤ C * Real.log (Real.log (t : ℝ)) :=
        le_trans (hbd t ht1_nat) (by nlinarith)
      exact le_trans (norm_add_le _ _) (by simp only [Ctot]; linarith)
    have hwHat_pos : 0 < ‖stageW X 1‖ := norm_pos_iff.mpr (fun hz => by have := hm1.1 ⟨0, hN⟩; simp [hz] at this; linarith)
    have hdir : Tendsto (fun t : ℕ => (‖w t‖)⁻¹ • w t) atTop (𝓝 ((‖stageW X 1‖)⁻¹ • stageW X 1)) := by
      have hratio0 : Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ)) atTop (𝓝 0) := by
        obtain ⟨Cr, hCr, hCr_bd⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
        refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℕ => Cr * (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) by
          simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul Cr)
        · filter_upwards [eventually_ge_atTop T1] with t ht
          have he : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
          have h1 : Real.exp 1 ≤ Real.log (t : ℝ) := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
          have hlog2 : 1 ≤ Real.log (Real.log (t : ℝ)) := by
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log (Real.log (t : ℝ)) := Real.log_le_log (Real.exp_pos 1) h1
          exact div_nonneg (by linarith) (by linarith [Real.exp_pos 1])
        · filter_upwards [eventually_ge_atTop T1] with t ht
          have he : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
          have hl1 : 1 ≤ Real.log (t : ℝ) := by
            have h1 : Real.exp 1 ≤ Real.log (t : ℝ) := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
            linarith [Real.add_one_le_exp (1 : ℝ)]
          have hlp : 0 < Real.log (t : ℝ) := by linarith
          have hb := hCr_bd (Real.log (t : ℝ)) hl1; simp only [Real.rpow_one] at hb
          rw [div_le_iff₀ hlp]
          calc Real.log (Real.log (t : ℝ)) ≤ Cr * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) := hb
            _ = Cr * ((Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.log (t : ℝ)) := by
                congr 1
                have hadd : (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.log (t : ℝ)) ^ (1 : ℝ) = (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ) + 1) :=
                  (Real.rpow_add hlp _ _).symm
                rw [Real.rpow_one] at hadd; rw [hadd]; norm_num
            _ = Cr * (Real.log (t : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.log (t : ℝ) := by ring
      have hdiv : Tendsto (fun t : ℕ => (Real.log (t : ℝ))⁻¹ • w t) atTop (𝓝 (stageW X 1)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (by simpa using hratio0.const_mul Ctot)
        filter_upwards [eventually_ge_atTop T1] with t ht
        have he : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
        have hlp : 0 < Real.log (t : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) (by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he)
        rw [show (Real.log (t : ℝ))⁻¹ • w t - stageW X 1 = (Real.log (t : ℝ))⁻¹ • (w t - Real.log (t : ℝ) • stageW X 1) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hlp), one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlp)]
        calc _ ≤ (Real.log (t : ℝ))⁻¹ * (Ctot * Real.log (Real.log (t : ℝ))) := mul_le_mul_of_nonneg_left (hρ_bd t ht) (inv_nonneg.mpr (le_of_lt hlp))
          _ = Ctot * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ)) := by ring
      have hprod := (hdiv.norm.inv₀ (ne_of_gt hwHat_pos)).smul hdiv
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with t ht
      have hlp : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlp), mul_inv, inv_inv, smul_smul]; congr 1; field_simp [ne_of_gt hlp]
    exact ⟨stageW X 1, hm1, ⟨Ctot, hCtot, T1, hρ_bd⟩, hdir⟩
  · filter_upwards [prove_claim_8 N d hN hd] with X hX ℓ β η w0 hsep hloss htail hη0 hη1
    obtain ⟨wHat, hm, hbd, _⟩ := hX ℓ β η w0 hsep hloss htail hη0 hη1
    exact ⟨wHat, hm, hbd⟩

theorem prove_claim_4 : claim_4 := by
  intro N d hN hd
  refine ⟨?_, ?_⟩
  · intro X ℓ β η w0 hsep hloss htail hη0 hη1
    set M := stageM X
    have hM1 : 1 ≤ M := stageM_pos hN hsep
    set wHat := stageW X 1
    have hm1 : isMaxMargin X wHat := stageW1_isMaxMargin hN hsep
    have hwHat_pos : 0 < ‖wHat‖ := norm_pos_iff.mpr (fun hz => by have := hm1.1 ⟨0, hN⟩; simp [hz] at this; linarith)
    set w := gdIter X ℓ η w0
    obtain ⟨wHat', hm', ⟨Cρ, hCρ, Tρ, hρ⟩, _⟩ := (prove_claim_2 N d hN hd).1 X ℓ β η w0 hsep hloss htail hη0 hη1
    have hww : wHat' = wHat := by
      have h1 : ‖wHat'‖ ^ 2 = ‖wHat‖ ^ 2 := le_antisymm (hm'.2 wHat hm1.1) (hm1.2 wHat' hm'.1)
      have hmid : ∀ n : Fin N, 1 ≤ inner ℝ ((1 / 2 : ℝ) • (wHat' + wHat)) (X n) := fun n => by
        rw [inner_smul_left, RCLike.conj_to_real, inner_add_left]; linarith [hm'.1 n, hm1.1 n]
      have h2 := hm'.2 _ hmid
      have hpar : ‖wHat' + wHat‖ ^ 2 + ‖wHat' - wHat‖ ^ 2 = 2 * (‖wHat'‖ ^ 2 + ‖wHat‖ ^ 2) := by rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have hsq : ‖(1 / 2 : ℝ) • (wHat' + wHat)‖ ^ 2 = ‖wHat' + wHat‖ ^ 2 / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      have hdiff_le : ‖wHat' - wHat‖ ^ 2 ≤ 0 := by linarith only [h1, h2, hpar, hsq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_le (sq_nonneg _))))
    subst hww
    obtain ⟨C12, hC12, hbd12⟩ := prove_claim_12 N d hN hd X ℓ β η w0 hsep hloss htail hη0 hη1
    obtain ⟨Tll, hTll⟩ := exists_nat_ge (max 3 (Real.exp (Real.exp 1)))
    obtain ⟨Cw, hCw_pos, hCw_bd⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 4) (by norm_num) (by norm_num)
    have hlog_ge_pos : ∀ t : ℕ, max Tρ Tll ≤ t → 0 < Real.log (t : ℝ) ∧ 1 ≤ Real.log (Real.log (t : ℝ)) := fun t ht => by
      have he : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_right _ _) ht))
      have h1 : Real.exp 1 ≤ Real.log (t : ℝ) := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
      exact ⟨lt_of_lt_of_le (Real.exp_pos 1) h1, by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1⟩
    obtain ⟨Tpos, hTpos⟩ := Filter.eventually_atTop.mp ((prove_claim_1 N d hN hd X ℓ β η w0 hsep hloss hη0 hη1).2.1.eventually_gt_atTop 0)
    set Tu := max (max Tρ Tll) Tpos
    have hrate1 : ∀ t : ℕ, Tu ≤ t → ‖(‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat‖ ≤
        (2 * Cρ / ‖wHat‖) * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ)) := fun t ht => by
      have hlp := (hlog_ge_pos t (le_trans (le_max_left _ _) ht)).1
      have hwp := hTpos t (le_trans (le_max_right _ _) ht)
      have h1 := norm_unit_sub_le hwp (show 0 < ‖Real.log (t : ℝ) • wHat‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlp]; exact mul_pos hlp hwHat_pos)
      have hunit_eq : (‖Real.log (t : ℝ) • wHat‖)⁻¹ • (Real.log (t : ℝ) • wHat) = (‖wHat‖)⁻¹ • wHat := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlp, mul_inv, smul_smul]; congr 1; field_simp [ne_of_gt hlp, ne_of_gt hwHat_pos]
      rw [hunit_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlp] at h1
      calc _ ≤ 2 * (Cρ * Real.log (Real.log (t : ℝ))) / (Real.log (t : ℝ) * ‖wHat‖) := le_trans h1 (by gcongr; exact hρ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht))
        _ = (2 * Cρ / ‖wHat‖) * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ)) := by ring
    have hrate2 : ∀ t : ℕ, Tu ≤ t → 1 - inner ℝ (w t) wHat / (‖w t‖ * ‖wHat‖) ≤
        ((1 / 2 : ℝ) * (2 * Cρ / ‖wHat‖) ^ 2) * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ)) ^ 2 := fun t ht => by
      have hwp := hTpos t (le_trans (le_max_right _ _) ht)
      rw [one_sub_cos_eq_half_sq hwp hwHat_pos]
      have h1 := hrate1 t ht
      have hsq : ‖(‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat‖ ^ 2 ≤ ((2 * Cρ / ‖wHat‖) * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ))) ^ 2 :=
        by nlinarith [norm_nonneg ((‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat)]
      nlinarith
    -- Margin gap O(1 / log t) using orthogonality wHat ⊥ stageW X m (m ≥ 2) and margin ≥ log t - C0!
    have horth_w : ∀ m : ℕ, 2 ≤ m → inner ℝ wHat (stageW X m) = 0 := fun m hm =>
      stageW_orth hN hsep (by omega : 1 ≤ 1) (by omega : 1 < m)
    have hmargin_lb : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ Tm : ℕ, ∀ t : ℕ, Tm ≤ t → ∀ n : Fin N, Real.log (t : ℝ) - C0 ≤ inner ℝ (X n) (w t) := by
      set Xmax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n : Fin N => ‖X n‖)
      obtain ⟨Tm0, hTm0_ge, hTm0⟩ := stage_margin_ge_log_ev hN hsep
      have hXmax_nn : 0 ≤ Xmax := le_trans (norm_nonneg (X ⟨0, hN⟩)) (Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ _))
      refine ⟨C12 * Xmax, mul_nonneg (le_of_lt hC12) hXmax_nn, Tm0, fun t ht n => ?_⟩
      have hstage_ge : Real.log (t : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) :=
        hTm0 t ht n
      have hdiff : |inner ℝ (X n) (w t) - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m)| ≤ C12 * Xmax := by
        have heq : inner ℝ (X n) (w t) - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) * inner ℝ (X n) (stageW X m) =
            inner ℝ (X n) (w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m) := by
          simp only [inner_sub_right, inner_sum, inner_smul_right]
        rw [heq]
        calc _ ≤ ‖X n‖ * ‖w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ := abs_real_inner_le_norm _ _
          _ ≤ Xmax * C12 := mul_le_mul (Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ n)) (hbd12 t (by omega)) (norm_nonneg _) (le_trans (norm_nonneg _) (Finset.le_sup' (fun k : Fin N => ‖X k‖) (Finset.mem_univ n)))
          _ = C12 * Xmax := mul_comm _ _
      linarith [(abs_le.mp hdiff).1]
    obtain ⟨C0, hC0, Tm, hmlb⟩ := hmargin_lb
    have hnorm_ub : ∃ Cn : ℝ, 0 < Cn ∧ ∃ Tn : ℕ, ∀ t : ℕ, Tn ≤ t → ‖w t‖ ≤ ‖wHat‖ * Real.log (t : ℝ) + Cn := by
      have hiter_ex : ∀ m : ℕ, ∃ Tk : ℕ, ∀ t : ℕ, Tk ≤ t → 2 ≤ m → 0 ≤ iterLog m (t : ℝ) ∧ iterLog m (t : ℝ) ≤ Real.log (Real.log (t : ℝ)) := fun m => by
        by_cases hm : 2 ≤ m
        · obtain ⟨Tk, hTk⟩ := iterLog_le_iterLog2 hm; exact ⟨Tk, fun t ht _ => by simpa [iterLog] using hTk t ht⟩
        · exact ⟨0, fun _ _ h => absurd h hm⟩
      let Tf : ℕ → ℕ := fun m => Classical.choose (hiter_ex m)
      set Wsum := ∑ m ∈ Finset.Icc 2 M, ‖stageW X m‖
      obtain ⟨Cll, hCll, hCll_bd⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
      refine ⟨C12 + (Wsum * Cll) ^ 2 / (2 * ‖wHat‖) + 1, by positivity, max Tll ((Finset.Icc 2 M).sup Tf), fun t ht => ?_⟩
      have he : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
      have hl1 : 1 ≤ Real.log (t : ℝ) := by
        have h1 : Real.exp 1 ≤ Real.log (t : ℝ) := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlp : 0 < Real.log (t : ℝ) := by linarith
      set v := ∑ m ∈ Finset.Icc 2 M, iterLog m (t : ℝ) • stageW X m
      have horth : inner ℝ wHat v = 0 := by
        simp only [v, inner_sum, inner_smul_right]
        exact Finset.sum_eq_zero (fun m hm => by rw [horth_w m (Finset.mem_Icc.mp hm).1, mul_zero])
      have hv_le : ‖v‖ ≤ Wsum * Cll * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) := by
        calc ‖v‖ ≤ ∑ m ∈ Finset.Icc 2 M, ‖iterLog m (t : ℝ) • stageW X m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc 2 M, Real.log (Real.log (t : ℝ)) * ‖stageW X m‖ := by
              apply Finset.sum_le_sum; intro m hm
              have hm' := Classical.choose_spec (hiter_ex m) t (le_trans (Finset.le_sup (f := Tf) hm) (le_trans (le_max_right _ _) ht)) (Finset.mem_Icc.mp hm).1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm'.1]; exact mul_le_mul_of_nonneg_right hm'.2 (norm_nonneg _)
          _ = Wsum * Real.log (Real.log (t : ℝ)) := by rw [← Finset.mul_sum, mul_comm]
          _ ≤ Wsum * (Cll * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (by simpa using hCll_bd (Real.log (t : ℝ)) hl1) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          _ = _ := by ring
      have hsq_main : ‖Real.log (t : ℝ) • wHat + v‖ ^ 2 ≤ (‖wHat‖ * Real.log (t : ℝ) + (Wsum * Cll) ^ 2 / (2 * ‖wHat‖)) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hlp, inner_smul_left, RCLike.conj_to_real, horth]
        have hv_sq : ‖v‖ ^ 2 ≤ (Wsum * Cll) ^ 2 * Real.log (t : ℝ) := by
          have h1 : ‖v‖ ^ 2 ≤ (Wsum * Cll * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith [norm_nonneg v]
          rw [mul_pow, ← Real.rpow_natCast ((Real.log (t : ℝ)) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hlp)] at h1
          simpa using h1
        have hrhs_eq : (‖wHat‖ * Real.log (t : ℝ) + (Wsum * Cll) ^ 2 / (2 * ‖wHat‖)) ^ 2 =
            (Real.log (t : ℝ) * ‖wHat‖) ^ 2 + (Wsum * Cll) ^ 2 * Real.log (t : ℝ) + ((Wsum * Cll) ^ 2 / (2 * ‖wHat‖)) ^ 2 := by
          field_simp [ne_of_gt hwHat_pos]; ring
        rw [hrhs_eq]; nlinarith [sq_nonneg ((Wsum * Cll) ^ 2 / (2 * ‖wHat‖))]
      have hnorm_main : ‖Real.log (t : ℝ) • wHat + v‖ ≤ ‖wHat‖ * Real.log (t : ℝ) + (Wsum * Cll) ^ 2 / (2 * ‖wHat‖) := by
        nlinarith [norm_nonneg (Real.log (t : ℝ) • wHat + v), show 0 ≤ ‖wHat‖ * Real.log (t : ℝ) + (Wsum * Cll) ^ 2 / (2 * ‖wHat‖) by positivity]
      have hsplit : ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m = Real.log (t : ℝ) • wHat + v := by
        have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; simp [iterLog, wHat, v]
      have htri : ‖w t‖ ≤ ‖w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m‖ + ‖Real.log (t : ℝ) • wHat + v‖ := by
        rw [← hsplit]; exact norm_le_norm_sub_add _ _
      have ht1_nat : 1 ≤ t := by
        have h3 : (3 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left (3 : ℝ) _) (le_trans hTll (by exact_mod_cast le_trans (le_max_left _ _) ht))
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ))
      linarith [hbd12 t ht1_nat]
    obtain ⟨Cn, hCn, Tn, hnub⟩ := hnorm_ub
    have hmargin_rate : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        1 / ‖wHat‖ - (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n => inner ℝ (X n) (w t))) / ‖w t‖ ≤ C / Real.log (t : ℝ) := by
      obtain ⟨Th, hTh⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * C12 / ‖wHat‖))
      set T := max (max Tm Tn) (max Tu Th)
      refine ⟨(2 * C0 + 2 * Cn / ‖wHat‖) / ‖wHat‖ + 1, by positivity, T, fun t ht => ?_⟩
      have hlp := (hlog_ge_pos t (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)))).1
      have hwp := hTpos t (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)))
      have hinf_ge : Real.log (t : ℝ) - C0 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n => inner ℝ (X n) (w t)) :=
        by rw [Finset.le_inf'_iff]; intro n _; exact hmlb t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht) n
      have hub := hnub t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
      have hge_half : ‖wHat‖ * Real.log (t : ℝ) ≤ 2 * ‖w t‖ := by
        have hth := hTh t (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht))
        have hsplit : ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m =
            Real.log (t : ℝ) • wHat + ∑ m ∈ Finset.Icc 2 M, iterLog m (t : ℝ) • stageW X m := by
          have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]; simp [iterLog, wHat]
        have hip_sum : inner ℝ wHat (∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m) = ‖wHat‖ ^ 2 * Real.log (t : ℝ) := by
          rw [hsplit, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_sum]
          have : ∑ m ∈ Finset.Icc 2 M, inner ℝ wHat (iterLog m (t : ℝ) • stageW X m) = 0 :=
            Finset.sum_eq_zero (fun m hm => by rw [inner_smul_right, horth_w m (Finset.mem_Icc.mp hm).1, mul_zero])
          rw [this, add_zero]; ring
        have hdiff_ip : inner ℝ wHat (w t) - ‖wHat‖ ^ 2 * Real.log (t : ℝ) ≥ -‖wHat‖ * C12 := by
          have h1 : inner ℝ wHat (w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m) ≥ -‖wHat‖ * C12 := by
            have := abs_real_inner_le_norm wHat (w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m)
            have hbd := hbd12 t (by
              have : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_right _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)))))
              have h3 : (3 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left _ _) (le_trans hTll (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)))))
              exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ)))
            nlinarith [neg_abs_le (inner ℝ wHat (w t - ∑ m ∈ Finset.Icc 1 M, iterLog m (t : ℝ) • stageW X m)), norm_nonneg wHat]
          rw [inner_sub_right, hip_sum] at h1; exact h1
        have hcs : inner ℝ wHat (w t) ≤ ‖wHat‖ * ‖w t‖ := real_inner_le_norm _ _
        have hm := (div_le_iff₀ hwHat_pos).mp hth
        have hA : ‖wHat‖ ^ 2 * Real.log (t : ℝ) - ‖wHat‖ * C12 ≤ ‖wHat‖ * ‖w t‖ := by
          linarith only [hdiff_ip, hcs]
        have hB : 2 * ‖wHat‖ * C12 ≤ ‖wHat‖ ^ 2 * Real.log (t : ℝ) :=
          calc 2 * ‖wHat‖ * C12 = ‖wHat‖ * (2 * C12) := by ring
            _ ≤ ‖wHat‖ * (Real.log (t : ℝ) * ‖wHat‖) := mul_le_mul_of_nonneg_left hm (le_of_lt hwHat_pos)
            _ = ‖wHat‖ ^ 2 * Real.log (t : ℝ) := by ring
        have hle : ‖wHat‖ * (‖wHat‖ * Real.log (t : ℝ)) ≤ ‖wHat‖ * (2 * ‖w t‖) := by linarith only [hA, hB]
        exact le_of_mul_le_mul_left hle hwHat_pos
      have hdiff_calc : 1 / ‖wHat‖ - (Real.log (t : ℝ) - C0) / ‖w t‖ =
          (‖w t‖ - ‖wHat‖ * Real.log (t : ℝ) + ‖wHat‖ * C0) / (‖wHat‖ * ‖w t‖) := by
        rw [div_sub_div _ _ (ne_of_gt hwHat_pos) (ne_of_gt hwp)]; congr 1; ring
      calc _ ≤ 1 / ‖wHat‖ - (Real.log (t : ℝ) - C0) / ‖w t‖ := by gcongr
        _ = (‖w t‖ - ‖wHat‖ * Real.log (t : ℝ) + ‖wHat‖ * C0) / (‖wHat‖ * ‖w t‖) := hdiff_calc
        _ ≤ (Cn + ‖wHat‖ * C0) / (‖wHat‖ * (‖wHat‖ * Real.log (t : ℝ) / 2)) := by
            apply div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
        _ ≤ _ := by field_simp [ne_of_gt hwHat_pos, ne_of_gt hlp]; nlinarith
    -- Loss rate O(1/t) from loss_exp_upper + hmargin_lb!
    have hloss_rate : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → empLoss X ℓ (w t) ≤ C / (t : ℝ) := by
      obtain ⟨U, hU⟩ := loss_exp_upper hloss htail
      obtain ⟨TU, hTU⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop (U + C0))
      refine ⟨2 * (N : ℝ) * Real.exp C0 + 1, by positivity, max (max Tm TU) 1, fun t ht => ?_⟩
      have htp : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) ht)
      have hlog_ge : U + C0 ≤ Real.log (t : ℝ) := hTU t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
      calc empLoss X ℓ (w t)
          ≤ ∑ _n : Fin N, 2 * Real.exp (-(Real.log (t : ℝ) - C0)) := by
            apply Finset.sum_le_sum; intro n _
            have hmn : Real.log (t : ℝ) - C0 ≤ inner ℝ (w t) (X n) := by rw [real_inner_comm]; exact hmlb t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht) n
            exact le_trans (hU _ (by linarith)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
        _ = (2 * (N : ℝ) * Real.exp C0) / (t : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              show -(Real.log (t : ℝ) - C0) = -Real.log (t : ℝ) + C0 by ring, Real.exp_add, Real.exp_neg, Real.exp_log htp]
            ring
        _ ≤ (2 * (N : ℝ) * Real.exp C0 + 1) / (t : ℝ) := by gcongr; linarith
    exact ⟨wHat, hm1, ⟨2 * Cρ / ‖wHat‖, by positivity, Tu, hrate1⟩,
      ⟨(1 / 2 : ℝ) * (2 * Cρ / ‖wHat‖) ^ 2, by positivity, Tu, hrate2⟩, hmargin_rate, hloss_rate⟩
  · filter_upwards [prove_claim_8 N d hN hd] with X hX ℓ β η w0 hsep hloss htail hη0 hη1
    obtain ⟨wHat, hm, ⟨C, hC, hbd⟩, _⟩ := hX ℓ β η w0 hsep hloss htail hη0 hη1
    have hwHat_pos : 0 < ‖wHat‖ := norm_pos_iff.mpr (fun hz => by have := hm.1 ⟨0, hN⟩; simp [hz] at this; linarith)
    set w := gdIter X ℓ η w0
    obtain ⟨Tpos, hTpos⟩ := Filter.eventually_atTop.mp ((prove_claim_1 N d hN hd X ℓ β η w0 hsep hloss hη0 hη1).2.1.eventually_gt_atTop 0)
    set T := max Tpos 3
    have hrate1 : ∀ t : ℕ, T ≤ t → ‖(‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat‖ ≤ (2 * C / ‖wHat‖) / Real.log (t : ℝ) := fun t ht => by
      have hlp : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
      have hwp := hTpos t (le_trans (le_max_left _ _) ht)
      have h1 := norm_unit_sub_le hwp (show 0 < ‖Real.log (t : ℝ) • wHat‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlp]; exact mul_pos hlp hwHat_pos)
      have hunit_eq : (‖Real.log (t : ℝ) • wHat‖)⁻¹ • (Real.log (t : ℝ) • wHat) = (‖wHat‖)⁻¹ • wHat := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlp, mul_inv, smul_smul]; congr 1; field_simp [ne_of_gt hlp, ne_of_gt hwHat_pos]
      rw [hunit_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlp] at h1
      calc _ ≤ 2 * C / (Real.log (t : ℝ) * ‖wHat‖) := le_trans h1 (by gcongr; exact hbd t (by omega))
        _ = (2 * C / ‖wHat‖) / Real.log (t : ℝ) := by ring
    have hrate2 : ∀ t : ℕ, T ≤ t → 1 - inner ℝ (w t) wHat / (‖w t‖ * ‖wHat‖) ≤ ((1 / 2 : ℝ) * (2 * C / ‖wHat‖) ^ 2) / (Real.log (t : ℝ)) ^ 2 := fun t ht => by
      have hwp := hTpos t (le_trans (le_max_left _ _) ht)
      rw [one_sub_cos_eq_half_sq hwp hwHat_pos]
      have h1 := hrate1 t ht
      have hsq : ‖(‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat‖ ^ 2 ≤ ((2 * C / ‖wHat‖) / Real.log (t : ℝ)) ^ 2 :=
        by nlinarith [norm_nonneg ((‖w t‖)⁻¹ • w t - (‖wHat‖)⁻¹ • wHat)]
      rw [div_pow] at hsq
      have heq_rhs : (1 / 2 : ℝ) * (((2 * C / ‖wHat‖) ^ 2) / Real.log (t : ℝ) ^ 2) =
          ((1 / 2 : ℝ) * (2 * C / ‖wHat‖) ^ 2) / Real.log (t : ℝ) ^ 2 := by ring
      linarith
    exact ⟨wHat, hm, ⟨2 * C / ‖wHat‖, by positivity, T, hrate1⟩, ⟨(1 / 2 : ℝ) * (2 * C / ‖wHat‖) ^ 2, by positivity, T, hrate2⟩⟩

theorem prove_claim_5 : claim_5 := by
  intro N M d hN hd X V η w0 wHat hsep hm hη0 hη1 ⟨j, hj⟩
  obtain ⟨wHat', hm', ⟨C, hC, T1, hρ⟩, _⟩ := (prove_claim_2 N d hN hd).1 X logisticLoss (1 / 4) η w0 hsep logisticLoss_valid logisticLoss_expTail hη0 hη1
  have hww : wHat' = wHat := by
    have h1 : ‖wHat'‖ ^ 2 = ‖wHat‖ ^ 2 := le_antisymm (hm'.2 wHat hm.1) (hm.2 wHat' hm'.1)
    have hmid : ∀ n : Fin N, 1 ≤ inner ℝ ((1 / 2 : ℝ) • (wHat' + wHat)) (X n) := fun n => by
      rw [inner_smul_left, RCLike.conj_to_real, inner_add_left]; linarith [hm'.1 n, hm.1 n]
    have h2 := hm'.2 _ hmid
    have hpar : ‖wHat' + wHat‖ ^ 2 + ‖wHat' - wHat‖ ^ 2 = 2 * (‖wHat'‖ ^ 2 + ‖wHat‖ ^ 2) := by rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hsq : ‖(1 / 2 : ℝ) • (wHat' + wHat)‖ ^ 2 = ‖wHat' + wHat‖ ^ 2 / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have hdiff_le : ‖wHat' - wHat‖ ^ 2 ≤ 0 := by linarith only [h1, h2, hpar, hsq]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_le (sq_nonneg _))))
  rw [hww] at hm' hρ
  set δ := -inner ℝ (V j) wHat
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨Cr, hCr, hCr_bd⟩ := log_rpow_le_const_mul_rpow (A := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := exists_nat_ge (max (Real.exp (Real.exp 1)) (Real.exp ((2 * C * ‖V j‖ * Cr / δ) ^ 2)))
  refine ⟨δ / 2, by linarith, max T1 T2, fun t ht => ?_⟩
  have h1 : Real.exp (Real.exp 1) ≤ (t : ℝ) := le_trans (le_max_left _ _) (le_trans hT2 (by exact_mod_cast le_trans (le_max_right _ _) ht))
  have hl1 : 1 ≤ Real.log (t : ℝ) := by
    have hlt : Real.exp 1 ≤ Real.log (t : ℝ) := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) h1
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlp : 0 < Real.log (t : ℝ) := by linarith
  have h2 : (2 * C * ‖V j‖ * Cr / δ) ^ 2 ≤ Real.log (t : ℝ) := by
    have hexp_le : Real.exp ((2 * C * ‖V j‖ * Cr / δ) ^ 2) ≤ (t : ℝ) :=
      le_trans (le_max_right _ _) (le_trans hT2 (by exact_mod_cast le_trans (le_max_right _ _) ht))
    rw [← Real.log_exp ((2 * C * ‖V j‖ * Cr / δ) ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hexp_le
  have herr_le : C * Real.log (Real.log (t : ℝ)) * ‖V j‖ ≤ (δ / 2) * Real.log (t : ℝ) := by
    have hb : Real.log (Real.log (t : ℝ)) ≤ Cr * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) := by simpa using hCr_bd (Real.log (t : ℝ)) hl1
    have hsq : 2 * C * ‖V j‖ * Cr / δ ≤ (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) := by
      have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at this
    have hstep : C * ‖V j‖ * Cr ≤ (δ / 2) * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) := by linarith [(div_le_iff₀ hδ).mp hsq]
    calc C * Real.log (Real.log (t : ℝ)) * ‖V j‖ = C * ‖V j‖ * Real.log (Real.log (t : ℝ)) := by ring
      _ ≤ C * ‖V j‖ * (Cr * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (C * ‖V j‖ * Cr) * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((δ / 2) * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ)) * (Real.log (t : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg (le_of_lt hlp) _)
      _ = (δ / 2) * Real.log (t : ℝ) := by rw [mul_assoc, ← Real.rpow_add hlp]; norm_num
  have hip_le : inner ℝ (gdIter X logisticLoss η w0 t) (V j) ≤ -(δ / 2) * Real.log (t : ℝ) := by
    have hdiff : inner ℝ (gdIter X logisticLoss η w0 t - Real.log (t : ℝ) • wHat) (V j) ≤ C * Real.log (Real.log (t : ℝ)) * ‖V j‖ :=
      le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hρ t (le_trans (le_max_left _ _) ht)) (norm_nonneg _))
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm (V j) wHat] at hdiff
    simp only [δ] at herr_le ⊢; linarith
  have hlog_lb : ∀ u : ℝ, -u ≤ logisticLoss u := fun u => by
    simp only [logisticLoss]
    calc -u = Real.log (Real.exp (-u)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 + Real.exp (-u)) := Real.log_le_log (Real.exp_pos _) (by linarith)
  calc (δ / 2) * Real.log (t : ℝ) ≤ -inner ℝ (gdIter X logisticLoss η w0 t) (V j) := by linarith
    _ ≤ logisticLoss (inner ℝ (gdIter X logisticLoss η w0 t) (V j)) := hlog_lb _
    _ ≤ empLoss V logisticLoss (gdIter X logisticLoss η w0 t) :=
        Finset.single_le_sum (f := fun m : Fin M => logisticLoss (inner ℝ (gdIter X logisticLoss η w0 t) (V m)))
          (fun m _ => le_of_lt (logisticLoss_valid.2.2.1 _)) (Finset.mem_univ j)

end Audit.A8189
