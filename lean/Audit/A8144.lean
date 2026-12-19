import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8144

/-!
Fuzzy Extractors: How to Generate Strong Keys from Biometrics and Other Noisy Data
(arXiv:cs/0602007, Dodis-Ostrovsky-Reyzin-Smith, SIAM J. Comput. 2008)

Full-paper formalisation with complete proofs (no placeholders).
Note: computational efficiency (polynomial running time) is modeled
information-theoretically where noted in meta.json.
-/

/-! ### Shared Probability, Entropy, Metric, and Primitive Definitions -/

/-- Base-2 logarithm on real numbers. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log2_two_rpow (x : ℝ) : log2 ((2 : ℝ) ^ x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have h : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  field_simp [h]

private lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  have heq : Real.log 2 * (Real.log x / Real.log 2) = Real.log x := by field_simp [h]
  rw [heq, Real.exp_log hx]

private lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log_two_pos)

private lemma log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), add_div]

private lemma log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy), sub_div]

private lemma log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  unfold log2
  rw [Real.log_inv, neg_div]

private lemma log2_one : log2 1 = 0 := by
  unfold log2; simp

private lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self (ne_of_gt log_two_pos)

private lemma log2_pow {x : ℝ} (n : ℕ) : log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

private lemma log2_le_iff {x y : ℝ} (hx : 0 < x) : log2 x ≤ y ↔ x ≤ (2 : ℝ) ^ y := by
  constructor
  · intro h
    calc x = (2 : ℝ) ^ log2 x := (two_rpow_log2 hx).symm
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  · intro h
    calc log2 x ≤ log2 ((2 : ℝ) ^ y) := log2_le_log2 hx h
      _ = y := log2_two_rpow y

private lemma le_log2_iff {x y : ℝ} (hy : 0 < y) : x ≤ log2 y ↔ (2 : ℝ) ^ x ≤ y := by
  constructor
  · intro h
    calc (2 : ℝ) ^ x ≤ (2 : ℝ) ^ log2 y := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      _ = y := two_rpow_log2 hy
  · intro h
    calc x = log2 ((2 : ℝ) ^ x) := (log2_two_rpow x).symm
      _ ≤ log2 y := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) x) h

/-- Discrete probability distribution on a finite type. -/
def IsProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Markov kernel representing a randomized map from α to β. -/
def IsKernel {α β : Type*} [Fintype β] (K : α → β → ℝ) : Prop :=
  (∀ a b, 0 ≤ K a b) ∧ ∀ a, ∑ b, K a b = 1

/-- Two-input Markov kernel representing a randomized map from α × β to γ. -/
def IsKernel2 {α β γ : Type*} [Fintype γ] (K : α → β → γ → ℝ) : Prop :=
  (∀ a b c, 0 ≤ K a b c) ∧ ∀ a b, ∑ c, K a b c = 1

/-- Deterministic map viewed as a Markov kernel. -/
def detKernel {α β : Type*} [DecidableEq β] (f : α → β) : α → β → ℝ :=
  fun a b => if b = f a then 1 else 0

/-- Statistical distance between two finite distributions. -/
noncomputable def statDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |p a - q a|

/-- Maximum point mass (predictability) of a finite distribution. -/
noncomputable def maxProb {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h p else 0

/-- Worst-case min-entropy H_∞(A) = -log₂(max_a Pr[A = a]). -/
noncomputable def minEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -log2 (maxProb p)

/-- Marginal probability of the first coordinate. -/
def margFst {α β : Type*} [Fintype β] (p : α × β → ℝ) (a : α) : ℝ :=
  ∑ b, p (a, b)

/-- Marginal probability of the second coordinate. -/
def margSnd {α β : Type*} [Fintype α] (p : α × β → ℝ) (b : β) : ℝ :=
  ∑ a, p (a, b)

/-- Conditional distribution of A given B = b (zero when Pr[B = b] = 0). -/
noncomputable def condDist {α β : Type*} [Fintype α] (p : α × β → ℝ) (b : β) (a : α) : ℝ :=
  p (a, b) / margSnd p b

/-- Average predictability E_{b ← B}[max_a Pr[A = a | B = b]] = ∑_b max_a Pr[A = a, B = b]. -/
noncomputable def avgPred {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  ∑ b, maxProb (fun a => p (a, b))

/-- Average min-entropy H̃_∞(A | B) = -log₂(E_{b ← B}[max_a Pr[A = a | B = b]]). -/
noncomputable def avgMinEntropy {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  -log2 (avgPred p)

/-- Joint distribution (W, K(W)) when applying randomized kernel K to W. -/
def jointKernelNoAux {α β : Type*} (pW : α → ℝ) (K : α → β → ℝ) : α × β → ℝ :=
  fun wb => pW wb.1 * K wb.1 wb.2

/-- Joint distribution (W, (K(W), I)) when applying K to W with coins independent of I. -/
def jointKernel {α β γ : Type*} (pWI : α × γ → ℝ) (K : α → β → ℝ) : α × (β × γ) → ℝ :=
  fun wbi => pWI (wbi.1, wbi.2.2) * K wbi.1 wbi.2.1

/-- Universal hash family over finite types (exact collision probability 1 / |β|). -/
def IsUniversalHash {α β X : Type*} [Fintype β] [Fintype X] [DecidableEq β] (H : X → α → β) : Prop :=
  Nonempty X ∧ ∀ a b : α, a ≠ b →
    ((Finset.univ.filter (fun x : X => H x a = H x b)).card : ℝ) / (Fintype.card X : ℝ) =
      (Fintype.card β : ℝ)⁻¹

/-- Output distribution (H_X(W), X) for a seeded family H : X → α → β. -/
noncomputable def hashOutDist {α β X : Type*} [Fintype α] [Fintype X] [DecidableEq β]
    (H : X → α → β) (pW : α → ℝ) : β × X → ℝ :=
  fun yx => (Fintype.card X : ℝ)⁻¹ * ∑ w, if H yx.2 w = yx.1 then pW w else 0

/-- Uniform reference distribution (U_β, X). -/
noncomputable def hashUnifDist (β X : Type*) [Fintype β] [Fintype X] : β × X → ℝ :=
  fun _ => (Fintype.card β : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹

/-- Average-case output distribution (H_X(W), X, I). -/
noncomputable def avgHashOutDist {α β X I : Type*} [Fintype α] [Fintype X] [DecidableEq β]
    (H : X → α → β) (pWI : α × I → ℝ) : β × X × I → ℝ :=
  fun yxi => (Fintype.card X : ℝ)⁻¹ * ∑ w, if H yxi.2.1 w = yxi.1 then pWI (w, yxi.2.2) else 0

/-- Average-case uniform reference distribution (U_β, X, I). -/
noncomputable def avgHashUnifDist {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X]
    (pWI : α × I → ℝ) : β × X × I → ℝ :=
  fun yxi => (Fintype.card β : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ * margSnd pWI yxi.2.2

/-- Distribution (Ext(W; X), X) for a seeded extractor using r random bits. -/
noncomputable def extOutDist {n r ℓ : ℕ}
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    (pW : (Fin n → Bool) → ℝ) : (Fin ℓ → Bool) × (Fin r → Bool) → ℝ :=
  fun yx => (2 : ℝ) ^ (-(r : ℝ)) * ∑ w, if ext w yx.2 = yx.1 then pW w else 0

/-- Uniform distribution (U_ℓ, X). -/
noncomputable def extUnifDist (r ℓ : ℕ) : (Fin ℓ → Bool) × (Fin r → Bool) → ℝ :=
  fun _ => (2 : ℝ) ^ (-((ℓ + r) : ℝ))

/-- Distribution (Ext(W; X), X, I). -/
noncomputable def avgExtOutDist {n r ℓ : ℕ} {I : Type*}
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    (pWI : (Fin n → Bool) × I → ℝ) : (Fin ℓ → Bool) × (Fin r → Bool) × I → ℝ :=
  fun yxi => (2 : ℝ) ^ (-(r : ℝ)) * ∑ w, if ext w yxi.2.1 = yxi.1 then pWI (w, yxi.2.2) else 0

/-- Distribution (U_ℓ, X, I). -/
noncomputable def avgExtUnifDist {n : ℕ} (r ℓ : ℕ) {I : Type*}
    (pWI : (Fin n → Bool) × I → ℝ) : (Fin ℓ → Bool) × (Fin r → Bool) × I → ℝ :=
  fun yxi => (2 : ℝ) ^ (-((ℓ + r) : ℝ)) * margSnd pWI yxi.2.2

/-- Worst-case (n, m, ℓ, ε)-strong extractor (information-theoretic). -/
def IsStrongExtractor {n r ℓ : ℕ}
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool)) (m ε : ℝ) : Prop :=
  ∀ pW : (Fin n → Bool) → ℝ, IsProb pW → m ≤ minEntropy pW →
    statDist (extOutDist ext pW) (extUnifDist r ℓ) ≤ ε

/-- Average-case (n, m, ℓ, ε)-strong extractor (information-theoretic). -/
def IsAvgStrongExtractor {n r ℓ : ℕ}
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool)) (m ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (pWI : (Fin n → Bool) × I → ℝ),
    IsProb pWI → m ≤ avgMinEntropy pWI →
    statDist (avgExtOutDist ext pWI) (avgExtUnifDist r ℓ pWI) ≤ ε

/-- Finite integer-valued metric space. -/
structure IntMetric (M : Type) where
  dis : M → M → ℕ
  dis_self_eq_zero : ∀ x y, dis x y = 0 ↔ x = y
  dis_symm : ∀ x y, dis x y = dis y x
  dis_triangle : ∀ x y z, dis x z ≤ dis x y + dis y z

/-- (M, m, m̃, t)-secure sketch (information-theoretic). -/
def IsSecureSketch {M S : Type} [Fintype M] [Fintype S]
    (ms : IntMetric M) (ss : M → S → ℝ) (rec : M → S → M → ℝ)
    (m mTilde : ℝ) (t : ℕ) : Prop :=
  IsKernel ss ∧ IsKernel2 rec ∧
  (∀ w w' s, ms.dis w w' ≤ t → 0 < ss w s → rec w' s w = 1) ∧
  (∀ pW : M → ℝ, IsProb pW → m ≤ minEntropy pW →
    mTilde ≤ avgMinEntropy (jointKernelNoAux pW ss))

/-- Average-case (M, m, m̃, t)-secure sketch (information-theoretic). -/
def IsAvgSecureSketch {M S : Type} [Fintype M] [Fintype S]
    (ms : IntMetric M) (ss : M → S → ℝ) (rec : M → S → M → ℝ)
    (m mTilde : ℝ) (t : ℕ) : Prop :=
  IsKernel ss ∧ IsKernel2 rec ∧
  (∀ w w' s, ms.dis w w' ≤ t → 0 < ss w s → rec w' s w = 1) ∧
  (∀ (I : Type) [Fintype I] (pWI : M × I → ℝ), IsProb pWI → m ≤ avgMinEntropy pWI →
    mTilde ≤ avgMinEntropy (jointKernel pWI ss))

/-- (M, m, ℓ, t, ε)-fuzzy extractor (information-theoretic). -/
def IsFuzzyExtractor {M P : Type} [Fintype M] [Fintype P]
    (ms : IntMetric M) (ℓ : ℕ) (gen : M → (Fin ℓ → Bool) × P → ℝ)
    (rep : M → P → (Fin ℓ → Bool) → ℝ) (m : ℝ) (t : ℕ) (ε : ℝ) : Prop :=
  IsKernel gen ∧ IsKernel2 rep ∧
  (∀ w w' r p, ms.dis w w' ≤ t → 0 < gen w (r, p) → rep w' p r = 1) ∧
  (∀ pW : M → ℝ, IsProb pW → m ≤ minEntropy pW →
    statDist (fun rp : (Fin ℓ → Bool) × P => ∑ w, pW w * gen w rp)
             (fun rp : (Fin ℓ → Bool) × P =>
               (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ r, pW w * gen w (r, rp.2)) ≤ ε)

/-- Average-case (M, m, ℓ, t, ε)-fuzzy extractor (information-theoretic). -/
def IsAvgFuzzyExtractor {M P : Type} [Fintype M] [Fintype P]
    (ms : IntMetric M) (ℓ : ℕ) (gen : M → (Fin ℓ → Bool) × P → ℝ)
    (rep : M → P → (Fin ℓ → Bool) → ℝ) (m : ℝ) (t : ℕ) (ε : ℝ) : Prop :=
  IsKernel gen ∧ IsKernel2 rep ∧
  (∀ w w' r p, ms.dis w w' ≤ t → 0 < gen w (r, p) → rep w' p r = 1) ∧
  (∀ (I : Type) [Fintype I] (pWI : M × I → ℝ), IsProb pWI → m ≤ avgMinEntropy pWI →
    statDist (fun rpi : (Fin ℓ → Bool) × P × I => ∑ w, pWI (w, rpi.2.2) * gen w (rpi.1, rpi.2.1))
             (fun rpi : (Fin ℓ → Bool) × P × I =>
               (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ r, pWI (w, rpi.2.2) * gen w (r, rpi.2.1)) ≤ ε)

/-- (M, K, t)-error-correcting code: every ball of radius t contains at most one codeword. -/
def IsErrorCorrectingCode {M : Type} (ms : IntMetric M) (C : Finset M) (t : ℕ) : Prop :=
  ∀ w c₁ c₂, c₁ ∈ C → c₂ ∈ C → ms.dis w c₁ ≤ t → ms.dis w c₂ ≤ t → c₁ = c₂

/-- Isometry permutation on a finite metric space. -/
def IsIsometry {M : Type} (ms : IntMetric M) (π : Equiv.Perm M) : Prop :=
  ∀ a b, ms.dis (π a) (π b) = ms.dis a b

/-- Transitive family of isometries on a finite metric space. -/
def IsTransitiveIsometries {M : Type} [Fintype M] (ms : IntMetric M)
    (PiSet : Finset (Equiv.Perm M)) : Prop :=
  (∀ π ∈ PiSet, IsIsometry ms π) ∧ (∀ a b : M, ∃ π ∈ PiSet, π a = b)

/-- Biometric embedding from M₁ into M₂. -/
def IsBiometricEmbedding {M₁ M₂ : Type} [Fintype M₁] [Fintype M₂] [DecidableEq M₂]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂)
    (t₁ t₂ : ℕ) (m₁ m₂ : ℝ) : Prop :=
  (∀ w w', ms₁.dis w w' ≤ t₁ → ms₂.dis (f w) (f w') ≤ t₂) ∧
  (∀ pW : M₁ → ℝ, IsProb pW → m₁ ≤ minEntropy pW →
    m₂ ≤ minEntropy (fun y : M₂ => ∑ w : M₁, if f w = y then pW w else 0))

/-- Average-case biometric embedding from M₁ into M₂. -/
def IsAvgBiometricEmbedding {M₁ M₂ : Type} [Fintype M₁] [Fintype M₂] [DecidableEq M₂]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂)
    (t₁ t₂ : ℕ) (m₁ m₂ : ℝ) : Prop :=
  (∀ w w', ms₁.dis w w' ≤ t₁ → ms₂.dis (f w) (f w') ≤ t₂) ∧
  (∀ (I : Type) [Fintype I] (pWI : M₁ × I → ℝ), IsProb pWI → m₁ ≤ avgMinEntropy pWI →
    m₂ ≤ avgMinEntropy (fun yi : M₂ × I => ∑ w : M₁, if f w = yi.1 then pWI (w, yi.2) else 0))

/-- Biometric embedding with recovery information g of range size at most 2^lam. -/
def IsBiometricEmbeddingWithRec {M₁ M₂ G : Type} [Fintype G]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂) (g : M₁ → G)
    (t₁ t₂ : ℕ) (lam : ℝ) : Prop :=
  (∀ w w', ms₁.dis w w' ≤ t₁ → ms₂.dis (f w) (f w') ≤ t₂) ∧
  (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ lam ∧
  (∀ w w', f w = f w' → g w = g w' → w = w')

/-! ### Internal Helper Lemmas for Probability and Entropy -/

private lemma card_fin_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

private lemma isProb_nonempty {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
    (Finset.univ : Finset α).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := hp.2
  rw [h, Finset.sum_empty] at this
  linarith

private lemma isProb_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) (a : α) :
    p a ≤ 1 := by
  calc p a ≤ ∑ x, p x := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a)
    _ = 1 := hp.2

private lemma le_maxProb {α : Type*} [Fintype α] (p : α → ℝ) (a : α) : p a ≤ maxProb p := by
  unfold maxProb
  have h : (Finset.univ : Finset α).Nonempty := ⟨a, Finset.mem_univ a⟩
  simp only [h, ↓reduceDIte]
  exact Finset.le_sup' p (Finset.mem_univ a)

private lemma maxProb_le_iff {α : Type*} [Fintype α] {p : α → ℝ}
    (h : (Finset.univ : Finset α).Nonempty) {c : ℝ} :
    maxProb p ≤ c ↔ ∀ a, p a ≤ c := by
  unfold maxProb
  simp only [h, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

private lemma exists_eq_maxProb {α : Type*} [Fintype α] (p : α → ℝ)
    (h : (Finset.univ : Finset α).Nonempty) : ∃ a, p a = maxProb p := by
  unfold maxProb
  simp only [h, ↓reduceDIte]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' h p
  exact ⟨a, ha.symm⟩

private lemma maxProb_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    0 ≤ maxProb p := by
  unfold maxProb
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (hp a) (Finset.le_sup' p ha)
  · rfl

private lemma maxProb_pos {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
    0 < maxProb p := by
  have hne := isProb_nonempty hp
  have hsum : 1 ≤ (Fintype.card α : ℝ) * maxProb p := by
    calc (1 : ℝ) = ∑ a, p a := hp.2.symm
      _ ≤ ∑ _a : α, maxProb p := Finset.sum_le_sum (fun a _ => le_maxProb p a)
      _ = (Fintype.card α : ℝ) * maxProb p := by simp
  by_contra h
  push Not at h
  have h0 : maxProb p = 0 := le_antisymm h (maxProb_nonneg hp.1)
  rw [h0, mul_zero] at hsum
  linarith

private lemma maxProb_le_sum {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    maxProb p ≤ ∑ a, p a := by
  unfold maxProb
  split_ifs with h
  · exact Finset.sup'_le h p (fun a _ => Finset.single_le_sum (fun x _ => hp x) (Finset.mem_univ a))
  · exact Finset.sum_nonneg (fun a _ => hp a)

private lemma maxProb_const_mul {α : Type*} [Fintype α] {c : ℝ} (hc : 0 ≤ c) (p : α → ℝ) :
    maxProb (fun a => c * p a) = c * maxProb p := by
  unfold maxProb
  split_ifs with h
  · apply le_antisymm
    · exact Finset.sup'_le h _ (fun a _ => mul_le_mul_of_nonneg_left (Finset.le_sup' p (Finset.mem_univ a)) hc)
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' h p
      rw [ha]
      exact Finset.le_sup' (fun x => c * p x) (Finset.mem_univ a)
  · simp

private lemma maxProb_div_const {α : Type*} [Fintype α] {c : ℝ} (hc : 0 < c) (p : α → ℝ) :
    maxProb (fun a => p a / c) = maxProb p / c := by
  have heq : (fun a => p a / c) = (fun a => c⁻¹ * p a) := by ext a; ring
  rw [heq, maxProb_const_mul (le_of_lt (inv_pos.mpr hc))]
  ring

private lemma avgPred_pos {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsProb p) :
    0 < avgPred p := by
  have hsum : (1 : ℝ) ≤ (Fintype.card α : ℝ) * avgPred p := by
    calc (1 : ℝ) = ∑ x : α × β, p x := hp.2.symm
      _ = ∑ b : β, ∑ a : α, p (a, b) := by
            rw [Fintype.sum_prod_type_right]
      _ ≤ ∑ b : β, ∑ _a : α, maxProb (fun a => p (a, b)) :=
            Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun a _ => le_maxProb (fun a => p (a, b)) a))
      _ = ∑ b : β, (Fintype.card α : ℝ) * maxProb (fun a => p (a, b)) := by simp
      _ = (Fintype.card α : ℝ) * avgPred p := by
            unfold avgPred; rw [Finset.mul_sum]
  by_contra h
  push Not at h
  have hnn : 0 ≤ avgPred p := Finset.sum_nonneg (fun b _ => maxProb_nonneg (fun a => hp.1 (a, b)))
  have h0 : avgPred p = 0 := le_antisymm h hnn
  rw [h0, mul_zero] at hsum
  linarith

private lemma avgPred_eq_sum_cond {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    avgPred p = ∑ b, margSnd p b * maxProb (condDist p b) := by
  unfold avgPred
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : margSnd p b = 0
  · rw [hb, zero_mul]
    have hall : ∀ a, p (a, b) = 0 := fun a =>
      le_antisymm (by
        calc p (a, b) ≤ ∑ x : α, p (x, b) :=
              Finset.single_le_sum (fun x _ => hp (x, b)) (Finset.mem_univ a)
          _ = 0 := hb) (hp (a, b))
    have h0 : maxProb (fun a => p (a, b)) = 0 := by
      unfold maxProb
      split_ifs with hne
      · apply le_antisymm
        · exact Finset.sup'_le hne _ (fun a _ => le_of_eq (hall a))
        · obtain ⟨a, ha⟩ := hne
          exact le_trans (le_of_eq (hall a).symm) (Finset.le_sup' (fun x => p (x, b)) ha)
      · rfl
    exact h0
  · have hpos : 0 < margSnd p b :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => hp (a, b))) (Ne.symm hb)
    unfold condDist
    rw [maxProb_div_const hpos, mul_div_cancel₀ _ (ne_of_gt hpos)]

private lemma minEntropy_ge_iff {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) {m : ℝ} :
    m ≤ minEntropy p ↔ maxProb p ≤ (2 : ℝ) ^ (-m) := by
  unfold minEntropy
  constructor
  · intro h
    have h1 : log2 (maxProb p) ≤ -m := by linarith
    exact (log2_le_iff (maxProb_pos hp)).mp h1
  · intro h
    have h1 : log2 (maxProb p) ≤ -m := (log2_le_iff (maxProb_pos hp)).mpr h
    linarith

private lemma avgMinEntropy_ge_iff {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsProb p) {m : ℝ} :
    m ≤ avgMinEntropy p ↔ avgPred p ≤ (2 : ℝ) ^ (-m) := by
  unfold avgMinEntropy
  constructor
  · intro h
    have h1 : log2 (avgPred p) ≤ -m := by linarith
    exact (log2_le_iff (avgPred_pos hp)).mp h1
  · intro h
    have h1 : log2 (avgPred p) ≤ -m := (log2_le_iff (avgPred_pos hp)).mpr h
    linarith

private lemma isProb_margSnd {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsProb p) : IsProb (margSnd p) := by
  refine ⟨fun b => Finset.sum_nonneg (fun a _ => hp.1 (a, b)), ?_⟩
  unfold margSnd
  rw [← Fintype.sum_prod_type_right]
  exact hp.2

private lemma isProb_margFst {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsProb p) : IsProb (margFst p) := by
  refine ⟨fun a => Finset.sum_nonneg (fun b _ => hp.1 (a, b)), ?_⟩
  unfold margFst
  rw [← Fintype.sum_prod_type]
  exact hp.2

private lemma isProb_condDist {α β : Type*} [Fintype α] {p : α × β → ℝ}
    (hp : ∀ x, 0 ≤ p x) {b : β} (hb : 0 < margSnd p b) : IsProb (condDist p b) := by
  refine ⟨fun a => div_nonneg (hp (a, b)) (le_of_lt hb), ?_⟩
  unfold condDist
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hb)

private lemma isProb_jointKernelNoAux {α β : Type*} [Fintype α] [Fintype β]
    {pW : α → ℝ} {K : α → β → ℝ} (hp : IsProb pW) (hK : IsKernel K) :
    IsProb (jointKernelNoAux pW K) := by
  refine ⟨fun wb => mul_nonneg (hp.1 wb.1) (hK.1 wb.1 wb.2), ?_⟩
  unfold jointKernelNoAux
  rw [Fintype.sum_prod_type]
  calc ∑ a : α, ∑ b : β, pW a * K a b
      = ∑ a : α, pW a * ∑ b : β, K a b := by
          refine Finset.sum_congr rfl (fun a _ => (Finset.mul_sum ..).symm)
    _ = ∑ a : α, pW a * 1 := by simp [hK.2]
    _ = 1 := by simp [hp.2]

private lemma isProb_jointKernel {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {pWI : α × γ → ℝ} {K : α → β → ℝ} (hp : IsProb pWI) (hK : IsKernel K) :
    IsProb (jointKernel pWI K) := by
  refine ⟨fun wbi => mul_nonneg (hp.1 (wbi.1, wbi.2.2)) (hK.1 wbi.1 wbi.2.1), ?_⟩
  unfold jointKernel
  rw [Fintype.sum_prod_type]
  calc ∑ a : α, ∑ bi : β × γ, pWI (a, bi.2) * K a bi.1
      = ∑ a : α, ∑ c : γ, ∑ b : β, pWI (a, c) * K a b := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Fintype.sum_prod_type_right]
    _ = ∑ a : α, ∑ c : γ, pWI (a, c) * ∑ b : β, K a b := by
          refine Finset.sum_congr rfl (fun a _ =>
            Finset.sum_congr rfl (fun c _ => (Finset.mul_sum ..).symm))
    _ = ∑ a : α, ∑ c : γ, pWI (a, c) := by simp [hK.2]
    _ = 1 := by rw [← Fintype.sum_prod_type]; exact hp.2

private lemma isKernel_detKernel {α β : Type*} [Fintype β] [DecidableEq β] (f : α → β) :
    IsKernel (detKernel f) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · unfold detKernel; split_ifs <;> norm_num
  · unfold detKernel; simp

private lemma statDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) : statDist p q ≤ 1 := by
  unfold statDist
  have h1 : ∑ a, |p a - q a| ≤ ∑ a, (p a + q a) :=
    Finset.sum_le_sum (fun a _ => by
      calc |p a - q a| ≤ |p a| + |q a| := abs_sub (p a) (q a)
        _ = p a + q a := by rw [abs_of_nonneg (hp.1 a), abs_of_nonneg (hq.1 a)])
  rw [Finset.sum_add_distrib, hp.2, hq.2] at h1
  linarith

private lemma statDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ statDist p q := by
  unfold statDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private lemma statDist_prod_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : β → ℝ) :
    statDist (p ∘ e) (q ∘ e) = statDist p q := by
  unfold statDist
  congr 1
  exact Fintype.sum_equiv e (fun a => |p (e a) - q (e a)|) (fun b => |p b - q b|) (fun _ => rfl)

private lemma isProb_extOutDist {n r ℓ : ℕ}
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    {pW : (Fin n → Bool) → ℝ} (hp : IsProb pW) : IsProb (extOutDist ext pW) := by
  refine ⟨fun yx => mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    (Finset.sum_nonneg (fun w _ => by split_ifs; exact hp.1 w; rfl)), ?_⟩
  unfold extOutDist
  rw [Fintype.sum_prod_type_right]
  calc ∑ x : Fin r → Bool, ∑ y : Fin ℓ → Bool,
          (2 : ℝ) ^ (-(r : ℝ)) * ∑ w, (if ext w x = y then pW w else 0)
      = ∑ x : Fin r → Bool, (2 : ℝ) ^ (-(r : ℝ)) *
          ∑ y : Fin ℓ → Bool, ∑ w, (if ext w x = y then pW w else 0) := by
          refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum ..).symm)
    _ = ∑ x : Fin r → Bool, (2 : ℝ) ^ (-(r : ℝ)) *
          ∑ w, ∑ y : Fin ℓ → Bool, (if ext w x = y then pW w else 0) := by
          refine Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_comm])
    _ = ∑ x : Fin r → Bool, (2 : ℝ) ^ (-(r : ℝ)) * ∑ w, pW w := by
          refine Finset.sum_congr rfl (fun x _ => by simp)
    _ = (Fintype.card (Fin r → Bool) : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
          simp [hp.2]
    _ = (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
          rw [card_fin_bool]; norm_cast
    _ = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          simp

private lemma isProb_extUnifDist (r ℓ : ℕ) : IsProb (extUnifDist r ℓ) := by
  refine ⟨fun _ => le_of_lt (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  unfold extUnifDist
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_fin_bool, nsmul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_natCast (2 : ℝ) r]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp

private lemma isProb_avgHashOutDist {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X]
    [Fintype I] [DecidableEq β] (H : X → α → β) (hX : Nonempty X)
    {pWI : α × I → ℝ} (hp : IsProb pWI) : IsProb (avgHashOutDist H pWI) := by
  have hXc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun yxi => mul_nonneg (inv_nonneg.mpr (le_of_lt hXc))
    (Finset.sum_nonneg (fun w _ => by split_ifs; exact hp.1 (w, yxi.2.2); rfl)), ?_⟩
  unfold avgHashOutDist
  rw [Fintype.sum_prod_type]
  calc ∑ y : β, ∑ xi : X × I, (Fintype.card X : ℝ)⁻¹ * ∑ w, (if H xi.1 w = y then pWI (w, xi.2) else 0)
      = ∑ xi : X × I, (Fintype.card X : ℝ)⁻¹ * ∑ y : β, ∑ w, (if H xi.1 w = y then pWI (w, xi.2) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun xi _ => (Finset.mul_sum ..).symm)
    _ = ∑ xi : X × I, (Fintype.card X : ℝ)⁻¹ * ∑ w, pWI (w, xi.2) := by
          refine Finset.sum_congr rfl (fun xi _ => by rw [Finset.sum_comm]; simp)
    _ = ∑ x : X, (Fintype.card X : ℝ)⁻¹ * ∑ i : I, ∑ w : α, pWI (w, i) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum ..).symm)
    _ = ∑ _x : X, (Fintype.card X : ℝ)⁻¹ * 1 := by
          have h1 : ∑ i : I, ∑ w : α, pWI (w, i) = 1 := by
            rw [← Fintype.sum_prod_type_right]; exact hp.2
          simp [h1]
    _ = 1 := by
          simp [ne_of_gt hXc]

private lemma isProb_avgExtOutDist {n r ℓ : ℕ} {I : Type*} [Fintype I]
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    {pWI : (Fin n → Bool) × I → ℝ} (hp : IsProb pWI) : IsProb (avgExtOutDist ext pWI) := by
  have heq : avgExtOutDist ext pWI = avgHashOutDist (fun x w => ext w x) pWI := by
    ext ⟨y, x, i⟩
    unfold avgExtOutDist avgHashOutDist
    rw [card_fin_bool]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) r, Real.rpow_neg (by norm_num)]
  rw [heq]
  exact isProb_avgHashOutDist _ inferInstance hp

private lemma isProb_avgExtUnifDist {n r ℓ : ℕ} {I : Type*} [Fintype I]
    {pWI : (Fin n → Bool) × I → ℝ} (hp : IsProb pWI) : IsProb (avgExtUnifDist r ℓ pWI) := by
  refine ⟨fun yxi => mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    (Finset.sum_nonneg (fun w _ => hp.1 (w, yxi.2.2))), ?_⟩
  unfold avgExtUnifDist
  rw [Fintype.sum_prod_type]
  calc ∑ y : Fin ℓ → Bool, ∑ xi : (Fin r → Bool) × I,
          (2 : ℝ) ^ (-((ℓ + r) : ℝ)) * margSnd pWI xi.2
      = ∑ _y : Fin ℓ → Bool, ∑ _x : Fin r → Bool,
          (2 : ℝ) ^ (-((ℓ + r) : ℝ)) * ∑ i : I, margSnd pWI i := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum ..).symm)
    _ = ∑ _y : Fin ℓ → Bool, ∑ _x : Fin r → Bool, (2 : ℝ) ^ (-((ℓ + r) : ℝ)) := by
          simp [(isProb_margSnd hp).2]
    _ = (Fintype.card (Fin ℓ → Bool) : ℝ) * ((Fintype.card (Fin r → Bool) : ℝ) *
          (2 : ℝ) ^ (-((ℓ + r) : ℝ))) := by simp
    _ = 1 := by
          simp only [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat]
          rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_natCast (2 : ℝ) r, ← mul_assoc]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          simp

private lemma statDist_avgExt_eq_sum {n r ℓ : ℕ} {I : Type*} [Fintype I]
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    (pWI : (Fin n → Bool) × I → ℝ) (hp : ∀ x, 0 ≤ pWI x) :
    statDist (avgExtOutDist ext pWI) (avgExtUnifDist r ℓ pWI) =
      ∑ i : I, margSnd pWI i * statDist (extOutDist ext (condDist pWI i)) (extUnifDist r ℓ) := by
  unfold statDist
  rw [Fintype.sum_prod_type]
  calc (1 / 2 : ℝ) * ∑ y : Fin ℓ → Bool, ∑ xi : (Fin r → Bool) × I,
          |avgExtOutDist ext pWI (y, xi.1, xi.2) - avgExtUnifDist r ℓ pWI (y, xi.1, xi.2)|
      = (1 / 2 : ℝ) * ∑ i : I, ∑ y : Fin ℓ → Bool, ∑ x : Fin r → Bool,
          |avgExtOutDist ext pWI (y, x, i) - avgExtUnifDist r ℓ pWI (y, x, i)| := by
          congr 1
          calc ∑ y : Fin ℓ → Bool, ∑ xi : (Fin r → Bool) × I,
                  |avgExtOutDist ext pWI (y, xi.1, xi.2) - avgExtUnifDist r ℓ pWI (y, xi.1, xi.2)|
              = ∑ y : Fin ℓ → Bool, ∑ i : I, ∑ x : Fin r → Bool,
                  |avgExtOutDist ext pWI (y, x, i) - avgExtUnifDist r ℓ pWI (y, x, i)| :=
                  Finset.sum_congr rfl (fun y _ => Fintype.sum_prod_type_right _)
            _ = ∑ i : I, ∑ y : Fin ℓ → Bool, ∑ x : Fin r → Bool,
                  |avgExtOutDist ext pWI (y, x, i) - avgExtUnifDist r ℓ pWI (y, x, i)| :=
                  Finset.sum_comm
    _ = ∑ i : I, margSnd pWI i * ((1 / 2 : ℝ) * ∑ yx : (Fin ℓ → Bool) × (Fin r → Bool),
          |extOutDist ext (condDist pWI i) yx - extUnifDist r ℓ yx|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fintype.sum_prod_type]
          by_cases hi : margSnd pWI i = 0
          · have hall : ∀ w, pWI (w, i) = 0 := fun w =>
              le_antisymm (by
                calc pWI (w, i) ≤ ∑ a, pWI (a, i) :=
                      Finset.single_le_sum (fun a _ => hp (a, i)) (Finset.mem_univ w)
                  _ = 0 := hi) (hp (w, i))
            simp [avgExtOutDist, avgExtUnifDist, hi, hall]
          · have hpos : 0 < margSnd pWI i :=
              lt_of_le_of_ne (Finset.sum_nonneg (fun w _ => hp (w, i))) (Ne.symm hi)
            have hfac : ∀ y x,
                |avgExtOutDist ext pWI (y, x, i) - avgExtUnifDist r ℓ pWI (y, x, i)| =
                  margSnd pWI i *
                    |extOutDist ext (condDist pWI i) (y, x) - extUnifDist r ℓ (y, x)| := by
              intro y x
              have heq1 : avgExtOutDist ext pWI (y, x, i) - avgExtUnifDist r ℓ pWI (y, x, i) =
                  margSnd pWI i * (extOutDist ext (condDist pWI i) (y, x) - extUnifDist r ℓ (y, x)) := by
                unfold avgExtOutDist avgExtUnifDist extOutDist extUnifDist condDist
                have hs : (∑ w, if ext w x = y then pWI (w, i) / margSnd pWI i else 0) =
                    (∑ w, if ext w x = y then pWI (w, i) else 0) / margSnd pWI i := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> simp)
                rw [hs]
                have hne : margSnd pWI i ≠ 0 := ne_of_gt hpos
                field_simp [hne]
              rw [heq1, abs_mul, abs_of_pos hpos]
            simp_rw [hfac, ← Finset.mul_sum]
            ring

private lemma statDist_avgHash_eq_sum {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X]
    [Fintype I] [DecidableEq β] (H : X → α → β) (pWI : α × I → ℝ) (hp : ∀ x, 0 ≤ pWI x) :
    statDist (avgHashOutDist H pWI) (avgHashUnifDist pWI) =
      ∑ i : I, margSnd pWI i * statDist (hashOutDist H (condDist pWI i)) (hashUnifDist β X) := by
  unfold statDist
  rw [Fintype.sum_prod_type]
  calc (1 / 2 : ℝ) * ∑ y : β, ∑ xi : X × I,
          |avgHashOutDist H pWI (y, xi.1, xi.2) - avgHashUnifDist pWI (y, xi.1, xi.2)|
      = (1 / 2 : ℝ) * ∑ i : I, ∑ y : β, ∑ x : X,
          |avgHashOutDist H pWI (y, x, i) - avgHashUnifDist pWI (y, x, i)| := by
          congr 1
          calc ∑ y : β, ∑ xi : X × I,
                  |avgHashOutDist H pWI (y, xi.1, xi.2) - avgHashUnifDist pWI (y, xi.1, xi.2)|
              = ∑ y : β, ∑ i : I, ∑ x : X,
                  |avgHashOutDist H pWI (y, x, i) - avgHashUnifDist pWI (y, x, i)| :=
                  Finset.sum_congr rfl (fun y _ => Fintype.sum_prod_type_right _)
            _ = ∑ i : I, ∑ y : β, ∑ x : X,
                  |avgHashOutDist H pWI (y, x, i) - avgHashUnifDist pWI (y, x, i)| :=
                  Finset.sum_comm
    _ = ∑ i : I, margSnd pWI i * ((1 / 2 : ℝ) * ∑ yx : β × X,
          |hashOutDist H (condDist pWI i) yx - hashUnifDist β X yx|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fintype.sum_prod_type]
          by_cases hi : margSnd pWI i = 0
          · have hall : ∀ w, pWI (w, i) = 0 := fun w =>
              le_antisymm (by
                calc pWI (w, i) ≤ ∑ a, pWI (a, i) :=
                      Finset.single_le_sum (fun a _ => hp (a, i)) (Finset.mem_univ w)
                  _ = 0 := hi) (hp (w, i))
            simp [avgHashOutDist, avgHashUnifDist, hi, hall]
          · have hpos : 0 < margSnd pWI i :=
              lt_of_le_of_ne (Finset.sum_nonneg (fun w _ => hp (w, i))) (Ne.symm hi)
            have hfac : ∀ y x,
                |avgHashOutDist H pWI (y, x, i) - avgHashUnifDist pWI (y, x, i)| =
                  margSnd pWI i *
                    |hashOutDist H (condDist pWI i) (y, x) - hashUnifDist β X (y, x)| := by
              intro y x
              have heq1 : avgHashOutDist H pWI (y, x, i) - avgHashUnifDist pWI (y, x, i) =
                  margSnd pWI i * (hashOutDist H (condDist pWI i) (y, x) - hashUnifDist β X (y, x)) := by
                unfold avgHashOutDist avgHashUnifDist hashOutDist hashUnifDist condDist
                have hs : (∑ w, if H x w = y then pWI (w, i) / margSnd pWI i else 0) =
                    (∑ w, if H x w = y then pWI (w, i) else 0) / margSnd pWI i := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> simp)
                rw [hs]
                have hne : margSnd pWI i ≠ 0 := ne_of_gt hpos
                field_simp [hne]
              rw [heq1, abs_mul, abs_of_pos hpos]
            simp_rw [hfac, ← Finset.mul_sum]
            ring

/-- Core finite Leftover Hash Lemma on arbitrary nonempty finite types. -/
private lemma lhl_core {α β X : Type*} [Fintype α] [Fintype β] [Fintype X] [DecidableEq β]
    (H : X → α → β) (hH : IsUniversalHash H) (pW : α → ℝ) (hp : IsProb pW) :
    statDist (hashOutDist H pW) (hashUnifDist β X) ≤
      (1 / 2 : ℝ) * Real.sqrt (maxProb pW * (Fintype.card β : ℝ)) := by
  classical
  have : Nonempty X := hH.1
  have hXc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hβne : Nonempty β := by
    obtain ⟨w, _⟩ := isProb_nonempty hp
    obtain ⟨x⟩ := hH.1
    exact ⟨H x w⟩
  have hβc : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  let f : β × X → ℝ := fun yx => hashOutDist H pW yx - hashUnifDist β X yx
  have hcs : (∑ yx : β × X, |f yx|) ^ 2 ≤
      (Fintype.card (β × X) : ℝ) * ∑ yx : β × X, (f yx) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (β × X))
      (fun _ => (1 : ℝ)) (fun yx => |f yx|)
    simpa [sq_abs] using h
  have hsum_out : ∑ yx : β × X, hashOutDist H pW yx = 1 := by
    unfold hashOutDist
    rw [Fintype.sum_prod_type_right]
    calc ∑ x : X, ∑ y : β, (Fintype.card X : ℝ)⁻¹ * ∑ w, (if H x w = y then pW w else 0)
        = ∑ x : X, (Fintype.card X : ℝ)⁻¹ * ∑ y : β, ∑ w, (if H x w = y then pW w else 0) :=
            Finset.sum_congr rfl (fun x _ => (Finset.mul_sum ..).symm)
      _ = ∑ x : X, (Fintype.card X : ℝ)⁻¹ * ∑ w, pW w :=
            Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_comm]; simp)
      _ = 1 := by simp [hp.2, ne_of_gt hXc]
  have hsum_sq : ∑ yx : β × X, (f yx) ^ 2 =
      (∑ yx : β × X, (hashOutDist H pW yx) ^ 2) - (Fintype.card β : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ := by
    have hexp : ∀ yx : β × X, (f yx) ^ 2 =
        (hashOutDist H pW yx) ^ 2 -
          2 * ((Fintype.card β : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹) * hashOutDist H pW yx +
          ((Fintype.card β : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹) ^ 2 := by
      intro yx; dsimp only [f, hashUnifDist]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_out]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    field_simp [ne_of_gt hβc, ne_of_gt hXc]
    ring
  have hcoll : ∑ yx : β × X, (hashOutDist H pW yx) ^ 2 =
      (Fintype.card X : ℝ)⁻¹ * ∑ w₁ : α, ∑ w₂ : α,
        pW w₁ * pW w₂ * (((Finset.univ.filter (fun x : X => H x w₁ = H x w₂)).card : ℝ) /
          (Fintype.card X : ℝ)) := by
    unfold hashOutDist
    rw [Fintype.sum_prod_type_right]
    calc ∑ x : X, ∑ y : β, ((Fintype.card X : ℝ)⁻¹ * ∑ w, if H x w = y then pW w else 0) ^ 2
        = (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
            ∑ x : X, ∑ y : β, (∑ w, if H x w = y then pW w else 0) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
      _ = (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
            ∑ x : X, ∑ w₁ : α, ∑ w₂ : α, if H x w₁ = H x w₂ then pW w₁ * pW w₂ else 0 := by
            congr 1
            refine Finset.sum_congr rfl (fun x _ => ?_)
            calc ∑ y : β, (∑ w, if H x w = y then pW w else 0) ^ 2
                = ∑ y : β, ∑ w₁ : α, ∑ w₂ : α,
                    (if H x w₁ = y then pW w₁ else 0) * (if H x w₂ = y then pW w₂ else 0) := by
                    refine Finset.sum_congr rfl (fun y _ => ?_)
                    rw [sq, Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun w₁ _ => Finset.mul_sum ..)
              _ = ∑ w₁ : α, ∑ w₂ : α, ∑ y : β,
                    (if H x w₁ = y then pW w₁ else 0) * (if H x w₂ = y then pW w₂ else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun w₁ _ => Finset.sum_comm)
              _ = ∑ w₁ : α, ∑ w₂ : α, if H x w₁ = H x w₂ then pW w₁ * pW w₂ else 0 := by
                    refine Finset.sum_congr rfl (fun w₁ _ =>
                      Finset.sum_congr rfl (fun w₂ _ => ?_))
                    have hsum : ∑ y : β,
                        (if H x w₁ = y then pW w₁ else 0) * (if H x w₂ = y then pW w₂ else 0) =
                        ∑ y : β, if H x w₁ = y then
                          (if H x w₂ = y then pW w₁ * pW w₂ else 0) else 0 :=
                      Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
                    rw [hsum]
                    simp [eq_comm]
      _ = (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
            ∑ w₁ : α, ∑ w₂ : α, ∑ x : X, if H x w₁ = H x w₂ then pW w₁ * pW w₂ else 0 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun w₁ _ => Finset.sum_comm)
      _ = (Fintype.card X : ℝ)⁻¹ * ∑ w₁ : α, ∑ w₂ : α,
            pW w₁ * pW w₂ * (((Finset.univ.filter (fun x : X => H x w₁ = H x w₂)).card : ℝ) /
              (Fintype.card X : ℝ)) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun w₁ _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun w₂ _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            ring
  have hcoll_le : ∑ w₁ : α, ∑ w₂ : α,
      pW w₁ * pW w₂ * (((Finset.univ.filter (fun x : X => H x w₁ = H x w₂)).card : ℝ) /
        (Fintype.card X : ℝ)) ≤
      maxProb pW + (Fintype.card β : ℝ)⁻¹ := by
    have hsplit : ∀ w₁ w₂ : α,
        pW w₁ * pW w₂ * (((Finset.univ.filter (fun x : X => H x w₁ = H x w₂)).card : ℝ) /
          (Fintype.card X : ℝ)) ≤
        (if w₁ = w₂ then pW w₁ * pW w₂ else 0) + (Fintype.card β : ℝ)⁻¹ * (pW w₁ * pW w₂) := by
      intro w₁ w₂
      by_cases heq : w₁ = w₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        rw [div_self (ne_of_gt hXc), mul_one]
        have hnn : 0 ≤ (Fintype.card β : ℝ)⁻¹ * (pW w₁ * pW w₁) :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hβc)) (mul_nonneg (hp.1 w₁) (hp.1 w₁))
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        rw [hH.2 w₁ w₂ heq]
        linarith
    calc ∑ w₁ : α, ∑ w₂ : α,
            pW w₁ * pW w₂ * (((Finset.univ.filter (fun x : X => H x w₁ = H x w₂)).card : ℝ) /
              (Fintype.card X : ℝ))
        ≤ ∑ w₁ : α, ∑ w₂ : α,
            ((if w₁ = w₂ then pW w₁ * pW w₂ else 0) + (Fintype.card β : ℝ)⁻¹ * (pW w₁ * pW w₂)) :=
            Finset.sum_le_sum (fun w₁ _ => Finset.sum_le_sum (fun w₂ _ => hsplit w₁ w₂))
      _ = (∑ w₁ : α, pW w₁ * pW w₁) + (Fintype.card β : ℝ)⁻¹ * ((∑ w₁ : α, pW w₁) * (∑ w₂ : α, pW w₂)) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl (fun w₁ _ => by simp)
            · simp_rw [← Finset.mul_sum]
              rw [Finset.sum_mul]
      _ ≤ maxProb pW + (Fintype.card β : ℝ)⁻¹ := by
            rw [hp.2, mul_one, mul_one]
            have h1 : ∑ w₁ : α, pW w₁ * pW w₁ ≤ ∑ w₁ : α, maxProb pW * pW w₁ :=
              Finset.sum_le_sum (fun w₁ _ => mul_le_mul_of_nonneg_right (le_maxProb pW w₁) (hp.1 w₁))
            rw [← Finset.mul_sum, hp.2, mul_one] at h1
            linarith
  have hvar_le : (Fintype.card (β × X) : ℝ) * ∑ yx : β × X, (f yx) ^ 2 ≤
      maxProb pW * (Fintype.card β : ℝ) := by
    rw [hsum_sq, hcoll]
    simp only [Fintype.card_prod, Nat.cast_mul]
    have h1 : (Fintype.card X : ℝ)⁻¹ * (∑ w₁ : α, ∑ w₂ : α,
        pW w₁ * pW w₂ * (((Finset.univ.filter (fun x : X => H x w₁ = H x w₂)).card : ℝ) /
          (Fintype.card X : ℝ))) - (Fintype.card β : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ ≤
        (Fintype.card X : ℝ)⁻¹ * maxProb pW := by
      have hm := mul_le_mul_of_nonneg_left hcoll_le (inv_nonneg.mpr (le_of_lt hXc))
      linarith
    calc (Fintype.card β : ℝ) * (Fintype.card X : ℝ) * _
        ≤ (Fintype.card β : ℝ) * (Fintype.card X : ℝ) * ((Fintype.card X : ℝ)⁻¹ * maxProb pW) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hβc) (le_of_lt hXc))
      _ = maxProb pW * (Fintype.card β : ℝ) := by
            field_simp [ne_of_gt hXc]
  have hsq : (∑ yx : β × X, |f yx|) ^ 2 ≤ maxProb pW * (Fintype.card β : ℝ) := le_trans hcs hvar_le
  have hl1 : ∑ yx : β × X, |f yx| ≤ Real.sqrt (maxProb pW * (Fintype.card β : ℝ)) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  unfold statDist
  exact mul_le_mul_of_nonneg_left hl1 (by norm_num)

private lemma lhl_param_bound {m ε : ℝ} {ℓ : ℕ} (hε : 0 < ε)
    (hℓ : (ℓ : ℝ) ≤ m - 2 * log2 (1 / ε) + 2) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ)) ≤ ε := by
  have hlog : (ℓ : ℝ) - m ≤ 2 + 2 * log2 ε := by
    have : log2 (1 / ε) = -log2 ε := by rw [one_div, log2_inv]
    linarith
  have hpow : (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ) ≤ (2 * ε) ^ 2 := by
    calc (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ)
        = (2 : ℝ) ^ ((ℓ : ℝ) - m) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
      _ ≤ (2 : ℝ) ^ (2 + 2 * log2 ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) ^ log2 ε) ^ (2 : ℕ) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                mul_comm (2 : ℝ) (log2 ε),
                Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_cast
      _ = (2 * ε) ^ 2 := by
            rw [two_rpow_log2 hε]
            ring
  have hs : Real.sqrt ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ)) ≤ 2 * ε := by
    calc Real.sqrt ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ))
        ≤ Real.sqrt ((2 * ε) ^ 2) := Real.sqrt_le_sqrt hpow
      _ = 2 * ε := Real.sqrt_sq (by linarith)
  linarith

/-- Core finite Generalized Leftover Hash Lemma on arbitrary nonempty finite types. -/
private lemma gen_lhl_core {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X] [Fintype I]
    [DecidableEq β] (H : X → α → β) (hH : IsUniversalHash H)
    (pWI : α × I → ℝ) (hp : IsProb pWI) :
    statDist (avgHashOutDist H pWI) (avgHashUnifDist pWI) ≤
      (1 / 2 : ℝ) * Real.sqrt (avgPred pWI * (Fintype.card β : ℝ)) := by
  have hpI : IsProb (margSnd pWI) := isProb_margSnd hp
  rw [statDist_avgHash_eq_sum H pWI hp.1]
  have h1 : ∑ i : I, margSnd pWI i * statDist (hashOutDist H (condDist pWI i)) (hashUnifDist β X) ≤
      ∑ i : I, margSnd pWI i * ((1 / 2 : ℝ) * Real.sqrt (maxProb (condDist pWI i) * (Fintype.card β : ℝ))) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hi : margSnd pWI i = 0
    · simp [hi]
    · have hpos : 0 < margSnd pWI i := lt_of_le_of_ne (hpI.1 i) (Ne.symm hi)
      exact mul_le_mul_of_nonneg_left
        (lhl_core H hH (condDist pWI i) (isProb_condDist hp.1 hpos)) (le_of_lt hpos)
  have h2 : ∑ i : I, margSnd pWI i * Real.sqrt (maxProb (condDist pWI i) * (Fintype.card β : ℝ)) ≤
      Real.sqrt (avgPred pWI * (Fintype.card β : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun i => Real.sqrt (margSnd pWI i))
      (fun i => Real.sqrt (margSnd pWI i * (maxProb (condDist pWI i) * (Fintype.card β : ℝ))))
    have hlhs : ∑ i : I, Real.sqrt (margSnd pWI i) *
        Real.sqrt (margSnd pWI i * (maxProb (condDist pWI i) * (Fintype.card β : ℝ))) =
        ∑ i : I, margSnd pWI i * Real.sqrt (maxProb (condDist pWI i) * (Fintype.card β : ℝ)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Real.sqrt_mul (hpI.1 i), ← mul_assoc, Real.mul_self_sqrt (hpI.1 i)]
    have hrhs1 : ∑ i : I, (Real.sqrt (margSnd pWI i)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hpI.1 _)]
      exact hpI.2
    have hrhs2 : ∑ i : I,
        (Real.sqrt (margSnd pWI i * (maxProb (condDist pWI i) * (Fintype.card β : ℝ)))) ^ 2 =
        avgPred pWI * (Fintype.card β : ℝ) := by
      have hsq : ∀ i : I,
          (Real.sqrt (margSnd pWI i * (maxProb (condDist pWI i) * (Fintype.card β : ℝ)))) ^ 2 =
          margSnd pWI i * maxProb (condDist pWI i) * (Fintype.card β : ℝ) := by
        intro i
        have hnn : 0 ≤ margSnd pWI i * (maxProb (condDist pWI i) * (Fintype.card β : ℝ)) :=
          mul_nonneg (hpI.1 i) (mul_nonneg
            (maxProb_nonneg (fun a => div_nonneg (hp.1 (a, i)) (hpI.1 i)))
            (Nat.cast_nonneg _))
        rw [Real.sq_sqrt hnn]
        ring
      simp_rw [hsq, ← Finset.sum_mul]
      rw [← avgPred_eq_sum_cond pWI hp.1]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    have hnn : 0 ≤ ∑ i : I, margSnd pWI i *
        Real.sqrt (maxProb (condDist pWI i) * (Fintype.card β : ℝ)) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hpI.1 i) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  calc ∑ i : I, margSnd pWI i * statDist (hashOutDist H (condDist pWI i)) (hashUnifDist β X)
      ≤ ∑ i : I, margSnd pWI i * ((1 / 2 : ℝ) *
          Real.sqrt (maxProb (condDist pWI i) * (Fintype.card β : ℝ))) := h1
    _ = (1 / 2 : ℝ) * ∑ i : I, margSnd pWI i *
          Real.sqrt (maxProb (condDist pWI i) * (Fintype.card β : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (avgPred pWI * (Fintype.card β : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- Existence of a universal hash family from {0,1}^n to {0,1}^ℓ (all ℓ × n binary matrices). -/
private lemma exists_universal_hash_bits (n ℓ : ℕ) :
    ∃ (r : ℕ) (H : (Fin r → Bool) → (Fin n → Bool) → (Fin ℓ → Bool)), IsUniversalHash H := by
  let r := ℓ * n
  let e : (Fin r → Bool) ≃ (Fin ℓ → Fin n → ZMod 2) :=
    (Equiv.piCongrLeft' (fun _ : Fin (ℓ * n) => Bool) finProdFinEquiv.symm).trans
      ((Equiv.curry (Fin ℓ) (Fin n) Bool).trans
        (Equiv.piCongrRight (fun _ => Equiv.piCongrRight (fun _ =>
          { toFun := fun b => if b then 1 else 0
            invFun := fun z => decide (z = 1)
            left_inv := fun b => by cases b <;> decide
            right_inv := fun z => by
              have hz : ∀ w : ZMod 2, (if decide (w = 1) = true then (1 : ZMod 2) else 0) = w := by decide
              exact hz z }))))
  let toZ : (Fin n → Bool) → Fin n → ZMod 2 := fun a j => if a j then 1 else 0
  let H : (Fin r → Bool) → (Fin n → Bool) → (Fin ℓ → Bool) :=
    fun x a i => decide (∑ j : Fin n, e x i j * toZ a j = 0)
  refine ⟨r, H, ⟨inferInstance, ?_⟩⟩
  intro a b hab
  have hdiff : ∃ j₀ : Fin n, a j₀ ≠ b j₀ := by
    by_contra h
    push Not at h
    exact hab (funext h)
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hcard_eq : (Finset.univ.filter (fun x : Fin r → Bool => H x a = H x b)).card =
      (Finset.univ.filter (fun A : Fin ℓ → Fin n → ZMod 2 =>
        ∀ i : Fin ℓ, ∑ j : Fin n, A i j * (toZ a j - toZ b j) = 0)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i
      have hi := congrFun hx i
      simp only [H, decide_eq_decide] at hi
      have hsub : ∑ j : Fin n, e x i j * (toZ a j - toZ b j) =
          (∑ j : Fin n, e x i j * toZ a j) - (∑ j : Fin n, e x i j * toZ b j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsub]
      have hz : ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u - v = 0 := by decide
      exact hz _ _ hi
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro A hA
      refine ⟨e.symm A, ?_, e.apply_symm_apply A⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      funext i
      have hi := hA i
      have hsub : ∑ j : Fin n, A i j * (toZ a j - toZ b j) =
          (∑ j : Fin n, A i j * toZ a j) - (∑ j : Fin n, A i j * toZ b j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsub] at hi
      simp only [H, e.apply_symm_apply, decide_eq_decide]
      have hz : ∀ u v : ZMod 2, u - v = 0 → (u = 0 ↔ v = 0) := by decide
      exact hz _ _ hi
  have hrow_card : (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
      ∑ j : Fin n, v j * (toZ a j - toZ b j) = 0)).card * 2 = 2 ^ n := by
    let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun v => Function.update v j₀ (v j₀ + 1)
        invFun := fun v => Function.update v j₀ (v j₀ + 1)
        left_inv := fun v => by
          ext j; by_cases hj : j = j₀
          · subst hj; simp only [Function.update_self]
            exact (by decide : ∀ z : ZMod 2, z + 1 + 1 = z) (v j)
          · simp [hj]
        right_inv := fun v => by
          ext j; by_cases hj : j = j₀
          · subst hj; simp only [Function.update_self]
            exact (by decide : ∀ z : ZMod 2, z + 1 + 1 = z) (v j)
          · simp [hj] }
    have hd0 : toZ a j₀ - toZ b j₀ = 1 := by
      have hz : ∀ x y : Bool, x ≠ y → (if x then (1 : ZMod 2) else 0) - (if y then 1 else 0) = 1 := by decide
      exact hz (a j₀) (b j₀) hj₀
    have hbij : (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
          ∑ j : Fin n, v j * (toZ a j - toZ b j) = 0)).card =
        (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
          ∑ j : Fin n, v j * (toZ a j - toZ b j) ≠ 0)).card := by
      refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hsum : ∑ j : Fin n, flip v j * (toZ a j - toZ b j) =
            (∑ j : Fin n, v j * (toZ a j - toZ b j)) + 1 := by
          have : ∑ j : Fin n, (flip v j * (toZ a j - toZ b j) - v j * (toZ a j - toZ b j)) = 1 := by
            rw [Finset.sum_eq_single j₀]
            · simp [flip, hd0]
            · intro j _ hj; simp [flip, hj]
            · simp
          rw [Finset.sum_sub_distrib] at this
          rw [← this]; ring
        rw [hsum, hv, zero_add]
        decide
      · intro v₁ _ v₂ _ h; exact flip.injective h
      · intro v hv
        refine ⟨flip v, ?_, flip.apply_symm_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hsum : ∑ j : Fin n, flip v j * (toZ a j - toZ b j) =
            (∑ j : Fin n, v j * (toZ a j - toZ b j)) + 1 := by
          have : ∑ j : Fin n, (flip v j * (toZ a j - toZ b j) - v j * (toZ a j - toZ b j)) = 1 := by
            rw [Finset.sum_eq_single j₀]
            · simp [flip, hd0]
            · intro j _ hj; simp [flip, hj]
            · simp
          rw [Finset.sum_sub_distrib] at this
          rw [← this]; ring
        rw [hsum]
        have hz : ∀ u : ZMod 2, u ≠ 0 → u + 1 = 0 := by decide
        exact hz _ hv
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → ZMod 2)))
      (p := fun v => ∑ j : Fin n, v j * (toZ a j - toZ b j) = 0)
    have hcard2 : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [Fintype.card_fun, ZMod.card]
    rw [Finset.card_univ, hcard2] at htot
    have hnot : (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
        ¬ ∑ j : Fin n, v j * (toZ a j - toZ b j) = 0)).card =
      (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
        ∑ j : Fin n, v j * (toZ a j - toZ b j) ≠ 0)).card := rfl
    rw [hnot, ← hbij] at htot
    omega
  let goodRow : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter (fun v => ∑ j : Fin n, v j * (toZ a j - toZ b j) = 0)
  have hpi_card : (Finset.univ.filter (fun A : Fin ℓ → Fin n → ZMod 2 =>
      ∀ i : Fin ℓ, ∑ j : Fin n, A i j * (toZ a j - toZ b j) = 0)).card = goodRow.card ^ ℓ := by
    have heq : Finset.univ.filter (fun A : Fin ℓ → Fin n → ZMod 2 =>
        ∀ i : Fin ℓ, ∑ j : Fin n, A i j * (toZ a j - toZ b j) = 0) =
        Fintype.piFinset (fun _ : Fin ℓ => goodRow) := by
      ext A; simp [goodRow, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    simp
  have hmul_eq : (Finset.univ.filter (fun x : Fin r → Bool => H x a = H x b)).card * 2 ^ ℓ = 2 ^ r := by
    rw [hcard_eq, hpi_card, ← mul_pow, hrow_card, ← pow_mul, mul_comm n ℓ]
  rw [card_fin_bool r, card_fin_bool ℓ]
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  have h2ℓ : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hcast : ((Finset.univ.filter (fun x : Fin r → Bool => H x a = H x b)).card : ℝ) *
      (2 : ℝ) ^ ℓ = (2 : ℝ) ^ r := by exact_mod_cast hmul_eq
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff h2r, inv_mul_eq_div, eq_div_iff h2ℓ]
  exact hcast

/-! ### Internal Helper for Average Min-Entropy Chain Rule -/

private lemma avgMinEntropy_chain_rule {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : (α × β) × γ → ℝ) (hp : IsProb p) {lam : ℝ}
    (hcard : (Fintype.card β : ℝ) ≤ (2 : ℝ) ^ lam) :
    avgMinEntropy (fun (x : α × (β × γ)) => p ((x.1, x.2.1), x.2.2)) ≥ avgMinEntropy p - lam ∧
    avgMinEntropy p - lam ≥ avgMinEntropy (fun (x : α × γ) => ∑ b : β, p ((x.1, b), x.2)) - lam := by
  have hp1 : IsProb (fun (x : α × (β × γ)) => p ((x.1, x.2.1), x.2.2)) := by
    refine ⟨fun x => hp.1 ((x.1, x.2.1), x.2.2), ?_⟩
    let e : α × β × γ ≃ (α × β) × γ := (Equiv.prodAssoc α β γ).symm
    exact (Fintype.sum_equiv e (fun x => p ((x.1, x.2.1), x.2.2)) p (fun _ => rfl)).trans hp.2
  have hp3 : IsProb (fun (x : α × γ) => ∑ b : β, p ((x.1, b), x.2)) := by
    refine ⟨fun ac => Finset.sum_nonneg (fun b _ => hp.1 ((ac.1, b), ac.2)), ?_⟩
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ c : γ, ∑ b : β, p ((a, b), c)
        = ∑ a : α, ∑ b : β, ∑ c : γ, p ((a, b), c) :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ ab : α × β, ∑ c : γ, p (ab, c) :=
            (Fintype.sum_prod_type (fun ab : α × β => ∑ c : γ, p (ab, c))).symm
      _ = ∑ abc : (α × β) × γ, p abc :=
            (Fintype.sum_prod_type p).symm
      _ = 1 := hp.2
  constructor
  · have hpred : avgPred (fun (x : α × (β × γ)) => p ((x.1, x.2.1), x.2.2)) ≤
        (2 : ℝ) ^ lam * avgPred p := by
      unfold avgPred
      rw [Fintype.sum_prod_type]
      calc ∑ b : β, ∑ c : γ, maxProb (fun a => p ((a, b), c))
          ≤ ∑ _b : β, ∑ c : γ, maxProb (fun ab : α × β => p (ab, c)) :=
              Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => by
                by_cases hα : (Finset.univ : Finset α).Nonempty
                · have hαβ : (Finset.univ : Finset (α × β)).Nonempty := by
                    obtain ⟨a, _⟩ := hα; exact ⟨(a, b), Finset.mem_univ _⟩
                  simp only [maxProb, hα, hαβ, ↓reduceDIte]
                  exact Finset.sup'_le hα _ (fun a _ =>
                    Finset.le_sup' (fun ab : α × β => p (ab, c)) (Finset.mem_univ (a, b)))
                · have hαβ : ¬ (Finset.univ : Finset (α × β)).Nonempty := by
                    intro ⟨ab, _⟩; exact hα ⟨ab.1, Finset.mem_univ _⟩
                  simp only [maxProb, hα, hαβ, ↓reduceDIte, le_refl]))
        _ = (Fintype.card β : ℝ) * ∑ c : γ, maxProb (fun ab : α × β => p (ab, c)) := by simp
        _ ≤ (2 : ℝ) ^ lam * ∑ c : γ, maxProb (fun ab : α × β => p (ab, c)) :=
              mul_le_mul_of_nonneg_right hcard
                (Finset.sum_nonneg (fun c _ => maxProb_nonneg (fun ab => hp.1 (ab, c))))
    have hlog := log2_le_log2 (avgPred_pos hp1) hpred
    rw [log2_mul (Real.rpow_pos_of_pos (by norm_num) lam) (avgPred_pos hp), log2_two_rpow] at hlog
    unfold avgMinEntropy
    linarith
  · have hpred : avgPred p ≤ avgPred (fun (x : α × γ) => ∑ b : β, p ((x.1, b), x.2)) := by
      unfold avgPred
      refine Finset.sum_le_sum (fun c _ => ?_)
      by_cases hαβ : (Finset.univ : Finset (α × β)).Nonempty
      · have hα : (Finset.univ : Finset α).Nonempty := by
          obtain ⟨ab, _⟩ := hαβ; exact ⟨ab.1, Finset.mem_univ _⟩
        simp only [maxProb, hαβ, hα, ↓reduceDIte]
        exact Finset.sup'_le hαβ _ (fun ab _ =>
          le_trans (Finset.single_le_sum (fun b _ => hp.1 ((ab.1, b), c)) (Finset.mem_univ ab.2))
            (Finset.le_sup' (fun a => ∑ b : β, p ((a, b), c)) (Finset.mem_univ ab.1)))
      · have hα : ¬ (Finset.univ : Finset α).Nonempty := by
          intro ⟨a, _⟩
          obtain ⟨ab, _⟩ := isProb_nonempty hp
          exact hαβ ⟨(a, ab.1.2), Finset.mem_univ _⟩
        simp only [maxProb, hαβ, hα, ↓reduceDIte, le_refl]
    have hlog := log2_le_log2 (avgPred_pos hp) hpred
    unfold avgMinEntropy
    linarith

private lemma avgMinEntropy_of_card_range {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : (α × β) × γ → ℝ) (hp : IsProb p) {lam : ℝ}
    (hrange : ((Finset.univ.filter (fun b : β => ∃ a c, 0 < p ((a, b), c))).card : ℝ) ≤ (2 : ℝ) ^ lam) :
    avgMinEntropy (fun (x : α × (β × γ)) => p ((x.1, x.2.1), x.2.2)) ≥ avgMinEntropy p - lam := by
  let S : Finset β := Finset.univ.filter (fun b => ∃ a c, 0 < p ((a, b), c))
  have hp1 : IsProb (fun (x : α × (β × γ)) => p ((x.1, x.2.1), x.2.2)) := by
    refine ⟨fun x => hp.1 ((x.1, x.2.1), x.2.2), ?_⟩
    let e : α × β × γ ≃ (α × β) × γ := (Equiv.prodAssoc α β γ).symm
    exact (Fintype.sum_equiv e (fun x => p ((x.1, x.2.1), x.2.2)) p (fun _ => rfl)).trans hp.2
  have hpred : avgPred (fun (x : α × (β × γ)) => p ((x.1, x.2.1), x.2.2)) ≤ (2 : ℝ) ^ lam * avgPred p := by
    unfold avgPred
    rw [Fintype.sum_prod_type]
    have hzero : ∀ b : β, b ∉ S → ∑ c : γ, maxProb (fun a => p ((a, b), c)) = 0 := by
      intro b hb
      refine Finset.sum_eq_zero (fun c _ => ?_)
      have hall : ∀ a : α, p ((a, b), c) = 0 := fun a => by
        by_contra hne
        have hpos : 0 < p ((a, b), c) := lt_of_le_of_ne (hp.1 ((a, b), c)) (Ne.symm hne)
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨a, c, hpos⟩⟩)
      unfold maxProb
      split_ifs with hne
      · apply le_antisymm
        · exact Finset.sup'_le hne _ (fun a _ => le_of_eq (hall a))
        · obtain ⟨a, ha⟩ := hne
          exact le_trans (le_of_eq (hall a).symm) (Finset.le_sup' (fun x => p ((x, b), c)) ha)
      · rfl
    calc ∑ b : β, ∑ c : γ, maxProb (fun a => p ((a, b), c))
        = ∑ b ∈ S, ∑ c : γ, maxProb (fun a => p ((a, b), c)) :=
            (Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => hzero b hb)).symm
      _ ≤ ∑ _b ∈ S, ∑ c : γ, maxProb (fun ab : α × β => p (ab, c)) :=
            Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => by
              by_cases hα : (Finset.univ : Finset α).Nonempty
              · have hαβ : (Finset.univ : Finset (α × β)).Nonempty := by
                  obtain ⟨a, _⟩ := hα; exact ⟨(a, b), Finset.mem_univ _⟩
                simp only [maxProb, hα, hαβ, ↓reduceDIte]
                exact Finset.sup'_le hα _ (fun a _ =>
                  Finset.le_sup' (fun ab : α × β => p (ab, c)) (Finset.mem_univ (a, b)))
              · have hαβ : ¬ (Finset.univ : Finset (α × β)).Nonempty := by
                  intro ⟨ab, _⟩; exact hα ⟨ab.1, Finset.mem_univ _⟩
                simp only [maxProb, hα, hαβ, ↓reduceDIte, le_refl]))
      _ = (S.card : ℝ) * ∑ c : γ, maxProb (fun ab : α × β => p (ab, c)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ lam * ∑ c : γ, maxProb (fun ab : α × β => p (ab, c)) :=
            mul_le_mul_of_nonneg_right hrange
              (Finset.sum_nonneg (fun c _ => maxProb_nonneg (fun ab => hp.1 (ab, c))))
  have hlog := log2_le_log2 (avgPred_pos hp1) hpred
  rw [log2_mul (Real.rpow_pos_of_pos (by norm_num) lam) (avgPred_pos hp), log2_two_rpow] at hlog
  unfold avgMinEntropy
  linarith

private lemma avgMinEntropy_unit_eq_minEntropy {α : Type*} [Fintype α] (p : α → ℝ) :
    avgMinEntropy (fun x : α × Unit => p x.1) = minEntropy p := by
  unfold avgMinEntropy avgPred minEntropy
  simp

private lemma avgMinEntropy_push_inj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (f : α → β) (hf : Function.Injective f) (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) :
    avgMinEntropy (fun yc : β × γ => ∑ a : α, if f a = yc.1 then p (a, yc.2) else 0) =
      avgMinEntropy p := by
  unfold avgMinEntropy avgPred
  congr 2
  refine Finset.sum_congr rfl (fun c _ => ?_)
  apply le_antisymm
  · by_cases hβ : (Finset.univ : Finset β).Nonempty
    · by_cases hα : (Finset.univ : Finset α).Nonempty
      · simp only [maxProb, hβ, hα, ↓reduceDIte]
        refine Finset.sup'_le hβ _ (fun y _ => ?_)
        by_cases hex : ∃ a, f a = y
        · obtain ⟨a, rfl⟩ := hex
          have hs : (∑ a' : α, if f a' = f a then p (a', c) else 0) = p (a, c) := by
            refine (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_).trans (by simp)
            intro a' _ hne; simp [hf.ne hne]
          rw [hs]
          exact Finset.le_sup' (fun a => p (a, c)) (Finset.mem_univ a)
        · push Not at hex
          have hs : (∑ a' : α, if f a' = y then p (a', c) else 0) = 0 :=
            Finset.sum_eq_zero (fun a' _ => if_neg (hex a'))
          rw [hs]
          obtain ⟨a, ha⟩ := hα
          exact le_trans (hp (a, c)) (Finset.le_sup' (fun a => p (a, c)) ha)
      · simp only [maxProb, hβ, hα, ↓reduceDIte]
        refine Finset.sup'_le hβ _ (fun y _ => ?_)
        have hs : (∑ a' : α, if f a' = y then p (a', c) else 0) = 0 :=
          Finset.sum_eq_zero (fun a' _ => by exfalso; exact hα ⟨a', Finset.mem_univ a'⟩)
        rw [hs]
    · have hα : ¬ (Finset.univ : Finset α).Nonempty := by
        intro ⟨a, _⟩; exact hβ ⟨f a, Finset.mem_univ _⟩
      simp only [maxProb, hβ, hα, ↓reduceDIte, le_refl]
  · by_cases hα : (Finset.univ : Finset α).Nonempty
    · have hβ : (Finset.univ : Finset β).Nonempty := by
        obtain ⟨a, _⟩ := hα; exact ⟨f a, Finset.mem_univ _⟩
      simp only [maxProb, hα, hβ, ↓reduceDIte]
      refine Finset.sup'_le hα _ (fun a _ => ?_)
      have hs : (∑ a' : α, if f a' = f a then p (a', c) else 0) = p (a, c) := by
        refine (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_).trans (by simp)
        intro a' _ hne; simp [hf.ne hne]
      rw [← hs]
      exact Finset.le_sup' (fun y => ∑ a' : α, if f a' = y then p (a', c) else 0) (Finset.mem_univ (f a))
    · by_cases hβ : (Finset.univ : Finset β).Nonempty
      · simp only [maxProb, hα, hβ, ↓reduceDIte]
        obtain ⟨y, hy⟩ := hβ
        have hs : (∑ a' : α, if f a' = y then p (a', c) else 0) = 0 :=
          Finset.sum_eq_zero (fun a' _ => by exfalso; exact hα ⟨a', Finset.mem_univ a'⟩)
        exact le_trans (le_of_eq hs.symm)
          (Finset.le_sup' (fun y => ∑ a' : α, if f a' = y then p (a', c) else 0) hy)
      · simp only [maxProb, hα, hβ, ↓reduceDIte, le_refl]

private lemma avgMinEntropy_push_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (f : α → β) (p : α × γ → ℝ) (hp : IsProb p) :
    avgMinEntropy (fun yc : β × γ => ∑ a : α, if f a = yc.1 then p (a, yc.2) else 0) ≤
      avgMinEntropy p := by
  have hp2 : IsProb (fun yc : β × γ => ∑ a : α, if f a = yc.1 then p (a, yc.2) else 0) := by
    refine ⟨fun yc => Finset.sum_nonneg (fun a _ => by split_ifs; exact hp.1 (a, yc.2); rfl), ?_⟩
    rw [Fintype.sum_prod_type_right]
    calc ∑ c : γ, ∑ y : β, ∑ a : α, (if f a = y then p (a, c) else 0)
        = ∑ c : γ, ∑ a : α, ∑ y : β, (if f a = y then p (a, c) else 0) :=
            Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
      _ = ∑ c : γ, ∑ a : α, p (a, c) := by simp
      _ = 1 := by rw [← Fintype.sum_prod_type_right]; exact hp.2
  have hpred : avgPred p ≤ avgPred (fun yc : β × γ => ∑ a : α, if f a = yc.1 then p (a, yc.2) else 0) := by
    unfold avgPred
    refine Finset.sum_le_sum (fun c _ => ?_)
    by_cases hα : (Finset.univ : Finset α).Nonempty
    · have hβ : (Finset.univ : Finset β).Nonempty := by
        obtain ⟨a, _⟩ := hα; exact ⟨f a, Finset.mem_univ _⟩
      simp only [maxProb, hα, hβ, ↓reduceDIte]
      refine Finset.sup'_le hα _ (fun a _ => ?_)
      have hle : p (a, c) ≤ ∑ a' : α, if f a' = f a then p (a', c) else 0 := by
        calc p (a, c) = (if f a = f a then p (a, c) else 0) := by simp
          _ ≤ ∑ a' : α, if f a' = f a then p (a', c) else 0 :=
              Finset.single_le_sum (f := fun a' => if f a' = f a then p (a', c) else 0)
                (fun a' _ => by split_ifs; exact hp.1 (a', c); rfl) (Finset.mem_univ a)
      exact le_trans hle
        (Finset.le_sup' (fun y => ∑ a' : α, if f a' = y then p (a', c) else 0) (Finset.mem_univ (f a)))
    · simp only [maxProb, hα, ↓reduceDIte]
      by_cases hβ : (Finset.univ : Finset β).Nonempty
      · simp only [hβ, ↓reduceDIte]
        obtain ⟨y, hy⟩ := hβ
        have hs : (∑ a' : α, if f a' = y then p (a', c) else 0) = 0 :=
          Finset.sum_eq_zero (fun a' _ => by exfalso; exact hα ⟨a', Finset.mem_univ a'⟩)
        exact le_trans (le_of_eq hs.symm)
          (Finset.le_sup' (fun y => ∑ a' : α, if f a' = y then p (a', c) else 0) hy)
      · simp only [hβ, ↓reduceDIte, le_refl]
  unfold avgMinEntropy
  linarith [log2_le_log2 (avgPred_pos hp) hpred]

/-- Helper: average-case Lemma 4.1 (used by Lemma 4.4, Theorem 5.2, Theorem 7.4). -/
private lemma avg_fe_from_sketch {M S : Type} [Fintype M] [Fintype S]
    (ms : IntMetric M) {n r ℓ : ℕ} (enc : M → Fin n → Bool) (henc : Function.Injective enc)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ)
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    {m mTilde ε : ℝ} {t : ℕ}
    (hss : IsAvgSecureSketch ms ss rec m mTilde t)
    (hext : IsAvgStrongExtractor ext mTilde ε) :
    IsAvgFuzzyExtractor ms ℓ
      (fun w (ysx : (Fin ℓ → Bool) × (S × (Fin r → Bool))) => ss w ysx.2.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) ysx.2.2 = ysx.1 then 1 else 0)
      (fun w' (sx : S × (Fin r → Bool)) y => ∑ w, rec w' sx.1 w * if ext (enc w) sx.2 = y then 1 else 0)
      m t ε := by
  classical
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w ysx
    refine mul_nonneg (mul_nonneg (hss.1.1 w ysx.2.1)
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))) (by split_ifs <;> norm_num)
  · intro w
    rw [Fintype.sum_prod_type]
    calc ∑ y : Fin ℓ → Bool, ∑ sx : S × (Fin r → Bool),
            ss w sx.1 * (2 : ℝ) ^ (-(r : ℝ)) * (if ext (enc w) sx.2 = y then 1 else 0)
        = ∑ sx : S × (Fin r → Bool), ss w sx.1 * (2 : ℝ) ^ (-(r : ℝ)) *
            ∑ y : Fin ℓ → Bool, (if ext (enc w) sx.2 = y then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun sx _ => (Finset.mul_sum ..).symm)
      _ = ∑ sx : S × (Fin r → Bool), ss w sx.1 * (2 : ℝ) ^ (-(r : ℝ)) := by simp
      _ = (∑ s : S, ss w s) * ((Fintype.card (Fin r → Bool) : ℝ) * (2 : ℝ) ^ (-(r : ℝ))) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
            simp
      _ = 1 := by
            rw [hss.1.2 w, card_fin_bool, Nat.cast_pow, Nat.cast_ofNat,
                ← Real.rpow_natCast (2 : ℝ) r,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
  · intro w' sx y
    exact Finset.sum_nonneg (fun w _ => mul_nonneg (hss.2.1.1 w' sx.1 w) (by split_ifs <;> norm_num))
  · intro w' sx
    rw [Finset.sum_comm]
    calc ∑ w : M, ∑ y : Fin ℓ → Bool, rec w' sx.1 w * (if ext (enc w) sx.2 = y then 1 else 0)
        = ∑ w : M, rec w' sx.1 w * ∑ y : Fin ℓ → Bool, (if ext (enc w) sx.2 = y then 1 else 0) :=
            Finset.sum_congr rfl (fun w _ => (Finset.mul_sum ..).symm)
      _ = ∑ w : M, rec w' sx.1 w := by simp
      _ = 1 := hss.2.1.2 w' sx.1
  · intro w w' y sx hdis hpos
    have hss_pos : 0 < ss w sx.1 := by
      by_contra h
      push Not at h
      have h0 : ss w sx.1 = 0 := le_antisymm h (hss.1.1 w sx.1)
      simp [h0] at hpos
    have hext_eq : ext (enc w) sx.2 = y := by
      by_contra hne
      simp [hne] at hpos
    have hrec1 : rec w' sx.1 w = 1 := hss.2.2.1 w w' sx.1 hdis hss_pos
    have hrec0 : ∀ w₀ : M, w₀ ≠ w → rec w' sx.1 w₀ = 0 := by
      intro w₀ hne
      have hsum := hss.2.1.2 w' sx.1
      have hle : rec w' sx.1 w + rec w' sx.1 w₀ ≤ ∑ u : M, rec w' sx.1 u := by
        calc rec w' sx.1 w + rec w' sx.1 w₀
            = ∑ u ∈ ({w, w₀} : Finset M), rec w' sx.1 u := by
                rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ u : M, rec w' sx.1 u :=
                Finset.sum_le_univ_sum_of_nonneg (fun u => hss.2.1.1 w' sx.1 u)
      linarith [hss.2.1.1 w' sx.1 w₀]
    refine (Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
      (fun w₀ _ hne => by simp [hrec0 w₀ hne])).trans (by simp [hrec1, hext_eq])
  · intro I _ pWI hp hm
    let pWSI : M × (S × I) → ℝ := jointKernel pWI ss
    have hpWSI : IsProb pWSI := isProb_jointKernel hp hss.1
    have hH_WSI : mTilde ≤ avgMinEntropy pWSI := hss.2.2.2 I pWI hp hm
    let pEnc : (Fin n → Bool) × (S × I) → ℝ :=
      fun bsi => ∑ w : M, if enc w = bsi.1 then pWSI (w, bsi.2) else 0
    have hpEnc : IsProb pEnc := by
      refine ⟨fun bsi => Finset.sum_nonneg (fun w _ => by
        split_ifs; exact hpWSI.1 (w, bsi.2); rfl), ?_⟩
      rw [Fintype.sum_prod_type_right]
      calc ∑ si : S × I, ∑ b : Fin n → Bool, ∑ w : M, (if enc w = b then pWSI (w, si) else 0)
          = ∑ si : S × I, ∑ w : M, ∑ b : Fin n → Bool, (if enc w = b then pWSI (w, si) else 0) :=
              Finset.sum_congr rfl (fun si _ => Finset.sum_comm)
        _ = ∑ si : S × I, ∑ w : M, pWSI (w, si) := by simp
        _ = 1 := by rw [← Fintype.sum_prod_type_right]; exact hpWSI.2
    have hH_Enc : mTilde ≤ avgMinEntropy pEnc := by
      rw [avgMinEntropy_push_inj enc henc pWSI hpWSI.1]
      exact hH_WSI
    have hbd := hext (S × I) pEnc hpEnc hH_Enc
    let e : (Fin ℓ → Bool) × (S × (Fin r → Bool)) × I ≃
        (Fin ℓ → Bool) × (Fin r → Bool) × (S × I) :=
      { toFun := fun (y, (s, x), i) => (y, x, (s, i))
        invFun := fun (y, x, (s, i)) => (y, (s, x), i)
        left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl }
    have hsd_eq : statDist
        (fun rpi : (Fin ℓ → Bool) × (S × (Fin r → Bool)) × I =>
          ∑ w, pWI (w, rpi.2.2) *
            (ss w rpi.2.1.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) rpi.2.1.2 = rpi.1 then 1 else 0))
        (fun rpi : (Fin ℓ → Bool) × (S × (Fin r → Bool)) × I =>
          (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ y, pWI (w, rpi.2.2) *
            (ss w rpi.2.1.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) rpi.2.1.2 = y then 1 else 0)) =
        statDist (avgExtOutDist ext pEnc) (avgExtUnifDist r ℓ pEnc) := by
      rw [← statDist_prod_equiv e]
      congr 1
      · funext ⟨y, ⟨s, x⟩, i⟩
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgExtOutDist, pEnc, pWSI, jointKernel]
        have hpush : ∀ b : Fin n → Bool,
            (if ext b x = y then (∑ w : M, if enc w = b then pWI (w, i) * ss w s else 0) else 0) =
            ∑ w : M, if enc w = b then (if ext (enc w) x = y then pWI (w, i) * ss w s else 0) else 0 := by
          intro b
          by_cases h : ext b x = y
          · simp only [h, ↓reduceIte]
            refine Finset.sum_congr rfl (fun w _ => ?_)
            by_cases hb : enc w = b
            · subst hb; simp [h]
            · simp [hb]
          · simp only [h, ↓reduceIte]
            exact (Finset.sum_eq_zero (fun w _ => by
              by_cases hb : enc w = b
              · subst hb; simp [h]
              · simp [hb])).symm
        have hsum : (∑ b : Fin n → Bool, if ext b x = y then
            (∑ w : M, if enc w = b then pWI (w, i) * ss w s else 0) else 0) =
            ∑ w : M, if ext (enc w) x = y then pWI (w, i) * ss w s else 0 := by
          simp_rw [hpush]; rw [Finset.sum_comm]; simp
        rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => by by_cases h : ext (enc w) x = y <;> simp [h] <;> ring)
      · funext ⟨y, ⟨s, x⟩, i⟩
        have hm : margSnd pEnc (s, i) = ∑ w : M, pWI (w, i) * ss w s := by
          dsimp only [margSnd, pEnc, pWSI, jointKernel]; rw [Finset.sum_comm]; simp
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgExtUnifDist]
        rw [hm]
        have hsum : (∑ w : M, ∑ y' : Fin ℓ → Bool,
            pWI (w, i) * (ss w s * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) x = y' then 1 else 0)) =
            (2 : ℝ) ^ (-(r : ℝ)) * ∑ w : M, pWI (w, i) * ss w s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have : ∑ y' : Fin ℓ → Bool,
              pWI (w, i) * (ss w s * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) x = y' then 1 else 0) =
              pWI (w, i) * (ss w s * (2 : ℝ) ^ (-(r : ℝ))) *
                ∑ y' : Fin ℓ → Bool, (if ext (enc w) x = y' then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y' _ => by ring)
          rw [this]; simp; ring
        rw [hsum]
        have hpow : (2 : ℝ) ^ (-((ℓ + r) : ℝ)) = (2 : ℝ) ^ (-(ℓ : ℝ)) * (2 : ℝ) ^ (-(r : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [hpow]; ring
    rw [hsd_eq]
    exact hbd

private lemma avg_fe_from_universal {M S X : Type} [Fintype M] [Fintype S] [Fintype X]
    [DecidableEq M] (ms : IntMetric M) {ℓ : ℕ}
    (ss : M → S → ℝ) (rec : M → S → M → ℝ) (H : X → M → Fin ℓ → Bool)
    {m mTilde ε : ℝ} {t : ℕ}
    (hss : IsAvgSecureSketch ms ss rec m mTilde t)
    (hH : IsUniversalHash H) (hε : 0 < ε)
    (hℓ : (ℓ : ℝ) ≤ mTilde - 2 * log2 (1 / ε) + 2) :
    IsAvgFuzzyExtractor ms ℓ
      (fun w (ysx : (Fin ℓ → Bool) × (S × X)) => ss w ysx.2.1 * (Fintype.card X : ℝ)⁻¹ * if H ysx.2.2 w = ysx.1 then 1 else 0)
      (fun w' (sx : S × X) y => ∑ w, rec w' sx.1 w * if H sx.2 w = y then 1 else 0)
      m t ε := by
  have : Nonempty X := hH.1
  have hXc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w ysx
    exact mul_nonneg (mul_nonneg (hss.1.1 w ysx.2.1) (inv_nonneg.mpr (le_of_lt hXc)))
      (by split_ifs <;> norm_num)
  · intro w
    rw [Fintype.sum_prod_type]
    calc ∑ y : Fin ℓ → Bool, ∑ sx : S × X,
            ss w sx.1 * (Fintype.card X : ℝ)⁻¹ * (if H sx.2 w = y then 1 else 0)
        = ∑ sx : S × X, ss w sx.1 * (Fintype.card X : ℝ)⁻¹ *
            ∑ y : Fin ℓ → Bool, (if H sx.2 w = y then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun sx _ => (Finset.mul_sum ..).symm)
      _ = ∑ sx : S × X, ss w sx.1 * (Fintype.card X : ℝ)⁻¹ := by simp
      _ = (∑ s : S, ss w s) * ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
            simp
      _ = 1 := by rw [hss.1.2 w, mul_inv_cancel₀ (ne_of_gt hXc), mul_one]
  · intro w' sx y
    exact Finset.sum_nonneg (fun w _ => mul_nonneg (hss.2.1.1 w' sx.1 w) (by split_ifs <;> norm_num))
  · intro w' sx
    rw [Finset.sum_comm]
    calc ∑ w : M, ∑ y : Fin ℓ → Bool, rec w' sx.1 w * (if H sx.2 w = y then 1 else 0)
        = ∑ w : M, rec w' sx.1 w * ∑ y : Fin ℓ → Bool, (if H sx.2 w = y then 1 else 0) :=
            Finset.sum_congr rfl (fun w _ => (Finset.mul_sum ..).symm)
      _ = ∑ w : M, rec w' sx.1 w := by simp
      _ = 1 := hss.2.1.2 w' sx.1
  · intro w w' y sx hdis hpos
    have hss_pos : 0 < ss w sx.1 := by
      by_contra h; push Not at h
      have h0 : ss w sx.1 = 0 := le_antisymm h (hss.1.1 w sx.1)
      simp [h0] at hpos
    have hHeq : H sx.2 w = y := by
      by_contra hne; simp [hne] at hpos
    have hrec1 : rec w' sx.1 w = 1 := hss.2.2.1 w w' sx.1 hdis hss_pos
    have hrec0 : ∀ w₀ : M, w₀ ≠ w → rec w' sx.1 w₀ = 0 := by
      intro w₀ hne
      have hsum := hss.2.1.2 w' sx.1
      have hle : rec w' sx.1 w + rec w' sx.1 w₀ ≤ ∑ u : M, rec w' sx.1 u := by
        calc rec w' sx.1 w + rec w' sx.1 w₀
            = ∑ u ∈ ({w, w₀} : Finset M), rec w' sx.1 u := by rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ u : M, rec w' sx.1 u := Finset.sum_le_univ_sum_of_nonneg (fun u => hss.2.1.1 w' sx.1 u)
      linarith [hss.2.1.1 w' sx.1 w₀]
    refine (Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
      (fun w₀ _ hne => by simp [hrec0 w₀ hne])).trans (by simp [hrec1, hHeq])
  · intro I _ pWI hp hm
    let pWSI : M × (S × I) → ℝ := jointKernel pWI ss
    have hpWSI : IsProb pWSI := isProb_jointKernel hp hss.1
    have hpred : avgPred pWSI ≤ (2 : ℝ) ^ (-mTilde) :=
      (avgMinEntropy_ge_iff hpWSI).mp (hss.2.2.2 I pWI hp hm)
    have hbd := gen_lhl_core H hH pWSI hpWSI
    rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) ℓ] at hbd
    have hsd_le : statDist (avgHashOutDist H pWSI) (avgHashUnifDist pWSI) ≤ ε :=
      calc statDist (avgHashOutDist H pWSI) (avgHashUnifDist pWSI)
          ≤ (1 / 2 : ℝ) * Real.sqrt (avgPred pWSI * (2 : ℝ) ^ (ℓ : ℝ)) := hbd
        _ ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-mTilde) * (2 : ℝ) ^ (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_right hpred (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))))
              (by norm_num)
        _ ≤ ε := lhl_param_bound hε hℓ
    let e : (Fin ℓ → Bool) × (S × X) × I ≃ (Fin ℓ → Bool) × X × (S × I) :=
      { toFun := fun (y, (s, x), i) => (y, x, (s, i))
        invFun := fun (y, x, (s, i)) => (y, (s, x), i)
        left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl }
    have hsd_eq : statDist
        (fun rpi : (Fin ℓ → Bool) × (S × X) × I =>
          ∑ w, pWI (w, rpi.2.2) *
            (ss w rpi.2.1.1 * (Fintype.card X : ℝ)⁻¹ * if H rpi.2.1.2 w = rpi.1 then 1 else 0))
        (fun rpi : (Fin ℓ → Bool) × (S × X) × I =>
          (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ y, pWI (w, rpi.2.2) *
            (ss w rpi.2.1.1 * (Fintype.card X : ℝ)⁻¹ * if H rpi.2.1.2 w = y then 1 else 0)) =
        statDist (avgHashOutDist H pWSI) (avgHashUnifDist pWSI) := by
      rw [← statDist_prod_equiv e]
      congr 1
      · funext ⟨y, ⟨s, x⟩, i⟩
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgHashOutDist, pWSI, jointKernel]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => by by_cases h : H x w = y <;> simp [h] <;> ring)
      · funext ⟨y, ⟨s, x⟩, i⟩
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgHashUnifDist, margSnd, pWSI, jointKernel]
        have hsum : (∑ w : M, ∑ y' : Fin ℓ → Bool,
            pWI (w, i) * (ss w s * (Fintype.card X : ℝ)⁻¹ * if H x w = y' then 1 else 0)) =
            (Fintype.card X : ℝ)⁻¹ * ∑ w : M, pWI (w, i) * ss w s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have : ∑ y' : Fin ℓ → Bool,
              pWI (w, i) * (ss w s * (Fintype.card X : ℝ)⁻¹ * if H x w = y' then 1 else 0) =
              pWI (w, i) * (ss w s * (Fintype.card X : ℝ)⁻¹) *
                ∑ y' : Fin ℓ → Bool, (if H x w = y' then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y' _ => by ring)
          rw [this]; simp; ring
        rw [hsum, card_fin_bool, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    rw [hsd_eq]
    exact hsd_le

/-! ### Formalised Claims and Complete Proofs (Sections 2-4: claims 1-12) -/

/-- Lemma 2.1 (lem:hill): Universal Hash Functions and Leftover-Hash Lemma. -/
def claim_1 : Prop :=
  ∀ (n ℓ : ℕ) (X : Type) [Fintype X] (H : X → (Fin n → Bool) → (Fin ℓ → Bool)),
    IsUniversalHash H →
    (∀ pW : (Fin n → Bool) → ℝ, IsProb pW →
      statDist (hashOutDist H pW) (hashUnifDist (Fin ℓ → Bool) X) ≤
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-minEntropy pW) * (2 : ℝ) ^ (ℓ : ℝ))) ∧
    (∀ m ε : ℝ, 0 < ε → (ℓ : ℝ) ≤ m - 2 * log2 (1 / ε) + 2 →
      ∀ pW : (Fin n → Bool) → ℝ, IsProb pW → m ≤ minEntropy pW →
        statDist (hashOutDist H pW) (hashUnifDist (Fin ℓ → Bool) X) ≤ ε)

theorem prove_claim_1 : claim_1 := by
  intro n ℓ X _ H hH
  constructor
  · intro pW hp
    have hbd := lhl_core H hH pW hp
    have hpow : (2 : ℝ) ^ (-minEntropy pW) = maxProb pW := by
      unfold minEntropy; rw [neg_neg, two_rpow_log2 (maxProb_pos hp)]
    rw [hpow]
    simpa [card_fin_bool] using hbd
  · intro m ε hε hℓ pW hp hm
    have hbd := lhl_core H hH pW hp
    have hmp : maxProb pW ≤ (2 : ℝ) ^ (-m) := (minEntropy_ge_iff hp).mp hm
    calc statDist (hashOutDist H pW) (hashUnifDist (Fin ℓ → Bool) X)
        ≤ (1 / 2 : ℝ) * Real.sqrt (maxProb pW * (Fintype.card (Fin ℓ → Bool) : ℝ)) := hbd
      _ = (1 / 2 : ℝ) * Real.sqrt (maxProb pW * (2 : ℝ) ^ (ℓ : ℝ)) := by
            rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      _ ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_right hmp (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))))
              (by norm_num)
      _ ≤ ε := lhl_param_bound hε hℓ

/-- Lemma 2.2 (lem:hinf): Properties of Average Min-Entropy (parts (a) and (b)). -/
def claim_2 : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C],
    (∀ (pAB : A × B → ℝ) (δ : ℝ), IsProb pAB → 0 < δ →
      ∑ b : B, (if 0 < margSnd pAB b ∧
          avgMinEntropy pAB - log2 (1 / δ) ≤ minEntropy (condDist pAB b)
        then margSnd pAB b else 0) ≥ 1 - δ) ∧
    (∀ (pABC : (A × B) × C → ℝ) (lam : ℝ), IsProb pABC →
      (Fintype.card B : ℝ) ≤ (2 : ℝ) ^ lam →
      avgMinEntropy (fun (x : A × (B × C)) => pABC ((x.1, x.2.1), x.2.2)) ≥ avgMinEntropy pABC - lam ∧
      avgMinEntropy pABC - lam ≥ avgMinEntropy (fun (x : A × C) => ∑ b : B, pABC ((x.1, b), x.2)) - lam ∧
      (∀ (pAB : A × B → ℝ), IsProb pAB →
        avgMinEntropy pAB ≥ minEntropy pAB - lam ∧
        minEntropy pAB - lam ≥ minEntropy (margFst pAB) - lam))

theorem prove_claim_2 : claim_2 := by
  intro A B C _ _ _
  constructor
  · intro pAB δ hp hδ
    let good : B → Prop := fun b =>
      0 < margSnd pAB b ∧ avgMinEntropy pAB - log2 (1 / δ) ≤ minEntropy (condDist pAB b)
    let bad : B → Prop := fun b =>
      0 < margSnd pAB b ∧ minEntropy (condDist pAB b) < avgMinEntropy pAB - log2 (1 / δ)
    have hsplit : ∑ b : B, (if good b then margSnd pAB b else 0) +
        ∑ b : B, (if bad b then margSnd pAB b else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ b : B, ((if good b then margSnd pAB b else 0) + (if bad b then margSnd pAB b else 0))
          = ∑ b : B, margSnd pAB b := by
              refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases hb : 0 < margSnd pAB b
              · by_cases hle : avgMinEntropy pAB - log2 (1 / δ) ≤ minEntropy (condDist pAB b)
                · have hg : good b := ⟨hb, hle⟩
                  have hnb : ¬ bad b := fun h => not_lt.mpr hle h.2
                  simp only [hg, hnb, ↓reduceIte, add_zero]
                · have hng : ¬ good b := fun h => hle h.2
                  have hbd : bad b := ⟨hb, lt_of_not_ge hle⟩
                  simp only [hng, hbd, ↓reduceIte, zero_add]
              · have h0 : margSnd pAB b = 0 :=
                  le_antisymm (not_lt.mp hb) (Finset.sum_nonneg (fun a _ => hp.1 (a, b)))
                simp [good, bad, hb, h0]
        _ = 1 := (isProb_margSnd hp).2
    have hbad_le : ∑ b : B, (if bad b then margSnd pAB b else 0) ≤ δ := by
      have hpos : 0 < avgPred pAB := avgPred_pos hp
      have hthresh : ∀ b : B, bad b → avgPred pAB / δ < maxProb (condDist pAB b) := by
        intro b ⟨hb, hlt⟩
        have h1 : (2 : ℝ) ^ (-(avgMinEntropy pAB - log2 (1 / δ))) < maxProb (condDist pAB b) := by
          have hlog : -(avgMinEntropy pAB - log2 (1 / δ)) < log2 (maxProb (condDist pAB b)) := by
            unfold minEntropy at hlt; linarith
          calc (2 : ℝ) ^ (-(avgMinEntropy pAB - log2 (1 / δ)))
              < (2 : ℝ) ^ log2 (maxProb (condDist pAB b)) :=
                  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
            _ = maxProb (condDist pAB b) := two_rpow_log2 (maxProb_pos (isProb_condDist hp.1 hb))
        have heq : (2 : ℝ) ^ (-(avgMinEntropy pAB - log2 (1 / δ))) = avgPred pAB / δ := by
          unfold avgMinEntropy
          rw [show -(-log2 (avgPred pAB) - log2 (1 / δ)) = log2 (avgPred pAB) + log2 (1 / δ) by ring]
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_rpow_log2 hpos,
              two_rpow_log2 (by positivity)]
          ring
        linarith
      have hmarkov : (avgPred pAB / δ) * ∑ b : B, (if bad b then margSnd pAB b else 0) ≤ avgPred pAB := by
        rw [Finset.mul_sum]
        conv_rhs => rw [avgPred_eq_sum_cond pAB hp.1]
        refine Finset.sum_le_sum (fun b _ => ?_)
        by_cases hbd : bad b
        · simp only [hbd, ↓reduceIte]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hthresh b hbd)) (le_of_lt hbd.1)
        · simp only [hbd, ↓reduceIte, mul_zero]
          exact mul_nonneg (Finset.sum_nonneg (fun a _ => hp.1 (a, b)))
            (maxProb_nonneg (fun a => div_nonneg (hp.1 (a, b))
              (Finset.sum_nonneg (fun a' _ => hp.1 (a', b)))))
      have hmul := mul_le_mul_of_nonneg_left hmarkov (le_of_lt (div_pos hδ hpos))
      have hl : (δ / avgPred pAB) * ((avgPred pAB / δ) * ∑ b : B, if bad b then margSnd pAB b else 0) =
          ∑ b : B, if bad b then margSnd pAB b else 0 := by
        field_simp [ne_of_gt hpos, ne_of_gt hδ]
      have hr : (δ / avgPred pAB) * avgPred pAB = δ := by field_simp [ne_of_gt hpos]
      linarith
    linarith
  · intro pABC lam hp hcard
    obtain ⟨h1, h2⟩ := avgMinEntropy_chain_rule pABC hp hcard
    refine ⟨h1, h2, fun pAB hpAB => ?_⟩
    have hpU : IsProb (fun x : (A × B) × Unit => pAB x.1) := by
      refine ⟨fun x => hpAB.1 x.1, ?_⟩
      rw [Fintype.sum_prod_type]; simp [hpAB.2]
    obtain ⟨hu1, hu2⟩ := avgMinEntropy_chain_rule (fun x : (A × B) × Unit => pAB x.1) hpU hcard
    have heq1 : avgMinEntropy (fun (x : A × (B × Unit)) => pAB (x.1, x.2.1)) = avgMinEntropy pAB := by
      unfold avgMinEntropy avgPred
      congr 2
      let e : B × Unit ≃ B := Equiv.prodPUnit B
      exact Fintype.sum_equiv e (fun bc => maxProb (fun a => pAB (a, bc.1)))
        (fun b => maxProb (fun a => pAB (a, b))) (fun _ => rfl)
    have heq2 : avgMinEntropy (fun x : (A × B) × Unit => pAB x.1) = minEntropy pAB :=
      avgMinEntropy_unit_eq_minEntropy pAB
    have heq3 : avgMinEntropy (fun x : A × Unit => ∑ b : B, pAB (x.1, b)) = minEntropy (margFst pAB) :=
      avgMinEntropy_unit_eq_minEntropy (margFst pAB)
    exact ⟨by linarith, by linarith⟩

/-- Lemma 2.3 (lem:lu): Worst-case to average-case strong extractor. -/
def claim_3 : Prop :=
  ∀ (n r ℓ : ℕ) (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool)) (m ε δ : ℝ),
    0 < δ → 0 ≤ ε → IsStrongExtractor ext (m - log2 (1 / δ)) ε →
    IsAvgStrongExtractor ext m (ε + δ)

theorem prove_claim_3 : claim_3 := by
  intro n r ℓ ext m ε δ hδ hε_nn hExt I _ pWI hp hm
  rw [statDist_avgExt_eq_sum ext pWI hp.1]
  have hgood := (prove_claim_2 (Fin n → Bool) I Unit).1 pWI δ hp hδ
  have hbad_le : ∑ i : I,
      (if ¬ (0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i))
        then margSnd pWI i else 0) ≤ δ := by
    have hsum := Finset.sum_add_distrib (s := (Finset.univ : Finset I))
      (f := fun i => if 0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i)
        then margSnd pWI i else 0)
      (g := fun i => if ¬ (0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i))
        then margSnd pWI i else 0)
    have htot : ∑ i : I, margSnd pWI i = 1 := (isProb_margSnd hp).2
    have h1 : ∀ i : I,
        (if 0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i)
          then margSnd pWI i else 0) +
        (if ¬ (0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i))
          then margSnd pWI i else 0) = margSnd pWI i := by
      intro i; split_ifs <;> ring
    simp_rw [h1] at hsum
    linarith
  have hstep : ∀ i : I,
      margSnd pWI i * statDist (extOutDist ext (condDist pWI i)) (extUnifDist r ℓ) ≤
        margSnd pWI i * ε +
          (if ¬ (0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i))
            then margSnd pWI i else 0) := by
    intro i
    by_cases hgd : 0 < margSnd pWI i ∧ avgMinEntropy pWI - log2 (1 / δ) ≤ minEntropy (condDist pWI i)
    · simp only [hgd, and_self, not_true_eq_false, ↓reduceIte, add_zero]
      have hb : statDist (extOutDist ext (condDist pWI i)) (extUnifDist r ℓ) ≤ ε :=
        hExt (condDist pWI i) (isProb_condDist hp.1 hgd.1) (by linarith [hgd.2, hm])
      exact mul_le_mul_of_nonneg_left hb (le_of_lt hgd.1)
    · simp only [hgd, not_false_eq_true, ↓reduceIte]
      by_cases hi : margSnd pWI i = 0
      · simp [hi]
      · have hpos : 0 < margSnd pWI i :=
          lt_of_le_of_ne ((isProb_margSnd hp).1 i) (Ne.symm hi)
        have hsd1 : statDist (extOutDist ext (condDist pWI i)) (extUnifDist r ℓ) ≤ 1 :=
          statDist_le_one (isProb_extOutDist ext (isProb_condDist hp.1 hpos)) (isProb_extUnifDist r ℓ)
        have hmul1 : margSnd pWI i * statDist (extOutDist ext (condDist pWI i)) (extUnifDist r ℓ) ≤
            margSnd pWI i * 1 := mul_le_mul_of_nonneg_left hsd1 (le_of_lt hpos)
        have hmulε : 0 ≤ margSnd pWI i * ε := mul_nonneg (le_of_lt hpos) hε_nn
        linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (isProb_margSnd hp).2, one_mul] at hsum
  linarith

/-- Lemma 2.4 (lem:2wise): Generalized Leftover Hash Lemma. -/
def claim_4 : Prop :=
  ∀ (n ℓ : ℕ) (X : Type) [Fintype X] (H : X → (Fin n → Bool) → (Fin ℓ → Bool)),
    IsUniversalHash H →
    (∀ (I : Type) [Fintype I] (pWI : (Fin n → Bool) × I → ℝ), IsProb pWI →
      statDist (avgHashOutDist H pWI) (avgHashUnifDist pWI) ≤
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-avgMinEntropy pWI) * (2 : ℝ) ^ (ℓ : ℝ))) ∧
    (∀ m ε : ℝ, 0 < ε → (ℓ : ℝ) ≤ m - 2 * log2 (1 / ε) + 2 →
      ∀ (I : Type) [Fintype I] (pWI : (Fin n → Bool) × I → ℝ), IsProb pWI → m ≤ avgMinEntropy pWI →
        statDist (avgHashOutDist H pWI) (avgHashUnifDist pWI) ≤ ε)

theorem prove_claim_4 : claim_4 := by
  intro n ℓ X _ H hH
  constructor
  · intro I _ pWI hp
    have hbd := gen_lhl_core H hH pWI hp
    have hpow : (2 : ℝ) ^ (-avgMinEntropy pWI) = avgPred pWI := by
      unfold avgMinEntropy; rw [neg_neg, two_rpow_log2 (avgPred_pos hp)]
    rw [hpow]
    simpa [card_fin_bool] using hbd
  · intro m ε hε hℓ I _ pWI hp hm
    have hbd := gen_lhl_core H hH pWI hp
    have hmp : avgPred pWI ≤ (2 : ℝ) ^ (-m) := (avgMinEntropy_ge_iff hp).mp hm
    calc statDist (avgHashOutDist H pWI) (avgHashUnifDist pWI)
        ≤ (1 / 2 : ℝ) * Real.sqrt (avgPred pWI * (Fintype.card (Fin ℓ → Bool) : ℝ)) := hbd
      _ = (1 / 2 : ℝ) * Real.sqrt (avgPred pWI * (2 : ℝ) ^ (ℓ : ℝ)) := by
            rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      _ ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_right hmp (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))))
              (by norm_num)
      _ ≤ ε := lhl_param_bound hε hℓ

/-- Lemma 3.1 (lem:ent-loss): Secure sketch entropy loss bounded by log₂ of output range size. -/
def claim_5 : Prop :=
  ∀ (M S : Type) [Fintype M] [Fintype S] (ms : IntMetric M)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ) (t : ℕ) (lam : ℝ),
    IsKernel ss → IsKernel2 rec →
    (∀ w w' s, ms.dis w w' ≤ t → 0 < ss w s → rec w' s w = 1) →
    ((Finset.univ.filter (fun s : S => ∃ w : M, 0 < ss w s)).card : ℝ) ≤ (2 : ℝ) ^ lam →
    ∀ m : ℝ, IsAvgSecureSketch ms ss rec m (m - lam) t

theorem prove_claim_5 : claim_5 := by
  intro M S _ _ ms ss rec t lam hss hrec hcorr hrange m
  refine ⟨hss, hrec, hcorr, ?_⟩
  intro I _ pWI hp hm
  let pWSI : (M × S) × I → ℝ := fun wsi => pWI (wsi.1.1, wsi.2) * ss wsi.1.1 wsi.1.2
  have hpWSI : IsProb pWSI := by
    let e : (M × S) × I ≃ M × (S × I) := Equiv.prodAssoc M S I
    refine ⟨fun x => mul_nonneg (hp.1 (x.1.1, x.2)) (hss.1 x.1.1 x.1.2), ?_⟩
    exact (Fintype.sum_equiv e.symm (jointKernel pWI ss) pWSI (fun _ => rfl)).symm.trans
      (isProb_jointKernel hp hss).2
  have hsub : (Finset.univ.filter (fun s : S => ∃ w i, 0 < pWSI ((w, s), i))).card ≤
      (Finset.univ.filter (fun s : S => ∃ w : M, 0 < ss w s)).card := by
    refine Finset.card_le_card (fun s hs => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨w, i, hpos⟩ := hs
    refine ⟨w, ?_⟩
    by_contra h
    push Not at h
    have h0 : ss w s = 0 := le_antisymm h (hss.1 w s)
    simp [pWSI, h0] at hpos
  have hrange' : ((Finset.univ.filter (fun s : S => ∃ w i, 0 < pWSI ((w, s), i))).card : ℝ) ≤
      (2 : ℝ) ^ lam := le_trans (Nat.cast_le.mpr hsub) hrange
  have hch := avgMinEntropy_of_card_range pWSI hpWSI hrange'
  have hge : avgMinEntropy pWSI ≥ avgMinEntropy pWI := by
    have hsum_eq : (fun (x : M × I) => ∑ b : S, pWSI ((x.1, b), x.2)) = pWI := by
      ext ⟨w, i⟩
      dsimp only [pWSI]
      rw [← Finset.mul_sum, hss.2 w, mul_one]
    have hmono := (avgMinEntropy_chain_rule pWSI hpWSI (show (Fintype.card S : ℝ) ≤
      (2 : ℝ) ^ (log2 (max 1 (Fintype.card S : ℝ))) by
        rw [two_rpow_log2 (lt_of_lt_of_le (by norm_num) (le_max_left _ _))]
        exact le_max_right _ _)).2
    rw [hsum_eq] at hmono
    linarith
  have heq : (fun (x : M × (S × I)) => pWSI ((x.1, x.2.1), x.2.2)) = jointKernel pWI ss := rfl
  rw [heq] at hch
  linarith

/-- Lemma 4.1 (lem:ff): Fuzzy Extractors from Secure Sketches using average-case extractors. -/
def claim_6 : Prop :=
  ∀ (M S : Type) [Fintype M] [Fintype S] (ms : IntMetric M)
    (n r ℓ : ℕ) (enc : M → Fin n → Bool) (_ : Function.Injective enc)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ)
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    (m mTilde ε : ℝ) (t : ℕ),
    IsSecureSketch ms ss rec m mTilde t →
    IsAvgStrongExtractor ext mTilde ε →
    IsFuzzyExtractor ms ℓ
      (fun w (ysx : (Fin ℓ → Bool) × (S × (Fin r → Bool))) => ss w ysx.2.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) ysx.2.2 = ysx.1 then 1 else 0)
      (fun w' (sx : S × (Fin r → Bool)) y => ∑ w, rec w' sx.1 w * if ext (enc w) sx.2 = y then 1 else 0)
      m t ε

theorem prove_claim_6 : claim_6 := by
  intro M S _ _ ms n r ℓ enc henc ss rec ext m mTilde ε t hss hext
  classical
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w ysx
    exact mul_nonneg (mul_nonneg (hss.1.1 w ysx.2.1)
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))) (by split_ifs <;> norm_num)
  · intro w
    rw [Fintype.sum_prod_type]
    calc ∑ y : Fin ℓ → Bool, ∑ sx : S × (Fin r → Bool),
            ss w sx.1 * (2 : ℝ) ^ (-(r : ℝ)) * (if ext (enc w) sx.2 = y then 1 else 0)
        = ∑ sx : S × (Fin r → Bool), ss w sx.1 * (2 : ℝ) ^ (-(r : ℝ)) *
            ∑ y : Fin ℓ → Bool, (if ext (enc w) sx.2 = y then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun sx _ => (Finset.mul_sum ..).symm)
      _ = ∑ sx : S × (Fin r → Bool), ss w sx.1 * (2 : ℝ) ^ (-(r : ℝ)) := by simp
      _ = (∑ s : S, ss w s) * ((Fintype.card (Fin r → Bool) : ℝ) * (2 : ℝ) ^ (-(r : ℝ))) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
            simp
      _ = 1 := by
            rw [hss.1.2 w, card_fin_bool, Nat.cast_pow, Nat.cast_ofNat,
                ← Real.rpow_natCast (2 : ℝ) r,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
  · intro w' sx y
    exact Finset.sum_nonneg (fun w _ => mul_nonneg (hss.2.1.1 w' sx.1 w) (by split_ifs <;> norm_num))
  · intro w' sx
    rw [Finset.sum_comm]
    calc ∑ w : M, ∑ y : Fin ℓ → Bool, rec w' sx.1 w * (if ext (enc w) sx.2 = y then 1 else 0)
        = ∑ w : M, rec w' sx.1 w * ∑ y : Fin ℓ → Bool, (if ext (enc w) sx.2 = y then 1 else 0) :=
            Finset.sum_congr rfl (fun w _ => (Finset.mul_sum ..).symm)
      _ = ∑ w : M, rec w' sx.1 w := by simp
      _ = 1 := hss.2.1.2 w' sx.1
  · intro w w' y sx hdis hpos
    have hss_pos : 0 < ss w sx.1 := by
      by_contra h; push Not at h
      have h0 : ss w sx.1 = 0 := le_antisymm h (hss.1.1 w sx.1)
      simp [h0] at hpos
    have hext_eq : ext (enc w) sx.2 = y := by
      by_contra hne; simp [hne] at hpos
    have hrec1 : rec w' sx.1 w = 1 := hss.2.2.1 w w' sx.1 hdis hss_pos
    have hrec0 : ∀ w₀ : M, w₀ ≠ w → rec w' sx.1 w₀ = 0 := by
      intro w₀ hne
      have hsum := hss.2.1.2 w' sx.1
      have hle : rec w' sx.1 w + rec w' sx.1 w₀ ≤ ∑ u : M, rec w' sx.1 u := by
        calc rec w' sx.1 w + rec w' sx.1 w₀
            = ∑ u ∈ ({w, w₀} : Finset M), rec w' sx.1 u := by rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ u : M, rec w' sx.1 u := Finset.sum_le_univ_sum_of_nonneg (fun u => hss.2.1.1 w' sx.1 u)
      linarith [hss.2.1.1 w' sx.1 w₀]
    refine (Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
      (fun w₀ _ hne => by simp [hrec0 w₀ hne])).trans (by simp [hrec1, hext_eq])
  · intro pW hp hm
    let pWS : M × S → ℝ := jointKernelNoAux pW ss
    have hpWS : IsProb pWS := isProb_jointKernelNoAux hp hss.1
    have hH_WS : mTilde ≤ avgMinEntropy pWS := hss.2.2.2 pW hp hm
    let pEnc : (Fin n → Bool) × S → ℝ :=
      fun bs => ∑ w : M, if enc w = bs.1 then pWS (w, bs.2) else 0
    have hpEnc : IsProb pEnc := by
      refine ⟨fun bs => Finset.sum_nonneg (fun w _ => by
        split_ifs; exact hpWS.1 (w, bs.2); rfl), ?_⟩
      rw [Fintype.sum_prod_type_right]
      calc ∑ s : S, ∑ b : Fin n → Bool, ∑ w : M, (if enc w = b then pWS (w, s) else 0)
          = ∑ s : S, ∑ w : M, ∑ b : Fin n → Bool, (if enc w = b then pWS (w, s) else 0) :=
              Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
        _ = ∑ s : S, ∑ w : M, pWS (w, s) := by simp
        _ = 1 := by rw [← Fintype.sum_prod_type_right]; exact hpWS.2
    have hH_Enc : mTilde ≤ avgMinEntropy pEnc := by
      rw [avgMinEntropy_push_inj enc henc pWS hpWS.1]
      exact hH_WS
    have hbd := hext S pEnc hpEnc hH_Enc
    let e : (Fin ℓ → Bool) × (S × (Fin r → Bool)) ≃ (Fin ℓ → Bool) × (Fin r → Bool) × S :=
      { toFun := fun (y, (s, x)) => (y, x, s)
        invFun := fun (y, x, s) => (y, (s, x))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hsd_eq : statDist
        (fun rp : (Fin ℓ → Bool) × (S × (Fin r → Bool)) =>
          ∑ w, pW w * (ss w rp.2.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) rp.2.2 = rp.1 then 1 else 0))
        (fun rp : (Fin ℓ → Bool) × (S × (Fin r → Bool)) =>
          (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ y, pW w *
            (ss w rp.2.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) rp.2.2 = y then 1 else 0)) =
        statDist (avgExtOutDist ext pEnc) (avgExtUnifDist r ℓ pEnc) := by
      rw [← statDist_prod_equiv e]
      congr 1
      · funext ⟨y, ⟨s, x⟩⟩
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgExtOutDist, pEnc, pWS, jointKernelNoAux]
        have hpush : ∀ b : Fin n → Bool,
            (if ext b x = y then (∑ w : M, if enc w = b then pW w * ss w s else 0) else 0) =
            ∑ w : M, if enc w = b then (if ext (enc w) x = y then pW w * ss w s else 0) else 0 := by
          intro b
          by_cases h : ext b x = y
          · simp only [h, ↓reduceIte]
            refine Finset.sum_congr rfl (fun w _ => ?_)
            by_cases hb : enc w = b
            · subst hb; simp [h]
            · simp [hb]
          · simp only [h, ↓reduceIte]
            exact (Finset.sum_eq_zero (fun w _ => by
              by_cases hb : enc w = b
              · subst hb; simp [h]
              · simp [hb])).symm
        have hsum : (∑ b : Fin n → Bool, if ext b x = y then
            (∑ w : M, if enc w = b then pW w * ss w s else 0) else 0) =
            ∑ w : M, if ext (enc w) x = y then pW w * ss w s else 0 := by
          simp_rw [hpush]; rw [Finset.sum_comm]; simp
        rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => by by_cases h : ext (enc w) x = y <;> simp [h] <;> ring)
      · funext ⟨y, ⟨s, x⟩⟩
        have hm : margSnd pEnc s = ∑ w : M, pW w * ss w s := by
          dsimp only [margSnd, pEnc, pWS, jointKernelNoAux]; rw [Finset.sum_comm]; simp
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgExtUnifDist]
        rw [hm]
        have hsum : (∑ w : M, ∑ y' : Fin ℓ → Bool,
            pW w * (ss w s * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) x = y' then 1 else 0)) =
            (2 : ℝ) ^ (-(r : ℝ)) * ∑ w : M, pW w * ss w s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have : ∑ y' : Fin ℓ → Bool,
              pW w * (ss w s * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) x = y' then 1 else 0) =
              pW w * (ss w s * (2 : ℝ) ^ (-(r : ℝ))) *
                ∑ y' : Fin ℓ → Bool, (if ext (enc w) x = y' then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y' _ => by ring)
          rw [this]; simp; ring
        rw [hsum]
        have hpow : (2 : ℝ) ^ (-((ℓ + r) : ℝ)) = (2 : ℝ) ^ (-(ℓ : ℝ)) * (2 : ℝ) ^ (-(r : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [hpow]; ring
    rw [hsd_eq]
    exact hbd

/-- Corollary 4.2 (cor:ff-worst-case-ext): Fuzzy extractors from worst-case strong extractors. -/
def claim_7 : Prop :=
  ∀ (M S : Type) [Fintype M] [Fintype S] (ms : IntMetric M)
    (n r ℓ : ℕ) (enc : M → Fin n → Bool) (_ : Function.Injective enc)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ)
    (ext : (Fin n → Bool) → (Fin r → Bool) → (Fin ℓ → Bool))
    (m mTilde ε δ : ℝ) (t : ℕ),
    0 < δ → 0 ≤ ε →
    IsSecureSketch ms ss rec m mTilde t →
    IsStrongExtractor ext (mTilde - log2 (1 / δ)) ε →
    IsFuzzyExtractor ms ℓ
      (fun w (ysx : (Fin ℓ → Bool) × (S × (Fin r → Bool))) => ss w ysx.2.1 * (2 : ℝ) ^ (-(r : ℝ)) * if ext (enc w) ysx.2.2 = ysx.1 then 1 else 0)
      (fun w' (sx : S × (Fin r → Bool)) y => ∑ w, rec w' sx.1 w * if ext (enc w) sx.2 = y then 1 else 0)
      m t (ε + δ)

theorem prove_claim_7 : claim_7 := by
  intro M S _ _ ms n r ℓ enc henc ss rec ext m mTilde ε δ t hδ hε_nn hss hext
  exact prove_claim_6 M S ms n r ℓ enc henc ss rec ext m mTilde (ε + δ) t hss
    (prove_claim_3 n r ℓ ext mTilde ε δ hδ hε_nn hext)

/-- Lemma 4.3 (lem:ff-2wise): Fuzzy extractors from secure sketches and universal hashing. -/
def claim_8 : Prop :=
  ∀ (M S X : Type) [Fintype M] [Fintype S] [Fintype X] [DecidableEq M] (ms : IntMetric M)
    (ℓ : ℕ) (ss : M → S → ℝ) (rec : M → S → M → ℝ)
    (H : X → M → Fin ℓ → Bool) (m mTilde ε : ℝ) (t : ℕ),
    IsSecureSketch ms ss rec m mTilde t →
    IsUniversalHash H → 0 < ε → (ℓ : ℝ) ≤ mTilde - 2 * log2 (1 / ε) + 2 →
    IsFuzzyExtractor ms ℓ
      (fun w (ysx : (Fin ℓ → Bool) × (S × X)) => ss w ysx.2.1 * (Fintype.card X : ℝ)⁻¹ * if H ysx.2.2 w = ysx.1 then 1 else 0)
      (fun w' (sx : S × X) y => ∑ w, rec w' sx.1 w * if H sx.2 w = y then 1 else 0)
      m t ε

theorem prove_claim_8 : claim_8 := by
  intro M S X _ _ _ _ ms ℓ ss rec H m mTilde ε t hss hH hε hℓ
  have : Nonempty X := hH.1
  have hXc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w ysx
    exact mul_nonneg (mul_nonneg (hss.1.1 w ysx.2.1) (inv_nonneg.mpr (le_of_lt hXc)))
      (by split_ifs <;> norm_num)
  · intro w
    rw [Fintype.sum_prod_type]
    calc ∑ y : Fin ℓ → Bool, ∑ sx : S × X,
            ss w sx.1 * (Fintype.card X : ℝ)⁻¹ * (if H sx.2 w = y then 1 else 0)
        = ∑ sx : S × X, ss w sx.1 * (Fintype.card X : ℝ)⁻¹ *
            ∑ y : Fin ℓ → Bool, (if H sx.2 w = y then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun sx _ => (Finset.mul_sum ..).symm)
      _ = ∑ sx : S × X, ss w sx.1 * (Fintype.card X : ℝ)⁻¹ := by simp
      _ = (∑ s : S, ss w s) * ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
            simp
      _ = 1 := by rw [hss.1.2 w, mul_inv_cancel₀ (ne_of_gt hXc), mul_one]
  · intro w' sx y
    exact Finset.sum_nonneg (fun w _ => mul_nonneg (hss.2.1.1 w' sx.1 w) (by split_ifs <;> norm_num))
  · intro w' sx
    rw [Finset.sum_comm]
    calc ∑ w : M, ∑ y : Fin ℓ → Bool, rec w' sx.1 w * (if H sx.2 w = y then 1 else 0)
        = ∑ w : M, rec w' sx.1 w * ∑ y : Fin ℓ → Bool, (if H sx.2 w = y then 1 else 0) :=
            Finset.sum_congr rfl (fun w _ => (Finset.mul_sum ..).symm)
      _ = ∑ w : M, rec w' sx.1 w := by simp
      _ = 1 := hss.2.1.2 w' sx.1
  · intro w w' y sx hdis hpos
    have hss_pos : 0 < ss w sx.1 := by
      by_contra h; push Not at h
      have h0 : ss w sx.1 = 0 := le_antisymm h (hss.1.1 w sx.1)
      simp [h0] at hpos
    have hHeq : H sx.2 w = y := by
      by_contra hne; simp [hne] at hpos
    have hrec1 : rec w' sx.1 w = 1 := hss.2.2.1 w w' sx.1 hdis hss_pos
    have hrec0 : ∀ w₀ : M, w₀ ≠ w → rec w' sx.1 w₀ = 0 := by
      intro w₀ hne
      have hsum := hss.2.1.2 w' sx.1
      have hle : rec w' sx.1 w + rec w' sx.1 w₀ ≤ ∑ u : M, rec w' sx.1 u := by
        calc rec w' sx.1 w + rec w' sx.1 w₀
            = ∑ u ∈ ({w, w₀} : Finset M), rec w' sx.1 u := by rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ u : M, rec w' sx.1 u := Finset.sum_le_univ_sum_of_nonneg (fun u => hss.2.1.1 w' sx.1 u)
      linarith [hss.2.1.1 w' sx.1 w₀]
    refine (Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
      (fun w₀ _ hne => by simp [hrec0 w₀ hne])).trans (by simp [hrec1, hHeq])
  · intro pW hp hm
    let pWS : M × S → ℝ := jointKernelNoAux pW ss
    have hpWS : IsProb pWS := isProb_jointKernelNoAux hp hss.1
    have hpred : avgPred pWS ≤ (2 : ℝ) ^ (-mTilde) :=
      (avgMinEntropy_ge_iff hpWS).mp (hss.2.2.2 pW hp hm)
    have hbd := gen_lhl_core H hH pWS hpWS
    rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) ℓ] at hbd
    have hsd_le : statDist (avgHashOutDist H pWS) (avgHashUnifDist pWS) ≤ ε :=
      calc statDist (avgHashOutDist H pWS) (avgHashUnifDist pWS)
          ≤ (1 / 2 : ℝ) * Real.sqrt (avgPred pWS * (2 : ℝ) ^ (ℓ : ℝ)) := hbd
        _ ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (-mTilde) * (2 : ℝ) ^ (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_right hpred (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))))
              (by norm_num)
        _ ≤ ε := lhl_param_bound hε hℓ
    let e : (Fin ℓ → Bool) × (S × X) ≃ (Fin ℓ → Bool) × X × S :=
      { toFun := fun (y, (s, x)) => (y, x, s)
        invFun := fun (y, x, s) => (y, (s, x))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hsd_eq : statDist
        (fun rp : (Fin ℓ → Bool) × (S × X) =>
          ∑ w, pW w * (ss w rp.2.1 * (Fintype.card X : ℝ)⁻¹ * if H rp.2.2 w = rp.1 then 1 else 0))
        (fun rp : (Fin ℓ → Bool) × (S × X) =>
          (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ y, pW w *
            (ss w rp.2.1 * (Fintype.card X : ℝ)⁻¹ * if H rp.2.2 w = y then 1 else 0)) =
        statDist (avgHashOutDist H pWS) (avgHashUnifDist pWS) := by
      rw [← statDist_prod_equiv e]
      congr 1
      · funext ⟨y, ⟨s, x⟩⟩
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgHashOutDist, pWS, jointKernelNoAux]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => by by_cases h : H x w = y <;> simp [h] <;> ring)
      · funext ⟨y, ⟨s, x⟩⟩
        dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, avgHashUnifDist, margSnd, pWS, jointKernelNoAux]
        have hsum : (∑ w : M, ∑ y' : Fin ℓ → Bool,
            pW w * (ss w s * (Fintype.card X : ℝ)⁻¹ * if H x w = y' then 1 else 0)) =
            (Fintype.card X : ℝ)⁻¹ * ∑ w : M, pW w * ss w s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have : ∑ y' : Fin ℓ → Bool,
              pW w * (ss w s * (Fintype.card X : ℝ)⁻¹ * if H x w = y' then 1 else 0) =
              pW w * (ss w s * (Fintype.card X : ℝ)⁻¹) *
                ∑ y' : Fin ℓ → Bool, (if H x w = y' then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y' _ => by ring)
          rw [this]; simp; ring
        rw [hsum, card_fin_bool, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    rw [hsd_eq]
    exact hsd_le

/-- Lemma 4.4 (lem:ext-sketch): Average-case fuzzy extractors from short secure sketches. -/
def claim_9 : Prop :=
  ∀ (M S : Type) [Fintype M] [Fintype S] (ms : IntMetric M)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ) (t ℓ : ℕ) (lam m ε : ℝ),
    IsKernel ss → IsKernel2 rec →
    (∀ w w' s, ms.dis w w' ≤ t → 0 < ss w s → rec w' s w = 1) →
    ((Finset.univ.filter (fun s : S => ∃ w : M, 0 < ss w s)).card : ℝ) ≤ (2 : ℝ) ^ lam →
    0 < ε → (ℓ : ℝ) ≤ m - lam - 2 * log2 (1 / ε) + 2 →
    ∃ (P : Type) (_ : Fintype P)
      (gen : M → (Fin ℓ → Bool) × P → ℝ) (rep : M → P → (Fin ℓ → Bool) → ℝ),
      IsAvgFuzzyExtractor ms ℓ gen rep m t ε

theorem prove_claim_9 : claim_9 := by
  intro M S _ _ ms ss rec t ℓ lam m ε hss hrec hcorr hrange hε hℓ
  classical
  have havgSS : IsAvgSecureSketch ms ss rec m (m - lam) t :=
    prove_claim_5 M S ms ss rec t lam hss hrec hcorr hrange m
  let n := Nat.clog 2 (Fintype.card M)
  have hcard : Fintype.card M ≤ Fintype.card (Fin n → Bool) := by
    rw [card_fin_bool]
    exact Nat.le_pow_clog (by norm_num) (Fintype.card M)
  let emb : M ↪ (Fin n → Bool) :=
    (Fintype.equivFin M).toEmbedding.trans
      ((Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin (Fin n → Bool)).symm.toEmbedding)
  obtain ⟨r, Hbits, hHbits⟩ := exists_universal_hash_bits n ℓ
  let H : (Fin r → Bool) → M → Fin ℓ → Bool := fun x w => Hbits x (emb w)
  have hH : IsUniversalHash H := by
    refine ⟨hHbits.1, fun a b hab => ?_⟩
    exact hHbits.2 (emb a) (emb b) (emb.injective.ne hab)
  exact ⟨S × (Fin r → Bool), inferInstance, _, _,
    avg_fe_from_universal ms ss rec H havgSS hH hε hℓ⟩

/-- Lemma 4.5 (lem:transitive): Secure sketches for transitive metric spaces. -/
def claim_10 : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (ms : IntMetric M)
    (C : Finset M) (PiSet : Finset (Equiv.Perm M)) (t Γ : ℕ) (m : ℝ),
    IsErrorCorrectingCode ms C t →
    C.Nonempty →
    IsTransitiveIsometries ms PiSet →
    0 < Γ →
    (∀ w b : M, Γ ≤ (PiSet.filter (fun π => π w = b)).card) →
    ∃ (ss : M → Equiv.Perm M → ℝ) (rec : M → Equiv.Perm M → M → ℝ),
      IsAvgSecureSketch ms ss rec m
        (m - log2 (PiSet.card : ℝ) + log2 (Γ : ℝ) + log2 (C.card : ℝ)) t ∧
      (∀ w π, 0 < ss w π → π ∈ PiSet)

theorem prove_claim_10 : claim_10 := by
  intro M _ _ ms C PiSet t Γ m hcode hCne htrans hΓpos hΓ
  have hPiSetne : PiSet.Nonempty := by
    obtain ⟨c, _⟩ := hCne
    obtain ⟨π, hπ, _⟩ := htrans.2 c c
    exact ⟨π, hπ⟩
  let fiber : M → M → Finset (Equiv.Perm M) := fun w b => PiSet.filter (fun π => π w = b)
  let ss : M → Equiv.Perm M → ℝ := fun w π =>
    if π ∈ PiSet ∧ π w ∈ C then (C.card : ℝ)⁻¹ * ((fiber w (π w)).card : ℝ)⁻¹ else 0
  let dec : M → M := fun y =>
    if h : ∃ c ∈ C, ms.dis y c ≤ t then Classical.choose h
    else Classical.choose hCne
  let recFn : M → Equiv.Perm M → M → ℝ := fun w' π => detKernel (fun p : M × Equiv.Perm M => p.2.symm (dec (p.2 p.1))) (w', π)
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hCne.card_pos
  have hPiSetpos : (0 : ℝ) < PiSet.card := Nat.cast_pos.mpr hPiSetne.card_pos
  have hΓrpos : (0 : ℝ) < Γ := Nat.cast_pos.mpr hΓpos
  have hss_ker : IsKernel ss := by
    refine ⟨fun w π => by
      dsimp only [ss]; split_ifs with h
      · positivity
      · rfl, fun w => ?_⟩
    have hpart : PiSet.filter (fun π => π w ∈ C) = C.biUnion (fun b => fiber w b) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_biUnion, fiber]
      exact ⟨fun ⟨hπ, hC⟩ => ⟨π w, hC, hπ, rfl⟩, fun ⟨b, hb, hπ, hbw⟩ => ⟨hπ, hbw.symm ▸ hb⟩⟩
    have hdisj : (C : Set M).PairwiseDisjoint (fun b => fiber w b) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr (fun π h1 h2 => ?_)
      simp only [fiber, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    calc ∑ π : Equiv.Perm M, ss w π
        = ∑ π ∈ PiSet.filter (fun π => π w ∈ C), (C.card : ℝ)⁻¹ * ((fiber w (π w)).card : ℝ)⁻¹ := by
            dsimp only [ss]
            rw [← Finset.sum_filter]
            congr 1; ext π; simp [Finset.mem_filter]
      _ = ∑ b ∈ C, ∑ π ∈ fiber w b, (C.card : ℝ)⁻¹ * ((fiber w (π w)).card : ℝ)⁻¹ := by
            rw [hpart, Finset.sum_biUnion hdisj]
      _ = ∑ b ∈ C, (C.card : ℝ)⁻¹ * ((fiber w b).card * ((fiber w b).card : ℝ)⁻¹) := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            have : ∀ π ∈ fiber w b,
                (C.card : ℝ)⁻¹ * ((fiber w (π w)).card : ℝ)⁻¹ =
                (C.card : ℝ)⁻¹ * ((fiber w b).card : ℝ)⁻¹ := by
              intro π hπ
              have heq : π w = b := (Finset.mem_filter.mp hπ).2
              rw [heq]
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
            ring
      _ = ∑ _b ∈ C, (C.card : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            have hfp : (0 : ℝ) < (fiber w b).card :=
              Nat.cast_pos.mpr (lt_of_lt_of_le hΓpos (hΓ w b))
            rw [mul_inv_cancel₀ (ne_of_gt hfp), mul_one]
      _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hCpos)]
  have hcorr : ∀ w w' π, ms.dis w w' ≤ t → 0 < ss w π → recFn w' π w = 1 := by
    intro w w' π hdis hpos
    have hmem : π ∈ PiSet ∧ π w ∈ C := by
      by_contra h; simp [ss, h] at hpos
    have hdis' : ms.dis (π w') (π w) ≤ t := by
      rw [htrans.1 π hmem.1 w' w, ms.dis_symm]
      exact hdis
    have hex : ∃ c ∈ C, ms.dis (π w') c ≤ t := ⟨π w, hmem.2, hdis'⟩
    have hch := Classical.choose_spec hex
    have hdeq : dec (π w') = π w := by
      dsimp only [dec]; rw [dif_pos hex]
      exact hcode (π w') _ (π w) hch.1 hmem.2 hch.2 hdis'
    have hrec_eq : π.symm (dec (π w')) = w := by rw [hdeq, Equiv.symm_apply_apply]
    simp only [recFn, detKernel, hrec_eq, ↓reduceIte]
  refine ⟨ss, recFn, ⟨hss_ker, ⟨fun _ _ _ => by dsimp only [recFn, detKernel]; split_ifs <;> norm_num, fun _ _ => by dsimp only [recFn, detKernel]; simp⟩, hcorr, ?_⟩, ?_⟩
  · intro I _ pWI hp hm
    have hss_ub : ∀ w π, ss w π ≤ ((C.card : ℝ) * (Γ : ℝ))⁻¹ := by
      intro w π
      dsimp only [ss]
      split_ifs with h
      · have hfp : (Γ : ℝ) ≤ (fiber w (π w)).card := Nat.cast_le.mpr (hΓ w (π w))
        have hinv : ((fiber w (π w)).card : ℝ)⁻¹ ≤ (Γ : ℝ)⁻¹ :=
          inv_anti₀ hΓrpos hfp
        calc (C.card : ℝ)⁻¹ * ((fiber w (π w)).card : ℝ)⁻¹
            ≤ (C.card : ℝ)⁻¹ * (Γ : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = ((C.card : ℝ) * (Γ : ℝ))⁻¹ := by rw [mul_inv_rev, mul_comm]
      · positivity
    let pWSI : (M × Equiv.Perm M) × I → ℝ := fun wsi => pWI (wsi.1.1, wsi.2) * ss wsi.1.1 wsi.1.2
    have hpWSI : IsProb pWSI := by
      let e : (M × Equiv.Perm M) × I ≃ M × (Equiv.Perm M × I) := Equiv.prodAssoc _ _ _
      refine ⟨fun x => mul_nonneg (hp.1 (x.1.1, x.2)) (hss_ker.1 x.1.1 x.1.2), ?_⟩
      exact (Fintype.sum_equiv e.symm (jointKernel pWI ss) pWSI (fun _ => rfl)).symm.trans
        (isProb_jointKernel hp hss_ker).2
    have hpred_joint : avgPred pWSI ≤ ((C.card : ℝ) * (Γ : ℝ))⁻¹ * avgPred pWI := by
      unfold avgPred
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases h1 : (Finset.univ : Finset (M × Equiv.Perm M)).Nonempty
      · have h2 : (Finset.univ : Finset M).Nonempty := by
          obtain ⟨wπ, _⟩ := h1; exact ⟨wπ.1, Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte]
        exact Finset.sup'_le h1 _ (fun wπ _ =>
          calc pWI (wπ.1, i) * ss wπ.1 wπ.2
              ≤ pWI (wπ.1, i) * ((C.card : ℝ) * (Γ : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_left (hss_ub wπ.1 wπ.2) (hp.1 (wπ.1, i))
            _ = ((C.card : ℝ) * (Γ : ℝ))⁻¹ * pWI (wπ.1, i) := mul_comm _ _
            _ ≤ ((C.card : ℝ) * (Γ : ℝ))⁻¹ *
                  Finset.univ.sup' h2 (fun w => pWI (w, i)) :=
                  mul_le_mul_of_nonneg_left (Finset.le_sup' (fun w => pWI (w, i)) (Finset.mem_univ wπ.1))
                    (by positivity))
      · have h2 : ¬ (Finset.univ : Finset M).Nonempty := by
          intro ⟨w, _⟩; exact h1 ⟨(w, Classical.choose hPiSetne), Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte, mul_zero, le_refl]
    have hjoint_ent : avgMinEntropy pWSI ≥ avgMinEntropy pWI + log2 (C.card : ℝ) + log2 (Γ : ℝ) := by
      have hlog := log2_le_log2 (avgPred_pos hpWSI) hpred_joint
      rw [log2_mul (by positivity) (avgPred_pos hp), log2_inv, log2_mul hCpos hΓrpos] at hlog
      unfold avgMinEntropy; linarith
    have hsub : (Finset.univ.filter (fun π : Equiv.Perm M => ∃ w i, 0 < pWSI ((w, π), i))).card ≤ PiSet.card := by
      refine Finset.card_le_card (fun π hπ => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      obtain ⟨w, _, hpos⟩ := hπ
      by_contra hnot
      simp [pWSI, ss, hnot] at hpos
    have hrange : ((Finset.univ.filter (fun π : Equiv.Perm M => ∃ w i, 0 < pWSI ((w, π), i))).card : ℝ) ≤
        (2 : ℝ) ^ (log2 (PiSet.card : ℝ)) := by
      rw [two_rpow_log2 hPiSetpos]
      exact Nat.cast_le.mpr hsub
    have hch := avgMinEntropy_of_card_range pWSI hpWSI hrange
    change avgMinEntropy (fun (x : M × (Equiv.Perm M × I)) => pWSI ((x.1, x.2.1), x.2.2)) ≥ _ at hch
    change m - log2 (PiSet.card : ℝ) + log2 (Γ : ℝ) + log2 (C.card : ℝ) ≤
      avgMinEntropy (fun (x : M × (Equiv.Perm M × I)) => pWSI ((x.1, x.2.1), x.2.2))
    linarith
  · intro w π hpos
    by_contra hnot
    simp [ss, hnot] at hpos

/-- Lemma 4.6 (lem:embedfe): Biometric embeddings preserve fuzzy extractors. -/
def claim_11 : Prop :=
  ∀ (M₁ M₂ P : Type) [Fintype M₁] [Fintype M₂] [Fintype P] [DecidableEq M₂]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂)
    (ℓ t₁ t₂ : ℕ) (m₁ m₂ ε : ℝ)
    (gen : M₂ → (Fin ℓ → Bool) × P → ℝ) (rep : M₂ → P → (Fin ℓ → Bool) → ℝ),
    IsBiometricEmbedding ms₁ ms₂ f t₁ t₂ m₁ m₂ →
    IsFuzzyExtractor ms₂ ℓ gen rep m₂ t₂ ε →
    IsFuzzyExtractor ms₁ ℓ (fun w => gen (f w)) (fun w' => rep (f w')) m₁ t₁ ε

theorem prove_claim_11 : claim_11 := by
  intro M₁ M₂ P _ _ _ _ ms₁ ms₂ f ℓ t₁ t₂ m₁ m₂ ε gen rep hemb hfe
  classical
  refine ⟨⟨fun w rp => hfe.1.1 (f w) rp, fun w => hfe.1.2 (f w)⟩,
          ⟨fun w' p r => hfe.2.1.1 (f w') p r, fun w' p => hfe.2.1.2 (f w') p⟩,
          fun w w' r p hdis hpos => hfe.2.2.1 (f w) (f w') r p (hemb.1 w w' hdis) hpos, ?_⟩
  intro pW hp hm
  let q : M₂ → ℝ := fun y => ∑ w : M₁, if f w = y then pW w else 0
  have hq : IsProb q := by
    refine ⟨fun y => Finset.sum_nonneg (fun w _ => by split_ifs; exact hp.1 w; rfl), ?_⟩
    calc ∑ y : M₂, ∑ w : M₁, (if f w = y then pW w else 0)
        = ∑ w : M₁, ∑ y : M₂, (if f w = y then pW w else 0) := Finset.sum_comm
      _ = 1 := by simp [hp.2]
  have hmq : m₂ ≤ minEntropy q := hemb.2 pW hp hm
  have h1 : ∀ rp : (Fin ℓ → Bool) × P,
      (∑ w : M₁, pW w * gen (f w) rp) = ∑ y : M₂, q y * gen y rp := by
    intro rp
    symm
    calc ∑ y : M₂, (∑ w : M₁, if f w = y then pW w else 0) * gen y rp
        = ∑ y : M₂, ∑ w : M₁, (if f w = y then pW w * gen y rp else 0) :=
            Finset.sum_congr rfl (fun y _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun w _ => by split_ifs <;> ring))
      _ = ∑ w : M₁, ∑ y : M₂, (if f w = y then pW w * gen y rp else 0) := Finset.sum_comm
      _ = ∑ w : M₁, pW w * gen (f w) rp := by simp
  have h2 : ∀ rp : (Fin ℓ → Bool) × P,
      (∑ w : M₁, ∑ r : Fin ℓ → Bool, pW w * gen (f w) (r, rp.2)) =
        ∑ y : M₂, ∑ r : Fin ℓ → Bool, q y * gen y (r, rp.2) := by
    intro rp
    rw [Finset.sum_comm]
    calc ∑ r : Fin ℓ → Bool, ∑ w : M₁, pW w * gen (f w) (r, rp.2)
        = ∑ r : Fin ℓ → Bool, ∑ y : M₂, q y * gen y (r, rp.2) :=
            Finset.sum_congr rfl (fun r _ => h1 (r, rp.2))
      _ = ∑ y : M₂, ∑ r : Fin ℓ → Bool, q y * gen y (r, rp.2) := Finset.sum_comm
  simpa only [h1, h2] using hfe.2.2.2 q hq hmq

/-- Lemma 4.7 (lem:embedff): Biometric embeddings with recovery information preserve average-case secure sketches.
    Note: the printed text writes Rec(w', s) for Rec(f(w'), s), the intended application of Rec on M₂. -/
def claim_12 : Prop :=
  ∀ (M₁ M₂ G S : Type) [Fintype M₁] [Fintype M₂] [Fintype G] [Fintype S] [DecidableEq G]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂) (g : M₁ → G)
    (t₁ t₂ : ℕ) (lam m₁ mTilde₂ : ℝ)
    (ss : M₂ → S → ℝ) (rec : M₂ → S → M₂ → ℝ),
    IsBiometricEmbeddingWithRec ms₁ ms₂ f g t₁ t₂ lam →
    IsAvgSecureSketch ms₂ ss rec (m₁ - lam) mTilde₂ t₂ →
    ∃ (ss' : M₁ → S × G → ℝ) (rec' : M₁ → S × G → M₁ → ℝ),
      IsAvgSecureSketch ms₁ ss' rec' m₁ mTilde₂ t₁ ∧
      (∀ w s r, ss' w (s, r) = if r = g w then ss (f w) s else 0)

theorem prove_claim_12 : claim_12 := by
  intro M₁ M₂ G S _ _ _ _ _ ms₁ ms₂ f g t₁ t₂ lam m₁ mTilde₂ ss rec hemb hss
  haveI : DecidableEq M₁ := Classical.decEq M₁
  haveI : DecidableEq M₂ := Classical.decEq M₂
  let ss' : M₁ → S × G → ℝ := fun w sr => if sr.2 = g w then ss (f w) sr.1 else 0
  have hss'_ker : IsKernel ss' := by
    refine ⟨fun w sr => by dsimp only [ss']; split_ifs; exact hss.1.1 (f w) sr.1; rfl, fun w => ?_⟩
    rw [Fintype.sum_prod_type]
    calc ∑ s : S, ∑ r : G, (if r = g w then ss (f w) s else 0)
        = ∑ s : S, ss (f w) s := by simp
      _ = 1 := hss.1.2 (f w)
  by_cases hne : Nonempty M₁
  · let wdef : M₁ := Classical.arbitrary M₁
    let invFn : M₂ × G → M₁ := fun yr =>
      if h : ∃ w₀ : M₁, f w₀ = yr.1 ∧ g w₀ = yr.2 then Classical.choose h else wdef
    let rec' : M₁ → S × G → M₁ → ℝ := fun w' sr w =>
      ∑ y : M₂, rec (f w') sr.1 y * if invFn (y, sr.2) = w then 1 else 0
    have hrec'_ker : IsKernel2 rec' := by
      refine ⟨fun w' sr w => Finset.sum_nonneg (fun y _ =>
        mul_nonneg (hss.2.1.1 (f w') sr.1 y) (by split_ifs <;> norm_num)), fun w' sr => ?_⟩
      rw [Finset.sum_comm]
      calc ∑ y : M₂, ∑ w : M₁, rec (f w') sr.1 y * (if invFn (y, sr.2) = w then 1 else 0)
          = ∑ y : M₂, rec (f w') sr.1 y * ∑ w : M₁, (if invFn (y, sr.2) = w then 1 else 0) :=
              Finset.sum_congr rfl (fun y _ => (Finset.mul_sum ..).symm)
        _ = ∑ y : M₂, rec (f w') sr.1 y := by simp
        _ = 1 := hss.2.1.2 (f w') sr.1
    refine ⟨ss', rec', ⟨hss'_ker, hrec'_ker, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro w w' sr hdis hpos
      have hr : sr.2 = g w := by by_contra h; simp [ss', h] at hpos
      have hss_pos : 0 < ss (f w) sr.1 := by simpa [ss', hr] using hpos
      have hrec1 : rec (f w') sr.1 (f w) = 1 :=
        hss.2.2.1 (f w) (f w') sr.1 (hemb.1 w w' hdis) hss_pos
      have hrec0 : ∀ y : M₂, y ≠ f w → rec (f w') sr.1 y = 0 := by
        intro y hy
        have hsum := hss.2.1.2 (f w') sr.1
        have hle : rec (f w') sr.1 (f w) + rec (f w') sr.1 y ≤ ∑ u : M₂, rec (f w') sr.1 u := by
          calc rec (f w') sr.1 (f w) + rec (f w') sr.1 y
              = ∑ u ∈ ({f w, y} : Finset M₂), rec (f w') sr.1 u := by rw [Finset.sum_pair hy.symm]
            _ ≤ ∑ u : M₂, rec (f w') sr.1 u :=
                Finset.sum_le_univ_sum_of_nonneg (fun u => hss.2.1.1 (f w') sr.1 u)
        linarith [hss.2.1.1 (f w') sr.1 y]
      have hinv_eq : invFn (f w, sr.2) = w := by
        have hex : ∃ w₀ : M₁, f w₀ = f w ∧ g w₀ = sr.2 := ⟨w, rfl, hr.symm⟩
        dsimp only [invFn]; rw [dif_pos hex]
        have hc := Classical.choose_spec hex
        exact hemb.2.2 _ w hc.1 (hc.2.trans hr)
      refine (Finset.sum_eq_single_of_mem (f w) (Finset.mem_univ (f w))
        (fun y _ hy => by simp [hrec0 y hy])).trans (by simp [hrec1, hinv_eq])
    · intro I _ pWI hp hm
      let pWGI : (M₁ × G) × I → ℝ := fun wgi => if wgi.1.2 = g wgi.1.1 then pWI (wgi.1.1, wgi.2) else 0
      have hpWGI : IsProb pWGI := by
        refine ⟨fun x => by dsimp only [pWGI]; split_ifs; exact hp.1 _; rfl, ?_⟩
        rw [Fintype.sum_prod_type]
        calc ∑ wg : M₁ × G, ∑ i : I, pWGI (wg, i)
            = ∑ w : M₁, ∑ r : G, ∑ i : I, (if r = g w then pWI (w, i) else 0) :=
                Fintype.sum_prod_type _
          _ = ∑ w : M₁, ∑ i : I, ∑ r : G, (if r = g w then pWI (w, i) else 0) :=
                Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
          _ = ∑ w : M₁, ∑ i : I, pWI (w, i) := by simp
          _ = 1 := by rw [← Fintype.sum_prod_type]; exact hp.2
      have hH_WGI : avgMinEntropy pWGI = avgMinEntropy pWI := by
        unfold avgMinEntropy avgPred
        congr 2
        refine Finset.sum_congr rfl (fun i _ => ?_)
        apply le_antisymm
        · by_cases h1 : (Finset.univ : Finset (M₁ × G)).Nonempty
          · have h2 : (Finset.univ : Finset M₁).Nonempty := by
              obtain ⟨wg, _⟩ := h1; exact ⟨wg.1, Finset.mem_univ _⟩
            simp only [maxProb, h1, h2, ↓reduceDIte]
            refine Finset.sup'_le h1 _ (fun wg _ => ?_)
            dsimp only [pWGI]; split_ifs
            · exact Finset.le_sup' (fun w => pWI (w, i)) (Finset.mem_univ wg.1)
            · obtain ⟨w, ha⟩ := h2
              exact le_trans (hp.1 (w, i)) (Finset.le_sup' (fun w => pWI (w, i)) ha)
          · have h2 : ¬ (Finset.univ : Finset M₁).Nonempty := by
              intro ⟨w, _⟩; exact h1 ⟨(w, g w), Finset.mem_univ _⟩
            simp only [maxProb, h1, h2, ↓reduceDIte, le_refl]
        · by_cases h1 : (Finset.univ : Finset M₁).Nonempty
          · have h2 : (Finset.univ : Finset (M₁ × G)).Nonempty := by
              obtain ⟨w, _⟩ := h1; exact ⟨(w, g w), Finset.mem_univ _⟩
            simp only [maxProb, h1, h2, ↓reduceDIte]
            refine Finset.sup'_le h1 _ (fun w _ => ?_)
            have : pWI (w, i) = pWGI ((w, g w), i) := by simp [pWGI]
            rw [this]
            exact Finset.le_sup' (fun wg => pWGI (wg, i)) (Finset.mem_univ (w, g w))
          · have h2 : ¬ (Finset.univ : Finset (M₁ × G)).Nonempty := by
              intro ⟨wg, _⟩; exact h1 ⟨wg.1, Finset.mem_univ _⟩
            simp only [maxProb, h1, h2, ↓reduceDIte, le_refl]
      have hch := (avgMinEntropy_chain_rule pWGI hpWGI hemb.2.1).1
      rw [hH_WGI] at hch
      have hH_W_gI : m₁ - lam ≤ avgMinEntropy (fun (x : M₁ × (G × I)) => pWGI ((x.1, x.2.1), x.2.2)) := by linarith
      let pFG : M₂ × (G × I) → ℝ :=
        fun ygi => ∑ w : M₁, if f w = ygi.1 then pWGI ((w, ygi.2.1), ygi.2.2) else 0
      have hpFG : IsProb pFG := by
        refine ⟨fun ygi => Finset.sum_nonneg (fun w _ => by
          split_ifs; exact hpWGI.1 _; rfl), ?_⟩
        rw [Fintype.sum_prod_type_right]
        calc ∑ gi : G × I, ∑ y : M₂, ∑ w : M₁, (if f w = y then pWGI ((w, gi.1), gi.2) else 0)
            = ∑ gi : G × I, ∑ w : M₁, ∑ y : M₂, (if f w = y then pWGI ((w, gi.1), gi.2) else 0) :=
                Finset.sum_congr rfl (fun gi _ => Finset.sum_comm)
          _ = ∑ gi : G × I, ∑ w : M₁, pWGI ((w, gi.1), gi.2) := by simp
          _ = 1 := by
                have hsw := (Fintype.sum_prod_type_right (fun x : M₁ × (G × I) => pWGI ((x.1, x.2.1), x.2.2))).symm
                rw [hsw]
                let e : M₁ × (G × I) ≃ (M₁ × G) × I := (Equiv.prodAssoc M₁ G I).symm
                exact (Fintype.sum_equiv e (fun x => pWGI ((x.1, x.2.1), x.2.2)) pWGI (fun _ => rfl)).trans hpWGI.2
      have hH_FG : m₁ - lam ≤ avgMinEntropy pFG := by
        have heq_FG : avgMinEntropy pFG =
            avgMinEntropy (fun (x : M₁ × (G × I)) => pWGI ((x.1, x.2.1), x.2.2)) := by
          unfold avgMinEntropy avgPred
          congr 2
          refine Finset.sum_congr rfl (fun gi _ => ?_)
          apply le_antisymm
          · have h1 : (Finset.univ : Finset M₂).Nonempty := ⟨f wdef, Finset.mem_univ _⟩
            have h2 : (Finset.univ : Finset M₁).Nonempty := ⟨wdef, Finset.mem_univ _⟩
            simp only [maxProb, h1, h2, ↓reduceDIte]
            refine Finset.sup'_le h1 _ (fun y _ => ?_)
            by_cases hex : ∃ w : M₁, f w = y ∧ g w = gi.1
            · obtain ⟨w₀, hf0, hg0⟩ := hex
              have hs : pFG (y, gi) = pWGI ((w₀, gi.1), gi.2) := by
                dsimp only [pFG]
                refine (Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ w₀) ?_).trans (by simp [hf0])
                intro w _ hne
                by_cases hf : f w = y
                · simp only [hf, ↓reduceIte, pWGI]
                  have hng : gi.1 ≠ g w := fun he =>
                    hne (hemb.2.2 w w₀ (hf.trans hf0.symm) (he.symm.trans hg0.symm))
                  simp [hng]
                · simp [hf]
              rw [hs]
              exact Finset.le_sup' (fun w => pWGI ((w, gi.1), gi.2)) (Finset.mem_univ w₀)
            · push Not at hex
              have hs : pFG (y, gi) = 0 := Finset.sum_eq_zero (fun w _ => by
                by_cases hf : f w = y
                · simp [hf, pWGI, Ne.symm (hex w hf)]
                · simp [hf])
              rw [hs]
              exact le_trans (hpWGI.1 ((wdef, gi.1), gi.2))
                (Finset.le_sup' (fun w => pWGI ((w, gi.1), gi.2)) (Finset.mem_univ wdef))
          · have h1 : (Finset.univ : Finset M₁).Nonempty := ⟨wdef, Finset.mem_univ _⟩
            have h2 : (Finset.univ : Finset M₂).Nonempty := ⟨f wdef, Finset.mem_univ _⟩
            simp only [maxProb, h1, h2, ↓reduceDIte]
            refine Finset.sup'_le h1 _ (fun w _ => ?_)
            have hle : pWGI ((w, gi.1), gi.2) ≤ pFG (f w, gi) := by
              calc pWGI ((w, gi.1), gi.2)
                  = (if f w = f w then pWGI ((w, gi.1), gi.2) else 0) := by simp
                _ ≤ ∑ w' : M₁, if f w' = f w then pWGI ((w', gi.1), gi.2) else 0 :=
                    Finset.single_le_sum
                      (f := fun w' => if f w' = f w then pWGI ((w', gi.1), gi.2) else 0)
                      (fun w' _ => by split_ifs; exact hpWGI.1 _; rfl) (Finset.mem_univ w)
            exact le_trans hle (Finset.le_sup' (fun y => pFG (y, gi)) (Finset.mem_univ (f w)))
        linarith
      have hss_out := hss.2.2.2 (G × I) pFG hpFG hH_FG
      let e1 : M₁ × ((S × G) × I) ≃ M₁ × (S × (G × I)) :=
        { toFun := fun (w, ((s, r), i)) => (w, (s, (r, i)))
          invFun := fun (w, (s, (r, i))) => (w, ((s, r), i))
          left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
      let e2 : (S × G) × I ≃ S × (G × I) := Equiv.prodAssoc S G I
      have hp_eq : ∀ y s r i,
          jointKernel pFG ss (y, (s, (r, i))) =
            ∑ w : M₁, if f w = y then jointKernel pWI ss' (w, ((s, r), i)) else 0 := by
        intro y s r i
        dsimp only [jointKernel, pFG, pWGI, ss']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun w _ => by
          by_cases hf : f w = y <;> by_cases hg : r = g w <;> simp [hf, hg] <;> ring)
      have hpush : avgMinEntropy (jointKernel pFG ss) ≤ avgMinEntropy (jointKernel pWI ss') := by
        have h1 := avgMinEntropy_push_le f
          (fun wsrgi : M₁ × (S × (G × I)) => jointKernel pWI ss' (e1.symm wsrgi))
          (by
            refine ⟨fun x => (isProb_jointKernel hp hss'_ker).1 _,
              (Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)).trans (isProb_jointKernel hp hss'_ker).2⟩)
        have hl : (fun yc : M₂ × (S × (G × I)) =>
            ∑ w : M₁, if f w = yc.1 then jointKernel pWI ss' (e1.symm (w, yc.2)) else 0) =
            jointKernel pFG ss := by
          ext ⟨y, ⟨s, ⟨r, i⟩⟩⟩
          exact (hp_eq y s r i).symm
        have hr : avgMinEntropy (fun wsrgi : M₁ × (S × (G × I)) => jointKernel pWI ss' (e1.symm wsrgi)) =
            avgMinEntropy (jointKernel pWI ss') := by
          unfold avgMinEntropy avgPred
          congr 2
          exact Fintype.sum_equiv e2.symm (fun sgi => maxProb (fun w => jointKernel pWI ss' (e1.symm (w, sgi))))
            (fun sgi => maxProb (fun w => jointKernel pWI ss' (w, sgi))) (fun _ => rfl)
        rw [hl, hr] at h1
        exact h1
      linarith
  · have hno : ∀ w : M₁, False := fun w => hne ⟨w⟩
    refine ⟨ss', fun w' _ _ => (hno w').elim,
      ⟨hss'_ker, ⟨fun w' _ _ => (hno w').elim, fun w' _ => (hno w').elim⟩,
       fun w => (hno w).elim, fun I _ pWI hp _ => by
         exfalso
         have h0 : ∑ x : M₁ × I, pWI x = 0 := Finset.sum_eq_zero (fun x _ => (hno x.1).elim)
         linarith [hp.2]⟩, fun _ _ _ => rfl⟩

/-! ### Part B: Metric Constructions, Probabilistic Correctness, Lower Bounds (claims 13-24) -/

/-! #### Metric Definitions -/

/-- Hamming metric on F^n. -/
def hammingMetric (F : Type) [DecidableEq F] (n : ℕ) : IntMetric (Fin n → F) where
  dis := hammingDist
  dis_self_eq_zero := fun _ _ => hammingDist_eq_zero
  dis_symm := hammingDist_comm
  dis_triangle := hammingDist_triangle

/-- Set difference metric on subsets of a finite universe U. -/
def setDiffMetric (U : Type) [DecidableEq U] : IntMetric (Finset U) where
  dis := fun w w' => (symmDiff w w').card
  dis_self_eq_zero := fun w w' => by
    rw [Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot]
  dis_symm := fun w w' => by rw [symmDiff_comm]
  dis_triangle := fun a b c => by
    have hsub : symmDiff a c ⊆ symmDiff a b ∪ symmDiff b c := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_symmDiff] at hx ⊢
      rcases hx with ⟨ha, hc⟩ | ⟨hc, ha⟩
      · by_cases hb : x ∈ b
        · exact Or.inr (Or.inl ⟨hb, hc⟩)
        · exact Or.inl (Or.inl ⟨ha, hb⟩)
      · by_cases hb : x ∈ b
        · exact Or.inl (Or.inr ⟨hb, ha⟩)
        · exact Or.inr (Or.inr ⟨hc, hb⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Fixed-size set difference metric on s-element subsets of U. -/
def fixedSetDiffMetric (U : Type) [DecidableEq U] (s : ℕ) :
    IntMetric {w : Finset U // w.card = s} where
  dis := fun w w' => (symmDiff w.val w'.val).card
  dis_self_eq_zero := fun w w' => by
    rw [Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot, Subtype.ext_iff]
  dis_symm := fun w w' => by rw [symmDiff_comm]
  dis_triangle := fun a b c => (setDiffMetric U).dis_triangle a.val b.val c.val

/-- Single character insertion or deletion step. -/
inductive EditStep {α : Type} : List α → List α → Prop
  | ins (l r : List α) (a : α) : EditStep (l ++ r) (l ++ a :: r)
  | del (l r : List α) (a : α) : EditStep (l ++ a :: r) (l ++ r)

/-- Reachability in exactly k insertion/deletion steps. -/
inductive EditIn {α : Type} : ℕ → List α → List α → Prop
  | zero (w : List α) : EditIn 0 w w
  | step {k : ℕ} {u v w : List α} : EditStep u v → EditIn k v w → EditIn (k + 1) u w

private lemma editStep_symm {α : Type} {u v : List α} (h : EditStep u v) : EditStep v u := by
  cases h with
  | ins l r a => exact EditStep.del l r a
  | del l r a => exact EditStep.ins l r a

private lemma editIn_trans {α : Type} {j k : ℕ} {u v w : List α}
    (h1 : EditIn j u v) (h2 : EditIn k v w) : EditIn (j + k) u w := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact EditIn.step hs (ih h2)

private lemma editIn_symm {α : Type} {k : ℕ} {u v : List α} (h : EditIn k u v) : EditIn k v u := by
  induction h with
  | zero w => exact EditIn.zero w
  | step hs _ ih =>
    have := editIn_trans ih (EditIn.step (editStep_symm hs) (EditIn.zero _))
    simpa [Nat.add_comm] using this

private lemma editIn_exists {α : Type} (u v : List α) : ∃ k, EditIn k u v := by
  have hdel : ∀ l : List α, EditIn l.length l [] := by
    intro l
    induction l with
    | nil => exact EditIn.zero []
    | cons a t ih => exact EditIn.step (EditStep.del [] t a) ih
  have hins : ∀ l : List α, EditIn l.length [] l := fun l => editIn_symm (hdel l)
  exact ⟨u.length + v.length, editIn_trans (hdel u) (hins v)⟩

/-- Minimum number of single-character insertions and deletions between two lists. -/
noncomputable def editDist {α : Type} (u v : List α) : ℕ :=
  sInf {k | EditIn k u v}

private lemma editDist_mem {α : Type} (u v : List α) : EditIn (editDist u v) u v :=
  Nat.sInf_mem (s := {k | EditIn k u v}) (editIn_exists u v)

private lemma editDist_le_of_editIn {α : Type} {k : ℕ} {u v : List α} (h : EditIn k u v) :
    editDist u v ≤ k :=
  Nat.sInf_le h

private lemma editIn_zero_eq {α : Type} {u v : List α} (h : EditIn 0 u v) : u = v := by
  cases h; rfl

/-- Edit metric on length-n strings over alphabet F (insertions/deletions via intermediate lists). -/
noncomputable def editMetric (F : Type) (n : ℕ) : IntMetric (Fin n → F) where
  dis := fun u v => editDist (List.ofFn u) (List.ofFn v)
  dis_self_eq_zero := fun u v => by
    constructor
    · intro h
      have hm := editDist_mem (List.ofFn u) (List.ofFn v)
      rw [h] at hm
      exact List.ofFn_injective (editIn_zero_eq hm)
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (editDist_le_of_editIn (EditIn.zero _))
  dis_symm := fun u v => by
    apply le_antisymm
    · exact editDist_le_of_editIn (editIn_symm (editDist_mem _ _))
    · exact editDist_le_of_editIn (editIn_symm (editDist_mem _ _))
  dis_triangle := fun a b c =>
    editDist_le_of_editIn (editIn_trans (editDist_mem _ _) (editDist_mem _ _))

/-- Binary entropy function h(p) = -p log₂ p - (1 - p) log₂(1 - p). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -p * log2 p - (1 - p) * log2 (1 - p)

/-- Binary symmetric channel transition probability BSC_p(w' | w). -/
noncomputable def bscProb (p : ℝ) {n : ℕ} (w w' : Fin n → Bool) : ℝ :=
  p ^ hammingDist w w' * (1 - p) ^ (n - hammingDist w w')

/-- Maximum size of an (M, K, t)-error-correcting code inside S. -/
noncomputable def maxCodeSize {M : Type} [DecidableEq M] (ms : IntMetric M) (t : ℕ)
    (S : Finset M) : ℕ := by
  classical
  exact ((S.powerset.filter (fun C => IsErrorCorrectingCode ms C t)).image Finset.card).sup id

/-- Minimum over all 2^m-element subsets S of M of maxCodeSize ms t S. -/
noncomputable def minSubsetCodeSize {M : Type} [Fintype M] [DecidableEq M]
    (ms : IntMetric M) (t m : ℕ) : ℕ :=
  if h : (Finset.univ.powersetCard (2 ^ m) : Finset (Finset M)).Nonempty then
    (Finset.univ.powersetCard (2 ^ m)).inf' h (fun S => maxCodeSize ms t S)
  else 0

/-! #### Helpers for Section 5 (Hamming Distance) -/

private lemma isKernel2_detKernel {α β γ : Type*} [Fintype γ] [DecidableEq γ] (f : α → β → γ) :
    IsKernel2 (fun a b => detKernel (f a) b) :=
  ⟨fun a b c => (isKernel_detKernel (f a)).1 b c, fun a b => (isKernel_detKernel (f a)).2 b⟩

private lemma ecc_of_min_dist {M : Type} (ms : IntMetric M) (C : Finset M) (t : ℕ)
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ ms.dis c₁ c₂) :
    IsErrorCorrectingCode ms C t := by
  intro w c₁ c₂ hc₁ hc₂ h1 h2
  by_contra hne
  have hmin := hd c₁ hc₁ c₂ hc₂ hne
  have htri : ms.dis c₁ c₂ ≤ ms.dis c₁ w + ms.dis w c₂ := ms.dis_triangle c₁ w c₂
  rw [ms.dis_symm c₁ w] at htri
  omega

/-- Theorem 5.1 (thm:hamming-ff): Secure sketches for Hamming distance (code-offset and linear syndrome). -/
def claim_13 : Prop :=
  (∀ (F : Type) [AddCommGroup F] [Fintype F] [DecidableEq F]
    (n t : ℕ) (C : Finset (Fin n → F)) (m : ℝ),
    C.Nonempty →
    (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ hammingDist c₁ c₂) →
    ∃ (S : Type) (_ : Fintype S) (ss : (Fin n → F) → S → ℝ) (rec : (Fin n → F) → S → (Fin n → F) → ℝ),
      IsAvgSecureSketch (hammingMetric F n) ss rec
        m (m - ((n : ℝ) * log2 (Fintype.card F : ℝ) - log2 (C.card : ℝ))) t) ∧
  (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) (C : Submodule F (Fin n → F)) (m : ℝ),
    (∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c) →
    ∃ (ss : (Fin n → F) → (Fin (n - Module.finrank F C) → F))
      (rec : (Fin n → F) → (Fin (n - Module.finrank F C) → F) → (Fin n → F)),
      IsAvgSecureSketch (hammingMetric F n) (detKernel ss) (fun w' s => detKernel (rec w') s)
        m (m - ((n - Module.finrank F C : ℕ) : ℝ) * log2 (Fintype.card F : ℝ)) t)

theorem prove_claim_13 : claim_13 := by
  constructor
  · intro F _ _ _ n t C m hCne hd
    have hcode : IsErrorCorrectingCode (hammingMetric F n) C t :=
      ecc_of_min_dist (hammingMetric F n) C t hd
    let shift : (Fin n → F) → Equiv.Perm (Fin n → F) := fun x => Equiv.addLeft x
    let PiSet : Finset (Equiv.Perm (Fin n → F)) := Finset.univ.image shift
    have hinj : Function.Injective shift := by
      intro x y hxy
      have := congrArg (fun π : Equiv.Perm (Fin n → F) => π 0) hxy
      simpa [shift] using this
    have hPicard : PiSet.card = Fintype.card F ^ n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi_const]
    have htrans : IsTransitiveIsometries (hammingMetric F n) PiSet := by
      constructor
      · intro π hπ a b
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hπ
        change hammingDist (x + a) (x + b) = hammingDist a b
        simp [hammingDist, add_left_cancel_iff]
      · intro a b
        refine ⟨shift (b - a), Finset.mem_image_of_mem shift (Finset.mem_univ _), ?_⟩
        simp [shift]
    have hΓ : ∀ w b : Fin n → F, 1 ≤ (PiSet.filter (fun π => π w = b)).card := by
      intro w b
      refine Finset.card_pos.mpr ⟨shift (b - w), ?_⟩
      simp [PiSet, shift]
    obtain ⟨ss, rec, hss, _⟩ := prove_claim_10 (Fin n → F) (hammingMetric F n) C PiSet t 1 m
      hcode hCne htrans (by norm_num) hΓ
    have hlog : log2 (PiSet.card : ℝ) = (n : ℝ) * log2 (Fintype.card F : ℝ) := by
      rw [hPicard, Nat.cast_pow, log2_pow]
    rw [hlog, Nat.cast_one, log2_one] at hss
    have heq_m : m - (n : ℝ) * log2 (Fintype.card F : ℝ) + 0 + log2 (C.card : ℝ) =
        m - ((n : ℝ) * log2 (Fintype.card F : ℝ) - log2 (C.card : ℝ)) := by ring
    rw [heq_m] at hss
    exact ⟨Equiv.Perm (Fin n → F), inferInstance, ss, rec, hss⟩
  · intro F _ _ _ n t C m hd
    let k := Module.finrank F C
    have hfinQ : Module.finrank F ((Fin n → F) ⧸ C) = n - k := by
      have hadd := Submodule.finrank_quotient_add_finrank C
      rw [Module.finrank_pi, Fintype.card_fin] at hadd
      omega
    have hfinT : Module.finrank F (Fin (n - k) → F) = n - k := by
      rw [Module.finrank_pi, Fintype.card_fin]
    let eQ : ((Fin n → F) ⧸ C) ≃ₗ[F] (Fin (n - k) → F) :=
      LinearEquiv.ofFinrankEq _ _ (hfinQ.trans hfinT.symm)
    let syn : (Fin n → F) →ₗ[F] (Fin (n - k) → F) := eQ.toLinearMap.comp C.mkQ
    have hker : ∀ x : Fin n → F, syn x = 0 ↔ x ∈ C := by
      intro x
      simp [syn, eQ.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    let recFn : (Fin n → F) → (Fin (n - k) → F) → (Fin n → F) := fun w' s =>
      if h : ∃ e : Fin n → F, hammingNorm e ≤ t ∧ syn e = syn w' - s then w' - Classical.choose h
      else w'
    have hcorr : ∀ w w', (hammingMetric F n).dis w w' ≤ t → recFn w' (syn w) = w := by
      intro w w' hdis
      have hnorm : hammingNorm (w' - w) ≤ t := by
        have : hammingNorm (w' - w) = hammingDist w w' := by
          rw [hammingDist_comm]; unfold hammingNorm hammingDist; congr 1; ext i; simp [sub_eq_zero]
        rw [this]; exact hdis
      have hsyn : syn (w' - w) = syn w' - syn w := map_sub syn w' w
      have hex : ∃ e : Fin n → F, hammingNorm e ≤ t ∧ syn e = syn w' - syn w :=
        ⟨w' - w, hnorm, hsyn⟩
      have hch := Classical.choose_spec hex
      have heq : Classical.choose hex = w' - w := by
        by_contra hne
        have hmem : Classical.choose hex - (w' - w) ∈ C :=
          (hker _).mp (by rw [map_sub, hch.2, hsyn, sub_self])
        have hnz : Classical.choose hex - (w' - w) ≠ 0 := sub_ne_zero.mpr hne
        have hmin := hd _ hmem hnz
        have hle : hammingNorm (Classical.choose hex - (w' - w)) ≤
            hammingNorm (Classical.choose hex) + hammingNorm (w' - w) := by
          calc hammingNorm (Classical.choose hex - (w' - w))
              = hammingDist (Classical.choose hex) (w' - w) := by
                  unfold hammingNorm hammingDist; congr 1; ext i; simp [sub_eq_zero]
            _ ≤ hammingDist (Classical.choose hex) 0 + hammingDist 0 (w' - w) :=
                  hammingDist_triangle _ _ _
            _ = hammingNorm (Classical.choose hex) + hammingNorm (w' - w) := by
                  simp [hammingDist_comm]
        omega
      dsimp only [recFn]
      rw [dif_pos hex, heq]
      abel
    refine ⟨syn, recFn, ?_⟩
    have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hScard : ((Finset.univ.filter (fun s : Fin (n - k) → F =>
        ∃ w : Fin n → F, 0 < detKernel syn w s)).card : ℝ) ≤
        (2 : ℝ) ^ (((n - k : ℕ) : ℝ) * log2 (Fintype.card F : ℝ)) := by
      rw [show ((n - k : ℕ) : ℝ) * log2 (Fintype.card F : ℝ) = log2 ((Fintype.card F : ℝ) ^ (n - k))
          from (log2_pow _).symm, two_rpow_log2 (pow_pos hFpos _)]
      have hle : (Finset.univ.filter (fun s : Fin (n - k) → F =>
          ∃ w : Fin n → F, 0 < detKernel syn w s)).card ≤ Fintype.card (Fin (n - k) → F) :=
        Finset.card_le_univ _
      rw [Fintype.card_pi_const] at hle
      exact_mod_cast hle
    refine prove_claim_5 (Fin n → F) (Fin (n - k) → F) (hammingMetric F n)
      (detKernel syn) (fun w' s => detKernel (recFn w') s) t
      (((n - k : ℕ) : ℝ) * log2 (Fintype.card F : ℝ))
      (isKernel_detKernel syn) (isKernel2_detKernel recFn) ?_ hScard m
    intro w w' s hdis hpos
    have hs : s = syn w := by by_contra hne; simp [detKernel, hne] at hpos
    subst hs
    simp [detKernel, hcorr w w' hdis]

/-- Theorem 5.2 (thm:fe-upper): Average-case fuzzy extractors for Hamming distance. -/
def claim_14 : Prop :=
  ∀ (F : Type) [AddCommGroup F] [Fintype F] [DecidableEq F]
    (n t ℓ : ℕ) (C : Finset (Fin n → F)) (m ε : ℝ),
    C.Nonempty →
    (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ hammingDist c₁ c₂) →
    0 < ε →
    (ℓ : ℝ) ≤ m + log2 (C.card : ℝ) - (n : ℝ) * log2 (Fintype.card F : ℝ) - 2 * log2 (1 / ε) + 2 →
    ∃ (P : Type) (_ : Fintype P)
      (gen : (Fin n → F) → (Fin ℓ → Bool) × P → ℝ)
      (rep : (Fin n → F) → P → (Fin ℓ → Bool) → ℝ),
      IsAvgFuzzyExtractor (hammingMetric F n) ℓ gen rep m t ε

theorem prove_claim_14 : claim_14 := by
  intro F _ _ _ n t ℓ C m ε hCne hd hε hℓ
  obtain ⟨S, _, ss, rec, hss⟩ := prove_claim_13.1 F n t C m hCne hd
  let nb := Nat.clog 2 (Fintype.card (Fin n → F))
  have hcard : Fintype.card (Fin n → F) ≤ Fintype.card (Fin nb → Bool) := by
    rw [card_fin_bool]
    exact Nat.le_pow_clog (by norm_num) _
  let emb : (Fin n → F) ↪ (Fin nb → Bool) :=
    (Fintype.equivFin (Fin n → F)).toEmbedding.trans
      ((Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin (Fin nb → Bool)).symm.toEmbedding)
  obtain ⟨r, Hbits, hHbits⟩ := exists_universal_hash_bits nb ℓ
  let H : (Fin r → Bool) → (Fin n → F) → Fin ℓ → Bool := fun x w => Hbits x (emb w)
  have hH : IsUniversalHash H := ⟨hHbits.1, fun a b hab => hHbits.2 (emb a) (emb b) (emb.injective.ne hab)⟩
  have hℓ' : (ℓ : ℝ) ≤ (m - ((n : ℝ) * log2 (Fintype.card F : ℝ) - log2 (C.card : ℝ))) -
      2 * log2 (1 / ε) + 2 := by linarith
  exact ⟨S × (Fin r → Bool), inferInstance, _, _,
    avg_fe_from_universal (hammingMetric F n) ss rec H hss hH hε hℓ'⟩

/-! #### Helpers for Section 6 (Set Difference: Improved JS & PinSketch) -/

private lemma card_inter_of_symmDiff_le {U : Type} [DecidableEq U] {w w' : Finset U} {s t : ℕ}
    (hw : w.card = s) (hw' : w'.card = s) (hd : (symmDiff w w').card ≤ t) :
    2 * s ≤ 2 * (w ∩ w').card + t := by
  have h1 : (symmDiff w w').card + 2 * (w ∩ w').card = w.card + w'.card := by
    have hs : symmDiff w w' = (w \ w') ∪ (w' \ w) := rfl
    have hdisj : Disjoint (w \ w') (w' \ w) := Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
    rw [hs, Finset.card_union_of_disjoint hdisj]
    have ha := Finset.card_sdiff_add_card_inter w w'
    have hb := Finset.card_sdiff_add_card_inter w' w
    rw [Finset.inter_comm w' w] at hb
    omega
  omega

/-- Characteristic monic polynomial ∏_{x ∈ w} (X - C x). -/
noncomputable def jsCharPoly {F : Type} [Field F] [DecidableEq F] (w : Finset F) : Polynomial F :=
  ∏ x ∈ w, (Polynomial.X - Polynomial.C x)

/-- Improved JS sketch: the t coefficients of degrees s - 1 down to s - t. -/
noncomputable def jsSketch {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (w : {w : Finset F // w.card = s}) : Fin t → F :=
  fun j => (jsCharPoly w.val).coeff (s - 1 - j.val)

/-- High-degree polynomial reconstructed from the Improved JS sketch. -/
noncomputable def jsPHigh {F : Type} [Field F] (s t : ℕ) (a : Fin t → F) : Polynomial F :=
  Polynomial.X ^ s + ∑ j : Fin t, Polynomial.C (a j) * Polynomial.X ^ (s - 1 - j.val)

private lemma jsCharPoly_monic_deg {F : Type} [Field F] [DecidableEq F] (w : Finset F) :
    (jsCharPoly w).Monic ∧ (jsCharPoly w).natDegree = w.card := by
  unfold jsCharPoly
  constructor
  · exact Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
  · rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
    simp

private lemma poly_coeff_sum {F : Type} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  map_sum (Polynomial.lcoeff F j) f s

private lemma jsCharPoly_coeff_sub_pHigh {F : Type} [Field F] [DecidableEq F]
    {s t : ℕ} (hts : t ≤ s) (w : {w : Finset F // w.card = s}) (i : ℕ) (hi : s - t ≤ i) :
    (jsCharPoly w.val - jsPHigh s t (jsSketch s t w)).coeff i = 0 := by
  have ⟨hmon, hdeg⟩ := jsCharPoly_monic_deg w.val
  rw [w.property] at hdeg
  rw [Polynomial.coeff_sub]
  by_cases hgt : s < i
  · have h1 : (jsCharPoly w.val).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (jsPHigh s t (jsSketch s t w)).coeff i = 0 := by
      unfold jsPHigh
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
          poly_coeff_sum]
      exact Finset.sum_eq_zero (fun j _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])
    rw [h1, h2, sub_self]
  · by_cases heq : i = s
    · rw [heq]
      have h1 : (jsCharPoly w.val).coeff s = 1 := by
        have hlc : (jsCharPoly w.val).coeff (jsCharPoly w.val).natDegree = 1 := hmon.leadingCoeff
        rwa [hdeg] at hlc
      have h2 : (jsPHigh s t (jsSketch s t w)).coeff s = 1 := by
        unfold jsPHigh
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl, poly_coeff_sum]
        have hs0 : ∑ j : Fin t, (Polynomial.C (jsSketch s t w j) * Polynomial.X ^ (s - 1 - j.val)).coeff s = 0 :=
          Finset.sum_eq_zero (fun j _ => by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])
        rw [hs0, add_zero]
      rw [h1, h2, sub_self]
    · have hlt : i < s := by omega
      let j₀ : Fin t := ⟨s - 1 - i, by omega⟩
      have hji : s - 1 - j₀.val = i := by dsimp only [j₀]; omega
      have h2 : (jsPHigh s t (jsSketch s t w)).coeff i = (jsCharPoly w.val).coeff i := by
        unfold jsPHigh
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
            poly_coeff_sum, Finset.sum_eq_single j₀]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos hji.symm, mul_one]
          dsimp only [jsSketch]; rw [hji]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
          · ring
          · intro he; apply hne; apply Fin.ext; dsimp only [j₀]; omega
        · simp
      rw [h2, sub_self]

private lemma js_low_poly_unique {F : Type} [Field F] [DecidableEq F]
    {s t : ℕ} {w' : Finset F} (hw' : w'.card = s) {f : F → F}
    {q₁ q₂ : Polynomial F}
    (hq₁ : ∀ i, s - t ≤ i → q₁.coeff i = 0)
    (hq₂ : ∀ i, s - t ≤ i → q₂.coeff i = 0)
    (h1 : 2 * s ≤ 2 * (w'.filter (fun x => q₁.eval x = f x)).card + t)
    (h2 : 2 * s ≤ 2 * (w'.filter (fun x => q₂.eval x = f x)).card + t) :
    q₁ = q₂ := by
  by_contra hne
  have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (q₁ - q₂).natDegree < s - t := by
    by_contra hge
    push Not at hge
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    have hcoeff : (q₁ - q₂).coeff (q₁ - q₂).natDegree = 0 := by
      rw [Polynomial.coeff_sub, hq₁ _ hge, hq₂ _ hge, sub_self]
    exact hlc hcoeff
  let A₁ := w'.filter (fun x => q₁.eval x = f x)
  let A₂ := w'.filter (fun x => q₂.eval x = f x)
  have hcard_inter : s - t ≤ (A₁ ∩ A₂).card := by
    have hunion : (A₁ ∪ A₂).card ≤ s := by
      rw [← hw']
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hie := Finset.card_union_add_card_inter A₁ A₂
    have h1' : 2 * s ≤ 2 * A₁.card + t := h1
    have h2' : 2 * s ≤ 2 * A₂.card + t := h2
    omega
  have hsub_roots : A₁ ∩ A₂ ⊆ (q₁ - q₂).roots.toFinset := by
    intro x hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub]
    simp only [Finset.mem_inter, Finset.mem_filter, A₁, A₂] at hx
    rw [hx.1.2, hx.2.2, sub_self]
  have hrc : (A₁ ∩ A₂).card ≤ (q₁ - q₂).natDegree :=
    calc (A₁ ∩ A₂).card ≤ (q₁ - q₂).roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ (q₁ - q₂).roots.card := Multiset.toFinset_card_le _
      _ ≤ (q₁ - q₂).natDegree := Polynomial.card_roots' (q₁ - q₂)
  omega

private lemma jsCharPoly_roots {F : Type} [Field F] [DecidableEq F] (w : Finset F) :
    (jsCharPoly w).roots.toFinset = w := by
  ext x
  have hne : jsCharPoly w ≠ 0 := (jsCharPoly_monic_deg w).1.ne_zero
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨x, hx, rfl⟩

/-- Theorem 6.1 (lem:js-nice): Analysis of Improved Juels-Sudan secure sketch (info-theoretic core). -/
def claim_15 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (s t : ℕ) (m : ℝ),
    t ≤ s →
    ∃ (rec : {w : Finset F // w.card = s} → (Fin t → F) → {w : Finset F // w.card = s}),
      IsAvgSecureSketch (fixedSetDiffMetric F s)
        (detKernel (jsSketch s t))
        (fun w' a => detKernel (rec w') a)
        m (m - (t : ℝ) * log2 (Fintype.card F : ℝ)) t

theorem prove_claim_15 : claim_15 := by
  intro F _ _ _ s t m hts
  classical
  let goodQ (w' : {w : Finset F // w.card = s}) (a : Fin t → F) (q : Polynomial F) : Prop :=
    (∀ i, s - t ≤ i → q.coeff i = 0) ∧
    2 * s ≤ 2 * (w'.val.filter (fun x => q.eval x = -(jsPHigh s t a).eval x)).card + t
  let recFn : {w : Finset F // w.card = s} → (Fin t → F) → {w : Finset F // w.card = s} :=
    fun w' a =>
      if h : ∃ q : Polynomial F, goodQ w' a q ∧ ((jsPHigh s t a + q).roots.toFinset).card = s then
        ⟨(jsPHigh s t a + Classical.choose h).roots.toFinset, (Classical.choose_spec h).2⟩
      else w'
  have hcorr : ∀ w w' : {w : Finset F // w.card = s},
      (fixedSetDiffMetric F s).dis w w' ≤ t → recFn w' (jsSketch s t w) = w := by
    intro w w' hdis
    let q₀ := jsCharPoly w.val - jsPHigh s t (jsSketch s t w)
    have hq₀_deg : ∀ i, s - t ≤ i → q₀.coeff i = 0 :=
      fun i hi => jsCharPoly_coeff_sub_pHigh hts w i hi
    have hinter_sub : w.val ∩ w'.val ⊆
        w'.val.filter (fun x => q₀.eval x = -(jsPHigh s t (jsSketch s t w)).eval x) := by
      intro x hx
      simp only [Finset.mem_inter] at hx
      simp only [Finset.mem_filter]
      refine ⟨hx.2, ?_⟩
      have hev0 : (jsCharPoly w.val).eval x = 0 := by
        simp [jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hx.1]
      dsimp only [q₀]
      rw [Polynomial.eval_sub, hev0, zero_sub]
    have hq₀_card : 2 * s ≤
        2 * (w'.val.filter (fun x => q₀.eval x = -(jsPHigh s t (jsSketch s t w)).eval x)).card + t := by
      have h1 := card_inter_of_symmDiff_le w.property w'.property hdis
      have h2 := Finset.card_le_card hinter_sub
      omega
    have hsum_q₀ : jsPHigh s t (jsSketch s t w) + q₀ = jsCharPoly w.val := by
      dsimp only [q₀]; ring
    have hex : ∃ q : Polynomial F, goodQ w' (jsSketch s t w) q ∧
        ((jsPHigh s t (jsSketch s t w) + q).roots.toFinset).card = s :=
      ⟨q₀, ⟨hq₀_deg, hq₀_card⟩, by rw [hsum_q₀, jsCharPoly_roots, w.property]⟩
    have hch := Classical.choose_spec hex
    have heq_q : Classical.choose hex = q₀ :=
      js_low_poly_unique w'.property hch.1.1 hq₀_deg hch.1.2 hq₀_card
    apply Subtype.ext
    change (if h : ∃ q : Polynomial F, goodQ w' (jsSketch s t w) q ∧
      ((jsPHigh s t (jsSketch s t w) + q).roots.toFinset).card = s then
      ⟨(jsPHigh s t (jsSketch s t w) + Classical.choose h).roots.toFinset, (Classical.choose_spec h).2⟩
      else w').val = w.val
    rw [dif_pos hex]
    dsimp only
    rw [heq_q, hsum_q₀, jsCharPoly_roots]
  have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hScard : ((Finset.univ.filter (fun a : Fin t → F =>
      ∃ w : {w : Finset F // w.card = s}, 0 < detKernel (jsSketch s t) w a)).card : ℝ) ≤
      (2 : ℝ) ^ ((t : ℝ) * log2 (Fintype.card F : ℝ)) := by
    rw [show (t : ℝ) * log2 (Fintype.card F : ℝ) = log2 ((Fintype.card F : ℝ) ^ t) from (log2_pow _).symm,
        two_rpow_log2 (pow_pos hFpos t)]
    have hle := Finset.card_le_univ (Finset.univ.filter (fun a : Fin t → F =>
      ∃ w : {w : Finset F // w.card = s}, 0 < detKernel (jsSketch s t) w a))
    rw [Fintype.card_pi_const] at hle
    exact_mod_cast hle
  refine ⟨recFn, prove_claim_5 {w : Finset F // w.card = s} (Fin t → F)
    (fixedSetDiffMetric F s) (detKernel (jsSketch s t)) (fun w' a => detKernel (recFn w') a) t
    ((t : ℝ) * log2 (Fintype.card F : ℝ))
    (isKernel_detKernel _) (isKernel2_detKernel recFn) ?_ hScard m⟩
  intro w w' a hdis hpos
  have ha : a = jsSketch s t w := by by_contra hne; simp [detKernel, hne] at hpos
  subst ha
  simp [detKernel, hcorr w w' hdis]

/-- PinSketch syndrome: odd power sums (s_1, s_3, ..., s_{2t-1}) in GF(2^m). -/
def pinSketch (F : Type) [Field F] (t : ℕ) (w : Finset {x : F // x ≠ 0}) : Fin t → F :=
  fun j => ∑ x ∈ w, x.val ^ (2 * j.val + 1)

private lemma char2_sum_symmDiff {F : Type} [Field F] [DecidableEq F] [CharP F 2]
    {α : Type*} [DecidableEq α] (w w' : Finset α) (f : α → F) :
    (∑ x ∈ w', f x) - (∑ x ∈ w, f x) = ∑ x ∈ symmDiff w w', f x := by
  have hadd_self : ∀ z : F, z + z = 0 := fun z => by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc z + z = (2 : F) * z := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ z : F, -z = z := fun z => neg_eq_iff_add_eq_zero.mpr (hadd_self z)
  have hsplit_w : ∑ x ∈ w, f x = (∑ x ∈ w \ w', f x) + (∑ x ∈ w ∩ w', f x) := by
    have h1 := (Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := w) (s₂ := w'))).symm
    rw [show w \ (w ∩ w') = w \ w' by ext x; simp [Finset.mem_sdiff, Finset.mem_inter]] at h1
    exact h1
  have hsplit_w' : ∑ x ∈ w', f x = (∑ x ∈ w' \ w, f x) + (∑ x ∈ w ∩ w', f x) := by
    have h1 := (Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := w) (s₂ := w'))).symm
    rw [show w' \ (w ∩ w') = w' \ w by ext x; simp [Finset.mem_sdiff, Finset.mem_inter, and_comm]] at h1
    exact h1
  have hdisj : Disjoint (w \ w') (w' \ w) := Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
  rw [show symmDiff w w' = (w \ w') ∪ (w' \ w) from rfl,
      Finset.sum_union hdisj, hsplit_w, hsplit_w']
  have hneg_sum : -(∑ x ∈ w \ w', f x) = ∑ x ∈ w \ w', f x := hneg _
  calc (∑ x ∈ w' \ w, f x) + (∑ x ∈ w ∩ w', f x) - ((∑ x ∈ w \ w', f x) + (∑ x ∈ w ∩ w', f x))
      = (∑ x ∈ w' \ w, f x) + (-(∑ x ∈ w \ w', f x)) := by ring
    _ = (∑ x ∈ w' \ w, f x) + (∑ x ∈ w \ w', f x) := by rw [hneg_sum]
    _ = (∑ x ∈ w \ w', f x) + (∑ x ∈ w' \ w, f x) := add_comm _ _

private lemma pinSketch_unique {F : Type} [Field F] [DecidableEq F] [CharP F 2] {t : ℕ}
    {d₁ d₂ : Finset {x : F // x ≠ 0}} (hd₁ : d₁.card ≤ t) (hd₂ : d₂.card ≤ t)
    (heq : ∀ j : Fin t, ∑ x ∈ d₁, x.val ^ (2 * j.val + 1) = ∑ x ∈ d₂, x.val ^ (2 * j.val + 1)) :
    d₁ = d₂ := by
  let e := symmDiff d₁ d₂
  have he_card : e.card ≤ 2 * t := by
    have hsub : e ⊆ d₁ ∪ d₂ := by
      intro x hx; simp only [e, Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    calc e.card ≤ (d₁ ∪ d₂).card := Finset.card_le_card hsub
      _ ≤ d₁.card + d₂.card := Finset.card_union_le d₁ d₂
      _ ≤ 2 * t := by omega
  have he_zero : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * t → ∑ x ∈ e, x.val ^ i = 0 := by
    intro i hi1 hit
    induction i using Nat.strongRecOn with
    | ind k ih =>
      by_cases hodd : k % 2 = 1
      · let j : Fin t := ⟨k / 2, by omega⟩
        have hk : 2 * j.val + 1 = k := by dsimp only [j]; omega
        have hdiff : ∑ x ∈ e, x.val ^ k = (∑ x ∈ d₂, x.val ^ k) - (∑ x ∈ d₁, x.val ^ k) :=
          (char2_sum_symmDiff d₁ d₂ (fun x => x.val ^ k)).symm
        rw [hdiff, ← hk, heq j, sub_self]
      · have hk2 : k = 2 * (k / 2) := by omega
        have hhalf := ih (k / 2) (by omega) (by omega) (by omega)
        have hfrob : ∑ x ∈ e, x.val ^ k = (∑ x ∈ e, x.val ^ (k / 2)) ^ 2 := by
          have hpow : (∑ x ∈ e, x.val ^ (k / 2)) ^ 2 = ∑ x ∈ e, (x.val ^ (k / 2)) ^ 2 := by
            have hms := map_sum (frobenius F 2) (fun x : {x : F // x ≠ 0} => x.val ^ (k / 2)) e
            simp only [frobenius_def] at hms
            exact hms
          rw [hpow]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← pow_mul, mul_comm (k / 2) 2, ← hk2]
        rw [hfrob, hhalf, zero_pow (by norm_num)]
  by_contra hne
  have hne_e : e.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; exact hne (symmDiff_eq_bot.mp (by rwa [Finset.bot_eq_empty]))
  let r := e.card
  have hr_pos : 0 < r := hne_e.card_pos
  let equiv := e.equivFin.symm
  let a : Fin r → F := fun j => (equiv j).val.val
  have ha_inj : Function.Injective a := by
    intro j₁ j₂ h
    apply equiv.injective
    apply Subtype.ext; apply Subtype.ext
    exact h
  have ha_nz : ∀ j : Fin r, a j ≠ 0 := fun j => (equiv j).val.property
  have hmv : (Matrix.vandermonde a).transpose.mulVec a = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin r, a j ^ i.val * a j = ∑ x ∈ e, x.val ^ (i.val + 1) := by
      have h1 : ∑ j : Fin r, a j ^ i.val * a j = ∑ j : Fin r, (equiv j).val.val ^ (i.val + 1) :=
        Finset.sum_congr rfl (fun j _ => by dsimp only [a]; rw [pow_succ])
      rw [h1]
      exact (Fintype.sum_equiv equiv (fun j => (equiv j).val.val ^ (i.val + 1))
        (fun x : e => x.val.val ^ (i.val + 1)) (fun _ => rfl)).trans
        (Finset.sum_coe_sort e (fun x => x.val ^ (i.val + 1)))
    rw [hsum]
    exact he_zero (i.val + 1) (by omega) (by omega)
  have hdet_ne : (Matrix.vandermonde a).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Finset.prod_ne_zero_iff.mpr (fun j hj => by
        rw [Finset.mem_Ioi] at hj
        exact sub_ne_zero.mpr (ha_inj.ne (ne_of_gt hj))))
  have ha_zero : a = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmv
  exact ha_nz ⟨0, hr_pos⟩ (congrFun ha_zero ⟨0, hr_pos⟩)

/-- Theorem 6.3 (thm:bch): PinSketch average-case secure sketch for set difference (info-theoretic core). -/
def claim_16 : Prop :=
  ∀ (mBits t : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
    Fintype.card F = 2 ^ mBits →
    ∀ m : ℝ,
      ∃ (rec : Finset {x : F // x ≠ 0} → (Fin t → F) → Finset {x : F // x ≠ 0}),
        IsAvgSecureSketch (setDiffMetric {x : F // x ≠ 0})
          (detKernel (pinSketch F t))
          (fun w' s => detKernel (rec w') s)
          m (m - (t : ℝ) * log2 (Fintype.card F : ℝ)) t

theorem prove_claim_16 : claim_16 := by
  intro mBits t F _ _ _ _ hcard m
  let recFn : Finset {x : F // x ≠ 0} → (Fin t → F) → Finset {x : F // x ≠ 0} := fun w' s =>
    if h : ∃ d : Finset {x : F // x ≠ 0}, d.card ≤ t ∧
        ∀ j : Fin t, ∑ x ∈ d, x.val ^ (2 * j.val + 1) = pinSketch F t w' j - s j then
      symmDiff w' (Classical.choose h)
    else w'
  have hcorr : ∀ w w' : Finset {x : F // x ≠ 0},
      (setDiffMetric {x : F // x ≠ 0}).dis w w' ≤ t → recFn w' (pinSketch F t w) = w := by
    intro w w' hdis
    have hsy : ∀ j : Fin t,
        ∑ x ∈ symmDiff w w', x.val ^ (2 * j.val + 1) = pinSketch F t w' j - pinSketch F t w j :=
      fun j => (char2_sum_symmDiff w w' (fun x => x.val ^ (2 * j.val + 1))).symm
    have hex : ∃ d : Finset {x : F // x ≠ 0}, d.card ≤ t ∧
        ∀ j : Fin t, ∑ x ∈ d, x.val ^ (2 * j.val + 1) = pinSketch F t w' j - pinSketch F t w j :=
      ⟨symmDiff w w', hdis, hsy⟩
    have hch := Classical.choose_spec hex
    have hd_eq : Classical.choose hex = symmDiff w w' :=
      pinSketch_unique hch.1 hdis (fun j => (hch.2 j).trans (hsy j).symm)
    dsimp only [recFn]
    rw [dif_pos hex, hd_eq]
    ext x
    simp only [Finset.mem_symmDiff]
    tauto
  have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hScard : ((Finset.univ.filter (fun s : Fin t → F =>
      ∃ w : Finset {x : F // x ≠ 0}, 0 < detKernel (pinSketch F t) w s)).card : ℝ) ≤
      (2 : ℝ) ^ ((t : ℝ) * log2 (Fintype.card F : ℝ)) := by
    rw [show (t : ℝ) * log2 (Fintype.card F : ℝ) = log2 ((Fintype.card F : ℝ) ^ t) from (log2_pow _).symm,
        two_rpow_log2 (pow_pos hFpos t)]
    have hle := Finset.card_le_univ (Finset.univ.filter (fun s : Fin t → F =>
      ∃ w : Finset {x : F // x ≠ 0}, 0 < detKernel (pinSketch F t) w s))
    rw [Fintype.card_pi_const] at hle
    exact_mod_cast hle
  refine ⟨recFn, prove_claim_5 (Finset {x : F // x ≠ 0}) (Fin t → F)
    (setDiffMetric {x : F // x ≠ 0}) (detKernel (pinSketch F t)) (fun w' s => detKernel (recFn w') s) t
    ((t : ℝ) * log2 (Fintype.card F : ℝ))
    (isKernel_detKernel _) (isKernel2_detKernel recFn) ?_ hScard m⟩
  intro w w' s hdis hpos
  have hs : s = pinSketch F t w := by by_contra hne; simp [detKernel, hne] at hpos
  subst hs
  simp [detKernel, hcorr w w' hdis]

/-! #### Helpers for Section 7 (Edit Distance & Shingling) -/

/-- The c-shingling set of all contiguous length-c substrings of w. -/
def shingles {F : Type} [DecidableEq F] (c : ℕ) (w : List F) : Finset (Fin c → F) :=
  if h : c ≤ w.length then
    (Finset.univ : Finset (Fin (w.length - c + 1))).image (fun i j => w[i.val + j.val]'(by omega))
  else ∅

private lemma shingles_card_le {F : Type} [DecidableEq F] (c : ℕ) (w : List F) :
    (shingles c w).card ≤ w.length - c + 1 := by
  unfold shingles
  split_ifs with h
  · exact le_trans Finset.card_image_le (by simp)
  · simp

private lemma shingles_ins_symmDiff_le {F : Type} [DecidableEq F] (c : ℕ) (hc : 0 < c)
    (l r : List F) (a : F) :
    (symmDiff (shingles c (l ++ r)) (shingles c (l ++ a :: r))).card ≤ 2 * c - 1 := by
  let u := l ++ r
  let v := l ++ a :: r
  have hlen_u : u.length = l.length + r.length := List.length_append
  have hlen_v : v.length = l.length + r.length + 1 := by simp [v, List.length_append]; omega
  have hu_sub : (shingles c u \ shingles c v).card ≤ c - 1 := by
    by_cases hcu : c ≤ u.length
    · have hcv : c ≤ v.length := by omega
      let bad : Finset (Fin (u.length - c + 1)) :=
        Finset.univ.filter (fun i => i.val < l.length ∧ l.length < i.val + c)
      have hsub : shingles c u \ shingles c v ⊆
          bad.image (fun i j => u[i.val + j.val]'(by omega)) := by
        intro s hs
        simp only [Finset.mem_sdiff, shingles, hcu, hcv, ↓reduceDIte, Finset.mem_image,
          Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨⟨i, rfl⟩, hnot⟩ := hs
        refine ⟨i, ?_, rfl⟩
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnb
        apply hnot
        by_cases hleft : i.val + c ≤ l.length
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          funext j
          have hj1 : i.val + j.val < l.length := by omega
          simp [u, v, List.getElem_append_left hj1]
        · have hright : l.length ≤ i.val := by omega
          refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
          funext j
          have hj1 : l.length ≤ i.val + j.val := by omega
          have hj2 : l.length ≤ i.val + 1 + j.val := by omega
          simp only [u, v, List.getElem_append_right hj1, List.getElem_append_right hj2]
          have hidx : i.val + 1 + j.val - l.length = (i.val + j.val - l.length) + 1 := by omega
          simp [hidx]
      have hbad_card : bad.card ≤ c - 1 := by
        let f : Fin (u.length - c + 1) → ℕ := fun i => l.length - i.val
        have hmaps : ∀ i ∈ bad, f i ∈ Finset.Ico 1 c := by
          intro i hi; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_Ico, f]; omega
        have hinj : Set.InjOn f bad := by
          intro i₁ hi₁ i₂ hi₂ heq
          simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hval : l.length - i₁.val = l.length - i₂.val := heq
          have h1 : i₁.val ≤ l.length := by omega
          have h2 : i₂.val ≤ l.length := by omega
          exact Fin.ext (by omega)
        calc bad.card ≤ (Finset.Ico 1 c).card := Finset.card_le_card_of_injOn f hmaps hinj
          _ = c - 1 := by simp
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hbad_card)
    · simp [shingles, hcu]
  have hv_sub : (shingles c v \ shingles c u).card ≤ c := by
    by_cases hcv : c ≤ v.length
    · let bad : Finset (Fin (v.length - c + 1)) :=
        Finset.univ.filter (fun i => i.val ≤ l.length ∧ l.length < i.val + c)
      have hsub : shingles c v \ shingles c u ⊆
          bad.image (fun i j => v[i.val + j.val]'(by omega)) := by
        intro s hs
        simp only [Finset.mem_sdiff, shingles, hcv, ↓reduceDIte, Finset.mem_image,
          Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨⟨i, rfl⟩, hnot⟩ := hs
        refine ⟨i, ?_, rfl⟩
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnb
        apply hnot
        have hcu : c ≤ u.length := by omega
        simp only [hcu, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        by_cases hleft : i.val + c ≤ l.length
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          funext j
          have hj1 : i.val + j.val < l.length := by omega
          simp [u, v, List.getElem_append_left hj1]
        · have hright : l.length + 1 ≤ i.val := by omega
          refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
          funext j
          have hj1 : l.length ≤ i.val - 1 + j.val := by omega
          have hj2 : l.length ≤ i.val + j.val := by omega
          simp only [u, v, List.getElem_append_right hj1, List.getElem_append_right hj2]
          have hidx : i.val + j.val - l.length = (i.val - 1 + j.val - l.length) + 1 := by omega
          simp [hidx]
      have hbad_card : bad.card ≤ c := by
        let f : Fin (v.length - c + 1) → ℕ := fun i => l.length - i.val
        have hmaps : ∀ i ∈ bad, f i ∈ Finset.range c := by
          intro i hi; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range, f]; omega
        have hinj : Set.InjOn f bad := by
          intro i₁ hi₁ i₂ hi₂ heq
          simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hval : l.length - i₁.val = l.length - i₂.val := heq
          have h1 : i₁.val ≤ l.length := by omega
          have h2 : i₂.val ≤ l.length := by omega
          exact Fin.ext (by omega)
        calc bad.card ≤ (Finset.range c).card := Finset.card_le_card_of_injOn f hmaps hinj
          _ = c := Finset.card_range c
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hbad_card)
    · simp [shingles, hcv]
  have hsd : (symmDiff (shingles c u) (shingles c v)).card ≤
      (shingles c u \ shingles c v).card + (shingles c v \ shingles c u).card :=
    Finset.card_union_le _ _
  have h1 : (shingles c u \ shingles c v).card ≤ c - 1 := hu_sub
  have h2 : (shingles c v \ shingles c u).card ≤ c := hv_sub
  exact le_trans hsd (by omega)

private lemma shingles_editDist_le {F : Type} [DecidableEq F] (c : ℕ) (hc : 0 < c)
    {u v : List F} :
    (symmDiff (shingles c u) (shingles c v)).card ≤ (2 * c - 1) * editDist u v := by
  have hmem := editDist_mem u v
  generalize hk : editDist u v = k at hmem
  clear hk
  induction hmem with
  | zero w => simp
  | @step k x y z hs _ ih =>
    have hstep : ∀ {a b : List F}, EditStep a b →
        (symmDiff (shingles c a) (shingles c b)).card ≤ 2 * c - 1 := by
      intro a b h
      cases h with
      | ins l r ch => exact shingles_ins_symmDiff_le c hc l r ch
      | del l r ch => rw [symmDiff_comm]; exact shingles_ins_symmDiff_le c hc l r ch
    have hst : (symmDiff (shingles c x) (shingles c y)).card ≤ 2 * c - 1 := hstep hs
    have htri := (setDiffMetric (Fin c → F)).dis_triangle (shingles c x) (shingles c y) (shingles c z)
    change (symmDiff (shingles c x) (shingles c z)).card ≤
      (symmDiff (shingles c x) (shingles c y)).card + (symmDiff (shingles c y) (shingles c z)).card at htri
    calc (symmDiff (shingles c x) (shingles c z)).card
        ≤ (2 * c - 1) + (2 * c - 1) * k := by omega
      _ = (2 * c - 1) * (k + 1) := by ring

private lemma shingles_recovery_exists {F : Type} [Fintype F] [DecidableEq F]
    {n c : ℕ} (hc : 0 < c) (hcn : c ≤ n) :
    ∃ (G : Type) (_ : Fintype G) (g : (Fin n → F) → G),
      Fintype.card G = (n - c + 1) ^ ((n + c - 1) / c) ∧
      (∀ w w' : Fin n → F,
        shingles c (List.ofFn w) = shingles c (List.ofFn w') → g w = g w' → w = w') := by
  let q := (n + c - 1) / c
  have hq_pos : 0 < q := Nat.div_pos (by omega) hc
  have hqc_ge : n ≤ q * c := by
    have h := Nat.div_add_mod (n + c - 1) c
    have hmod : (n + c - 1) % c < c := Nat.mod_lt _ hc
    have hqdef : q = (n + c - 1) / c := rfl
    rw [hqdef]; rw [Nat.mul_comm c ((n + c - 1) / c)] at h; omega
  have hqm1_lt : (q - 1) * c < n := by
    have h := Nat.div_mul_le_self (n + c - 1) c
    have hqdef : q = (n + c - 1) / c := rfl
    rw [hqdef] at hq_pos ⊢
    have : ((n + c - 1) / c - 1) * c + c = (n + c - 1) / c * c := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    omega
  let startPos : Fin q → ℕ := fun j => if j.val + 1 < q then j.val * c else n - c
  have hstart_le : ∀ j : Fin q, startPos j + c ≤ n := by
    intro j; dsimp only [startPos]; split_ifs with hj
    · have : (j.val + 1) * c ≤ (q - 1) * c := Nat.mul_le_mul_right c (by omega)
      nlinarith
    · omega
  let block : (Fin n → F) → Fin q → (Fin c → F) :=
    fun w j k => w ⟨startPos j + k.val, by have := hstart_le j; omega⟩
  have hblock_mem : ∀ w j, block w j ∈ shingles c (List.ofFn w) := by
    intro w j
    have hlen : (List.ofFn w).length = n := List.length_ofFn
    unfold shingles
    rw [dif_pos (by omega : c ≤ (List.ofFn w).length)]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨startPos j, by have := hstart_le j; omega⟩, ?_⟩
    funext k
    simp [block, List.getElem_ofFn]
  have hblock_det : ∀ w w', (∀ j, block w j = block w' j) → w = w' := by
    intro w w' hbw
    funext p
    by_cases hlt : p.val < (q - 1) * c
    · let j : Fin q := ⟨p.val / c, by
        have : p.val / c < q - 1 := Nat.div_lt_of_lt_mul (by linarith)
        omega⟩
      let k : Fin c := ⟨p.val % c, Nat.mod_lt p.val hc⟩
      have hpos : startPos j + k.val = p.val := by
        dsimp only [startPos, j, k]
        rw [if_pos (by
          have : p.val / c < q - 1 := Nat.div_lt_of_lt_mul (by linarith)
          omega)]
        have := Nat.div_add_mod p.val c; linarith
      have hj := congrFun (hbw j) k
      dsimp only [block] at hj
      have hfin : (⟨startPos j + k.val, by have := hstart_le j; omega⟩ : Fin n) = p := Fin.ext hpos
      simpa [hfin] using hj
    · let j : Fin q := ⟨q - 1, by omega⟩
      let k : Fin c := ⟨p.val - (n - c), by omega⟩
      have hpos : startPos j + k.val = p.val := by
        dsimp only [startPos, j, k]
        rw [if_neg (by omega)]
        have hpn : n - c ≤ p.val := by
          have hq1 : n ≤ (q - 1) * c + c := by
            have : (q - 1) * c + c = q * c := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
            omega
          omega
        omega
      have hj := congrFun (hbw j) k
      dsimp only [block] at hj
      have hfin : (⟨startPos j + k.val, by have := hstart_le j; omega⟩ : Fin n) = p := Fin.ext hpos
      simpa [hfin] using hj
  let G := Fin q → Fin (n - c + 1)
  let ord : (Fin c → F) ≃ Fin (Fintype.card (Fin c → F)) := Fintype.equivFin _
  let g : (Fin n → F) → G := fun w j =>
    ⟨(shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j)) |>.card, by
      have hss : (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j)) ⊂
          shingles c (List.ofFn w) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have hb : block w j ∈ (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j)) := by
          rw [heq]; exact hblock_mem w j
        exact lt_irrefl _ (Finset.mem_filter.mp hb).2
      have hlt := Finset.card_lt_card hss
      have hle := shingles_card_le c (List.ofFn w)
      rw [List.length_ofFn] at hle
      omega⟩
  refine ⟨G, inferInstance, g, by simp [G, q], ?_⟩
  intro w w' hsh hg
  apply hblock_det w w'
  intro j
  have hcard_eq :
      ((shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j))).card =
      ((shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w' j))).card := by
    have := congrArg Fin.val (congrFun hg j)
    dsimp only [g] at this
    rw [← hsh] at this
    exact this
  have h1 := hblock_mem w j
  have h2 := hblock_mem w' j
  rw [← hsh] at h2
  have hord_eq : ord (block w j) = ord (block w' j) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j)) ⊂
          (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w' j)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, lt_trans hs.2 hlt⟩
        · have hm : block w j ∈ (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j)) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨h1, hlt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp hm).2
      exact absurd hcard_eq (ne_of_lt (Finset.card_lt_card hss))
    · have hss : (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w' j)) ⊂
          (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w j)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, lt_trans hs.2 hgt⟩
        · have hm : block w' j ∈ (shingles c (List.ofFn w)).filter (fun s => ord s < ord (block w' j)) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨h2, hgt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp hm).2
      exact absurd hcard_eq (ne_of_gt (Finset.card_lt_card hss))
  exact ord.injective hord_eq

private lemma nat_ceil_div_eq (n c : ℕ) (hc : 0 < c) :
    Nat.ceil ((n : ℝ) / (c : ℝ)) = (n + c - 1) / c := by
  have hcr : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hcr]
    have h := Nat.div_add_mod (n + c - 1) c
    have hm := Nat.mod_lt (n + c - 1) hc
    rw [Nat.mul_comm c ((n + c - 1) / c)] at h
    have hnat : n ≤ (n + c - 1) / c * c := by omega
    exact_mod_cast hnat
  · by_cases hn : n = 0
    · subst hn; simp only [Nat.zero_add, Nat.cast_zero, zero_div, Nat.ceil_zero]
      exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
    · rw [Nat.div_le_iff_le_mul_add_pred hc]
      have h : n ≤ Nat.ceil ((n : ℝ) / (c : ℝ)) * c := by
        have h1 : (n : ℝ) / (c : ℝ) ≤ (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) := Nat.le_ceil _
        rw [div_le_iff₀ hcr] at h1
        exact_mod_cast h1
      have hc1 : 1 ≤ c := hc
      have h2 : Nat.ceil ((n : ℝ) / (c : ℝ)) * c = c * Nat.ceil ((n : ℝ) / (c : ℝ)) := Nat.mul_comm _ _
      omega

/-- Lemma 7.3 (lem:edit): c-shingling is a biometric embedding with recovery info and average-case min-entropy loss. -/
def claim_17 : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (n c t₁ : ℕ) (m₁ : ℝ),
    0 < c → c ≤ n →
    let loss := (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ)
    (∃ (G : Type) (_ : Fintype G) (g : (Fin n → F) → G),
      IsBiometricEmbeddingWithRec (editMetric F n) (setDiffMetric (Fin c → F))
        (fun w => shingles c (List.ofFn w)) g t₁ ((2 * c - 1) * t₁) loss) ∧
    IsAvgBiometricEmbedding (editMetric F n) (setDiffMetric (Fin c → F))
      (fun w => shingles c (List.ofFn w)) t₁ ((2 * c - 1) * t₁) m₁ (m₁ - loss)

theorem prove_claim_17 : claim_17 := by
  intro F _ _ n c t₁ m₁ hc hcn
  have hq : Nat.ceil ((n : ℝ) / (c : ℝ)) = (n + c - 1) / c := nat_ceil_div_eq n c hc
  obtain ⟨G, _, g, hGcard, hinj⟩ := shingles_recovery_exists (F := F) hc hcn
  have hdist : ∀ w w' : Fin n → F,
      (editMetric F n).dis w w' ≤ t₁ →
      (setDiffMetric (Fin c → F)).dis (shingles c (List.ofFn w)) (shingles c (List.ofFn w')) ≤
        (2 * c - 1) * t₁ := by
    intro w w' hd
    exact le_trans (shingles_editDist_le c hc) (Nat.mul_le_mul_left _ hd)
  have hGbound : (Fintype.card G : ℝ) ≤
      (2 : ℝ) ^ ((Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ)) := by
    rw [hGcard, hq, ← log2_pow, two_rpow_log2 (pow_pos (Nat.cast_pos.mpr (by omega)) _)]
    exact_mod_cast le_refl _
  refine ⟨⟨G, inferInstance, g, hdist, hGbound, hinj⟩, ⟨hdist, ?_⟩⟩
  intro I _ pWI hp hm
  classical
  let f : (Fin n → F) → Finset (Fin c → F) := fun w => shingles c (List.ofFn w)
  let pWGI : ((Fin n → F) × G) × I → ℝ := fun wgi => if wgi.1.2 = g wgi.1.1 then pWI (wgi.1.1, wgi.2) else 0
  have hpWGI : IsProb pWGI := by
    refine ⟨fun x => by dsimp only [pWGI]; split_ifs; exact hp.1 _; rfl, ?_⟩
    rw [Fintype.sum_prod_type]
    calc ∑ wg : (Fin n → F) × G, ∑ i : I, pWGI (wg, i)
        = ∑ w : Fin n → F, ∑ r : G, ∑ i : I, (if r = g w then pWI (w, i) else 0) :=
            Fintype.sum_prod_type _
      _ = ∑ w : Fin n → F, ∑ i : I, ∑ r : G, (if r = g w then pWI (w, i) else 0) :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
      _ = ∑ w : Fin n → F, ∑ i : I, pWI (w, i) := by simp
      _ = 1 := by rw [← Fintype.sum_prod_type]; exact hp.2
  have hH_WGI : avgMinEntropy pWGI = avgMinEntropy pWI := by
    unfold avgMinEntropy avgPred
    congr 2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    apply le_antisymm
    · by_cases h1 : (Finset.univ : Finset ((Fin n → F) × G)).Nonempty
      · have h2 : (Finset.univ : Finset (Fin n → F)).Nonempty := by
          obtain ⟨wg, _⟩ := h1; exact ⟨wg.1, Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte]
        refine Finset.sup'_le h1 _ (fun wg _ => ?_)
        dsimp only [pWGI]; split_ifs
        · exact Finset.le_sup' (fun w => pWI (w, i)) (Finset.mem_univ wg.1)
        · obtain ⟨w, hw⟩ := h2; exact le_trans (hp.1 (w, i)) (Finset.le_sup' (fun w => pWI (w, i)) hw)
      · have h2 : ¬ (Finset.univ : Finset (Fin n → F)).Nonempty := by
          intro ⟨w, _⟩; exact h1 ⟨(w, g w), Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte, le_refl]
    · by_cases h1 : (Finset.univ : Finset (Fin n → F)).Nonempty
      · have h2 : (Finset.univ : Finset ((Fin n → F) × G)).Nonempty := by
          obtain ⟨w, _⟩ := h1; exact ⟨(w, g w), Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte]
        refine Finset.sup'_le h1 _ (fun w _ => ?_)
        have : pWI (w, i) = pWGI ((w, g w), i) := by simp [pWGI]
        rw [this]; exact Finset.le_sup' (fun wg => pWGI (wg, i)) (Finset.mem_univ (w, g w))
      · have h2 : ¬ (Finset.univ : Finset ((Fin n → F) × G)).Nonempty := by
          intro ⟨wg, _⟩; exact h1 ⟨wg.1, Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte, le_refl]
  have hch := (avgMinEntropy_chain_rule pWGI hpWGI hGbound).1
  rw [hH_WGI] at hch
  let pFG : Finset (Fin c → F) × (G × I) → ℝ :=
    fun ygi => ∑ w : Fin n → F, if f w = ygi.1 then pWGI ((w, ygi.2.1), ygi.2.2) else 0
  have hpFG : IsProb pFG := by
    refine ⟨fun ygi => Finset.sum_nonneg (fun w _ => by split_ifs; exact hpWGI.1 _; rfl), ?_⟩
    rw [Fintype.sum_prod_type_right]
    calc ∑ gi : G × I, ∑ y, ∑ w, (if f w = y then pWGI ((w, gi.1), gi.2) else 0)
        = ∑ gi : G × I, ∑ w, ∑ y, (if f w = y then pWGI ((w, gi.1), gi.2) else 0) :=
            Finset.sum_congr rfl (fun gi _ => Finset.sum_comm)
      _ = ∑ gi : G × I, ∑ w, pWGI ((w, gi.1), gi.2) := by simp
      _ = 1 := by
            have hsw := (Fintype.sum_prod_type_right (fun x : (Fin n → F) × (G × I) => pWGI ((x.1, x.2.1), x.2.2))).symm
            rw [hsw]
            let e : (Fin n → F) × (G × I) ≃ ((Fin n → F) × G) × I := (Equiv.prodAssoc _ _ _).symm
            exact (Fintype.sum_equiv e _ pWGI (fun _ => rfl)).trans hpWGI.2
  have hH_FG : avgMinEntropy pFG =
      avgMinEntropy (fun (x : (Fin n → F) × (G × I)) => pWGI ((x.1, x.2.1), x.2.2)) := by
    unfold avgMinEntropy avgPred
    congr 2
    refine Finset.sum_congr rfl (fun gi _ => ?_)
    apply le_antisymm
    · unfold maxProb
      split_ifs with h1 h2
      · refine Finset.sup'_le h1 _ (fun y _ => ?_)
        by_cases hex : ∃ w₀ : Fin n → F, f w₀ = y ∧ g w₀ = gi.1
        · obtain ⟨w₀, hf0, hg0⟩ := hex
          have hs : pFG (y, gi) = pWGI ((w₀, gi.1), gi.2) := by
            dsimp only [pFG]
            rw [Finset.sum_eq_single w₀]
            · simp [hf0]
            · intro w _ hne
              by_cases hf : f w = y
              · simp only [hf, ↓reduceIte, pWGI]
                have hng : gi.1 ≠ g w := fun he =>
                  hne (hinj w w₀ (hf.trans hf0.symm) (he.symm.trans hg0.symm))
                simp [hng]
              · simp [hf]
            · simp
          rw [hs]; exact Finset.le_sup' (fun w => pWGI ((w, gi.1), gi.2)) (Finset.mem_univ w₀)
        · push Not at hex
          have hs : pFG (y, gi) = 0 := Finset.sum_eq_zero (fun w _ => by
            by_cases hf : f w = y
            · simp [hf, pWGI, Ne.symm (hex w hf)]
            · simp [hf])
          rw [hs]; obtain ⟨w, hw⟩ := h2
          exact le_trans (hpWGI.1 _) (Finset.le_sup' (fun w => pWGI ((w, gi.1), gi.2)) hw)
      · exact Finset.sup'_le h1 _ (fun y _ =>
          le_of_eq (Finset.sum_eq_zero (fun w _ => by exfalso; exact h2 ⟨w, Finset.mem_univ w⟩)))
      · obtain ⟨w, _⟩ := isProb_nonempty hp; exact absurd ⟨f w.1, Finset.mem_univ _⟩ h1
      · rfl
    · by_cases h1 : (Finset.univ : Finset (Fin n → F)).Nonempty
      · have h2 : (Finset.univ : Finset (Finset (Fin c → F))).Nonempty := by
          obtain ⟨w, _⟩ := h1; exact ⟨f w, Finset.mem_univ _⟩
        simp only [maxProb, h1, h2, ↓reduceDIte]
        refine Finset.sup'_le h1 _ (fun w _ => ?_)
        have hle : pWGI ((w, gi.1), gi.2) ≤ pFG (f w, gi) := by
          calc pWGI ((w, gi.1), gi.2) = (if f w = f w then pWGI ((w, gi.1), gi.2) else 0) := by simp
            _ ≤ pFG (f w, gi) := Finset.single_le_sum
                (f := fun w' => if f w' = f w then pWGI ((w', gi.1), gi.2) else 0)
                (fun w' _ => by split_ifs; exact hpWGI.1 _; rfl) (Finset.mem_univ w)
        exact le_trans hle (Finset.le_sup' (fun y => pFG (y, gi)) (Finset.mem_univ (f w)))
      · exfalso; obtain ⟨w, _⟩ := isProb_nonempty hp; exact h1 ⟨w.1, Finset.mem_univ _⟩
  let pF : Finset (Fin c → F) × I → ℝ := fun yi => ∑ w, if f w = yi.1 then pWI (w, yi.2) else 0
  have hpF : IsProb pF := by
    refine ⟨fun yi => Finset.sum_nonneg (fun w _ => by split_ifs; exact hp.1 _; rfl), ?_⟩
    rw [Fintype.sum_prod_type_right]
    calc ∑ i : I, ∑ y, ∑ w, (if f w = y then pWI (w, i) else 0)
        = ∑ i : I, ∑ w, ∑ y, (if f w = y then pWI (w, i) else 0) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = 1 := by simp [← Fintype.sum_prod_type_right, hp.2]
  have hdrop : avgMinEntropy pFG ≤ avgMinEntropy pF := by
    have hpred : avgPred pF ≤ avgPred pFG := by
      unfold avgPred
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsum_g : ∀ y, pF (y, i) = ∑ r : G, pFG (y, (r, i)) := by
        intro y; dsimp only [pF, pFG, pWGI]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> simp)
      calc maxProb (fun y => pF (y, i))
          = maxProb (fun y => ∑ r : G, pFG (y, (r, i))) := by simp_rw [hsum_g]
        _ ≤ ∑ r : G, maxProb (fun y => pFG (y, (r, i))) := by
              unfold maxProb
              split_ifs with hne
              · refine Finset.sup'_le hne _ (fun y _ =>
                  Finset.sum_le_sum (fun r _ => Finset.le_sup' (fun y => pFG (y, (r, i))) (Finset.mem_univ y)))
              · simp
    unfold avgMinEntropy
    linarith [log2_le_log2 (avgPred_pos hpF) hpred]
  linarith

private lemma nat_clog_eq_ceil_log2 {N : ℕ} (hN : 1 ≤ N) :
    Nat.clog 2 N = Nat.ceil (log2 (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have h1 : log2 (N : ℝ) ≤ (Nat.ceil (log2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (log2 (N : ℝ)) : ℝ) := (log2_le_iff hNpos).mp h1
    rw [Real.rpow_natCast] at h2
    exact_mod_cast h2
  · rw [Nat.ceil_le, log2_le_iff hNpos, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by norm_num) N

/-- Helper: average-case secure sketch for edit distance (used by Theorems 7.4 and 7.5). -/
private lemma edit_avg_ss {F : Type} [Fintype F] [DecidableEq F]
    (n c t : ℕ) (m : ℝ) (hc : 0 < c) (hcn : c ≤ n) :
    let loss := (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) +
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ)
    ∃ (S : Type) (_ : Fintype S)
      (ss : (Fin n → F) → S → ℝ) (rec : (Fin n → F) → S → (Fin n → F) → ℝ),
      IsAvgSecureSketch (editMetric F n) ss rec m (m - loss) t := by
  by_cases hFne : Nonempty F
  swap
  · have hno : ∀ w : Fin n → F, False := fun w => hFne ⟨w ⟨0, by omega⟩⟩
    exact ⟨Unit, inferInstance, fun w => (hno w).elim, fun w' => (hno w').elim,
      ⟨fun w => (hno w).elim, fun w => (hno w).elim⟩,
      ⟨fun w' => (hno w').elim, fun w' => (hno w').elim⟩,
      fun w => (hno w).elim,
      fun I _ pWI hp _ => by
        exfalso
        have h0 : ∑ x : (Fin n → F) × I, pWI x = 0 := Finset.sum_eq_zero (fun x _ => (hno x.1).elim)
        linarith [hp.2]⟩
  have hFc_pos : 1 ≤ Fintype.card F ^ c := Nat.one_le_pow c _ Fintype.card_pos
  let k := Nat.clog 2 (Fintype.card F ^ c + 1)
  have hk_eq : k = Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) :=
    nat_clog_eq_ceil_log2 (by omega)
  let GF := GaloisField 2 k
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype GF := Fintype.ofFinite GF
  letI : DecidableEq GF := Classical.decEq GF
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0
    have hk0 : Nat.clog 2 (Fintype.card F ^ c + 1) = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card F ^ c + 1)
    rw [hk0, pow_zero] at hle
    omega
  have hGF_card : Fintype.card GF = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k (ne_of_gt hk_pos)
  have hU_card : Fintype.card (Fin c → F) ≤ Fintype.card {x : GF // x ≠ 0} := by
    have hsub : Fintype.card {x : GF // x ≠ 0} = Fintype.card GF - 1 := by
      have := Fintype.card_subtype_compl (fun x : GF => x = 0)
      simpa using this
    rw [hsub, hGF_card, Fintype.card_fun, Fintype.card_fin]
    have hle : Fintype.card F ^ c + 1 ≤ 2 ^ k := Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card F ^ c + 1)
    exact Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hle)
  let ι : (Fin c → F) ↪ {x : GF // x ≠ 0} :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEOrderEmb hU_card).toEmbedding.trans (Fintype.equivFin _).symm.toEmbedding)
  let mapSet : Finset (Fin c → F) → Finset {x : GF // x ≠ 0} := fun s => s.map ι
  have hmap_inj : Function.Injective mapSet := by
    intro s₁ s₂ h
    ext x
    have := Finset.ext_iff.mp h (ι x)
    simpa [mapSet, ι.injective.eq_iff] using this
  have hmap_dis : ∀ s₁ s₂,
      (setDiffMetric {x : GF // x ≠ 0}).dis (mapSet s₁) (mapSet s₂) =
      (setDiffMetric (Fin c → F)).dis s₁ s₂ := by
    intro s₁ s₂
    change (symmDiff (s₁.map ι) (s₂.map ι)).card = (symmDiff s₁ s₂).card
    have heq : symmDiff (s₁.map ι) (s₂.map ι) = (symmDiff s₁ s₂).map ι := by
      ext y; simp only [Finset.mem_symmDiff, Finset.mem_map]
      constructor
      · rintro (⟨⟨x, hx, rfl⟩, hn⟩ | ⟨⟨x, hx, rfl⟩, hn⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
      · rintro ⟨x, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
        · exact Or.inl ⟨⟨x, h1, rfl⟩, fun ⟨z, hz, hzx⟩ => h2 (ι.injective hzx ▸ hz)⟩
        · exact Or.inr ⟨⟨x, h1, rfl⟩, fun ⟨z, hz, hzx⟩ => h2 (ι.injective hzx ▸ hz)⟩
    rw [heq, Finset.card_map]
  let t₂ := (2 * c - 1) * t
  let lam₁ := (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ)
  let lam₂ := (t₂ : ℝ) * log2 (Fintype.card GF : ℝ)
  have hlogGF : lam₂ = (t₂ : ℝ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) := by
    dsimp only [lam₂]
    rw [hGF_card, Nat.cast_pow, Nat.cast_ofNat, log2_pow, log2_two, mul_one, hk_eq]
  obtain ⟨recPin, hpin⟩ := prove_claim_16 k t₂ GF hGF_card (m - lam₁)
  obtain ⟨⟨G, _, g, hemb⟩, _⟩ := prove_claim_17 F n c t m hc hcn
  classical
  have hemb' : IsBiometricEmbeddingWithRec (editMetric F n) (setDiffMetric {x : GF // x ≠ 0})
      (fun w => mapSet (shingles c (List.ofFn w))) g t t₂ lam₁ := by
    refine ⟨fun w w' hd => ?_, hemb.2.1, fun w w' hf hg => hemb.2.2 w w' (hmap_inj hf) hg⟩
    rw [hmap_dis]
    exact hemb.1 w w' hd
  obtain ⟨ss', rec', hss', _⟩ := prove_claim_12 (Fin n → F) (Finset {x : GF // x ≠ 0}) G (Fin t₂ → GF)
    (editMetric F n) (setDiffMetric {x : GF // x ≠ 0})
    (fun w => mapSet (shingles c (List.ofFn w))) g t t₂ lam₁ m (m - lam₁ - lam₂)
    (detKernel (pinSketch GF t₂)) (fun w' s => detKernel (recPin w') s) hemb' hpin
  rw [hlogGF] at hss'
  have hloss : m - lam₁ - (t₂ : ℝ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) =
      m - (lam₁ + (t₂ : ℝ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ)) := by ring
  rw [hloss] at hss'
  exact ⟨(Fin t₂ → GF) × G, inferInstance, ss', rec', hss'⟩

/-- Theorem 7.4 (unlabeled, Sec 7.2): Average-case fuzzy extractor for edit distance via shingling and PinSketch. -/
def claim_18 : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (n c t ℓ : ℕ) (m ε : ℝ),
    0 < c → c ≤ n → 0 < ε → ε ≤ 1 →
    (ℓ : ℝ) ≤ m - (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) -
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) -
      2 * log2 (1 / ε) + 2 →
    ∃ (P : Type) (_ : Fintype P)
      (gen : (Fin n → F) → (Fin ℓ → Bool) × P → ℝ)
      (rep : (Fin n → F) → P → (Fin ℓ → Bool) → ℝ),
      IsAvgFuzzyExtractor (editMetric F n) ℓ gen rep m t ε

theorem prove_claim_18 : claim_18 := by
  intro F _ _ n c t ℓ m ε hc hcn hε _ hℓ
  obtain ⟨S, _, ss, rec, hss⟩ := edit_avg_ss (F := F) n c t m hc hcn
  let nb := Nat.clog 2 (Fintype.card (Fin n → F))
  have hcard : Fintype.card (Fin n → F) ≤ Fintype.card (Fin nb → Bool) := by
    rw [card_fin_bool]
    exact Nat.le_pow_clog (by norm_num) _
  let emb : (Fin n → F) ↪ (Fin nb → Bool) :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin _).symm.toEmbedding)
  obtain ⟨r, Hbits, hHbits⟩ := exists_universal_hash_bits nb ℓ
  let H : (Fin r → Bool) → (Fin n → F) → Fin ℓ → Bool := fun x w => Hbits x (emb w)
  have hH : IsUniversalHash H := ⟨hHbits.1, fun a b hab => hHbits.2 (emb a) (emb b) (emb.injective.ne hab)⟩
  have hℓ' : (ℓ : ℝ) ≤ (m - ((Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) +
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ))) -
      2 * log2 (1 / ε) + 2 := by linarith
  exact ⟨S × (Fin r → Bool), inferInstance, _, _,
    avg_fe_from_universal (editMetric F n) ss rec H hss hH hε hℓ'⟩

/-- Theorem 7.5 (unlabeled, Sec 7.2): Average-case secure sketch for edit distance via shingling and PinSketch.
    Note: the printed text retains an unused parameter 0 < ε ≤ 1 from Theorem 7.4. -/
def claim_19 : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (n c t : ℕ) (m ε : ℝ),
    0 < c → c ≤ n → 0 < ε → ε ≤ 1 →
    ∃ (S : Type) (_ : Fintype S)
      (ss : (Fin n → F) → S → ℝ) (rec : (Fin n → F) → S → (Fin n → F) → ℝ),
      IsAvgSecureSketch (editMetric F n) ss rec m
        (m - (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) -
          ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ)) t

theorem prove_claim_19 : claim_19 := by
  intro F _ _ n c t m _ hc hcn _ _
  obtain ⟨S, _, ss, rec, hss⟩ := edit_avg_ss (F := F) n c t m hc hcn
  have heq : m - ((Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) +
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ)) =
      m - (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) -
        ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) := by ring
  rw [heq] at hss
  exact ⟨S, inferInstance, ss, rec, hss⟩

/-! #### Helpers for Section 8 (Probabilistic Correctness: BSC_p) -/

private lemma bscProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (w w' : Fin n → Bool) :
    0 ≤ bscProb p w w' :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_bscProb_eq_sum_wt {p : ℝ} {n : ℕ} (w : Fin n → Bool) (f : ℕ → ℝ) :
    ∑ w' : Fin n → Bool, bscProb p w w' * f (hammingDist w w') =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k) * f k) := by
  let shift : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun w' i => xor (w i) (w' i)
      invFun := fun e i => xor (w i) (e i)
      left_inv := fun w' => by funext i; cases h1 : w i <;> cases h2 : w' i <;> simp [h1, h2]
      right_inv := fun e => by funext i; cases h1 : w i <;> cases h2 : e i <;> simp [h1, h2] }
  have hwt : ∀ w' : Fin n → Bool, hammingDist w w' = (Finset.univ.filter (fun i => shift w' i = true)).card := by
    intro w'; unfold hammingDist; apply congrArg Finset.card; ext i
    cases h1 : w i <;> cases h2 : w' i <;> simp [shift, h1, h2]
  have hstep1 : ∑ w' : Fin n → Bool, bscProb p w w' * f (hammingDist w w') =
      ∑ e : Fin n → Bool, p ^ (Finset.univ.filter (fun i => e i = true)).card *
        (1 - p) ^ (n - (Finset.univ.filter (fun i => e i = true)).card) *
        f (Finset.univ.filter (fun i => e i = true)).card := by
    exact Fintype.sum_equiv shift _ _ (fun w' => by simp [bscProb, hwt w'])
  rw [hstep1]
  let wtOf : (Fin n → Bool) → ℕ := fun e => (Finset.univ.filter (fun i => e i = true)).card
  have hfib : ∑ e : Fin n → Bool, p ^ wtOf e * (1 - p) ^ (n - wtOf e) * f (wtOf e) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ e ∈ Finset.univ.filter (fun e : Fin n → Bool => wtOf e = k),
          p ^ wtOf e * (1 - p) ^ (n - wtOf e) * f (wtOf e) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨wtOf e, Nat.lt_succ_of_le (by
        have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => e i = true))
        simpa [wtOf] using hle), rfl⟩
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr (fun e h1 h2 => ?_)
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hfib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hcongr : ∀ e ∈ Finset.univ.filter (fun e : Fin n → Bool => wtOf e = k),
      p ^ wtOf e * (1 - p) ^ (n - wtOf e) * f (wtOf e) = p ^ k * (1 - p) ^ (n - k) * f k := by
    intro e he; rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_k : (Finset.univ.filter (fun e : Fin n → Bool => wtOf e = k)).card = Nat.choose n k := by
    have hbij : (Finset.univ.filter (fun e : Fin n → Bool => wtOf e = k)).card =
        (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card := by
      refine Finset.card_bij (fun e _ => Finset.univ.filter (fun i => e i = true)) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h; funext i
        have := Finset.ext_iff.mp h i; simp at this
        cases h1 : e₁ i <;> cases h2 : e₂ i <;> simp_all
      · intro s hs; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
        refine ⟨fun i => decide (i ∈ s), ?_, by ext i; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wtOf]
        convert hs using 2; ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard_k

private lemma sum_bscProb_eq_one {p : ℝ} {n : ℕ} (w : Fin n → Bool) :
    ∑ w' : Fin n → Bool, bscProb p w w' = 1 := by
  have h := sum_bscProb_eq_sum_wt (p := p) w (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) :=
          Finset.sum_congr rfl (fun k _ => by ring)
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

private lemma bscProb_mgf {p t : ℝ} {n : ℕ} (w : Fin n → Bool) :
    ∑ w' : Fin n → Bool, bscProb p w w' * Real.exp (t * (hammingDist w w' : ℝ)) =
      (1 - p + p * Real.exp t) ^ n := by
  rw [sum_bscProb_eq_sum_wt w (fun k => Real.exp (t * (k : ℝ)))]
  have hbin := add_pow (p * Real.exp t) (1 - p) n
  rw [add_comm (1 - p) _, hbin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  ring

private lemma hoeffding_bernoulli {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - p + p * Real.exp t ≤ Real.exp (p * t + t ^ 2 / 8) := by
  let φ : ℝ → ℝ := fun u => Real.log (1 - p + p * Real.exp u) - p * u
  have hden : ∀ u : ℝ, 0 < 1 - p + p * Real.exp u := fun u => by positivity
  have hd1 : ∀ u : ℝ, HasDerivAt φ (p * Real.exp u / (1 - p + p * Real.exp u) - p) u := by
    intro u
    have h1 : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).const_mul p |>.const_add (1 - p)
    exact (h1.log (ne_of_gt (hden u))).sub ((hasDerivAt_id u).const_mul p |>.congr_deriv (mul_one p))
  have hd2 : ∀ u : ℝ, HasDerivAt (fun x => p * Real.exp x / (1 - p + p * Real.exp x) - p)
      ((p * Real.exp u / (1 - p + p * Real.exp u)) *
        (1 - p * Real.exp u / (1 - p + p * Real.exp u))) u := by
    intro u
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hden' : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp u) u := by
      simpa using hnum.const_add (1 - p)
    have hq := (hnum.div hden' (ne_of_gt (hden u))).sub (hasDerivAt_const u p)
    refine hq.congr_deriv ?_
    have hne := ne_of_gt (hden u)
    field_simp [hne]; ring
  let g1 : ℝ → ℝ := fun u => u / 4 - (p * Real.exp u / (1 - p + p * Real.exp u) - p)
  have hg1_mono : Monotone g1 := by
    refine monotone_of_deriv_nonneg (fun u => ((hasDerivAt_id u).div_const 4 |>.sub (hd2 u)).differentiableAt)
      (fun u => ?_)
    have hdu : HasDerivAt g1 (1 / 4 - (p * Real.exp u / (1 - p + p * Real.exp u)) *
        (1 - p * Real.exp u / (1 - p + p * Real.exp u))) u :=
      ((hasDerivAt_id u).div_const 4).sub (hd2 u)
    rw [hdu.deriv]
    nlinarith [sq_nonneg (p * Real.exp u / (1 - p + p * Real.exp u) - 1 / 2)]
  have hg1_zero : g1 0 = 0 := by simp [g1]
  let g0 : ℝ → ℝ := fun u => u ^ 2 / 8 - φ u
  have hg0_deriv : ∀ u : ℝ, HasDerivAt g0 (g1 u) u := by
    intro u
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (u / 4) u :=
      ((hasDerivAt_pow 2 u).div_const 8).congr_deriv (by ring)
    exact hsq.sub (hd1 u)
  have hg0_zero : g0 0 = 0 := by simp [g0, φ]
  have hφ_le : φ t ≤ t ^ 2 / 8 := by
    by_cases ht : 0 ≤ t
    · have hmono : MonotoneOn g0 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hg0_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hg0_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hg0_deriv u).deriv, ← hg1_zero]
            exact hg1_mono (le_of_lt (by simpa using hu)))
      have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      rw [hg0_zero] at this; dsimp only [g0] at this; linarith
    · push Not at ht
      have hanti : AntitoneOn g0 (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun u _ => (hg0_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hg0_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hg0_deriv u).deriv, ← hg1_zero]
            exact hg1_mono (le_of_lt (by simpa using hu)))
      have := hanti (le_of_lt ht) (Set.mem_Iic.mpr le_rfl) (le_of_lt ht)
      rw [hg0_zero] at this; dsimp only [g0] at this; linarith
  have hlog_le : Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8 := by
    dsimp only [φ] at hφ_le; linarith
  calc 1 - p + p * Real.exp t
      = Real.exp (Real.log (1 - p + p * Real.exp t)) := (Real.exp_log (hden t)).symm
    _ ≤ Real.exp (p * t + t ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

private lemma bsc_chernoff_upper {p η : ℝ} {n : ℕ} (hp0 : 0 < p) (hp1 : p < 1) (hη : 0 < η)
    (w : Fin n → Bool) :
    ∑ w' : Fin n → Bool,
      (if (n : ℝ) * (p + η) < (hammingDist w w' : ℝ) then bscProb p w w' else 0) ≤
      Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
  let t := 4 * η
  have ht : 0 < t := by dsimp only [t]; linarith
  have hmarkov : Real.exp (t * (n : ℝ) * (p + η)) *
      ∑ w' : Fin n → Bool,
        (if (n : ℝ) * (p + η) < (hammingDist w w' : ℝ) then bscProb p w w' else 0) ≤
      ∑ w' : Fin n → Bool, bscProb p w w' * Real.exp (t * (hammingDist w w' : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun w' _ => ?_)
    split_ifs with hgt
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) w w')
    · rw [mul_zero]
      exact mul_nonneg (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) w w') (le_of_lt (Real.exp_pos _))
  rw [bscProb_mgf] at hmarkov
  have hpow : (1 - p + p * Real.exp t) ^ n ≤ Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := by
    calc (1 - p + p * Real.exp t) ^ n
        ≤ (Real.exp (p * t + t ^ 2 / 8)) ^ n :=
            pow_le_pow_left₀ (by positivity) (hoeffding_bernoulli hp0 hp1) n
      _ = Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := (Real.exp_nat_mul _ n).symm
  have hcomb : Real.exp (t * (n : ℝ) * (p + η)) *
      ∑ w' : Fin n → Bool,
        (if (n : ℝ) * (p + η) < (hammingDist w w' : ℝ) then bscProb p w w' else 0) ≤
      Real.exp ((n : ℝ) * (p * t + t ^ 2 / 8)) := le_trans hmarkov hpow
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-(t * (n : ℝ) * (p + η)))))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  convert hmul using 2
  dsimp only [t]; ring

private lemma hammingBall_card_le_entropy {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    ((Finset.univ.filter (fun e : Fin n → Bool =>
        (Finset.univ.filter (fun i => e i = true)).card ≤ k)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcard : (Finset.univ.filter (fun e : Fin n → Bool =>
        (Finset.univ.filter (fun i => e i = true)).card ≤ 0)).card = 1 := by
      have : Finset.univ.filter (fun e : Fin n → Bool =>
          (Finset.univ.filter (fun i => e i = true)).card ≤ 0) = {fun _ => false} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_singleton]
        constructor
        · intro h; funext i; exact Bool.eq_false_iff.mpr (h (x := i) trivial)
        · rintro rfl i _; simp
      rw [this, Finset.card_singleton]
    rw [hcard, Nat.cast_one]
    simp [binEntropy, log2]
  · let q : ℝ := (k : ℝ) / (n : ℝ)
    have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (Nat.cast_pos.mpr hn)
    have hqhalf : q ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (by omega : k * 2 ≤ 1 * n)
    have hq1 : 0 < 1 - q := by linarith
    have hterm_ge : ∀ j ≤ k, q ^ k * (1 - q) ^ (n - k) ≤ q ^ j * (1 - q) ^ (n - j) := by
      intro j hjk
      have hrat : q ≤ 1 - q := by linarith
      have h1 : q ^ k = q ^ j * q ^ (k - j) := by rw [← pow_add]; congr 1; omega
      have h2 : (1 - q) ^ (n - j) = (1 - q) ^ (n - k) * (1 - q) ^ (k - j) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, h2]
      have hpow : q ^ (k - j) ≤ (1 - q) ^ (k - j) := pow_le_pow_left₀ (le_of_lt hq0) hrat _
      calc q ^ j * q ^ (k - j) * (1 - q) ^ (n - k)
          = q ^ j * (1 - q) ^ (n - k) * q ^ (k - j) := by ring
        _ ≤ q ^ j * (1 - q) ^ (n - k) * (1 - q) ^ (k - j) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg (le_of_lt hq0) _) (pow_nonneg (le_of_lt hq1) _))
        _ = q ^ j * ((1 - q) ^ (n - k) * (1 - q) ^ (k - j)) := by ring
    let ball := Finset.univ.filter (fun e : Fin n → Bool =>
      (Finset.univ.filter (fun i => e i = true)).card ≤ k)
    have hsum_le : (ball.card : ℝ) * (q ^ k * (1 - q) ^ (n - k)) ≤ 1 := by
      calc (ball.card : ℝ) * (q ^ k * (1 - q) ^ (n - k))
          = ∑ _e ∈ ball, q ^ k * (1 - q) ^ (n - k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ ball, bscProb q (fun _ => false) e := by
              refine Finset.sum_le_sum (fun e he => ?_)
              have hwt : hammingDist (fun _ : Fin n => false) e =
                  (Finset.univ.filter (fun i => e i = true)).card := by
                unfold hammingDist; congr 1; ext i; cases h : e i <;> simp [h]
              have hle : (Finset.univ.filter (fun i => e i = true)).card ≤ k := (Finset.mem_filter.mp he).2
              unfold bscProb; rw [hwt]
              exact hterm_ge _ hle
        _ ≤ ∑ e : Fin n → Bool, bscProb q (fun _ => false) e :=
              Finset.sum_le_univ_sum_of_nonneg (fun e => bscProb_nonneg (le_of_lt hq0) (by linarith) _ e)
        _ = 1 := sum_bscProb_eq_one _
    have hpow_eq : q ^ k * (1 - q) ^ (n - k) = (2 : ℝ) ^ (-((n : ℝ) * binEntropy q)) := by
      have hpos_rhs : 0 < q ^ k * (1 - q) ^ (n - k) := mul_pos (pow_pos hq0 k) (pow_pos hq1 (n - k))
      rw [← two_rpow_log2 hpos_rhs]
      congr 1
      rw [log2_mul (pow_pos hq0 k) (pow_pos hq1 (n - k)), log2_pow, log2_pow]
      have hkn : (k : ℝ) = (n : ℝ) * q := by
        dsimp only [q]; field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
      have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - q) := by
        rw [Nat.cast_sub (by omega : k ≤ n), hkn]; ring
      rw [hkn, hnk]; unfold binEntropy; ring
    rw [hpow_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hsum_le
    have hpos2 : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy q) := Real.rpow_pos_of_pos (by norm_num) _
    linarith [(mul_inv_le_iff₀ hpos2).mp hsum_le]

private lemma binEntropy_continuousOn : ContinuousOn binEntropy (Set.Icc 0 1) := by
  have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have heq : binEntropy = fun x : ℝ => -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
    ext x; unfold binEntropy log2; ring
  rw [heq]
  exact ((h1.add h2).neg.div_const (Real.log 2)).continuousOn

private lemma binEntropy_mono_half : MonotoneOn binEntropy (Set.Icc 0 (1 / 2)) := by
  have hd : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivAt binEntropy ((Real.log (1 - x) - Real.log x) / Real.log 2) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx.1))).congr_deriv (by
        have hne := ne_of_gt hx.1; simp only [id]; field_simp [hne])
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hl : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
        hsub.log (by linarith [hx.2])
      exact (hsub.mul hl).congr_deriv (by
        have hne : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
        field_simp [hne]; ring)
    have heq : binEntropy = fun t : ℝ => -(t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2 := by
      ext t; unfold binEntropy log2; ring
    rw [heq]
    exact (((h1.add h2).neg).div_const (Real.log 2)).congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (binEntropy_continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num)))
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd x hx).deriv]
      rw [interior_Icc] at hx
      have hle : Real.log x ≤ Real.log (1 - x) := Real.log_le_log hx.1 (by linarith [hx.2])
      exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt log_two_pos))

/-- Proposition 8.1 (prop:randerr): Random linear syndrome sketches achieve the Shannon bound with exponentially small error probability. -/
def claim_20 : Prop :=
  ∀ p δ : ℝ, 0 < p → p < 1 / 2 → 0 < δ →
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (r : ℕ) (ss : (Fin n → Bool) → (Fin r → Bool))
        (rec : (Fin n → Bool) → (Fin r → Bool) → (Fin n → Bool)),
        (r : ℝ) ≤ (binEntropy p + δ) * (n : ℝ) ∧
        (∀ m : ℝ, ∀ (I : Type) [Fintype I] (pWI : (Fin n → Bool) × I → ℝ),
          IsProb pWI → m ≤ avgMinEntropy pWI →
          m - (binEntropy p + δ) * (n : ℝ) ≤ avgMinEntropy (jointKernel pWI (detKernel ss))) ∧
        (∀ w : Fin n → Bool,
          ∑ w' : Fin n → Bool, bscProb p w w' * (if rec w' (ss w) ≠ w then 1 else 0) ≤
            (2 : ℝ) ^ (-c * (n : ℝ)))

theorem prove_claim_20 : claim_20 := by
  classical
  intro p δ hp0 hphalf hδ
  have hp1 : p < 1 := by linarith
  by_cases hlarge : 1 ≤ binEntropy p + δ
  · refine ⟨1, by norm_num, 0, fun n _ => ?_⟩
    refine ⟨n, id, fun _ s => s, ?_, ?_, ?_⟩
    · calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (binEntropy p + δ) * (n : ℝ) := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg n)
    · intro m I _ pWI hp hm
      have hss := prove_claim_5 (Fin n → Bool) (Fin n → Bool) (hammingMetric Bool n)
        (detKernel id) (fun _ s => detKernel (id : (Fin n → Bool) → (Fin n → Bool)) s) 0 ((binEntropy p + δ) * (n : ℝ))
        (isKernel_detKernel id) (isKernel2_detKernel (fun (_ : Fin n → Bool) (s : Fin n → Bool) => s))
        (fun w w' s hd hs => by
          have hw : w = w' := (hammingMetric Bool n).dis_self_eq_zero w w' |>.mp (by omega)
          have hsw : s = w := by by_contra h; simp [detKernel, h] at hs
          subst hsw; simp [detKernel, hw])
        (by
          calc ((Finset.univ.filter (fun s : Fin n → Bool => ∃ w, 0 < detKernel id w s)).card : ℝ)
              ≤ (Fintype.card (Fin n → Bool) : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
            _ = (2 : ℝ) ^ (n : ℝ) := by rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
            _ ≤ (2 : ℝ) ^ ((binEntropy p + δ) * (n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) m
      exact hss.2.2.2 I pWI hp hm
    · intro w
      have h0 : ∑ w' : Fin n → Bool, bscProb p w w' * (if w ≠ w then 1 else 0) = 0 := by simp
      exact le_of_eq_of_le h0 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
  · push Not at hlarge
    have hcont : ContinuousAt binEntropy p :=
      binEntropy_continuousOn.continuousAt (Icc_mem_nhds hp0 hp1)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨ρ, hρ_pos, hρ⟩ := hcont (δ / 2) (by linarith)
    let η : ℝ := min (ρ / 2) ((1 / 2 - p) / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_half : p + η < 1 / 2 := by have : η ≤ (1 / 2 - p) / 2 := min_le_right _ _; linarith
    have hh_le : binEntropy (p + η) ≤ binEntropy p + δ / 2 := by
      have hd : dist (p + η) p < ρ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have := hρ hd
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    let c : ℝ := min (δ / 8) (η ^ 2)
    have hc_pos : 0 < c := lt_min (by linarith) (sq_pos_of_pos hη_pos)
    let N : ℕ := max 1 (max (Nat.ceil (4 / δ)) (Nat.ceil (1 / c)))
    refine ⟨c, hc_pos, N, fun n hn => ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hn)
    have hn_d : 4 / δ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn_c : 1 / c ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    let r : ℕ := Nat.floor ((binEntropy p + δ) * (n : ℝ))
    have hhp_nn : 0 ≤ binEntropy p := by
      unfold binEntropy
      have h1 : log2 p ≤ 0 := (log2_le_iff hp0).mpr (by simp; linarith)
      have h2 : log2 (1 - p) ≤ 0 := (log2_le_iff (by linarith)).mpr (by simp; linarith)
      nlinarith
    have hr_le : (r : ℝ) ≤ (binEntropy p + δ) * (n : ℝ) := Nat.floor_le (by positivity)
    have hr_ge : (binEntropy p + 3 * δ / 4) * (n : ℝ) ≤ (r : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((binEntropy p + δ) * (n : ℝ))
      have h1 : 1 ≤ δ / 4 * (n : ℝ) := by
        have := (div_le_iff₀ hδ).mp hn_d; linarith
      linarith
    let k : ℕ := Nat.floor ((n : ℝ) * (p + η))
    have hk_half : 2 * k ≤ n := by
      have hfl : (k : ℝ) ≤ (n : ℝ) * (p + η) := Nat.floor_le (by positivity)
      have h2 : (2 * k : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast h2
    have hhk_le : binEntropy ((k : ℝ) / (n : ℝ)) ≤ binEntropy (p + η) := by
      have hq_le : (k : ℝ) / (n : ℝ) ≤ p + η := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
        linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * (p + η) by positivity)]
      exact binEntropy_mono_half ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ hq_le
    let toZ : (Fin n → Bool) → Fin n → ZMod 2 := fun v i => if v i then 1 else 0
    let synMat : (Fin r → Fin n → ZMod 2) → (Fin n → Bool) → (Fin r → Bool) :=
      fun H v i => decide (∑ j : Fin n, H i j * toZ v j = 0)
    let decMat : (Fin r → Fin n → ZMod 2) → (Fin n → Bool) → (Fin r → Bool) → (Fin n → Bool) :=
      fun H w' s =>
        if h : ∃ e : Fin n → Bool,
            (Finset.univ.filter (fun i => e i = true)).card ≤ k ∧
            (∀ i : Fin r, ∑ j : Fin n, H i j * toZ (fun l => xor (w' l) (e l)) j =
              (if s i then 0 else 1)) then
          fun l => xor (w' l) (Classical.choose h l)
        else w'
    let badPair : (Fin r → Fin n → ZMod 2) → (Fin n → Bool) → Prop := fun H e =>
      ∃ e' : Fin n → Bool, e' ≠ e ∧
        (Finset.univ.filter (fun i => e' i = true)).card ≤ k ∧
        ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j
    let failProb : (Fin r → Fin n → ZMod 2) → ℝ := fun H =>
      ∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
        if k < (Finset.univ.filter (fun i => e i = true)).card ∨ badPair H e then 1 else 0
    have hfail_w : ∀ H w,
        ∑ w' : Fin n → Bool, bscProb p w w' * (if decMat H w' (synMat H w) ≠ w then 1 else 0) ≤
          failProb H := by
      intro H w
      let shift : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun w' l => xor (w l) (w' l)
          invFun := fun e l => xor (w l) (e l)
          left_inv := fun w' => by funext l; cases h1 : w l <;> cases h2 : w' l <;> simp [h1, h2]
          right_inv := fun e => by funext l; cases h1 : w l <;> cases h2 : e l <;> simp [h1, h2] }
      have heq_s : ∑ w' : Fin n → Bool, bscProb p w w' * (if decMat H w' (synMat H w) ≠ w then 1 else 0) =
          ∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
            (if decMat H (shift.symm e) (synMat H w) ≠ w then 1 else 0) := by
        refine Fintype.sum_equiv shift _ _ (fun w' => ?_)
        have hd : hammingDist w w' = hammingDist (fun _ : Fin n => false) (shift w') := by
          unfold hammingDist; congr 1; ext l
          cases h1 : w l <;> cases h2 : w' l <;> simp [shift, h1, h2]
        simp [bscProb, hd]
      rw [heq_s]
      refine Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_
        (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) _ e))
      by_cases hgood : ¬ (k < (Finset.univ.filter (fun i => e i = true)).card ∨ badPair H e)
      · push Not at hgood
        have hok : decMat H (shift.symm e) (synMat H w) = w := by
          have hsyn_e : ∀ i : Fin r,
              ∑ j : Fin n, H i j * toZ (fun l => xor (shift.symm e l) (e l)) j =
                (if synMat H w i then 0 else 1) := by
            intro i
            have hcanc : (fun l => xor (shift.symm e l) (e l)) = w := by
              funext l; dsimp only [shift, Equiv.coe_fn_symm_mk]
              cases h1 : w l <;> cases h2 : e l <;> simp [h1, h2]
            rw [hcanc]; dsimp only [synMat]
            have hz : ∀ z : ZMod 2, z = (if decide (z = 0) then 0 else 1) := by decide
            exact hz _
          have hex : ∃ e' : Fin n → Bool,
              (Finset.univ.filter (fun i => e' i = true)).card ≤ k ∧
              (∀ i : Fin r, ∑ j : Fin n, H i j * toZ (fun l => xor (shift.symm e l) (e' l)) j =
                (if synMat H w i then 0 else 1)) := ⟨e, hgood.1, hsyn_e⟩
          have hch := Classical.choose_spec hex
          have heq_e : Classical.choose hex = e := by
            by_contra hne
            apply hgood.2
            refine ⟨Classical.choose hex, hne, hch.1, fun i => ?_⟩
            have h1 := hch.2 i
            have h2 := hsyn_e i
            have hlin : ∀ u : Fin n → Bool,
                ∑ j : Fin n, H i j * toZ (fun l => xor (shift.symm e l) (u l)) j =
                (∑ j : Fin n, H i j * toZ (shift.symm e) j) +
                (∑ j : Fin n, H i j * toZ u j) := by
              intro u; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hz : toZ (fun l => xor (shift.symm e l) (u l)) j = toZ (shift.symm e) j + toZ u j := by
                have hbool : ∀ x y : Bool, (if xor x y then (1 : ZMod 2) else 0) =
                  (if x then 1 else 0) + (if y then 1 else 0) := by decide
                exact hbool (shift.symm e j) (u j)
              rw [hz]; ring
            rw [hlin (Classical.choose hex)] at h1
            rw [hlin e] at h2
            exact add_left_cancel (h1.trans h2.symm)
          dsimp only [decMat]; rw [dif_pos hex, heq_e]
          funext l; dsimp only [shift, Equiv.coe_fn_symm_mk]
          cases h1 : w l <;> cases h2 : e l <;> simp [h1, h2]
        simp only [hok, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hbad : k < (Finset.univ.filter (fun i => e i = true)).card ∨ badPair H e <;> simp [hbad]
      · by_cases h1 : decMat H (shift.symm e) (synMat H w) ≠ w <;>
        by_cases h2 : k < (Finset.univ.filter (fun i => e i = true)).card ∨ badPair H e <;>
        simp_all
    have hH_card_pos : (0 : ℝ) < Fintype.card (Fin r → Fin n → ZMod 2) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have havg_fail : (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ)⁻¹ *
        ∑ H : Fin r → Fin n → ZMod 2, failProb H ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
      let ball := Finset.univ.filter (fun e' : Fin n → Bool =>
        (Finset.univ.filter (fun i => e' i = true)).card ≤ k)
      have hbad_prob : ∀ e e' : Fin n → Bool, e' ≠ e →
          ((Finset.univ.filter (fun H : Fin r → Fin n → ZMod 2 =>
            ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j)).card : ℝ) /
            (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ (-(r : ℝ)) := by
        intro e e' hne
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, e' j₀ ≠ e j₀ := by
          by_contra h; push Not at h; exact hne (funext h)
        have hrow_card : (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
            ∑ j : Fin n, v j * (toZ e' j - toZ e j) = 0)).card * 2 = 2 ^ n := by
          let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
            { toFun := fun v => Function.update v j₀ (v j₀ + 1)
              invFun := fun v => Function.update v j₀ (v j₀ + 1)
              left_inv := fun v => by
                ext j; by_cases hj : j = j₀
                · subst hj; simp only [Function.update_self]
                  exact (by decide : ∀ z : ZMod 2, z + 1 + 1 = z) (v j)
                · simp [hj]
              right_inv := fun v => by
                ext j; by_cases hj : j = j₀
                · subst hj; simp only [Function.update_self]
                  exact (by decide : ∀ z : ZMod 2, z + 1 + 1 = z) (v j)
                · simp [hj] }
          have hd0 : toZ e' j₀ - toZ e j₀ = 1 := by
            have hz : ∀ x y : Bool, x ≠ y → (if x then (1 : ZMod 2) else 0) - (if y then 1 else 0) = 1 := by decide
            exact hz (e' j₀) (e j₀) hj₀
          have hbij : (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
                ∑ j : Fin n, v j * (toZ e' j - toZ e j) = 0)).card =
              (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
                ∑ j : Fin n, v j * (toZ e' j - toZ e j) ≠ 0)).card := by
            refine Finset.card_bij (fun v _ => flip v) ?_ (fun _ _ _ _ h => flip.injective h) ?_
            · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              have hdiff : ∑ j : Fin n, (flip v j * (toZ e' j - toZ e j) - v j * (toZ e' j - toZ e j)) = 1 := by
                rw [Finset.sum_eq_single j₀]
                · simp [flip, hd0]
                · intro j _ hj; simp [flip, hj]
                · simp
              rw [Finset.sum_sub_distrib] at hdiff
              have hsum : ∑ j, flip v j * (toZ e' j - toZ e j) =
                  (∑ j, v j * (toZ e' j - toZ e j)) + 1 := eq_add_of_sub_eq' hdiff
              rw [hsum, hv, zero_add]; decide
            · intro v hv; refine ⟨flip v, ?_, flip.apply_symm_apply v⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              have hdiff : ∑ j : Fin n, (flip v j * (toZ e' j - toZ e j) - v j * (toZ e' j - toZ e j)) = 1 := by
                rw [Finset.sum_eq_single j₀]
                · simp [flip, hd0]
                · intro j _ hj; simp [flip, hj]
                · simp
              rw [Finset.sum_sub_distrib] at hdiff
              have hsum : ∑ j, flip v j * (toZ e' j - toZ e j) =
                  (∑ j, v j * (toZ e' j - toZ e j)) + 1 := eq_add_of_sub_eq' hdiff
              rw [hsum]
              have hz : ∀ z : ZMod 2, z ≠ 0 → z + 1 = 0 := by decide
              exact hz _ hv
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n → ZMod 2)))
            (p := fun v => ∑ j : Fin n, v j * (toZ e' j - toZ e j) = 0)
          have hcard2 : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [Fintype.card_fun, ZMod.card]
          rw [Finset.card_univ, hcard2] at htot
          have hnot : (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
              ¬ ∑ j : Fin n, v j * (toZ e' j - toZ e j) = 0)).card =
            (Finset.univ.filter (fun v : Fin n → ZMod 2 =>
              ∑ j : Fin n, v j * (toZ e' j - toZ e j) ≠ 0)).card := rfl
          rw [hnot, ← hbij] at htot
          omega
        let gRow := Finset.univ.filter (fun v : Fin n → ZMod 2 =>
          ∑ j : Fin n, v j * (toZ e' j - toZ e j) = 0)
        have hEq_card : (Finset.univ.filter (fun H : Fin r → Fin n → ZMod 2 =>
            ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j)).card =
            gRow.card ^ r := by
          have : Finset.univ.filter (fun H : Fin r → Fin n → ZMod 2 =>
              ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j) =
              Fintype.piFinset (fun _ : Fin r => gRow) := by
            ext H; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, gRow]
            refine forall_congr' (fun i => ?_)
            have hsub : ∑ j : Fin n, H i j * (toZ e' j - toZ e j) =
                (∑ j : Fin n, H i j * toZ e' j) - (∑ j : Fin n, H i j * toZ e j) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun j _ => by ring)
            rw [hsub, sub_eq_zero]
          rw [this, Fintype.card_piFinset]; simp
        have htot_card : Fintype.card (Fin r → Fin n → ZMod 2) = (2 ^ n) ^ r := by
          simp [Fintype.card_pi, ZMod.card]
        rw [hEq_card, htot_card]
        have hpow_mul : gRow.card ^ r * 2 ^ r = (2 ^ n) ^ r := by rw [← mul_pow, hrow_card]
        have hcast : (gRow.card ^ r : ℝ) * (2 : ℝ) ^ r = ((2 ^ n) ^ r : ℝ) := by exact_mod_cast hpow_mul
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        have h2nr : (0 : ℝ) < ((2 ^ n) ^ r : ℝ) := by positivity
        field_simp [ne_of_gt h2r, ne_of_gt h2nr]
        exact_mod_cast hpow_mul
      have hsum_swap : (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ)⁻¹ *
          ∑ H : Fin r → Fin n → ZMod 2, failProb H ≤
          (∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
            if k < (Finset.univ.filter (fun i => e i = true)).card then 1 else 0) +
          (ball.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
        calc (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ)⁻¹ *
              ∑ H, failProb H
            ≤ (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ)⁻¹ *
              ∑ H : Fin r → Fin n → ZMod 2, ∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
                ((if k < (Finset.univ.filter (fun i => e i = true)).card then (1 : ℝ) else 0) +
                  ∑ e' ∈ ball.erase e,
                    if ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j
                    then (1 : ℝ) else 0) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
                  Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_
                    (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) _ e)))) (inv_nonneg.mpr (le_of_lt hH_card_pos))
                by_cases h1 : k < (Finset.univ.filter (fun i => e i = true)).card
                · simp only [h1, true_or, ↓reduceIte]
                  have hnn : 0 ≤ ∑ e' ∈ ball.erase e,
                      if ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j
                      then (1 : ℝ) else 0 :=
                    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
                  linarith
                · simp only [h1, false_or, ↓reduceIte, zero_add]
                  by_cases h2 : badPair H e
                  · simp only [h2, ↓reduceIte]
                    obtain ⟨e', hne, hwt, hcol⟩ := h2
                    have hmem : e' ∈ ball.erase e := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩
                    calc (1 : ℝ) = (if ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j then 1 else 0) := by
                          simp [hcol]
                      _ ≤ _ := Finset.single_le_sum
                          (f := fun e'' => if ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e'' j = ∑ j : Fin n, H i j * toZ e j then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num) hmem
                  · simp only [h2, ↓reduceIte]
                    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
          _ = (∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
                if k < (Finset.univ.filter (fun i => e i = true)).card then 1 else 0) +
              ∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
                ∑ e' ∈ ball.erase e,
                  ((Finset.univ.filter (fun H : Fin r → Fin n → ZMod 2 =>
                    ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j)).card : ℝ) /
                    (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ) := by
                simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
                congr 1
                · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hH_card_pos), one_mul]
                · rw [Finset.sum_comm, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun e _ => ?_)
                  calc (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ)⁻¹ *
                        ∑ H : Fin r → Fin n → ZMod 2, bscProb p (fun _ => false) e *
                          ∑ e' ∈ ball.erase e, (if ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j then (1 : ℝ) else 0)
                      = bscProb p (fun _ => false) e *
                          ((Fintype.card (Fin r → Fin n → ZMod 2) : ℝ)⁻¹ *
                            ∑ H : Fin r → Fin n → ZMod 2, ∑ e' ∈ ball.erase e,
                              (if ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j then (1 : ℝ) else 0)) := by
                          rw [← Finset.mul_sum]; ring
                    _ = bscProb p (fun _ => false) e *
                          ∑ e' ∈ ball.erase e,
                            ((Finset.univ.filter (fun H : Fin r → Fin n → ZMod 2 =>
                              ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j)).card : ℝ) /
                              (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ) := by
                          congr 1
                          rw [Finset.sum_comm, Finset.mul_sum]
                          refine Finset.sum_congr rfl (fun e' _ => ?_)
                          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
          _ ≤ (∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
                if k < (Finset.univ.filter (fun i => e i = true)).card then 1 else 0) +
              (ball.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
                refine add_le_add le_rfl ?_
                calc ∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
                        ∑ e' ∈ ball.erase e, _
                    ≤ ∑ e : Fin n → Bool, bscProb p (fun _ => false) e * ((ball.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ))) := by
                        refine Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_
                          (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) _ e))
                        have hterm : ∀ e' ∈ ball.erase e,
                            ((Finset.univ.filter (fun H : Fin r → Fin n → ZMod 2 =>
                              ∀ i : Fin r, ∑ j : Fin n, H i j * toZ e' j = ∑ j : Fin n, H i j * toZ e j)).card : ℝ) /
                              (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ (-(r : ℝ)) :=
                          fun e' he' => hbad_prob e e' (Finset.mem_erase.mp he').1
                        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
                        exact mul_le_mul_of_nonneg_right
                          (Nat.cast_le.mpr Finset.card_erase_le)
                          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
                  _ = (ball.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
                        rw [← Finset.sum_mul, sum_bscProb_eq_one, one_mul]
      have ht1 : (∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
          if k < (Finset.univ.filter (fun i => e i = true)).card then 1 else 0) ≤
          Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
        have heq : (∑ e : Fin n → Bool, bscProb p (fun _ => false) e *
            if k < (Finset.univ.filter (fun i => e i = true)).card then 1 else 0) =
            ∑ e : Fin n → Bool,
              if (n : ℝ) * (p + η) < (hammingDist (fun _ : Fin n => false) e : ℝ)
              then bscProb p (fun _ => false) e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          have hwt : hammingDist (fun _ : Fin n => false) e =
              (Finset.univ.filter (fun i => e i = true)).card := by
            unfold hammingDist; apply congrArg Finset.card; ext i; cases h : e i <;> simp [h]
          have hiff : k < (Finset.univ.filter (fun i => e i = true)).card ↔
              (n : ℝ) * (p + η) < (hammingDist (fun _ : Fin n => false) e : ℝ) := by
            rw [hwt]; exact Nat.floor_lt (by positivity : (0 : ℝ) ≤ (n : ℝ) * (p + η))
          simp [hiff]
        rw [heq]
        exact bsc_chernoff_upper hp0 hp1 hη_pos (fun _ => false)
      have ht2 : (ball.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) ≤ (2 : ℝ) ^ (-δ / 4 * (n : ℝ)) := by
        calc (ball.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ))
            ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) * (2 : ℝ) ^ (-(r : ℝ)) :=
                mul_le_mul_of_nonneg_right (hammingBall_card_le_entropy hn_pos hk_half)
                  (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
          _ = (2 : ℝ) ^ ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ)) - (r : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
          _ ≤ (2 : ℝ) ^ (-δ / 4 * (n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have ht1' : Real.exp (-2 * η ^ 2 * (n : ℝ)) ≤ (2 : ℝ) ^ (-2 * c * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hc_η : c ≤ η ^ 2 := min_le_right _ _
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : c * Real.log 2 ≤ η ^ 2 := by nlinarith [hlog2_lt, hc_η, log_two_pos]
        nlinarith [h1, hn_nn]
      have ht2' : (2 : ℝ) ^ (-δ / 4 * (n : ℝ)) ≤ (2 : ℝ) ^ (-2 * c * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hc_d : c ≤ δ / 8 := min_le_left _ _
          nlinarith)
      have htwo : (2 : ℝ) * (2 : ℝ) ^ (-2 * c * (n : ℝ)) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
        have h1 : (2 : ℝ) * (2 : ℝ) ^ (-2 * c * (n : ℝ)) = (2 : ℝ) ^ (1 - 2 * c * (n : ℝ)) := by
          rw [show (1 - 2 * c * (n : ℝ)) = 1 + (-2 * c * (n : ℝ)) by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [h1]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hcn1 : 1 ≤ c * (n : ℝ) := by
          have := (div_le_iff₀ hc_pos).mp hn_c; linarith
        linarith
      linarith
    obtain ⟨H, _, hH_le⟩ : ∃ H ∈ (Finset.univ : Finset (Fin r → Fin n → ZMod 2)),
        failProb H ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
      by_contra h
      push Not at h
      have hsum_gt : (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ)) <
          ∑ H : Fin r → Fin n → ZMod 2, failProb H := by
        calc (Fintype.card (Fin r → Fin n → ZMod 2) : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ))
            = ∑ _H : Fin r → Fin n → ZMod 2, (2 : ℝ) ^ (-c * (n : ℝ)) := by simp
          _ < ∑ H : Fin r → Fin n → ZMod 2, failProb H :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun H hH => h H hH)
      have := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hH_card_pos)
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hH_card_pos), one_mul] at this
      linarith
    refine ⟨r, synMat H, decMat H, hr_le, ?_, fun w => le_trans (hfail_w H w) hH_le⟩
    intro m I _ pWI hp hm
    let pWSI : ((Fin n → Bool) × (Fin r → Bool)) × I → ℝ :=
      fun wsi => pWI (wsi.1.1, wsi.2) * detKernel (synMat H) wsi.1.1 wsi.1.2
    have hpWSI : IsProb pWSI := by
      let e : ((Fin n → Bool) × (Fin r → Bool)) × I ≃ (Fin n → Bool) × ((Fin r → Bool) × I) :=
        Equiv.prodAssoc _ _ _
      refine ⟨fun x => mul_nonneg (hp.1 _) ((isKernel_detKernel _).1 _ _), ?_⟩
      exact (Fintype.sum_equiv e.symm (jointKernel pWI (detKernel (synMat H))) pWSI (fun _ => rfl)).symm.trans
        (isProb_jointKernel hp (isKernel_detKernel _)).2
    have hch := (avgMinEntropy_chain_rule pWSI hpWSI (show (Fintype.card (Fin r → Bool) : ℝ) ≤
        (2 : ℝ) ^ ((binEntropy p + δ) * (n : ℝ)) by
          rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le)).1
    have hge : avgMinEntropy pWSI ≥ avgMinEntropy pWI := by
      have hs : (fun (x : (Fin n → Bool) × I) => ∑ b : Fin r → Bool, pWSI ((x.1, b), x.2)) = pWI := by
        ext ⟨w, i⟩; dsimp only [pWSI]
        rw [← Finset.mul_sum, (isKernel_detKernel (synMat H)).2 w, mul_one]
      have hmono := (avgMinEntropy_chain_rule pWSI hpWSI (show (Fintype.card (Fin r → Bool) : ℝ) ≤
          (2 : ℝ) ^ (r : ℝ) by rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast])).2
      rw [hs] at hmono; linarith
    change m - (binEntropy p + δ) * (n : ℝ) ≤
      avgMinEntropy (fun (x : (Fin n → Bool) × ((Fin r → Bool) × I)) => pWSI ((x.1, x.2.1), x.2.2))
    linarith

/-- Proposition 8.2 (prop:randlower): Converse entropy loss bound for BSC_p secure sketches.
    Note: the printed second clause writes n(1 - h(p) - o(1)), equivalent to n(1 - h(p) + o(1))
    with signed o(1), matching the first clause entropy loss ≥ n(h(p) - o(1)). -/
def claim_21 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (S : Type) [Fintype S]
        (ss : (Fin n → Bool) → S → ℝ)
        (rec : (Fin n → Bool) → S → (Fin n → Bool) → ℝ),
        IsKernel ss → IsKernel2 rec →
        (∀ w : Fin n → Bool,
          (2 / 3 : ℝ) ≤ ∑ s : S, ∑ w' : Fin n → Bool, ss w s * bscProb p w w' * rec w' s w) →
        avgMinEntropy (jointKernelNoAux (fun _ : Fin n → Bool => (2 : ℝ) ^ (-(n : ℝ))) ss) ≤
          (n : ℝ) * (1 - binEntropy p + f n)

theorem prove_claim_21 : claim_21 := by
  classical
  intro p hp0 hphalf
  have hp1 : p < 1 := by linarith
  have hlog_rat_pos : 0 < log2 ((1 - p) / p) := by
    have : 1 < (1 - p) / p := by rw [one_lt_div hp0]; linarith
    unfold log2; exact div_pos (Real.log_pos this) log_two_pos
  let f : ℕ → ℝ := fun n =>
    if n = 0 then 0 else
      2 * log2 ((1 - p) / p) / Real.sqrt (n : ℝ) + log2 224 / (n : ℝ)
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 2 * log2 ((1 - p) / p) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsq
    have h2 : Filter.Tendsto (fun n : ℕ => log2 224 / (n : ℝ)) Filter.atTop (nhds 0) := by
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [f]; rw [if_neg (by omega : n ≠ 0)]
  refine ⟨f, hf_tend, ?_⟩
  intro n S _ ss rec hss hrec hcorr
  let pW : (Fin n → Bool) → ℝ := fun _ => (2 : ℝ) ^ (-(n : ℝ))
  have hpW : IsProb pW := by
    refine ⟨fun _ => le_of_lt (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
    simp only [pW, Finset.sum_const, Finset.card_univ, card_fin_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  let pWS : (Fin n → Bool) × S → ℝ := jointKernelNoAux pW ss
  have hpWS : IsProb pWS := isProb_jointKernelNoAux hpW hss
  by_cases hn0 : n = 0
  · subst hn0
    have hpred : avgPred pWS = 1 := by
      have hsum := hpWS.2
      unfold avgPred
      calc ∑ s : S, maxProb (fun w : Fin 0 → Bool => pWS (w, s))
          = ∑ s : S, ∑ w : Fin 0 → Bool, pWS (w, s) := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              have huniq : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext (fun i => i.elim0)
              have hne : (Finset.univ : Finset (Fin 0 → Bool)).Nonempty := ⟨Fin.elim0, Finset.mem_univ _⟩
              unfold maxProb; simp only [hne, ↓reduceDIte]
              apply le_antisymm
              · exact Finset.sup'_le hne _ (fun w _ =>
                  Finset.single_le_sum (fun u _ => hpWS.1 (u, s)) (Finset.mem_univ w))
              · calc ∑ w : Fin 0 → Bool, pWS (w, s) = pWS (Fin.elim0, s) :=
                      Finset.sum_eq_single_of_mem Fin.elim0 (Finset.mem_univ _)
                        (fun w _ hw => absurd (huniq w) hw)
                  _ ≤ _ := Finset.le_sup' (fun w => pWS (w, s)) (Finset.mem_univ Fin.elim0)
        _ = 1 := by rw [← Fintype.sum_prod_type_right]; exact hsum
    change avgMinEntropy pWS ≤ _
    rw [avgMinEntropy, hpred, log2_one]; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let failOf : (Fin n → Bool) → S → ℝ := fun w s =>
      1 - ∑ w' : Fin n → Bool, bscProb p w w' * rec w' s w
    have hfail_nn : ∀ w s, 0 ≤ failOf w s := by
      intro w s; dsimp only [failOf]
      have hle : ∑ w' : Fin n → Bool, bscProb p w w' * rec w' s w ≤
          ∑ w' : Fin n → Bool, bscProb p w w' :=
        Finset.sum_le_sum (fun w' _ => by
          have hr1 : rec w' s w ≤ 1 := by
            calc rec w' s w ≤ ∑ u, rec w' s u := Finset.single_le_sum (fun u _ => hrec.1 w' s u) (Finset.mem_univ w)
              _ = 1 := hrec.2 w' s
          linarith [mul_le_mul_of_nonneg_left hr1 (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) w w')])
      rw [sum_bscProb_eq_one] at hle; linarith
    have havg_fail_le : ∑ s : S, ∑ w : Fin n → Bool, pWS (w, s) * failOf w s ≤ 1 / 3 := by
      have h1 : ∀ w, ∑ s : S, ss w s * failOf w s ≤ 1 / 3 := by
        intro w
        have hsum_eq : ∑ s : S, ss w s * failOf w s =
            1 - ∑ s : S, ∑ w' : Fin n → Bool, ss w s * bscProb p w w' * rec w' s w := by
          simp_rw [failOf, mul_sub, mul_one, Finset.sum_sub_distrib, hss.2 w]
          congr 1; refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun w' _ => by ring)
        rw [hsum_eq]; linarith [hcorr w]
      calc ∑ s : S, ∑ w : Fin n → Bool, pWS (w, s) * failOf w s
          = ∑ w : Fin n → Bool, pW w * ∑ s : S, ss w s * failOf w s := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by dsimp only [pWS, jointKernelNoAux]; ring)
        _ ≤ ∑ w : Fin n → Bool, pW w * (1 / 3 : ℝ) :=
              Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (h1 w) (hpW.1 w))
        _ = 1 / 3 := by rw [← Finset.sum_mul, hpW.2, one_mul]
    let goodE : S → Prop := fun s =>
      0 < margSnd pWS s ∧ avgMinEntropy pWS - 1 ≤ minEntropy (condDist pWS s)
    let goodF : S → Prop := fun s =>
      0 < margSnd pWS s ∧ ∑ w : Fin n → Bool, condDist pWS s w * failOf w s ≤ 3 / 4
    have hprobE : ∑ s : S, (if goodE s then margSnd pWS s else 0) ≥ 1 / 2 := by
      have h := (prove_claim_2 (Fin n → Bool) S Unit).1 pWS (1 / 2) hpWS (by norm_num)
      have hlog : log2 (1 / (1 / 2 : ℝ)) = 1 := by norm_num; exact log2_two
      rw [hlog] at h; linarith
    have hprobF : ∑ s : S, (if goodF s then margSnd pWS s else 0) ≥ 5 / 9 := by
      have hbadF : ∑ s : S, (if 0 < margSnd pWS s ∧ ¬ (∑ w, condDist pWS s w * failOf w s ≤ 3 / 4)
          then margSnd pWS s else 0) ≤ 4 / 9 := by
        have hm : (3 / 4 : ℝ) * ∑ s : S,
            (if 0 < margSnd pWS s ∧ ¬ (∑ w, condDist pWS s w * failOf w s ≤ 3 / 4)
              then margSnd pWS s else 0) ≤ 1 / 3 := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum (fun s _ => ?_)) havg_fail_le
          split_ifs with hs
          · have heq : ∑ w, pWS (w, s) * failOf w s =
                margSnd pWS s * ∑ w, condDist pWS s w * failOf w s := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => ?_)
              dsimp only [condDist]; have hne := ne_of_gt hs.1; field_simp [hne]
            rw [heq]; have hgt : 3 / 4 < ∑ w, condDist pWS s w * failOf w s := lt_of_not_ge hs.2
            nlinarith [hs.1]
          · rw [mul_zero]; exact Finset.sum_nonneg (fun w _ => mul_nonneg (hpWS.1 (w, s)) (hfail_nn w s))
        linarith
      have hsplit : ∑ s : S, (if goodF s then margSnd pWS s else 0) +
          ∑ s : S, (if 0 < margSnd pWS s ∧ ¬ (∑ w, condDist pWS s w * failOf w s ≤ 3 / 4)
            then margSnd pWS s else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ s : S, _ = ∑ s : S, margSnd pWS s := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              by_cases hs : 0 < margSnd pWS s
              · by_cases hf : ∑ w, condDist pWS s w * failOf w s ≤ 3 / 4
                · simp [goodF, hs, hf]
                · simp [goodF, hs, hf]
              · have h0 : margSnd pWS s = 0 :=
                  le_antisymm (not_lt.mp hs) (Finset.sum_nonneg (fun w _ => hpWS.1 (w, s)))
                simp [goodF, hs, h0]
          _ = 1 := (isProb_margSnd hpWS).2
      linarith
    obtain ⟨s₀, hE0, hF0⟩ : ∃ s₀ : S, goodE s₀ ∧ goodF s₀ := by
      by_contra h; push Not at h
      have hle : ∑ s : S, (if goodE s then margSnd pWS s else 0) +
          ∑ s : S, (if goodF s then margSnd pWS s else 0) ≤ 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ s : S, _ ≤ ∑ s : S, margSnd pWS s :=
              Finset.sum_le_sum (fun s _ => by
                by_cases hE : goodE s
                · have hF := h s hE; simp [hE, hF]
                · by_cases hF : goodF s <;> simp [hE, hF, (isProb_margSnd hpWS).1 s])
          _ = 1 := (isProb_margSnd hpWS).2
      linarith
    let q := condDist pWS s₀
    have hq : IsProb q := isProb_condDist hpWS.1 hE0.1
    let A := Finset.univ.filter (fun w : Fin n → Bool => failOf w s₀ ≤ 7 / 8)
    have hA_prob : ∑ w ∈ A, q w ≥ 1 / 7 := by
      have hbad : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => ¬ failOf w s₀ ≤ 7 / 8), q w ≤ 6 / 7 := by
        have hm : (7 / 8 : ℝ) * ∑ w ∈ Finset.univ.filter (fun w => ¬ failOf w s₀ ≤ 7 / 8), q w ≤ 3 / 4 := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum (fun w hw => ?_))
            (le_trans (Finset.sum_le_univ_sum_of_nonneg (fun w => mul_nonneg (hq.1 w) (hfail_nn w s₀))) hF0.2)
          have hgt : 7 / 8 < failOf w s₀ := lt_of_not_ge (Finset.mem_filter.mp hw).2
          nlinarith [hq.1 w]
        linarith
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => failOf w s₀ ≤ 7 / 8) q
      rw [hq.2] at htot
      linarith
    have hq_max : maxProb q ≤ (2 : ℝ) ^ (-(avgMinEntropy pWS - 1)) :=
      (minEntropy_ge_iff hq).mp hE0.2
    have hA_card : (1 / 14 : ℝ) * (2 : ℝ) ^ (avgMinEntropy pWS) ≤ (A.card : ℝ) := by
      have h1 : (1 / 7 : ℝ) ≤ (A.card : ℝ) * maxProb q := by
        calc (1 / 7 : ℝ) ≤ ∑ w ∈ A, q w := hA_prob
          _ ≤ ∑ _w ∈ A, maxProb q := Finset.sum_le_sum (fun w _ => le_maxProb q w)
          _ = (A.card : ℝ) * maxProb q := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (2 : ℝ) ^ (-(avgMinEntropy pWS - 1)) = 2 * (2 : ℝ) ^ (-avgMinEntropy pWS) := by
        rw [show -(avgMinEntropy pWS - 1) = 1 + (-avgMinEntropy pWS) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have h3 : (1 / 7 : ℝ) ≤ (A.card : ℝ) * (2 * (2 : ℝ) ^ (-avgMinEntropy pWS)) :=
        le_trans h1 (by rw [← h2]; exact mul_le_mul_of_nonneg_left hq_max (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (avgMinEntropy pWS)))
      rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
          Real.rpow_zero, mul_one] at hmul
      linarith
    let R : ℝ := 2 * Real.sqrt (n : ℝ)
    have hR_nn : 0 ≤ R := by positivity
    have hshell : ∀ w : Fin n → Bool,
        ∑ w' : Fin n → Bool, (if R < |(hammingDist w w' : ℝ) - (n : ℝ) * p| then bscProb p w w' else 0) ≤
          1 / 16 := by
      intro w
      have hvar : ∑ w' : Fin n → Bool, bscProb p w w' * ((hammingDist w w' : ℝ) - (n : ℝ) * p) ^ 2 =
          (n : ℝ) * p * (1 - p) := by
        have hmean : ∑ w' : Fin n → Bool, bscProb p w w' * (hammingDist w w' : ℝ) = (n : ℝ) * p := by
          rw [sum_bscProb_eq_sum_wt w (fun k => (k : ℝ))]
          have hshift : ∀ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k) * (k : ℝ)) =
              (n : ℝ) * p * (if k = 0 then 0 else
                (Nat.choose (n - 1) (k - 1) : ℝ) * (p ^ (k - 1) * (1 - p) ^ ((n - 1) - (k - 1)))) := by
            intro k _; by_cases hk0 : k = 0
            · simp [hk0]
            · simp only [hk0, ↓reduceIte]
              have hch : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
                have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
                rw [show k - 1 + 1 = k by omega, show n - 1 + 1 = n by omega] at this; linarith
              have hchr : (k : ℝ) * (Nat.choose n k : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) := by
                exact_mod_cast hch
              have hp_eq : p ^ k = p * p ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]; ring
              have hsub_eq : (n - 1) - (k - 1) = n - k := by omega
              rw [hp_eq, hsub_eq]
              calc (Nat.choose n k : ℝ) * (p * p ^ (k - 1) * (1 - p) ^ (n - k) * (k : ℝ))
                  = ((k : ℝ) * (Nat.choose n k : ℝ)) * (p * p ^ (k - 1) * (1 - p) ^ (n - k)) := by ring
                _ = (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) * (p * p ^ (k - 1) * (1 - p) ^ (n - k)) := by rw [hchr]
                _ = (n : ℝ) * p * ((Nat.choose (n - 1) (k - 1) : ℝ) * (p ^ (k - 1) * (1 - p) ^ (n - k))) := by ring
          rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum]
          have hsum_bin : ∑ k ∈ Finset.range (n + 1),
              (if k = 0 then (0 : ℝ) else
                (Nat.choose (n - 1) (k - 1) : ℝ) * (p ^ (k - 1) * (1 - p) ^ ((n - 1) - (k - 1)))) = 1 := by
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
            calc ∑ k ∈ Finset.range n, (Nat.choose (n - 1) k : ℝ) * (p ^ k * (1 - p) ^ ((n - 1) - k))
                = ∑ k ∈ Finset.range ((n - 1) + 1), p ^ k * (1 - p) ^ ((n - 1) - k) * (Nat.choose (n - 1) k : ℝ) := by
                    rw [show (n - 1) + 1 = n by omega]
                    exact Finset.sum_congr rfl (fun k _ => by ring)
              _ = (p + (1 - p)) ^ (n - 1) := (add_pow p (1 - p) (n - 1)).symm
              _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]
          rw [hsum_bin, mul_one]
        have hsq : ∑ w' : Fin n → Bool, bscProb p w w' * ((hammingDist w w' : ℝ) * ((hammingDist w w' : ℝ) - 1)) =
            (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
          rw [sum_bscProb_eq_sum_wt w (fun k => (k : ℝ) * ((k : ℝ) - 1))]
          by_cases hn1 : n = 1
          · subst hn1; simp [Finset.sum_range_succ]
          · have hn2 : 2 ≤ n := by omega
            have hshift : ∀ k ∈ Finset.range (n + 1),
                (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k) * ((k : ℝ) * ((k : ℝ) - 1))) =
                (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 * (if k < 2 then 0 else
                  (Nat.choose (n - 2) (k - 2) : ℝ) * (p ^ (k - 2) * (1 - p) ^ ((n - 2) - (k - 2)))) := by
              intro k _; by_cases hk2 : k < 2
              · interval_cases k <;> simp
              · simp only [hk2, ↓reduceIte]
                have hc1 : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
                  have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
                  rw [show k - 1 + 1 = k by omega, show n - 1 + 1 = n by omega] at this; linarith
                have hc2 : (k - 1) * Nat.choose (n - 1) (k - 1) = (n - 1) * Nat.choose (n - 2) (k - 2) := by
                  have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
                  rw [show k - 2 + 1 = k - 1 by omega, show n - 2 + 1 = n - 1 by omega] at this; linarith
                have hchr : (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ) =
                    (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ) := by
                  have hnat : k * (k - 1) * Nat.choose n k = n * (n - 1) * Nat.choose (n - 2) (k - 2) := by
                    calc k * (k - 1) * Nat.choose n k = (k - 1) * (k * Nat.choose n k) := by ring
                      _ = (k - 1) * (n * Nat.choose (n - 1) (k - 1)) := by rw [hc1]
                      _ = n * ((k - 1) * Nat.choose (n - 1) (k - 1)) := by ring
                      _ = n * ((n - 1) * Nat.choose (n - 2) (k - 2)) := by rw [hc2]
                      _ = n * (n - 1) * Nat.choose (n - 2) (k - 2) := by ring
                  have hcast : ((k * (k - 1) * Nat.choose n k : ℕ) : ℝ) =
                      ((n * (n - 1) * Nat.choose (n - 2) (k - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
                  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
                    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
                  exact hcast
                have hp_eq : p ^ k = p ^ 2 * p ^ (k - 2) := by rw [← pow_add]; congr 1; omega
                have hsub_eq : (n - 2) - (k - 2) = n - k := by omega
                rw [hp_eq, hsub_eq]
                calc (Nat.choose n k : ℝ) * (p ^ 2 * p ^ (k - 2) * (1 - p) ^ (n - k) * ((k : ℝ) * ((k : ℝ) - 1)))
                    = ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ)) * (p ^ 2 * p ^ (k - 2) * (1 - p) ^ (n - k)) := by ring
                  _ = (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ) *
                        (p ^ 2 * p ^ (k - 2) * (1 - p) ^ (n - k)) := by rw [hchr]
                  _ = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 *
                        ((Nat.choose (n - 2) (k - 2) : ℝ) * (p ^ (k - 2) * (1 - p) ^ (n - k))) := by ring
            rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum]
            have hsum_bin : ∑ k ∈ Finset.range (n + 1),
                (if k < 2 then (0 : ℝ) else
                  (Nat.choose (n - 2) (k - 2) : ℝ) * (p ^ (k - 2) * (1 - p) ^ ((n - 2) - (k - 2)))) = 1 := by
              rw [show n + 1 = (n - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ↓reduceIte, add_zero]
              have hcongr : ∀ k ∈ Finset.range (n - 1),
                  (if k + 1 + 1 < 2 then (0 : ℝ) else
                    (Nat.choose (n - 2) (k + 1 + 1 - 2) : ℝ) *
                      (p ^ (k + 1 + 1 - 2) * (1 - p) ^ ((n - 2) - (k + 1 + 1 - 2)))) =
                  (Nat.choose (n - 2) k : ℝ) * (p ^ k * (1 - p) ^ ((n - 2) - k)) := by
                intro k _; simp [show ¬ k + 1 + 1 < 2 by omega]
              rw [Finset.sum_congr rfl hcongr, show n - 1 = (n - 2) + 1 by omega]
              calc ∑ k ∈ Finset.range ((n - 2) + 1), (Nat.choose (n - 2) k : ℝ) * (p ^ k * (1 - p) ^ ((n - 2) - k))
                  = ∑ k ∈ Finset.range ((n - 2) + 1), p ^ k * (1 - p) ^ ((n - 2) - k) * (Nat.choose (n - 2) k : ℝ) :=
                      Finset.sum_congr rfl (fun k _ => by ring)
                _ = (p + (1 - p)) ^ (n - 2) := (add_pow p (1 - p) (n - 2)).symm
                _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]
            rw [hsum_bin, mul_one]
        have hexp : ∀ w' : Fin n → Bool,
            bscProb p w w' * ((hammingDist w w' : ℝ) - (n : ℝ) * p) ^ 2 =
            bscProb p w w' * ((hammingDist w w' : ℝ) * ((hammingDist w w' : ℝ) - 1)) +
              (1 - 2 * (n : ℝ) * p) * (bscProb p w w' * (hammingDist w w' : ℝ)) +
              ((n : ℝ) * p) ^ 2 * bscProb p w w' := fun w' => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hmean, sum_bscProb_eq_one]
        ring
      have hcheb : R ^ 2 *
          ∑ w' : Fin n → Bool,
            (if R < |(hammingDist w w' : ℝ) - (n : ℝ) * p| then bscProb p w w' else 0) ≤
          (n : ℝ) * p * (1 - p) := by
        rw [← hvar, Finset.mul_sum]
        refine Finset.sum_le_sum (fun w' _ => ?_)
        split_ifs with hgt
        · rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) w w')
          rw [← sq_abs ((hammingDist w w' : ℝ) - (n : ℝ) * p)]
          exact pow_le_pow_left₀ hR_nn (le_of_lt hgt) 2
        · rw [mul_zero]
          exact mul_nonneg (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) w w') (sq_nonneg _)
      have hR2 : R ^ 2 = 4 * (n : ℝ) := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]; norm_num
      have hvar_le : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      rw [hR2] at hcheb
      nlinarith
    have hprob_ub : ∀ w w' : Fin n → Bool,
        |(hammingDist w w' : ℝ) - (n : ℝ) * p| ≤ R →
        bscProb p w w' ≤ (2 : ℝ) ^ (-(n : ℝ) * binEntropy p + R * log2 ((1 - p) / p)) := by
      intro w w' hshell_mem
      have hpos : 0 < bscProb p w w' := mul_pos (pow_pos hp0 _) (pow_pos (by linarith) _)
      rw [← two_rpow_log2 hpos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold bscProb
      rw [log2_mul (pow_pos hp0 _) (pow_pos (by linarith) _), log2_pow, log2_pow]
      have hd_le : hammingDist w w' ≤ n := by
        calc hammingDist w w' ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      rw [Nat.cast_sub hd_le]
      have hlog_eq : (hammingDist w w' : ℝ) * log2 p + ((n : ℝ) - (hammingDist w w' : ℝ)) * log2 (1 - p) =
          -(n : ℝ) * binEntropy p - ((hammingDist w w' : ℝ) - (n : ℝ) * p) * log2 ((1 - p) / p) := by
        rw [log2_div (by linarith) hp0]; unfold binEntropy; ring
      rw [hlog_eq]
      have hbd := (abs_le.mp hshell_mem).1
      nlinarith
    have hpack_w : ∀ w ∈ A,
        (1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) ≤
          ∑ w' : Fin n → Bool, rec w' s₀ w := by
      intro w hw
      have hfail_w : failOf w s₀ ≤ 7 / 8 := (Finset.mem_filter.mp hw).2
      have hsucc : 1 / 8 ≤ ∑ w' : Fin n → Bool, bscProb p w w' * rec w' s₀ w := by
        dsimp only [failOf] at hfail_w; linarith
      have hout : ∑ w' : Fin n → Bool,
          (if R < |(hammingDist w w' : ℝ) - (n : ℝ) * p| then bscProb p w w' * rec w' s₀ w else 0) ≤
          1 / 16 := by
        refine le_trans (Finset.sum_le_sum (fun w' _ => ?_)) (hshell w)
        split_ifs
        · have hr1 : rec w' s₀ w ≤ 1 := by
            calc rec w' s₀ w ≤ ∑ u, rec w' s₀ u := Finset.single_le_sum (fun u _ => hrec.1 w' s₀ u) (Finset.mem_univ w)
              _ = 1 := hrec.2 w' s₀
          linarith [mul_le_mul_of_nonneg_left hr1 (bscProb_nonneg (le_of_lt hp0) (le_of_lt hp1) w w')]
        · rfl
      have hin : 1 / 16 ≤ ∑ w' : Fin n → Bool,
          (if |(hammingDist w w' : ℝ) - (n : ℝ) * p| ≤ R then bscProb p w w' * rec w' s₀ w else 0) := by
        have htot : ∑ w' : Fin n → Bool,
            ((if |(hammingDist w w' : ℝ) - (n : ℝ) * p| ≤ R then bscProb p w w' * rec w' s₀ w else 0) +
             (if R < |(hammingDist w w' : ℝ) - (n : ℝ) * p| then bscProb p w w' * rec w' s₀ w else 0)) =
            ∑ w' : Fin n → Bool, bscProb p w w' * rec w' s₀ w :=
          Finset.sum_congr rfl (fun w' _ => by
            by_cases h : |(hammingDist w w' : ℝ) - (n : ℝ) * p| ≤ R
            · simp [h, not_lt.mpr h]
            · simp [h, lt_of_not_ge h])
        rw [Finset.sum_add_distrib] at htot; linarith
      have hdiv : 1 / 16 ≤ (2 : ℝ) ^ (-(n : ℝ) * binEntropy p + R * log2 ((1 - p) / p)) *
          ∑ w' : Fin n → Bool, rec w' s₀ w := by
        rw [Finset.mul_sum]
        refine le_trans hin (Finset.sum_le_sum (fun w' _ => ?_))
        split_ifs with hmem
        · exact mul_le_mul_of_nonneg_right (hprob_ub w w' hmem) (hrec.1 w' s₀ w)
        · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (hrec.1 w' s₀ w)
      have hmul := mul_le_mul_of_nonneg_right hdiv
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p))))
      rw [show (2 : ℝ) ^ (-(n : ℝ) * binEntropy p + R * log2 ((1 - p) / p)) *
          (∑ w', rec w' s₀ w) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) =
          (∑ w', rec w' s₀ w) *
          ((2 : ℝ) ^ (-(n : ℝ) * binEntropy p + R * log2 ((1 - p) / p)) *
           (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p))) by ring,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -(n : ℝ) * binEntropy p + R * log2 ((1 - p) / p) +
            ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) = 0 by ring,
          Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hpack_tot : (A.card : ℝ) * (1 / 16 : ℝ) *
        (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) ≤ (2 : ℝ) ^ (n : ℝ) := by
      calc (A.card : ℝ) * (1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p))
          = ∑ _w ∈ A, (1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ w ∈ A, ∑ w' : Fin n → Bool, rec w' s₀ w := Finset.sum_le_sum hpack_w
        _ = ∑ w' : Fin n → Bool, ∑ w ∈ A, rec w' s₀ w := Finset.sum_comm
        _ ≤ ∑ w' : Fin n → Bool, ∑ w : Fin n → Bool, rec w' s₀ w :=
              Finset.sum_le_sum (fun w' _ => Finset.sum_le_univ_sum_of_nonneg (fun w => hrec.1 w' s₀ w))
        _ = (Fintype.card (Fin n → Bool) : ℝ) := by simp [hrec.2]
        _ = (2 : ℝ) ^ (n : ℝ) := by rw [card_fin_bool, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hfinal : (2 : ℝ) ^ (avgMinEntropy pWS + (n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) ≤
        224 * (2 : ℝ) ^ (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hA_card
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)))))
      have hl : (1 / 14 : ℝ) * (2 : ℝ) ^ (avgMinEntropy pWS) *
          ((1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p))) =
          (224 : ℝ)⁻¹ * (2 : ℝ) ^ (avgMinEntropy pWS + (n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) := by
        have hadd : (2 : ℝ) ^ (avgMinEntropy pWS) *
            (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) =
            (2 : ℝ) ^ (avgMinEntropy pWS + (n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [← hadd]; ring
      rw [hl] at h1
      have h2 : (224 : ℝ)⁻¹ * (2 : ℝ) ^ (avgMinEntropy pWS + (n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) ≤ (2 : ℝ) ^ (n : ℝ) :=
        le_trans h1 (by linarith [show (A.card : ℝ) * ((1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p))) =
          (A.card : ℝ) * (1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binEntropy p - R * log2 ((1 - p) / p)) by ring, hpack_tot])
      linarith
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hfinal
    rw [log2_two_rpow, log2_mul (by norm_num : (0 : ℝ) < 224) (Real.rpow_pos_of_pos (by norm_num) _),
        log2_two_rpow] at hlog
    have hfn_eq : (n : ℝ) * f n = R * log2 ((1 - p) / p) + log2 224 := by
      dsimp only [f, R]
      rw [if_neg hn0]
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
      field_simp [ne_of_gt hsq_pos, ne_of_gt hn_pos]
      nlinarith [hsq]
    linarith

/-! #### Appendix C: Coding Lower Bounds (Lemmas C.1 & C.2) -/

private lemma le_maxCodeSize {M : Type} [DecidableEq M] (ms : IntMetric M) (t : ℕ)
    {S C : Finset M} (hsub : C ⊆ S) (hcode : IsErrorCorrectingCode ms C t) :
    C.card ≤ maxCodeSize ms t S := by
  classical
  unfold maxCodeSize
  exact Finset.le_sup (f := id)
    (Finset.mem_image.mpr ⟨C, by simpa only [Finset.mem_filter, Finset.mem_powerset] using ⟨hsub, hcode⟩, rfl⟩)

private lemma maxCodeSize_univ_eq {M : Type} [Fintype M] [DecidableEq M]
    (ms : IntMetric M) (t m : ℕ) (hM : Fintype.card M = 2 ^ m) :
    minSubsetCodeSize ms t m = maxCodeSize ms t Finset.univ := by
  have hpc : (Finset.univ.powersetCard (2 ^ m) : Finset (Finset M)) = {Finset.univ} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hc => Finset.eq_univ_of_card S (hc.trans hM.symm), fun h => by rw [h, Finset.card_univ, hM]⟩
  unfold minSubsetCodeSize
  simp [hpc]

private lemma uniform_subset_prob {M : Type} [Fintype M] [DecidableEq M]
    {S : Finset M} {m : ℕ} (hS : S.card = 2 ^ m) :
    let pW : M → ℝ := fun w => if w ∈ S then (2 : ℝ) ^ (-(m : ℝ)) else 0
    IsProb pW ∧ m ≤ minEntropy pW := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hprob : IsProb (fun w : M => if w ∈ S then (2 : ℝ) ^ (-(m : ℝ)) else 0) :=
    ⟨fun w => by by_cases hw : w ∈ S <;> simp [hw, le_of_lt hpos], by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun w => w ∈ S) = S by ext w; simp,
          Finset.sum_const, nsmul_eq_mul, hS, Nat.cast_pow, Nat.cast_ofNat,
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp⟩
  refine ⟨hprob, (minEntropy_ge_iff hprob).mpr ?_⟩
  unfold maxProb
  split_ifs with hne
  · exact Finset.sup'_le hne _ (fun w _ => by split_ifs; rfl; exact le_of_lt hpos)
  · exact le_of_lt hpos

/-- Lemma C.1 (lem:ff-lower): Coding lower bound for secure sketches. -/
def claim_22 : Prop :=
  ∀ (M S : Type) [Fintype M] [Fintype S] [DecidableEq M]
    (ms : IntMetric M) (ss : M → S → ℝ) (rec : M → S → M → ℝ) (m t : ℕ) (m' : ℝ),
    2 ^ m ≤ Fintype.card M →
    IsSecureSketch ms ss rec m m' t →
    m' ≤ log2 (minSubsetCodeSize ms t m : ℝ) ∧
    (Fintype.card M = 2 ^ m → m' ≤ log2 (maxCodeSize ms t Finset.univ : ℝ))

theorem prove_claim_22 : claim_22 := by
  classical
  intro M S _ _ _ ms ss rec m t m' hM hss
  have hmain : ∀ A : Finset M, A.card = 2 ^ m → m' ≤ log2 (maxCodeSize ms t A : ℝ) := by
    intro A hA
    let pW : M → ℝ := fun w => if w ∈ A then (2 : ℝ) ^ (-(m : ℝ)) else 0
    have ⟨hpW, hmW⟩ := uniform_subset_prob hA
    let pWS : M × S → ℝ := jointKernelNoAux pW ss
    have hpWS : IsProb pWS := isProb_jointKernelNoAux hpW hss.1
    have hpred : avgPred pWS ≤ (2 : ℝ) ^ (-m') :=
      (avgMinEntropy_ge_iff hpWS).mp (hss.2.2.2 pW hpW hmW)
    have hex_s : ∃ s : S, 0 < margSnd pWS s ∧ maxProb (condDist pWS s) ≤ (2 : ℝ) ^ (-m') := by
      by_contra h; push Not at h
      have hgt : (2 : ℝ) ^ (-m') < avgPred pWS := by
        rw [avgPred_eq_sum_cond pWS hpWS.1]
        have hsum_pos : (Finset.univ.filter (fun s : S => 0 < margSnd pWS s)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h0 : ∑ s : S, margSnd pWS s = 0 := Finset.sum_eq_zero (fun s _ => by
            by_contra hne
            have hpos := lt_of_le_of_ne ((isProb_margSnd hpWS).1 s) (Ne.symm hne)
            have : s ∈ Finset.univ.filter (fun s => 0 < margSnd pWS s) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
            rw [hempty] at this; simp at this)
          linarith [(isProb_margSnd hpWS).2]
        calc (2 : ℝ) ^ (-m') = ∑ s : S, margSnd pWS s * (2 : ℝ) ^ (-m') := by
              rw [← Finset.sum_mul, (isProb_margSnd hpWS).2, one_mul]
          _ < ∑ s : S, margSnd pWS s * maxProb (condDist pWS s) := by
              refine Finset.sum_lt_sum (fun s _ => ?_) ?_
              · by_cases hs : 0 < margSnd pWS s
                · exact mul_le_mul_of_nonneg_left (le_of_lt (h s hs)) (le_of_lt hs)
                · have h0 : margSnd pWS s = 0 := le_antisymm (not_lt.mp hs) ((isProb_margSnd hpWS).1 s)
                  simp [h0]
              · obtain ⟨s, hs⟩ := hsum_pos
                have hs_pos := (Finset.mem_filter.mp hs).2
                exact ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left (h s hs_pos) hs_pos⟩
      linarith
    obtain ⟨s₀, hs₀, hmp⟩ := hex_s
    let T : Finset M := A.filter (fun w => 0 < ss w s₀)
    have hT_card : (2 : ℝ) ^ m' ≤ (T.card : ℝ) := by
      have h1 : (1 : ℝ) ≤ (T.card : ℝ) * maxProb (condDist pWS s₀) := by
        calc (1 : ℝ) = ∑ w : M, condDist pWS s₀ w := (isProb_condDist hpWS.1 hs₀).2.symm
          _ = ∑ w ∈ T, condDist pWS s₀ w := (Finset.sum_subset (Finset.subset_univ T) (fun w _ hw => by
                simp only [T, Finset.mem_filter, not_and] at hw
                dsimp only [condDist, pWS, jointKernelNoAux, pW]
                by_cases hA_w : w ∈ A
                · have h0 : ss w s₀ = 0 := le_antisymm (not_lt.mp (hw hA_w)) (hss.1.1 w s₀)
                  simp [hA_w, h0]
                · simp [hA_w])).symm
          _ ≤ ∑ _w ∈ T, maxProb (condDist pWS s₀) := Finset.sum_le_sum (fun w _ => le_maxProb _ w)
          _ = (T.card : ℝ) * maxProb (condDist pWS s₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hmp (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) m'))
      rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
          Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hT_code : IsErrorCorrectingCode ms T t := by
      intro w' c₁ c₂ hc₁ hc₂ h1 h2
      by_contra hne
      have hr1 : rec w' s₀ c₁ = 1 := hss.2.2.1 c₁ w' s₀ (by rw [ms.dis_symm]; exact h1) (Finset.mem_filter.mp hc₁).2
      have hr2 : rec w' s₀ c₂ = 1 := hss.2.2.1 c₂ w' s₀ (by rw [ms.dis_symm]; exact h2) (Finset.mem_filter.mp hc₂).2
      have hsum : rec w' s₀ c₁ + rec w' s₀ c₂ ≤ ∑ u : M, rec w' s₀ u := by
        calc rec w' s₀ c₁ + rec w' s₀ c₂
            = ∑ u ∈ ({c₁, c₂} : Finset M), rec w' s₀ u := (Finset.sum_pair hne).symm
          _ ≤ ∑ u : M, rec w' s₀ u := Finset.sum_le_univ_sum_of_nonneg (fun u => hss.2.1.1 w' s₀ u)
      linarith [hss.2.1.2 w' s₀]
    have hle : T.card ≤ maxCodeSize ms t A := le_maxCodeSize ms t (Finset.filter_subset _ _) hT_code
    exact (le_log2_iff (Nat.cast_pos.mpr (lt_of_lt_of_le (by
      have : (0 : ℝ) < (2 : ℝ) ^ m' := Real.rpow_pos_of_pos (by norm_num) _
      by_contra h0; push Not at h0
      have hTc0 : T.card = 0 := by omega
      rw [hTc0, Nat.cast_zero] at hT_card; linarith) hle))).mpr (le_trans hT_card (Nat.cast_le.mpr hle))
  have hne : (Finset.univ.powersetCard (2 ^ m) : Finset (Finset M)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hM)
  have h1 : m' ≤ log2 (minSubsetCodeSize ms t m : ℝ) := by
    unfold minSubsetCodeSize; rw [dif_pos hne]
    obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_inf' hne (fun S => maxCodeSize ms t S)
    rw [heq]; exact hmain A (Finset.mem_powersetCard.mp hA).2
  refine ⟨h1, fun heq => ?_⟩
  rw [← maxCodeSize_univ_eq ms t m heq]
  exact h1

/-- Lemma C.2 (lem:fe-lower): Coding lower bound for fuzzy extractors. -/
def claim_23 : Prop :=
  ∀ (M P : Type) [Fintype M] [Fintype P] [DecidableEq M]
    (ms : IntMetric M) (m ℓ t : ℕ) (ε : ℝ)
    (gen : M → (Fin ℓ → Bool) × P → ℝ) (rep : M → P → (Fin ℓ → Bool) → ℝ),
    2 ^ m ≤ Fintype.card M → 0 ≤ ε → ε < 1 →
    IsFuzzyExtractor ms ℓ gen rep m t ε →
    (ℓ : ℝ) ≤ log2 (minSubsetCodeSize ms t m : ℝ) - log2 (1 - ε) ∧
    (Fintype.card M = 2 ^ m → (ℓ : ℝ) ≤ log2 (maxCodeSize ms t Finset.univ : ℝ) - log2 (1 - ε))

theorem prove_claim_23 : claim_23 := by
  classical
  intro M P _ _ _ ms m ℓ t ε gen rep hM hε0 hε1 hfe
  have hmain : ∀ A : Finset M, A.card = 2 ^ m →
      (ℓ : ℝ) ≤ log2 (maxCodeSize ms t A : ℝ) - log2 (1 - ε) := by
    intro A hA
    let pW : M → ℝ := fun w => if w ∈ A then (2 : ℝ) ^ (-(m : ℝ)) else 0
    have ⟨hpW, hmW⟩ := uniform_subset_prob hA
    let pRP : (Fin ℓ → Bool) × P → ℝ := fun rp => ∑ w : M, pW w * gen w rp
    have hpRP : IsProb pRP := by
      refine ⟨fun rp => Finset.sum_nonneg (fun w _ => mul_nonneg (hpW.1 w) (hfe.1.1 w rp)), ?_⟩
      calc ∑ rp, ∑ w, pW w * gen w rp = ∑ w, pW w * ∑ rp, gen w rp := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun w _ => (Finset.mul_sum ..).symm)
        _ = 1 := by simp_rw [hfe.1.2, mul_one]; exact hpW.2
    have hsd := hfe.2.2.2 pW hpW hmW
    have hsd_sum : statDist pRP (fun rp => (2 : ℝ) ^ (-(ℓ : ℝ)) * margSnd pRP rp.2) =
        ∑ p : P, margSnd pRP p *
          statDist (condDist pRP p) (fun _ : Fin ℓ → Bool => (2 : ℝ) ^ (-(ℓ : ℝ))) := by
      unfold statDist
      rw [Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp0 : margSnd pRP p = 0
      · have hall : ∀ r, pRP (r, p) = 0 := fun r =>
          le_antisymm (by
            calc pRP (r, p) ≤ ∑ r', pRP (r', p) :=
                  Finset.single_le_sum (fun r' _ => hpRP.1 (r', p)) (Finset.mem_univ r)
              _ = 0 := hp0) (hpRP.1 (r, p))
        simp [hp0, hall]
      · have hpos : 0 < margSnd pRP p := lt_of_le_of_ne ((isProb_margSnd hpRP).1 p) (Ne.symm hp0)
        have hfac : ∀ r, |pRP (r, p) - (2 : ℝ) ^ (-(ℓ : ℝ)) * margSnd pRP p| =
            margSnd pRP p * |condDist pRP p r - (2 : ℝ) ^ (-(ℓ : ℝ))| := by
          intro r
          have : pRP (r, p) - (2 : ℝ) ^ (-(ℓ : ℝ)) * margSnd pRP p =
              margSnd pRP p * (condDist pRP p r - (2 : ℝ) ^ (-(ℓ : ℝ))) := by
            dsimp only [condDist]; field_simp [ne_of_gt hpos]
          rw [this, abs_mul, abs_of_pos hpos]
        simp_rw [hfac, ← Finset.mul_sum]; ring
    have heq_ref : (fun rp : (Fin ℓ → Bool) × P => (2 : ℝ) ^ (-(ℓ : ℝ)) * ∑ w, ∑ r, pW w * gen w (r, rp.2)) =
        (fun rp => (2 : ℝ) ^ (-(ℓ : ℝ)) * margSnd pRP rp.2) := by
      ext ⟨r, p⟩; dsimp only [margSnd, pRP]; rw [Finset.sum_comm]
    rw [heq_ref, hsd_sum] at hsd
    have hex_p : ∃ p₀ : P, 0 < margSnd pRP p₀ ∧
        statDist (condDist pRP p₀) (fun _ : Fin ℓ → Bool => (2 : ℝ) ^ (-(ℓ : ℝ))) ≤ ε := by
      by_contra h; push Not at h
      have hne : (Finset.univ.filter (fun p : P => 0 < margSnd pRP p)).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : ∑ p : P, margSnd pRP p = 0 := Finset.sum_eq_zero (fun p _ => by
          by_contra hne
          have hpos := lt_of_le_of_ne ((isProb_margSnd hpRP).1 p) (Ne.symm hne)
          have : p ∈ Finset.univ.filter (fun p => 0 < margSnd pRP p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          rw [hempty] at this; simp at this)
        linarith [(isProb_margSnd hpRP).2]
      have hgt : ε < ∑ p : P, margSnd pRP p *
          statDist (condDist pRP p) (fun _ : Fin ℓ → Bool => (2 : ℝ) ^ (-(ℓ : ℝ))) := by
        calc ε = ∑ p : P, margSnd pRP p * ε := by rw [← Finset.sum_mul, (isProb_margSnd hpRP).2, one_mul]
          _ < _ := Finset.sum_lt_sum (fun p _ => by
              by_cases hp : 0 < margSnd pRP p
              · exact mul_le_mul_of_nonneg_left (le_of_lt (h p hp)) (le_of_lt hp)
              · have h0 : margSnd pRP p = 0 := le_antisymm (not_lt.mp hp) ((isProb_margSnd hpRP).1 p)
                simp [h0]) (by
              obtain ⟨p, hp⟩ := hne
              have hpos := (Finset.mem_filter.mp hp).2
              exact ⟨p, Finset.mem_univ p, mul_lt_mul_of_pos_left (h p hpos) hpos⟩)
      linarith
    obtain ⟨p₀, hp₀, hsd₀⟩ := hex_p
    let T : Finset (Fin ℓ → Bool) := Finset.univ.filter (fun r => 0 < pRP (r, p₀))
    have hT_card : (1 - ε) * (2 : ℝ) ^ (ℓ : ℝ) ≤ (T.card : ℝ) := by
      have hsum_out : ∑ r ∈ Tᶜ, ((2 : ℝ) ^ (-(ℓ : ℝ)) - 0) ≤ statDist (condDist pRP p₀) (fun _ => (2 : ℝ) ^ (-(ℓ : ℝ))) := by
        have hsd_eq : statDist (condDist pRP p₀) (fun _ => (2 : ℝ) ^ (-(ℓ : ℝ))) =
            ∑ r : Fin ℓ → Bool, max ((2 : ℝ) ^ (-(ℓ : ℝ)) - condDist pRP p₀ r) 0 := by
          have hsum_diff : ∑ r : Fin ℓ → Bool, ((2 : ℝ) ^ (-(ℓ : ℝ)) - condDist pRP p₀ r) = 0 := by
            rw [Finset.sum_sub_distrib, (isProb_condDist hpRP.1 hp₀).2]
            simp only [Finset.sum_const, Finset.card_univ, card_fin_bool, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
          have habs : ∀ x : ℝ, |x| = 2 * max x 0 - x := fun x => by
            by_cases hx : 0 ≤ x
            · rw [abs_of_nonneg hx, max_eq_left hx]; ring
            · push Not at hx; rw [abs_of_neg hx, max_eq_right (le_of_lt hx)]; ring
          unfold statDist
          have : ∑ r : Fin ℓ → Bool, |condDist pRP p₀ r - (2 : ℝ) ^ (-(ℓ : ℝ))| =
              ∑ r : Fin ℓ → Bool, |(2 : ℝ) ^ (-(ℓ : ℝ)) - condDist pRP p₀ r| :=
            Finset.sum_congr rfl (fun r _ => abs_sub_comm _ _)
          rw [this]
          simp_rw [habs]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_diff]
          ring
        rw [hsd_eq]
        calc ∑ r ∈ Tᶜ, ((2 : ℝ) ^ (-(ℓ : ℝ)) - 0)
            = ∑ r ∈ Tᶜ, max ((2 : ℝ) ^ (-(ℓ : ℝ)) - condDist pRP p₀ r) 0 := by
                refine Finset.sum_congr rfl (fun r hr => ?_)
                simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have h0 : pRP (r, p₀) = 0 := le_antisymm (not_lt.mp hr) (hpRP.1 (r, p₀))
                simp only [condDist, h0, zero_div, sub_zero, max_eq_left (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))]
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun r => le_max_right _ _)
      have hcard_c : (Tᶜ.card : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) = 1 - (T.card : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
        have hsum_c : T.card + Tᶜ.card = 2 ^ ℓ := by
          have := Finset.card_add_card_compl T
          simpa [card_fin_bool] using this
        have hcast : (Tᶜ.card : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) - (T.card : ℝ) := by
          have : (T.card : ℝ) + (Tᶜ.card : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast hsum_c
          linarith
        rw [hcast, sub_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have h1 : 1 - (T.card : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ ε := by
        have h2 : ∑ r ∈ Tᶜ, ((2 : ℝ) ^ (-(ℓ : ℝ)) - 0) = (Tᶜ.card : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
          simp
        linarith [le_trans hsum_out hsd₀]
      have hmul := mul_le_mul_of_nonneg_right (show 1 - ε ≤ (T.card : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) by linarith)
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ℓ : ℝ)))
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hex_w : ∀ r ∈ T, ∃ w ∈ A, 0 < gen w (r, p₀) := by
      intro r hr
      have hpos : 0 < ∑ w : M, pW w * gen w (r, p₀) := (Finset.mem_filter.mp hr).2
      by_contra h; push Not at h
      have h0 : ∑ w : M, pW w * gen w (r, p₀) = 0 := Finset.sum_eq_zero (fun w _ => by
        by_cases hw : w ∈ A
        · have hg0 : gen w (r, p₀) = 0 := le_antisymm (h w hw) (hfe.1.1 w (r, p₀))
          simp [hg0]
        · simp [pW, hw])
      linarith
    have hdefA : A.Nonempty := Finset.card_pos.mp (by rw [hA]; positivity)
    let wOf : (Fin ℓ → Bool) → M := fun r =>
      if hr : r ∈ T then Classical.choose (hex_w r hr) else Classical.choose hdefA
    have hwOf_mem : ∀ r ∈ T, wOf r ∈ A ∧ 0 < gen (wOf r) (r, p₀) := by
      intro r hr; dsimp only [wOf]; rw [dif_pos hr]; exact Classical.choose_spec (hex_w r hr)
    have hwOf_inj : Set.InjOn wOf T := by
      intro r₁ hr₁ r₂ hr₂ heq
      by_contra hne
      have ⟨_, hg1⟩ := hwOf_mem r₁ hr₁
      have ⟨_, hg2⟩ := hwOf_mem r₂ hr₂
      rw [heq] at hg1
      have h1 : rep (wOf r₂) p₀ r₁ = 1 :=
        hfe.2.2.1 (wOf r₂) (wOf r₂) r₁ p₀ (by rw [(ms.dis_self_eq_zero _ _).mpr rfl]; exact Nat.zero_le t) hg1
      have h2 : rep (wOf r₂) p₀ r₂ = 1 :=
        hfe.2.2.1 (wOf r₂) (wOf r₂) r₂ p₀ (by rw [(ms.dis_self_eq_zero _ _).mpr rfl]; exact Nat.zero_le t) hg2
      have hsum : rep (wOf r₂) p₀ r₁ + rep (wOf r₂) p₀ r₂ ≤ ∑ r : Fin ℓ → Bool, rep (wOf r₂) p₀ r := by
        calc _ = ∑ r ∈ ({r₁, r₂} : Finset (Fin ℓ → Bool)), rep (wOf r₂) p₀ r := (Finset.sum_pair hne).symm
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun r => hfe.2.1.1 (wOf r₂) p₀ r)
      linarith [hfe.2.1.2 (wOf r₂) p₀]
    let C : Finset M := T.image wOf
    have hC_card : C.card = T.card := Finset.card_image_of_injOn hwOf_inj
    have hC_sub : C ⊆ A := fun w hw => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw; exact (hwOf_mem r hr).1
    have hC_code : IsErrorCorrectingCode ms C t := by
      intro w' c₁ c₂ hc₁ hc₂ h1 h2
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hc₂
      by_contra hne
      have hrne : r₁ ≠ r₂ := fun he => hne (by rw [he])
      have hrep1 : rep w' p₀ r₁ = 1 :=
        hfe.2.2.1 (wOf r₁) w' r₁ p₀ (by rw [ms.dis_symm]; exact h1) (hwOf_mem r₁ hr₁).2
      have hrep2 : rep w' p₀ r₂ = 1 :=
        hfe.2.2.1 (wOf r₂) w' r₂ p₀ (by rw [ms.dis_symm]; exact h2) (hwOf_mem r₂ hr₂).2
      have hsum : rep w' p₀ r₁ + rep w' p₀ r₂ ≤ ∑ r : Fin ℓ → Bool, rep w' p₀ r := by
        calc _ = ∑ r ∈ ({r₁, r₂} : Finset (Fin ℓ → Bool)), rep w' p₀ r := (Finset.sum_pair hrne).symm
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun r => hfe.2.1.1 w' p₀ r)
      linarith [hfe.2.1.2 w' p₀]
    have hle : T.card ≤ maxCodeSize ms t A := by
      rw [← hC_card]; exact le_maxCodeSize ms t hC_sub hC_code
    have hlog := log2_le_log2 (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _))
      (le_trans hT_card (Nat.cast_le.mpr hle))
    rw [log2_mul (by linarith) (Real.rpow_pos_of_pos (by norm_num) _), log2_two_rpow] at hlog
    linarith
  have hne : (Finset.univ.powersetCard (2 ^ m) : Finset (Finset M)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hM)
  have h1 : (ℓ : ℝ) ≤ log2 (minSubsetCodeSize ms t m : ℝ) - log2 (1 - ε) := by
    unfold minSubsetCodeSize; rw [dif_pos hne]
    obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_inf' hne (fun S => maxCodeSize ms t S)
    rw [heq]; exact hmain A (Finset.mem_powersetCard.mp hA).2
  refine ⟨h1, fun heq => ?_⟩
  rw [← maxCodeSize_univ_eq ms t m heq]
  exact h1

/-! #### Appendix D: Analysis of the Original Juels-Sudan Construction -/

private lemma ojs_ratio_le_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * log2 ((n : ℝ) / ((n : ℝ) - 1)) ≤ 2 := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  rw [show (n : ℝ) * log2 ((n : ℝ) / ((n : ℝ) - 1)) = log2 (((n : ℝ) / ((n : ℝ) - 1)) ^ n) from (log2_pow n).symm]
  rw [log2_le_iff (pow_pos hpos n), Real.rpow_two]
  norm_num
  by_cases h2 : n = 2
  · subst h2; norm_num
  · by_cases h3 : n = 3
    · subst h3; norm_num
    · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      have hlog : ((n : ℝ) / ((n : ℝ) - 1)) ^ n ≤ Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by
        have hstep : (n : ℝ) / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
          have := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
          have heq : 1 / ((n : ℝ) - 1) + 1 = (n : ℝ) / ((n : ℝ) - 1) := by
            field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]; ring
          linarith
        calc ((n : ℝ) / ((n : ℝ) - 1)) ^ n
            ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ n := pow_le_pow_left₀ (le_of_lt hpos) hstep n
          _ = Real.exp ((n : ℝ) * (1 / ((n : ℝ) - 1))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp ((n : ℝ) / ((n : ℝ) - 1)) := by ring_nf
      have hfrac : (n : ℝ) / ((n : ℝ) - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; linarith
      have hexp43 : Real.exp (4 / 3 : ℝ) ≤ 4 := by
        have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
        have hpow : (Real.exp (4 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have hlt : (Real.exp 1) ^ 4 < (4 : ℝ) ^ 3 := by
          calc (Real.exp 1) ^ 4 < (2.8 : ℝ) ^ 4 := pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
            _ < (4 : ℝ) ^ 3 := by norm_num
        rw [← hpow] at hlt
        by_contra hgt; push Not at hgt
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hgt) 3
        linarith
      exact le_trans hlog (le_trans (Real.exp_le_exp.mpr hfrac) hexp43)

/-- Output space of Original Juels-Sudan (Construction 6): r distinct x-coordinates in F with y-values in F. -/
abbrev OJSVault (F : Type) [Fintype F] [DecidableEq F] (r : ℕ) :=
  Σ dom : {D : Finset F // D.card = r}, dom.val → F

/-- A polynomial of degree < k represented by its coefficients Fin k → F. -/
noncomputable def polyOfCoeffs {F : Type} [Field F] {k : ℕ} (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ i.val

private lemma polyOfCoeffs_coeff {F : Type} [Field F] {k : ℕ} (c : Fin k → F) (j : ℕ) :
    (polyOfCoeffs c).coeff j = if h : j < k then c ⟨j, h⟩ else 0 := by
  unfold polyOfCoeffs
  rw [poly_coeff_sum]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro i _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
      · ring
      · intro he; exact hne (Fin.ext he.symm)
    · simp
  · exact Finset.sum_eq_zero (fun i _ => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])

private lemma polyOfCoeffs_inj_on_set {F : Type} [Field F] [DecidableEq F]
    {k s : ℕ} (hks : k ≤ s) {w : Finset F} (hw : w.card = s) {c₁ c₂ : Fin k → F}
    (heq : ∀ x ∈ w, (polyOfCoeffs c₁).eval x = (polyOfCoeffs c₂).eval x) : c₁ = c₂ := by
  by_contra hne
  have hsub_ne : polyOfCoeffs c₁ - polyOfCoeffs c₂ ≠ 0 := by
    intro h0; apply hne; funext i
    have := congrArg (fun p : Polynomial F => p.coeff i.val) h0
    simp only [Polynomial.coeff_sub, polyOfCoeffs_coeff, i.isLt, ↓reduceDIte, Polynomial.coeff_zero,
      sub_eq_zero] at this
    exact this
  have hdeg : (polyOfCoeffs c₁ - polyOfCoeffs c₂).natDegree < k := by
    by_contra hge; push Not at hge
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    have hc0 : (polyOfCoeffs c₁ - polyOfCoeffs c₂).coeff (polyOfCoeffs c₁ - polyOfCoeffs c₂).natDegree = 0 := by
      rw [Polynomial.coeff_sub, polyOfCoeffs_coeff, polyOfCoeffs_coeff, dif_neg (by omega), dif_neg (by omega), sub_self]
    exact hlc hc0
  have hsub : w ⊆ (polyOfCoeffs c₁ - polyOfCoeffs c₂).roots.toFinset := by
    intro x hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
    rw [heq x hx, sub_self]
  have hrc : s ≤ (polyOfCoeffs c₁ - polyOfCoeffs c₂).natDegree := by
    rw [← hw]
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
  omega

/-- Original Juels-Sudan (Construction 6) randomized sketch kernel. -/
noncomputable def origJSSketch {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (s t r : ℕ) (w : {w : Finset F // w.card = s}) (V : OJSVault F r) : ℝ :=
  if hsub : w.val ⊆ V.1.val then
    let k := s - t
    let n := Fintype.card F
    let goodP := Finset.univ.filter (fun c : Fin k → F =>
      (∀ x : V.1.val, x.val ∈ w.val → V.2 x = (polyOfCoeffs c).eval x.val) ∧
      (∀ x : V.1.val, x.val ∉ w.val → V.2 x ≠ (polyOfCoeffs c).eval x.val))
    (goodP.card : ℝ) * (((n : ℝ) ^ k)⁻¹ * ((Nat.choose (n - s) (r - s) : ℝ)⁻¹) *
      (((n - 1 : ℕ) : ℝ) ^ (r - s))⁻¹)
  else 0

/-- Lemma D.1 (unlabeled, Appendix D): Entropy loss of the original Juels-Sudan scheme. -/
def claim_24 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (s t r : ℕ) (m : ℝ),
    1 ≤ t → t ≤ s → s < r → r ≤ Fintype.card F →
    let n := Fintype.card F
    ∃ (rec : {w : Finset F // w.card = s} → OJSVault F r → {w : Finset F // w.card = s}),
      IsAvgSecureSketch (fixedSetDiffMetric F s)
        (origJSSketch s t r)
        (fun w' V => detKernel (rec w') V)
        m (m - ((t : ℝ) * log2 (n : ℝ) + log2 (Nat.choose n r : ℝ) -
          log2 (Nat.choose (n - s) (r - s) : ℝ) + 2)) t

theorem prove_claim_24 : claim_24 := by
  intro F _ _ _ s t r m ht1 hts hsr hrn
  let n := Fintype.card F
  let k := s - t
  have hn2 : 2 ≤ n := by omega
  have hnr_pos : 0 < Nat.choose n r := Nat.choose_pos hrn
  have hns_pos : 0 < Nat.choose (n - s) (r - s) := Nat.choose_pos (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hker : IsKernel (origJSSketch (F := F) s t r) := by
    refine ⟨fun w V => by
      dsimp only [origJSSketch]; split_ifs
      · positivity
      · rfl, fun w => ?_⟩
    let chaffSets := (Finset.univ \ w.val).powersetCard (r - s)
    have hchaff_card : chaffSets.card = Nat.choose (n - s) (r - s) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, w.property]
    let sampleProb : (Fin k → F) → OJSVault F r → ℝ := fun c V =>
      if (w.val ⊆ V.1.val ∧
          (∀ x : V.1.val, x.val ∈ w.val → V.2 x = (polyOfCoeffs c).eval x.val) ∧
          (∀ x : V.1.val, x.val ∉ w.val → V.2 x ≠ (polyOfCoeffs c).eval x.val)) then
        ((n : ℝ) ^ k)⁻¹ * ((Nat.choose (n - s) (r - s) : ℝ)⁻¹) * (((n - 1 : ℕ) : ℝ) ^ (r - s))⁻¹
      else 0
    have hrewrite : ∀ V : OJSVault F r, origJSSketch s t r w V = ∑ c : Fin k → F, sampleProb c V := by
      intro V; dsimp only [origJSSketch, sampleProb]
      by_cases hsub : w.val ⊆ V.1.val
      · simp only [hsub, ↓reduceDIte, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp [hsub]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    have hinner_c : ∀ c : Fin k → F, ∑ V : OJSVault F r, sampleProb c V = ((n : ℝ) ^ k)⁻¹ := by
      intro c
      have hdom_sum : ∑ V : OJSVault F r, sampleProb c V =
          ∑ D : {D : Finset F // D.card = r}, ∑ vals : D.val → F, sampleProb c ⟨D, vals⟩ :=
        Fintype.sum_sigma _
      rw [hdom_sum]
      have hvals_sum : ∀ D : {D : Finset F // D.card = r},
          ∑ vals : D.val → F, sampleProb c ⟨D, vals⟩ =
          if w.val ⊆ D.val then ((n : ℝ) ^ k)⁻¹ * (Nat.choose (n - s) (r - s) : ℝ)⁻¹ else 0 := by
        intro D
        by_cases hsub : w.val ⊆ D.val
        · rw [if_pos hsub]
          let goodVals := Finset.univ.filter (fun vals : D.val → F =>
            (∀ x : D.val, x.val ∈ w.val → vals x = (polyOfCoeffs c).eval x.val) ∧
            (∀ x : D.val, x.val ∉ w.val → vals x ≠ (polyOfCoeffs c).eval x.val))
          have hgw : goodVals.card = (n - 1) ^ (r - s) := by
            let choices : D.val → Finset F := fun x =>
              if x.val ∈ w.val then {(polyOfCoeffs c).eval x.val}
              else Finset.univ.erase ((polyOfCoeffs c).eval x.val)
            have heq : goodVals = Fintype.piFinset choices := by
              ext vals
              simp only [goodVals, choices, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
              constructor
              · rintro ⟨hin, hout⟩ x
                by_cases hx : x.val ∈ w.val
                · simp [hx, hin x hx]
                · simp [hx, hout x hx]
              · intro h
                refine ⟨fun x hx => ?_, fun x hx => ?_⟩
                · have := h x; simpa [hx] using this
                · have := h x; simpa [hx] using this
            rw [heq, Fintype.card_piFinset]
            have hprod : ∏ x : D.val, (choices x).card =
                ∏ x : D.val, if x.val ∈ w.val then 1 else (n - 1) :=
              Finset.prod_congr rfl (fun x _ => by
                dsimp only [choices]; split_ifs
                · simp
                · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])
            rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
            congr 1
            have hcnt : (Finset.univ.filter (fun x : D.val => x.val ∉ w.val)).card = (D.val \ w.val).card := by
              refine Finset.card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
              · intro x hx; exact Finset.mem_sdiff.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
              · intro a ha; obtain ⟨haD, haw⟩ := Finset.mem_sdiff.mp ha
                exact ⟨⟨a, haD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩, rfl⟩
            rw [hcnt, Finset.card_sdiff_of_subset hsub, D.property, w.property]
          calc ∑ vals : D.val → F, sampleProb c ⟨D, vals⟩
              = ∑ _vals ∈ goodVals, ((n : ℝ) ^ k)⁻¹ * (Nat.choose (n - s) (r - s) : ℝ)⁻¹ *
                  (((n - 1 : ℕ) : ℝ) ^ (r - s))⁻¹ := by
                  dsimp only [sampleProb, goodVals]
                  simp only [hsub, true_and]
                  rw [← Finset.sum_filter]
            _ = (goodVals.card : ℝ) * (((n : ℝ) ^ k)⁻¹ * (Nat.choose (n - s) (r - s) : ℝ)⁻¹ *
                  (((n - 1 : ℕ) : ℝ) ^ (r - s))⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((n : ℝ) ^ k)⁻¹ * (Nat.choose (n - s) (r - s) : ℝ)⁻¹ := by
                  rw [hgw, Nat.cast_pow]
                  have hne : ((n - 1 : ℕ) : ℝ) ^ (r - s) ≠ 0 := ne_of_gt (pow_pos hnm1pos _)
                  field_simp [hne]
        · rw [if_neg hsub]
          exact Finset.sum_eq_zero (fun vals _ => by simp [sampleProb, hsub])
      simp_rw [hvals_sum]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hdom_card : (Finset.univ.filter (fun D : {D : Finset F // D.card = r} => w.val ⊆ D.val)).card =
          Nat.choose (n - s) (r - s) := by
        rw [← hchaff_card]
        refine Finset.card_bij (fun D _ => D.val \ w.val) ?_ ?_ ?_
        · intro D hD; have hsub := (Finset.mem_filter.mp hD).2
          simp only [chaffSets, Finset.mem_powersetCard]
          refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
          rw [Finset.card_sdiff_of_subset hsub, D.property, w.property]
        · intro D₁ hD₁ D₂ hD₂ heq
          have h1 := (Finset.mem_filter.mp hD₁).2
          have h2 := (Finset.mem_filter.mp hD₂).2
          apply Subtype.ext
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
        · intro C hC
          obtain ⟨hCsub, hCcard⟩ := Finset.mem_powersetCard.mp hC
          have hdisj : Disjoint C w.val := Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hCsub hx)).2)
          have hcard : (C ∪ w.val).card = r := by
            rw [Finset.card_union_of_disjoint hdisj, hCcard, w.property]; omega
          refine ⟨⟨C ∪ w.val, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hnw⟩ => h.resolve_right hnw,
                 fun h => ⟨Or.inl h, fun hw => (Finset.disjoint_left.mp hdisj) h hw⟩⟩
      rw [hdom_card]
      have hne : (Nat.choose (n - s) (r - s) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hns_pos)
      field_simp [hne]
    simp_rw [hinner_c]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (ne_of_gt (pow_pos hnpos k))
  let goodP (w' : {w : Finset F // w.card = s}) (V : OJSVault F r) (c : Fin k → F) : Prop :=
    2 * s ≤ 2 * (w'.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs c).eval x)).card + t ∧
    (V.1.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs c).eval x)).card = s
  let recFn : {w : Finset F // w.card = s} → OJSVault F r → {w : Finset F // w.card = s} :=
    fun w' V =>
      if h : ∃ c : Fin k → F, goodP w' V c then
        ⟨V.1.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs (Classical.choose h)).eval x),
         (Classical.choose_spec h).2⟩
      else w'
  have hcorr : ∀ w w' : {w : Finset F // w.card = s}, ∀ V : OJSVault F r,
      (fixedSetDiffMetric F s).dis w w' ≤ t → 0 < origJSSketch s t r w V → recFn w' V = w := by
    intro w w' V hdis hpos
    have hsub : w.val ⊆ V.1.val := by by_contra h; simp [origJSSketch, h] at hpos
    have hcard_pos : 0 < (Finset.univ.filter (fun c : Fin k → F =>
        (∀ x : V.1.val, x.val ∈ w.val → V.2 x = (polyOfCoeffs c).eval x.val) ∧
        (∀ x : V.1.val, x.val ∉ w.val → V.2 x ≠ (polyOfCoeffs c).eval x.val))).card := by
      dsimp only [origJSSketch] at hpos; rw [dif_pos hsub] at hpos
      by_contra h0; push Not at h0
      have hc0 : _ = 0 := Nat.eq_zero_of_le_zero h0
      rw [hc0, Nat.cast_zero, zero_mul] at hpos; linarith
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hcard_pos
    have ⟨hc₀_in, hc₀_out⟩ := (Finset.mem_filter.mp hc₀).2
    have hfilt_c₀ : V.1.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs c₀).eval x) = w.val := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxV, _, hev⟩
        by_contra hnw; exact hc₀_out ⟨x, hxV⟩ hnw hev
      · intro hxw; exact ⟨hsub hxw, hsub hxw, hc₀_in ⟨x, hsub hxw⟩ hxw⟩
    have hc₀_good : goodP w' V c₀ := by
      refine ⟨?_, by rw [hfilt_c₀, w.property]⟩
      have hsub_inter : w.val ∩ w'.val ⊆
          w'.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs c₀).eval x) := by
        intro x hx; simp only [Finset.mem_inter] at hx
        exact Finset.mem_filter.mpr ⟨hx.2, hsub hx.1, hc₀_in ⟨x, hsub hx.1⟩ hx.1⟩
      have h1 := card_inter_of_symmDiff_le w.property w'.property hdis
      have h2 := Finset.card_le_card hsub_inter
      omega
    have hex : ∃ c : Fin k → F, goodP w' V c := ⟨c₀, hc₀_good⟩
    have hch := Classical.choose_spec hex
    let c₁ := Classical.choose hex
    have huniq : c₁ = c₀ := by
      let A₁ := w'.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs c₁).eval x)
      let A₀ := w'.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs c₀).eval x)
      have hcard_inter : k ≤ (A₁ ∩ A₀).card := by
        have hunion : (A₁ ∪ A₀).card ≤ s := by
          rw [← w'.property]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hie := Finset.card_union_add_card_inter A₁ A₀
        have h1 : 2 * s ≤ 2 * A₁.card + t := hch.1
        have h0 : 2 * s ≤ 2 * A₀.card + t := hc₀_good.1
        omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard_inter
      exact polyOfCoeffs_inj_on_set le_rfl hBcard (fun x hx => by
        have hmem := hBsub hx
        simp only [Finset.mem_inter, Finset.mem_filter, A₁, A₀] at hmem
        obtain ⟨_, hxV, he1⟩ := hmem.1
        obtain ⟨_, _, he0⟩ := hmem.2
        exact he1.symm.trans he0)
    apply Subtype.ext
    change (if h : ∃ c : Fin k → F, goodP w' V c then
      ⟨V.1.val.filter (fun x => ∃ hx : x ∈ V.1.val, V.2 ⟨x, hx⟩ = (polyOfCoeffs (Classical.choose h)).eval x),
       (Classical.choose_spec h).2⟩
      else w').val = w.val
    rw [dif_pos hex]
    dsimp only
    have hc_eq : Classical.choose hex = c₀ := huniq
    rw [hc_eq, hfilt_c₀]
  refine ⟨recFn, hker, isKernel2_detKernel recFn, fun w w' V hdis hpos => by
      simp [detKernel, hcorr w w' V hdis hpos], ?_⟩
  intro I _ pWI hp hm
  let denom : ℝ := (n : ℝ) ^ k * (Nat.choose (n - s) (r - s) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (r - s)
  have hdenom_pos : 0 < denom := mul_pos (mul_pos (pow_pos hnpos k) (Nat.cast_pos.mpr hns_pos)) (pow_pos hnm1pos _)
  have hss_ub : ∀ (w : {w : Finset F // w.card = s}) (V : OJSVault F r),
      origJSSketch (F := F) s t r w V ≤ denom⁻¹ := by
    intro w V; dsimp only [origJSSketch]
    split_ifs with hsub
    · let goodC := Finset.univ.filter (fun c : Fin k → F =>
          (∀ x : V.1.val, x.val ∈ w.val → V.2 x = (polyOfCoeffs c).eval x.val) ∧
          (∀ x : V.1.val, x.val ∉ w.val → V.2 x ≠ (polyOfCoeffs c).eval x.val))
      have hcard_le1 : goodC.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro c₁ hc₁ c₂ hc₂
        exact polyOfCoeffs_inj_on_set (Nat.sub_le s t) w.property (fun x hx => by
          have h1 := (Finset.mem_filter.mp hc₁).2.1 ⟨x, hsub hx⟩ hx
          have h2 := (Finset.mem_filter.mp hc₂).2.1 ⟨x, hsub hx⟩ hx
          exact h1.symm.trans h2)
      have h1 : (goodC.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
      have hdeq : ((n : ℝ) ^ k)⁻¹ * (Nat.choose (n - s) (r - s) : ℝ)⁻¹ * (((n - 1 : ℕ) : ℝ) ^ (r - s))⁻¹ = denom⁻¹ := by
        dsimp only [denom]; simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
      change (goodC.card : ℝ) * _ ≤ denom⁻¹
      rw [hdeq]
      calc (goodC.card : ℝ) * denom⁻¹ ≤ 1 * denom⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hdenom_pos))
        _ = denom⁻¹ := one_mul _
    · exact inv_nonneg.mpr (le_of_lt hdenom_pos)
  let pWSI : ({w : Finset F // w.card = s} × OJSVault F r) × I → ℝ :=
    fun wsi => pWI (wsi.1.1, wsi.2) * origJSSketch s t r wsi.1.1 wsi.1.2
  have hpWSI : IsProb pWSI := by
    let e : ({w : Finset F // w.card = s} × OJSVault F r) × I ≃
        {w : Finset F // w.card = s} × (OJSVault F r × I) := Equiv.prodAssoc _ _ _
    refine ⟨fun x => mul_nonneg (hp.1 _) (hker.1 _ _), ?_⟩
    exact (Fintype.sum_equiv e.symm (jointKernel pWI (origJSSketch (F := F) s t r)) pWSI (fun _ => rfl)).symm.trans
      (isProb_jointKernel hp hker).2
  have hpred_joint : avgPred pWSI ≤ denom⁻¹ * avgPred pWI := by
    unfold avgPred; rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (Finset.univ : Finset ({w : Finset F // w.card = s} × OJSVault F r)).Nonempty
    · have h2 : (Finset.univ : Finset {w : Finset F // w.card = s}).Nonempty := by
        obtain ⟨wV, _⟩ := h1; exact ⟨wV.1, Finset.mem_univ _⟩
      simp only [maxProb, h1, h2, ↓reduceDIte]
      exact Finset.sup'_le h1 _ (fun wV _ =>
        calc pWI (wV.1, i) * origJSSketch s t r wV.1 wV.2
            ≤ pWI (wV.1, i) * denom⁻¹ := mul_le_mul_of_nonneg_left (hss_ub wV.1 wV.2) (hp.1 _)
          _ = denom⁻¹ * pWI (wV.1, i) := mul_comm _ _
          _ ≤ denom⁻¹ * Finset.univ.sup' h2 (fun w => pWI (w, i)) :=
              mul_le_mul_of_nonneg_left (Finset.le_sup' (fun w => pWI (w, i)) (Finset.mem_univ wV.1))
                (inv_nonneg.mpr (le_of_lt hdenom_pos)))
    · have h2 : ¬ (Finset.univ : Finset {w : Finset F // w.card = s}).Nonempty := by
        intro ⟨w, _⟩
        have ⟨D, hD⟩ := Finset.exists_subset_card_eq (show r ≤ (Finset.univ : Finset F).card by simpa using hrn)
        exact h1 ⟨(w, ⟨⟨D, hD.2⟩, fun _ => 0⟩), Finset.mem_univ _⟩
      simp only [maxProb, h1, h2, ↓reduceDIte, mul_zero, le_refl]
  have hjoint_ent : avgMinEntropy pWSI ≥ avgMinEntropy pWI + log2 denom := by
    have hlog := log2_le_log2 (avgPred_pos hpWSI) hpred_joint
    rw [log2_mul (inv_pos.mpr hdenom_pos) (avgPred_pos hp), log2_inv] at hlog
    unfold avgMinEntropy; linarith
  have hV_card : Fintype.card (OJSVault F r) = Nat.choose n r * n ^ r := by
    have hdom_card : Fintype.card {D : Finset F // D.card = r} = Nat.choose n r := by
      have : Fintype.card {D : Finset F // D.card = r} =
          (Finset.univ.powersetCard r : Finset (Finset F)).card :=
        Fintype.card_of_subtype (Finset.univ.powersetCard r) (fun D => by simp)
      rw [this, Finset.card_powersetCard, Finset.card_univ]
    simp only [OJSVault, Fintype.card_sigma, Fintype.card_fun]
    have hcongr : ∑ D : {D : Finset F // D.card = r}, Fintype.card F ^ Fintype.card D.val =
        ∑ _D : {D : Finset F // D.card = r}, n ^ r :=
      Finset.sum_congr rfl (fun D _ => by rw [Fintype.card_coe, D.property])
    rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, hdom_card]
  have hV_pos : 0 < (Fintype.card (OJSVault F r) : ℝ) := by
    rw [hV_card, Nat.cast_mul, Nat.cast_pow]; exact mul_pos (Nat.cast_pos.mpr hnr_pos) (pow_pos hnpos r)
  have hch := (avgMinEntropy_chain_rule pWSI hpWSI (show (Fintype.card (OJSVault F r) : ℝ) ≤
      (2 : ℝ) ^ (log2 (Fintype.card (OJSVault F r) : ℝ)) by rw [two_rpow_log2 hV_pos])).1
  have hloss_le : log2 (Fintype.card (OJSVault F r) : ℝ) - log2 denom ≤
      (t : ℝ) * log2 (n : ℝ) + log2 (Nat.choose n r : ℝ) - log2 (Nat.choose (n - s) (r - s) : ℝ) + 2 := by
    rw [hV_card, Nat.cast_mul, Nat.cast_pow,
        log2_mul (Nat.cast_pos.mpr hnr_pos) (pow_pos hnpos r), log2_pow]
    dsimp only [denom]
    rw [log2_mul (mul_pos (pow_pos hnpos k) (Nat.cast_pos.mpr hns_pos)) (pow_pos hnm1pos _),
        log2_mul (pow_pos hnpos k) (Nat.cast_pos.mpr hns_pos),
        log2_pow, log2_pow]
    have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hrat_eq : ((r - s : ℕ) : ℝ) * log2 (n : ℝ) - ((r - s : ℕ) : ℝ) * log2 ((n - 1 : ℕ) : ℝ) =
        ((r - s : ℕ) : ℝ) * log2 ((n : ℝ) / ((n : ℝ) - 1)) := by
      rw [hnm1_eq, ← mul_sub, log2_div hnpos (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])]
    have hrs_le : ((r - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r - s ≤ n)
    have hlog_nn : 0 ≤ log2 ((n : ℝ) / ((n : ℝ) - 1)) := by
      have hge1 : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        rw [one_le_div (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])]; linarith
      unfold log2; exact div_nonneg (Real.log_nonneg hge1) (le_of_lt log_two_pos)
    have hratio : ((r - s : ℕ) : ℝ) * log2 ((n : ℝ) / ((n : ℝ) - 1)) ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hrs_le hlog_nn) (ojs_ratio_le_two hn2)
    have hk_cast : (r : ℝ) - (k : ℝ) = (t : ℝ) + ((r - s : ℕ) : ℝ) := by
      have : r - k = t + (r - s) := by dsimp only [k]; omega
      have h1 : (r : ℝ) - (k : ℝ) = ((r - k : ℕ) : ℝ) := (Nat.cast_sub (by dsimp only [k]; omega)).symm
      rw [h1, this, Nat.cast_add]
    have hmul_rk : (r : ℝ) * log2 (n : ℝ) - (k : ℝ) * log2 (n : ℝ) =
        (t : ℝ) * log2 (n : ℝ) + ((r - s : ℕ) : ℝ) * log2 (n : ℝ) := by
      rw [← sub_mul, hk_cast, add_mul]
    linarith [hmul_rk, hrat_eq, hratio]
  change m - _ ≤ avgMinEntropy (fun (x : {w : Finset F // w.card = s} × (OJSVault F r × I)) => pWSI ((x.1, x.2.1), x.2.2))
  linarith

end Audit.A8144
