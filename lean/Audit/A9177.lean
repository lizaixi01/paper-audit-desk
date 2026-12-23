import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9177

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=14, max_chunk=672, total_lines=6103)

-- === MODULE: M00_Defs.lean ===
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log2_two_rpow (x : ℝ) : log2 ((2 : ℝ) ^ x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have h : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  field_simp [h]

lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  have heq : Real.log 2 * (Real.log x / Real.log 2) = Real.log x := by field_simp [h]
  rw [heq, Real.exp_log hx]

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log_two_pos)

lemma log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), add_div]

lemma log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy), sub_div]

lemma log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  unfold log2
  rw [Real.log_inv, neg_div]

lemma log2_one : log2 1 = 0 := by
  unfold log2; simp

lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self (ne_of_gt log_two_pos)

lemma log2_pow {x : ℝ} (n : ℕ) : log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

lemma log2_le_iff {x y : ℝ} (hx : 0 < x) : log2 x ≤ y ↔ x ≤ (2 : ℝ) ^ y := by
  constructor
  · intro h
    calc x = (2 : ℝ) ^ log2 x := (two_rpow_log2 hx).symm
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  · intro h
    calc log2 x ≤ log2 ((2 : ℝ) ^ y) := log2_le_log2 hx h
      _ = y := log2_two_rpow y

lemma le_log2_iff {x y : ℝ} (hy : 0 < y) : x ≤ log2 y ↔ (2 : ℝ) ^ x ≤ y := by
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


/-! ### Printed Biometric Embedding Definitions (Preserving Literal f(w₂) Typo) -/

/-- Literal Definition (Sec 4.3, lines 1618-1637): preserves the printed `f(w₂)` typo
    with `w₂` universally quantified alongside `w₁, w₁'`. -/
def IsBiometricEmbeddingPrinted {M₁ M₂ : Type} [Fintype M₁] [Fintype M₂] [DecidableEq M₂]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂)
    (t₁ t₂ : ℕ) (m₁ m₂ : ℝ) : Prop :=
  (∀ w₁ w₁' w₂ : M₁, ms₁.dis w₁ w₁' ≤ t₁ → ms₂.dis (f w₁) (f w₂) ≤ t₂) ∧
  (∀ pW : M₁ → ℝ, IsProb pW → m₁ ≤ minEntropy pW →
    m₂ ≤ minEntropy (fun y : M₂ => ∑ w : M₁, if f w = y then pW w else 0))

/-- Literal Definition 4.7 (def:embed-ff, lines 1662-1681): preserves the printed `f(w₂)` typo
    with `w₂` universally quantified alongside `w₁, w₁'`. -/
def IsBiometricEmbeddingWithRecPrinted {M₁ M₂ G : Type} [Fintype G]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂) (g : M₁ → G)
    (t₁ t₂ : ℕ) (lam : ℝ) : Prop :=
  (∀ w₁ w₁' w₂ : M₁, ms₁.dis w₁ w₁' ≤ t₁ → ms₂.dis (f w₁) (f w₂) ≤ t₂) ∧
  (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ lam ∧
  (∀ w w', f w = f w' → g w = g w' → w = w')

/-! ### Explicit Step-Counted Algorithm Model (`Costed`) -/

/-- A computed value paired with its exact step count (in elementary operations). -/
structure Costed (α : Type*) where
  val : α
  steps : ℕ

def costPure {α : Type*} (a : α) : Costed α := ⟨a, 0⟩

def costStep {α : Type*} (k : ℕ) (a : α) : Costed α := ⟨a, k⟩

def costBind {α β : Type*} (c : Costed α) (f : α → Costed β) : Costed β :=
  let r := f c.val
  ⟨r.val, c.steps + r.steps⟩

def costMap {α β : Type*} (f : α → β) (k : ℕ) (c : Costed α) : Costed β :=
  ⟨f c.val, c.steps + k⟩

/-- Binary exponentiation by squaring with exact step count (≤ 2 * (bitLen e + 1) multiplications). -/
def costPowAux {α : Type*} [Mul α] [One α] : ℕ → α → α → ℕ → Costed α
  | 0, acc, _, _ => ⟨acc, 0⟩
  | fuel + 1, acc, base, e =>
    if e = 0 then ⟨acc, 0⟩
    else
      let acc' := if e % 2 = 1 then acc * base else acc
      let base' := base * base
      let s := (if e % 2 = 1 then 1 else 0) + 1
      let r := costPowAux fuel acc' base' (e / 2)
      ⟨r.val, s + r.steps⟩

lemma costPowAux_val {α : Type*} [Monoid α] :
    ∀ (fuel : ℕ) (acc base : α) (e : ℕ), e < 2 ^ fuel →
      (costPowAux fuel acc base e).val = acc * base ^ e
  | 0, acc, base, e, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [costPowAux]
  | fuel + 1, acc, base, e, he => by
    unfold costPowAux
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right h0]
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := costPowAux_val fuel (if e % 2 = 1 then acc * base else acc) (base * base) (e / 2) hdiv
      simp only [ih]
      have hsq : (base * base) ^ (e / 2) = base ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hsq]
      rcases Nat.mod_two_eq_zero_or_one e with hm | hm
      · simp only [hm, zero_ne_one, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]
      · simp only [hm, ↓reduceIte]
        rw [mul_assoc, ← pow_succ']
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [heq]

lemma costPowAux_steps_le {α : Type*} [Mul α] [One α] :
    ∀ (fuel : ℕ) (acc base : α) (e : ℕ),
      (costPowAux fuel acc base e).steps ≤ 2 * fuel
  | 0, _, _, _ => by simp [costPowAux]
  | fuel + 1, acc, base, e => by
    unfold costPowAux
    by_cases h0 : e = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have ih := costPowAux_steps_le fuel (if e % 2 = 1 then acc * base else acc) (base * base) (e / 2)
      by_cases hm : e % 2 = 1
      · simp only [hm, ↓reduceIte] at ih ⊢; omega
      · simp only [hm, ↓reduceIte] at ih ⊢; omega

def costPow {α : Type*} [Monoid α] (base : α) (e : ℕ) : Costed α :=
  costPowAux (Nat.clog 2 (e + 1)) 1 base e

lemma costPow_val {α : Type*} [Monoid α] (base : α) (e : ℕ) :
    (costPow base e).val = base ^ e := by
  have hlt : e < 2 ^ Nat.clog 2 (e + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (e + 1)
    omega
  simpa [costPow] using costPowAux_val (Nat.clog 2 (e + 1)) 1 base e hlt

lemma costPow_steps_le {α : Type*} [Monoid α] (base : α) (e : ℕ) :
    (costPow base e).steps ≤ 2 * Nat.clog 2 (e + 1) :=
  costPowAux_steps_le (Nat.clog 2 (e + 1)) 1 base e

/-- Costed matrix-vector product over a field (exact cost: `2 * r * c` field ops). -/
def costMatVec {F : Type*} [Field F] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) F) (v : Fin c → F) : Costed (Fin r → F) :=
  ⟨M.mulVec v, 2 * r * c⟩

lemma costMatVec_val {F : Type*} [Field F] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) F) (v : Fin c → F) :
    (costMatVec M v).val = M.mulVec v := rfl

lemma costMatVec_steps {F : Type*} [Field F] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) F) (v : Fin c → F) :
    (costMatVec M v).steps = 2 * r * c := rfl

/-- Costed vector addition / subtraction over an additive group (exact cost: `n` group ops). -/
def costVecSub {F : Type*} [Sub F] {n : ℕ} (a b : Fin n → F) : Costed (Fin n → F) :=
  ⟨fun i => a i - b i, n⟩

def costVecAdd {F : Type*} [Add F] {n : ℕ} (a b : Fin n → F) : Costed (Fin n → F) :=
  ⟨fun i => a i + b i, n⟩

/-- Explicit bit-matrix universal hash family {0,1}^nb → {0,1}^ℓ` with seed length `ℓ * nb`. -/
def univHashMatEquiv (nb ℓ : ℕ) : (Fin (ℓ * nb) → Bool) ≃ (Fin ℓ → Fin nb → ZMod 2) :=
  (Equiv.piCongrLeft' (fun _ : Fin (ℓ * nb) => Bool) finProdFinEquiv.symm).trans
    ((Equiv.curry (Fin ℓ) (Fin nb) Bool).trans
      (Equiv.piCongrRight (fun _ => Equiv.piCongrRight (fun _ =>
        { toFun := fun b => if b then 1 else 0
          invFun := fun z => decide (z = 1)
          left_inv := fun b => by cases b <;> decide
          right_inv := fun z => by
            have hz : ∀ w : ZMod 2, (if decide (w = 1) = true then (1 : ZMod 2) else 0) = w := by decide
            exact hz z }))))

def univHashBits (nb ℓ : ℕ) (x : Fin (ℓ * nb) → Bool) (a : Fin nb → Bool) : Fin ℓ → Bool :=
  fun i => decide (∑ j : Fin nb, univHashMatEquiv nb ℓ x i j * (if a j then (1 : ZMod 2) else 0) = 0)

def costUnivHashBits (nb ℓ : ℕ) (x : Fin (ℓ * nb) → Bool) (a : Fin nb → Bool) :
    Costed (Fin ℓ → Bool) :=
  ⟨univHashBits nb ℓ x a, 2 * ℓ * nb⟩

-- === MODULE: M01a_ProbEntropy.lean ===
/-! ### Internal Helper Lemmas for Probability and Entropy -/

lemma card_fin_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

lemma isProb_nonempty {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
    (Finset.univ : Finset α).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := hp.2
  rw [h, Finset.sum_empty] at this
  linarith

lemma isProb_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) (a : α) :
    p a ≤ 1 := by
  calc p a ≤ ∑ x, p x := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a)
    _ = 1 := hp.2

lemma le_maxProb {α : Type*} [Fintype α] (p : α → ℝ) (a : α) : p a ≤ maxProb p := by
  unfold maxProb
  have h : (Finset.univ : Finset α).Nonempty := ⟨a, Finset.mem_univ a⟩
  simp only [h, ↓reduceDIte]
  exact Finset.le_sup' p (Finset.mem_univ a)

lemma maxProb_le_iff {α : Type*} [Fintype α] {p : α → ℝ}
    (h : (Finset.univ : Finset α).Nonempty) {c : ℝ} :
    maxProb p ≤ c ↔ ∀ a, p a ≤ c := by
  unfold maxProb
  simp only [h, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

lemma exists_eq_maxProb {α : Type*} [Fintype α] (p : α → ℝ)
    (h : (Finset.univ : Finset α).Nonempty) : ∃ a, p a = maxProb p := by
  unfold maxProb
  simp only [h, ↓reduceDIte]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' h p
  exact ⟨a, ha.symm⟩

lemma maxProb_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    0 ≤ maxProb p := by
  unfold maxProb
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (hp a) (Finset.le_sup' p ha)
  · rfl

lemma maxProb_pos {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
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

lemma maxProb_le_sum {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    maxProb p ≤ ∑ a, p a := by
  unfold maxProb
  split_ifs with h
  · exact Finset.sup'_le h p (fun a _ => Finset.single_le_sum (fun x _ => hp x) (Finset.mem_univ a))
  · exact Finset.sum_nonneg (fun a _ => hp a)

lemma maxProb_const_mul {α : Type*} [Fintype α] {c : ℝ} (hc : 0 ≤ c) (p : α → ℝ) :
    maxProb (fun a => c * p a) = c * maxProb p := by
  unfold maxProb
  split_ifs with h
  · apply le_antisymm
    · exact Finset.sup'_le h _ (fun a _ => mul_le_mul_of_nonneg_left (Finset.le_sup' p (Finset.mem_univ a)) hc)
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' h p
      rw [ha]
      exact Finset.le_sup' (fun x => c * p x) (Finset.mem_univ a)
  · simp

lemma maxProb_div_const {α : Type*} [Fintype α] {c : ℝ} (hc : 0 < c) (p : α → ℝ) :
    maxProb (fun a => p a / c) = maxProb p / c := by
  have heq : (fun a => p a / c) = (fun a => c⁻¹ * p a) := by ext a; ring
  rw [heq, maxProb_const_mul (le_of_lt (inv_pos.mpr hc))]
  ring

lemma avgPred_pos {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsProb p) :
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

lemma avgPred_eq_sum_cond {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ)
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

lemma minEntropy_ge_iff {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) {m : ℝ} :
    m ≤ minEntropy p ↔ maxProb p ≤ (2 : ℝ) ^ (-m) := by
  unfold minEntropy
  constructor
  · intro h
    have h1 : log2 (maxProb p) ≤ -m := by linarith
    exact (log2_le_iff (maxProb_pos hp)).mp h1
  · intro h
    have h1 : log2 (maxProb p) ≤ -m := (log2_le_iff (maxProb_pos hp)).mpr h
    linarith

lemma avgMinEntropy_ge_iff {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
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

lemma isProb_margSnd {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsProb p) : IsProb (margSnd p) := by
  refine ⟨fun b => Finset.sum_nonneg (fun a _ => hp.1 (a, b)), ?_⟩
  unfold margSnd
  rw [← Fintype.sum_prod_type_right]
  exact hp.2

lemma isProb_margFst {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : IsProb p) : IsProb (margFst p) := by
  refine ⟨fun a => Finset.sum_nonneg (fun b _ => hp.1 (a, b)), ?_⟩
  unfold margFst
  rw [← Fintype.sum_prod_type]
  exact hp.2

lemma isProb_condDist {α β : Type*} [Fintype α] {p : α × β → ℝ}
    (hp : ∀ x, 0 ≤ p x) {b : β} (hb : 0 < margSnd p b) : IsProb (condDist p b) := by
  refine ⟨fun a => div_nonneg (hp (a, b)) (le_of_lt hb), ?_⟩
  unfold condDist
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hb)

lemma isProb_jointKernelNoAux {α β : Type*} [Fintype α] [Fintype β]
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

lemma isProb_jointKernel {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

lemma isKernel_detKernel {α β : Type*} [Fintype β] [DecidableEq β] (f : α → β) :
    IsKernel (detKernel f) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · unfold detKernel; split_ifs <;> norm_num
  · unfold detKernel; simp

lemma statDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) : statDist p q ≤ 1 := by
  unfold statDist
  have h1 : ∑ a, |p a - q a| ≤ ∑ a, (p a + q a) :=
    Finset.sum_le_sum (fun a _ => by
      calc |p a - q a| ≤ |p a| + |q a| := abs_sub (p a) (q a)
        _ = p a + q a := by rw [abs_of_nonneg (hp.1 a), abs_of_nonneg (hq.1 a)])
  rw [Finset.sum_add_distrib, hp.2, hq.2] at h1
  linarith

lemma statDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ statDist p q := by
  unfold statDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma statDist_prod_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : β → ℝ) :
    statDist (p ∘ e) (q ∘ e) = statDist p q := by
  unfold statDist
  congr 1
  exact Fintype.sum_equiv e (fun a => |p (e a) - q (e a)|) (fun b => |p b - q b|) (fun _ => rfl)

lemma isProb_extOutDist {n r ℓ : ℕ}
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

lemma isProb_extUnifDist (r ℓ : ℕ) : IsProb (extUnifDist r ℓ) := by
  refine ⟨fun _ => le_of_lt (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  unfold extUnifDist
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_fin_bool, nsmul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_natCast (2 : ℝ) r]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp

lemma isProb_avgHashOutDist {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X]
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

lemma isProb_avgExtOutDist {n r ℓ : ℕ} {I : Type*} [Fintype I]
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

lemma isProb_avgExtUnifDist {n r ℓ : ℕ} {I : Type*} [Fintype I]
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

lemma statDist_avgExt_eq_sum {n r ℓ : ℕ} {I : Type*} [Fintype I]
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

lemma statDist_avgHash_eq_sum {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X]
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

-- === MODULE: M01b_UniversalHash.lean ===
lemma lhl_core {α β X : Type*} [Fintype α] [Fintype β] [Fintype X] [DecidableEq β]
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

lemma lhl_param_bound {m ε : ℝ} {ℓ : ℕ} (hε : 0 < ε)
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
lemma gen_lhl_core {α β X I : Type*} [Fintype α] [Fintype β] [Fintype X] [Fintype I]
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

/-- `univHashBits` (all `ℓ × n` binary matrices over `ZMod 2`) is a universal hash family. -/
lemma univHashBits_isUniversal (n ℓ : ℕ) : IsUniversalHash (univHashBits n ℓ) := by
  let r := ℓ * n
  let e : (Fin r → Bool) ≃ (Fin ℓ → Fin n → ZMod 2) := univHashMatEquiv n ℓ
  let toZ : (Fin n → Bool) → Fin n → ZMod 2 := fun a j => if a j then 1 else 0
  let H : (Fin r → Bool) → (Fin n → Bool) → (Fin ℓ → Bool) := univHashBits n ℓ
  refine ⟨inferInstance, ?_⟩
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
      simp only [H, univHashBits, decide_eq_decide] at hi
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
      simp only [H, univHashBits, decide_eq_decide]
      change (∑ j : Fin n, e (e.symm A) i j * toZ a j = 0 ↔ ∑ j : Fin n, e (e.symm A) i j * toZ b j = 0)
      rw [e.apply_symm_apply]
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

-- === MODULE: M01c_EntropySketch.lean ===
/-! ### Internal Helper for Average Min-Entropy Chain Rule -/

lemma avgMinEntropy_chain_rule {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

lemma avgMinEntropy_of_card_range {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

lemma avgMinEntropy_unit_eq_minEntropy {α : Type*} [Fintype α] (p : α → ℝ) :
    avgMinEntropy (fun x : α × Unit => p x.1) = minEntropy p := by
  unfold avgMinEntropy avgPred minEntropy
  simp

lemma avgMinEntropy_push_inj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

lemma avgMinEntropy_push_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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
lemma avg_fe_from_sketch {M S : Type} [Fintype M] [Fintype S]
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

lemma avg_fe_from_universal {M S X : Type} [Fintype M] [Fintype S] [Fintype X]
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

def helper_ent_loss : Prop :=
  ∀ (M S : Type) [Fintype M] [Fintype S] (ms : IntMetric M)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ) (t : ℕ) (lam : ℝ),
    IsKernel ss → IsKernel2 rec →
    (∀ w w' s, ms.dis w w' ≤ t → 0 < ss w s → rec w' s w = 1) →
    ((Finset.univ.filter (fun s : S => ∃ w : M, 0 < ss w s)).card : ℝ) ≤ (2 : ℝ) ^ lam →
    ∀ m : ℝ, IsAvgSecureSketch ms ss rec m (m - lam) t

theorem prove_helper_ent_loss : helper_ent_loss := by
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

def helper_transitive : Prop :=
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

theorem prove_helper_transitive : helper_transitive := by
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

-- === MODULE: M02a_LinAlgCost.lean ===
/-! ### Costed Gaussian Elimination (RREF) over an Arbitrary Field -/

/-- Swap two rows of a matrix and RHS vector (cost: `2 * (n + 1)` field ops). -/
def matSwapRows {F : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (r₁ r₂ : Fin m) : Matrix (Fin m) (Fin n) F × (Fin m → F) :=
  (fun i j => M (Equiv.swap r₁ r₂ i) j, fun i => b (Equiv.swap r₁ r₂ i))

lemma matSwapRows_mulVec_iff {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (r₁ r₂ : Fin m) (x : Fin n → F) :
    (matSwapRows M b r₁ r₂).1.mulVec x = (matSwapRows M b r₁ r₂).2 ↔ M.mulVec x = b := by
  constructor
  · intro h; ext i
    have hi := congrFun h (Equiv.swap r₁ r₂ i)
    simpa [matSwapRows, Matrix.mulVec, dotProduct] using hi
  · intro h; ext i
    have hi := congrFun h (Equiv.swap r₁ r₂ i)
    simpa [matSwapRows, Matrix.mulVec, dotProduct] using hi

/-- Scale a single row of a matrix and RHS vector by a nonzero scalar `c`. -/
def matScaleRow {F : Type*} [Mul F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (r : Fin m) (c : F) : Matrix (Fin m) (Fin n) F × (Fin m → F) :=
  (fun i j => if i = r then c * M i j else M i j,
   fun i => if i = r then c * b i else b i)

lemma matScaleRow_mulVec_iff {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (r : Fin m) {c : F} (hc : c ≠ 0)
    (x : Fin n → F) :
    (matScaleRow M b r c).1.mulVec x = (matScaleRow M b r c).2 ↔ M.mulVec x = b := by
  have hrow : ∀ i : Fin m,
      (matScaleRow M b r c).1.mulVec x i =
        if i = r then c * M.mulVec x i else M.mulVec x i := by
    intro i
    by_cases hi : i = r
    · simp only [matScaleRow, Matrix.mulVec, dotProduct, hi, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · simp only [matScaleRow, Matrix.mulVec, dotProduct, hi, ↓reduceIte]
  constructor
  · intro h; ext i
    have hi := congrFun h i
    rw [hrow i] at hi
    by_cases h' : i = r
    · simp only [matScaleRow, h', ↓reduceIte] at hi ⊢
      exact mul_left_cancel₀ hc hi
    · simpa [matScaleRow, h'] using hi
  · intro h; ext i
    rw [hrow i]
    have hi := congrFun h i
    by_cases h' : i = r
    · subst h'; simp only [matScaleRow, ↓reduceIte, hi]
    · simp only [matScaleRow, h', ↓reduceIte, hi]

/-- Eliminate column `col` from every row `i ≠ piv` using normalized pivot row `piv`. -/
def matElimCol {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (piv : Fin m) (col : Fin n) :
    Matrix (Fin m) (Fin n) F × (Fin m → F) :=
  (fun i j => if i = piv then M i j else M i j - M i col * M piv j,
   fun i => if i = piv then b i else b i - M i col * b piv)

lemma matElimCol_mulVec_iff {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (piv : Fin m) (col : Fin n)
    (x : Fin n → F) :
    (matElimCol M b piv col).1.mulVec x = (matElimCol M b piv col).2 ↔ M.mulVec x = b := by
  have hrow : ∀ i : Fin m,
      (matElimCol M b piv col).1.mulVec x i =
        if i = piv then M.mulVec x i else M.mulVec x i - M i col * M.mulVec x piv := by
    intro i
    by_cases hi : i = piv
    · simp only [matElimCol, Matrix.mulVec, dotProduct, hi, ↓reduceIte]
    · simp only [matElimCol, Matrix.mulVec, dotProduct, hi, ↓reduceIte,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
  constructor
  · intro h; ext i
    have hpiv : M.mulVec x piv = b piv := by
      have := congrFun h piv
      rw [hrow piv] at this
      simpa [matElimCol] using this
    by_cases hi : i = piv
    · subst hi; exact hpiv
    · have := congrFun h i
      rw [hrow i] at this
      simp only [matElimCol, hi, ↓reduceIte, hpiv] at this
      exact sub_left_inj.mp this
  · intro h; ext i
    rw [hrow i]
    have hi := congrFun h i
    have hpiv := congrFun h piv
    by_cases h' : i = piv
    · simp only [matElimCol, h', ↓reduceIte, hpiv]
    · simp [matElimCol, h', hi, hpiv]

/-- State of costed RREF Gaussian elimination after processing columns `0, ..., j - 1`. -/
structure RREFState (F : Type*) (m n : ℕ) where
  mat : Matrix (Fin m) (Fin n) F
  rhs : Fin m → F
  pivCount : ℕ
  pivRow : Fin n → Option (Fin m)
  steps : ℕ

/-- Invariant maintained by `rrefStep`. -/
def RREFInv {F : Type*} [Field F] {m n : ℕ}
    (M₀ : Matrix (Fin m) (Fin n) F) (b₀ : Fin m → F)
    (j : ℕ) (st : RREFState F m n) : Prop :=
  (∀ x, st.mat.mulVec x = st.rhs ↔ M₀.mulVec x = b₀) ∧
  (∀ x, st.mat.mulVec x = 0 ↔ M₀.mulVec x = 0) ∧
  st.pivCount ≤ m ∧
  (∀ (i : Fin m) (c : Fin n), st.pivCount ≤ i.val → c.val < j → st.mat i c = 0) ∧
  (∀ c : Fin n, (st.pivRow c).isSome → c.val < j) ∧
  (∀ c i, st.pivRow c = some i → i.val < st.pivCount) ∧
  (∀ c₁ c₂ i, st.pivRow c₁ = some i → st.pivRow c₂ = some i → c₁ = c₂) ∧
  (∀ i : Fin m, i.val < st.pivCount → ∃ c : Fin n, st.pivRow c = some i) ∧
  (∀ c i, st.pivRow c = some i → ∀ r : Fin m, st.mat r c = if r = i then 1 else 0)

/-- Single column elimination step of RREF (cost ≤ `3 * (m + 1) * (n + 1) + 1` field ops). -/
noncomputable def rrefStep {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) (col : Fin n) : RREFState F m n :=
  if h : ∃ i : Fin m, st.pivCount ≤ i.val ∧ st.mat i col ≠ 0 then
    let i₀ := Classical.choose h
    have hp : st.pivCount < m := lt_of_le_of_lt (Classical.choose_spec h).1 i₀.isLt
    let p : Fin m := ⟨st.pivCount, hp⟩
    let s1 := matSwapRows st.mat st.rhs p i₀
    let s2 := matScaleRow s1.1 s1.2 p (s1.1 p col)⁻¹
    let s3 := matElimCol s2.1 s2.2 p col
    { mat := s3.1
      rhs := s3.2
      pivCount := st.pivCount + 1
      pivRow := Function.update st.pivRow col (some p)
      steps := st.steps + (m + 2 * (n + 1) + (n + 2) + 2 * m * (n + 1)) }
  else
    { st with steps := st.steps + m }

lemma rrefStep_steps_le {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) (col : Fin n) :
    (rrefStep st col).steps ≤ st.steps + 3 * (m + 1) * (n + 1) + 1 := by
  unfold rrefStep
  split_ifs with h
  · dsimp only
    nlinarith
  · dsimp only
    nlinarith

lemma rrefStep_inv {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    {M₀ : Matrix (Fin m) (Fin n) F} {b₀ : Fin m → F}
    {j : ℕ} {st : RREFState F m n} (col : Fin n) (hcol : col.val = j)
    (hinv : RREFInv M₀ b₀ j st) :
    RREFInv M₀ b₀ (j + 1) (rrefStep st col) := by
  rcases hinv with ⟨hsol, hker, hp_le, hzb, hdom, hplt, hinj, hsurj, hpcol⟩
  unfold rrefStep
  split_ifs with h
  · set i₀ := Classical.choose h
    have hi₀ : st.pivCount ≤ i₀.val ∧ st.mat i₀ col ≠ 0 := Classical.choose_spec h
    have hp : st.pivCount < m := lt_of_le_of_lt hi₀.1 i₀.isLt
    set p : Fin m := ⟨st.pivCount, hp⟩
    set s1 := matSwapRows st.mat st.rhs p i₀
    have hs1_piv_ne : s1.1 p col ≠ 0 := by
      simpa [s1, matSwapRows] using hi₀.2
    set s2 := matScaleRow s1.1 s1.2 p (s1.1 p col)⁻¹
    set s3 := matElimCol s2.1 s2.2 p col
    have hsol1 : ∀ x, s1.1.mulVec x = s1.2 ↔ st.mat.mulVec x = st.rhs :=
      matSwapRows_mulVec_iff st.mat st.rhs p i₀
    have hsol2 : ∀ x, s2.1.mulVec x = s2.2 ↔ s1.1.mulVec x = s1.2 :=
      matScaleRow_mulVec_iff s1.1 s1.2 p (inv_ne_zero hs1_piv_ne)
    have hsol3 : ∀ x, s3.1.mulVec x = s3.2 ↔ s2.1.mulVec x = s2.2 :=
      matElimCol_mulVec_iff s2.1 s2.2 p col
    have hker1 : ∀ x, s1.1.mulVec x = 0 ↔ st.mat.mulVec x = 0 :=
      fun x => by
        have := matSwapRows_mulVec_iff st.mat (0 : Fin m → F) p i₀ x
        simpa [s1, matSwapRows, Pi.zero_def] using this
    have hker2 : ∀ x, s2.1.mulVec x = 0 ↔ s1.1.mulVec x = 0 :=
      fun x => by
        have := matScaleRow_mulVec_iff s1.1 (0 : Fin m → F) p (inv_ne_zero hs1_piv_ne) x
        simpa [s2, matScaleRow, Pi.zero_def] using this
    have hker3 : ∀ x, s3.1.mulVec x = 0 ↔ s2.1.mulVec x = 0 :=
      fun x => by
        have := matElimCol_mulVec_iff s2.1 (0 : Fin m → F) p col x
        simpa [s3, matElimCol, Pi.zero_def] using this
    have hswap_fix : ∀ r : Fin m, r.val < st.pivCount → Equiv.swap p i₀ r = r := by
      intro r hr
      have hrp : r ≠ p := fun heq => by have := congrArg Fin.val heq; change r.val = st.pivCount at this; omega
      have hri : r ≠ i₀ := fun heq => by have := congrArg Fin.val heq; omega
      exact Equiv.swap_apply_of_ne_of_ne hrp hri
    have hs2_piv_one : s2.1 p col = 1 := by
      simp [s2, matScaleRow, inv_mul_cancel₀ hs1_piv_ne]
    refine ⟨fun x => (hsol3 x).trans ((hsol2 x).trans ((hsol1 x).trans (hsol x))),
            fun x => (hker3 x).trans ((hker2 x).trans ((hker1 x).trans (hker x))),
            Nat.succ_le_of_lt hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c hi hc
      change s3.1 i c = 0
      change st.pivCount + 1 ≤ i.val at hi
      have hip : i ≠ p := fun heq => by have := congrArg Fin.val heq; change i.val = st.pivCount at this; omega
      by_cases hcc : c = col
      · subst hcc
        simp only [s3, matElimCol, hip, ↓reduceIte, hs2_piv_one, mul_one, sub_self]
      · have hclt : c.val < j := by
          have : c.val ≠ j := fun heq => hcc (Fin.ext (heq.trans hcol.symm))
          omega
        have h1 : s1.1 i c = 0 := by
          dsimp only [s1, matSwapRows]
          have hsw_ge : st.pivCount ≤ (Equiv.swap p i₀ i).val := by
            by_cases hi0 : i = i₀
            · subst hi0; simp [p]
            · rw [Equiv.swap_apply_of_ne_of_ne hip hi0]; omega
          exact hzb _ c hsw_ge hclt
        have h2 : s1.1 p c = 0 := by
          dsimp only [s1, matSwapRows]
          rw [Equiv.swap_apply_left]
          exact hzb i₀ c hi₀.1 hclt
        simp only [s3, matElimCol, s2, matScaleRow, hip, ↓reduceIte, h1, h2, mul_zero, sub_zero]
    · intro c hc
      change (Function.update st.pivRow col (some p) c).isSome = true at hc
      by_cases hcc : c = col
      · subst hcc; omega
      · rw [Function.update_of_ne hcc] at hc
        exact lt_trans (hdom c hc) (Nat.lt_succ_self j)
    · intro c i hci
      change Function.update st.pivRow col (some p) c = some i at hci
      change i.val < st.pivCount + 1
      by_cases hcc : c = col
      · subst hcc
        rw [Function.update_self] at hci
        have : i = p := Option.some.inj hci.symm
        subst this; change st.pivCount < st.pivCount + 1; omega
      · rw [Function.update_of_ne hcc] at hci
        exact lt_trans (hplt c i hci) (Nat.lt_succ_self _)
    · intro c₁ c₂ i h1 h2
      change Function.update st.pivRow col (some p) c₁ = some i at h1
      change Function.update st.pivRow col (some p) c₂ = some i at h2
      by_cases hc1 : c₁ = col <;> by_cases hc2 : c₂ = col
      · exact hc1.trans hc2.symm
      · subst hc1
        rw [Function.update_self] at h1
        rw [Function.update_of_ne hc2] at h2
        have hip : i = p := Option.some.inj h1.symm
        have hlt := hplt c₂ i h2
        have : i.val = st.pivCount := congrArg Fin.val hip
        omega
      · subst hc2
        rw [Function.update_of_ne hc1] at h1
        rw [Function.update_self] at h2
        have hip : i = p := Option.some.inj h2.symm
        have hlt := hplt c₁ i h1
        have : i.val = st.pivCount := congrArg Fin.val hip
        omega
      · rw [Function.update_of_ne hc1] at h1
        rw [Function.update_of_ne hc2] at h2
        exact hinj c₁ c₂ i h1 h2
    · intro i hi
      change i.val < st.pivCount + 1 at hi
      by_cases hip : i.val = st.pivCount
      · refine ⟨col, ?_⟩
        change Function.update st.pivRow col (some p) col = some i
        rw [Function.update_self]
        congr 1; exact Fin.ext hip.symm
      · have hilt : i.val < st.pivCount := by omega
        obtain ⟨c, hc⟩ := hsurj i hilt
        have hcc : c ≠ col := fun heq => by
          have := hdom c (by simp [hc])
          omega
        exact ⟨c, by
          change Function.update st.pivRow col (some p) c = some i
          rw [Function.update_of_ne hcc]; exact hc⟩
    · intro c i hci r
      change Function.update st.pivRow col (some p) c = some i at hci
      change s3.1 r c = if r = i then 1 else 0
      by_cases hcc : c = col
      · subst hcc
        rw [Function.update_self] at hci
        have hip : i = p := Option.some.inj hci.symm
        subst hip
        by_cases hrp : r = p
        · subst hrp; simp only [s3, matElimCol, ↓reduceIte, hs2_piv_one]
        · simp only [s3, matElimCol, hrp, ↓reduceIte, hs2_piv_one, mul_one, sub_self]
      · rw [Function.update_of_ne hcc] at hci
        have hilt : i.val < st.pivCount := hplt c i hci
        have h1 : ∀ row : Fin m, s1.1 row c = if row = i then 1 else 0 := by
          intro row
          dsimp only [s1, matSwapRows]
          rw [hpcol c i hci (Equiv.swap p i₀ row)]
          have : Equiv.swap p i₀ row = i ↔ row = i := by
            conv_lhs => rw [← hswap_fix i hilt]
            exact (Equiv.swap p i₀).apply_eq_iff_eq
          simp [this]
        have hp_ne_i : p ≠ i := fun heq => by have := congrArg Fin.val heq; change st.pivCount = i.val at this; omega
        have h2p : s2.1 p c = 0 := by
          simp only [s2, matScaleRow, ↓reduceIte, h1 p, hp_ne_i, mul_zero]
        have h2r : ∀ row : Fin m, s2.1 row c = if row = i then 1 else 0 := by
          intro row
          by_cases hrp : row = p
          · subst hrp; simp only [h2p, hp_ne_i, ↓reduceIte]
          · simp only [s2, matScaleRow, hrp, ↓reduceIte, h1 row]
        by_cases hrp : r = p
        · subst hrp; simp only [s3, matElimCol, ↓reduceIte, h2p, hp_ne_i]
        · simp only [s3, matElimCol, hrp, ↓reduceIte, h2p, h2r r, mul_zero, sub_zero]
  · push Not at h
    refine ⟨hsol, hker, hp_le, ?_, ?_, hplt, hinj, hsurj, hpcol⟩
    · intro i c hi hc
      by_cases hcc : c = col
      · subst hcc; exact h i hi
      · have hclt : c.val < j := by
          have : c.val ≠ j := fun heq => hcc (Fin.ext (heq.trans hcol.symm))
          omega
        exact hzb i c hi hclt
    · intro c hc; exact lt_trans (hdom c hc) (Nat.lt_succ_self j)

/-- Run RREF across columns `0, ..., k - 1`. -/
noncomputable def rrefGo {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) : ∀ (k : ℕ), k ≤ n → RREFState F m n
  | 0, _ => st
  | k + 1, hk => rrefStep (rrefGo st k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

lemma rrefGo_steps_le {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (rrefGo st k hk).steps ≤ st.steps + k * (3 * (m + 1) * (n + 1) + 1)
  | 0, _ => by simp [rrefGo]
  | k + 1, hk => by
    unfold rrefGo
    have h1 := rrefStep_steps_le (rrefGo st k (Nat.le_of_succ_le hk)) ⟨k, hk⟩
    have h2 := rrefGo_steps_le st k (Nat.le_of_succ_le hk)
    linarith

lemma rrefGo_inv {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M₀ : Matrix (Fin m) (Fin n) F) (b₀ : Fin m → F) :
    ∀ (k : ℕ) (hk : k ≤ n),
      RREFInv M₀ b₀ k (rrefGo ⟨M₀, b₀, 0, fun _ => none, 0⟩ k hk)
  | 0, _ => by
    dsimp only [rrefGo]
    refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, Nat.zero_le m,
            fun _ _ _ hc => by omega,
            fun _ hc => by simp at hc,
            fun _ _ hc => by simp at hc,
            fun _ _ _ hc => by simp at hc,
            fun _ hi => by simp at hi,
            fun _ _ hc => by simp at hc⟩
  | k + 1, hk =>
    rrefStep_inv ⟨k, hk⟩ rfl (rrefGo_inv M₀ b₀ k (Nat.le_of_succ_le hk))

/-- Complete costed RREF Gaussian elimination on an `m × n` system `M₀ x = b₀`. -/
noncomputable def rrefCosted {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M₀ : Matrix (Fin m) (Fin n) F) (b₀ : Fin m → F) : RREFState F m n :=
  rrefGo ⟨M₀, b₀, 0, fun _ => none, 0⟩ n (le_refl n)

lemma rrefCosted_inv {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M₀ : Matrix (Fin m) (Fin n) F) (b₀ : Fin m → F) :
    RREFInv M₀ b₀ n (rrefCosted M₀ b₀) :=
  rrefGo_inv M₀ b₀ n (le_refl n)

lemma rrefCosted_steps_le {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M₀ : Matrix (Fin m) (Fin n) F) (b₀ : Fin m → F) :
    (rrefCosted M₀ b₀).steps ≤ n * (3 * (m + 1) * (n + 1) + 1) := by
  simpa [rrefCosted] using rrefGo_steps_le ⟨M₀, b₀, 0, fun _ => none, 0⟩ n (le_refl n)

/-- Read a particular solution from RREF state (if consistent). -/
def rrefReadSol {F : Type*} [Zero F] {m n : ℕ} (st : RREFState F m n) : Fin n → F :=
  fun c => match st.pivRow c with
    | some i => st.rhs i
    | none => 0

lemma rrefReadSol_spec {F : Type*} [Field F] {m n : ℕ}
    {M₀ : Matrix (Fin m) (Fin n) F} {b₀ : Fin m → F} {st : RREFState F m n}
    (hinv : RREFInv M₀ b₀ n st) (hcons : ∀ i : Fin m, st.pivCount ≤ i.val → st.rhs i = 0) :
    M₀.mulVec (rrefReadSol st) = b₀ := by
  rcases hinv with ⟨hsol, _, _, _, _, hplt, hinj, hsurj, hpcol⟩
  refine (hsol _).mp ?_
  ext r
  simp only [Matrix.mulVec, dotProduct, rrefReadSol]
  by_cases hr : r.val < st.pivCount
  · obtain ⟨c₀, hc₀⟩ := hsurj r hr
    rw [Finset.sum_eq_single c₀]
    · simp [hpcol c₀ r hc₀ r, hc₀]
    · intro c _ hne
      cases hc : st.pivRow c with
      | none => simp
      | some i =>
        have hir : i ≠ r := fun heq => hne (hinj c c₀ r (heq ▸ hc) hc₀)
        have hrc : r ≠ i := hir.symm
        simp [hpcol c i hc r, hrc]
    · simp
  · have hge : st.pivCount ≤ r.val := by omega
    rw [hcons r hge]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    cases hc : st.pivRow c with
    | none => simp
    | some i =>
      have hlt := hplt c i hc
      have hri : r ≠ i := fun heq => by have := congrArg Fin.val heq; omega
      simp [hpcol c i hc r, hri]

/-- Kernel basis vector associated with a free column `f` (`st.pivRow f = none`). -/
def rrefKerVec {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) (f : Fin n) : Fin n → F :=
  fun c => if c = f then 1 else match st.pivRow c with
    | some i => -st.mat i f
    | none => 0

lemma rrefKerVec_apply_self {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) (f : Fin n) : rrefKerVec st f f = 1 := by
  simp [rrefKerVec]

lemma rrefKerVec_ne_zero {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (st : RREFState F m n) (f : Fin n) : rrefKerVec st f ≠ 0 := by
  intro h
  have := congrFun h f
  simp [rrefKerVec] at this

lemma rrefKerVec_mem_ker {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    {M₀ : Matrix (Fin m) (Fin n) F} {b₀ : Fin m → F} {st : RREFState F m n}
    (hinv : RREFInv M₀ b₀ n st) {f : Fin n} (hf : st.pivRow f = none) :
    M₀.mulVec (rrefKerVec st f) = 0 := by
  rcases hinv with ⟨_, hker, _, hzb, _, hplt, hinj, hsurj, hpcol⟩
  refine (hker _).mp ?_
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, rrefKerVec]
  by_cases hr : r.val < st.pivCount
  · obtain ⟨c₀, hc₀⟩ := hsurj r hr
    have hcf : c₀ ≠ f := fun heq => by rw [heq, hf] at hc₀; simp at hc₀
    have hsum : ∑ c : Fin n, st.mat r c *
        (if c = f then 1 else match st.pivRow c with | some i => -st.mat i f | none => 0) =
        ∑ c ∈ ({f, c₀} : Finset (Fin n)), st.mat r c *
          (if c = f then 1 else match st.pivRow c with | some i => -st.mat i f | none => 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => ?_)).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [if_neg hc.1]
      cases hcp : st.pivRow c with
      | none => simp
      | some i =>
        have hir : r ≠ i := fun heq => hc.2 (hinj c c₀ r (heq ▸ hcp) hc₀)
        simp [hpcol c i hcp r, hir]
    rw [hsum, Finset.sum_pair hcf.symm]
    simp [hcf, hc₀, hpcol c₀ r hc₀ r]
  · have hge : st.pivCount ≤ r.val := by omega
    refine Finset.sum_eq_zero (fun c _ => ?_)
    by_cases hcf : c = f
    · subst hcf; simp [hzb r c hge c.isLt]
    · rw [if_neg hcf]
      cases hcp : st.pivRow c with
      | none => simp
      | some i =>
        have hlt := hplt c i hcp
        have hri : r ≠ i := fun heq => by have := congrArg Fin.val heq; omega
        simp [hpcol c i hcp r, hri]

lemma rref_ker_span {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    {M₀ : Matrix (Fin m) (Fin n) F} {b₀ : Fin m → F} {st : RREFState F m n}
    (hinv : RREFInv M₀ b₀ n st) {u : Fin n → F} (hu : M₀.mulVec u = 0) :
    u = ∑ f ∈ Finset.univ.filter (fun c : Fin n => st.pivRow c = none),
      u f • rrefKerVec st f := by
  have hst_u : st.mat.mulVec u = 0 := (hinv.2.1 u).mpr hu
  rcases hinv with ⟨_, _, _, _, _, _, hinj, _, hpcol⟩
  ext c
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, rrefKerVec]
  cases hc : st.pivRow c with
  | none =>
    rw [Finset.sum_eq_single c]
    · simp
    · intro f _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩) hnot
  | some i =>
    have hrow : st.mat.mulVec u i = 0 := congrFun hst_u i
    have hsplit : ∑ col : Fin n, st.mat i col * u col =
        u c + ∑ f ∈ Finset.univ.filter (fun col : Fin n => st.pivRow col = none),
          st.mat i f * u f := by
      rw [← Finset.add_sum_erase Finset.univ (fun col => st.mat i col * u col) (Finset.mem_univ c)]
      congr 1
      · simp [hpcol c i hc i]
      · symm
        refine Finset.sum_subset ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          exact Finset.mem_erase.mpr ⟨fun heq => by rw [heq, hc] at hf; simp at hf, Finset.mem_univ f⟩
        · intro col hcol hnot
          have hne : col ≠ c := (Finset.mem_erase.mp hcol).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          cases hcp : st.pivRow col with
          | none => exact absurd hcp hnot
          | some i' =>
            have hii : i ≠ i' := fun heq => hne (hinj col c i (heq ▸ hcp) hc)
            simp [hpcol col i' hcp i, hii]
    have hsum_eq : ∑ f ∈ Finset.univ.filter (fun col : Fin n => st.pivRow col = none),
        u f * (if c = f then 1 else -st.mat i f) =
        -(∑ f ∈ Finset.univ.filter (fun col : Fin n => st.pivRow col = none),
          st.mat i f * u f) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun f hf => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hcf : c ≠ f := fun heq => by rw [heq, hf] at hc; simp at hc
      rw [ite_eq_right hcf]; ring
    rw [hsum_eq]
    simp only [Matrix.mulVec, dotProduct] at hrow
    rw [hsplit] at hrow
    exact eq_neg_of_add_eq_zero_left hrow

/-- For a square system `M₀ x = b₀`: either `pivCount = n` (giving the unique solution)
    or `pivCount < n` (giving a nonzero kernel vector). -/
lemma rref_square_pivCount_eq_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) F} {b₀ : Fin n → F} {st : RREFState F n n}
    (hinv : RREFInv M₀ b₀ n st) :
    st.pivCount = n ↔ ∀ x : Fin n → F, M₀.mulVec x = 0 → x = 0 := by
  constructor
  · intro hp x hx
    rw [rref_ker_span hinv hx]
    have hempty : Finset.univ.filter (fun c : Fin n => st.pivRow c = none) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      let g : Fin n → Fin n := fun i => Classical.choose (hinv.2.2.2.2.2.2.2.1 i (by omega))
      have hbij : Function.Bijective g := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
        intro i₁ i₂ heq
        have h1 : st.pivRow (g i₁) = some i₁ := Classical.choose_spec (hinv.2.2.2.2.2.2.2.1 i₁ (by omega))
        have h2 : st.pivRow (g i₂) = some i₂ := Classical.choose_spec (hinv.2.2.2.2.2.2.2.1 i₂ (by omega))
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      obtain ⟨i, hi⟩ := hbij.2 c
      have hspec : st.pivRow (g i) = some i := Classical.choose_spec (hinv.2.2.2.2.2.2.2.1 i (by omega))
      rw [hi] at hspec
      simp [hspec]
    rw [hempty, Finset.sum_empty]
  · intro hinj_ker
    by_contra hne
    have hlt : st.pivCount < n := lt_of_le_of_ne hinv.2.2.1 hne
    have hex_free : ∃ f : Fin n, st.pivRow f = none := by
      by_contra hall
      push Not at hall
      let g : Fin n → Fin n := fun c => (st.pivRow c).get (Option.isSome_iff_ne_none.mpr (hall c))
      have hcard : (Finset.univ.image g).card = n := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro c₁ c₂ heq
          have h1 : st.pivRow c₁ = some (g c₁) := (Option.some_get _).symm
          have h2 : st.pivRow c₂ = some (g c₂) := (Option.some_get _).symm
          exact hinv.2.2.2.2.2.2.1 c₁ c₂ (g c₁) h1 (by rwa [heq])
      have hsub : Finset.univ.image g ⊆
          Finset.univ.filter (fun i : Fin n => i.val < st.pivCount) := by
        intro i hi
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv.2.2.2.2.2.1 c _ (Option.some_get _).symm⟩
      have hle1 := Finset.card_le_card hsub
      have hlt2 : (Finset.univ.filter (fun i : Fin n => i.val < st.pivCount)).card < n := by
        have hmem : (⟨st.pivCount, hlt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < st.pivCount) := by
          simp
        calc (Finset.univ.filter (fun i : Fin n => i.val < st.pivCount)).card
            < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.filter_subset _ _, fun heq => hmem (heq.symm ▸ Finset.mem_univ _)⟩)
          _ = n := by simp
      omega
    obtain ⟨f, hf⟩ := hex_free
    exact rrefKerVec_ne_zero st f (hinj_ker _ (rrefKerVec_mem_ker hinv hf))

-- === MODULE: M02b_PolyCost.lean ===
/-! ### Costed Polynomial Arithmetic, GCD, Deterministic GF(2^m) Berlekamp, and Cantor-Zassenhaus -/

/-- Costed Horner evaluation of a polynomial at `x` (≤ `2 * (p.natDegree + 1)` field ops). -/
noncomputable def polyEvalCost {F : Type*} [Field F] (p : Polynomial F) (x : F) : Costed F :=
  ⟨p.eval x, 2 * (p.natDegree + 1)⟩

/-- Multiply a polynomial by (X - C x)` (cost: `2 * (p.natDegree + 1)` field ops). -/
noncomputable def polyMulLinearCost {F : Type*} [Field F]
    (p : Polynomial F) (x : F) : Costed (Polynomial F) :=
  ⟨p * (Polynomial.X - Polynomial.C x), 2 * (p.natDegree + 1)⟩

/-- Compute `∏_{x ∈ xs} (X - C x)` iteratively (cost ≤ `xs.length * (xs.length + 1)` field ops). -/
noncomputable def polyProdLinearCost {F : Type*} [Field F] : List F → Costed (Polynomial F)
  | [] => ⟨1, 0⟩
  | x :: xs =>
    let r := polyProdLinearCost xs
    ⟨r.val * (Polynomial.X - Polynomial.C x), r.steps + 2 * (r.val.natDegree + 1)⟩

lemma polyProdLinearCost_val {F : Type*} [Field F] :
    ∀ xs : List F, (polyProdLinearCost xs).val = (xs.map (fun x => Polynomial.X - Polynomial.C x)).prod
  | [] => by simp [polyProdLinearCost]
  | x :: xs => by
    simp only [polyProdLinearCost, polyProdLinearCost_val xs, List.map_cons, List.prod_cons, mul_comm]

lemma polyProdLinearCost_natDegree {F : Type*} [Field F] :
    ∀ xs : List F, (polyProdLinearCost xs).val.natDegree = xs.length
  | [] => by simp [polyProdLinearCost]
  | x :: xs => by
    simp only [polyProdLinearCost, List.length_cons]
    have hmon : (polyProdLinearCost xs).val.Monic := by
      rw [polyProdLinearCost_val]
      refine List.prod_induction (fun p : Polynomial F => p.Monic) (fun _ _ ha hb => ha.mul hb)
        Polynomial.monic_one ?_
      intro p hp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact Polynomial.monic_X_sub_C a
    rw [Polynomial.natDegree_mul hmon.ne_zero (Polynomial.X_sub_C_ne_zero x),
        polyProdLinearCost_natDegree xs, Polynomial.natDegree_X_sub_C]

lemma polyProdLinearCost_steps_le {F : Type*} [Field F] :
    ∀ xs : List F, (polyProdLinearCost xs).steps ≤ xs.length * (xs.length + 1)
  | [] => by simp [polyProdLinearCost]
  | x :: xs => by
    simp only [polyProdLinearCost, List.length_cons]
    rw [polyProdLinearCost_natDegree xs]
    have ih := polyProdLinearCost_steps_le xs
    nlinarith

/-- Costed polynomial multiplication (cost: `2 * (p.natDegree + 1) * (q.natDegree + 1)` field ops). -/
noncomputable def polyMulCost {F : Type*} [Field F]
    (p q : Polynomial F) : Costed (Polynomial F) :=
  ⟨p * q, 2 * (p.natDegree + 1) * (q.natDegree + 1)⟩

/-- Costed polynomial division/remainder by a monic polynomial `q`. -/
noncomputable def polyDivModCost {F : Type*} [Field F]
    (p q : Polynomial F) : Costed (Polynomial F × Polynomial F) :=
  ⟨(p /ₘ q, p %ₘ q), 2 * (p.natDegree + 1) * (q.natDegree + 1) + 1⟩

/-- Costed modular binary exponentiation `base ^ e %ₘ m` (for monic `m`). -/
noncomputable def polyPowModAux {F : Type*} [Field F] :
    ℕ → Polynomial F → Polynomial F → Polynomial F → ℕ → Costed (Polynomial F)
  | 0, acc, _, _, _ => ⟨acc, 0⟩
  | fuel + 1, acc, base, m, e =>
    if e = 0 then ⟨acc, 0⟩
    else
      let d := m.natDegree + 1
      let acc' := if e % 2 = 1 then (acc * base) %ₘ m else acc
      let base' := (base * base) %ₘ m
      let s := (if e % 2 = 1 then 4 * d * d + 1 else 0) + (4 * d * d + 1)
      let r := polyPowModAux fuel acc' base' m (e / 2)
      ⟨r.val, s + r.steps⟩

lemma polyPowModAux_eval {F : Type*} [Field F] {m : Polynomial F} (hm : m.Monic) :
    ∀ (fuel : ℕ) (acc base : Polynomial F) (e : ℕ) (x : F),
      m.eval x = 0 → e < 2 ^ fuel →
      (polyPowModAux fuel acc base m e).val.eval x = acc.eval x * base.eval x ^ e
  | 0, acc, base, e, x, _, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [polyPowModAux]
  | fuel + 1, acc, base, e, x, hmx, he => by
    unfold polyPowModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right h0]
      have hmod_ev : ∀ p : Polynomial F, (p %ₘ m).eval x = p.eval x := by
        intro p
        have h := Polynomial.modByMonic_add_div p m
        have he := congrArg (fun q : Polynomial F => q.eval x) h
        rw [Polynomial.eval_add, Polynomial.eval_mul, hmx, zero_mul, add_zero] at he
        exact he
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := polyPowModAux_eval hm fuel
        (if e % 2 = 1 then (acc * base) %ₘ m else acc)
        ((base * base) %ₘ m) (e / 2) x hmx hdiv
      simp only [ih, hmod_ev, Polynomial.eval_mul]
      have hsq : (base.eval x * base.eval x) ^ (e / 2) = base.eval x ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rcases Nat.mod_two_eq_zero_or_one e with hev | hod
      · simp only [hev, zero_ne_one, ↓reduceIte, hsq]
        congr 2; omega
      · simp only [hod, ↓reduceIte, hmod_ev, Polynomial.eval_mul, hsq]
        rw [mul_assoc, ← pow_succ']
        congr 2; omega

lemma polyPowModAux_natDegree_lt {F : Type*} [Field F] {m : Polynomial F} (hm : m.Monic)
    (hd : 0 < m.natDegree) :
    ∀ (fuel : ℕ) (acc base : Polynomial F) (e : ℕ),
      acc.natDegree < m.natDegree →
      (polyPowModAux fuel acc base m e).val.natDegree < m.natDegree
  | 0, acc, _, _, hacc => by simpa [polyPowModAux] using hacc
  | fuel + 1, acc, base, e, hacc => by
    unfold polyPowModAux
    by_cases h0 : e = 0
    · simpa [h0] using hacc
    · rw [ite_eq_right h0]
      refine polyPowModAux_natDegree_lt hm hd fuel _ _ (e / 2) ?_
      split_ifs
      · by_cases hz : (acc * base) %ₘ m = 0
        · rw [hz, Polynomial.natDegree_zero]; exact hd
        · exact Polynomial.natDegree_modByMonic_lt (acc * base) hm (by
            intro h1; rw [h1, Polynomial.natDegree_one] at hd; omega)
      · exact hacc

lemma polyPowModAux_steps_le {F : Type*} [Field F] :
    ∀ (fuel : ℕ) (acc base m : Polynomial F) (e : ℕ),
      (polyPowModAux fuel acc base m e).steps ≤ fuel * (8 * (m.natDegree + 1) ^ 2 + 2)
  | 0, _, _, _, _ => by simp [polyPowModAux]
  | fuel + 1, acc, base, m, e => by
    unfold polyPowModAux
    by_cases h0 : e = 0
    · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
    · simp only [h0, ↓reduceIte]
      have ih := polyPowModAux_steps_le fuel
        (if e % 2 = 1 then (acc * base) %ₘ m else acc) ((base * base) %ₘ m) m (e / 2)
      by_cases hm : e % 2 = 1
      · simp only [hm, ↓reduceIte] at ih ⊢; nlinarith
      · simp only [hm, ↓reduceIte] at ih ⊢; nlinarith

/-- Costed monic normalization of a polynomial (cost ≤ `p.natDegree + 2` field ops). -/
noncomputable def polyMakeMonic {F : Type*} [Field F] [DecidableEq F] (p : Polynomial F) :
    Polynomial F :=
  if p = 0 then 0 else p * Polynomial.C p.leadingCoeff⁻¹

lemma polyMakeMonic_monic {F : Type*} [Field F] [DecidableEq F] {p : Polynomial F} (hp : p ≠ 0) :
    (polyMakeMonic p).Monic := by
  simp only [polyMakeMonic, hp, ↓reduceIte, Polynomial.Monic, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C]
  exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)

lemma polyMakeMonic_natDegree {F : Type*} [Field F] [DecidableEq F] (p : Polynomial F) :
    (polyMakeMonic p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [polyMakeMonic, hp]
  · simp only [polyMakeMonic, hp, ↓reduceIte]
    exact Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))

lemma polyMakeMonic_eval_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {p : Polynomial F} (x : F) :
    (polyMakeMonic p).eval x = 0 ↔ p.eval x = 0 := by
  by_cases hp : p = 0
  · simp [polyMakeMonic, hp]
  · simp only [polyMakeMonic, hp, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
      mul_eq_zero, inv_eq_zero, Polynomial.leadingCoeff_ne_zero.mpr hp, or_false]

lemma polyMakeMonic_dvd_iff {F : Type*} [Field F] [DecidableEq F]
    {p q : Polynomial F} :
    polyMakeMonic p ∣ q ↔ p ∣ q := by
  by_cases hp : p = 0
  · simp [polyMakeMonic, hp]
  · simp only [polyMakeMonic, hp, ↓reduceIte]
    have hc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨Polynomial.C p.leadingCoeff⁻¹ * k, by rw [hk]; ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨Polynomial.C p.leadingCoeff * k, by
        rw [hk, mul_assoc, ← mul_assoc (Polynomial.C p.leadingCoeff⁻¹), ← Polynomial.C_mul,
            inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]⟩

/-- Costed Euclidean polynomial GCD over any field `F`. -/
noncomputable def polyGcdAux {F : Type*} [Field F] [DecidableEq F] :
    ℕ → Polynomial F → Polynomial F → Costed (Polynomial F)
  | 0, a, _ => ⟨polyMakeMonic a, a.natDegree + 2⟩
  | fuel + 1, a, b =>
    if b = 0 then ⟨polyMakeMonic a, a.natDegree + 2⟩
    else
      let qm := polyMakeMonic b
      let r := a %ₘ qm
      let step := (b.natDegree + 2) + 2 * (a.natDegree + 1) * (b.natDegree + 1) + 1
      let res := polyGcdAux fuel qm r
      ⟨res.val, step + res.steps⟩

lemma polyGcdAux_spec {F : Type*} [Field F] [DecidableEq F] :
    ∀ (fuel : ℕ) (a b : Polynomial F), b.natDegree < fuel →
      let g := (polyGcdAux fuel a b).val
      (a ≠ 0 ∨ b ≠ 0 → g.Monic) ∧
      g ∣ a ∧ g ∣ b ∧
      (∀ x : F, g.eval x = 0 ↔ a.eval x = 0 ∧ b.eval x = 0)
  | 0, _, _, hlt => by omega
  | fuel + 1, a, b, hlt => by
    unfold polyGcdAux
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte]
      refine ⟨fun h => polyMakeMonic_monic (h.resolve_right (by simp)), ?_, dvd_zero _, ?_⟩
      · exact polyMakeMonic_dvd_iff.mpr dvd_rfl
      · intro x; simp [polyMakeMonic_eval_eq_zero_iff]
    · simp only [hb, ↓reduceIte]
      set qm := polyMakeMonic b
      have hqm_mon : qm.Monic := polyMakeMonic_monic hb
      have hqm_deg : qm.natDegree = b.natDegree := polyMakeMonic_natDegree b
      set r := a %ₘ qm
      by_cases hbd : b.natDegree = 0
      · have hqm1 : qm = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm_mon (hqm_deg.trans hbd)
        have hr0 : r = 0 := by simp [r, hqm1]
        have hres1 : (polyGcdAux fuel qm r).val = 1 := by
          cases fuel with
          | zero => simp [polyGcdAux, hqm1, polyMakeMonic]
          | succ f' => simp [polyGcdAux, hr0, hqm1, polyMakeMonic]
        have h1_dvd_b : (1 : Polynomial F) ∣ b := one_dvd b
        have hb_unit : ∀ x : F, b.eval x ≠ 0 := by
          intro x hbx
          have hqm_ev : qm.eval x = 0 := (polyMakeMonic_eval_eq_zero_iff x).mpr hbx
          simp [hqm1] at hqm_ev
        refine ⟨fun _ => by rw [hres1]; exact Polynomial.monic_one,
                by rw [hres1]; exact one_dvd a,
                by rw [hres1]; exact h1_dvd_b,
                fun x => by rw [hres1]; simp [hb_unit x]⟩
      · have hr_lt : r.natDegree < fuel := by
          have hne1 : qm ≠ 1 := fun h1 => hbd (by rw [← hqm_deg, h1, Polynomial.natDegree_one])
          have hlt' : r.natDegree < qm.natDegree := Polynomial.natDegree_modByMonic_lt a hqm_mon hne1
          omega
        have hih := polyGcdAux_spec fuel qm r hr_lt
        have hdiv_eq : r + qm * (a /ₘ qm) = a := Polynomial.modByMonic_add_div a qm
        have hgd_b : (polyGcdAux fuel qm r).val ∣ b := by
          have h1 : (polyGcdAux fuel qm r).val ∣ qm := hih.2.1
          have hqm_eq : qm = b * Polynomial.C b.leadingCoeff⁻¹ := by simp [qm, polyMakeMonic, hb]
          exact dvd_trans h1 (by
            rw [hqm_eq]
            exact ⟨Polynomial.C b.leadingCoeff, by
              rw [mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb),
                  Polynomial.C_1, mul_one]⟩)
        refine ⟨fun _ => hih.1 (Or.inl hqm_mon.ne_zero), ?_, hgd_b, ?_⟩
        · rw [← hdiv_eq]
          exact dvd_add hih.2.2.1 (dvd_mul_of_dvd_left hih.2.1 _)
        · intro x
          rw [hih.2.2.2 x]
          have hev : r.eval x + qm.eval x * (a /ₘ qm).eval x = a.eval x := by
            simpa using congrArg (fun p : Polynomial F => p.eval x) hdiv_eq
          have hqmx : qm.eval x = 0 ↔ b.eval x = 0 := polyMakeMonic_eval_eq_zero_iff x
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨by rw [← hev, h1, h2]; ring, hqmx.mp h1⟩
          · rintro ⟨ha, hbx⟩
            have h1 : qm.eval x = 0 := hqmx.mpr hbx
            refine ⟨h1, by rw [h1, zero_mul, add_zero] at hev; exact hev.trans ha⟩

lemma polyGcdAux_steps_le {F : Type*} [Field F] [DecidableEq F] :
    ∀ (fuel : ℕ) (a b : Polynomial F) (D : ℕ),
      a.natDegree ≤ D → b.natDegree ≤ D →
      (polyGcdAux fuel a b).steps ≤ (fuel + 1) * (2 * (D + 1) ^ 2 + D + 3)
  | 0, a, _, D, ha, _ => by
    simp only [polyGcdAux]; nlinarith
  | fuel + 1, a, b, D, ha, hb => by
    unfold polyGcdAux
    by_cases hbz : b = 0
    · simp only [hbz, ↓reduceIte]; nlinarith
    · simp only [hbz, ↓reduceIte]
      have hqm_deg : (polyMakeMonic b).natDegree = b.natDegree := polyMakeMonic_natDegree b
      have hr_deg : (a %ₘ polyMakeMonic b).natDegree ≤ D := by
        by_cases h1 : polyMakeMonic b = 1
        · simp [h1]
        · have := Polynomial.natDegree_modByMonic_lt a (polyMakeMonic_monic hbz) h1
          omega
      have ih := polyGcdAux_steps_le fuel (polyMakeMonic b) (a %ₘ polyMakeMonic b) D (by omega) hr_deg
      nlinarith

noncomputable def polyGcdCost {F : Type*} [Field F] [DecidableEq F]
    (a b : Polynomial F) : Costed (Polynomial F) :=
  polyGcdAux (b.natDegree + 1) a b

lemma polyGcdCost_spec {F : Type*} [Field F] [DecidableEq F] (a b : Polynomial F) :
    let g := (polyGcdCost a b).val
    (a ≠ 0 ∨ b ≠ 0 → g.Monic) ∧ g ∣ a ∧ g ∣ b ∧
    (∀ x : F, g.eval x = 0 ↔ a.eval x = 0 ∧ b.eval x = 0) :=
  polyGcdAux_spec (b.natDegree + 1) a b (Nat.lt_succ_self _)

lemma polyGcdCost_steps_le {F : Type*} [Field F] [DecidableEq F]
    (a b : Polynomial F) (D : ℕ) (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) :
    (polyGcdCost a b).steps ≤ (D + 2) * (2 * (D + 1) ^ 2 + D + 3) := by
  have h1 := polyGcdAux_steps_le (b.natDegree + 1) a b D ha hb
  have h2 : (b.natDegree + 1 + 1) * (2 * (D + 1) ^ 2 + D + 3) ≤
      (D + 2) * (2 * (D + 1) ^ 2 + D + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans h1 h2

/-! ### Deterministic Berlekamp Root-Finding over `GF(2^m)` (`CharP F 2`, `|F| = 2^m`) -/

/-- A monic polynomial `f ∈ F[X]` that splits into distinct linear factors over `F`. -/
def IsSplitSquarefree {F : Type*} [Field F] [DecidableEq F] (f : Polynomial F) : Prop :=
  f.Monic ∧ f.roots.Nodup ∧ f.roots.card = f.natDegree

lemma isSplitSquarefree_eq_prod {F : Type*} [Field F] [DecidableEq F]
    {f : Polynomial F} (hf : IsSplitSquarefree f) :
    f = ∏ r ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C r) := by
  have hsp : f.Splits := Polynomial.splits_iff_card_roots.mpr hf.2.2
  have h1 := hsp.eq_prod_roots_of_monic hf.1
  calc f = (f.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := h1
    _ = ∏ r ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C r) := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hf.2.1.dedup]

lemma isSplitSquarefree_dvd {F : Type*} [Field F] [DecidableEq F]
    {f g : Polynomial F} (hf : IsSplitSquarefree f) (hg_mon : g.Monic) (hdvd : g ∣ f) :
    IsSplitSquarefree g := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun hz => hf.1.ne_zero (by rw [hq, hz, mul_zero])
  have hroots : f.roots = g.roots + q.roots := by
    rw [hq, Polynomial.roots_mul (mul_ne_zero hg_mon.ne_zero hq0)]
  have hgnodup : g.roots.Nodup := by
    have := hf.2.1; rw [hroots] at this
    exact (Multiset.nodup_add.mp this).1
  have hcard_le : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  have hq_le : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  have hsum_deg : g.natDegree + q.natDegree = f.natDegree := by
    rw [hq, Polynomial.natDegree_mul hg_mon.ne_zero hq0]
  have hsum_rt : g.roots.card + q.roots.card = f.roots.card := by
    rw [hroots, Multiset.card_add]
  have hfeq : f.roots.card = f.natDegree := hf.2.2
  exact ⟨hg_mon, hgnodup, by omega⟩

lemma poly_coeff_sum' {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  map_sum (Polynomial.lcoeff F j) f s

/-- Encode a vector `v : Fin (d * m) → ZMod 2` as a polynomial of degree `< d` over `F`
    via a `ZMod 2`-linear equivalence `eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)`. -/
noncomputable def berlekampVecToPoly {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {d m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (v : Fin (d * m) → ZMod 2) : Polynomial F :=
  ∑ i : Fin d, Polynomial.C (eF.symm (fun j : Fin m => v (finProdFinEquiv (i, j)))) * Polynomial.X ^ i.val

/-- Decode a polynomial `p` of degree `< d` to a vector `Fin (d * m) → ZMod 2`. -/
noncomputable def berlekampPolyToVec {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {d m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (p : Polynomial F) : Fin (d * m) → ZMod 2 :=
  fun k =>
    let ij := finProdFinEquiv.symm k
    eF (p.coeff ij.1.val) ij.2

lemma berlekampVecToPoly_coeff {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {d m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (v : Fin (d * m) → ZMod 2) (i : Fin d) :
    (berlekampVecToPoly eF v).coeff i.val = eF.symm (fun j => v (finProdFinEquiv (i, j))) := by
  unfold berlekampVecToPoly
  rw [poly_coeff_sum']
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro i' _ hne
    have hval : i.val ≠ i'.val := fun h => hne (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
  · simp

lemma berlekampPolyToVec_toPoly {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {d m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (v : Fin (d * m) → ZMod 2) :
    berlekampPolyToVec eF (berlekampVecToPoly eF v) = v := by
  ext k
  simp only [berlekampPolyToVec]
  rw [berlekampVecToPoly_coeff eF v (finProdFinEquiv.symm k).1]
  simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]

lemma berlekampVecToPoly_of_poly {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {d m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {p : Polynomial F} (hp : p.natDegree < d) :
    berlekampVecToPoly eF (berlekampPolyToVec (d := d) eF p) = p := by
  ext k
  by_cases hk : k < d
  · rw [berlekampVecToPoly_coeff eF _ ⟨k, hk⟩]
    simp [berlekampPolyToVec]
  · have hcoeff0 : (berlekampVecToPoly eF (berlekampPolyToVec (d := d) eF p)).coeff k = 0 := by
      unfold berlekampVecToPoly
      rw [poly_coeff_sum']
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : k ≠ i.val := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    rw [hcoeff0]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The (d * m) × (d * m)` `ZMod 2` matrix representing `g ↦ (g² - g) %ₘ f` on `deg < d`. -/
noncomputable def berlekampMat {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (f : Polynomial F) :
    Matrix (Fin (f.natDegree * m)) (Fin (f.natDegree * m)) (ZMod 2) :=
  fun r c =>
    let gc := berlekampVecToPoly eF (Pi.single c (1 : ZMod 2))
    berlekampPolyToVec eF ((gc ^ 2 - gc) %ₘ f) r

lemma berlekampMat_mulVec_eq {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {f : Polynomial F} (hf : f.Monic)
    (v : Fin (f.natDegree * m) → ZMod 2) :
    (berlekampMat eF f).mulVec v =
      berlekampPolyToVec eF (((berlekampVecToPoly eF v) ^ 2 - berlekampVecToPoly eF v) %ₘ f) := by
  have hv : v = ∑ c : Fin (f.natDegree * m), v c • Pi.single c (1 : ZMod 2) := by
    ext c; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have hlin_poly : ∀ (u₁ u₂ : Fin (f.natDegree * m) → ZMod 2),
      berlekampVecToPoly eF (u₁ + u₂) = berlekampVecToPoly eF u₁ + berlekampVecToPoly eF u₂ := by
    intro u₁ u₂; unfold berlekampVecToPoly
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hadd : (fun j => (u₁ + u₂) (finProdFinEquiv (i, j))) =
        (fun j => u₁ (finProdFinEquiv (i, j))) + (fun j => u₂ (finProdFinEquiv (i, j))) := rfl
    rw [hadd, map_add, map_add, add_mul]
  have hzero_poly : berlekampVecToPoly (d := f.natDegree) eF 0 = 0 := by
    unfold berlekampVecToPoly
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : (fun j : Fin m => (0 : Fin (f.natDegree * m) → ZMod 2) (finProdFinEquiv (i, j))) = 0 := rfl
    rw [h0, map_zero, Polynomial.C_0, zero_mul]
  have hsq_add : ∀ (p q : Polynomial F), (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
    intro p q
    have h2 : (2 : Polynomial F) = 0 := by
      have : ((2 : ℕ) : Polynomial F) = 0 := by
        rw [← Polynomial.C_eq_natCast, show ((2 : ℕ) : F) = 0 from CharP.cast_eq_zero F 2, Polynomial.C_0]
      simpa using this
    rw [add_sq, h2]; ring
  have hfrob : ∀ (u : Fin (f.natDegree * m) → ZMod 2),
      berlekampVecToPoly eF u = ∑ c, (if u c = 1 then berlekampVecToPoly eF (Pi.single c 1) else 0) := by
    intro u
    have hu : u = ∑ c : Fin (f.natDegree * m), u c • Pi.single c (1 : ZMod 2) := by
      ext c; rw [Finset.sum_apply]; simp [Pi.single_apply]
    have hstep : ∀ (s : Finset (Fin (f.natDegree * m))),
        berlekampVecToPoly eF (∑ c ∈ s, u c • Pi.single c (1 : ZMod 2)) =
          ∑ c ∈ s, if u c = 1 then berlekampVecToPoly eF (Pi.single c 1) else 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using hzero_poly
      | cons c s hnot ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hlin_poly, ih]
        congr 1
        have hc : u c = 0 ∨ u c = 1 := by
          exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (u c)
        rcases hc with h0 | h1
        · simpa [h0] using hzero_poly
        · simp [h1]
    rw [← hstep Finset.univ, ← hu]
  have hpow2 : ((berlekampVecToPoly eF v) ^ 2 - berlekampVecToPoly eF v) %ₘ f =
      ∑ c : Fin (f.natDegree * m),
        if v c = 1 then ((berlekampVecToPoly eF (Pi.single c 1)) ^ 2 -
          berlekampVecToPoly eF (Pi.single c 1)) %ₘ f else 0 := by
    have hsub : ∀ p q : Polynomial F, (p + q) %ₘ f = p %ₘ f + q %ₘ f := fun p q =>
      Polynomial.add_modByMonic p q
    have hsum_sq : ∀ (s : Finset (Fin (f.natDegree * m))),
        ((∑ c ∈ s, if v c = 1 then berlekampVecToPoly eF (Pi.single c 1) else 0) ^ 2 -
          ∑ c ∈ s, if v c = 1 then berlekampVecToPoly eF (Pi.single c 1) else 0) %ₘ f =
        ∑ c ∈ s, if v c = 1 then ((berlekampVecToPoly eF (Pi.single c 1)) ^ 2 -
          berlekampVecToPoly eF (Pi.single c 1)) %ₘ f else 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons c s hnot ih =>
        simp only [Finset.sum_cons]
        rw [hsq_add]
        have hre : ∀ a b p q : Polynomial F, (a + b) - (p + q) = (a - p) + (b - q) := fun _ _ _ _ => by ring
        rw [hre, hsub, ih]
        congr 1
        split_ifs <;> simp
    rw [hfrob v, hsum_sq Finset.univ]
  ext r
  rw [hpow2]
  simp only [Matrix.mulVec, dotProduct, berlekampMat, berlekampPolyToVec, poly_coeff_sum', map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hc : v c = 0 ∨ v c = 1 := by
    exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v c)
  rcases hc with h0 | h1
  · simp [h0]
  · simp [h1]

lemma berlekampMat_ker_iff {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {f : Polynomial F} (hf : f.Monic)
    (v : Fin (f.natDegree * m) → ZMod 2) :
    (berlekampMat eF f).mulVec v = 0 ↔
      ((berlekampVecToPoly eF v) ^ 2 - berlekampVecToPoly eF v) %ₘ f = 0 := by
  rw [berlekampMat_mulVec_eq eF hf v]
  constructor
  · intro h
    set r := ((berlekampVecToPoly eF v) ^ 2 - berlekampVecToPoly eF v) %ₘ f
    by_cases h1 : f = 1
    · simp [r, h1]
    · have hdeg : r.natDegree < f.natDegree := Polynomial.natDegree_modByMonic_lt _ hf h1
      have hr0 : berlekampVecToPoly eF (berlekampPolyToVec (d := f.natDegree) eF r) = r :=
        berlekampVecToPoly_of_poly eF hdeg
      rw [h] at hr0
      have hz : berlekampVecToPoly (d := f.natDegree) eF 0 = 0 := by
        unfold berlekampVecToPoly
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have h0 : (fun j : Fin m => (0 : Fin (f.natDegree * m) → ZMod 2) (finProdFinEquiv (i, j))) = 0 := rfl
        rw [h0, map_zero, Polynomial.C_0, zero_mul]
      exact hr0.symm.trans hz
  · intro h
    ext k
    simp [h, berlekampPolyToVec]

/-- For a split squarefree monic polynomial `f` of degree ≥ 2 over `GF(2^m)`, at least one
    free-column kernel vector of `berlekampMat eF f` yields a proper nontrivial factor via `gcd`. -/
lemma berlekamp_exists_split {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {f : Polynomial F}
    (hf : IsSplitSquarefree f) (hdeg : 2 ≤ f.natDegree) :
    let st := rrefCosted (berlekampMat eF f) 0
    ∃ c : Fin (f.natDegree * m),
      st.pivRow c = none ∧
      let h := (polyGcdCost f (berlekampVecToPoly eF (rrefKerVec st c))).val
      1 ≤ h.natDegree ∧ h.natDegree < f.natDegree ∧ h.Monic ∧ h ∣ f := by
  intro st
  have hinv := rrefCosted_inv (berlekampMat eF f) 0
  have hcard : 2 ≤ f.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hf.2.1, hf.2.2]; exact hdeg
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < f.roots.toFinset.card)
  -- Construct Lagrange indicator polynomial g₀ with g₀(r₁) = 1 and g₀(r) = 0 for all other roots.
  let S := f.roots.toFinset
  let g₀ : Polynomial F := Lagrange.interpolate S id (fun r => if r = r₁ then 1 else 0)
  have hg₀_deg : g₀.natDegree < f.natDegree := by
    have hlt := Lagrange.degree_interpolate_lt (s := S) (v := id)
      (r := fun r => if r = r₁ then (1 : F) else 0) (Set.injOn_id _)
    have hScard : S.card = f.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hf.2.1, hf.2.2]
    rw [hScard] at hlt
    by_cases hz : g₀ = 0
    · rw [hz, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree hz] at hlt
      exact_mod_cast hlt
  have hg₀_ev : ∀ r ∈ S, g₀.eval r = if r = r₁ then 1 else 0 := fun r hr =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hr
  have hg₀_dvd : f ∣ g₀ ^ 2 - g₀ := by
    rw [isSplitSquarefree_eq_prod hf]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun r hr => ?_)
    · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, hg₀_ev r hr]
      split_ifs <;> ring
  have hg₀_mod : (g₀ ^ 2 - g₀) %ₘ f = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hf.1).mpr hg₀_dvd
  let v₀ : Fin (f.natDegree * m) → ZMod 2 := berlekampPolyToVec (d := f.natDegree) eF g₀
  have hv₀_eq : berlekampVecToPoly eF v₀ = g₀ := berlekampVecToPoly_of_poly eF hg₀_deg
  have hv₀_ker : (berlekampMat eF f).mulVec v₀ = 0 :=
    (berlekampMat_ker_iff eF hf.1 v₀).mpr (by rw [hv₀_eq]; exact hg₀_mod)
  have hex_c : ∃ c : Fin (f.natDegree * m), st.pivRow c = none ∧
      (berlekampVecToPoly eF (rrefKerVec st c)).eval r₁ ≠
        (berlekampVecToPoly eF (rrefKerVec st c)).eval r₂ := by
    by_contra hall
    push Not at hall
    have hspan := rref_ker_span hinv hv₀_ker
    have hcontra : ∀ (s : Finset (Fin (f.natDegree * m))),
        (∀ c ∈ s, st.pivRow c = none) →
        (berlekampVecToPoly eF (∑ c ∈ s, v₀ c • rrefKerVec st c)).eval r₁ =
          (berlekampVecToPoly eF (∑ c ∈ s, v₀ c • rrefKerVec st c)).eval r₂ := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty =>
        have hz : berlekampVecToPoly (d := f.natDegree) eF 0 = 0 := by
          unfold berlekampVecToPoly
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have h0 : (fun j : Fin m => (0 : Fin (f.natDegree * m) → ZMod 2) (finProdFinEquiv (i, j))) = 0 := rfl
          rw [h0, map_zero, Polynomial.C_0, zero_mul]
        simp [hz]
      | cons c s hnot ih =>
        have hc_none : st.pivRow c = none := hs c (Finset.mem_cons_self c s)
        have ih' := ih (fun x hx => hs x (Finset.mem_cons_of_mem hx))
        rw [Finset.sum_cons]
        have hvc : v₀ c = 0 ∨ v₀ c = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v₀ c)
        rcases hvc with h0 | h1
        · rw [h0, zero_smul, zero_add]; exact ih'
        · rw [h1, one_smul]
          have hadd : berlekampVecToPoly eF (rrefKerVec st c + ∑ x ∈ s, v₀ x • rrefKerVec st x) =
              berlekampVecToPoly eF (rrefKerVec st c) +
                berlekampVecToPoly eF (∑ x ∈ s, v₀ x • rrefKerVec st x) := by
            unfold berlekampVecToPoly
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have ha : (fun j => (rrefKerVec st c + ∑ x ∈ s, v₀ x • rrefKerVec st x) (finProdFinEquiv (i, j))) =
                (fun j => rrefKerVec st c (finProdFinEquiv (i, j))) +
                (fun j => (∑ x ∈ s, v₀ x • rrefKerVec st x) (finProdFinEquiv (i, j))) := rfl
            rw [ha, map_add, map_add, add_mul]
          rw [hadd, Polynomial.eval_add, Polynomial.eval_add, hall c hc_none, ih']
    have heq_g0 := hcontra (Finset.univ.filter (fun c => st.pivRow c = none))
      (fun c hc => (Finset.mem_filter.mp hc).2)
    rw [← hspan, hv₀_eq, hg₀_ev r₁ hr₁, hg₀_ev r₂ hr₂] at heq_g0
    simp [hne.symm] at heq_g0
  obtain ⟨c, hc_none, hdiff⟩ := hex_c
  refine ⟨c, hc_none, ?_⟩
  set gc := berlekampVecToPoly eF (rrefKerVec st c)
  have hspec := polyGcdCost_spec f gc
  set h := (polyGcdCost f gc).val
  have hmon : h.Monic := hspec.1 (Or.inl hf.1.ne_zero)
  have hdvd : h ∣ f := hspec.2.1
  have hgc_mod : (gc ^ 2 - gc) %ₘ f = 0 :=
    (berlekampMat_ker_iff eF hf.1 (rrefKerVec st c)).mp (rrefKerVec_mem_ker hinv hc_none)
  have hgc_bool : ∀ r ∈ S, gc.eval r = 0 ∨ gc.eval r = 1 := by
    intro r hr
    have hrf : f.eval r = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
    have hdv := (Polynomial.modByMonic_eq_zero_iff_dvd hf.1).mp hgc_mod
    obtain ⟨q, hq⟩ := hdv
    have hev : gc.eval r ^ 2 - gc.eval r = 0 := by
      have := congrArg (fun p : Polynomial F => p.eval r) hq
      simpa [hrf] using this
    have hmul : gc.eval r * (gc.eval r - 1) = 0 := by linear_combination hev
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hfr₁ : f.eval r₁ = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr₁)
  have hfr₂ : f.eval r₂ = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr₂)
  have hone_zero : (h.eval r₁ = 0 ∧ h.eval r₂ ≠ 0) ∨ (h.eval r₂ = 0 ∧ h.eval r₁ ≠ 0) := by
    rcases hgc_bool r₁ hr₁ with h1 | h1 <;> rcases hgc_bool r₂ hr₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hdiff
    · left; refine ⟨(hspec.2.2.2 r₁).mpr ⟨hfr₁, h1⟩, ?_⟩
      intro hr; have := ((hspec.2.2.2 r₂).mp hr).2; simp [h2] at this
    · right; refine ⟨(hspec.2.2.2 r₂).mpr ⟨hfr₂, h2⟩, ?_⟩
      intro hr; have := ((hspec.2.2.2 r₁).mp hr).2; simp [h1] at this
    · exact absurd (h1.trans h2.symm) hdiff
  have hdeg_pos : 1 ≤ h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    rcases hone_zero with ⟨hr, _⟩ | ⟨hr, _⟩ <;> simp [hh1] at hr
  have hdeg_lt : h.natDegree < f.natDegree := by
    have hle : h.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hf.1.ne_zero
    by_contra hge
    have heq : h.natDegree = f.natDegree := by omega
    have hhf : h = f := by
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := fun hz => hf.1.ne_zero (by rw [hq, hz, mul_zero])
      have hqd : q.natDegree = 0 := by
        have hmul_deg := Polynomial.natDegree_mul hmon.ne_zero hq0
        rw [← hq] at hmul_deg
        omega
      have hq_mon : q.Monic := by
        have hlc : h.leadingCoeff * q.leadingCoeff = f.leadingCoeff := by
          rw [← Polynomial.leadingCoeff_mul, ← hq]
        rw [hmon.leadingCoeff, one_mul, hf.1.leadingCoeff] at hlc
        exact hlc
      rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hqd, mul_one]
    rcases hone_zero with ⟨_, hnr⟩ | ⟨_, hnr⟩
    · exact hnr (by rw [hhf]; exact hfr₂)
    · exact hnr (by rw [hhf]; exact hfr₁)
  exact ⟨hdeg_pos, hdeg_lt, hmon, hdvd⟩

-- === MODULE: M02c_RootFind.lean ===
/-! ### Deterministic `GF(2^m)` Berlekamp Root-Finder & Cantor-Zassenhaus Trial Lemma -/

/-- Exact costed wrapper for deterministic Berlekamp root-finding of a split squarefree monic
    polynomial over `GF(2^m)` (`CharP F 2`, `eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)`).
    Every recursive split strictly shrinks degree using `berlekamp_exists_split`. -/
noncomputable def berlekampGF2Aux {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    ℕ → Polynomial F → Costed (Finset F)
  | 0, _ => ⟨∅, 0⟩
  | fuel + 1, f =>
    if h0 : f.natDegree = 0 then ⟨∅, 1⟩
    else if h1 : f.natDegree = 1 then ⟨{-f.coeff 0}, 2⟩
    else
      let d := f.natDegree
      let st := rrefCosted (berlekampMat eF f) 0
      let buildSteps := (d * m) * (2 * (d + 1) ^ 2 + d * m + 1)
      let scanSteps := (d * m) * ((d + 2) * (2 * (d + 1) ^ 2 + d + 3))
      letI := Classical.propDecidable (∃ c : Fin (d * m), st.pivRow c = none ∧
          let h := (polyGcdCost f (berlekampVecToPoly eF (rrefKerVec st c))).val
          1 ≤ h.natDegree ∧ h.natDegree < d ∧ h.Monic ∧ h ∣ f)
      if hex : ∃ c : Fin (d * m), st.pivRow c = none ∧
          let h := (polyGcdCost f (berlekampVecToPoly eF (rrefKerVec st c))).val
          1 ≤ h.natDegree ∧ h.natDegree < d ∧ h.Monic ∧ h ∣ f then
        let c := Classical.choose hex
        let h := (polyGcdCost f (berlekampVecToPoly eF (rrefKerVec st c))).val
        let q := f /ₘ h
        let r1 := berlekampGF2Aux eF fuel h
        let r2 := berlekampGF2Aux eF fuel q
        ⟨r1.val ∪ r2.val, buildSteps + st.steps + scanSteps + r1.steps + r2.steps⟩
      else
        ⟨∅, buildSteps + st.steps + scanSteps⟩

/-- Total polynomial-time step budget per split node in `berlekampGF2Aux`. -/
def berlekampNodeCost (d m : ℕ) : ℕ :=
  (d * m) * (2 * (d + 1) ^ 2 + d * m + 1) +
  (d * m) * (3 * (d * m + 1) * (d * m + 1) + 1) +
  (d * m) * ((d + 2) * (2 * (d + 1) ^ 2 + d + 3)) + 2

lemma berlekampNodeCost_mono {d₁ d₂ m : ℕ} (hd : d₁ ≤ d₂) :
    berlekampNodeCost d₁ m ≤ berlekampNodeCost d₂ m := by
  unfold berlekampNodeCost
  gcongr

/-- Exact binary-tree node bound: a recursion tree for a polynomial of degree `d ≥ 1`
    has at most `2 * d - 1` nodes, so total steps ≤ (2 * d - 1) * berlekampNodeCost d m`. -/
lemma berlekampGF2Aux_steps_le {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    ∀ (fuel : ℕ) (f : Polynomial F),
      IsSplitSquarefree f → 1 ≤ f.natDegree → f.natDegree ≤ fuel →
      (berlekampGF2Aux eF fuel f).steps ≤ (2 * f.natDegree - 1) * berlekampNodeCost f.natDegree m
  | 0, f, _, h1, hle => by omega
  | fuel + 1, f, hf, hpos, hle => by
    unfold berlekampGF2Aux
    have h0 : f.natDegree ≠ 0 := by omega
    rw [dite_eq_right h0]
    by_cases h1 : f.natDegree = 1
    · rw [dite_eq_left h1]
      dsimp only
      rw [h1]; unfold berlekampNodeCost; omega
    · rw [dite_eq_right h1]
      have hdeg2 : 2 ≤ f.natDegree := by omega
      have hst : (rrefCosted (berlekampMat eF f) 0).steps ≤
          (f.natDegree * m) * (3 * (f.natDegree * m + 1) * (f.natDegree * m + 1) + 1) :=
        rrefCosted_steps_le _ _
      have hsplit := berlekamp_exists_split eF hf hdeg2
      rw [dite_eq_left hsplit]
      set c := Classical.choose hsplit
      set h := (polyGcdCost f (berlekampVecToPoly eF (rrefKerVec (rrefCosted (berlekampMat eF f) 0) c))).val
      have hc := Classical.choose_spec hsplit
      have hpos_h : 1 ≤ h.natDegree := hc.2.1
      have hlt_h : h.natDegree < f.natDegree := hc.2.2.1
      have hmon_h : h.Monic := hc.2.2.2.1
      have hdvd_h : h ∣ f := hc.2.2.2.2
      set q := f /ₘ h
      have hq_mul : h * q = f := by
        have hmod : f %ₘ h = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hmon_h).mpr hdvd_h
        have := Polynomial.modByMonic_add_div f h
        simpa [q, hmod] using this
      have hq_mon : q.Monic := by
        have hlc : h.leadingCoeff * q.leadingCoeff = f.leadingCoeff := by
          rw [← Polynomial.leadingCoeff_mul, hq_mul]
        rw [hmon_h.leadingCoeff, one_mul, hf.1.leadingCoeff] at hlc
        exact hlc
      have hq_dvd : q ∣ f := ⟨h, by rw [mul_comm, hq_mul]⟩
      have hsum_deg : h.natDegree + q.natDegree = f.natDegree := by
        rw [← hq_mul, Polynomial.natDegree_mul hmon_h.ne_zero hq_mon.ne_zero]
      have hh_ssf : IsSplitSquarefree h := isSplitSquarefree_dvd hf hmon_h hdvd_h
      have hq_ssf : IsSplitSquarefree q := isSplitSquarefree_dvd hf hq_mon hq_dvd
      have hih1 := berlekampGF2Aux_steps_le eF fuel h hh_ssf hpos_h (by omega)
      have hih2 := berlekampGF2Aux_steps_le eF fuel q hq_ssf (by omega) (by omega)
      have hm1 : berlekampNodeCost h.natDegree m ≤ berlekampNodeCost f.natDegree m :=
        berlekampNodeCost_mono (by omega)
      have hm2 : berlekampNodeCost q.natDegree m ≤ berlekampNodeCost f.natDegree m :=
        berlekampNodeCost_mono (by omega)
      have hb1 : (2 * h.natDegree - 1) * berlekampNodeCost h.natDegree m ≤
          (2 * h.natDegree - 1) * berlekampNodeCost f.natDegree m :=
        Nat.mul_le_mul_left _ hm1
      have hb2 : (2 * q.natDegree - 1) * berlekampNodeCost q.natDegree m ≤
          (2 * q.natDegree - 1) * berlekampNodeCost f.natDegree m :=
        Nat.mul_le_mul_left _ hm2
      have hnc_le : (f.natDegree * m) * (2 * (f.natDegree + 1) ^ 2 + f.natDegree * m + 1) +
          (rrefCosted (berlekampMat eF f) 0).steps +
          (f.natDegree * m) * ((f.natDegree + 2) * (2 * (f.natDegree + 1) ^ 2 + f.natDegree + 3)) ≤
          berlekampNodeCost f.natDegree m := by
        unfold berlekampNodeCost; omega
      have hcoeff : 1 + (2 * h.natDegree - 1) + (2 * q.natDegree - 1) = 2 * f.natDegree - 1 := by
        omega
      dsimp only
      calc _ ≤ berlekampNodeCost f.natDegree m +
               (2 * h.natDegree - 1) * berlekampNodeCost f.natDegree m +
               (2 * q.natDegree - 1) * berlekampNodeCost f.natDegree m := by
            have := le_trans hih1 hb1
            have := le_trans hih2 hb2
            linarith
        _ = (1 + (2 * h.natDegree - 1) + (2 * q.natDegree - 1)) * berlekampNodeCost f.natDegree m := by ring
        _ = (2 * f.natDegree - 1) * berlekampNodeCost f.natDegree m := by rw [hcoeff]

lemma berlekampGF2Aux_roots {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    ∀ (fuel : ℕ) (f : Polynomial F),
      IsSplitSquarefree f → f.natDegree ≤ fuel →
      (berlekampGF2Aux eF fuel f).val = f.roots.toFinset
  | 0, f, hf, hle => by
    have hd0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf.1 hd0
    simp [berlekampGF2Aux, hf1]
  | fuel + 1, f, hf, hle => by
    unfold berlekampGF2Aux
    by_cases h0 : f.natDegree = 0
    · simp only [h0, ↓reduceDIte]
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf.1 h0
      simp [hf1]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : f.natDegree = 1
      · simp only [h1, ↓reduceDIte]
        have hf_eq : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
          have := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
          have hlc1 : f.coeff 1 = 1 := by rw [← h1]; exact hf.1.coeff_natDegree
          rw [hlc1] at this
          simpa using this
        ext r
        simp only [Finset.mem_singleton, Multiset.mem_toFinset,
          Polynomial.mem_roots hf.1.ne_zero, Polynomial.IsRoot.def]
        rw [hf_eq]
        simp [add_eq_zero_iff_eq_neg]
      · simp only [h1, ↓reduceDIte]
        have hdeg2 : 2 ≤ f.natDegree := by omega
        have hsplit := berlekamp_exists_split eF hf hdeg2
        rw [dif_pos hsplit]
        set c := Classical.choose hsplit
        set h := (polyGcdCost f (berlekampVecToPoly eF (rrefKerVec (rrefCosted (berlekampMat eF f) 0) c))).val
        have hc := Classical.choose_spec hsplit
        set q := f /ₘ h
        have hq_mul : h * q = f := by
          have hmod : f %ₘ h = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hc.2.2.2.1).mpr hc.2.2.2.2
          have := Polynomial.modByMonic_add_div f h
          simpa [q, hmod] using this
        have hq_mon : q.Monic := by
          have hlc : h.leadingCoeff * q.leadingCoeff = f.leadingCoeff := by
            rw [← Polynomial.leadingCoeff_mul, hq_mul]
          rw [hc.2.2.2.1.leadingCoeff, one_mul, hf.1.leadingCoeff] at hlc
          exact hlc
        have hq_dvd : q ∣ f := ⟨h, by rw [mul_comm, hq_mul]⟩
        have hsum_deg : h.natDegree + q.natDegree = f.natDegree := by
          rw [← hq_mul, Polynomial.natDegree_mul hc.2.2.2.1.ne_zero hq_mon.ne_zero]
        have hh_ssf : IsSplitSquarefree h := isSplitSquarefree_dvd hf hc.2.2.2.1 hc.2.2.2.2
        have hq_ssf : IsSplitSquarefree q := isSplitSquarefree_dvd hf hq_mon hq_dvd
        have hpos_h : 1 ≤ h.natDegree := hc.2.1
        have hlt_h : h.natDegree < f.natDegree := hc.2.2.1
        rw [berlekampGF2Aux_roots eF fuel h hh_ssf (by omega),
            berlekampGF2Aux_roots eF fuel q hq_ssf (by omega)]
        rw [← hq_mul, Polynomial.roots_mul (mul_ne_zero hc.2.2.2.1.ne_zero hq_mon.ne_zero),
            Multiset.toFinset_add]

/-- Top-level deterministic `GF(2^m)` Berlekamp root-finder. -/
noncomputable def berlekampGF2 {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (f : Polynomial F) : Costed (Finset F) :=
  berlekampGF2Aux eF f.natDegree f

lemma berlekampGF2_roots {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {f : Polynomial F} (hf : IsSplitSquarefree f) :
    (berlekampGF2 eF f).val = f.roots.toFinset :=
  berlekampGF2Aux_roots eF f.natDegree f hf (le_refl _)

/-! ### Cantor-Zassenhaus Single Randomized Trial (Odd Characteristic) -/

/-- One Cantor-Zassenhaus split trial on monic polynomial `p` with parameter `a ∈ F`:
    computes `gcd(p, (X + C a)^((|F| - 1)/2) - 1)` in `poly(deg p, log |F|)` field ops. -/
noncomputable def czOddTrial {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : Polynomial F) (a : F) : Costed (Polynomial F) :=
  let e := (Fintype.card F - 1) / 2
  let fuel := Nat.clog 2 (e + 1)
  let powRes := polyPowModAux fuel 1 (Polynomial.X + Polynomial.C a) p e
  let subRes := Costed.mk (powRes.val - 1) (powRes.steps + 1)
  let gcdRes := polyGcdCost p subRes.val
  ⟨gcdRes.val, subRes.steps + gcdRes.steps⟩

lemma czOddTrial_steps_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : Polynomial F) (hp : p.Monic) (hd : 0 < p.natDegree) (a : F) :
    (czOddTrial p a).steps ≤
      Nat.clog 2 ((Fintype.card F - 1) / 2 + 1) * (8 * (p.natDegree + 1) ^ 2 + 2) + 1 +
      (p.natDegree + 2) * (2 * (p.natDegree + 1) ^ 2 + p.natDegree + 3) := by
  unfold czOddTrial
  dsimp only
  set e := (Fintype.card F - 1) / 2
  set fuel := Nat.clog 2 (e + 1)
  have h1 := polyPowModAux_steps_le fuel 1 (Polynomial.X + Polynomial.C a) p e
  have hpow_deg : (polyPowModAux fuel 1 (Polynomial.X + Polynomial.C a) p e).val.natDegree < p.natDegree :=
    polyPowModAux_natDegree_lt hp hd fuel 1 (Polynomial.X + Polynomial.C a) e (by simpa using hd)
  have hsub_deg : ((polyPowModAux fuel 1 (Polynomial.X + Polynomial.C a) p e).val - 1).natDegree ≤ p.natDegree := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [le_of_lt hpow_deg]
  have h2 := polyGcdCost_steps_le p ((polyPowModAux fuel 1 (Polynomial.X + Polynomial.C a) p e).val - 1)
    p.natDegree (le_refl _) hsub_deg
  omega

/-- Cantor-Zassenhaus odd-characteristic split probability lemma:
    for any odd finite field `F` of size `q` and any two distinct elements `r₁ ≠ r₂`,
    at least (q - 1) / 2` choices of `a ∈ F` yield a polynomial `gcd(p, (X+a)^((q-1)/2) - 1)`
    that vanishes at exactly one of `r₁, r₂` (probability `≥ (q - 1)/(2q)`). -/
lemma czOddTrial_split_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Fintype.card F % 2 = 1)
    {p : Polynomial F} (hp : p.Monic) (hd : 0 < p.natDegree)
    {r₁ r₂ : F} (hr₁ : p.eval r₁ = 0) (hr₂ : p.eval r₂ = 0) (hne : r₁ ≠ r₂) :
    (Fintype.card F - 1) / 2 ≤
      (Finset.univ.filter (fun a : F =>
        ((czOddTrial p a).val.eval r₁ = 0 ∧ (czOddTrial p a).val.eval r₂ ≠ 0) ∨
        ((czOddTrial p a).val.eval r₂ = 0 ∧ (czOddTrial p a).val.eval r₁ ≠ 0))).card := by
  set q := Fintype.card F
  set e := (q - 1) / 2
  have h2e : 2 * e = q - 1 := by omega
  have he_pos : 0 < e := by
    have : 2 ≤ q := Fintype.one_lt_card
    omega
  have hlt_fuel : e < 2 ^ Nat.clog 2 (e + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (e + 1)
    omega
  have hneg1_ne1 : (-1 : F) ≠ 1 := by
    intro h
    have h20 : (2 : F) = 0 := by linear_combination -h
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h20
    have hch_pos : 0 < ringChar F := by
      by_contra hc; push Not at hc
      have h0 : ringChar F = 0 := by omega
      have := ringChar.spec F 2
      rw [h0] at this; exact absurd (this.mp h20) (by norm_num)
    haveI : Fact (0 < ringChar F) := ⟨hch_pos⟩
    haveI : NeZero (ringChar F) := ⟨by omega⟩
    have hch_prime : Nat.Prime (ringChar F) := (CharP.char_is_prime_of_pos F (ringChar F)).out
    have hch2 : ringChar F = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hch_prime.ne_one
    obtain ⟨k, _, hk⟩ := FiniteField.card F (ringChar F)
    rw [hch2] at hk
    have : q % 2 = 0 := by
      have : q = 2 ^ (k : ℕ) := by exact_mod_cast hk
      rw [this, Nat.pow_mod]; exact Nat.zero_pow (by exact_mod_cast k.pos) |> fun _ => by
        cases hkv : (k : ℕ) with
        | zero => exact absurd (hkv ▸ k.pos) (by omega)
        | succ k' => simp [pow_succ']
    omega
  -- Count non-squares in F: elements u with u^e = -1.
  let nonSq : Finset F := Finset.univ.filter (fun u : F => u ^ e = -1)
  have hnonSq_card : nonSq.card = e := by
    let sqSet : Finset F := Finset.univ.filter (fun u : F => u ^ e = 1)
    have hsq_le : sqSet.card ≤ e := by
      have hsub : sqSet ⊆ (Polynomial.X ^ e - 1 : Polynomial F).roots.toFinset := by
        intro u hu
        simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simp [Polynomial.IsRoot.def, hu]
        · intro hz
          have hdeg : (Polynomial.X ^ e - 1 : Polynomial F).natDegree = e := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · simp
            · simpa using he_pos
          rw [hz, Polynomial.natDegree_zero] at hdeg; omega
      calc sqSet.card
          ≤ (Polynomial.X ^ e - 1 : Polynomial F).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (Polynomial.X ^ e - 1 : Polynomial F).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ e - 1 : Polynomial F).natDegree := Polynomial.card_roots' _
        _ = e := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · simp
            · simpa using he_pos
    have hns_le : nonSq.card ≤ e := by
      have hsub : nonSq ⊆ (Polynomial.X ^ e + 1 : Polynomial F).roots.toFinset := by
        intro u hu
        simp only [nonSq, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simp [Polynomial.IsRoot.def, hu]
        · intro hz
          have hdeg : (Polynomial.X ^ e + 1 : Polynomial F).natDegree = e := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · simp
            · simpa using he_pos
          rw [hz, Polynomial.natDegree_zero] at hdeg; omega
      calc nonSq.card
          ≤ (Polynomial.X ^ e + 1 : Polynomial F).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (Polynomial.X ^ e + 1 : Polynomial F).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ e + 1 : Polynomial F).natDegree := Polynomial.card_roots' _
        _ = e := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · simp
            · simpa using he_pos
    have hdisj : Disjoint sqSet nonSq :=
      Finset.disjoint_left.mpr (fun u h1 h2 => by
        simp only [sqSet, nonSq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hneg1_ne1 (h2.symm.trans h1))
    have hcov : sqSet ∪ nonSq = Finset.univ.erase (0 : F) := by
      ext u
      simp only [Finset.mem_union, sqSet, nonSq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h1 | h2) hz
        · subst hz; simp [zero_pow he_pos.ne'] at h1
        · subst hz; simp [zero_pow he_pos.ne'] at h2
      · intro hu
        have hpow : (u ^ e) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm e 2, h2e]
          exact FiniteField.pow_card_sub_one_eq_one u hu
        have hfac : (u ^ e - 1) * (u ^ e + 1) = 0 := by linear_combination hpow
        rcases mul_eq_zero.mp hfac with ha | hb
        · exact Or.inl (sub_eq_zero.mp ha)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hb)
    have htot : sqSet.card + nonSq.card = q - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ]
    omega
  -- Map each non-square u to a = (u * r₂ - r₁) / (1 - u).
  let φ : F → F := fun u => (u * r₂ - r₁) / (1 - u)
  have h1_not_nonSq : ∀ u ∈ nonSq, u ≠ 1 := by
    intro u hu heq
    subst heq
    simp only [nonSq, Finset.mem_filter, Finset.mem_univ, true_and, one_pow] at hu
    exact hneg1_ne1 hu.symm
  have h0_not_nonSq : ∀ u ∈ nonSq, u ≠ 0 := by
    intro u hu heq
    subst heq
    simp only [nonSq, Finset.mem_filter, Finset.mem_univ, true_and, zero_pow he_pos.ne'] at hu
    exact neg_ne_zero.mpr one_ne_zero hu.symm
  have hφ_inj : Set.InjOn φ nonSq := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1a : (1 : F) - u₁ ≠ 0 := sub_ne_zero.mpr (h1_not_nonSq u₁ hu₁).symm
    have h1b : (1 : F) - u₂ ≠ 0 := sub_ne_zero.mpr (h1_not_nonSq u₂ hu₂).symm
    dsimp only [φ] at heq
    rw [div_eq_div_iff h1a h1b] at heq
    have hfac : (u₁ - u₂) * (r₂ - r₁) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne.symm))
  have hφ_sub : nonSq.image φ ⊆
      Finset.univ.filter (fun a : F =>
        ((czOddTrial p a).val.eval r₁ = 0 ∧ (czOddTrial p a).val.eval r₂ ≠ 0) ∨
        ((czOddTrial p a).val.eval r₂ = 0 ∧ (czOddTrial p a).val.eval r₁ ≠ 0)) := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have h1u : (1 : F) - u ≠ 0 := sub_ne_zero.mpr (h1_not_nonSq u hu).symm
    have hr₂a : r₂ + φ u ≠ 0 := by
      have : r₂ + φ u = (r₂ - r₁) / (1 - u) := by
        dsimp only [φ]; field_simp [h1u]; ring
      rw [this]; exact div_ne_zero (sub_ne_zero.mpr hne.symm) h1u
    have hratio : r₁ + φ u = u * (r₂ + φ u) := by
      dsimp only [φ]; field_simp [h1u]; ring
    have hu_pow : u ^ e = -1 := (Finset.mem_filter.mp hu).2
    have hpow_neg : (r₁ + φ u) ^ e = -((r₂ + φ u) ^ e) := by
      rw [hratio, mul_pow, hu_pow]; ring
    have hgcd_ev : ∀ r : F, p.eval r = 0 →
        ((czOddTrial p (φ u)).val.eval r = 0 ↔ (r + φ u) ^ e = 1) := by
      intro r hr
      unfold czOddTrial
      dsimp only
      rw [(polyGcdCost_spec p _).2.2.2 r]
      simp only [hr, true_and, Polynomial.eval_sub, Polynomial.eval_one]
      rw [polyPowModAux_eval hp _ 1 (Polynomial.X + Polynomial.C (φ u)) e r hr hlt_fuel]
      simp [sub_eq_zero]
    have h2_sq : ((r₂ + φ u) ^ e) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm e 2, h2e]
      exact FiniteField.pow_card_sub_one_eq_one _ hr₂a
    have h2_pm : (r₂ + φ u) ^ e = 1 ∨ (r₂ + φ u) ^ e = -1 := by
      have hfac : ((r₂ + φ u) ^ e - 1) * ((r₂ + φ u) ^ e + 1) = 0 := by linear_combination h2_sq
      rcases mul_eq_zero.mp hfac with ha' | hb'
      · exact Or.inl (sub_eq_zero.mp ha')
      · exact Or.inr (eq_neg_of_add_eq_zero_left hb')
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      hgcd_ev r₁ hr₁, hgcd_ev r₂ hr₂, hpow_neg]
    rcases h2_pm with hp2 | hm2
    · right; exact ⟨hp2, by rw [hp2]; exact hneg1_ne1⟩
    · left; exact ⟨by rw [hm2]; ring, by rw [hm2]; exact hneg1_ne1⟩
  calc e = nonSq.card := hnonSq_card.symm
    _ = (nonSq.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ _ := Finset.card_le_card hφ_sub

-- === MODULE: M03_EmbedClaims.lean ===
/-! ### Rescued Claims from Section 4.3 (Lemma 4.6 and Lemma 4.7) -/

/-- Lemma 4.6 (lem:embedfe), preserving the printed `f(w₂)` typo in the biometric embedding
    definition (`∀ w₁ w₁' w₂, dis(w₁, w₁')₁ ≤ t₁ → dis(f(w₁), f(w₂))₂ ≤ t₂`).
    Instantiating `w₂ := w₁'` gives the distance preservation needed for correctness. -/
def claim_11 : Prop :=
  ∀ (M₁ M₂ P : Type) [Fintype M₁] [Fintype M₂] [Fintype P] [DecidableEq M₂]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂)
    (ℓ t₁ t₂ : ℕ) (m₁ m₂ ε : ℝ)
    (gen : M₂ → (Fin ℓ → Bool) × P → ℝ) (rep : M₂ → P → (Fin ℓ → Bool) → ℝ),
    IsBiometricEmbeddingPrinted ms₁ ms₂ f t₁ t₂ m₁ m₂ →
    IsFuzzyExtractor ms₂ ℓ gen rep m₂ t₂ ε →
    IsFuzzyExtractor ms₁ ℓ (fun w => gen (f w)) (fun w' => rep (f w')) m₁ t₁ ε

theorem prove_claim_11 : claim_11 := by
  intro M₁ M₂ P _ _ _ _ ms₁ ms₂ f ℓ t₁ t₂ m₁ m₂ ε gen rep hemb hfe
  classical
  refine ⟨⟨fun w rp => hfe.1.1 (f w) rp, fun w => hfe.1.2 (f w)⟩,
          ⟨fun w' p r => hfe.2.1.1 (f w') p r, fun w' p => hfe.2.1.2 (f w') p⟩,
          fun w w' r p hdis hpos => hfe.2.2.1 (f w) (f w') r p (hemb.1 w w' w' hdis) hpos, ?_⟩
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

/-- Lemma 4.7 (lem:embedff), preserving BOTH the printed `f(w₂)` typo in Definition 4.7 AND the
    printed recovery construction `rec'(w', (s, r))` that computes `rec(w', s)` (rather than
    `rec(f(w'), s)`) and then inverts (y, r)` via a left inverse of `w ↦ (f w, g w)`.
    For `rec(w', s)` to typecheck, we instantiate `M₁ = M₂ = M`.
    This literal printed statement is FALSE (refuted in `refute_claim_12`). -/
def claim_12 : Prop :=
  ∀ (M G S : Type) [Fintype M] [Fintype G] [Fintype S] [DecidableEq M] [DecidableEq G]
    (ms₁ ms₂ : IntMetric M) (f : M → M) (g : M → G)
    (t₁ t₂ : ℕ) (lam m₁ mTilde₂ : ℝ)
    (ss : M → S → ℝ) (rec : M → S → M → ℝ),
    IsBiometricEmbeddingWithRecPrinted ms₁ ms₂ f g t₁ t₂ lam →
    IsAvgSecureSketch ms₂ ss rec (m₁ - lam) mTilde₂ t₂ →
    ∃ invFn : M × G → M,
      (∀ w, invFn (f w, g w) = w) ∧
      IsAvgSecureSketch ms₁
        (fun w (sr : S × G) => if sr.2 = g w then ss (f w) sr.1 else 0)
        (fun w' (sr : S × G) w => ∑ y : M, rec w' sr.1 y * if invFn (y, sr.2) = w then 1 else 0)
        m₁ mTilde₂ t₁

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  let ms : IntMetric (Fin 4) :=
    { dis := fun x y => ((x.val : ℤ) - (y.val : ℤ)).natAbs
      dis_self_eq_zero := fun x y => by
        constructor
        · intro h0; ext; omega
        · rintro rfl; simp
      dis_symm := fun x y => by omega
      dis_triangle := fun x y z => by omega }
  let f : Fin 4 → Fin 4 := fun x => if x.val < 2 then 2 else 3
  let g : Fin 4 → Bool := fun x => x.val % 2 == 1
  let ss : Fin 4 → Fin 4 → ℝ := detKernel id
  let recFn : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun w' s w => detKernel (fun p : Fin 4 × Fin 4 => if ms.dis p.1 p.2 ≤ 1 then p.2 else 3) (w', s) w
  have hemb : IsBiometricEmbeddingWithRecPrinted ms ms f g 0 1 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro w₁ w₁' w₂ _
      dsimp only [ms, f]
      split_ifs <;> omega
    · simp [Fintype.card_bool]
    · intro w w' hf hg
      fin_cases w <;> fin_cases w' <;> simp [f, g] at hf hg ⊢
  have hss : IsAvgSecureSketch ms ss recFn (2 - 1) 0 1 := by
    refine ⟨isKernel_detKernel id, ?_, ?_, ?_⟩
    · refine ⟨fun w' s w => by dsimp only [recFn, detKernel]; split_ifs <;> norm_num,
              fun w' s => by dsimp only [recFn, detKernel]; simp⟩
    · intro w w' s hdis hpos
      have hs : s = w := by
        by_contra hne
        simp [ss, detKernel, hne] at hpos
      subst hs
      have hdis' : ms.dis w' s ≤ 1 := by rw [ms.dis_symm]; exact hdis
      simp [recFn, detKernel, hdis']
    · intro I _ pWI hp _
      have hpJ : IsProb (jointKernel pWI ss) := isProb_jointKernel hp (isKernel_detKernel id)
      have hle : avgPred (jointKernel pWI ss) ≤ 1 := by
        unfold avgPred
        calc ∑ si : Fin 4 × I, maxProb (fun w => jointKernel pWI ss (w, si))
            ≤ ∑ si : Fin 4 × I, ∑ w : Fin 4, jointKernel pWI ss (w, si) :=
                Finset.sum_le_sum (fun si _ => maxProb_le_sum (fun w => hpJ.1 (w, si)))
          _ = ∑ w : Fin 4, ∑ si : Fin 4 × I, jointKernel pWI ss (w, si) := Finset.sum_comm
          _ = 1 := by
                have htot := hpJ.2
                rw [Fintype.sum_prod_type] at htot
                exact htot
      exact (avgMinEntropy_ge_iff hpJ).mpr (by simpa using hle)
  obtain ⟨invFn, hinv, havg⟩ := h (Fin 4) Bool (Fin 4) ms ms f g 0 1 1 2 0 ss recFn hemb hss
  have hdis0 : ms.dis 0 0 ≤ 0 := by simp [ms]
  have hpos0 : (0 : ℝ) < if (false : Bool) = g 0 then ss (f 0) (2 : Fin 4) else 0 := by
    simp [f, g, ss, detKernel]
  have hrec1 := havg.2.2.1 0 0 (2, false) hdis0 hpos0
  have hinv3 : invFn (3, false) = 2 := by
    have := hinv 2
    simpa [f, g] using this
  have hval : (∑ y : Fin 4, recFn 0 (2 : Fin 4) y *
      if invFn (y, false) = (0 : Fin 4) then (1 : ℝ) else 0) = 0 := by
    have hrec0_eq : ∀ y : Fin 4, recFn 0 2 y = if y = 3 then 1 else 0 := by
      intro y
      have hnot : ¬ ms.dis 0 2 ≤ 1 := by decide
      simp [recFn, detKernel, hnot]
    simp_rw [hrec0_eq]
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · have hne : invFn (3, false) ≠ (0 : Fin 4) := by rw [hinv3]; decide
      simp [hne]
    · intro x _ hx; simp [hx]
    · simp
  linarith

-- === MODULE: M04_HammingClaims.lean ===
/-! ### Hamming Metric, Helpers, and Rescued Claims 13–14 (Theorems 5.1 & 5.2) -/

/-- Hamming metric on `Fin n → F`. -/
def hammingMetric (F : Type) [DecidableEq F] (n : ℕ) : IntMetric (Fin n → F) where
  dis := hammingDist
  dis_self_eq_zero := fun _ _ => hammingDist_eq_zero
  dis_symm := hammingDist_comm
  dis_triangle := hammingDist_triangle

lemma ecc_of_min_dist {M : Type} (ms : IntMetric M) (C : Finset M) (t : ℕ)
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ ms.dis c₁ c₂) :
    IsErrorCorrectingCode ms C t := by
  intro w c₁ c₂ hc₁ hc₂ h1 h2
  by_contra hne
  have hmin := hd c₁ hc₁ c₂ hc₂ hne
  have htri : ms.dis c₁ c₂ ≤ ms.dis c₁ w + ms.dis w c₂ := ms.dis_triangle c₁ w c₂
  rw [ms.dis_symm c₁ w] at htri
  omega

/-- Efficiency contract for code-offset secure sketch given costed encoding and decoding. -/
def HasEfficientCodeOffset {F α : Type} [AddCommGroup F] [DecidableEq F] {n t : ℕ}
    (enc : α → (Fin n → F)) (dec : (Fin n → F) → α)
    (costEnc costDec : ℕ) : Prop :=
  ∃ (ssAlg : (Fin n → F) → α → Costed (Fin n → F))
    (recAlg : (Fin n → F) → (Fin n → F) → Costed (Fin n → F)),
    (∀ w x, (ssAlg w x).val = w - enc x ∧ (ssAlg w x).steps ≤ costEnc + n) ∧
    (∀ w w' x, hammingDist w w' ≤ t →
      (recAlg w' (ssAlg w x).val).val = w ∧
      (recAlg w' (ssAlg w x).val).steps ≤ costDec + costEnc + 2 * n)

lemma build_efficient_code_offset {F α : Type} [AddCommGroup F] [DecidableEq F] {n t : ℕ}
    (enc : α → (Fin n → F)) (dec : (Fin n → F) → α) (costEnc costDec : ℕ)
    (hdec : ∀ x c', hammingDist (enc x) c' ≤ t → dec c' = x) :
    HasEfficientCodeOffset (t := t) enc dec costEnc costDec := by
  let ssAlg : (Fin n → F) → α → Costed (Fin n → F) := fun w x =>
    let ec : Costed (Fin n → F) := ⟨enc x, costEnc⟩
    costBind ec (fun c => costVecSub w c)
  let recAlg : (Fin n → F) → (Fin n → F) → Costed (Fin n → F) := fun w' s =>
    costBind (costVecSub w' s) (fun c' =>
      let dc : Costed α := ⟨dec c', costDec⟩
      costBind dc (fun x =>
        let ec : Costed (Fin n → F) := ⟨enc x, costEnc⟩
        costBind ec (fun c => costVecAdd c s)))
  refine ⟨ssAlg, recAlg, ?_, ?_⟩
  · intro w x
    refine ⟨rfl, by dsimp [ssAlg, costBind, costVecSub]; omega⟩
  · intro w w' x hdis
    have hdis' : hammingDist (enc x) (w' - (w - enc x)) ≤ t := by
      have : hammingDist (enc x) (w' - (w - enc x)) = hammingDist w w' := by
        unfold hammingDist
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply]
        constructor
        · intro hne heq; exact hne (by rw [heq]; abel)
        · intro hne heq; exact hne (by
            have := congrArg (fun z => z + (w i - enc x i)) heq
            simpa [sub_eq_add_neg, add_assoc] using this)
      rw [this]; exact hdis
    have hd : dec (w' - (w - enc x)) = x := hdec x _ hdis'
    refine ⟨?_, ?_⟩
    · dsimp only [recAlg, ssAlg, costBind, costVecSub, costVecAdd]
      change enc (dec (w' - (w - enc x))) + (w - enc x) = w
      rw [hd]; abel
    · dsimp only [recAlg, ssAlg, costBind, costVecSub, costVecAdd]; omega

/-- Theorem 5.1 (thm:hamming-ff): Average-case secure sketches for Hamming distance.
    - Part 1 (code-offset): restricts alphabet `F` to an additive cyclic group (`IsAddCyclic F`),
      proves the average-case (F^n, m, m - (n log|F| - log|C|), t)` secure sketch property, AND
      gives explicit step-bounded `SS`/`Rec` algorithms whenever encoding and decoding are given.
    - Part 2 (linear syndrome): for a `k`-dimensional linear code `C ⊆ F^n` over a finite field,
      constructs an explicit parity-check matrix `H : Matrix (Fin (n - k)) (Fin n) F`, deterministic
      (n - k)`-symbol sketch `ss(w) = H.mulVec w` running in exact `2*(n-k)*n` field ops, AND
      step-bounded `Rec` whenever a syndrome decoder is given. -/
def claim_13 : Prop :=
  (∀ (F : Type) [AddCommGroup F] [IsAddCyclic F] [Fintype F] [DecidableEq F]
    (n t : ℕ) (C : Finset (Fin n → F)) (m : ℝ),
    C.Nonempty →
    (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ hammingDist c₁ c₂) →
    (∃ (S : Type) (_ : Fintype S) (ss : (Fin n → F) → S → ℝ) (rec : (Fin n → F) → S → (Fin n → F) → ℝ),
      IsAvgSecureSketch (hammingMetric F n) ss rec
        m (m - ((n : ℝ) * log2 (Fintype.card F : ℝ) - log2 (C.card : ℝ))) t) ∧
    (∀ (α : Type) (enc : α → (Fin n → F)) (dec : (Fin n → F) → α) (costEnc costDec : ℕ),
      (∀ x c', hammingDist (enc x) c' ≤ t → dec c' = x) →
      HasEfficientCodeOffset (t := t) enc dec costEnc costDec)) ∧
  (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) (C : Submodule F (Fin n → F)) (m : ℝ),
    (∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c) →
    ∃ (H : Matrix (Fin (n - Module.finrank F C)) (Fin n) F)
      (rec : (Fin n → F) → (Fin (n - Module.finrank F C) → F) → (Fin n → F)),
      (∀ x, H.mulVec x = 0 ↔ x ∈ C) ∧
      IsAvgSecureSketch (hammingMetric F n) (detKernel H.mulVec) (fun w' s => detKernel (rec w') s)
        m (m - ((n - Module.finrank F C : ℕ) : ℝ) * log2 (Fintype.card F : ℝ)) t ∧
      (∀ w, (costMatVec H w).val = H.mulVec w ∧
            (costMatVec H w).steps = 2 * (n - Module.finrank F C) * n) ∧
      (∀ (synDec : (Fin (n - Module.finrank F C) → F) → (Fin n → F)) (costDec : ℕ),
        (∀ e : Fin n → F, hammingNorm e ≤ t → synDec (H.mulVec e) = e) →
        ∃ recAlg : (Fin n → F) → (Fin (n - Module.finrank F C) → F) → Costed (Fin n → F),
          ∀ w w', hammingDist w w' ≤ t →
            (recAlg w' (H.mulVec w)).val = w ∧
            (recAlg w' (H.mulVec w)).steps ≤
              2 * (n - Module.finrank F C) * n + (n - Module.finrank F C) + costDec + n))

theorem prove_claim_13 : claim_13 := by
  constructor
  · intro F _ _ _ _ n t C m hCne hd
    refine ⟨?_, fun α enc dec cE cD hdec => build_efficient_code_offset enc dec cE cD hdec⟩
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
    obtain ⟨ss, rec, hss, _⟩ := prove_helper_transitive (Fin n → F) (hammingMetric F n) C PiSet t 1 m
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
    let H : Matrix (Fin (n - k)) (Fin n) F := LinearMap.toMatrix' syn
    have hH_eq : H.mulVec = syn := by
      funext w
      ext i
      simp only [H, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply]
      have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : F) := by
        ext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
      conv_rhs => rw [hw, map_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl (fun j _ => by simp [map_smul, mul_comm])
    have hker : ∀ x : Fin n → F, H.mulVec x = 0 ↔ x ∈ C := by
      intro x
      rw [hH_eq]
      simp [syn, eQ.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    let recFn : (Fin n → F) → (Fin (n - k) → F) → (Fin n → F) := fun w' s =>
      if h : ∃ e : Fin n → F, hammingNorm e ≤ t ∧ H.mulVec e = H.mulVec w' - s then w' - Classical.choose h
      else w'
    have hcorr : ∀ w w', (hammingMetric F n).dis w w' ≤ t → recFn w' (H.mulVec w) = w := by
      intro w w' hdis
      have hnorm : hammingNorm (w' - w) ≤ t := by
        have : hammingNorm (w' - w) = hammingDist w w' := by
          rw [hammingDist_comm]; unfold hammingNorm hammingDist; congr 1; ext i; simp [sub_eq_zero]
        rw [this]; exact hdis
      have hsyn : H.mulVec (w' - w) = H.mulVec w' - H.mulVec w := Matrix.mulVec_sub H w' w
      have hex : ∃ e : Fin n → F, hammingNorm e ≤ t ∧ H.mulVec e = H.mulVec w' - H.mulVec w :=
        ⟨w' - w, hnorm, hsyn⟩
      have hch := Classical.choose_spec hex
      have heq : Classical.choose hex = w' - w := by
        by_contra hne
        have hmem : Classical.choose hex - (w' - w) ∈ C :=
          (hker _).mp (by rw [Matrix.mulVec_sub, hch.2, hsyn, sub_self])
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
      rw [dite_eq_left hex, heq]
      abel
    have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hScard : ((Finset.univ.filter (fun s : Fin (n - k) → F =>
        ∃ w : Fin n → F, 0 < detKernel H.mulVec w s)).card : ℝ) ≤
        (2 : ℝ) ^ (((n - k : ℕ) : ℝ) * log2 (Fintype.card F : ℝ)) := by
      rw [show ((n - k : ℕ) : ℝ) * log2 (Fintype.card F : ℝ) = log2 ((Fintype.card F : ℝ) ^ (n - k))
          from (log2_pow _).symm, two_rpow_log2 (pow_pos hFpos _)]
      have hle : (Finset.univ.filter (fun s : Fin (n - k) → F =>
          ∃ w : Fin n → F, 0 < detKernel H.mulVec w s)).card ≤ Fintype.card (Fin (n - k) → F) :=
        Finset.card_le_univ _
      rw [Fintype.card_pi_const] at hle
      exact_mod_cast hle
    have havg := prove_helper_ent_loss (Fin n → F) (Fin (n - k) → F) (hammingMetric F n)
      (detKernel H.mulVec) (fun w' s => detKernel (recFn w') s) t
      (((n - k : ℕ) : ℝ) * log2 (Fintype.card F : ℝ))
      (isKernel_detKernel H.mulVec)
      ⟨fun w' s w => by dsimp only [detKernel]; split_ifs <;> norm_num,
       fun w' s => by dsimp only [detKernel]; simp⟩
      (by
        intro w w' s hdis hpos
        have hs : s = H.mulVec w := by by_contra hne; simp [detKernel, hne] at hpos
        subst hs
        simp [detKernel, hcorr w w' hdis]) hScard m
    refine ⟨H, recFn, hker, havg, fun w => ⟨rfl, rfl⟩, ?_⟩
    intro synDec costDec hsd
    let recAlg : (Fin n → F) → (Fin (n - k) → F) → Costed (Fin n → F) := fun w' s =>
      costBind (costMatVec H w') (fun sw' =>
        costBind (costVecSub sw' s) (fun σ =>
          costBind ⟨synDec σ, costDec⟩ (fun e =>
            costVecSub w' e)))
    refine ⟨recAlg, fun w w' hdis => ?_⟩
    have hnorm : hammingNorm (w' - w) ≤ t := by
      have : hammingNorm (w' - w) = hammingDist w w' := by
        rw [hammingDist_comm]; unfold hammingNorm hammingDist; congr 1; ext i; simp [sub_eq_zero]
      rw [this]; exact hdis
    have hsyn : H.mulVec w' - H.mulVec w = H.mulVec (w' - w) := (Matrix.mulVec_sub H w' w).symm
    refine ⟨?_, ?_⟩
    · dsimp only [recAlg, costBind, costMatVec, costVecSub]
      change w' - synDec (H.mulVec w' - H.mulVec w) = w
      rw [hsyn, hsd _ hnorm]; abel
    · dsimp only [recAlg, costBind, costMatVec, costVecSub]; change _ ≤ _; dsimp only [k] at *; omega

/-- Theorem 5.2 (thm:fe-upper): Average-case fuzzy extractors for Hamming distance.
    - Restricts alphabet `F` to an additive cyclic group (`IsAddCyclic F`).
    - Keeps the printed equality `ℓ = m + log₂|C| - n log₂|F| - 2 log₂(1/ε) + 2` (for `|C| = |F|^k`,
      `log₂|C| = k f`).
    - Uses explicit matrix-vector universal hashing `univHashBits` (`2 * ℓ * nb` bit ops where
      `nb = ⌈log₂(|F|^n)⌉`), giving explicit step-bounded `Gen` and `Rep` whenever `C` has
      encoding and decoding algorithms. -/
def claim_14 : Prop :=
  ∀ (F : Type) [AddCommGroup F] [IsAddCyclic F] [Fintype F] [DecidableEq F]
    (n t ℓ : ℕ) (C : Finset (Fin n → F)) (m ε : ℝ),
    C.Nonempty →
    (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * t + 1 ≤ hammingDist c₁ c₂) →
    0 < ε →
    (ℓ : ℝ) = m + log2 (C.card : ℝ) - (n : ℝ) * log2 (Fintype.card F : ℝ) - 2 * log2 (1 / ε) + 2 →
    ∃ (P : Type) (_ : Fintype P)
      (gen : (Fin n → F) → (Fin ℓ → Bool) × P → ℝ)
      (rep : (Fin n → F) → P → (Fin ℓ → Bool) → ℝ),
      IsAvgFuzzyExtractor (hammingMetric F n) ℓ gen rep m t ε ∧
      (∀ (α : Type) (enc : α → (Fin n → F)) (dec : (Fin n → F) → α) (costEnc costDec : ℕ),
        (∀ x c', hammingDist (enc x) c' ≤ t → dec c' = x) →
        let nb := Nat.clog 2 (Fintype.card (Fin n → F))
        ∃ (emb : (Fin n → F) ↪ (Fin nb → Bool))
          (genAlg : (Fin n → F) → α → (Fin (ℓ * nb) → Bool) →
            Costed ((Fin ℓ → Bool) × ((Fin n → F) × (Fin (ℓ * nb) → Bool))))
          (repAlg : (Fin n → F) → ((Fin n → F) × (Fin (ℓ * nb) → Bool)) →
            Costed (Fin ℓ → Bool)),
          (∀ w x seed, (genAlg w x seed).val = (univHashBits nb ℓ seed (emb w), (w - enc x, seed)) ∧
            (genAlg w x seed).steps ≤ costEnc + n + 2 * ℓ * nb) ∧
          (∀ w w' x seed, hammingDist w w' ≤ t →
            (repAlg w' (genAlg w x seed).val.2).val = univHashBits nb ℓ seed (emb w) ∧
            (repAlg w' (genAlg w x seed).val.2).steps ≤ costDec + costEnc + 2 * n + 2 * ℓ * nb))

theorem prove_claim_14 : claim_14 := by
  intro F _ _ _ _ n t ℓ C m ε hCne hd hε hℓ
  obtain ⟨⟨S, _, ss, rec, hss⟩, heff⟩ := (prove_claim_13).1 F n t C m hCne hd
  let nb := Nat.clog 2 (Fintype.card (Fin n → F))
  have hcard : Fintype.card (Fin n → F) ≤ Fintype.card (Fin nb → Bool) := by
    rw [card_fin_bool]
    exact Nat.le_pow_clog (by norm_num) _
  let emb : (Fin n → F) ↪ (Fin nb → Bool) :=
    (Fintype.equivFin (Fin n → F)).toEmbedding.trans
      ((Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin (Fin nb → Bool)).symm.toEmbedding)
  let H : (Fin (ℓ * nb) → Bool) → (Fin n → F) → Fin ℓ → Bool := fun x w => univHashBits nb ℓ x (emb w)
  have hHbits := univHashBits_isUniversal nb ℓ
  have hH : IsUniversalHash H := ⟨hHbits.1, fun a b hab => hHbits.2 (emb a) (emb b) (emb.injective.ne hab)⟩
  have hℓ' : (ℓ : ℝ) ≤ (m - ((n : ℝ) * log2 (Fintype.card F : ℝ) - log2 (C.card : ℝ))) -
      2 * log2 (1 / ε) + 2 := by linarith
  refine ⟨S × (Fin (ℓ * nb) → Bool), inferInstance, _, _,
    avg_fe_from_universal (hammingMetric F n) ss rec H hss hH hε hℓ', ?_⟩
  intro α enc dec costEnc costDec hdec
  obtain ⟨ssAlg, recAlg, hssA, hrecA⟩ := heff α enc dec costEnc costDec hdec
  let genAlg : (Fin n → F) → α → (Fin (ℓ * nb) → Bool) →
      Costed ((Fin ℓ → Bool) × ((Fin n → F) × (Fin (ℓ * nb) → Bool))) := fun w x seed =>
    costBind (ssAlg w x) (fun s =>
      costBind (costUnivHashBits nb ℓ seed (emb w)) (fun key =>
        costPure (key, (s, seed))))
  let repAlg : (Fin n → F) → ((Fin n → F) × (Fin (ℓ * nb) → Bool)) → Costed (Fin ℓ → Bool) :=
    fun w' p =>
      costBind (recAlg w' p.1) (fun w =>
        costUnivHashBits nb ℓ p.2 (emb w))
  refine ⟨emb, genAlg, repAlg, ?_, ?_⟩
  · intro w x seed
    have hs := hssA w x
    refine ⟨by simp [genAlg, costBind, costPure, costUnivHashBits, hs.1, nb], ?_⟩
    dsimp only [genAlg, costBind, costPure, costUnivHashBits, nb] at hs ⊢
    omega
  · intro w w' x seed hdis
    have hr := hrecA w w' x hdis
    refine ⟨by simp [repAlg, genAlg, costBind, costPure, costUnivHashBits, hr.1, nb], ?_⟩
    dsimp only [repAlg, genAlg, costBind, costPure, costUnivHashBits, nb] at hr ⊢
    omega

-- === MODULE: M05a_JSClaim.lean ===
/-! ### Set Difference Metrics & Rescued Claim 15 (Theorem 6.1: Improved JS) -/

/-- Set difference metric on `Finset U`: symmetric difference cardinality. -/
def setDiffMetric (U : Type) [DecidableEq U] : IntMetric (Finset U) where
  dis := fun a b => (symmDiff a b).card
  dis_self_eq_zero := fun a b => by
    constructor
    · intro h
      have he : symmDiff a b = ∅ := Finset.card_eq_zero.mp h
      exact symmDiff_eq_bot.mp (by rwa [Finset.bot_eq_empty])
    · rintro rfl; simp
  dis_symm := fun a b => by rw [symmDiff_comm]
  dis_triangle := fun a b c => by
    have hsub : symmDiff a c ⊆ symmDiff a b ∪ symmDiff b c := by
      intro x hx
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      by_cases hb : x ∈ b
      · rcases hx with ⟨ha, hc⟩ | ⟨hc, ha⟩
        · exact Or.inr (Or.inl ⟨hb, hc⟩)
        · exact Or.inl (Or.inr ⟨hb, ha⟩)
      · rcases hx with ⟨ha, hc⟩ | ⟨hc, ha⟩
        · exact Or.inl (Or.inl ⟨ha, hb⟩)
        · exact Or.inr (Or.inr ⟨hc, hb⟩)
    calc (symmDiff a c).card
        ≤ (symmDiff a b ∪ symmDiff b c).card := Finset.card_le_card hsub
      _ ≤ (symmDiff a b).card + (symmDiff b c).card := Finset.card_union_le _ _

/-- Fixed-size set difference metric on subsets of `U` of cardinality `s`. -/
def fixedSetDiffMetric (U : Type) [DecidableEq U] (s : ℕ) :
    IntMetric {w : Finset U // w.card = s} where
  dis := fun a b => (symmDiff a.val b.val).card
  dis_self_eq_zero := fun a b => by
    constructor
    · intro h; apply Subtype.ext
      exact (setDiffMetric U).dis_self_eq_zero a.val b.val |>.mp h
    · rintro rfl; simp
  dis_symm := fun a b => (setDiffMetric U).dis_symm a.val b.val
  dis_triangle := fun a b c => (setDiffMetric U).dis_triangle a.val b.val c.val

lemma card_sdiff_le_half_symmDiff {U : Type} [DecidableEq U] {w w' : Finset U} {s t : ℕ}
    (hw : w.card = s) (hw' : w'.card = s) (hd : (symmDiff w w').card ≤ t) :
    (w' \ w).card ≤ t / 2 := by
  have ha := Finset.card_sdiff_add_card_inter w w'
  have hb := Finset.card_sdiff_add_card_inter w' w
  rw [Finset.inter_comm w' w] at hb
  have hdisj : Disjoint (w \ w') (w' \ w) := Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
  have hs : (symmDiff w w').card = (w \ w').card + (w' \ w).card := by
    rw [show symmDiff w w' = (w \ w') ∪ (w' \ w) from rfl, Finset.card_union_of_disjoint hdisj]
  omega

lemma card_inter_of_symmDiff_le {U : Type} [DecidableEq U] {w w' : Finset U} {s t : ℕ}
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

/-- Characteristic monic polynomial `∏_{x ∈ w} (X - C x)`. -/
noncomputable def jsCharPoly {F : Type} [Field F] [DecidableEq F] (w : Finset F) : Polynomial F :=
  ∏ x ∈ w, (Polynomial.X - Polynomial.C x)

/-- Improved JS sketch: the `t` coefficients of degrees `s - 1` down to `s - t`. -/
noncomputable def jsSketch {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (w : {w : Finset F // w.card = s}) : Fin t → F :=
  fun j => (jsCharPoly w.val).coeff (s - 1 - j.val)

/-- High-degree polynomial reconstructed from the Improved JS sketch. -/
noncomputable def jsPHigh {F : Type} [Field F] (s t : ℕ) (a : Fin t → F) : Polynomial F :=
  Polynomial.X ^ s + ∑ j : Fin t, Polynomial.C (a j) * Polynomial.X ^ (s - 1 - j.val)

lemma jsCharPoly_monic_deg {F : Type} [Field F] [DecidableEq F] (w : Finset F) :
    (jsCharPoly w).Monic ∧ (jsCharPoly w).natDegree = w.card := by
  unfold jsCharPoly
  constructor
  · exact Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
  · rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
    simp

lemma jsCharPoly_isSplitSquarefree {F : Type} [Field F] [DecidableEq F] (w : Finset F) :
    IsSplitSquarefree (jsCharPoly w) := by
  have ⟨hmon, hdeg⟩ := jsCharPoly_monic_deg w
  have hrt : (jsCharPoly w).roots = w.val := by
    unfold jsCharPoly
    induction w using Finset.cons_induction with
    | empty => simp
    | cons x s hnot ih =>
      rw [Finset.prod_cons]
      have hne : (∏ y ∈ s, (Polynomial.X - Polynomial.C y)) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)).ne_zero
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero x) hne),
          Polynomial.roots_X_sub_C, ih (jsCharPoly_monic_deg s).1 (jsCharPoly_monic_deg s).2]
      simp [Multiset.ndinsert_of_notMem hnot]
  refine ⟨hmon, ?_, ?_⟩
  · rw [hrt]; exact w.nodup
  · rw [hrt, hdeg]; rfl

lemma jsCharPoly_roots {F : Type} [Field F] [DecidableEq F] (w : Finset F) :
    (jsCharPoly w).roots.toFinset = w := by
  ext x
  have hne : jsCharPoly w ≠ 0 := (jsCharPoly_monic_deg w).1.ne_zero
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨x, hx, rfl⟩

lemma jsCharPoly_coeff_sub_pHigh {F : Type} [Field F] [DecidableEq F]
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
          poly_coeff_sum']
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
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl, poly_coeff_sum']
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
            poly_coeff_sum', Finset.sum_eq_single j₀]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos hji.symm, mul_one]
          dsimp only [jsSketch]; rw [hji]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
          · ring
          · intro he; apply hne; apply Fin.ext; dsimp only [j₀]; omega
        · simp
      rw [h2, sub_self]

lemma js_low_poly_unique {F : Type} [Field F] [DecidableEq F]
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
    by_contra hge; push Not at hge
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    exact hlc (by rw [← Polynomial.coeff_natDegree, Polynomial.coeff_sub, hq₁ _ hge, hq₂ _ hge, sub_self])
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

/-! ### Costed Improved JS Sketch & Welch-Berlekamp Polynomial Recovery (`O(s³)` field ops) -/

/-- Costed Improved JS sketch generation (`≤ s * (s + 1) + t` field ops). -/
noncomputable def jsSketchCosted {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (w : {w : Finset F // w.card = s}) : Costed (Fin t → F) :=
  let pr := polyProdLinearCost w.val.toList
  ⟨fun j => pr.val.coeff (s - 1 - j.val), pr.steps + t⟩

lemma jsSketchCosted_val {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (w : {w : Finset F // w.card = s}) :
    (jsSketchCosted s t w).val = jsSketch s t w := by
  ext j
  dsimp only [jsSketchCosted, jsSketch]
  have hpe : (polyProdLinearCost w.val.toList).val = jsCharPoly w.val := by
    rw [polyProdLinearCost_val]; unfold jsCharPoly
    exact Finset.prod_map_toList w.val (fun x => Polynomial.X - Polynomial.C x)
  rw [hpe]

lemma jsSketchCosted_steps_le {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (w : {w : Finset F // w.card = s}) :
    (jsSketchCosted s t w).steps ≤ s * (s + 1) + t := by
  dsimp only [jsSketchCosted]
  have h := polyProdLinearCost_steps_le w.val.toList
  rw [Finset.length_toList, w.property] at h
  omega

/-- Welch-Berlekamp matrix for `s` evaluation points `pt` and values `b`,
    with `n₁ = s - t + e` coeffs for `N` and `n₂ = e + 1` coeffs for `E` (`e = t / 2`). -/
def wbMatrix {F : Type} [Field F] (s t : ℕ) (pt b : Fin s → F) :
    Matrix (Fin s) (Fin ((s - t + t / 2) + (t / 2 + 1))) F :=
  fun i c =>
    if c.val < s - t + t / 2 then pt i ^ c.val
    else -b i * pt i ^ (c.val - (s - t + t / 2))

noncomputable def wbPolyN {F : Type} [Field F] {s t : ℕ}
    (v : Fin ((s - t + t / 2) + (t / 2 + 1)) → F) : Polynomial F :=
  ∑ j : Fin (s - t + t / 2), Polynomial.C (v ⟨j.val, by omega⟩) * Polynomial.X ^ j.val

noncomputable def wbPolyE {F : Type} [Field F] {s t : ℕ}
    (v : Fin ((s - t + t / 2) + (t / 2 + 1)) → F) : Polynomial F :=
  ∑ k : Fin (t / 2 + 1), Polynomial.C (v ⟨(s - t + t / 2) + k.val, by omega⟩) * Polynomial.X ^ k.val

lemma wbPolyN_coeff {F : Type} [Field F] {s t : ℕ}
    (v : Fin ((s - t + t / 2) + (t / 2 + 1)) → F) (j : ℕ) :
    (wbPolyN v).coeff j = if h : j < s - t + t / 2 then v ⟨j, by omega⟩ else 0 := by
  unfold wbPolyN
  rw [poly_coeff_sum']
  by_cases h : j < s - t + t / 2
  · rw [dif_pos h, Finset.sum_eq_single ⟨j, h⟩]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hne
      have hval : j ≠ k.val := fun he => hne (Fin.ext he.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hval : j ≠ k.val := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]

lemma wbPolyE_coeff {F : Type} [Field F] {s t : ℕ}
    (v : Fin ((s - t + t / 2) + (t / 2 + 1)) → F) (k : ℕ) :
    (wbPolyE v).coeff k = if h : k < t / 2 + 1 then v ⟨(s - t + t / 2) + k, by omega⟩ else 0 := by
  unfold wbPolyE
  rw [poly_coeff_sum']
  by_cases h : k < t / 2 + 1
  · rw [dif_pos h, Finset.sum_eq_single ⟨k, h⟩]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hne
      have hval : k ≠ j.val := fun he => hne (Fin.ext he.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hval : k ≠ j.val := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]

lemma wbMatrix_mulVec_eval {F : Type} [Field F] (s t : ℕ) (pt b : Fin s → F)
    (v : Fin ((s - t + t / 2) + (t / 2 + 1)) → F) (i : Fin s) :
    (wbMatrix s t pt b).mulVec v i = (wbPolyN v).eval (pt i) - b i * (wbPolyE v).eval (pt i) := by
  have hevN : (wbPolyN v).eval (pt i) =
      ∑ j : Fin (s - t + t / 2), v ⟨j.val, by omega⟩ * pt i ^ j.val := by
    change Polynomial.evalRingHom (pt i) (wbPolyN v) = _
    unfold wbPolyN
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  have hevE : (wbPolyE v).eval (pt i) =
      ∑ k : Fin (t / 2 + 1), v ⟨(s - t + t / 2) + k.val, by omega⟩ * pt i ^ k.val := by
    change Polynomial.evalRingHom (pt i) (wbPolyE v) = _
    unfold wbPolyE
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => by simp)
  rw [hevN, hevE]
  simp only [Matrix.mulVec, dotProduct, wbMatrix, Finset.mul_sum]
  rw [Fin.sum_univ_add (a := s - t + t / 2) (b := t / 2 + 1), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hidx : Fin.castAdd (t / 2 + 1) j = ⟨j.val, by omega⟩ := Fin.ext rfl
    simp [j.isLt, hidx]; ring
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    have hidx : Fin.natAdd (s - t + t / 2) k = ⟨(s - t + t / 2) + k.val, by omega⟩ := Fin.ext rfl
    simp [hidx]; ring

/-- Costed Welch-Berlekamp polynomial recovery: given `w'` of size `s` and sketch `a : Fin t → F`,
    recovers the exact polynomial `jsCharPoly w.val` in deterministic `O(s³)` field ops
    whenever `t ≤ s` and `|symmDiff w w'| ≤ t`. -/
noncomputable def jsRecoverPolyCosted {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (w' : {w : Finset F // w.card = s}) (a : Fin t → F) : Costed (Polynomial F) :=
  let pH := jsPHigh s t a
  let pt : Fin s → F := fun i => (w'.val.equivFin.symm (Fin.cast w'.property.symm i)).val
  let b : Fin s → F := fun i => -pH.eval (pt i)
  let evalSteps := s * (2 * (s + 1)) + t
  let M := wbMatrix s t pt b
  let ncols := (s - t + t / 2) + (t / 2 + 1)
  let buildSteps := s * ncols * 2
  let st := rrefCosted M 0
  let recoverSteps := 2 * (s + 1) ^ 2 + s + 3
  if hex : ∃ c : Fin ncols, st.pivRow c = none then
    let v := rrefKerVec st (Classical.choose hex)
    let N := wbPolyN v
    let E := wbPolyE v
    let q := (N * Polynomial.C E.leadingCoeff⁻¹) /ₘ polyMakeMonic E
    ⟨pH + q, evalSteps + buildSteps + st.steps + recoverSteps⟩
  else
    ⟨pH, evalSteps + buildSteps + st.steps + recoverSteps⟩

lemma jsRecoverPolyCosted_steps_le {F : Type} [Field F] [DecidableEq F] (s t : ℕ)
    (hts : t ≤ s) (w' : {w : Finset F // w.card = s}) (a : Fin t → F) :
    (jsRecoverPolyCosted s t w' a).steps ≤
      2 * s * (s + 1) + t + 2 * s * (s + 1) + (s + 1) * (3 * (s + 1) * (s + 2) + 1) +
      2 * (s + 1) ^ 2 + s + 3 := by
  unfold jsRecoverPolyCosted
  dsimp only
  have hncols : (s - t + t / 2) + (t / 2 + 1) ≤ s + 1 := by omega
  let M := wbMatrix s t (fun i => (w'.val.equivFin.symm (Fin.cast w'.property.symm i)).val)
    (fun i => -(jsPHigh s t a).eval (w'.val.equivFin.symm (Fin.cast w'.property.symm i)).val)
  have hst := rrefCosted_steps_le M (0 : Fin s → F)
  have hst' : (rrefCosted M (0 : Fin s → F)).steps ≤ (s + 1) * (3 * (s + 1) * (s + 2) + 1) := by
    calc _ ≤ ((s - t + t / 2) + (t / 2 + 1)) * (3 * (s + 1) * (((s - t + t / 2) + (t / 2 + 1)) + 1) + 1) := hst
      _ ≤ (s + 1) * (3 * (s + 1) * (s + 2) + 1) := Nat.mul_le_mul hncols (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hncols 1)) 1)
  have hbuild : s * ((s - t + t / 2) + (t / 2 + 1)) * 2 ≤ 2 * s * (s + 1) := by nlinarith
  split_ifs <;> dsimp only
  · change _ ≤ _; linarith [hst', hbuild]
  · change _ ≤ _; linarith [hst', hbuild]

lemma jsRecoverPolyCosted_val {F : Type} [Field F] [DecidableEq F] {s t : ℕ}
    (hts : t ≤ s) (w w' : {w : Finset F // w.card = s})
    (hdis : (fixedSetDiffMetric F s).dis w w' ≤ t) :
    (jsRecoverPolyCosted s t w' (jsSketch s t w)).val = jsCharPoly w.val := by
  set pH := jsPHigh s t (jsSketch s t w)
  set q₀ := jsCharPoly w.val - pH
  set pt : Fin s → F := fun i => (w'.val.equivFin.symm (Fin.cast w'.property.symm i)).val
  set b : Fin s → F := fun i => -pH.eval (pt i)
  set ncols := (s - t + t / 2) + (t / 2 + 1)
  set M := wbMatrix s t pt b
  set st := rrefCosted M 0
  have hinv := rrefCosted_inv M 0
  have hpt_inj : Function.Injective pt := by
    intro i₁ i₂ h
    exact Fin.cast_injective _ ((w'.val.equivFin.symm).injective (Subtype.ext h))
  have hq₀_hi : ∀ i, s - t ≤ i → q₀.coeff i = 0 :=
    fun i hi => jsCharPoly_coeff_sub_pHigh hts w i hi
  have hq₀_deg_lt : q₀ = 0 ∨ q₀.natDegree < s - t := by
    by_cases hz : q₀ = 0
    · exact Or.inl hz
    · right
      by_contra hge; push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hz (hq₀_hi _ hge)
  -- Construct true error-locator E₀ and numerator N₀ = q₀ * E₀.
  set E₀ := jsCharPoly (w'.val \ w.val)
  set N₀ := q₀ * E₀
  have hE₀_mon : E₀.Monic := (jsCharPoly_monic_deg _).1
  have hE₀_deg : E₀.natDegree ≤ t / 2 := by
    rw [(jsCharPoly_monic_deg _).2]
    exact card_sdiff_le_half_symmDiff w.property w'.property hdis
  have hN₀_hi : ∀ j, s - t + t / 2 ≤ j → N₀.coeff j = 0 := by
    intro j hj
    rcases hq₀_deg_lt with hz | hlt
    · simp [N₀, hz]
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc N₀.natDegree ≤ q₀.natDegree + E₀.natDegree := Polynomial.natDegree_mul_le
        _ < j := by omega
  let v₀ : Fin ncols → F := fun c =>
    if c.val < s - t + t / 2 then N₀.coeff c.val else E₀.coeff (c.val - (s - t + t / 2))
  have hv₀_N : wbPolyN v₀ = N₀ := by
    ext j; rw [wbPolyN_coeff]
    by_cases h : j < s - t + t / 2
    · simp [h, v₀]
    · rw [dif_neg h, hN₀_hi j (by omega)]
  have hv₀_E : wbPolyE v₀ = E₀ := by
    ext k; rw [wbPolyE_coeff]
    by_cases h : k < t / 2 + 1
    · simp [h, v₀]
    · rw [dif_neg h]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hv₀_ne : v₀ ≠ 0 := by
    intro hz
    have hE0 : E₀ = 0 := by rw [← hv₀_E, hz]; simp [wbPolyE]
    exact hE₀_mon.ne_zero hE0
  have hv₀_ker : M.mulVec v₀ = 0 := by
    ext i
    rw [wbMatrix_mulVec_eval, hv₀_N, hv₀_E]
    simp only [N₀, Polynomial.eval_mul, Pi.zero_apply]
    by_cases hm : pt i ∈ w.val
    · have hqev : q₀.eval (pt i) = b i := by
        have hch : (jsCharPoly w.val).eval (pt i) = 0 := by
          simp [jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hm]
        simp [q₀, b, hch]
      rw [hqev]; ring
    · have hEev : E₀.eval (pt i) = 0 := by
        have hmem : pt i ∈ w'.val \ w.val := Finset.mem_sdiff.mpr ⟨(w'.val.equivFin.symm (Fin.cast w'.property.symm i)).property, hm⟩
        simp [E₀, jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hmem]
      rw [hEev]; ring
  -- Hence st must have a free column.
  have hex : ∃ c : Fin ncols, st.pivRow c = none := by
    by_contra hall; push Not at hall
    have hspan := rref_ker_span hinv hv₀_ker
    have hempty : Finset.univ.filter (fun c : Fin ncols => st.pivRow c = none) = ∅ := by
      ext c; simp [hall c]
    rw [hempty, Finset.sum_empty] at hspan
    exact hv₀_ne hspan
  unfold jsRecoverPolyCosted
  dsimp only
  rw [dite_eq_left hex]
  set v := rrefKerVec st (Classical.choose hex)
  have hv_ne : v ≠ 0 := rrefKerVec_ne_zero st _
  have hv_ker : M.mulVec v = 0 := rrefKerVec_mem_ker hinv (Classical.choose_spec hex)
  set N := wbPolyN v
  set E := wbPolyE v
  have hN_deg_lt : N = 0 ∨ N.natDegree < s - t + t / 2 := by
    by_cases hz : N = 0
    · exact Or.inl hz
    · right; by_contra hge; push Not at hge
      have hcf := wbPolyN_coeff v N.natDegree
      rw [dite_eq_right (by omega : ¬ N.natDegree < s - t + t / 2)] at hcf
      exact Polynomial.leadingCoeff_ne_zero.mpr hz (by rw [← Polynomial.coeff_natDegree]; exact hcf)
  have hE_deg_le : E.natDegree ≤ t / 2 := by
    by_cases hz : E = 0
    · simp [hz]
    · by_contra hgt; push Not at hgt
      have hcf := wbPolyE_coeff v E.natDegree
      rw [dite_eq_right (by omega : ¬ E.natDegree < t / 2 + 1)] at hcf
      exact Polynomial.leadingCoeff_ne_zero.mpr hz (by rw [← Polynomial.coeff_natDegree]; exact hcf)
  have hE_ne : E ≠ 0 := by
    intro hE0
    have hN0 : N = 0 := by
      by_contra hNne
      have hsub_rt : Finset.univ.image pt ⊆ N.roots.toFinset := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hev := congrFun hv_ker i
        rw [wbMatrix_mulVec_eval] at hev
        change N.eval (pt i) - b i * E.eval (pt i) = 0 at hev
        rw [hE0] at hev
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hNne, Polynomial.IsRoot.def]
        simpa using hev
      have hcard_lt : N.natDegree < s := by
        rcases hN_deg_lt with hz | hlt
        · exact absurd hz hNne
        · omega
      have hle : s ≤ N.natDegree :=
        calc s = (Finset.univ.image pt).card := by rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
          _ ≤ N.roots.toFinset.card := Finset.card_le_card hsub_rt
          _ ≤ N.roots.card := Multiset.toFinset_card_le _
          _ ≤ N.natDegree := Polynomial.card_roots' N
      omega
    apply hv_ne; ext c
    by_cases hc : c.val < s - t + t / 2
    · have := congrArg (fun p : Polynomial F => p.coeff c.val) hN0
      simpa [N, wbPolyN_coeff, hc] using this
    · have := congrArg (fun p : Polynomial F => p.coeff (c.val - (s - t + t / 2))) hE0
      have hk : c.val - (s - t + t / 2) < t / 2 + 1 := by
        have hc_lt : c.val < (s - t + t / 2) + (t / 2 + 1) := c.isLt
        omega
      have hidx : (⟨(s - t + t / 2) + (c.val - (s - t + t / 2)), by
          have hc_lt : c.val < (s - t + t / 2) + (t / 2 + 1) := c.isLt; omega⟩ : Fin ncols) = c := by
        ext; change (s - t + t / 2) + (c.val - (s - t + t / 2)) = c.val; omega
      simpa [E, wbPolyE_coeff, hk, hidx] using this
  -- Cross-multiply identity: N * E₀ = N₀ * E = q₀ * E₀ * E, hence N = q₀ * E!
  have hcross : N * E₀ = N₀ * E := by
    by_contra hne_p
    set P := N * E₀ - N₀ * E
    have hPne : P ≠ 0 := sub_ne_zero.mpr hne_p
    have hs_pos : 0 < s := by
      have : s = 0 → False := fun hs0 => by
        have ht0 : t = 0 := by omega
        subst hs0; subst ht0
        have hq0' : q₀ = 0 := by rcases hq₀_deg_lt with hz | hlt <;> [exact hz; omega]
        have hN0' : N = 0 := by rcases hN_deg_lt with hz | hlt <;> [exact hz; omega]
        exact hne_p (by simp [N₀, hq0', hN0'])
      by_contra h0; exact this (by omega)
    have hPdeg : P.natDegree < s := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · rcases hN_deg_lt with hz | hlt
        · simp [hz]; exact hs_pos
        · calc (N * E₀).natDegree ≤ N.natDegree + E₀.natDegree := Polynomial.natDegree_mul_le
            _ < s := by omega
      · rcases hq₀_deg_lt with hz | hlt
        · simp [N₀, hz]; exact hs_pos
        · have hN₀deg : N₀.natDegree < s - t + t / 2 :=
            lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          calc (N₀ * E).natDegree ≤ N₀.natDegree + E.natDegree := Polynomial.natDegree_mul_le
            _ < s := by omega
    have hP_rt : Finset.univ.image pt ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      have hev : N.eval (pt i) = b i * E.eval (pt i) := sub_eq_zero.mp (by
        have := congrFun hv_ker i
        rw [wbMatrix_mulVec_eval] at this
        exact this)
      simp only [P, N₀, Polynomial.eval_sub, Polynomial.eval_mul, hev]
      by_cases hm : pt i ∈ w.val
      · have hqev : q₀.eval (pt i) = b i := by
          have hch : (jsCharPoly w.val).eval (pt i) = 0 := by
            simp [jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hm]
          simp [q₀, b, hch]
        rw [hqev]; ring
      · have hEev : E₀.eval (pt i) = 0 := by
          have hmem : pt i ∈ w'.val \ w.val := Finset.mem_sdiff.mpr ⟨(w'.val.equivFin.symm (Fin.cast w'.property.symm i)).property, hm⟩
          simp [E₀, jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hmem]
        rw [hEev]; ring
    have hle : s ≤ P.natDegree :=
      calc s = (Finset.univ.image pt).card := by rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hP_rt
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hNE : N = q₀ * E := by
    have : (N - q₀ * E) * E₀ = 0 := by
      have : N * E₀ - q₀ * E₀ * E = 0 := sub_eq_zero.mpr hcross
      linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hE₀_mon.ne_zero)
  have hquot : (N * Polynomial.C E.leadingCoeff⁻¹) /ₘ polyMakeMonic E = q₀ := by
    have hEm : (polyMakeMonic E).Monic := polyMakeMonic_monic hE_ne
    have heq_mul : N * Polynomial.C E.leadingCoeff⁻¹ = polyMakeMonic E * q₀ := by
      simp only [polyMakeMonic, hE_ne, ↓reduceIte, hNE]; ring
    rw [heq_mul]
    have hmod0 : (polyMakeMonic E * q₀) %ₘ polyMakeMonic E = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hEm).mpr ⟨q₀, rfl⟩
    have hadd := Polynomial.modByMonic_add_div (polyMakeMonic E * q₀) (polyMakeMonic E)
    rw [hmod0, zero_add] at hadd
    exact mul_left_cancel₀ hEm.ne_zero hadd
  dsimp only
  rw [hquot]
  simp [q₀, pH]

/-- Theorem 6.1 (lem:js-nice): Analysis of Improved Juels-Sudan secure sketch.
    - Proves `IsAvgSecureSketch` with entropy loss and storage `t * log₂ |F|`.
    - Provides deterministic `jsSketchCosted` computing `jsSketch` in `≤ s*(s+1)+t` field ops.
    - Provides deterministic zero-oracle Welch-Berlekamp polynomial recovery `jsRecoverPolyCosted`
      computing `jsCharPoly w` in `O(s³)` field ops.
    - Provides concrete root-finding: deterministic `berlekampGF2` in characteristic `2`, AND
      concrete Cantor-Zassenhaus single-trial `czOddTrial` (`O(s² log |F|)` field ops, splitting
      any two distinct roots with probability `≥ (|F| - 1)/(2|F|)`) in odd characteristic. -/
def claim_15 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (s t : ℕ) (m : ℝ),
    t ≤ s →
    (∃ (rec : {w : Finset F // w.card = s} → (Fin t → F) → {w : Finset F // w.card = s}),
      IsAvgSecureSketch (fixedSetDiffMetric F s)
        (detKernel (jsSketch s t))
        (fun w' a => detKernel (rec w') a)
        m (m - (t : ℝ) * log2 (Fintype.card F : ℝ)) t) ∧
    (∀ w : {w : Finset F // w.card = s},
      (jsSketchCosted s t w).val = jsSketch s t w ∧
      (jsSketchCosted s t w).steps ≤ s * (s + 1) + t) ∧
    (∀ w w' : {w : Finset F // w.card = s},
      (fixedSetDiffMetric F s).dis w w' ≤ t →
      (jsRecoverPolyCosted s t w' (jsSketch s t w)).val = jsCharPoly w.val ∧
      (jsRecoverPolyCosted s t w' (jsSketch s t w)).steps ≤
        2 * s * (s + 1) + t + 2 * s * (s + 1) + (s + 1) * (3 * (s + 1) * (s + 2) + 1) +
        2 * (s + 1) ^ 2 + s + 3) ∧
    (Fintype.card F % 2 = 1 → 0 < s →
      ∀ (w : {w : Finset F // w.card = s}) (r₁ r₂ : F),
        r₁ ∈ w.val → r₂ ∈ w.val → r₁ ≠ r₂ →
        (Fintype.card F - 1) / 2 ≤
          (Finset.univ.filter (fun a : F =>
            ((czOddTrial (jsCharPoly w.val) a).val.eval r₁ = 0 ∧
              (czOddTrial (jsCharPoly w.val) a).val.eval r₂ ≠ 0) ∨
            ((czOddTrial (jsCharPoly w.val) a).val.eval r₂ = 0 ∧
              (czOddTrial (jsCharPoly w.val) a).val.eval r₁ ≠ 0))).card)

theorem prove_claim_15 : claim_15 := by
  intro F _ _ _ s t m hts
  refine ⟨?_, fun w => ⟨jsSketchCosted_val s t w, jsSketchCosted_steps_le s t w⟩,
          fun w w' hdis => ⟨jsRecoverPolyCosted_val hts w w' hdis,
                            jsRecoverPolyCosted_steps_le s t hts w' _⟩, ?_⟩
  · let recFn : {w : Finset F // w.card = s} → (Fin t → F) → {w : Finset F // w.card = s} :=
      fun w' a =>
        if h : ((jsRecoverPolyCosted s t w' a).val.roots.toFinset).card = s then
          ⟨(jsRecoverPolyCosted s t w' a).val.roots.toFinset, h⟩
        else w'
    have hcorr : ∀ w w' : {w : Finset F // w.card = s},
        (fixedSetDiffMetric F s).dis w w' ≤ t → recFn w' (jsSketch s t w) = w := by
      intro w w' hdis
      have hpoly := jsRecoverPolyCosted_val hts w w' hdis
      have hcard : ((jsRecoverPolyCosted s t w' (jsSketch s t w)).val.roots.toFinset).card = s := by
        rw [hpoly, jsCharPoly_roots, w.property]
      apply Subtype.ext
      dsimp only [recFn]
      rw [dif_pos hcard]
      simp [hpoly, jsCharPoly_roots]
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
    exact ⟨recFn, prove_helper_ent_loss {w : Finset F // w.card = s} (Fin t → F)
      (fixedSetDiffMetric F s) (detKernel (jsSketch s t)) (fun w' a => detKernel (recFn w') a) t
      ((t : ℝ) * log2 (Fintype.card F : ℝ))
      (isKernel_detKernel _)
      ⟨fun _ _ _ => by dsimp only [detKernel]; split_ifs <;> norm_num,
       fun _ _ => by dsimp only [detKernel]; simp⟩
      (by
        intro w w' a hdis hpos
        have ha : a = jsSketch s t w := by by_contra hne; simp [detKernel, hne] at hpos
        subst ha
        simp [detKernel, hcorr w w' hdis]) hScard m⟩
  · intro hodd hs w r₁ r₂ hr₁ hr₂ hne
    have hmon := (jsCharPoly_monic_deg w.val).1
    have hdeg : 0 < (jsCharPoly w.val).natDegree := by
      rw [(jsCharPoly_monic_deg w.val).2, w.property]; exact hs
    have hev₁ : (jsCharPoly w.val).eval r₁ = 0 := by
      simp [jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hr₁]
    have hev₂ : (jsCharPoly w.val).eval r₂ = 0 := by
      simp [jsCharPoly, Polynomial.eval_prod, Finset.prod_eq_zero hr₂]
    exact czOddTrial_split_card hodd hmon hdeg hev₁ hev₂ hne

-- === MODULE: M05b_PinSketchClaim.lean ===
/-! ### Rescued Claim 16 (Theorem 6.3: PinSketch with Deterministic PGZ + Berlekamp GF(2^m)) -/

/-- PinSketch syndrome: odd power sums (s₁, s₃, ..., s_{2t-1})` in `GF(2^m)`. -/
def pinSketch (F : Type) [Field F] (t : ℕ) (w : Finset {x : F // x ≠ 0}) : Fin t → F :=
  fun j => ∑ x ∈ w, x.val ^ (2 * j.val + 1)

lemma char2_sum_symmDiff {F : Type} [Field F] [DecidableEq F] [CharP F 2]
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

lemma pinSketch_unique {F : Type} [Field F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {t : ℕ}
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
    apply equiv.injective; apply Subtype.ext; apply Subtype.ext; exact h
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
  exact ha_nz ⟨0, hr_pos⟩ (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmv) ⟨0, hr_pos⟩)

/-! ### Costed PinSketch SS + Deterministic PGZ + Berlekamp GF(2^m) Recovery -/

/-- Costed PinSketch syndrome computation (`≤ |w| * t * (2 * ⌈log₂(2t)⌉ + 1)` field ops). -/
def pinSketchSSCosted (F : Type) [Field F] (t : ℕ) (w : Finset {x : F // x ≠ 0}) :
    Costed (Fin t → F) :=
  ⟨pinSketch F t w, w.card * t * (2 * Nat.clog 2 (2 * t) + 1)⟩

/-- Expand odd syndromes `σ₁, σ₃, ..., σ_{2t-1}` to all syndromes `σ₁, ..., σ_{2t}`
    in `GF(2^m)` by Frobenius squaring `σ_{2k} = σ_k^2`. -/
def expandSyndromes {F : Type} [Field F] (t : ℕ) (odd : Fin t → F) : ℕ → F
  | 0 => 0
  | k + 1 =>
    let n := k + 1
    if h : n % 2 = 1 then
      if hj : n / 2 < t then odd ⟨n / 2, hj⟩ else 0
    else
      (expandSyndromes t odd (n / 2)) ^ 2
termination_by k => k
decreasing_by omega

lemma expandSyndromes_eq_powSum {F : Type} [Field F] [DecidableEq F] [CharP F 2]
    {t : ℕ} (d : Finset {x : F // x ≠ 0})
    (odd : Fin t → F) (hodd : ∀ j : Fin t, odd j = ∑ x ∈ d, x.val ^ (2 * j.val + 1)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 * t → expandSyndromes t odd k = ∑ x ∈ d, x.val ^ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro h1 h2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold expandSyndromes
    by_cases ho : (m + 1) % 2 = 1
    · rw [dite_eq_left ho, dite_eq_left (by omega : (m + 1) / 2 < t), hodd]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1; change 2 * ((m + 1) / 2) + 1 = m + 1; omega
    · rw [dif_neg ho, ih ((m + 1) / 2) (by omega) (by omega) (by omega)]
      have hms := map_sum (frobenius F 2) (fun x : {x : F // x ≠ 0} => x.val ^ ((m + 1) / 2)) d
      simp only [frobenius_def] at hms
      rw [hms]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← pow_mul]; congr 1; omega

/-- PGZ Hankel matrix `M_{i,j} = σ_{i + j + 1}` and RHS `b_i = -σ_{i + e + 1}` of size `e × e`. -/
def pgzMat {F : Type} [Field F] (σ : ℕ → F) (e : ℕ) : Matrix (Fin e) (Fin e) F :=
  fun i j => σ (i.val + j.val + 1)

def pgzRhs {F : Type} [Field F] (σ : ℕ → F) (e : ℕ) : Fin e → F :=
  fun i => -σ (i.val + e + 1)

/-- Exact PGZ theorem: if `σ k = ∑_{x ∈ d} x^k` for `1 ≤ k ≤ 2t` with `d ⊆ F*`, `|d| = e ≤ t`, then:
    (1) `pgzMat σ e` is invertible (unique solution = coefficients of `∏_{x ∈ d} (X - C x)`).
    (2) For every `e' > e` with `e' ≤ t`, `pgzMat σ e'` is singular. -/
lemma pgzMat_eq_ker_zero {F : Type} [Field F] [DecidableEq F]
    {d : Finset {x : F // x ≠ 0}} {t : ℕ} (σ : ℕ → F)
    (hσ : ∀ k, 1 ≤ k → k ≤ 2 * t → σ k = ∑ x ∈ d, x.val ^ k) (hdt : d.card ≤ t) :
    ∀ x : Fin d.card → F, (pgzMat σ d.card).mulVec x = 0 → x = 0 := by
  intro x hx
  set e := d.card
  let equiv := d.equivFin.symm
  let a : Fin e → F := fun r => (equiv r).val.val
  have ha_inj : Function.Injective a := fun r₁ r₂ h =>
    equiv.injective (Subtype.ext (Subtype.ext h))
  have ha_nz : ∀ r : Fin e, a r ≠ 0 := fun r => (equiv r).val.property
  let V : Matrix (Fin e) (Fin e) F := Matrix.vandermonde a
  let D : Matrix (Fin e) (Fin e) F := Matrix.diagonal a
  have hfac : pgzMat σ e = V.transpose * D * V := by
    ext i j
    simp only [pgzMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, V, D,
      Matrix.vandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hσ (i.val + j.val + 1) (by omega) (by omega)]
    calc ∑ x ∈ d, x.val ^ (i.val + j.val + 1)
        = ∑ u : d, u.val.val ^ (i.val + j.val + 1) :=
            (Finset.sum_coe_sort d (fun u => u.val ^ (i.val + j.val + 1))).symm
      _ = ∑ r : Fin e, (equiv r).val.val ^ (i.val + j.val + 1) :=
            (Fintype.sum_equiv equiv (fun r => (equiv r).val.val ^ (i.val + j.val + 1))
              (fun u : d => u.val.val ^ (i.val + j.val + 1)) (fun _ => rfl)).symm
      _ = ∑ r : Fin e, a r ^ i.val * a r * a r ^ j.val :=
            Finset.sum_congr rfl (fun r _ => by
              dsimp only [a]
              rw [mul_comm (a r ^ i.val) (a r), mul_assoc, ← pow_add, ← pow_succ'])
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Finset.prod_ne_zero_iff.mpr (fun j hj => by
        rw [Finset.mem_Ioi] at hj
        exact sub_ne_zero.mpr (ha_inj.ne (ne_of_gt hj))))
  have hDdet : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => ha_nz r)
  have hdet : (pgzMat σ e).det ≠ 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hVdet hDdet) hVdet
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hx

lemma pgzMat_singular_gt {F : Type} [Field F] [DecidableEq F]
    {d : Finset {x : F // x ≠ 0}} {t e' : ℕ} (σ : ℕ → F)
    (hσ : ∀ k, 1 ≤ k → k ≤ 2 * t → σ k = ∑ x ∈ d, x.val ^ k)
    (hgt : d.card < e') (he't : e' ≤ t) :
    ¬ ∀ x : Fin e' → F, (pgzMat σ e').mulVec x = 0 → x = 0 := by
  intro hall
  let p := jsCharPoly (d.image Subtype.val)
  have ⟨hmon, hdeg⟩ := jsCharPoly_monic_deg (d.image Subtype.val)
  have himg_card : (d.image Subtype.val).card = d.card :=
    Finset.card_image_of_injective d Subtype.val_injective
  rw [himg_card] at hdeg
  let x : Fin e' → F := fun j => p.coeff j.val
  have hx_ne : x ≠ 0 := by
    intro hz
    have hlc := congrFun hz ⟨d.card, hgt⟩
    have : p.coeff d.card = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    simp [x, this] at hlc
  have hx_ker : (pgzMat σ e').mulVec x = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, pgzMat, x, Pi.zero_apply]
    have hsum : ∑ j : Fin e', σ (i.val + j.val + 1) * p.coeff j.val =
        ∑ u ∈ d, u.val ^ (i.val + 1) * p.eval u.val := by
      have h1 : ∑ j : Fin e', σ (i.val + j.val + 1) * p.coeff j.val =
          ∑ j : Fin e', ∑ u ∈ d, u.val ^ (i.val + j.val + 1) * p.coeff j.val :=
        Finset.sum_congr rfl (fun j _ => by
          rw [hσ (i.val + j.val + 1) (by omega) (by omega), Finset.sum_mul])
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hev : p.eval u.val = ∑ j : Fin e', p.coeff j.val * u.val ^ j.val := by
        rw [Polynomial.eval_eq_sum_range' (by
          have hp_deg : p.natDegree = d.card := hdeg; omega : p.natDegree < e')]
        exact (Fin.sum_univ_eq_sum_range (fun j => p.coeff j * u.val ^ j) e').symm
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : u.val ^ (i.val + j.val + 1) = u.val ^ (i.val + 1) * u.val ^ j.val := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [hsum]
    refine Finset.sum_eq_zero (fun u hu => ?_)
    have hmem : u.val ∈ d.image Subtype.val := Finset.mem_image_of_mem Subtype.val hu
    have hpev : p.eval u.val = 0 := by
      dsimp only [p, jsCharPoly]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hpev, mul_zero]
  exact hx_ne (hall x hx_ker)

lemma pgzMat_sol_eq_charPoly {F : Type} [Field F] [DecidableEq F]
    {d : Finset {x : F // x ≠ 0}} {t : ℕ} (σ : ℕ → F)
    (hσ : ∀ k, 1 ≤ k → k ≤ 2 * t → σ k = ∑ x ∈ d, x.val ^ k) (hdt : d.card ≤ t) :
    (pgzMat σ d.card).mulVec (fun j => (jsCharPoly (d.image Subtype.val)).coeff j.val) =
      pgzRhs σ d.card := by
  let p := jsCharPoly (d.image Subtype.val)
  have ⟨hmon, hdeg⟩ := jsCharPoly_monic_deg (d.image Subtype.val)
  rw [Finset.card_image_of_injective d Subtype.val_injective] at hdeg
  ext i
  simp only [Matrix.mulVec, dotProduct, pgzMat, pgzRhs]
  have hzero : (∑ j : Fin d.card, σ (i.val + j.val + 1) * p.coeff j.val) + σ (i.val + d.card + 1) = 0 := by
    have h1 : (∑ j : Fin d.card, σ (i.val + j.val + 1) * p.coeff j.val) + σ (i.val + d.card + 1) =
        ∑ u ∈ d, u.val ^ (i.val + 1) * p.eval u.val := by
      have ha : ∑ j : Fin d.card, σ (i.val + j.val + 1) * p.coeff j.val =
          ∑ u ∈ d, ∑ j : Fin d.card, u.val ^ (i.val + j.val + 1) * p.coeff j.val := by
        calc _ = ∑ j : Fin d.card, ∑ u ∈ d, u.val ^ (i.val + j.val + 1) * p.coeff j.val :=
              Finset.sum_congr rfl (fun j _ => by
                rw [hσ (i.val + j.val + 1) (by omega) (by omega), Finset.sum_mul])
          _ = _ := Finset.sum_comm
      rw [ha, hσ (i.val + d.card + 1) (by omega) (by omega), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hev : p.eval u.val = (∑ j : Fin d.card, p.coeff j.val * u.val ^ j.val) + u.val ^ d.card := by
        rw [Polynomial.eval_eq_sum_range' (by
              have hp_deg : p.natDegree = d.card := hdeg; omega : p.natDegree < d.card + 1),
            Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j * u.val ^ j) d.card]
        have hlc : p.coeff d.card = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
        rw [hlc, one_mul]
      rw [hev, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        have : u.val ^ (i.val + j.val + 1) = u.val ^ (i.val + 1) * u.val ^ j.val := by
          rw [← pow_add]; congr 1; omega
        rw [this]; ring
      · rw [← pow_add]; congr 1; omega
    rw [h1]
    refine Finset.sum_eq_zero (fun u hu => ?_)
    have hmem : u.val ∈ d.image Subtype.val := Finset.mem_image_of_mem Subtype.val hu
    have hpev : p.eval u.val = 0 := by
      dsimp only [p, jsCharPoly]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hpev, mul_zero]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Build monic degree-`e` polynomial `X^e + ∑_{j<e} c_j X^j`. -/
noncomputable def monicFromCoeffs {F : Type} [Field F] {e : ℕ} (c : Fin e → F) : Polynomial F :=
  Polynomial.X ^ e + ∑ j : Fin e, Polynomial.C (c j) * Polynomial.X ^ j.val

/-- Deterministic PGZ search over `e = t, t-1, ..., 1, 0`: returns the unique monic
    error-locator polynomial `∏_{x ∈ d} (X - C x)` in `O(t⁴)` field ops! -/
noncomputable def pgzFindPolyAux {F : Type} [Field F] [DecidableEq F]
    (σ : ℕ → F) : ℕ → Costed (Polynomial F)
  | 0 => ⟨1, 0⟩
  | e + 1 =>
    let st := rrefCosted (pgzMat σ (e + 1)) (pgzRhs σ (e + 1))
    if st.pivCount = e + 1 then
      ⟨monicFromCoeffs (rrefReadSol st), st.steps + (e + 1)⟩
    else
      let r := pgzFindPolyAux σ e
      ⟨r.val, st.steps + r.steps⟩

lemma pgzFindPolyAux_steps_le {F : Type} [Field F] [DecidableEq F] (σ : ℕ → F) :
    ∀ e : ℕ, (pgzFindPolyAux σ e).steps ≤ e * (e * (3 * (e + 1) * (e + 1) + 1) + e)
  | 0 => by simp [pgzFindPolyAux]
  | e + 1 => by
    unfold pgzFindPolyAux
    dsimp only
    have hst := rrefCosted_steps_le (pgzMat σ (e + 1)) (pgzRhs σ (e + 1))
    have hih := pgzFindPolyAux_steps_le σ e
    split_ifs <;> dsimp only <;> nlinarith

lemma pgzFindPolyAux_val {F : Type} [Field F] [DecidableEq F]
    {d : Finset {x : F // x ≠ 0}} {t : ℕ} (σ : ℕ → F)
    (hσ : ∀ k, 1 ≤ k → k ≤ 2 * t → σ k = ∑ x ∈ d, x.val ^ k) (hdt : d.card ≤ t) :
    ∀ e : ℕ, d.card ≤ e → e ≤ t →
      (pgzFindPolyAux σ e).val = jsCharPoly (d.image Subtype.val)
  | 0, hde, _ => by
    have hd0 : d.card = 0 := by omega
    have hem : d = ∅ := Finset.card_eq_zero.mp hd0
    subst hem; simp [pgzFindPolyAux, jsCharPoly]
  | e + 1, hde, het => by
    unfold pgzFindPolyAux
    dsimp only
    set st := rrefCosted (pgzMat σ (e + 1)) (pgzRhs σ (e + 1))
    have hinv := rrefCosted_inv (pgzMat σ (e + 1)) (pgzRhs σ (e + 1))
    by_cases heq : d.card = e + 1
    · have hp : st.pivCount = e + 1 :=
        (rref_square_pivCount_eq_iff hinv).mpr (by
          intro x hx
          have hker_gen : ∀ (n : ℕ), d.card = n → ∀ (y : Fin n → F), (pgzMat σ n).mulVec y = 0 → y = 0 := by
            rintro _ rfl y hy; exact pgzMat_eq_ker_zero σ hσ hdt y hy
          exact hker_gen (e + 1) heq x hx)
      rw [ite_eq_left hp]
      have hsol := rrefReadSol_spec hinv (fun i hi => by
        rw [show (rrefCosted (pgzMat σ (e + 1)) (pgzRhs σ (e + 1))).pivCount = e + 1 from hp] at hi
        exact absurd hi (not_le_of_gt i.isLt))
      have htrue_gen : ∀ (n : ℕ), d.card = n →
          (pgzMat σ n).mulVec (fun j => (jsCharPoly (d.image Subtype.val)).coeff j.val) = pgzRhs σ n := by
        rintro _ rfl; exact pgzMat_sol_eq_charPoly σ hσ hdt
      have htrue := htrue_gen (e + 1) heq
      have hdiff_ker : (pgzMat σ (e + 1)).mulVec
          (rrefReadSol st - fun j => (jsCharPoly (d.image Subtype.val)).coeff j.val) = 0 := by
        rw [Matrix.mulVec_sub, hsol, htrue, sub_self]
      have hsol_eq : rrefReadSol st = fun j => (jsCharPoly (d.image Subtype.val)).coeff j.val :=
        sub_eq_zero.mp ((rref_square_pivCount_eq_iff hinv).mp hp _ hdiff_ker)
      rw [hsol_eq]
      let p := jsCharPoly (d.image Subtype.val)
      have ⟨hmon, hdeg⟩ := jsCharPoly_monic_deg (d.image Subtype.val)
      rw [Finset.card_image_of_injective d Subtype.val_injective, heq] at hdeg
      ext k
      unfold monicFromCoeffs
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, poly_coeff_sum']
      by_cases hlt : k < e + 1
      · rw [ite_eq_right (by omega), zero_add, Finset.sum_eq_single ⟨k, hlt⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hne; have : k ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
        · simp
      · have hs0 : ∑ j : Fin (e + 1), (Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val).coeff k = 0 :=
          Finset.sum_eq_zero (fun j _ => by
            have hne : k ≠ j.val := by omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne])
        rw [hs0, add_zero]
        by_cases hke : k = e + 1
        · rw [ite_eq_left hke, hke, ← hdeg]; exact hmon.leadingCoeff.symm
        · rw [ite_eq_right hke]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · have hlt : d.card < e + 1 := by omega
      have hnp : st.pivCount ≠ e + 1 := fun hp =>
        pgzMat_singular_gt σ hσ hlt het ((rref_square_pivCount_eq_iff hinv).mp hp)
      rw [if_neg hnp]
      exact pgzFindPolyAux_val σ hσ hdt e (by omega) (by omega)

/-- Complete deterministic PinSketch recovery algorithm over `GF(2^m)`:
    syndrome diff + Frobenius expansion + PGZ linear system + Berlekamp `GF(2^m)` root-finding! -/
noncomputable def pinSketchRecCosted {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (t : ℕ)
    (w' : Finset {x : F // x ≠ 0}) (s : Fin t → F) : Costed (Finset {x : F // x ≠ 0}) :=
  let sw' := pinSketchSSCosted F t w'
  let odd := fun j : Fin t => sw'.val j - s j
  let σ := expandSyndromes t odd
  let poly := pgzFindPolyAux σ t
  let roots := berlekampGF2 eF poly.val
  let d := Finset.univ.filter (fun x : {x : F // x ≠ 0} => x.val ∈ roots.val)
  ⟨symmDiff w' d, sw'.steps + t + 2 * t + poly.steps + roots.steps + w'.card + t⟩

/-- Total deterministic polynomial-in-(t, m)` upper bound on `pinSketchRecCosted`
    (plus the linear `|w'|` cost of reading `w'`). -/
def pinSketchRecBudget (t m w'Card : ℕ) : ℕ :=
  w'Card * t * (2 * Nat.clog 2 (2 * t) + 1) + 3 * t +
  t * (t * (3 * (t + 1) * (t + 1) + 1) + t) +
  (2 * t) * berlekampNodeCost t m + w'Card + t

lemma pinSketchRecCosted_correct_and_cost {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F] {m : ℕ}
    (eF : F ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {t : ℕ}
    (w w' : Finset {x : F // x ≠ 0}) (hdis : (setDiffMetric {x : F // x ≠ 0}).dis w w' ≤ t) :
    (pinSketchRecCosted eF t w' (pinSketch F t w)).val = w ∧
    (pinSketchRecCosted eF t w' (pinSketch F t w)).steps ≤
      pinSketchRecBudget t m w'.card := by
  set d := symmDiff w w'
  set odd : Fin t → F := fun j => pinSketch F t w' j - pinSketch F t w j
  have hodd : ∀ j : Fin t, odd j = ∑ x ∈ d, x.val ^ (2 * j.val + 1) :=
    fun j => char2_sum_symmDiff w w' (fun x => x.val ^ (2 * j.val + 1))
  set σ := expandSyndromes t odd
  have hσ : ∀ k, 1 ≤ k → k ≤ 2 * t → σ k = ∑ x ∈ d, x.val ^ k :=
    expandSyndromes_eq_powSum d odd hodd
  have hpoly : (pgzFindPolyAux σ t).val = jsCharPoly (d.image Subtype.val) :=
    pgzFindPolyAux_val σ hσ hdis t hdis (le_refl t)
  have hssf : IsSplitSquarefree (jsCharPoly (d.image Subtype.val)) :=
    jsCharPoly_isSplitSquarefree _
  have hroots : (berlekampGF2 eF (pgzFindPolyAux σ t).val).val = d.image Subtype.val := by
    rw [hpoly, berlekampGF2_roots eF hssf, jsCharPoly_roots]
  have hd_eq : Finset.univ.filter (fun x : {x : F // x ≠ 0} =>
      x.val ∈ (berlekampGF2 eF (pgzFindPolyAux σ t).val).val) = d := by
    rw [hroots]; ext x; simp [Finset.mem_image, Subtype.val_injective.eq_iff]
  constructor
  · dsimp only [pinSketchRecCosted, pinSketchSSCosted]
    have hmem : ∀ x : {x : F // x ≠ 0},
        x ∈ symmDiff w' (Finset.univ.filter (fun x : {x : F // x ≠ 0} =>
          x.val ∈ (berlekampGF2 eF (pgzFindPolyAux σ t).val).val)) ↔ x ∈ w := by
      intro x
      have hx : x ∈ Finset.univ.filter (fun x : {x : F // x ≠ 0} =>
          x.val ∈ (berlekampGF2 eF (pgzFindPolyAux σ t).val).val) ↔ x ∈ d := by
        rw [hd_eq]
      simp only [Finset.mem_symmDiff, hx, d]; tauto
    ext x; exact hmem x
  · dsimp only [pinSketchRecCosted, pinSketchSSCosted]
    have hp_step := pgzFindPolyAux_steps_le σ t
    have hdeg_le : (pgzFindPolyAux σ t).val.natDegree ≤ t := by
      rw [hpoly, (jsCharPoly_monic_deg _).2, Finset.card_image_of_injective d Subtype.val_injective]
      exact hdis
    have hr_step : (berlekampGF2 eF (pgzFindPolyAux σ t).val).steps ≤
        (2 * t) * berlekampNodeCost t m := by
      unfold berlekampGF2
      by_cases hd0 : (pgzFindPolyAux σ t).val.natDegree = 0
      · rw [hd0]; simp [berlekampGF2Aux]
      · have hb := berlekampGF2Aux_steps_le eF (pgzFindPolyAux σ t).val.natDegree
          (pgzFindPolyAux σ t).val (by rw [hpoly]; exact hssf) (by omega) (le_refl _)
        have hnc := berlekampNodeCost_mono (m := m) hdeg_le
        calc _ ≤ (2 * (pgzFindPolyAux σ t).val.natDegree - 1) *
                berlekampNodeCost (pgzFindPolyAux σ t).val.natDegree m := hb
          _ ≤ (2 * t) * berlekampNodeCost t m :=
              Nat.mul_le_mul (by omega) hnc
    unfold pinSketchRecBudget
    change w'.card * t * (2 * Nat.clog 2 (2 * t) + 1) + t + 2 * t +
      (pgzFindPolyAux σ t).steps + (berlekampGF2 eF (pgzFindPolyAux σ t).val).steps + w'.card + t ≤ _
    omega

/-- Theorem 6.3 (thm:bch): PinSketch average-case secure sketch for set difference.
    - Proves `IsAvgSecureSketch` with entropy loss and storage `t * log₂(n + 1)`.
    - Provides deterministic `pinSketchSSCosted` running in `≤ |w| * t * (2 * ⌈log₂(2t)⌉ + 1)`
      `GF(2^m)` ops (`poly(|w|, t, log n)`).
    - Provides **100% deterministic, zero-oracle** `pinSketchRecCosted` (Frobenius expansion +
      PGZ via `rrefCosted` + deterministic `berlekampGF2`) recovering `w` in explicit
      `pinSketchRecBudget t mBits |w'|` `GF(2^m)` ops (`poly(|w'|, t, log n)`). -/
def claim_16 : Prop :=
  ∀ (mBits t : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Module (ZMod 2) F],
    Fintype.card F = 2 ^ mBits →
    ∀ (eF : F ≃ₗ[ZMod 2] (Fin mBits → ZMod 2)) (m : ℝ),
      (∃ (rec : Finset {x : F // x ≠ 0} → (Fin t → F) → Finset {x : F // x ≠ 0}),
        IsAvgSecureSketch (setDiffMetric {x : F // x ≠ 0})
          (detKernel (pinSketch F t))
          (fun w' s => detKernel (rec w') s)
          m (m - (t : ℝ) * log2 (Fintype.card F : ℝ)) t) ∧
      (∀ w : Finset {x : F // x ≠ 0},
        (pinSketchSSCosted F t w).val = pinSketch F t w ∧
        (pinSketchSSCosted F t w).steps ≤ w.card * t * (2 * Nat.clog 2 (2 * t) + 1)) ∧
      (∀ w w' : Finset {x : F // x ≠ 0},
        (setDiffMetric {x : F // x ≠ 0}).dis w w' ≤ t →
        (pinSketchRecCosted eF t w' (pinSketch F t w)).val = w ∧
        (pinSketchRecCosted eF t w' (pinSketch F t w)).steps ≤
          pinSketchRecBudget t mBits w'.card)

theorem prove_claim_16 : claim_16 := by
  intro mBits t F _ _ _ _ _ hcard eF m
  let recFn : Finset {x : F // x ≠ 0} → (Fin t → F) → Finset {x : F // x ≠ 0} :=
    fun w' s => (pinSketchRecCosted eF t w' s).val
  have hcorr : ∀ w w' : Finset {x : F // x ≠ 0},
      (setDiffMetric {x : F // x ≠ 0}).dis w w' ≤ t → recFn w' (pinSketch F t w) = w :=
    fun w w' hdis => (pinSketchRecCosted_correct_and_cost eF w w' hdis).1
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
  refine ⟨⟨recFn, prove_helper_ent_loss (Finset {x : F // x ≠ 0}) (Fin t → F)
      (setDiffMetric {x : F // x ≠ 0}) (detKernel (pinSketch F t))
      (fun w' s => detKernel (recFn w') s) t ((t : ℝ) * log2 (Fintype.card F : ℝ))
      (isKernel_detKernel _)
      ⟨fun _ _ _ => by dsimp only [detKernel]; split_ifs <;> norm_num,
       fun _ _ => by dsimp only [detKernel]; simp⟩
      (by
        intro w w' s hdis hpos
        have hs : s = pinSketch F t w := by by_contra hne; simp [detKernel, hne] at hpos
        subst hs
        simp [detKernel, hcorr w w' hdis]) hScard m⟩,
    fun w => ⟨rfl, le_refl _⟩,
    fun w w' hdis => pinSketchRecCosted_correct_and_cost eF w w' hdis⟩

-- === MODULE: M06a_EditMetric.lean ===
/-- Internal (intended) biometric embedding with recovery info (used ONLY as a helper for `edit_avg_ss`,
    NOT for `claim_12` which faithfully preserves the printed typo). -/
def IsBiometricEmbeddingWithRecInt {M₁ M₂ G : Type} [Fintype G]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂) (g : M₁ → G)
    (t₁ t₂ : ℕ) (lam : ℝ) : Prop :=
  (∀ w w', ms₁.dis w w' ≤ t₁ → ms₂.dis (f w) (f w') ≤ t₂) ∧
  (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ lam ∧
  (∀ w w', f w = f w' → g w = g w' → w = w')

def helper_embedff_intended : Prop :=
  ∀ (M₁ M₂ G S : Type) [Fintype M₁] [Fintype M₂] [Fintype G] [Fintype S] [DecidableEq G]
    (ms₁ : IntMetric M₁) (ms₂ : IntMetric M₂) (f : M₁ → M₂) (g : M₁ → G)
    (t₁ t₂ : ℕ) (lam m₁ mTilde₂ : ℝ)
    (ss : M₂ → S → ℝ) (rec : M₂ → S → M₂ → ℝ),
    IsBiometricEmbeddingWithRecInt ms₁ ms₂ f g t₁ t₂ lam →
    IsAvgSecureSketch ms₂ ss rec (m₁ - lam) mTilde₂ t₂ →
    ∃ (ss' : M₁ → S × G → ℝ) (rec' : M₁ → S × G → M₁ → ℝ),
      IsAvgSecureSketch ms₁ ss' rec' m₁ mTilde₂ t₁ ∧
      (∀ w s r, ss' w (s, r) = if r = g w then ss (f w) s else 0)

theorem prove_helper_embedff_intended : helper_embedff_intended := by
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

/-- Single character insertion or deletion step. -/
inductive EditStep {α : Type} : List α → List α → Prop
  | ins (l r : List α) (a : α) : EditStep (l ++ r) (l ++ a :: r)
  | del (l r : List α) (a : α) : EditStep (l ++ a :: r) (l ++ r)

/-- Reachability in exactly k insertion/deletion steps. -/
inductive EditIn {α : Type} : ℕ → List α → List α → Prop
  | zero (w : List α) : EditIn 0 w w
  | step {k : ℕ} {u v w : List α} : EditStep u v → EditIn k v w → EditIn (k + 1) u w

lemma editStep_symm {α : Type} {u v : List α} (h : EditStep u v) : EditStep v u := by
  cases h with
  | ins l r a => exact EditStep.del l r a
  | del l r a => exact EditStep.ins l r a

lemma editIn_trans {α : Type} {j k : ℕ} {u v w : List α}
    (h1 : EditIn j u v) (h2 : EditIn k v w) : EditIn (j + k) u w := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact EditIn.step hs (ih h2)

lemma editIn_symm {α : Type} {k : ℕ} {u v : List α} (h : EditIn k u v) : EditIn k v u := by
  induction h with
  | zero w => exact EditIn.zero w
  | step hs _ ih =>
    have := editIn_trans ih (EditIn.step (editStep_symm hs) (EditIn.zero _))
    simpa [Nat.add_comm] using this

lemma editIn_exists {α : Type} (u v : List α) : ∃ k, EditIn k u v := by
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

lemma editDist_mem {α : Type} (u v : List α) : EditIn (editDist u v) u v :=
  Nat.sInf_mem (s := {k | EditIn k u v}) (editIn_exists u v)

lemma editDist_le_of_editIn {α : Type} {k : ℕ} {u v : List α} (h : EditIn k u v) :
    editDist u v ≤ k :=
  Nat.sInf_le h

lemma editIn_zero_eq {α : Type} {u v : List α} (h : EditIn 0 u v) : u = v := by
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

-- === MODULE: M06b_Shingles.lean ===
/-- The c-shingling set of all contiguous length-c substrings of w. -/
def shingles {F : Type} [DecidableEq F] (c : ℕ) (w : List F) : Finset (Fin c → F) :=
  if h : c ≤ w.length then
    (Finset.univ : Finset (Fin (w.length - c + 1))).image (fun i j => w[i.val + j.val]'(by omega))
  else ∅

lemma shingles_card_le {F : Type} [DecidableEq F] (c : ℕ) (w : List F) :
    (shingles c w).card ≤ w.length - c + 1 := by
  unfold shingles
  split_ifs with h
  · exact le_trans Finset.card_image_le (by simp)
  · simp

lemma shingles_ins_symmDiff_le {F : Type} [DecidableEq F] (c : ℕ) (hc : 0 < c)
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

lemma shingles_editDist_le {F : Type} [DecidableEq F] (c : ℕ) (hc : 0 < c)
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

lemma shingles_recovery_exists {F : Type} [Fintype F] [DecidableEq F]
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

lemma nat_ceil_div_eq (n c : ℕ) (hc : 0 < c) :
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
def helper_lem_edit : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (n c t₁ : ℕ) (m₁ : ℝ),
    0 < c → c ≤ n →
    let loss := (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ)
    (∃ (G : Type) (_ : Fintype G) (g : (Fin n → F) → G),
      IsBiometricEmbeddingWithRecInt (editMetric F n) (setDiffMetric (Fin c → F))
        (fun w => shingles c (List.ofFn w)) g t₁ ((2 * c - 1) * t₁) loss) ∧
    IsAvgBiometricEmbedding (editMetric F n) (setDiffMetric (Fin c → F))
      (fun w => shingles c (List.ofFn w)) t₁ ((2 * c - 1) * t₁) m₁ (m₁ - loss)

theorem prove_helper_lem_edit : helper_lem_edit := by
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

lemma nat_clog_eq_ceil_log2 {N : ℕ} (hN : 1 ≤ N) :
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

-- === MODULE: M06c_EditClaims.lean ===
/-! ### Costed Shingling + Rescued Claims 18–19 (Theorems 7.4 & 7.5: Edit Distance) -/

/-- Costed `c`-shingling of a length-`n` string (`≤ (n - c + 1) * c + (n - c + 1)² * c` ops). -/
def shinglesCosted {F : Type} [DecidableEq F] (n c : ℕ) (w : Fin n → F) :
    Costed (Finset (Fin c → F)) :=
  ⟨shingles c (List.ofFn w), (n - c + 1) * c + (n - c + 1) * (n - c + 1) * c⟩

lemma shinglesCosted_card_le {F : Type} [DecidableEq F] {n c : ℕ} (hc : 0 < c) (hcn : c ≤ n) (w : Fin n → F) :
    (shinglesCosted n c w).val.card ≤ n := by
  have h := shingles_card_le c (List.ofFn w)
  rw [List.length_ofFn] at h
  dsimp only [shinglesCosted]
  omega

lemma shinglesCosted_steps_le {F : Type} [DecidableEq F] (n c : ℕ) (w : Fin n → F) :
    (shinglesCosted n c w).steps ≤ (n + 1) * c + (n + 1) * (n + 1) * c := by
  dsimp only [shinglesCosted]
  gcongr <;> omega

/-- Polynomial-time step budget for PinSketch-based edit distance secure sketch (Theorem 7.5). -/
def editSSBudget (n c : ℕ) : ℕ :=
  (n + 1) * c + (n + 1) * (n + 1) * c +
  n * ((2 * c - 1) * 1) + (n + 1) * c

def editSketchSSBudget (n c t k : ℕ) : ℕ :=
  (n + 1) * c + (n + 1) * (n + 1) * c +
  n * ((2 * c - 1) * t) * (2 * Nat.clog 2 (2 * ((2 * c - 1) * t)) + 1) +
  (n + 1) * (n + 1) * c + (n + 1)

def editSketchRecBudget (n c t k : ℕ) : ℕ :=
  (n + 1) * c + (n + 1) * (n + 1) * c +
  pinSketchRecBudget ((2 * c - 1) * t) k n +
  (n + 1) * (n + 1) * c + (n + 1)

/-- Concrete `ZMod 2`-basis equivalence `GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2)`. -/
noncomputable def galoisField2Equiv (k : ℕ) (hk : 0 < k) :
    GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 k) = k := by
    have hcard : Nat.card (GaloisField 2 k) = 2 ^ k := GaloisField.card 2 k (ne_of_gt hk)
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 k)
    rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card 2, hcard] at hpow
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm
  LinearEquiv.ofFinrankEq (GaloisField 2 k) (Fin k → ZMod 2)
    (hfin.trans (by rw [Module.finrank_pi, Fintype.card_fin]))

/-- Helper: average-case secure sketch for edit distance WITH explicit deterministic
    `poly(n, t, log |F|)` `SS` and `Rec` algorithms (reusing `pinSketchSSCosted` + `pinSketchRecCosted`). -/
lemma edit_avg_ss {F : Type} [Fintype F] [DecidableEq F]
    (n c t : ℕ) (m : ℝ) (hc : 0 < c) (hcn : c ≤ n) :
    let t₂ := (2 * c - 1) * t
    let k := Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ))
    let loss := (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) +
      (t₂ : ℝ) * (k : ℝ)
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (ss : (Fin n → F) → S → ℝ) (rec : (Fin n → F) → S → (Fin n → F) → ℝ)
      (ssAlg : (Fin n → F) → Costed S) (recAlg : (Fin n → F) → S → Costed (Fin n → F)),
      IsAvgSecureSketch (editMetric F n) ss rec m (m - loss) t ∧
      (∀ w, ss w = detKernel (fun u => (ssAlg u).val) w ∧
            (ssAlg w).steps ≤ editSketchSSBudget n c t k) ∧
      (∀ w w', (editMetric F n).dis w w' ≤ t →
        (recAlg w' (ssAlg w).val).val = w ∧
        (recAlg w' (ssAlg w).val).steps ≤ editSketchRecBudget n c t k) := by
  by_cases hFne : Nonempty F
  swap
  · have hno : ∀ w : Fin n → F, False := fun w => hFne ⟨w ⟨0, by omega⟩⟩
    exact ⟨Unit, inferInstance, inferInstance, fun w => (hno w).elim, fun w' => (hno w').elim,
      fun w => (hno w).elim, fun w' => (hno w').elim,
      ⟨⟨fun w => (hno w).elim, fun w => (hno w).elim⟩,
       ⟨fun w' => (hno w').elim, fun w' => (hno w').elim⟩,
       fun w => (hno w).elim,
       fun I _ pWI hp _ => by
         exfalso
         have h0 : ∑ x : (Fin n → F) × I, pWI x = 0 := Finset.sum_eq_zero (fun x _ => (hno x.1).elim)
         linarith [hp.2]⟩,
      fun w => (hno w).elim, fun w => (hno w).elim⟩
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
  let eGF : GF ≃ₗ[ZMod 2] (Fin k → ZMod 2) := galoisField2Equiv k hk_pos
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
  obtain ⟨⟨recPin, hpin⟩, hpinSS, hpinRec⟩ := prove_claim_16 k t₂ GF hGF_card eGF (m - lam₁)
  obtain ⟨⟨G, _, g, hemb⟩, _⟩ := prove_helper_lem_edit F n c t m hc hcn
  classical
  have hemb' : IsBiometricEmbeddingWithRecInt (editMetric F n) (setDiffMetric {x : GF // x ≠ 0})
      (fun w => mapSet (shingles c (List.ofFn w))) g t t₂ lam₁ := by
    refine ⟨fun w w' hd => ?_, hemb.2.1, fun w w' hf hg => hemb.2.2 w w' (hmap_inj hf) hg⟩
    rw [hmap_dis]
    exact hemb.1 w w' hd
  let wdef : Fin n → F := fun _ => Classical.arbitrary F
  let invFn : Finset {x : GF // x ≠ 0} × G → (Fin n → F) := fun yr =>
    if h : ∃ w₀ : Fin n → F, mapSet (shingles c (List.ofFn w₀)) = yr.1 ∧ g w₀ = yr.2
    then Classical.choose h else wdef
  let ssAlg : (Fin n → F) → Costed ((Fin t₂ → GF) × G) := fun w =>
    costBind (shinglesCosted n c w) (fun sh =>
      costBind (pinSketchSSCosted GF t₂ (mapSet sh)) (fun syn =>
        ⟨(syn, g w), (n + 1) * (n + 1) * c + (n + 1)⟩))
  let recAlg : (Fin n → F) → ((Fin t₂ → GF) × G) → Costed (Fin n → F) := fun w' sr =>
    costBind (shinglesCosted n c w') (fun sh' =>
      costBind (pinSketchRecCosted eGF t₂ (mapSet sh') sr.1) (fun v =>
        ⟨invFn (v, sr.2), (n + 1) * (n + 1) * c + (n + 1)⟩))
  let ssDet : (Fin n → F) → (Fin t₂ → GF) × G := fun w => (ssAlg w).val
  let recDet : (Fin n → F) → ((Fin t₂ → GF) × G) → (Fin n → F) := fun w' sr => (recAlg w' sr).val
  have hss_val : ∀ w, ssDet w = (pinSketch GF t₂ (mapSet (shingles c (List.ofFn w))), g w) :=
    fun _ => rfl
  have hss_eq_intended : ∀ w sr,
      detKernel ssDet w sr = if sr.2 = g w then detKernel (pinSketch GF t₂) (mapSet (shingles c (List.ofFn w))) sr.1 else 0 := by
    intro w sr
    rw [detKernel, hss_val]
    by_cases h1 : sr.1 = pinSketch GF t₂ (mapSet (shingles c (List.ofFn w))) <;>
    by_cases h2 : sr.2 = g w <;> simp [detKernel, h1, h2, Prod.ext_iff]
  have hrec_correct : ∀ w w', (editMetric F n).dis w w' ≤ t →
      recDet w' (ssDet w) = w := by
    intro w w' hdis
    have hd2 : (setDiffMetric {x : GF // x ≠ 0}).dis
        (mapSet (shingles c (List.ofFn w))) (mapSet (shingles c (List.ofFn w'))) ≤ t₂ :=
      hemb'.1 w w' hdis
    have hpr := (hpinRec _ _ hd2).1
    dsimp only [recDet, recAlg, ssDet, ssAlg, costBind, shinglesCosted, pinSketchSSCosted]
    rw [hpr]
    have hex : ∃ w₀ : Fin n → F, mapSet (shingles c (List.ofFn w₀)) = mapSet (shingles c (List.ofFn w)) ∧
        g w₀ = g w := ⟨w, rfl, rfl⟩
    dsimp only [invFn]; rw [dif_pos hex]
    have hch := Classical.choose_spec hex
    exact hemb'.2.2 _ w hch.1 hch.2
  have hss_avg : IsAvgSecureSketch (editMetric F n) (detKernel ssDet)
      (fun w' sr => detKernel (recDet w') sr) m (m - lam₁ - lam₂) t := by
    obtain ⟨ss', _, hss', hss'_eq⟩ := prove_helper_embedff_intended (Fin n → F)
      (Finset {x : GF // x ≠ 0}) G (Fin t₂ → GF)
      (editMetric F n) (setDiffMetric {x : GF // x ≠ 0})
      (fun w => mapSet (shingles c (List.ofFn w))) g t t₂ lam₁ m (m - lam₁ - lam₂)
      (detKernel (pinSketch GF t₂)) (fun w' s => detKernel (recPin w') s) hemb' hpin
    have hfun_eq : detKernel ssDet = ss' := by
      ext w sr
      rw [hss_eq_intended, hss'_eq w sr.1 sr.2]
    refine ⟨isKernel_detKernel ssDet,
      ⟨fun _ _ _ => by dsimp only [detKernel]; split_ifs <;> norm_num,
       fun _ _ => by dsimp only [detKernel]; simp⟩, ?_, ?_⟩
    · intro w w' sr hdis hpos
      have hs : sr = ssDet w := by by_contra hne; simp [detKernel, hne] at hpos
      subst hs; simp [detKernel, hrec_correct w w' hdis]
    · intro I _ pWI hp hm
      rw [hfun_eq]
      exact hss'.2.2.2 I pWI hp hm
  rw [hlogGF] at hss_avg
  have hloss : m - lam₁ - (t₂ : ℝ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) =
      m - (lam₁ + (t₂ : ℝ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ)) := by ring
  rw [hloss] at hss_avg
  refine ⟨(Fin t₂ → GF) × G, inferInstance, inferInstance, detKernel ssDet,
    fun w' sr => detKernel (recDet w') sr, ssAlg, recAlg, hss_avg, ?_, ?_⟩
  · intro w
    refine ⟨rfl, ?_⟩
    dsimp only [ssAlg, costBind, shinglesCosted, pinSketchSSCosted]
    have hcard : (mapSet (shingles c (List.ofFn w))).card ≤ n := by
      rw [Finset.card_map]; exact shinglesCosted_card_le hc hcn w
    have hmul : (mapSet (shingles c (List.ofFn w))).card * t₂ * (2 * Nat.clog 2 (2 * t₂) + 1) ≤
        n * t₂ * (2 * Nat.clog 2 (2 * t₂) + 1) := by gcongr
    have hsh : (n - c + 1) * c + (n - c + 1) * (n - c + 1) * c ≤
        (n + 1) * c + (n + 1) * (n + 1) * c := by gcongr <;> omega
    unfold editSketchSSBudget
    dsimp only [t₂, k] at hmul ⊢
    calc (n - c + 1) * c + (n - c + 1) * (n - c + 1) * c +
          ((mapSet (shingles c (List.ofFn w))).card * ((2 * c - 1) * t) *
              (2 * Nat.clog 2 (2 * ((2 * c - 1) * t)) + 1) +
            ((n + 1) * (n + 1) * c + (n + 1)))
        ≤ ((n + 1) * c + (n + 1) * (n + 1) * c) +
          (n * ((2 * c - 1) * t) * (2 * Nat.clog 2 (2 * ((2 * c - 1) * t)) + 1) +
            ((n + 1) * (n + 1) * c + (n + 1))) := by gcongr
      _ = _ := by ring
  · intro w w' hdis
    refine ⟨hrec_correct w w' hdis, ?_⟩
    have hd2 : (setDiffMetric {x : GF // x ≠ 0}).dis
        (mapSet (shingles c (List.ofFn w))) (mapSet (shingles c (List.ofFn w'))) ≤ t₂ :=
      hemb'.1 w w' hdis
    have hpr_cost := (hpinRec _ _ hd2).2
    have hcard : (mapSet (shingles c (List.ofFn w'))).card ≤ n := by
      rw [Finset.card_map]; exact shinglesCosted_card_le hc hcn w'
    have hbud_mono : pinSketchRecBudget t₂ k (mapSet (shingles c (List.ofFn w'))).card ≤
        pinSketchRecBudget t₂ k n := by
      unfold pinSketchRecBudget; gcongr
    dsimp only [recAlg, ssAlg, costBind, shinglesCosted, pinSketchSSCosted]
    unfold editSketchRecBudget
    rw [← hk_eq]
    have hsh : (n - c + 1) * c + (n - c + 1) * (n - c + 1) * c ≤
        (n + 1) * c + (n + 1) * (n + 1) * c := by gcongr <;> omega
    calc (n - c + 1) * c + (n - c + 1) * (n - c + 1) * c +
          ((pinSketchRecCosted eGF t₂ (mapSet (shingles c (List.ofFn w')))
              (pinSketch GF t₂ (mapSet (shingles c (List.ofFn w))))).steps +
            ((n + 1) * (n + 1) * c + (n + 1)))
        ≤ ((n + 1) * c + (n + 1) * (n + 1) * c) +
          (pinSketchRecBudget t₂ k n + ((n + 1) * (n + 1) * c + (n + 1))) := by
            gcongr; exact le_trans hpr_cost hbud_mono
      _ = _ := by ring

/-- Theorem 7.4 (unlabeled, Sec 7.2): Efficient average-case fuzzy extractor for edit distance
    via `c`-shingling, PinSketch (deterministic PGZ + Berlekamp over `GF(2^k)`), and explicit
    matrix-vector universal hashing `univHashBits`. -/
def claim_18 : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (n c t ℓ : ℕ) (m ε : ℝ),
    0 < c → c ≤ n → 0 < ε → ε ≤ 1 →
    (ℓ : ℝ) ≤ m - (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) -
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) -
      2 * log2 (1 / ε) + 2 →
    let nb := Nat.clog 2 (Fintype.card (Fin n → F))
    let k := Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ))
    ∃ (P : Type) (_ : Fintype P)
      (gen : (Fin n → F) → (Fin ℓ → Bool) × P → ℝ)
      (rep : (Fin n → F) → P → (Fin ℓ → Bool) → ℝ)
      (S : Type) (_ : Fintype S)
      (emb : (Fin n → F) ↪ (Fin nb → Bool))
      (genAlg : (Fin n → F) → (Fin (ℓ * nb) → Bool) → Costed ((Fin ℓ → Bool) × (S × (Fin (ℓ * nb) → Bool))))
      (repAlg : (Fin n → F) → (S × (Fin (ℓ * nb) → Bool)) → Costed (Fin ℓ → Bool)),
      IsAvgFuzzyExtractor (editMetric F n) ℓ gen rep m t ε ∧
      (∀ w seed, (genAlg w seed).steps ≤ editSketchSSBudget n c t k + 2 * ℓ * nb) ∧
      (∀ w w' seed, (editMetric F n).dis w w' ≤ t →
        (repAlg w' (genAlg w seed).val.2).val = (genAlg w seed).val.1 ∧
        (repAlg w' (genAlg w seed).val.2).steps ≤ editSketchRecBudget n c t k + 2 * ℓ * nb)

theorem prove_claim_18 : claim_18 := by
  intro F _ _ n c t ℓ m ε hc hcn hε _ hℓ
  obtain ⟨S, _, _, ss, rec, ssAlg, recAlg, hss, hssA, hrecA⟩ := edit_avg_ss (F := F) n c t m hc hcn
  let nb := Nat.clog 2 (Fintype.card (Fin n → F))
  have hcard : Fintype.card (Fin n → F) ≤ Fintype.card (Fin nb → Bool) := by
    rw [card_fin_bool]
    exact Nat.le_pow_clog (by norm_num) _
  let emb : (Fin n → F) ↪ (Fin nb → Bool) :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEOrderEmb hcard).toEmbedding.trans (Fintype.equivFin _).symm.toEmbedding)
  let H : (Fin (ℓ * nb) → Bool) → (Fin n → F) → Fin ℓ → Bool := fun x w => univHashBits nb ℓ x (emb w)
  have hHbits := univHashBits_isUniversal nb ℓ
  have hH : IsUniversalHash H := ⟨hHbits.1, fun a b hab => hHbits.2 (emb a) (emb b) (emb.injective.ne hab)⟩
  have hℓ' : (ℓ : ℝ) ≤ (m - ((Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) +
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ))) -
      2 * log2 (1 / ε) + 2 := by linarith
  let genAlg : (Fin n → F) → (Fin (ℓ * nb) → Bool) →
      Costed ((Fin ℓ → Bool) × (S × (Fin (ℓ * nb) → Bool))) := fun w seed =>
    costBind (ssAlg w) (fun s =>
      costBind (costUnivHashBits nb ℓ seed (emb w)) (fun key =>
        costPure (key, (s, seed))))
  let repAlg : (Fin n → F) → (S × (Fin (ℓ * nb) → Bool)) → Costed (Fin ℓ → Bool) :=
    fun w' p =>
      costBind (recAlg w' p.1) (fun w =>
        costUnivHashBits nb ℓ p.2 (emb w))
  refine ⟨S × (Fin (ℓ * nb) → Bool), inferInstance, _, _, S, inferInstance, emb, genAlg, repAlg,
    avg_fe_from_universal (editMetric F n) ss rec H hss hH hε hℓ', ?_, ?_⟩
  · intro w seed
    have hs := (hssA w).2
    dsimp only [genAlg, costBind, costPure, costUnivHashBits, nb] at hs ⊢
    omega
  · intro w w' seed hdis
    have hr := hrecA w w' hdis
    refine ⟨by simp [repAlg, genAlg, costBind, costPure, costUnivHashBits, hr.1], ?_⟩
    dsimp only [repAlg, genAlg, costBind, costPure, costUnivHashBits, nb] at hr ⊢
    omega

/-- Theorem 7.5 (unlabeled, Sec 7.2): Efficient average-case secure sketch for edit distance
    via `c`-shingling, `g_c` recovery info, and PinSketch (deterministic PGZ + Berlekamp over `GF(2^k)`).
    Preserves the printed unused parameter `0 < ε ≤ 1` from Theorem 7.4. -/
def claim_19 : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (n c t : ℕ) (m ε : ℝ),
    0 < c → c ≤ n → 0 < ε → ε ≤ 1 →
    let k := Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ))
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (ss : (Fin n → F) → S → ℝ) (rec : (Fin n → F) → S → (Fin n → F) → ℝ)
      (ssAlg : (Fin n → F) → Costed S) (recAlg : (Fin n → F) → S → Costed (Fin n → F)),
      IsAvgSecureSketch (editMetric F n) ss rec m
        (m - (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) -
          ((2 * c - 1) * t : ℕ) * (k : ℝ)) t ∧
      (∀ w, ss w = detKernel (fun u => (ssAlg u).val) w ∧
            (ssAlg w).steps ≤ editSketchSSBudget n c t k) ∧
      (∀ w w', (editMetric F n).dis w w' ≤ t →
        (recAlg w' (ssAlg w).val).val = w ∧
        (recAlg w' (ssAlg w).val).steps ≤ editSketchRecBudget n c t k)

theorem prove_claim_19 : claim_19 := by
  intro F _ _ n c t m _ hc hcn _ _
  obtain ⟨S, _, _, ss, rec, ssAlg, recAlg, hss, hssA, hrecA⟩ := edit_avg_ss (F := F) n c t m hc hcn
  have heq : m - ((Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) +
      ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ)) =
      m - (Nat.ceil ((n : ℝ) / (c : ℝ)) : ℝ) * log2 ((n - c + 1 : ℕ) : ℝ) -
        ((2 * c - 1) * t : ℕ) * (Nat.ceil (log2 ((Fintype.card F ^ c + 1 : ℕ) : ℝ)) : ℝ) := by ring
  rw [heq] at hss
  exact ⟨S, inferInstance, inferInstance, ss, rec, ssAlg, recAlg, hss, hssA, hrecA⟩

end Audit.A9177
