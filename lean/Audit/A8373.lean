import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8373

-- 1301.3791: XORing Elephants: Novel Erasure Codes for Big Data Storage
-- Formalisation of all 10 numbered theorems, lemmas, and corollaries.

-- =========================================================================
-- Part 1: Coding-Theory and Shannon-Entropy Foundations (Appendix A)
-- =========================================================================

/-- Projection of a codeword onto a subset of coordinates. -/
def proj {α : Type*} {k n : ℕ} (S : Finset (Fin n)) (G : (Fin k → α) → (Fin n → α)) :
    (Fin k → α) → (S → α) :=
  fun x i => G x i.val

/-- Number of input vectors mapping to a given projected vector `y`. -/
def fiberCount {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) (y : S → α) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → α => proj S G x = y)).card

/-- Probability mass of `y` under a uniform input vector in `α^k`. -/
noncomputable def fiberProb {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) (y : S → α) : ℝ :=
  (fiberCount G S y : ℝ) / (Fintype.card α : ℝ) ^ k

/-- Unscaled Shannon entropy (in nats) of the projected coded blocks `Y_S`. -/
noncomputable def rawEntropy {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) : ℝ :=
  - ∑ y : S → α, fiberProb G S y * Real.log (fiberProb G S y)

/-- Scaled block entropy normalized so each uniform file block has entropy `M / k`. -/
noncomputable def codeEntropy {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (M : ℝ) (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) : ℝ :=
  (M / ((k : ℝ) * Real.log (Fintype.card α))) * rawEntropy G S

/-- Uniform block locality `r`: every coded block is a function of at most `r` others. -/
def hasUniformLocality {α : Type*} {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (r : ℕ) : Prop :=
  ∀ i : Fin n, ∃ (R : Finset (Fin n)), i ∉ R ∧ R.card ≤ r ∧
    ∃ f : (R → α) → α, ∀ x : Fin k → α, G x i = f (proj R G x)

/-- Non-overlapping (r+1)-repair groups partitioning `Fin n`. -/
def hasNonOverlappingGroups {α : Type*} {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (r : ℕ) : Prop :=
  ∃ (Γ : Fin n → Finset (Fin n)),
    (∀ i, i ∈ Γ i ∧ (Γ i).card = r + 1) ∧
    (∀ i j, j ∈ Γ i → Γ i = Γ j) ∧
    (∀ i, ∃ f : ((Γ i).erase i → α) → α, ∀ x, G x i = f (proj ((Γ i).erase i) G x))

/-- Minimum code distance `d = n - max { |S| : H(Y_S) < M }` from Appendix A. -/
noncomputable def codeDistance {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (M : ℝ) (G : (Fin k → α) → (Fin n → α)) : ℕ :=
  n - (Finset.univ.filter (fun S : Finset (Fin n) => codeEntropy M G S < M)).sup Finset.card

/-- Binary entropy function `H_2(p) = -p log_2(p) - (1-p) log_2(1-p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- Helper: `fiberCount` is positive on any realized output. -/
private lemma fiberCount_pos {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) (x : Fin k → α) :
    0 < fiberCount G S (proj S G x) :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

/-- Helper: sum of `fiberCount` over all `y` equals `q^k`. -/
private lemma sum_fiberCount {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    ∑ y : S → α, fiberCount G S y = (Fintype.card α) ^ k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k → α)))
    (t := (Finset.univ : Finset (S → α)))
    (f := proj S G) (fun _ _ => Finset.mem_univ _)
  simpa [fiberCount, Fintype.card_fun] using h.symm

/-- Rewriting `rawEntropy` as `k * log q` minus average log-fiber-size. -/
private lemma rawEntropy_eq_sub_fiber {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    rawEntropy G S = (k : ℝ) * Real.log (Fintype.card α) -
      (1 / ((Fintype.card α : ℝ) ^ k)) *
        ∑ x : Fin k → α, Real.log (fiberCount G S (proj S G x) : ℝ) := by
  have hqR : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hq
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos hqR k
  have hfib : ∑ x : Fin k → α, Real.log (fiberCount G S (proj S G x) : ℝ) =
      ∑ y : S → α, (fiberCount G S y : ℝ) * Real.log (fiberCount G S y : ℝ) := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin k → α)))
      (t := (Finset.univ : Finset (S → α)))
      (g := proj S G) (fun _ _ => Finset.mem_univ _)
      (f := fun x => Real.log (fiberCount G S (proj S G x) : ℝ))
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : ∀ x ∈ Finset.univ.filter (fun x : Fin k → α => proj S G x = y),
        Real.log (fiberCount G S (proj S G x) : ℝ) = Real.log (fiberCount G S y : ℝ) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hfib, rawEntropy]
  have hsum_c : ∑ y : S → α, (fiberCount G S y : ℝ) = (Fintype.card α : ℝ) ^ k := by
    have := congrArg (fun m : ℕ => (m : ℝ)) (sum_fiberCount G S)
    simpa [Nat.cast_sum, Nat.cast_pow] using this
  have hterm : ∀ y : S → α,
      -(fiberProb G S y * Real.log (fiberProb G S y)) =
        (fiberCount G S y : ℝ) / (Fintype.card α : ℝ) ^ k *
          ((k : ℝ) * Real.log (Fintype.card α) - Real.log (fiberCount G S y : ℝ)) := by
    intro y
    by_cases hy : fiberCount G S y = 0
    · simp [fiberProb, hy]
    · have hypos : (0 : ℝ) < (fiberCount G S y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy)
      simp only [fiberProb]
      rw [Real.log_div hypos.ne' hqk.ne', Real.log_pow]
      ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hterm]
  rw [show (∑ y : S → α, (fiberCount G S y : ℝ) / (Fintype.card α : ℝ) ^ k *
        ((k : ℝ) * Real.log (Fintype.card α) - Real.log (fiberCount G S y : ℝ))) =
      ((∑ y : S → α, (fiberCount G S y : ℝ)) / (Fintype.card α : ℝ) ^ k) *
        ((k : ℝ) * Real.log (Fintype.card α)) -
      (1 / (Fintype.card α : ℝ) ^ k) *
        ∑ y : S → α, (fiberCount G S y : ℝ) * Real.log (fiberCount G S y : ℝ) by
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring]
  rw [hsum_c, div_self hqk.ne', one_mul]

/-- `rawEntropy` is nonnegative. -/
private lemma rawEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    0 ≤ rawEntropy G S := by
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
  rw [rawEntropy, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun y _ => ?_
  have hle : fiberCount G S y ≤ (Fintype.card α) ^ k := by
    calc fiberCount G S y
        ≤ ∑ z : S → α, fiberCount G S z :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      _ = (Fintype.card α) ^ k := sum_fiberCount G S
  have hp0 : 0 ≤ fiberProb G S y := div_nonneg (Nat.cast_nonneg _) hqk.le
  have hp1 : fiberProb G S y ≤ 1 := by
    refine (div_le_one hqk).mpr ?_
    exact_mod_cast hle
  have hlog : Real.log (fiberProb G S y) ≤ 0 := by
    by_cases hp : fiberProb G S y = 0
    · simp [hp]
    · exact Real.log_nonpos hp0 hp1
  nlinarith

/-- `rawEntropy G S ≤ k * log q`. -/
private lemma rawEntropy_le_k_log {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    rawEntropy G S ≤ (k : ℝ) * Real.log (Fintype.card α) := by
  rw [rawEntropy_eq_sub_fiber hq G S]
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
  have hnn : 0 ≤ ∑ x : Fin k → α, Real.log (fiberCount G S (proj S G x) : ℝ) := by
    refine Finset.sum_nonneg fun x _ => ?_
    exact Real.log_nonneg (by exact_mod_cast fiberCount_pos G S x)
  have := mul_nonneg (div_nonneg zero_le_one hqk.le) hnn
  linarith

/-- `rawEntropy G S = k * log q` if and only if `proj S G` is injective. -/
private lemma rawEntropy_eq_k_log_iff {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    rawEntropy G S = (k : ℝ) * Real.log (Fintype.card α) ↔ Function.Injective (proj S G) := by
  rw [rawEntropy_eq_sub_fiber hq G S]
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
  have hnn : ∀ x : Fin k → α, 0 ≤ Real.log (fiberCount G S (proj S G x) : ℝ) := fun x =>
    Real.log_nonneg (by exact_mod_cast fiberCount_pos G S x)
  constructor
  · intro heq
    have hsum0 : ∑ x : Fin k → α, Real.log (fiberCount G S (proj S G x) : ℝ) = 0 := by
      have : (1 / (Fintype.card α : ℝ) ^ k) *
          ∑ x : Fin k → α, Real.log (fiberCount G S (proj S G x) : ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exfalso; exact (div_pos one_pos hqk).ne' h1
      · exact h2
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hsum0
    intro x₁ x₂ hpx
    have hx := hall x₁ (Finset.mem_univ x₁)
    have hpos : 0 < fiberCount G S (proj S G x₁) := fiberCount_pos G S x₁
    have hfc1 : fiberCount G S (proj S G x₁) = 1 := by
      by_contra hne
      have hgt1 : (1 : ℝ) < (fiberCount G S (proj S G x₁) : ℝ) := by
        exact_mod_cast (Nat.lt_of_le_of_ne hpos (Ne.symm hne))
      exact (Real.log_pos hgt1).ne' hx
    have hmem1 : x₁ ∈ Finset.univ.filter (fun x => proj S G x = proj S G x₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, rfl⟩
    have hmem2 : x₂ ∈ Finset.univ.filter (fun x => proj S G x = proj S G x₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hpx.symm⟩
    exact Finset.card_le_one.mp hfc1.le x₁ hmem1 x₂ hmem2
  · intro hinj
    have hsum0 : ∑ x : Fin k → α, Real.log (fiberCount G S (proj S G x) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hfc1 : fiberCount G S (proj S G x) = 1 := by
        have hsub : Finset.univ.filter (fun x' => proj S G x' = proj S G x) = {x} := by
          ext x'
          simp [hinj.eq_iff]
        simp [fiberCount, hsub]
      simp [hfc1]
    rw [hsum0, mul_zero, sub_zero]

/-- Invariance of `rawEntropy` when two projections induce the same equivalence relation. -/
private lemma rawEntropy_eq_of_fiber_equiv {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S T : Finset (Fin n))
    (h : ∀ x x' : Fin k → α, proj S G x = proj S G x' ↔ proj T G x = proj T G x') :
    rawEntropy G S = rawEntropy G T := by
  rw [rawEntropy_eq_sub_fiber hq G S, rawEntropy_eq_sub_fiber hq G T]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  simp only [fiberCount]
  congr 1
  ext x'
  simp [h x' x]

/-- Adding a block determined by `R ⊆ A` leaves `rawEntropy` unchanged. -/
private lemma rawEntropy_union_det {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (A R : Finset (Fin n)) (i : Fin n)
    (hRA : R ⊆ A) (f : (R → α) → α) (hf : ∀ x, G x i = f (proj R G x)) :
    rawEntropy G (insert i A) = rawEntropy G A := by
  refine rawEntropy_eq_of_fiber_equiv hq G (insert i A) A fun x x' => ?_
  constructor
  · intro heq
    funext j
    exact congrFun heq ⟨j.val, Finset.mem_insert_of_mem j.property⟩
  · intro heq
    funext j
    rcases Finset.mem_insert.mp j.property with hj | hj
    · have hR : proj R G x = proj R G x' := by
        funext u
        exact congrFun heq ⟨u.val, hRA u.property⟩
      simp only [proj, hj, hf x, hf x', hR]
    · exact congrFun heq ⟨j.val, hj⟩

/-- `rawEntropy G S ≤ |S| * log q`, with equality iff `proj S G` hits every tuple uniformly. -/
private lemma rawEntropy_le_card_log {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    rawEntropy G S ≤ (S.card : ℝ) * Real.log (Fintype.card α) := by
  have hqR : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hq
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos hqR k
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) ^ S.card := pow_pos hqR S.card
  have hcard : (Fintype.card (S → α) : ℝ) = (Fintype.card α : ℝ) ^ S.card := by
    simp
  have hsum_prob : ∑ y : S → α, fiberProb G S y = 1 := by
    simp only [fiberProb, ← Finset.sum_div]
    have := congrArg (fun m : ℕ => (m : ℝ)) (sum_fiberCount G S)
    rw [show (∑ y : S → α, (fiberCount G S y : ℝ)) = (Fintype.card α : ℝ) ^ k by
      simpa [Nat.cast_sum, Nat.cast_pow] using this]
    exact div_self hqk.ne'
  have hdiff : rawEntropy G S - (S.card : ℝ) * Real.log (Fintype.card α) =
      ∑ y : S → α, fiberProb G S y * Real.log (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y)) := by
    rw [rawEntropy, show (S.card : ℝ) * Real.log (Fintype.card α) =
        (∑ y : S → α, fiberProb G S y) * ((S.card : ℝ) * Real.log (Fintype.card α)) by
          rw [hsum_prob, one_mul],
        Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : fiberProb G S y = 0
    · simp [hp]
    · have hppos : 0 < fiberProb G S y := lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) hqk.le) (Ne.symm hp)
      rw [Real.log_div one_ne_zero (mul_pos hN hppos).ne', Real.log_one, Real.log_mul hN.ne' hppos.ne',
          Real.log_pow]
      ring
  have hle : ∑ y : S → α, fiberProb G S y * Real.log (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y)) ≤ 0 := by
    calc ∑ y : S → α, fiberProb G S y * Real.log (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y))
        ≤ ∑ y : S → α, (1 / (Fintype.card α : ℝ) ^ S.card - fiberProb G S y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hp : fiberProb G S y = 0
          · simp [hp]
          · have hppos : 0 < fiberProb G S y :=
              lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) hqk.le) (Ne.symm hp)
            have hu : 0 < 1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y) := by positivity
            have hlog := Real.log_le_sub_one_of_pos hu
            have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
            have hsimp : fiberProb G S y * (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y) - 1) =
                1 / (Fintype.card α : ℝ) ^ S.card - fiberProb G S y := by
              field_simp [hppos.ne', hN.ne']
            linarith
      _ = (Fintype.card (S → α) : ℝ) * (1 / (Fintype.card α : ℝ) ^ S.card) - ∑ y : S → α, fiberProb G S y := by
          simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by rw [hcard, hsum_prob]; field_simp [hN.ne']; ring
  linarith

/-- If `rawEntropy G S = |S| * log q`, then `proj S G` is surjective onto `S → α`. -/
private lemma surjective_of_rawEntropy_eq_card_log {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n))
    (heq : rawEntropy G S = (S.card : ℝ) * Real.log (Fintype.card α)) :
    Function.Surjective (proj S G) := by
  have hqR : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hq
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos hqR k
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) ^ S.card := pow_pos hqR S.card
  have hcard : (Fintype.card (S → α) : ℝ) = (Fintype.card α : ℝ) ^ S.card := by
    simp
  have hsum_prob : ∑ y : S → α, fiberProb G S y = 1 := by
    simp only [fiberProb, ← Finset.sum_div]
    have := congrArg (fun m : ℕ => (m : ℝ)) (sum_fiberCount G S)
    rw [show (∑ y : S → α, (fiberCount G S y : ℝ)) = (Fintype.card α : ℝ) ^ k by
      simpa [Nat.cast_sum, Nat.cast_pow] using this]
    exact div_self hqk.ne'
  have hgap_nn : ∀ y : S → α,
      0 ≤ (1 / (Fintype.card α : ℝ) ^ S.card - fiberProb G S y) -
        fiberProb G S y * Real.log (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y)) := by
    intro y
    by_cases hp : fiberProb G S y = 0
    · simp [hp]
    · have hppos : 0 < fiberProb G S y :=
        lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) hqk.le) (Ne.symm hp)
      have hu : 0 < 1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hu
      have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
      have hsimp : fiberProb G S y * (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y) - 1) =
          1 / (Fintype.card α : ℝ) ^ S.card - fiberProb G S y := by
        field_simp [hppos.ne', hN.ne']
      linarith
  have hsum_zero : ∑ y : S → α, ((1 / (Fintype.card α : ℝ) ^ S.card - fiberProb G S y) -
      fiberProb G S y * Real.log (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y))) = 0 := by
    have hdiff : rawEntropy G S - (S.card : ℝ) * Real.log (Fintype.card α) =
        ∑ y : S → α, fiberProb G S y * Real.log (1 / ((Fintype.card α : ℝ) ^ S.card * fiberProb G S y)) := by
      rw [rawEntropy, show (S.card : ℝ) * Real.log (Fintype.card α) =
          (∑ y : S → α, fiberProb G S y) * ((S.card : ℝ) * Real.log (Fintype.card α)) by
            rw [hsum_prob, one_mul],
          Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hp : fiberProb G S y = 0
      · simp [hp]
      · have hppos : 0 < fiberProb G S y :=
          lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) hqk.le) (Ne.symm hp)
        rw [Real.log_div one_ne_zero (mul_pos hN hppos).ne', Real.log_one, Real.log_mul hN.ne' hppos.ne',
            Real.log_pow]
        ring
    have hfirst : ∑ y : S → α, (1 / (Fintype.card α : ℝ) ^ S.card - fiberProb G S y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          show (Finset.univ.card : ℝ) = (Fintype.card (S → α) : ℝ) by rfl, hcard, hsum_prob]
      field_simp [hN.ne']; ring
    rw [Finset.sum_sub_distrib, hfirst, ← hdiff, heq, sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hgap_nn y)).mp hsum_zero
  intro y
  have hy := hall y (Finset.mem_univ y)
  have hne : fiberProb G S y ≠ 0 := by
    intro hp0
    simp [hp0] at hy
    have : (0 : ℝ) < 1 / (Fintype.card α : ℝ) ^ S.card := by positivity
    linarith
  have hcne : fiberCount G S y ≠ 0 := by
    intro hc0
    apply hne
    simp [fiberProb, hc0]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcne)
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Subadditivity of `rawEntropy`. -/
private lemma rawEntropy_union_le {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (A B : Finset (Fin n)) :
    rawEntropy G (A ∪ B) ≤ rawEntropy G A + rawEntropy G B := by
  have hqk : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
  rw [rawEntropy_eq_sub_fiber hq G (A ∪ B), rawEntropy_eq_sub_fiber hq G A,
      rawEntropy_eq_sub_fiber hq G B]
  suffices h : ∑ x : Fin k → α, Real.log ((fiberCount G A (proj A G x) : ℝ) *
      (fiberCount G B (proj B G x) : ℝ) /
      ((Fintype.card α : ℝ) ^ k * (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ))) ≤ 0 by
    have hsplit : ∑ x : Fin k → α, Real.log ((fiberCount G A (proj A G x) : ℝ) *
        (fiberCount G B (proj B G x) : ℝ) /
        ((Fintype.card α : ℝ) ^ k * (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ))) =
        (∑ x : Fin k → α, Real.log (fiberCount G A (proj A G x) : ℝ)) +
        (∑ x : Fin k → α, Real.log (fiberCount G B (proj B G x) : ℝ)) -
        ((Fintype.card α : ℝ) ^ k * ((k : ℝ) * Real.log (Fintype.card α)) +
        ∑ x : Fin k → α, Real.log (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ)) := by
      have hterm : ∀ x : Fin k → α,
          Real.log ((fiberCount G A (proj A G x) : ℝ) * (fiberCount G B (proj B G x) : ℝ) /
            ((Fintype.card α : ℝ) ^ k * (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ))) =
          Real.log (fiberCount G A (proj A G x) : ℝ) +
          Real.log (fiberCount G B (proj B G x) : ℝ) -
          ((k : ℝ) * Real.log (Fintype.card α) +
            Real.log (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ)) := by
        intro x
        have ha : (0 : ℝ) < (fiberCount G A (proj A G x) : ℝ) := Nat.cast_pos.mpr (fiberCount_pos G A x)
        have hb : (0 : ℝ) < (fiberCount G B (proj B G x) : ℝ) := Nat.cast_pos.mpr (fiberCount_pos G B x)
        have hab : (0 : ℝ) < (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ) :=
          Nat.cast_pos.mpr (fiberCount_pos G (A ∪ B) x)
        rw [Real.log_div (mul_pos ha hb).ne' (mul_pos hqk hab).ne',
            Real.log_mul ha.ne' hb.ne', Real.log_mul hqk.ne' hab.ne', Real.log_pow]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, show (Finset.univ.card : ℝ) = (Fintype.card α : ℝ) ^ k by
            simp [Fintype.card_fun]]
    rw [hsplit] at h
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one hqk.le)
    have hsimp : (1 / (Fintype.card α : ℝ) ^ k) *
        ((Fintype.card α : ℝ) ^ k * ((k : ℝ) * Real.log (Fintype.card α))) =
        (k : ℝ) * Real.log (Fintype.card α) := by field_simp [hqk.ne']
    linarith
  calc ∑ x : Fin k → α, Real.log ((fiberCount G A (proj A G x) : ℝ) *
        (fiberCount G B (proj B G x) : ℝ) /
        ((Fintype.card α : ℝ) ^ k * (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ)))
      ≤ ∑ x : Fin k → α, ((fiberCount G A (proj A G x) : ℝ) * (fiberCount G B (proj B G x) : ℝ) /
          ((Fintype.card α : ℝ) ^ k * (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ)) - 1) := by
        refine Finset.sum_le_sum fun x _ => Real.log_le_sub_one_of_pos ?_
        have ha : (0 : ℝ) < (fiberCount G A (proj A G x) : ℝ) := Nat.cast_pos.mpr (fiberCount_pos G A x)
        have hb : (0 : ℝ) < (fiberCount G B (proj B G x) : ℝ) := Nat.cast_pos.mpr (fiberCount_pos G B x)
        have hab : (0 : ℝ) < (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ) :=
          Nat.cast_pos.mpr (fiberCount_pos G (A ∪ B) x)
        positivity
    _ = (∑ x : Fin k → α, (fiberCount G A (proj A G x) : ℝ) * (fiberCount G B (proj B G x) : ℝ) /
          (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ)) / (Fintype.card α : ℝ) ^ k -
        (Fintype.card α : ℝ) ^ k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            show (Finset.univ.card : ℝ) = (Fintype.card α : ℝ) ^ k by simp [Fintype.card_fun],
            Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ((Fintype.card α : ℝ) ^ k * (Fintype.card α : ℝ) ^ k) / (Fintype.card α : ℝ) ^ k -
        (Fintype.card α : ℝ) ^ k := by
        gcongr
        let pairOf : (Fin k → α) → (A → α) × (B → α) := fun x => (proj A G x, proj B G x)
        have hpair_eq : ∀ x x' : Fin k → α, pairOf x = pairOf x' ↔ proj (A ∪ B) G x = proj (A ∪ B) G x' := by
          intro x x'
          constructor
          · intro hp
            funext j
            rcases Finset.mem_union.mp j.property with hA | hB
            · exact congrFun (congrArg Prod.fst hp) ⟨j.val, hA⟩
            · exact congrFun (congrArg Prod.snd hp) ⟨j.val, hB⟩
          · intro hab
            refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
            · exact congrFun hab ⟨j.val, Finset.mem_union_left B j.property⟩
            · exact congrFun hab ⟨j.val, Finset.mem_union_right A j.property⟩
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin k → α)))
          (t := (Finset.univ : Finset ((A → α) × (B → α))))
          (g := pairOf) (fun _ _ => Finset.mem_univ _)
          (f := fun x => (fiberCount G A (proj A G x) : ℝ) * (fiberCount G B (proj B G x) : ℝ) /
            (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ))
        rw [← hfib]
        calc ∑ p : (A → α) × (B → α),
              ∑ x ∈ Finset.univ.filter (fun x => pairOf x = p),
                (fiberCount G A (proj A G x) : ℝ) * (fiberCount G B (proj B G x) : ℝ) /
                (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ)
            ≤ ∑ p : (A → α) × (B → α), (fiberCount G A p.1 : ℝ) * (fiberCount G B p.2 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              by_cases hne : (Finset.univ.filter (fun x => pairOf x = p)).Nonempty
              · obtain ⟨x₀, hx₀⟩ := hne
                have hpx₀ : pairOf x₀ = p := (Finset.mem_filter.mp hx₀).2
                have hcongr : ∀ x ∈ Finset.univ.filter (fun x => pairOf x = p),
                    (fiberCount G A (proj A G x) : ℝ) * (fiberCount G B (proj B G x) : ℝ) /
                    (fiberCount G (A ∪ B) (proj (A ∪ B) G x) : ℝ) =
                    (fiberCount G A p.1 : ℝ) * (fiberCount G B p.2 : ℝ) /
                    (fiberCount G (A ∪ B) (proj (A ∪ B) G x₀) : ℝ) := by
                  intro x hx
                  have hpx : pairOf x = p := (Finset.mem_filter.mp hx).2
                  have h1 : proj A G x = p.1 := congrArg Prod.fst hpx
                  have h2 : proj B G x = p.2 := congrArg Prod.snd hpx
                  have hab : proj (A ∪ B) G x = proj (A ∪ B) G x₀ :=
                    (hpair_eq x x₀).mp (hpx.trans hpx₀.symm)
                  rw [h1, h2, hab]
                rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
                have hcard_eq : (Finset.univ.filter (fun x => pairOf x = p)).card =
                    fiberCount G (A ∪ B) (proj (A ∪ B) G x₀) := by
                  simp only [fiberCount]
                  congr 1
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [← hpair_eq x x₀, hpx₀]
                rw [hcard_eq]
                have hab : (0 : ℝ) < (fiberCount G (A ∪ B) (proj (A ∪ B) G x₀) : ℝ) :=
                  Nat.cast_pos.mpr (fiberCount_pos G (A ∪ B) x₀)
                exact le_of_eq (by field_simp [hab.ne'])
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
                positivity
          _ = (∑ yA : A → α, (fiberCount G A yA : ℝ)) * (∑ yB : B → α, (fiberCount G B yB : ℝ)) := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun yA _ => by rw [Finset.mul_sum]
          _ = (Fintype.card α : ℝ) ^ k * (Fintype.card α : ℝ) ^ k := by
              have hA := congrArg (fun m : ℕ => (m : ℝ)) (sum_fiberCount G A)
              have hB := congrArg (fun m : ℕ => (m : ℝ)) (sum_fiberCount G B)
              rw [show (∑ y : A → α, (fiberCount G A y : ℝ)) = (Fintype.card α : ℝ) ^ k by
                    simpa [Nat.cast_sum, Nat.cast_pow] using hA,
                  show (∑ y : B → α, (fiberCount G B y : ℝ)) = (Fintype.card α : ℝ) ^ k by
                    simpa [Nat.cast_sum, Nat.cast_pow] using hB]
    _ = 0 := by field_simp [hqk.ne']; ring

/-- Scaled entropy bounds lifted from `rawEntropy`. -/
private lemma codeEntropy_scale_pos {α : Type*} [Fintype α] {k : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α) :
    0 < M / ((k : ℝ) * Real.log (Fintype.card α)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (Fintype.card α) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card α by omega))
  positivity

private lemma codeEntropy_le_M {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    codeEntropy M G S ≤ M := by
  have hlog : 0 < Real.log (Fintype.card α) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card α by omega))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_le_mul_of_nonneg_left (rawEntropy_le_k_log (by omega) G S)
    (codeEntropy_scale_pos hk hM hq).le
  calc codeEntropy M G S
      ≤ (M / ((k : ℝ) * Real.log (Fintype.card α))) * ((k : ℝ) * Real.log (Fintype.card α)) := h
    _ = M := by field_simp [hkR.ne', hlog.ne']

private lemma codeEntropy_eq_M_iff {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    codeEntropy M G S = M ↔ Function.Injective (proj S G) := by
  have hlog : 0 < Real.log (Fintype.card α) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card α by omega))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := codeEntropy_scale_pos hk hM hq
  rw [← rawEntropy_eq_k_log_iff (by omega) G S, codeEntropy]
  constructor
  · intro heq
    have hmul : (M / ((k : ℝ) * Real.log (Fintype.card α))) * ((k : ℝ) * Real.log (Fintype.card α)) = M := by
      field_simp [hkR.ne', hlog.ne']
    exact mul_left_cancel₀ hs.ne' (heq.trans hmul.symm)
  · intro heq
    rw [heq]
    field_simp [hkR.ne', hlog.ne']

private lemma codeEntropy_le_card {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n)) :
    codeEntropy M G S ≤ (S.card : ℝ) * (M / k) := by
  have hlog : 0 < Real.log (Fintype.card α) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card α by omega))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_le_mul_of_nonneg_left (rawEntropy_le_card_log (by omega) G S)
    (codeEntropy_scale_pos hk hM hq).le
  calc codeEntropy M G S
      ≤ (M / ((k : ℝ) * Real.log (Fintype.card α))) * ((S.card : ℝ) * Real.log (Fintype.card α)) := h
    _ = (S.card : ℝ) * (M / k) := by field_simp [hkR.ne', hlog.ne']

private lemma codeEntropy_union_le {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (A B : Finset (Fin n)) :
    codeEntropy M G (A ∪ B) ≤ codeEntropy M G A + codeEntropy M G B := by
  have hs := codeEntropy_scale_pos hk hM hq
  have h := mul_le_mul_of_nonneg_left (rawEntropy_union_le (by omega) G A B) hs.le
  simp only [codeEntropy, mul_add] at h ⊢
  exact h

private lemma codeEntropy_union_det {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (M : ℝ) (hq : 0 < Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (A R : Finset (Fin n)) (i : Fin n)
    (hRA : R ⊆ A) (f : (R → α) → α) (hf : ∀ x, G x i = f (proj R G x)) :
    codeEntropy M G (insert i A) = codeEntropy M G A := by
  simp only [codeEntropy, rawEntropy_union_det hq G A R i hRA f hf]

private lemma codeEntropy_union_le_add_card {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (A B : Finset (Fin n)) :
    codeEntropy M G (A ∪ B) ≤ codeEntropy M G A + ((B \ A).card : ℝ) * (M / k) := by
  have h1 : A ∪ B = A ∪ (B \ A) := by simp [Finset.union_sdiff_self_eq_union]
  rw [h1]
  calc codeEntropy M G (A ∪ (B \ A))
      ≤ codeEntropy M G A + codeEntropy M G (B \ A) := codeEntropy_union_le hk hM hq G A (B \ A)
    _ ≤ codeEntropy M G A + ((B \ A).card : ℝ) * (M / k) := by
        linarith [codeEntropy_le_card hk hM hq G (B \ A)]

/-- Key step bound for the greedy algorithm of Theorem 2 (`theo:distance`). -/
private lemma codeEntropy_add_group_le {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α)) (A R : Finset (Fin n)) (j : Fin n)
    (hjR : j ∉ R) (hjA : j ∉ A) (f : (R → α) → α) (hf : ∀ x, G x j = f (proj R G x)) :
    codeEntropy M G (A ∪ insert j R) ≤
      codeEntropy M G A + (((insert j R \ A).card - 1 : ℕ) : ℝ) * (M / k) := by
  have hset : A ∪ insert j R = insert j (A ∪ R) := by ext u; simp [or_left_comm]
  rw [hset, codeEntropy_union_det M (by omega) G (A ∪ R) R j Finset.subset_union_right f hf]
  have hcard : (R \ A).card = (insert j R \ A).card - 1 := by
    have h1 : insert j R \ A = insert j (R \ A) := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hna⟩; exact Or.inl rfl; exact Or.inr ⟨hu, hna⟩
      · rintro (rfl | ⟨hu, hna⟩); exact ⟨Or.inl rfl, hjA⟩; exact ⟨Or.inr hu, hna⟩
    have hjna : j ∉ R \ A := fun h => hjR (Finset.mem_sdiff.mp h).1
    rw [h1, Finset.card_insert_of_notMem hjna]
    omega
  rw [← hcard]
  exact codeEntropy_union_le_add_card hk hM hq G A R

/-- Helper: `codeDistance` upper and lower bounds. -/
private lemma codeDistance_le_of_exists {α : Type*} [Fintype α] [DecidableEq α] {k n : ℕ}
    (M : ℝ) (G : (Fin k → α) → (Fin n → α)) (S : Finset (Fin n))
    (hS : codeEntropy M G S < M) :
    codeDistance M G ≤ n - S.card := by
  have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) => codeEntropy M G T < M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hle : S.card ≤ (Finset.univ.filter (fun T : Finset (Fin n) => codeEntropy M G T < M)).sup
      Finset.card := Finset.le_sup (f := Finset.card) hmem
  simp only [codeDistance]
  omega

private lemma le_codeDistance_of_forall {α : Type*} [Fintype α] [DecidableEq α] {k n d : ℕ}
    (M : ℝ) (G : (Fin k → α) → (Fin n → α)) (hd : d ≤ n)
    (hall : ∀ S : Finset (Fin n), n - d + 1 ≤ S.card → codeEntropy M G S = M) :
    d ≤ codeDistance M G := by
  simp only [codeDistance]
  have hsup : (Finset.univ.filter (fun T : Finset (Fin n) => codeEntropy M G T < M)).sup
      Finset.card ≤ n - d := by
    refine Finset.sup_le fun S hS => ?_
    have hlt : codeEntropy M G S < M := (Finset.mem_filter.mp hS).2
    by_contra hgt
    have heq := hall S (by omega)
    linarith
  omega

/-- Linear-code encoding from a `k × n` generator matrix `Mmat`. -/
private def linEncode {F : Type*} [CommRing F] {k n : ℕ}
    (Mmat : Matrix (Fin k) (Fin n) F) : (Fin k → F) → (Fin n → F) :=
  fun x => Matrix.vecMul x Mmat

/-- For a linear code over a finite field, `codeEntropy` of a single nonzero column is `M / k`. -/
private lemma codeEntropy_linEncode_singleton {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} {M : ℝ} (hk : 1 ≤ k) (hM : 0 < M) (Mmat : Matrix (Fin k) (Fin n) F) (j : Fin n)
    (hcol : ∃ i : Fin k, Mmat i j ≠ 0) :
    codeEntropy M (linEncode Mmat) {j} = M / k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : 0 < Fintype.card F := by omega
  have hqR : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hqpos
  have hlog : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card F by omega))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀⟩ := hcol
  let c : F := Mmat i₀ j
  have hc : c ≠ 0 := hi₀
  have hcard_eq : ∀ y : ({j} : Finset (Fin n)) → F,
      fiberCount (linEncode Mmat) {j} y = (Fintype.card F) ^ (k - 1) := by
    intro y
    let t : F := y ⟨j, Finset.mem_singleton_self j⟩
    let e : ({i : Fin k // i ≠ i₀} → F) ≃
        {x : Fin k → F // proj {j} (linEncode Mmat) x = y} :=
      { toFun := fun z =>
          ⟨fun i => if h : i = i₀ then
              c⁻¹ * (t - ∑ l : {i : Fin k // i ≠ i₀}, z l * Mmat l.val j)
            else z ⟨i, h⟩, by
            funext u
            have hu : u.val = j := Finset.mem_singleton.mp u.property
            simp only [proj, hu, linEncode, Matrix.vecMul, dotProduct]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hsum_eq : ∑ i ∈ Finset.univ.erase i₀,
                (if h : i = i₀ then
                  c⁻¹ * (t - ∑ l : {i : Fin k // i ≠ i₀}, z l * Mmat l.val j)
                else z ⟨i, h⟩) * Mmat i j =
                ∑ l : {i : Fin k // i ≠ i₀}, z l * Mmat l.val j := by
              refine Finset.sum_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun l _ => ⟨l.val, Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ _⟩, rfl⟩)
                (fun i hi => by rw [dif_neg (Finset.ne_of_mem_erase hi)])
            have hterm0 : (if h : i₀ = i₀ then
                c⁻¹ * (t - ∑ l : {i : Fin k // i ≠ i₀}, z l * Mmat l.val j)
              else z ⟨i₀, h⟩) * Mmat i₀ j =
              t - ∑ l : {i : Fin k // i ≠ i₀}, z l * Mmat l.val j := by
              rw [dif_pos rfl]
              change c⁻¹ * (t - _) * c = t - _
              field_simp [hc]
            rw [hterm0, hsum_eq]
            have hu_eq : u = ⟨j, Finset.mem_singleton_self j⟩ := Subtype.ext hu
            simp [t, hu_eq]⟩
        invFun := fun x i => x.val i.val
        left_inv := fun z => by
          funext ⟨i, hi⟩
          simp [hi]
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext i
          by_cases hi : i = i₀
          · subst i
            simp only [dif_pos]
            have hdot : Matrix.vecMul x Mmat j = t := congrFun hx ⟨j, Finset.mem_singleton_self j⟩
            simp only [Matrix.vecMul, dotProduct] at hdot
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hdot
            have hsum_eq : ∑ l : {i : Fin k // i ≠ i₀}, x l.val * Mmat l.val j =
                ∑ l ∈ Finset.univ.erase i₀, x l * Mmat l j := by
              symm
              refine Finset.sum_bij (fun l hl => ⟨l, Finset.ne_of_mem_erase hl⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun l _ => ⟨l.val, Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ _⟩, rfl⟩)
                (fun _ _ => rfl)
            rw [hsum_eq]
            have hsub : x i₀ * c = t - ∑ l ∈ Finset.univ.erase i₀, x l * Mmat l j := by
              change x i₀ * Mmat i₀ j = _; linear_combination hdot
            calc c⁻¹ * (t - ∑ l ∈ Finset.univ.erase i₀, x l * Mmat l j)
                = c⁻¹ * (x i₀ * c) := by rw [hsub]
              _ = x i₀ := by field_simp [hc]
          · simp [hi] }
    have hcard_dom : Fintype.card ({i : Fin k // i ≠ i₀} → F) = (Fintype.card F) ^ (k - 1) := by
      simp [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin]
    have hcard_sub : Fintype.card {x : Fin k → F // proj {j} (linEncode Mmat) x = y} =
        fiberCount (linEncode Mmat) {j} y := by
      simp [fiberCount, Fintype.card_subtype]
    rw [← hcard_sub, ← Fintype.card_congr e, hcard_dom]
  rw [codeEntropy, rawEntropy_eq_sub_fiber hqpos (linEncode Mmat) {j}]
  simp_rw [hcard_eq]
  rw [Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.card : ℝ) = (Fintype.card F : ℝ) ^ k by simp [Fintype.card_fun],
      Nat.cast_pow, Real.log_pow]
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have := congrArg (fun m : ℕ => (m : ℝ)) (show (k - 1 : ℕ) + 1 = k by omega)
    push_cast at this; linarith
  rw [hsub]
  have hqk : (Fintype.card F : ℝ) ^ k ≠ 0 := (pow_pos hqR k).ne'
  field_simp [hkR.ne', hlog.ne', hqk]
  ring

/-- Helper for ceiling arithmetic: (⌈(k : ℚ) / r⌉₊ - 1) * r ≤ k - 1 for `k ≥ 1, r ≥ 1`. -/
private lemma ceil_pred_mul_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (⌈(k : ℚ) / r⌉₊ - 1) * r ≤ k - 1 := by
  have hpos : 0 < ⌈(k : ℚ) / r⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hlt : ((⌈(k : ℚ) / r⌉₊ - 1 : ℕ) : ℚ) < (k : ℚ) / r := by
    by_contra hge
    push Not at hge
    have hceil : ⌈(k : ℚ) / r⌉₊ ≤ ⌈(k : ℚ) / r⌉₊ - 1 := Nat.ceil_le.mpr hge
    omega
  have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmul : (((⌈(k : ℚ) / r⌉₊ - 1) * r : ℕ) : ℚ) < (k : ℚ) := by
    have := (lt_div_iff₀ hrQ).mp hlt
    rw [Nat.cast_mul]; exact this
  have hnat : (⌈(k : ℚ) / r⌉₊ - 1) * r < k := by exact_mod_cast hmul
  omega

/-- Helper: `⌈(k : ℚ) / r⌉ = (⌈(k : ℚ) / r⌉₊ : ℤ)` for `k, r : ℕ`. -/
private lemma int_ceil_eq_nat_ceil (k r : ℕ) :
    ⌈(k : ℚ) / r⌉ = (⌈(k : ℚ) / r⌉₊ : ℤ) := by
  have hnn : (0 : ℚ) ≤ (k : ℚ) / r := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg r)
  have := Int.toNat_of_nonneg (Int.ceil_nonneg hnn)
  rw [← this]
  rfl

-- =========================================================================
-- Claim 1: Lemma 1 (MDS codes cannot have locality smaller than k)
-- =========================================================================

/-- Lemma 1: MDS codes with parameters (k, n-k) cannot have locality smaller than `k`. -/
def claim_1 : Prop :=
  ∀ (k n r : ℕ) (M : ℝ) (α : Type) [Fintype α] [DecidableEq α],
    1 ≤ k → k ≤ n → 0 < M → 2 ≤ Fintype.card α →
    ∀ (G : (Fin k → α) → (Fin n → α)),
      (∀ i, codeEntropy M G {i} = M / k) →
      (∀ S : Finset (Fin n), S.card = k → codeEntropy M G S = M) →
      hasUniformLocality G r → k ≤ r

theorem prove_claim_1 : claim_1 := by
  intro k n r M α _ _ hk hkn hM hq G _ hmds hloc
  by_contra hlt
  have hrk : r ≤ k - 1 := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨R, hiR, hRcard, f, hf⟩ := hloc i₀
  have hrem : k - 1 - R.card ≤ ((Finset.univ.erase i₀) \ R).card := by
    have hsub : R ⊆ Finset.univ.erase i₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun he => hiR (he ▸ hu), Finset.mem_univ u⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
  let T : Finset (Fin n) := R ∪ E
  have hdisj : Disjoint R E := Finset.disjoint_left.mpr fun u huR huE =>
    (Finset.mem_sdiff.mp (hEsub huE)).2 huR
  have hTcard : T.card = k - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  have hiT : i₀ ∉ T := by
    simp only [T, Finset.mem_union, not_or]
    exact ⟨hiR, fun hiE => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hEsub hiE)).1).1 rfl⟩
  have hScard : (insert i₀ T).card = k := by
    rw [Finset.card_insert_of_notMem hiT, hTcard]; omega
  have hM1 : codeEntropy M G (insert i₀ T) = M := hmds (insert i₀ T) hScard
  have hM2 : codeEntropy M G (insert i₀ T) = codeEntropy M G T :=
    codeEntropy_union_det M (by omega) G T R i₀ Finset.subset_union_left f hf
  have hle : codeEntropy M G T ≤ ((k - 1 : ℕ) : ℝ) * (M / k) := by
    rw [← hTcard]; exact codeEntropy_le_card hk hM hq G T
  have hltM : ((k - 1 : ℕ) : ℝ) * (M / k) < M := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hnat := congrArg (fun m : ℕ => (m : ℝ)) (show (k - 1 : ℕ) + 1 = k by omega)
      push_cast at hnat; linarith
    rw [hsub]
    have : ((k : ℝ) - 1) * (M / k) = M - M / k := by field_simp [hkR.ne']
    linarith [div_pos hM hkR]
  linarith

-- =========================================================================
-- Claim 4: Theorem 2 (Information-theoretic distance-locality bound)
-- =========================================================================

/-- Theorem 2 (`theo:distance`): for a code of length `n`, each coded block having
    entropy `M / k` and uniform locality `r`, `d ≤ n - ⌈k / r⌉ - k + 2`. -/
def claim_4 : Prop :=
  ∀ (k n r : ℕ) (M : ℝ) (α : Type) [Fintype α] [DecidableEq α],
    1 ≤ k → 1 ≤ n → 1 ≤ r → 0 < M → 2 ≤ Fintype.card α →
    ∀ (G : (Fin k → α) → (Fin n → α)),
      (∀ i, codeEntropy M G {i} = M / k) →
      codeEntropy M G Finset.univ = M →
      hasUniformLocality G r →
      (codeDistance M G : ℤ) ≤ (n : ℤ) - ⌈(k : ℚ) / r⌉ - (k : ℤ) + 2

/-- Greedy existence of a set `S` with `H(Y_S) < M` and `|S| ≥ k + ⌈k/r⌉ - 2`. -/
private lemma exists_low_entropy_set {α : Type*} [Fintype α] [DecidableEq α] {k n r : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hM : 0 < M) (hq : 2 ≤ Fintype.card α)
    (G : (Fin k → α) → (Fin n → α))
    (hfull : codeEntropy M G Finset.univ = M)
    (hloc : hasUniformLocality G r) :
    ∃ S : Finset (Fin n), codeEntropy M G S < M ∧ k + ⌈(k : ℚ) / r⌉₊ - 2 ≤ S.card := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Build a maximal sequence of whole repair-group additions staying strictly below M.
  have hbuild : ∀ (l : ℕ) (A : Finset (Fin n)),
      codeEntropy M G A < M →
      A.card ≤ l * (r + 1) →
      codeEntropy M G A ≤ ((A.card - l : ℕ) : ℝ) * (M / k) →
      l ≤ A.card →
      ∃ S : Finset (Fin n), codeEntropy M G S < M ∧ k + ⌈(k : ℚ) / r⌉₊ - 2 ≤ S.card := by
    intro l A
    have hrem : ∀ (gap : ℕ) (l : ℕ) (A : Finset (Fin n)),
        n - A.card = gap →
        codeEntropy M G A < M →
        A.card ≤ l * (r + 1) →
        codeEntropy M G A ≤ ((A.card - l : ℕ) : ℝ) * (M / k) →
        l ≤ A.card →
        ∃ S : Finset (Fin n), codeEntropy M G S < M ∧ k + ⌈(k : ℚ) / r⌉₊ - 2 ≤ S.card := by
      intro gap
      induction gap using Nat.strong_induction_on with
      | _ gap ih =>
        intro l A hgap hAlt hAmax hHle hlA
        have hnotuniv : A ≠ Finset.univ := fun hu => by rw [hu, hfull] at hAlt; linarith
        have hex : ∃ j : Fin n, j ∉ A := by
          by_contra hall; push Not at hall
          exact hnotuniv (Finset.eq_univ_of_forall hall)
        obtain ⟨j, hjA⟩ := hex
        obtain ⟨R, hjR, hRcard, f, hf⟩ := hloc j
        let Γ := insert j R
        let D := Γ \ A
        have hjD : j ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self j R, hjA⟩
        have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨j, hjD⟩
        have hDle : D.card ≤ r + 1 := by
          calc D.card ≤ Γ.card := Finset.card_le_card Finset.sdiff_subset
            _ = R.card + 1 := Finset.card_insert_of_notMem hjR
            _ ≤ r + 1 := by omega
        have hdisj : Disjoint A D := Finset.disjoint_left.mpr fun u huA huD =>
          (Finset.mem_sdiff.mp huD).2 huA
        have hunion : A ∪ Γ = A ∪ D := by simp [D, Finset.union_sdiff_self_eq_union]
        by_cases hlt : codeEntropy M G (A ∪ Γ) < M
        · -- Case 1: whole repair group stays strictly below M.
          have hcard' : (A ∪ Γ).card = A.card + D.card := by
            rw [hunion, Finset.card_union_of_disjoint hdisj]
          have hgap' : n - (A ∪ Γ).card < gap := by
            have hle_n : (A ∪ Γ).card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ Γ)
            omega
          have hHle' : codeEntropy M G (A ∪ Γ) ≤ (((A ∪ Γ).card - (l + 1) : ℕ) : ℝ) * (M / k) := by
            have hadd := codeEntropy_add_group_le hk hM hq G A R j hjR hjA f hf
            have heq_sub : ((A.card - l : ℕ) : ℝ) + ((D.card - 1 : ℕ) : ℝ) =
                (((A ∪ Γ).card - (l + 1) : ℕ) : ℝ) := by
              exact_mod_cast (show (A.card - l) + (D.card - 1) = (A ∪ Γ).card - (l + 1) by omega)
            have hadd' : codeEntropy M G (A ∪ Γ) ≤
                codeEntropy M G A + ((D.card - 1 : ℕ) : ℝ) * (M / k) := hadd
            calc codeEntropy M G (A ∪ Γ)
                ≤ codeEntropy M G A + ((D.card - 1 : ℕ) : ℝ) * (M / k) := hadd'
              _ ≤ ((A.card - l : ℕ) : ℝ) * (M / k) + ((D.card - 1 : ℕ) : ℝ) * (M / k) := by linarith
              _ = (((A.card - l : ℕ) : ℝ) + ((D.card - 1 : ℕ) : ℝ)) * (M / k) := by ring
              _ = (((A ∪ Γ).card - (l + 1) : ℕ) : ℝ) * (M / k) := by rw [heq_sub]
          exact ih (n - (A ∪ Γ).card) hgap' (l + 1) (A ∪ Γ) rfl hlt
            (by rw [hcard', show (l + 1) * (r + 1) = l * (r + 1) + (r + 1) by ring]; omega)
            hHle' (by omega)
        · -- Case 2: adding Γ reaches entropy M; add elements of D \ {j} one by one.
          push Not at hlt
          let D₀ := D.erase j
          have hD0_card : D₀.card = D.card - 1 := Finset.card_erase_of_mem hjD
          have hD0_full : codeEntropy M G (A ∪ D₀) = M := by
            have heq : A ∪ Γ = insert j (A ∪ D₀) := by
              ext u; simp only [Γ, D, D₀, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
                Finset.mem_erase]
              constructor
              · rintro (huA | rfl | huR)
                · exact Or.inr (Or.inl huA)
                · exact Or.inl rfl
                · by_cases hA : u ∈ A
                  · exact Or.inr (Or.inl hA)
                  · exact Or.inr (Or.inr ⟨fun he => hjR (he ▸ huR), Or.inr huR, hA⟩)
              · rintro (rfl | huA | ⟨_, huΓ, _⟩)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl huA
                · exact Or.inr huΓ
            have hRsub : R ⊆ A ∪ D₀ := fun u huR => by
              by_cases hA : u ∈ A
              · exact Finset.mem_union_left D₀ hA
              · exact Finset.mem_union_right A (Finset.mem_erase.mpr
                  ⟨fun he => hjR (he ▸ huR), Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem huR, hA⟩⟩)
            have hdet := codeEntropy_union_det M (by omega) G (A ∪ D₀) R j hRsub f hf
            have hleM := codeEntropy_le_M hk hM hq G (A ∪ Γ)
            have : codeEntropy M G (A ∪ Γ) = M := le_antisymm hleM hlt
            rw [heq, hdet] at this
            exact this
          -- Find a subset B ⊆ D₀ with H(A ∪ B) < M and ∃ u ∈ D₀ \ B with H(A ∪ insert u B) ≥ M.
          have hstep_sub : ∀ (E : Finset (Fin n)), E ⊆ D₀ →
              (codeEntropy M G (A ∪ E) < M →
                ∃ B : Finset (Fin n), B ⊆ D₀ ∧ codeEntropy M G (A ∪ B) < M ∧
                  ∃ u ∈ D₀ \ B, M ≤ codeEntropy M G (A ∪ insert u B)) := by
            intro E hED
            have hrec : ∀ (m : ℕ) (B : Finset (Fin n)), (D₀ \ B).card = m →
                B ⊆ D₀ → codeEntropy M G (A ∪ B) < M →
                ∃ B' : Finset (Fin n), B' ⊆ D₀ ∧ codeEntropy M G (A ∪ B') < M ∧
                  ∃ u ∈ D₀ \ B', M ≤ codeEntropy M G (A ∪ insert u B') := by
              intro m
              induction m with
              | zero =>
                intro B hm hBD hBlt
                have hBeq : B = D₀ := by
                  have hsub := Finset.card_eq_zero.mp hm
                  exact Finset.Subset.antisymm hBD (Finset.sdiff_eq_empty_iff_subset.mp hsub)
                rw [hBeq, hD0_full] at hBlt; linarith
              | succ m ihm =>
                intro B hm hBD hBlt
                obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (D₀ \ B).card)
                by_cases hge : M ≤ codeEntropy M G (A ∪ insert u B)
                · exact ⟨B, hBD, hBlt, u, hu, hge⟩
                · push Not at hge
                  have huD : u ∈ D₀ := (Finset.mem_sdiff.mp hu).1
                  have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
                  have hB'sub : insert u B ⊆ D₀ := Finset.insert_subset huD hBD
                  have hm' : (D₀ \ insert u B).card = m := by
                    have : D₀ \ insert u B = (D₀ \ B).erase u := by ext w; simp [and_left_comm]
                    rw [this, Finset.card_erase_of_mem hu, hm]; omega
                  exact ihm (insert u B) hm' hB'sub hge
            exact hrec (D₀ \ E).card E rfl hED
          obtain ⟨B, hBD, hBlt, u, huDB, huM⟩ := hstep_sub ∅ (Finset.empty_subset _) (by simpa using hAlt)
          have hBcard_lt : B.card + 1 ≤ D₀.card := by
            have := Finset.card_le_card (Finset.insert_subset (Finset.mem_sdiff.mp huDB).1 hBD)
            rwa [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp huDB).2] at this
          have hB_disj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB =>
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hBD hwB))).2 hwA
          have hAB_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hB_disj
          have hbound_M : M ≤ ((A.card - l + B.card + 1 : ℕ) : ℝ) * (M / k) := by
            have h1 : A ∪ insert u B = (A ∪ B) ∪ {u} := by ext w; simp [or_left_comm]
            have hu_not : u ∉ A ∪ B := by
              intro hmem
              rcases Finset.mem_union.mp hmem with hA | hB
              · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp huDB).1)).2 hA
              · exact (Finset.mem_sdiff.mp huDB).2 hB
            have h2 := codeEntropy_union_le_add_card hk hM hq G (A ∪ B) {u}
            have hsdiff : ({u} \ (A ∪ B)).card = 1 := by
              rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hu_not)]
              simp
            rw [h1] at huM
            have h3 := codeEntropy_union_le_add_card hk hM hq G A B
            have hBdiff : (B \ A).card = B.card := by
              rw [Finset.sdiff_eq_self_of_disjoint hB_disj.symm]
            rw [hsdiff] at h2
            rw [hBdiff] at h3
            push_cast
            linarith
          have hk_le : k ≤ A.card - l + B.card + 1 := by
            have hdiv : (k : ℝ) ≤ ((A.card - l + B.card + 1 : ℕ) : ℝ) := by
              have h1 : M * (k : ℝ) ≤ ((A.card - l + B.card + 1 : ℕ) : ℝ) * M := by
                have := mul_le_mul_of_nonneg_right hbound_M hkR.le
                have hsimp : ((A.card - l + B.card + 1 : ℕ) : ℝ) * (M / k) * k =
                    ((A.card - l + B.card + 1 : ℕ) : ℝ) * M := by field_simp [hkR.ne']
                linarith
              nlinarith
            exact_mod_cast hdiv
          have hl_ge : ⌈(k : ℚ) / r⌉₊ - 1 ≤ l := by
            have hkr : k ≤ (l + 1) * r := by
              have h1 : A.card - l ≤ l * r := by
                have hmul : l * (r + 1) = l * r + l := by ring
                omega
              have h2 : B.card + 1 ≤ r := by omega
              calc k ≤ A.card - l + B.card + 1 := hk_le
                _ ≤ l * r + r := by omega
                _ = (l + 1) * r := by ring
            have hceil : ⌈(k : ℚ) / r⌉₊ ≤ l + 1 := by
              refine Nat.ceil_le.mpr ?_
              have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
              refine (div_le_iff₀ hrQ).mpr ?_
              exact_mod_cast hkr
            omega
          refine ⟨A ∪ B, hBlt, by omega⟩
    exact hrem (n - A.card) l A rfl
  have h0lt : codeEntropy M G ∅ < M := by
    have : codeEntropy M G ∅ ≤ 0 := by simpa using codeEntropy_le_card hk hM hq G ∅
    linarith
  exact hbuild 0 ∅ h0lt (by simp) (by simpa using (show codeEntropy M G ∅ ≤ 0 by
    simpa using codeEntropy_le_card hk hM hq G ∅)) (by simp)

theorem prove_claim_4 : claim_4 := by
  intro k n r M α _ _ hk hn hr hM hq G _ hfull hloc
  obtain ⟨S, hSlt, hScard⟩ := exists_low_entropy_set hk hr hM hq G hfull hloc
  have hd : codeDistance M G ≤ n - S.card := codeDistance_le_of_exists M G S hSlt
  have hSn : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [int_ceil_eq_nat_ceil]
  omega

-- =========================================================================
-- Claim 2: Theorem 1 (`theo:LRC`) — REFUTED at k = 8, n = 16, r = 3
-- =========================================================================

/-- Theorem 1 (`theo:LRC`): as printed, for every `k ≥ 2` and `n ≥ k`, there exist
    (k, n-k, r) LRCs with `r = log_2(k)` and distance `d_LRC = n - (1 + δ_k) k + 1`,
    where `δ_k = 1 / log_2(k) - 1 / k`. (Base-2 logarithm matches binary entropy `H_2`.) -/
def claim_2 : Prop :=
  ∀ (k n : ℕ), 2 ≤ k → k ≤ n →
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : 2 ≤ Fintype.card α)
      (G : (Fin k → α) → (Fin n → α)) (M : ℝ) (r : ℕ),
      0 < M ∧
      (r : ℝ) = Real.logb 2 k ∧
      (∀ i, codeEntropy M G {i} = M / k) ∧
      codeEntropy M G Finset.univ = M ∧
      hasUniformLocality G r ∧
      (codeDistance M G : ℝ) = (n : ℝ) - (1 + (1 / Real.logb 2 k - 1 / (k : ℝ))) * k + 1

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨α, _, _, hq, G, M, r, hM, hlog, hblk, hfull, hloc, hdist⟩ := h 8 16 (by norm_num) (by norm_num)
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hr3 : r = 3 := by
    have : (r : ℝ) = 3 := by simpa [hlog8] using hlog
    exact_mod_cast this
  subst hr3
  have hbound : (codeDistance M G : ℤ) ≤ (16 : ℤ) - ⌈(8 : ℚ) / 3⌉ - 8 + 2 :=
    prove_claim_4 8 16 3 M α (by norm_num) (by norm_num) (by norm_num) hM hq G hblk hfull hloc
  have hceil : ⌈(8 : ℚ) / 3⌉ = 3 := by
    apply le_antisymm
    · exact Int.ceil_le.mpr (by norm_num)
    · by_contra hlt
      have hle : ⌈(8 : ℚ) / 3⌉ ≤ 2 := by omega
      have : (8 : ℚ) / 3 ≤ 2 := le_trans (Int.le_ceil _) (by exact_mod_cast hle)
      norm_num at this
  rw [hceil] at hbound
  have hd_le : (codeDistance M G : ℝ) ≤ 7 := by exact_mod_cast (show (codeDistance M G : ℤ) ≤ 7 by omega)
  have hd_eq : (codeDistance M G : ℝ) = 22 / 3 := by
    rw [hdist]
    norm_num [hlog8]
  linarith

-- =========================================================================
-- Claim 3: Corollary 1 (Asymptotic ratio d_LRC / d_MDS → 1)
-- =========================================================================

/-- Corollary 1: For fixed code rate `R = k / n ∈ (0, 1)`, `lim_{k → ∞} d_LRC / d_MDS = 1`. -/
def claim_3 : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    Filter.Tendsto
      (fun k : ℕ =>
        let n : ℝ := (k : ℝ) / R
        let delta : ℝ := 1 / Real.logb 2 (k : ℝ) - 1 / (k : ℝ)
        let d_lrc : ℝ := n - (1 + delta) * (k : ℝ) + 1
        let d_mds : ℝ := n - (k : ℝ) + 1
        d_lrc / d_mds)
      Filter.atTop (nhds 1)

theorem prove_claim_3 : claim_3 := by
  intro R hR0 hR1
  have hc : 0 < 1 / R - 1 := by
    have : 1 < 1 / R := (one_lt_div hR0).mpr hR1
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_k : Filter.Tendsto (fun k : ℕ => (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ht_log : Filter.Tendsto (fun k : ℕ => Real.logb 2 (k : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ) / Real.log 2) Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp ht_k).atTop_div_const hlog2
    simpa [Real.logb] using h1
  have ht_inv_log : Filter.Tendsto (fun k : ℕ => 1 / Real.logb 2 (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_log
  have ht_inv_k : Filter.Tendsto (fun k : ℕ => 1 / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_k
  have ht_num : Filter.Tendsto (fun k : ℕ => (1 / R - 1) - 1 / Real.logb 2 (k : ℝ) + 2 / (k : ℝ))
      Filter.atTop (nhds (1 / R - 1)) := by
    have h2 : Filter.Tendsto (fun k : ℕ => 2 / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ht_k
    simpa using ((tendsto_const_nhds.sub ht_inv_log).add h2)
  have ht_den : Filter.Tendsto (fun k : ℕ => (1 / R - 1) + 1 / (k : ℝ))
      Filter.atTop (nhds (1 / R - 1)) := by
    simpa using (tendsto_const_nhds.add ht_inv_k)
  have ht_quot : Filter.Tendsto
      (fun k : ℕ => ((1 / R - 1) - 1 / Real.logb 2 (k : ℝ) + 2 / (k : ℝ)) /
                    ((1 / R - 1) + 1 / (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hdiv := ht_num.div ht_den hc.ne'
    rw [div_self hc.ne'] at hdiv
    exact hdiv
  refine ht_quot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ne : (1 / R - 1) + 1 / (k : ℝ) ≠ 0 := by positivity
  have hdm_ne : (k : ℝ) / R - (k : ℝ) + 1 ≠ 0 := by
    have : (k : ℝ) / R - (k : ℝ) = (k : ℝ) * (1 / R - 1) := by ring
    linarith [mul_pos hkR hc]
  dsimp only
  field_simp [hkR.ne', hR0.ne', hden_ne, hdm_ne]
  ring

-- =========================================================================
-- Core Achievability Lemma (Part 1 of Theorem 4, used in Corollary 2 & Theorem 3)
-- =========================================================================

/-- Multilinear nonvanishing (Combinatorial Nullstellensatz for bounded individual degree). -/
private lemma mvPoly_exists_ne_zero {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] (P : MvPolynomial σ F) (hP : P ≠ 0)
    (hdeg : ∀ i : σ, P.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, MvPolynomial.eval a P ≠ 0 := by
  classical
  have haux : ∀ (m : ℕ) (P : MvPolynomial (Fin m) F), P ≠ 0 →
      (∀ i : Fin m, P.degreeOf i < Fintype.card F) →
      ∃ a : Fin m → F, MvPolynomial.eval a P ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP _
      refine ⟨Fin.elim0, ?_⟩
      intro hev
      apply hP
      have hsurj : Function.Surjective (MvPolynomial.C : F →+* MvPolynomial (Fin 0) F) := by
        intro q
        refine MvPolynomial.induction_on (motive := fun q => ∃ c : F, MvPolynomial.C c = q) q
          (fun c => ⟨c, rfl⟩) ?_ ?_
        · intro p₁ p₂ h₁ h₂
          obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
          exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
        · intro p i _; exact Fin.elim0 i
      obtain ⟨c, rfl⟩ := hsurj P
      simp [MvPolynomial.eval_C] at hev
      simp [hev]
    | succ m ih =>
      intro P hP hdeg
      let Q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P
      have hQne : Q ≠ 0 := by
        intro hQ0; apply hP
        exact (MvPolynomial.finSuccEquiv F m).injective (by simpa [Q] using hQ0)
      have hcoeff_eq : ∀ (p : MvPolynomial (Fin (m + 1)) F) (i : ℕ) (t : Fin m →₀ ℕ),
          ((MvPolynomial.finSuccEquiv F m p).coeff i).coeff t = p.coeff (t.cons i) := by
        intro p
        refine MvPolynomial.induction_on
          (motive := fun p => ∀ (i : ℕ) (t : Fin m →₀ ℕ),
            ((MvPolynomial.finSuccEquiv F m p).coeff i).coeff t = p.coeff (t.cons i))
          p ?_ ?_ ?_
        · intro c i t
          simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
            Polynomial.coeff_C, MvPolynomial.coeff_C]
          by_cases hi : i = 0
          · subst i
            by_cases ht : t = 0
            · subst t; simp
            · have hne : t.cons 0 ≠ 0 := fun h => ht (by
                ext u
                have hu := congrArg (fun f => f u.succ) h
                simpa using hu)
              simp only [RingHom.comp_apply, Polynomial.coeff_C_zero, MvPolynomial.coeff_C,
                if_neg (Ne.symm ht), if_neg hne.symm]
          · have hne : t.cons i ≠ 0 := fun h => hi (by
              have h0 := congrArg (fun f => f 0) h
              simpa using h0)
            simp [Polynomial.coeff_C, hi, hne.symm]
        · intro p₁ p₂ ih₁ ih₂ i t
          simp [map_add, Polynomial.coeff_add, ih₁, ih₂]
        · intro p j ihp i t
          rw [map_mul, MvPolynomial.coeff_mul_X']
          refine Fin.cases ?_ (fun j' => ?_) j
          · rw [MvPolynomial.finSuccEquiv_X_zero]
            by_cases hi : i = 0
            · subst i
              have hns : ¬ Finsupp.single (0 : Fin (m + 1)) 1 ≤ t.cons 0 := fun h => by
                have := h 0; simp at this
              simp [Polynomial.coeff_mul_X_zero, hns]
            · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
              rw [Polynomial.coeff_mul_X]
              have hs : (0 : Fin (m + 1)) ∈ (t.cons (i' + 1)).support := by
                simp [Finsupp.mem_support_iff]
              simp only [hs, ite_true, ihp]
              exact congrArg p.coeff (Finsupp.ext fun u => Fin.cases (by simp) (fun _ => by simp) u)
          · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_mul_C, MvPolynomial.coeff_mul_X']
            by_cases ht : j' ∈ t.support
            · have hs : j'.succ ∈ (t.cons i).support := by
                simpa [Finsupp.mem_support_iff] using ht
              simp only [ht, hs, ite_true, ihp]
              exact congrArg p.coeff (Finsupp.ext fun u => Fin.cases (by simp) (fun u' => by
                by_cases hu : u' = j'
                · subst u'; simp
                · simp [hu]) u)
            · have hns : j'.succ ∉ (t.cons i).support := by
                simpa [Finsupp.mem_support_iff] using ht
              simp only [ht, hns, ite_false, MvPolynomial.coeff_zero]
      let d := Q.natDegree
      have hcoeff_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
      have hd_lt : d < Fintype.card F := by
        have hcoeff_supp : ∃ t : Fin m →₀ ℕ, (Q.coeff d).coeff t ≠ 0 := by
          by_contra hno; push Not at hno
          exact hcoeff_ne (MvPolynomial.ext _ _ fun t => by simpa using hno t)
        obtain ⟨t, ht⟩ := hcoeff_supp
        let s : Fin (m + 1) →₀ ℕ := t.cons d
        have hs_ne : P.coeff s ≠ 0 := by
          rwa [hcoeff_eq P d t] at ht
        have hs_mem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs_ne
        have hle : d ≤ P.degreeOf 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          have := Finset.le_sup (f := fun u => u 0) hs_mem
          simpa [s] using this
        exact lt_of_le_of_lt hle (hdeg 0)
      have hcoeff_deg : ∀ j : Fin m, (Q.coeff d).degreeOf j < Fintype.card F := by
        intro j
        have hle : (Q.coeff d).degreeOf j ≤ P.degreeOf j.succ := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun t ht => ?_
          have htne : (Q.coeff d).coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
          let s : Fin (m + 1) →₀ ℕ := t.cons d
          have hs_ne : P.coeff s ≠ 0 := by
            rwa [← hcoeff_eq P d t]
          have hs_mem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs_ne
          have := Finset.le_sup (f := fun u => u j.succ) hs_mem
          rw [← MvPolynomial.degreeOf_eq_sup] at this
          simpa [s] using this
        exact lt_of_le_of_lt hle (hdeg j.succ)
      obtain ⟨a, ha⟩ := ih (Q.coeff d) hcoeff_ne hcoeff_deg
      let q : Polynomial F := Q.map (MvPolynomial.eval a)
      have hq_ne : q ≠ 0 := by
        intro hq0
        have := congrArg (fun p : Polynomial F => p.coeff d) hq0
        simp [q, Polynomial.coeff_map, ha] at this
      have hq_deg : q.natDegree ≤ d := Polynomial.natDegree_map_le
      have hnot_all : ∃ b : F, q.eval b ≠ 0 := by
        by_contra hall
        push Not at hall
        have hroots : (Finset.univ : Finset F) ⊆ q.roots.toFinset := by
          intro b _
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hall b))
        have hcard : Fintype.card F ≤ q.roots.card :=
          le_trans (by simpa using Finset.card_le_card hroots) (Multiset.toFinset_card_le _)
        have hle := q.card_roots'
        omega
      obtain ⟨b, hb⟩ := hnot_all
      refine ⟨Fin.cons b a, ?_⟩
      have hev : MvPolynomial.eval (Fin.cons b a) P = q.eval b := by
        refine MvPolynomial.induction_on
          (motive := fun p => MvPolynomial.eval (Fin.cons b a) p =
            ((MvPolynomial.finSuccEquiv F m p).map (MvPolynomial.eval a)).eval b) P ?_ ?_ ?_
        · intro c; simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
        · intro p₁ p₂ ih₁ ih₂; simp [map_add, ih₁, ih₂]
        · intro p j ihp; simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ihp]
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.eval_X]
          · simp [MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.eval_X]
      rw [hev]
      exact hb
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) F := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := by
    intro h0; apply hP
    have := congrArg (MvPolynomial.rename e.symm) h0
    simpa [P', MvPolynomial.rename_rename] using this
  have hdeg' : ∀ j : Fin (Fintype.card σ), P'.degreeOf j < Fintype.card F := by
    intro j
    have heq : P'.degreeOf j = P.degreeOf (e.symm j) := by
      have he : e (e.symm j) = j := e.apply_symm_apply j
      calc P'.degreeOf j = (MvPolynomial.rename e P).degreeOf (e (e.symm j)) := by rw [he]
        _ = P.degreeOf (e.symm j) := MvPolynomial.degreeOf_rename_of_injective e.injective (e.symm j)
    rw [heq]
    exact hdeg (e.symm j)
  obtain ⟨a', ha'⟩ := haux (Fintype.card σ) P' hP' hdeg'
  refine ⟨fun i => a' (e i), ?_⟩
  rw [MvPolynomial.eval_rename] at ha'
  exact ha'

/-- Key cut-counting inequality for non-overlapping (r+1)-groups. -/
private lemma min_sum_ge_k {g r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (a : Fin g → ℕ) (ha_le : ∀ j, a j ≤ r + 1)
    (hsum : k + ⌈(k : ℚ) / r⌉₊ - 1 ≤ ∑ j : Fin g, a j) :
    k ≤ ∑ j : Fin g, min (a j) r := by
  by_contra hlt
  push Not at hlt
  let full := Finset.univ.filter (fun j : Fin g => a j = r + 1)
  have hfull_mul : full.card * r ≤ ∑ j : Fin g, min (a j) r := by
    calc full.card * r = ∑ j ∈ full, r := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ full, min (a j) r := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := (Finset.mem_filter.mp hj).2
          omega
      _ ≤ ∑ j : Fin g, min (a j) r :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hpos : 0 < ⌈(k : ℚ) / r⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hfull_le : full.card ≤ ⌈(k : ℚ) / r⌉₊ - 1 := by
    have hmul : full.card * r ≤ k - 1 := by omega
    by_contra hgt
    have hge : ⌈(k : ℚ) / r⌉₊ ≤ full.card := by omega
    have hkr : (k : ℚ) / r ≤ (full.card : ℚ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hge)
    have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
    have hkmul : k ≤ full.card * r := by
      exact_mod_cast (div_le_iff₀ hrQ).mp hkr
    omega
  have hdecomp : ∑ j : Fin g, a j ≤ (∑ j : Fin g, min (a j) r) + full.card := by
    rw [show full.card = ∑ j : Fin g, (if a j = r + 1 then 1 else 0) by
          simp [full, Finset.sum_ite]]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := ha_le j
    by_cases hj : a j = r + 1
    · rw [if_pos hj, hj]; simp
    · rw [if_neg hj, add_zero]; exact Nat.le_min.mpr ⟨le_rfl, by omega⟩
  omega

/-- Achievability: helper showing `degreeOf v` of a matrix determinant is at most `1`
    when `v` occurs in at most one column, linearly. -/
private lemma degreeOf_det_le_one {σ F : Type*} [DecidableEq σ] [CommRing F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial σ F)) (v : σ)
    (hsingle : ∀ p₁ p₂ : Fin k, p₁ ≠ p₂ →
      (∀ i, (M i p₁).degreeOf v = 0) ∨ (∀ i, (M i p₂).degreeOf v = 0))
    (hlin : ∀ i p, (M i p).degreeOf v ≤ 1) :
    M.det.degreeOf v ≤ 1 := by
  rw [Matrix.det_apply]
  refine le_trans (MvPolynomial.degreeOf_sum_le v _ _) (Finset.sup_le fun π _ => ?_)
  have hmul : (Equiv.Perm.sign π • ∏ p : Fin k, M (π p) p) =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ F) * ∏ p : Fin k, M (π p) p := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [hmul]
  refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  have hunit : (((Equiv.Perm.sign π : ℤ) : MvPolynomial σ F)).degreeOf v = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · simpa [h] using MvPolynomial.degreeOf_C_eq_zero v (1 : F)
    · simpa [h, MvPolynomial.degreeOf_neg] using MvPolynomial.degreeOf_C_eq_zero v (1 : F)
  rw [hunit, zero_add]
  by_cases hex : ∃ p₀ : Fin k, ∃ i₀ : Fin k, (M i₀ p₀).degreeOf v ≠ 0
  · obtain ⟨p₀, i₀, hne⟩ := hex
    have hother : ∀ p : Fin k, p ≠ p₀ → ∀ i : Fin k, (M i p).degreeOf v = 0 := by
      intro p hp
      rcases hsingle p p₀ hp with h1 | h2
      · exact h1
      · exact absurd (h2 i₀) hne
    have hprod_le : (∏ p : Fin k, M (π p) p).degreeOf v ≤
        ∑ p : Fin k, (M (π p) p).degreeOf v := MvPolynomial.degreeOf_prod_le v _ _
    have hsum_le : ∑ p : Fin k, (M (π p) p).degreeOf v ≤ 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have h0 : ∑ p ∈ Finset.univ.erase p₀, (M (π p) p).degreeOf v = 0 :=
        Finset.sum_eq_zero fun p hp => hother p (Finset.ne_of_mem_erase hp) (π p)
      rw [h0, add_zero]
      exact hlin (π p₀) p₀
    exact le_trans hprod_le hsum_le
  · push Not at hex
    have hprod_le : (∏ p : Fin k, M (π p) p).degreeOf v ≤
        ∑ p : Fin k, (M (π p) p).degreeOf v := MvPolynomial.degreeOf_prod_le v _ _
    have h0 : ∑ p : Fin k, (M (π p) p).degreeOf v = 0 :=
      Finset.sum_eq_zero fun p _ => hex p (π p)
    omega

/-- Achievability theorem (Part 1 of Theorem 4): whenever (r+1) ∣ n, `1 ≤ k`, `1 ≤ r`,
    `k ≤ r * (n / (r+1))`, and `Nat.choose n (k + ⌈k/r⌉ - 1) < |F|`, there exists a linear
    (k, n-k) code over `F` with non-overlapping (r+1)-groups and optimal distance
    `d = n - ⌈k/r⌉ - k + 2`. -/
private lemma exists_optimal_lrc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hdvd : (r + 1) ∣ n)
    (hkr : k ≤ r * (n / (r + 1)))
    (hF : Nat.choose n (k + ⌈(k : ℚ) / r⌉₊ - 1) < Fintype.card F) :
    ∃ (Mmat : Matrix (Fin k) (Fin n) F),
      (∀ j : Fin n, ∃ i : Fin k, Mmat i j ≠ 0) ∧
      (∀ D : Finset (Fin n), k + ⌈(k : ℚ) / r⌉₊ - 1 ≤ D.card →
        Function.Injective (proj D (linEncode Mmat))) ∧
      (∀ (j : Fin (n / (r + 1))),
        ∑ s : Fin (r + 1), Mmat.col ⟨j.val * (r + 1) + s.val, by
          have hn : n / (r + 1) * (r + 1) = n := Nat.div_mul_cancel hdvd
          have hj := j.isLt; have hs := s.isLt; nlinarith⟩ = 0) := by
  classical
  let g : ℕ := n / (r + 1)
  have hng : g * (r + 1) = n := Nat.div_mul_cancel hdvd
  let t : ℕ := k + ⌈(k : ℚ) / r⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈(k : ℚ) / r⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hg_pos : 1 ≤ g := by
    by_contra h0; push Not at h0
    have hg0 : g = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp h0)
    have hkr0 : k ≤ 0 := by change k ≤ r * g at hkr; rw [hg0, mul_zero] at hkr; exact hkr
    omega
  have ht_ge_k : k ≤ t := by omega
  have ht_lt_n : t < n := by
    have hceil_le : ⌈(k : ℚ) / r⌉₊ ≤ g := by
      refine Nat.ceil_le.mpr ?_
      have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
      refine (div_le_iff₀ hrQ).mpr ?_
      have hkr' : k ≤ g * r := by rwa [mul_comm] at hkr
      exact_mod_cast hkr'
    have hng' : g * (r + 1) = g * r + g := by ring
    have hkr' : k ≤ g * r := by rwa [mul_comm] at hkr
    omega
  -- Variable type: (group j : Fin g, local systematic slot s : Fin r, row i : Fin k).
  let σ := Fin g × Fin r × Fin k
  let symCol (j : Fin g) (s : Fin (r + 1)) (i : Fin k) : MvPolynomial σ F :=
    if h : s.val < r then MvPolynomial.X (j, ⟨s.val, h⟩, i)
    else - ∑ m : Fin r, MvPolynomial.X (j, m, i)
  let evalMat (a : σ → F) : Matrix (Fin k) (Fin n) F := fun i col =>
    let j : Fin g := ⟨col.val / (r + 1), Nat.div_lt_of_lt_mul (by
      have := col.isLt; nlinarith)⟩
    let s : Fin (r + 1) := ⟨col.val % (r + 1), Nat.mod_lt _ (by omega)⟩
    MvPolynomial.eval a (symCol j s i)
  -- For every D of card t, pick k columns B ⊆ D with at most r columns in each group.
  have hex_poly : ∀ D : Finset (Fin n), D.card = t →
      ∃ P : MvPolynomial σ F, P ≠ 0 ∧ (∀ v : σ, P.degreeOf v ≤ 1) ∧
        ∀ a : σ → F, MvPolynomial.eval a P ≠ 0 →
          Function.Injective (proj D (linEncode (evalMat a))) := by
    intro D hDcard
    let grpOf (col : Fin n) : Fin g :=
      ⟨col.val / (r + 1), Nat.div_lt_of_lt_mul (by have := col.isLt; nlinarith)⟩
    let slotOf (col : Fin n) : Fin (r + 1) :=
      ⟨col.val % (r + 1), Nat.mod_lt _ (by omega)⟩
    let Dgrp (j : Fin g) : Finset (Fin n) := D.filter (fun col => grpOf col = j)
    have hDgrp_le : ∀ j : Fin g, (Dgrp j).card ≤ r + 1 := by
      intro j
      calc (Dgrp j).card
          = ((Dgrp j).image slotOf).card := by
            symm
            rw [Finset.card_image_of_injOn]
            intro c₁ hc₁ c₂ hc₂ hseq
            have hg1 : grpOf c₁ = j := (Finset.mem_filter.mp hc₁).2
            have hg2 : grpOf c₂ = j := (Finset.mem_filter.mp hc₂).2
            apply Fin.ext
            have h1 := Nat.div_add_mod c₁.val (r + 1)
            have h2 := Nat.div_add_mod c₂.val (r + 1)
            have hd : c₁.val / (r + 1) = c₂.val / (r + 1) := congrArg Fin.val (hg1.trans hg2.symm)
            have hm : c₁.val % (r + 1) = c₂.val % (r + 1) := congrArg Fin.val hseq
            rw [← h1, ← h2, hd, hm]
        _ ≤ Fintype.card (Fin (r + 1)) := Finset.card_le_univ _
        _ = r + 1 := Fintype.card_fin _
    have hDsum : ∑ j : Fin g, (Dgrp j).card = t := by
      have := Finset.card_eq_sum_card_fiberwise
        (s := D) (t := (Finset.univ : Finset (Fin g))) (f := grpOf)
        (fun _ _ => Finset.mem_univ _)
      rw [← this, hDcard]
    have hmin_ge : k ≤ ∑ j : Fin g, min (Dgrp j).card r :=
      min_sum_ge_k hk hr (fun j => (Dgrp j).card) hDgrp_le (by rw [hDsum])
    -- Shrink each Dgrp j to size min |Dgrp j| r, union has card ≥ k, then pick subset B of card k.
    have hex_trim : ∀ j : Fin g, ∃ T : Finset (Fin n), T ⊆ Dgrp j ∧ T.card = min (Dgrp j).card r :=
      fun j => Finset.exists_subset_card_eq (Nat.min_le_left _ _)
    choose T hTsub hTcard using hex_trim
    let U : Finset (Fin n) := Finset.univ.biUnion T
    have hUdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin g))) T := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ => hne ?_
      exact ((Finset.mem_filter.mp (hTsub j₁ hc₁)).2).symm.trans
        (Finset.mem_filter.mp (hTsub j₂ hc₂)).2
    have hUcard : k ≤ U.card := by
      rw [Finset.card_biUnion hUdisj]
      simpa [hTcard] using hmin_ge
    obtain ⟨B, hBU, hBcard⟩ := Finset.exists_subset_card_eq hUcard
    have hBD : B ⊆ D := fun c hc => by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hBU hc)
      exact (Finset.mem_filter.mp (hTsub j hj)).1
    have hBgrp_le : ∀ j : Fin g, (B.filter (fun c => grpOf c = j)).card ≤ r := by
      intro j
      have hsub : B.filter (fun c => grpOf c = j) ⊆ T j := fun c hc => by
        obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp (hBU (Finset.mem_filter.mp hc).1)
        have heq : j' = j := ((Finset.mem_filter.mp (hTsub j' hj')).2).symm.trans
          (Finset.mem_filter.mp hc).2
        exact heq ▸ hj'
      calc (B.filter (fun c => grpOf c = j)).card ≤ (T j).card := Finset.card_le_card hsub
        _ = min (Dgrp j).card r := hTcard j
        _ ≤ r := Nat.min_le_right _ _
    let bEquiv : Fin k ≃ B := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
    let bCol : Fin k → Fin n := fun p => (bEquiv p).val
    have hb_inj : Function.Injective bCol := fun p₁ p₂ h =>
      bEquiv.injective (Subtype.ext h)
    let Mpoly : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
      fun i p => symCol (grpOf (bCol p)) (slotOf (bCol p)) i
    let P : MvPolynomial σ F := Mpoly.det
    -- Part A: P ≠ 0 via explicit 0/1/-1 assignment.
    have hPne : P ≠ 0 := by
      -- For each group j, if the parity column (slot = r) is in B, pick an unused slot miss j : Fin r.
      have hex_miss : ∀ j : Fin g,
          ∃ m : Fin r, (∃ c ∈ B, grpOf c = j ∧ (slotOf c).val = r) →
            ∀ c ∈ B, grpOf c = j → slotOf c ≠ ⟨m.val, by omega⟩ := by
        intro j
        by_cases hpar : ∃ c ∈ B, grpOf c = j ∧ (slotOf c).val = r
        · obtain ⟨cp, hcpB, hcpg, hcps⟩ := hpar
          let used : Finset (Fin r) := Finset.univ.filter (fun m : Fin r =>
            ∃ c ∈ B, grpOf c = j ∧ (slotOf c).val = m.val)
          have hlt_r : used.card < r := by
            let f : Fin r → Fin n := fun m =>
              ⟨j.val * (r + 1) + m.val, by have := j.isLt; have := m.isLt; nlinarith⟩
            have hle_u : used.card ≤ ((B.filter (fun c => grpOf c = j)).erase cp).card := by
              refine Finset.card_le_card_of_injOn f ?_ ?_
              · intro m hm
                obtain ⟨c, hcB, hcg, hcs⟩ := (Finset.mem_filter.mp hm).2
                have hceq : c = f m := by
                  apply Fin.ext
                  have hdiv := Nat.div_add_mod c.val (r + 1)
                  have hd : c.val / (r + 1) = j.val := congrArg Fin.val hcg
                  change c.val = j.val * (r + 1) + m.val
                  have hm' : c.val % (r + 1) = m.val := hcs
                  rw [hd, hm'] at hdiv; linarith
                rw [← hceq]
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_filter.mpr ⟨hcB, hcg⟩⟩
                subst heq; have := m.isLt; omega
              · intro m₁ _ m₂ _ heq
                apply Fin.ext; have := congrArg Fin.val heq; simp only [f] at this; omega
            have hcp_mem : cp ∈ B.filter (fun c => grpOf c = j) := Finset.mem_filter.mpr ⟨hcpB, hcpg⟩
            have := Finset.card_erase_of_mem hcp_mem
            have := hBgrp_le j
            omega
          obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by simpa [Fintype.card_fin] using hlt_r : used.card < (Finset.univ : Finset (Fin r)).card)
          exact ⟨m, fun _ c hcB hcg hcs => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, c, hcB, hcg, congrArg Fin.val hcs⟩)⟩
        · exact ⟨⟨0, by omega⟩, fun hy => absurd hy hpar⟩
      choose miss hmiss using hex_miss
      let a₀ : σ → F := fun ⟨j, m, i⟩ =>
        if grpOf (bCol i) = j ∧ (slotOf (bCol i)).val = m.val then 1
        else if m = miss j ∧ grpOf (bCol i) = j ∧ (slotOf (bCol i)).val = r then -1
        else 0
      let M₀ : Matrix (Fin k) (Fin k) F := Mpoly.map (MvPolynomial.eval a₀)
      have hM0_apply : ∀ i p, M₀ i p = MvPolynomial.eval a₀ (Mpoly i p) := fun _ _ => rfl
      have hM0_sys : ∀ i p : Fin k, (slotOf (bCol p)).val < r →
          M₀ i p = if i = p then 1 else 0 := by
        intro i p hlt
        rw [hM0_apply]
        simp only [Mpoly, symCol, dif_pos hlt, MvPolynomial.eval_X]
        by_cases hip : i = p
        · subst i; simp [a₀]
        · rw [if_neg hip]
          have h1 : ¬ (grpOf (bCol i) = grpOf (bCol p) ∧
              (slotOf (bCol i)).val = (slotOf (bCol p)).val) := by
            rintro ⟨hg, hm⟩; apply hip; apply hb_inj; apply Fin.ext
            have hi_d := Nat.div_add_mod (bCol i).val (r + 1)
            have hp_d := Nat.div_add_mod (bCol p).val (r + 1)
            have hd' : (bCol i).val / (r + 1) = (bCol p).val / (r + 1) := congrArg Fin.val hg
            have hm' : (bCol i).val % (r + 1) = (bCol p).val % (r + 1) := hm
            rw [hd', hm'] at hi_d; omega
          have h2 : ¬ ((⟨(slotOf (bCol p)).val, hlt⟩ : Fin r) = miss (grpOf (bCol p)) ∧
              grpOf (bCol i) = grpOf (bCol p) ∧ (slotOf (bCol i)).val = r) := by
            rintro ⟨hm, hg, hr_eq⟩
            have hpar : ∃ c ∈ B, grpOf c = grpOf (bCol p) ∧ (slotOf c).val = r :=
              ⟨bCol i, (bEquiv i).property, hg, hr_eq⟩
            have hne := hmiss (grpOf (bCol p)) hpar (bCol p) (bEquiv p).property rfl
            apply hne; apply Fin.ext; simpa using congrArg Fin.val hm
          show a₀ (grpOf (bCol p), ⟨(slotOf (bCol p)).val, hlt⟩, i) = 0
          simp only [a₀, h1, h2, ite_false]
      have hM0_par : ∀ i p : Fin k, (slotOf (bCol p)).val = r →
          M₀ i p = if i = p then 1
                   else if grpOf (bCol i) = grpOf (bCol p) ∧ (slotOf (bCol i)).val < r then -1
                   else 0 := by
        intro i p hpar_p
        rw [hM0_apply]
        simp only [Mpoly, symCol, hpar_p, lt_self_iff_false, dite_false,
          map_neg, map_sum, MvPolynomial.eval_X]
        by_cases hip : i = p
        · subst i
          rw [if_pos rfl]
          have hsum_eq : ∑ m : Fin r, a₀ (grpOf (bCol p), m, p) = -1 := by
            rw [Finset.sum_eq_single (miss (grpOf (bCol p)))]
            · have hm_lt := (miss (grpOf (bCol p))).isLt
              simp [a₀, hpar_p, Nat.ne_of_gt hm_lt]
            · intro m _ hm
              have hm_lt := m.isLt
              simp [a₀, hpar_p, hm, Nat.ne_of_gt hm_lt]
            · simp
          rw [hsum_eq, neg_neg]
        · rw [if_neg hip]
          by_cases hsys : grpOf (bCol i) = grpOf (bCol p) ∧ (slotOf (bCol i)).val < r
          · rw [if_pos hsys]
            let mi : Fin r := ⟨(slotOf (bCol i)).val, hsys.2⟩
            have hsum_eq : ∑ m : Fin r, a₀ (grpOf (bCol p), m, i) = 1 := by
              rw [Finset.sum_eq_single mi]
              · simp [a₀, mi, hsys.1]
              · intro m _ hm
                have hne_val : (slotOf (bCol i)).val ≠ m.val := fun he => hm (Fin.ext he.symm)
                have hne_r : (slotOf (bCol i)).val ≠ r := Nat.ne_of_lt hsys.2
                simp [a₀, hne_val, hne_r]
              · simp
            rw [hsum_eq]
          · rw [if_neg hsys]
            have hsum0 : ∑ m : Fin r, a₀ (grpOf (bCol p), m, i) = 0 := by
              refine Finset.sum_eq_zero fun m _ => ?_
              have h1 : ¬ (grpOf (bCol i) = grpOf (bCol p) ∧ (slotOf (bCol i)).val = m.val) := by
                rintro ⟨hg, hm⟩; exact hsys ⟨hg, by rw [hm]; exact m.isLt⟩
              have h2 : ¬ (m = miss (grpOf (bCol p)) ∧ grpOf (bCol i) = grpOf (bCol p) ∧
                  (slotOf (bCol i)).val = r) := by
                rintro ⟨_, hg, hr_i⟩
                apply hip; apply hb_inj; apply Fin.ext
                have hdi := Nat.div_add_mod (bCol i).val (r + 1)
                have hdp := Nat.div_add_mod (bCol p).val (r + 1)
                have hd' : (bCol i).val / (r + 1) = (bCol p).val / (r + 1) := congrArg Fin.val hg
                have hm' : (bCol i).val % (r + 1) = (bCol p).val % (r + 1) := hr_i.trans hpar_p.symm
                rw [hd', hm'] at hdi; omega
              simp only [a₀, h1, h2, ite_false]
            rw [hsum0, neg_zero]
      have hmulVec_inj : ∀ v : Fin k → F, M₀.mulVec v = 0 → v = 0 := by
        intro v hv
        have hpar_zero : ∀ i : Fin k, (slotOf (bCol i)).val = r → v i = 0 := by
          intro i hri
          have hrow := congrFun hv i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          rw [Finset.sum_eq_single i] at hrow
          · rw [hM0_par i i hri, if_pos rfl, one_mul] at hrow; exact hrow
          · intro p _ hp
            by_cases hlt : (slotOf (bCol p)).val < r
            · rw [hM0_sys i p hlt, if_neg hp.symm, zero_mul]
            · have hrp : (slotOf (bCol p)).val = r := by have := (slotOf (bCol p)).isLt; omega
              rw [hM0_par i p hrp, if_neg hp.symm, if_neg (by rintro ⟨_, h⟩; omega), zero_mul]
          · simp
        funext i
        by_cases hri : (slotOf (bCol i)).val = r
        · exact hpar_zero i hri
        · have hrow := congrFun hv i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          rw [Finset.sum_eq_single i] at hrow
          · have hlt : (slotOf (bCol i)).val < r := by have := (slotOf (bCol i)).isLt; omega
            rw [hM0_sys i i hlt, if_pos rfl, one_mul] at hrow; exact hrow
          · intro p _ hp
            by_cases hlt : (slotOf (bCol p)).val < r
            · rw [hM0_sys i p hlt, if_neg hp.symm, zero_mul]
            · have hrp : (slotOf (bCol p)).val = r := by have := (slotOf (bCol p)).isLt; omega
              rw [hpar_zero p hrp, mul_zero]
          · simp
      have hdet_ne : M₀.det ≠ 0 := by
        intro hd0
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
        exact hv_ne (hmulVec_inj v hv0)
      intro hP0
      apply hdet_ne
      have hev : MvPolynomial.eval a₀ P = M₀.det := by
        simpa [P, M₀] using (RingHom.map_det (MvPolynomial.eval a₀) Mpoly)
      rw [← hev, hP0, map_zero]
    -- Part B: P.degreeOf v ≤ 1 via column elimination when both slot s and slot r are in B.
    have hPdeg : ∀ v : σ, P.degreeOf v ≤ 1 := by
      intro ⟨j₀, s₀, i₀⟩
      by_cases hpar : ∃ p₀ : Fin k, grpOf (bCol p₀) = j₀ ∧ (slotOf (bCol p₀)).val = r
      · obtain ⟨p₀, hp₀g, hp₀s⟩ := hpar
        -- Define column operation adding all systematic columns of group j₀ in B to column p₀.
        let syscols : Finset (Fin k) := Finset.univ.filter (fun p =>
          grpOf (bCol p) = j₀ ∧ (slotOf (bCol p)).val < r)
        let Umat : Matrix (Fin k) (Fin k) (MvPolynomial σ F) := fun p q =>
          if p = q then 1 else if q = p₀ ∧ p ∈ syscols then 1 else 0
        have hp₀_not_sys : p₀ ∉ syscols := by
          intro h; have := (Finset.mem_filter.mp h).2.2; omega
        have hUdet : Umat.det = 1 := by
          -- Permute or directly compute det = 1 via Matrix.det_apply!
          rw [Matrix.det_apply]
          have hterm : ∀ π : Equiv.Perm (Fin k),
              π ≠ 1 → ∏ q : Fin k, Umat (π q) q = 0 := by
            intro π hne
            have hex : ∃ q : Fin k, π q ≠ q := by
              by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
            obtain ⟨q, hq⟩ := hex
            by_cases hqp : q = p₀
            · -- Then π q ∈ syscols or 0; if π q ∈ syscols, since π is injective, q' = π⁻¹(q) ≠ q...
              have hq'ne : π.symm q ≠ q := fun heq => hq (by simpa [heq] using π.apply_symm_apply q)
              have hq'ne_p0 : π.symm q ≠ p₀ := by rwa [← hqp]
              refine Finset.prod_eq_zero (Finset.mem_univ (π.symm q)) ?_
              simp [Umat, Equiv.apply_symm_apply, hq'ne.symm, hq'ne_p0]
            · refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
              simp [Umat, hq, hqp]
          rw [Finset.sum_eq_single 1 (fun π _ hne => by simp [hterm π hne]) (by simp)]
          simp [Umat]
        let M' := Mpoly * Umat
        have hdet_eq : M'.det = P := by
          simp [M', P, Matrix.det_mul, hUdet]
        rw [← hdet_eq]
        have hentry : ∀ i q, M' i q =
            if q = p₀ then - ∑ m ∈ Finset.univ.filter (fun m : Fin r =>
              ¬ ∃ p ∈ syscols, (slotOf (bCol p)).val = m.val), MvPolynomial.X (j₀, m, i)
            else Mpoly i q := by
          intro i q
          simp only [M', Matrix.mul_apply, Umat]
          by_cases hqp : q = p₀
          · subst q
            rw [if_pos rfl]
            have hsimp : ∑ p : Fin k, Mpoly i p *
                (if p = p₀ then (1 : MvPolynomial σ F) else if p₀ = p₀ ∧ p ∈ syscols then 1 else 0) =
                Mpoly i p₀ + ∑ p ∈ syscols, Mpoly i p := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
              simp only [if_true, mul_one, true_and]
              congr 1
              rw [show ∑ p ∈ Finset.univ.erase p₀,
                    Mpoly i p * (if p = p₀ then (1 : MvPolynomial σ F) else if p ∈ syscols then 1 else 0) =
                  ∑ p ∈ (Finset.univ.erase p₀).filter (fun p => p ∈ syscols), Mpoly i p by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [if_neg (Finset.ne_of_mem_erase hp)]
                split_ifs <;> simp]
              congr 1; ext p
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun h => h.2, fun hp => ⟨fun he => hp₀_not_sys (by rw [← he]; exact hp), hp⟩⟩
            have hmul_eq : M' i p₀ = ∑ p : Fin k, Mpoly i p *
                (if p = p₀ then (1 : MvPolynomial σ F) else if p₀ = p₀ ∧ p ∈ syscols then 1 else 0) := by
              show (Mpoly * Umat) i p₀ = _
              rw [Matrix.mul_apply]
            change (Mpoly * Umat) i p₀ = _
            rw [show (Mpoly * Umat) i p₀ = M' i p₀ from rfl, hmul_eq, hsimp]
            simp only [Mpoly, symCol, hp₀g, hp₀s, lt_self_iff_false, dite_false]
            have hsum_sys : ∑ p ∈ syscols, symCol (grpOf (bCol p)) (slotOf (bCol p)) i =
                ∑ m ∈ Finset.univ.filter (fun m : Fin r =>
                  ∃ p ∈ syscols, (slotOf (bCol p)).val = m.val), MvPolynomial.X (j₀, m, i) := by
              refine Finset.sum_bij
                (fun p hp => ⟨(slotOf (bCol p)).val, (Finset.mem_filter.mp hp).2.2⟩) ?_ ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, rfl⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                apply hb_inj; apply Fin.ext
                have hd1 : (bCol p₁).val / (r + 1) = j₀.val :=
                  congrArg Fin.val (Finset.mem_filter.mp hp₁).2.1
                have hd2 : (bCol p₂).val / (r + 1) = j₀.val :=
                  congrArg Fin.val (Finset.mem_filter.mp hp₂).2.1
                have hm : (bCol p₁).val % (r + 1) = (bCol p₂).val % (r + 1) :=
                  congrArg Fin.val heq
                have h1 := Nat.div_add_mod (bCol p₁).val (r + 1)
                have h2 := Nat.div_add_mod (bCol p₂).val (r + 1)
                rw [hd1, hm] at h1; rw [hd2] at h2; omega
              · intro m hm
                obtain ⟨p, hp, hpm⟩ := (Finset.mem_filter.mp hm).2
                exact ⟨p, hp, Fin.ext hpm⟩
              · intro p hp
                simp only [symCol, (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2,
                  dite_true]
            rw [hsum_sys]
            have hsplit := Finset.sum_filter_add_sum_filter_not
              (s := (Finset.univ : Finset (Fin r)))
              (p := fun m : Fin r => ∃ p ∈ syscols, (slotOf (bCol p)).val = m.val)
              (f := fun m : Fin r => (MvPolynomial.X (j₀, m, i) : MvPolynomial σ F))
            rw [← hsplit]; ring
          · rw [if_neg hqp]
            change ∑ p : Fin k, Mpoly i p * (if p = q then 1 else if q = p₀ ∧ p ∈ syscols then 1 else 0) = Mpoly i q
            rw [Finset.sum_eq_single q (fun p _ hp => by simp [hp, hqp]) (by simp)]
            simp
        refine degreeOf_det_le_one M' (j₀, s₀, i₀) ?_ ?_
        · intro p₁ p₂ hne
          by_cases hs_in : ∃ p ∈ syscols, (slotOf (bCol p)).val = s₀.val
          · obtain ⟨ps, hps, hpss⟩ := hs_in
            have hnot_other : ∀ q, q ≠ ps → ∀ i, (M' i q).degreeOf (j₀, s₀, i₀) = 0 := by
              intro q hq i
              rw [hentry i q]
              by_cases hqp : q = p₀
              · rw [if_pos hqp, MvPolynomial.degreeOf_neg]
                refine le_antisymm (le_trans (MvPolynomial.degreeOf_sum_le _ _ _)
                  (Finset.sup_le fun m hm => ?_)) (Nat.zero_le _)
                have hne_m : m ≠ s₀ := fun he =>
                  (Finset.mem_filter.mp hm).2 ⟨ps, hps, by rw [he, hpss]⟩
                have hne_v : (j₀, m, i) ≠ (j₀, s₀, i₀) := fun he => hne_m (congrArg (fun x => x.2.1) he)
                rw [MvPolynomial.degreeOf_X_of_ne hne_v.symm]
              · rw [if_neg hqp]
                simp only [Mpoly, symCol]
                by_cases hlt : (slotOf (bCol q)).val < r
                · rw [dif_pos hlt]
                  have hne_v : (grpOf (bCol q), ⟨(slotOf (bCol q)).val, hlt⟩, i) ≠ (j₀, s₀, i₀) := by
                    intro heq; apply hq; apply hb_inj; apply Fin.ext
                    have hg1 : (bCol q).val / (r + 1) = j₀.val :=
                      congrArg (fun x => x.1.val) heq
                    have hg2 : (bCol ps).val / (r + 1) = j₀.val :=
                      congrArg Fin.val (Finset.mem_filter.mp hps).2.1
                    have hm1 : (bCol q).val % (r + 1) = s₀.val :=
                      congrArg (fun x => x.2.1.val) heq
                    have hm2 : (bCol ps).val % (r + 1) = s₀.val := hpss
                    have hdq := Nat.div_add_mod (bCol q).val (r + 1)
                    have hdps := Nat.div_add_mod (bCol ps).val (r + 1)
                    rw [hg1, hm1] at hdq; rw [hg2, hm2] at hdps; omega
                  exact MvPolynomial.degreeOf_X_of_ne hne_v.symm
                · rw [dif_neg hlt, MvPolynomial.degreeOf_neg]
                  have hng : grpOf (bCol q) ≠ j₀ := fun hg => by
                    have hsr : (slotOf (bCol q)).val = r := by have := (slotOf (bCol q)).isLt; omega
                    exact hqp (hb_inj (Fin.ext (by
                      have hdq := Nat.div_add_mod (bCol q).val (r + 1)
                      have hdp := Nat.div_add_mod (bCol p₀).val (r + 1)
                      have hdg : (bCol q).val / (r + 1) = (bCol p₀).val / (r + 1) :=
                        congrArg Fin.val (hg.trans hp₀g.symm)
                      have hdm : (bCol q).val % (r + 1) = (bCol p₀).val % (r + 1) := hsr.trans hp₀s.symm
                      rw [hdg, hdm] at hdq; omega)))
                  refine le_antisymm (le_trans (MvPolynomial.degreeOf_sum_le _ _ _)
                    (Finset.sup_le fun m _ => ?_)) (Nat.zero_le _)
                  have hne_v : (grpOf (bCol q), m, i) ≠ (j₀, s₀, i₀) := fun he => hng (congrArg Prod.fst he)
                  rw [MvPolynomial.degreeOf_X_of_ne hne_v.symm]
            by_cases h1 : p₁ = ps
            · right; exact hnot_other p₂ (fun he => hne (h1.trans he.symm))
            · left; exact hnot_other p₁ h1
          · have hnot_other : ∀ q, q ≠ p₀ → ∀ i, (M' i q).degreeOf (j₀, s₀, i₀) = 0 := by
              intro q hq i
              rw [hentry i q, if_neg hq]
              simp only [Mpoly, symCol]
              by_cases hlt : (slotOf (bCol q)).val < r
              · rw [dif_pos hlt]
                have hne_v : (grpOf (bCol q), ⟨(slotOf (bCol q)).val, hlt⟩, i) ≠ (j₀, s₀, i₀) := by
                  intro heq
                  have hg : grpOf (bCol q) = j₀ := congrArg Prod.fst heq
                  have hm : (slotOf (bCol q)).val = s₀.val := congrArg (fun x => x.2.1.val) heq
                  exact hs_in ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hg, hlt⟩, hm⟩
                exact MvPolynomial.degreeOf_X_of_ne hne_v.symm
              · rw [dif_neg hlt, MvPolynomial.degreeOf_neg]
                have hng : grpOf (bCol q) ≠ j₀ := fun hg => by
                  have hsr : (slotOf (bCol q)).val = r := by have := (slotOf (bCol q)).isLt; omega
                  exact hq (hb_inj (Fin.ext (by
                    have hdq := Nat.div_add_mod (bCol q).val (r + 1)
                    have hdp := Nat.div_add_mod (bCol p₀).val (r + 1)
                    have hdg : (bCol q).val / (r + 1) = (bCol p₀).val / (r + 1) :=
                      congrArg Fin.val (hg.trans hp₀g.symm)
                    have hdm : (bCol q).val % (r + 1) = (bCol p₀).val % (r + 1) := hsr.trans hp₀s.symm
                    rw [hdg, hdm] at hdq; omega)))
                refine le_antisymm (le_trans (MvPolynomial.degreeOf_sum_le _ _ _)
                  (Finset.sup_le fun m _ => ?_)) (Nat.zero_le _)
                have hne_v : (grpOf (bCol q), m, i) ≠ (j₀, s₀, i₀) := fun he => hng (congrArg Prod.fst he)
                rw [MvPolynomial.degreeOf_X_of_ne hne_v.symm]
            by_cases h1 : p₁ = p₀
            · right; exact hnot_other p₂ (fun he => hne (h1.trans he.symm))
            · left; exact hnot_other p₁ h1
        · intro i q
          rw [hentry i q]
          by_cases hqp : q = p₀
          · rw [if_pos hqp, MvPolynomial.degreeOf_neg]
            refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) (Finset.sup_le fun m _ => ?_)
            by_cases he : (j₀, m, i) = (j₀, s₀, i₀)
            · rw [he]; simp [MvPolynomial.degreeOf_X]
            · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm he)]; omega
          · rw [if_neg hqp]
            simp only [Mpoly, symCol]
            by_cases hlt : (slotOf (bCol q)).val < r
            · rw [dif_pos hlt]
              by_cases he : (grpOf (bCol q), ⟨(slotOf (bCol q)).val, hlt⟩, i) = (j₀, s₀, i₀)
              · rw [he]; simp [MvPolynomial.degreeOf_X]
              · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm he)]; omega
            · rw [dif_neg hlt, MvPolynomial.degreeOf_neg]
              refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) (Finset.sup_le fun m _ => ?_)
              by_cases he : (grpOf (bCol q), m, i) = (j₀, s₀, i₀)
              · rw [he]; simp [MvPolynomial.degreeOf_X]
              · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm he)]; omega
      · -- No parity column of group j₀ is in B: variable appears in at most one systematic column.
        refine degreeOf_det_le_one Mpoly (j₀, s₀, i₀) ?_ ?_
        · intro p₁ p₂ hne
          have hno : ∀ p, ¬ (grpOf (bCol p) = j₀ ∧ (slotOf (bCol p)).val = s₀.val) →
              ∀ i, (Mpoly i p).degreeOf (j₀, s₀, i₀) = 0 := by
            intro p hnot i
            simp only [Mpoly, symCol]
            by_cases hlt : (slotOf (bCol p)).val < r
            · rw [dif_pos hlt]
              have hne_v : (grpOf (bCol p), ⟨(slotOf (bCol p)).val, hlt⟩, i) ≠ (j₀, s₀, i₀) :=
                fun he => hnot ⟨congrArg Prod.fst he, congrArg (fun x => x.2.1.val) he⟩
              rw [MvPolynomial.degreeOf_X_of_ne hne_v.symm]
            · rw [dif_neg hlt, MvPolynomial.degreeOf_neg]
              have hng : grpOf (bCol p) ≠ j₀ := fun hg =>
                hpar ⟨p, hg, by have := (slotOf (bCol p)).isLt; omega⟩
              refine le_antisymm (le_trans (MvPolynomial.degreeOf_sum_le _ _ _)
                (Finset.sup_le fun m _ => ?_)) (Nat.zero_le _)
              have hne_v : (grpOf (bCol p), m, i) ≠ (j₀, s₀, i₀) :=
                fun he => hng (congrArg Prod.fst he)
              rw [MvPolynomial.degreeOf_X_of_ne hne_v.symm]
          by_cases h1 : grpOf (bCol p₁) = j₀ ∧ (slotOf (bCol p₁)).val = s₀.val
          · right
            refine hno p₂ fun h2 => hne (hb_inj (Fin.ext ?_))
            have hd : (bCol p₁).val / (r + 1) = (bCol p₂).val / (r + 1) :=
              congrArg Fin.val (h1.1.trans h2.1.symm)
            have hm : (bCol p₁).val % (r + 1) = (bCol p₂).val % (r + 1) := h1.2.trans h2.2.symm
            have h1d := Nat.div_add_mod (bCol p₁).val (r + 1)
            have h2d := Nat.div_add_mod (bCol p₂).val (r + 1)
            rw [hd, hm] at h1d; omega
          · left; exact hno p₁ h1
        · intro i q
          simp only [Mpoly, symCol]
          by_cases hlt : (slotOf (bCol q)).val < r
          · rw [dif_pos hlt]
            by_cases he : (grpOf (bCol q), ⟨(slotOf (bCol q)).val, hlt⟩, i) = (j₀, s₀, i₀)
            · rw [he]; simp [MvPolynomial.degreeOf_X]
            · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm he)]; omega
          · rw [dif_neg hlt, MvPolynomial.degreeOf_neg]
            refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) (Finset.sup_le fun m _ => ?_)
            by_cases he : (grpOf (bCol q), m, i) = (j₀, s₀, i₀)
            · rw [he]; simp [MvPolynomial.degreeOf_X]
            · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm he)]; omega
    -- Part C: eval a P ≠ 0 implies proj D (linEncode (evalMat a)) is injective.
    refine ⟨P, hPne, hPdeg, fun a ha x₁ x₂ hpx => ?_⟩
    let Mnum : Matrix (Fin k) (Fin k) F := fun i p => evalMat a i (bCol p)
    have hdet_ne : Mnum.det ≠ 0 := by
      have hmap : Mnum = Mpoly.map (MvPolynomial.eval a) := by
        ext i p
        change evalMat a i (bCol p) = MvPolynomial.eval a (Mpoly i p)
        simp only [evalMat, Mpoly, symCol, grpOf, slotOf, map_neg, map_sum, MvPolynomial.eval_X]
      rw [hmap]
      change (RingHom.mapMatrix (MvPolynomial.eval a) Mpoly).det ≠ 0
      rw [← RingHom.map_det]
      exact ha
    have hvec : Mnum.transpose.mulVec (x₁ - x₂) = 0 := by
      funext p
      have hmem : bCol p ∈ D := hBD (bEquiv p).property
      have heq := congrFun hpx ⟨bCol p, hmem⟩
      simp only [proj, linEncode, Matrix.vecMul, dotProduct] at heq
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, Pi.sub_apply]
      have : ∑ i : Fin k, Mnum i p * (x₁ i - x₂ i) =
          (∑ i : Fin k, x₁ i * evalMat a i (bCol p)) - (∑ i : Fin k, x₂ i * evalMat a i (bCol p)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by simp only [Mnum]; ring
      rw [this, sub_eq_zero]
      exact heq
    have hzero : x₁ - x₂ = 0 := by
      by_contra hne
      apply hdet_ne
      rw [← Matrix.det_transpose]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x₁ - x₂, hne, hvec⟩
    exact sub_eq_zero.mp hzero
  -- Combine all C(n, t) polynomials into one product.
  let Ds : Finset (Finset (Fin n)) := Finset.univ.powersetCard t
  have hex_all : ∀ D : Finset (Fin n), ∃ P : MvPolynomial σ F,
      (D ∈ Ds → P ≠ 0 ∧ (∀ v : σ, P.degreeOf v ≤ 1) ∧
        ∀ a : σ → F, MvPolynomial.eval a P ≠ 0 →
          Function.Injective (proj D (linEncode (evalMat a)))) ∧
      (D ∉ Ds → P = 1) := by
    intro D
    by_cases hD : D ∈ Ds
    · obtain ⟨P, h1, h2, h3⟩ := hex_poly D (Finset.mem_powersetCard.mp hD).2
      exact ⟨P, fun _ => ⟨h1, h2, h3⟩, fun hn => absurd hD hn⟩
    · exact ⟨1, fun hy => absurd hy hD, fun _ => rfl⟩
  choose PD hPD_in hPD_out using hex_all
  let Ptot : MvPolynomial σ F := ∏ D ∈ Ds, PD D
  have hPtot_ne : Ptot ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun D hD => (hPD_in D hD).1
  have hPtot_deg : ∀ v : σ, Ptot.degreeOf v < Fintype.card F := by
    intro v
    calc Ptot.degreeOf v
        ≤ ∑ D ∈ Ds, (PD D).degreeOf v := MvPolynomial.degreeOf_prod_le v Ds PD
      _ ≤ ∑ _D ∈ Ds, 1 := Finset.sum_le_sum fun D hD => (hPD_in D hD).2.1 v
      _ = Ds.card := by simp
      _ = Nat.choose n t := by simp [Ds, Finset.card_powersetCard, Fintype.card_fin]
      _ < Fintype.card F := hF
  obtain ⟨a, ha⟩ := mvPoly_exists_ne_zero Ptot hPtot_ne hPtot_deg
  have hall_inj : ∀ D : Finset (Fin n), t ≤ D.card →
      Function.Injective (proj D (linEncode (evalMat a))) := by
    intro D hDcard
    obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq hDcard
    have hD'mem : D' ∈ Ds := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hD'card⟩
    have haD' : MvPolynomial.eval a (PD D') ≠ 0 := by
      have hprod_ev : ∏ E ∈ Ds, MvPolynomial.eval a (PD E) ≠ 0 := by
        simpa [Ptot, map_prod] using ha
      exact (Finset.prod_ne_zero_iff.mp hprod_ev) D' hD'mem
    have hinj' := (hPD_in D' hD'mem).2.2 a haD'
    intro x₁ x₂ heq
    exact hinj' (funext fun u => congrFun heq ⟨u.val, hD'sub u.property⟩)
  -- Each group sums to zero.
  have hgrp_zero : ∀ j : Fin g,
      ∑ s : Fin (r + 1), (evalMat a).col ⟨j.val * (r + 1) + s.val, by
        have hj := j.isLt; have hs := s.isLt; nlinarith⟩ = 0 := by
    intro j
    funext i
    simp only [Matrix.col_apply, Finset.sum_apply, Pi.zero_apply, evalMat]
    have hsplit : ∑ s : Fin (r + 1), MvPolynomial.eval a
        (symCol ⟨(j.val * (r + 1) + s.val) / (r + 1), Nat.div_lt_of_lt_mul (by
          have := j.isLt; have := s.isLt; nlinarith)⟩
         ⟨(j.val * (r + 1) + s.val) % (r + 1), Nat.mod_lt _ (by omega)⟩ i) =
        ∑ s : Fin (r + 1), MvPolynomial.eval a (symCol j s i) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hd : (j.val * (r + 1) + s.val) / (r + 1) = j.val := by
        rw [mul_comm j.val, Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt s.isLt, add_zero]
      have hm : (j.val * (r + 1) + s.val) % (r + 1) = s.val := by
        rw [mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      congr 2 <;> apply Fin.ext <;> assumption
    change ∑ s : Fin (r + 1), MvPolynomial.eval a
        (symCol ⟨(j.val * (r + 1) + s.val) / (r + 1), Nat.div_lt_of_lt_mul (by
          have := j.isLt; have := s.isLt; nlinarith)⟩
         ⟨(j.val * (r + 1) + s.val) % (r + 1), Nat.mod_lt _ (by omega)⟩ i) = 0
    rw [hsplit, Fin.sum_univ_castSucc]
    simp [symCol, Fin.is_lt, map_neg, map_sum]
  -- Every column is nonzero (otherwise a t-subset has rank ≤ k - 1).
  have hcol_ne : ∀ col : Fin n, ∃ i : Fin k, evalMat a i col ≠ 0 := by
    intro col
    by_contra hall0
    push Not at hall0
    let j0 : Fin g := ⟨col.val / (r + 1), Nat.div_lt_of_lt_mul (by have := col.isLt; nlinarith)⟩
    have hex_bad : ∃ D : Finset (Fin n), col ∈ D ∧ D.card = t ∧
        ¬ Function.Injective (proj D (linEncode (evalMat a))) := by
      let q := (k - 1) / r
      let rem := k - q * r
      have hrem_pos : 1 ≤ rem := by
        have hle : q * r ≤ k - 1 := Nat.div_mul_le_self (k - 1) r
        omega
      have hrem_le : rem ≤ r := by
        have hlt : k - 1 < q * r + r := Nat.lt_div_mul_add (a := k - 1) (b := r) (by omega)
        omega
      have hceil_eq : ⌈(k : ℚ) / r⌉₊ = q + 1 := by
        apply le_antisymm
        · refine Nat.ceil_le.mpr ?_
          have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
          refine (div_le_iff₀ hrQ).mpr ?_
          have hmul : (q + 1) * r = q * r + r := by ring
          exact_mod_cast (by omega : k ≤ (q + 1) * r)
        · by_contra hlt
          have hle : ⌈(k : ℚ) / r⌉₊ ≤ q := by omega
          have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
          have hkmQ : (k : ℚ) ≤ (q : ℚ) * (r : ℚ) :=
            (div_le_iff₀ hrQ).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast hle))
          have hkm : k ≤ q * r := by exact_mod_cast hkmQ
          omega
      have ht_eq : t = q * (r + 1) + rem := by
        have hmul : q * (r + 1) = q * r + q := by ring
        have hle : q * r ≤ k - 1 := Nat.div_mul_le_self (k - 1) r
        show k + ⌈(k : ℚ) / r⌉₊ - 1 = q * (r + 1) + (k - q * r)
        rw [hceil_eq]; omega
      let grpSet (j : Fin g) : Finset (Fin n) :=
        Finset.univ.filter (fun c => c.val / (r + 1) = j.val)
      have hgrpSet_card : ∀ j : Fin g, (grpSet j).card = r + 1 := by
        intro j
        let f : Fin (r + 1) → Fin n := fun s =>
          ⟨j.val * (r + 1) + s.val, by have := j.isLt; have := s.isLt; nlinarith⟩
        have heq : grpSet j = Finset.univ.image f := by
          ext c; simp only [grpSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          constructor
          · intro hc
            refine ⟨⟨c.val % (r + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
            have hd := Nat.div_add_mod c.val (r + 1)
            rw [hc] at hd; change j.val * (r + 1) + c.val % (r + 1) = c.val; linarith
          · rintro ⟨s, rfl⟩
            change (j.val * (r + 1) + s.val) / (r + 1) = j.val
            rw [mul_comm j.val, Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt s.isLt, add_zero]
        rw [heq, Finset.card_image_of_injective]
        · exact Fintype.card_fin _
        · intro s₁ s₂ hs; apply Fin.ext
          have := congrArg Fin.val hs
          change j.val * (r + 1) + s₁.val = j.val * (r + 1) + s₂.val at this; omega
      have hgrpSet_disj : ∀ j₁ j₂ : Fin g, j₁ ≠ j₂ → Disjoint (grpSet j₁) (grpSet j₂) := by
        intro j₁ j₂ hne
        exact Finset.disjoint_left.mpr fun c h1 h2 =>
          hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      by_cases hq0 : q = 0
      · -- k = rem ≤ r, t = k: pick any k-subset containing col; its projection is not injective.
        have hrem_k : k ≤ r := by
          have : k - q * r ≤ r := hrem_le
          rw [hq0, zero_mul, Nat.sub_zero] at this; exact this
        have ht_k : t = k := by
          have : t = q * (r + 1) + (k - q * r) := ht_eq
          rw [hq0, zero_mul, zero_add, zero_mul, Nat.sub_zero] at this; exact this
        have hother : k - 1 ≤ (Finset.univ.erase col).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ col), Finset.card_fin]; omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hother
        let D := insert col E
        have hcolE : col ∉ E := fun h => (Finset.mem_erase.mp (hEsub h)).1 rfl
        have hDcard : D.card = t := by rw [Finset.card_insert_of_notMem hcolE, hEcard, ht_k]; omega
        refine ⟨D, Finset.mem_insert_self col E, hDcard, fun hinj => ?_⟩
        -- Map (Fin k → F) → (E → F) has |dom| = q^k > q^{k-1} = |cod|, so not injective.
        have hcard_lt : Fintype.card (E → F) < Fintype.card (Fin k → F) := by
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hEcard]
          exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
        obtain ⟨x₁, x₂, hne, heqE⟩ := Fintype.exists_ne_map_eq_of_card_lt (proj E (linEncode (evalMat a))) hcard_lt
        apply hne; apply hinj; funext ⟨u, hu⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp only [proj, linEncode, Matrix.vecMul, dotProduct, hall0, mul_zero,
            Finset.sum_const_zero]
        · exact congrFun heqE ⟨u, hu⟩
      · -- q ≥ 1: take grpSet j0, (q - 1) other full groups, and rem elements from another group.
        have hq1 : 1 ≤ q := by omega
        have hq_lt_g : q < g := by
          have : q * r + rem = k := by omega
          nlinarith
        have hrem_grp : q - 1 ≤ ((Finset.univ.erase j0)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin]; omega
        obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hrem_grp
        have hrem_j : ((Finset.univ.erase j0) \ J).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_sdiff_of_subset hJsub, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin, hJcard]
          omega
        obtain ⟨jlast, hjlast⟩ := hrem_j
        have hjlast_ne : jlast ≠ j0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hjlast).1).1
        have hjlast_nJ : jlast ∉ J := (Finset.mem_sdiff.mp hjlast).2
        have hsub_last : rem ≤ (grpSet jlast).card := by rw [hgrpSet_card]; omega
        obtain ⟨Rset, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hsub_last
        -- In grpSet j0, pick r - 1 elements excluding col and excluding one other element c_par;
        -- together with J (q - 1 groups × r elements) and Rset (rem elements), total is k - 1!
        have hgrp0_rem : r - 1 ≤ ((grpSet j0).erase col).card := by
          have hmem : col ∈ grpSet j0 := Finset.mem_filter.mpr ⟨Finset.mem_univ col, rfl⟩
          rw [Finset.card_erase_of_mem hmem, hgrpSet_card]; omega
        obtain ⟨G0, hG0sub, hG0card⟩ := Finset.exists_subset_card_eq hgrp0_rem
        -- For each j ∈ J, drop 1 element to form a set of size r spanning grpSet j.
        have hJ_drop : ∀ j : Fin g, ∃ Gj : Finset (Fin n), Gj ⊆ grpSet j ∧ Gj.card = r := by
          intro j; exact Finset.exists_subset_card_eq (by rw [hgrpSet_card]; omega)
        choose Gj hGjsub hGjcard using hJ_drop
        let D' : Finset (Fin n) := grpSet j0 ∪ J.biUnion grpSet ∪ Rset
        let S' : Finset (Fin n) := G0 ∪ J.biUnion Gj ∪ Rset
        have hD'card : D'.card = t := by
          have hd1 : Disjoint (grpSet j0) (J.biUnion grpSet) :=
            Finset.disjoint_left.mpr fun c hc1 hc2 => by
              obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc2
              exact Finset.disjoint_left.mp
                (hgrpSet_disj j0 j (Finset.ne_of_mem_erase (hJsub hj)).symm) hc1 hcj
          have hd2 : Disjoint (grpSet j0 ∪ J.biUnion grpSet) Rset := by
            refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact Finset.disjoint_of_subset_right hRsub (hgrpSet_disj j0 jlast hjlast_ne.symm)
            · exact Finset.disjoint_left.mpr fun c hc1 hc2 => by
                obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc1
                exact Finset.disjoint_left.mp
                  (hgrpSet_disj j jlast (fun he => hjlast_nJ (he ▸ hj))) hcj (hRsub hc2)
          have hpJ : Set.PairwiseDisjoint (↑J) grpSet := fun j₁ _ j₂ _ hne => hgrpSet_disj j₁ j₂ hne
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              Finset.card_biUnion hpJ, hgrpSet_card j0, hRcard]
          simp [hgrpSet_card, hJcard, ht_eq]
          have hmul : (q - 1) * (r + 1) + (r + 1) = q * (r + 1) := by
            have hq1' : q - 1 + 1 = q := by omega
            calc (q - 1) * (r + 1) + (r + 1) = (q - 1 + 1) * (r + 1) := by ring
              _ = q * (r + 1) := by rw [hq1']
          linarith
        have hS'card : S'.card = k - 1 := by
          have hd1 : Disjoint G0 (J.biUnion Gj) :=
            Finset.disjoint_left.mpr fun c hc1 hc2 => by
              obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc2
              exact Finset.disjoint_left.mp
                (hgrpSet_disj j0 j (Finset.ne_of_mem_erase (hJsub hj)).symm)
                (Finset.erase_subset _ _ (hG0sub hc1)) (hGjsub j hcj)
          have hd2 : Disjoint (G0 ∪ J.biUnion Gj) Rset := by
            refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact Finset.disjoint_of_subset_left (Finset.Subset.trans hG0sub (Finset.erase_subset _ _))
                (Finset.disjoint_of_subset_right hRsub (hgrpSet_disj j0 jlast hjlast_ne.symm))
            · exact Finset.disjoint_left.mpr fun c hc1 hc2 => by
                obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc1
                exact Finset.disjoint_left.mp
                  (hgrpSet_disj j jlast (fun he => hjlast_nJ (he ▸ hj))) (hGjsub j hcj) (hRsub hc2)
          have hpJ : Set.PairwiseDisjoint (↑J) Gj := fun j₁ _ j₂ _ hne =>
            Finset.disjoint_left.mpr fun c h1 h2 =>
              Finset.disjoint_left.mp (hgrpSet_disj j₁ j₂ hne) (hGjsub j₁ h1) (hGjsub j₂ h2)
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              Finset.card_biUnion hpJ, hG0card, hRcard]
          simp [hGjcard, hJcard]
          have hmul : (q - 1) * r + r = q * r := by
            have hq1' : q - 1 + 1 = q := by omega
            calc (q - 1) * r + r = (q - 1 + 1) * r := by ring
              _ = q * r := by rw [hq1']
          have hle : q * r ≤ k - 1 := Nat.div_mul_le_self (k - 1) r
          show r - 1 + (q - 1) * r + (k - q * r) = k - 1
          omega
        -- Every column in D' is a linear combination of columns in S' (using group-sum-zero and col = 0).
        have hS'_sub_D' : S' ⊆ D' := by
          intro c hc
          rcases Finset.mem_union.mp hc with h1 | hR
          · rcases Finset.mem_union.mp h1 with h0 | hJ
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.erase_subset _ _ (hG0sub h0)))
            · obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hJ
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨j, hj, hGjsub j hcj⟩))
          · exact Finset.mem_union_right _ hR
        have hdet_D' : ∀ x₁ x₂ : Fin k → F,
            proj S' (linEncode (evalMat a)) x₁ = proj S' (linEncode (evalMat a)) x₂ →
            proj D' (linEncode (evalMat a)) x₁ = proj D' (linEncode (evalMat a)) x₂ := by
          intro x₁ x₂ heq
          have hgrp_sum : ∀ (j : Fin g) (x : Fin k → F),
              ∑ c ∈ grpSet j, linEncode (evalMat a) x c = 0 := by
            intro j x
            let f : Fin (r + 1) → Fin n := fun s =>
              ⟨j.val * (r + 1) + s.val, by have := j.isLt; have := s.isLt; nlinarith⟩
            have hseq : grpSet j = Finset.univ.image f := by
              ext c; simp only [grpSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
              constructor
              · intro hc
                refine ⟨⟨c.val % (r + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
                have hd := Nat.div_add_mod c.val (r + 1)
                rw [hc] at hd; change j.val * (r + 1) + c.val % (r + 1) = c.val; linarith
              · rintro ⟨s, rfl⟩
                change (j.val * (r + 1) + s.val) / (r + 1) = j.val
                rw [mul_comm j.val, Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt s.isLt, add_zero]
            rw [hseq, Finset.sum_image (fun s₁ _ s₂ _ h => Fin.ext (by
              have := congrArg Fin.val h; simp only [f] at this; omega))]
            simp only [linEncode, Matrix.vecMul, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.mul_sum]
            have hz := congrFun (hgrp_zero j) i
            simp only [Matrix.col_apply, Finset.sum_apply, Pi.zero_apply] at hz
            rw [hz, mul_zero]
          have hdiff : ∀ (Gsub : Finset (Fin n)) (j : Fin g),
              Gsub ⊆ grpSet j →
              (∀ c ∈ Gsub, linEncode (evalMat a) x₁ c = linEncode (evalMat a) x₂ c) →
              ∀ c ∈ grpSet j, (grpSet j \ Gsub).card ≤ 1 →
                linEncode (evalMat a) x₁ c = linEncode (evalMat a) x₂ c := by
            intro Gsub j hsub hGeq c hc hle1
            by_cases hcG : c ∈ Gsub
            · exact hGeq c hcG
            · have hrem : grpSet j \ Gsub = {c} :=
                Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hc, hcG⟩, fun c' hc' =>
                    Finset.card_le_one.mp hle1 c' hc' c (Finset.mem_sdiff.mpr ⟨hc, hcG⟩)⟩
              have h1 := hgrp_sum j x₁
              have h2 := hgrp_sum j x₂
              rw [← Finset.sum_sdiff hsub, hrem, Finset.sum_singleton] at h1 h2
              have hs : ∑ u ∈ Gsub, linEncode (evalMat a) x₁ u =
                  ∑ u ∈ Gsub, linEncode (evalMat a) x₂ u :=
                Finset.sum_congr rfl hGeq
              linear_combination h1 - h2 - hs
          funext ⟨c, hc⟩
          rcases Finset.mem_union.mp hc with h1 | hR
          · rcases Finset.mem_union.mp h1 with h0 | hJ
            · have hG0_ext : ∀ u ∈ insert col G0,
                  linEncode (evalMat a) x₁ u = linEncode (evalMat a) x₂ u := by
                intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hu
                · simp [linEncode, Matrix.vecMul, dotProduct, hall0]
                · exact congrFun heq ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ hu)⟩
              have hsub_ins : insert col G0 ⊆ grpSet j0 :=
                Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ col, rfl⟩)
                  (Finset.Subset.trans hG0sub (Finset.erase_subset _ _))
              have hcol_nG0 : col ∉ G0 := fun h => (Finset.mem_erase.mp (hG0sub h)).1 rfl
              have hcard_sd : (grpSet j0 \ insert col G0).card ≤ 1 := by
                rw [Finset.card_sdiff_of_subset hsub_ins, Finset.card_insert_of_notMem hcol_nG0,
                    hgrpSet_card j0, hG0card]
                omega
              exact hdiff (insert col G0) j0 hsub_ins hG0_ext c h0 hcard_sd
            · obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hJ
              have hGj_eq : ∀ u ∈ Gj j,
                  linEncode (evalMat a) x₁ u = linEncode (evalMat a) x₂ u := fun u hu =>
                congrFun heq ⟨u, Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩))⟩
              have hcard_sd : (grpSet j \ Gj j).card ≤ 1 := by
                rw [Finset.card_sdiff_of_subset (hGjsub j), hgrpSet_card j, hGjcard j]; omega
              exact hdiff (Gj j) j (hGjsub j) hGj_eq c hcj hcard_sd
          · exact congrFun heq ⟨c, Finset.mem_union_right _ hR⟩
        refine ⟨D', Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ col, rfl⟩)), hD'card, fun hinj => ?_⟩
        have hcard_lt : Fintype.card (S' → F) < Fintype.card (Fin k → F) := by
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS'card]
          exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
        obtain ⟨x₁, x₂, hne, heqS⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (proj S' (linEncode (evalMat a))) hcard_lt
        exact hne (hinj (hdet_D' x₁ x₂ heqS))
    obtain ⟨D, _, hDcard, hnotinj⟩ := hex_bad
    exact hnotinj (hall_inj D hDcard.ge)
  exact ⟨evalMat a, hcol_ne, hall_inj, hgrp_zero⟩

-- =========================================================================
-- Claim 5: Corollary 2 (Non-overlapping (r+1)-groups are optimal)
-- =========================================================================

/-- Corollary 2: In terms of the code distance, non-overlapping (r+1)-groups are optimal:
    they achieve the universal upper bound `n - ⌈k/r⌉ - k + 2` of Theorem 2 over any
    sufficiently large finite field `F` whenever (r+1) ∣ n and `k ≤ r * (n / (r+1))`. -/
def claim_5 : Prop :=
  ∀ (k n r : ℕ) (M : ℝ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    1 ≤ k → 1 ≤ r → (r + 1) ∣ n → k ≤ r * (n / (r + 1)) → 0 < M →
    Nat.choose n (k + ⌈(k : ℚ) / r⌉₊ - 1) < Fintype.card F →
    ∃ (G : (Fin k → F) → (Fin n → F)),
      (∀ i, codeEntropy M G {i} = M / k) ∧
      codeEntropy M G Finset.univ = M ∧
      hasNonOverlappingGroups G r ∧
      (codeDistance M G : ℤ) = (n : ℤ) - ⌈(k : ℚ) / r⌉ - (k : ℤ) + 2 ∧
      ∀ (M' : ℝ) (β : Type) [Fintype β] [DecidableEq β]
        (G' : (Fin k → β) → (Fin n → β)),
        0 < M' → 2 ≤ Fintype.card β →
        (∀ i, codeEntropy M' G' {i} = M' / k) →
        codeEntropy M' G' Finset.univ = M' →
        hasUniformLocality G' r →
        codeDistance M' G' ≤ codeDistance M G

theorem prove_claim_5 : claim_5 := by
  intro k n r M F _ _ _ hk hr hdvd hkr hM hF
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let g := n / (r + 1)
  have hng : g * (r + 1) = n := Nat.div_mul_cancel hdvd
  obtain ⟨Mmat, hcol_ne, hall_inj, hgrp_zero⟩ := exists_optimal_lrc hk hr hdvd hkr hF
  let G := linEncode Mmat
  have hblk : ∀ i : Fin n, codeEntropy M G {i} = M / k :=
    fun i => codeEntropy_linEncode_singleton hk hM Mmat i (hcol_ne i)
  have hceil_le_g : ⌈(k : ℚ) / r⌉₊ ≤ g := by
    refine Nat.ceil_le.mpr ?_
    have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
    have hkr' : k ≤ g * r := by rwa [mul_comm] at hkr
    exact (div_le_iff₀ hrQ).mpr (by exact_mod_cast hkr')
  have ht_lt_n : k + ⌈(k : ℚ) / r⌉₊ - 1 < n := by
    have hkr' : k ≤ g * r := by rwa [mul_comm] at hkr
    have hng' : g * (r + 1) = g * r + g := by ring
    have hcp : 1 ≤ ⌈(k : ℚ) / r⌉₊ :=
      Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    omega
  have hg_pos : 1 ≤ g := by
    have hcp : 1 ≤ ⌈(k : ℚ) / r⌉₊ :=
      Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    omega
  have hn_pos : 1 ≤ n := by omega
  have hfull : codeEntropy M G Finset.univ = M :=
    (codeEntropy_eq_M_iff hk hM hq G Finset.univ).mpr (hall_inj Finset.univ (by
      rw [Finset.card_univ, Fintype.card_fin]; omega))
  have hnonov : hasNonOverlappingGroups G r := by
    let Γ : Fin n → Finset (Fin n) := fun i =>
      Finset.univ.filter (fun c => c.val / (r + 1) = i.val / (r + 1))
    have hcard : ∀ i : Fin n, (Γ i).card = r + 1 := by
      intro i
      let j := i.val / (r + 1)
      have hj : j < g := Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)
      let f : Fin (r + 1) → Fin n := fun s =>
        ⟨j * (r + 1) + s.val, by have := s.isLt; nlinarith⟩
      have heq : Γ i = Finset.univ.image f := by
        ext c; simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hc
          refine ⟨⟨c.val % (r + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
          have hd := Nat.div_add_mod c.val (r + 1)
          change j * (r + 1) + c.val % (r + 1) = c.val
          rw [show j = c.val / (r + 1) from hc.symm]; linarith
        · rintro ⟨s, rfl⟩
          change (j * (r + 1) + s.val) / (r + 1) = j
          rw [mul_comm j, Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt s.isLt, add_zero]
      rw [heq, Finset.card_image_of_injective]
      · exact Fintype.card_fin _
      · intro s₁ s₂ hs; apply Fin.ext; have := congrArg Fin.val hs; change j * (r + 1) + s₁.val = j * (r + 1) + s₂.val at this; omega
    refine ⟨Γ, fun i => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, hcard i⟩, ?_, ?_⟩
    · intro i j hj
      have heq : j.val / (r + 1) = i.val / (r + 1) := (Finset.mem_filter.mp hj).2
      ext c; simp [Γ, heq]
    · intro i
      refine ⟨fun y => - ∑ u : (Γ i).erase i, y u, fun x => ?_⟩
      let j : Fin g := ⟨i.val / (r + 1), Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩
      let f : Fin (r + 1) → Fin n := fun s =>
        ⟨j.val * (r + 1) + s.val, by have := j.isLt; have := s.isLt; nlinarith⟩
      have heq : Γ i = Finset.univ.image f := by
        ext c; simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hc
          refine ⟨⟨c.val % (r + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
          have hd := Nat.div_add_mod c.val (r + 1)
          change j.val * (r + 1) + c.val % (r + 1) = c.val
          rw [show j.val = c.val / (r + 1) from hc.symm]; linarith
        · rintro ⟨s, rfl⟩
          change (j.val * (r + 1) + s.val) / (r + 1) = j.val
          rw [mul_comm j.val, Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt s.isLt, add_zero]
      have hsum0 : ∑ c ∈ Γ i, G x c = 0 := by
        rw [heq, Finset.sum_image (fun s₁ _ s₂ _ h => Fin.ext (by
          have := congrArg Fin.val h
          change j.val * (r + 1) + s₁.val = j.val * (r + 1) + s₂.val at this; omega))]
        simp only [G, linEncode, Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.mul_sum]
        have hz := congrFun (hgrp_zero j) l
        simp only [Matrix.col_apply, Finset.sum_apply, Pi.zero_apply] at hz
        rw [hz, mul_zero]
      have hi_mem : i ∈ Γ i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      rw [← Finset.add_sum_erase _ _ hi_mem] at hsum0
      have hsub : ∑ u : (Γ i).erase i, proj ((Γ i).erase i) G x u =
          ∑ c ∈ (Γ i).erase i, G x c := by
        simpa [proj] using Finset.sum_coe_sort ((Γ i).erase i) (fun c => G x c)
      dsimp only
      rw [hsub]
      linear_combination hsum0
  have hloc : hasUniformLocality G r := by
    obtain ⟨Γ, hmem_card, _, hrep⟩ := hnonov
    intro i
    refine ⟨(Γ i).erase i, Finset.notMem_erase i (Γ i), ?_, hrep i⟩
    rw [Finset.card_erase_of_mem (hmem_card i).1, (hmem_card i).2]; omega
  let dstar : ℕ := n - ⌈(k : ℚ) / r⌉₊ - k + 2
  have hd_ge : dstar ≤ codeDistance M G := by
    have hcp : 1 ≤ ⌈(k : ℚ) / r⌉₊ :=
      Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    refine le_codeDistance_of_forall M G (by omega) fun S hS => ?_
    exact (codeEntropy_eq_M_iff hk hM hq G S).mpr (hall_inj S (by
      have : n - dstar + 1 = k + ⌈(k : ℚ) / r⌉₊ - 1 := by omega
      omega))
  have hd_le_Z : (codeDistance M G : ℤ) ≤ (n : ℤ) - ⌈(k : ℚ) / r⌉ - (k : ℤ) + 2 :=
    prove_claim_4 k n r M F hk hn_pos hr hM hq G hblk hfull hloc
  have hd_eq : (codeDistance M G : ℤ) = (n : ℤ) - ⌈(k : ℚ) / r⌉ - (k : ℤ) + 2 := by
    rw [int_ceil_eq_nat_ceil] at hd_le_Z ⊢
    omega
  refine ⟨G, hblk, hfull, hnonov, hd_eq, ?_⟩
  intro M' β _ _ G' hM' hq' hblk' hfull' hloc'
  have hle' := prove_claim_4 k n r M' β hk hn_pos hr hM' hq' G' hblk' hfull' hloc'
  omega

-- =========================================================================
-- Claim 6: Lemma 2 (`lem:mincut`) on the flow graph G(k, n-k, r, d)
-- =========================================================================

/-- Vertices of the locality-aware information flow graph `G(k, n-k, r, d)`. -/
inductive FlowVertex (k n r d : ℕ)
  | src : Fin k → FlowVertex k n r d
  | grpIn : Fin (n / (r + 1)) → FlowVertex k n r d
  | grpOut : Fin (n / (r + 1)) → FlowVertex k n r d
  | blkIn : Fin n → FlowVertex k n r d
  | blkOut : Fin n → FlowVertex k n r d
  | dc : Finset (Fin n) → FlowVertex k n r d
deriving DecidableEq

/-- Edge capacity function `c_e(v, u)` of `G(k, n-k, r, d)`. -/
noncomputable def flowCap (k n r d : ℕ) (M : ℝ) :
    FlowVertex k n r d → FlowVertex k n r d → ENNReal
  | .src _, .grpIn _ => ⊤
  | .grpIn j, .grpOut j' => if j = j' then ENNReal.ofReal ((r : ℝ) * (M / k)) else 0
  | .grpOut j, .blkIn i => if i.val / (r + 1) = j.val then ⊤ else 0
  | .blkIn i, .blkOut i' => if i = i' then ENNReal.ofReal (M / k) else 0
  | .blkOut i, .dc D => if D.card = n - d + 1 ∧ i ∈ D then ⊤ else 0
  | _, _ => 0

/-- Capacity of a cut (U, Uᶜ) in `G(k, n-k, r, d)`. -/
noncomputable def flowCutCap (k n r d : ℕ) (M : ℝ)
    (U : Set (FlowVertex k n r d)) : ENNReal :=
  ∑' u : FlowVertex k n r d, ∑' v : FlowVertex k n r d,
    @ite _ (u ∈ U ∧ v ∉ U) (Classical.propDecidable _) (flowCap k n r d M u v) 0

/-- Lemma 2 (`lem:mincut`): the minimum source-DC cut in `G(k, n-k, r, d)` is at least `M`
    when `d ≤ n - ⌈k / r⌉ - k + 2`. -/
def claim_6 : Prop :=
  ∀ (k n r d : ℕ) (M : ℝ),
    1 ≤ k → 1 ≤ r → (r + 1) ∣ n → 1 ≤ d → d ≤ n → 0 < M →
    (d : ℤ) ≤ (n : ℤ) - ⌈(k : ℚ) / r⌉ - (k : ℤ) + 2 →
    ∀ (D : Finset (Fin n)), D.card = n - d + 1 →
    ∀ (U : Set (FlowVertex k n r d)),
      (∀ i : Fin k, FlowVertex.src i ∈ U) →
      FlowVertex.dc D ∉ U →
      ENNReal.ofReal M ≤ flowCutCap k n r d M U

theorem prove_claim_6 : claim_6 := by
  classical
  intro k n r d M hk hr hdvd hd1 hdn hM hd_le D hDcard U hsrc hdc
  let g := n / (r + 1)
  have hng : g * (r + 1) = n := Nat.div_mul_cancel hdvd
  let s0 : FlowVertex k n r d := FlowVertex.src ⟨0, by omega⟩
  have hs0 : s0 ∈ U := hsrc ⟨0, by omega⟩
  by_cases htop : ∃ (u v : FlowVertex k n r d), u ∈ U ∧ v ∉ U ∧ flowCap k n r d M u v = ⊤
  · obtain ⟨u, v, hu, hv, hcap⟩ := htop
    calc ENNReal.ofReal M ≤ ⊤ := le_top
      _ = @ite _ (u ∈ U ∧ v ∉ U) (Classical.propDecidable _) (flowCap k n r d M u v) 0 := by
          simp [hu, hv, hcap]
      _ ≤ ∑' v', @ite _ (u ∈ U ∧ v' ∉ U) (Classical.propDecidable _) (flowCap k n r d M u v') 0 :=
          ENNReal.le_tsum (f := fun v' =>
            @ite _ (u ∈ U ∧ v' ∉ U) (Classical.propDecidable _) (flowCap k n r d M u v') 0) v
      _ ≤ flowCutCap k n r d M U :=
          ENNReal.le_tsum (f := fun u => ∑' v,
            @ite _ (u ∈ U ∧ v ∉ U) (Classical.propDecidable _) (flowCap k n r d M u v) 0) u
  · push Not at htop
    have hgrpIn_mem : ∀ j : Fin g, FlowVertex.grpIn j ∈ U := fun j => by
      by_contra hnot
      exact htop s0 (FlowVertex.grpIn j) hs0 hnot (by simp [s0, flowCap])
    let Dgrp (j : Fin g) : Finset (Fin n) := D.filter (fun i => i.val / (r + 1) = j.val)
    have hDgrp_le : ∀ j : Fin g, (Dgrp j).card ≤ r + 1 := by
      intro j
      have hsub : (Dgrp j).image (fun i : Fin n => (⟨i.val % (r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (r + 1))) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.card_image_of_injOn (f := fun i : Fin n =>
            (⟨i.val % (r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (r + 1)))]
      · exact le_trans (Finset.card_le_card hsub) (by simp)
      · intro c₁ hc₁ c₂ hc₂ heq
        apply Fin.ext
        have hd1' : c₁.val / (r + 1) = j.val := (Finset.mem_filter.mp hc₁).2
        have hd2' : c₂.val / (r + 1) = j.val := (Finset.mem_filter.mp hc₂).2
        have hm := congrArg Fin.val heq
        have h1 := Nat.div_add_mod c₁.val (r + 1)
        have h2 := Nat.div_add_mod c₂.val (r + 1)
        rw [hd1'] at h1; rw [hd2'] at h2; linarith
    have hDsum : k + ⌈(k : ℚ) / r⌉₊ - 1 ≤ ∑ j : Fin g, (Dgrp j).card := by
      have heq : ∑ j : Fin g, (Dgrp j).card = D.card := by
        have := Finset.card_eq_sum_card_fiberwise
          (s := D) (t := (Finset.univ : Finset (Fin g)))
          (f := fun i : Fin n => (⟨i.val / (r + 1), Nat.div_lt_of_lt_mul (by
            have := i.isLt; nlinarith)⟩ : Fin g))
          (fun _ _ => Finset.mem_univ _)
        rw [this]
        refine Finset.sum_congr rfl fun j _ => by simp [Dgrp, Fin.ext_iff]
      rw [heq, hDcard]
      rw [int_ceil_eq_nat_ceil] at hd_le
      omega
    have hmin_ge : k ≤ ∑ j : Fin g, min (Dgrp j).card r :=
      min_sum_ge_k hk hr (fun j => (Dgrp j).card) hDgrp_le hDsum
    -- Charge each group j either its grpIn→grpOut edge or its cut blkIn→blkOut edges.
    let contrib (j : Fin g) : ENNReal :=
      if FlowVertex.grpOut j ∉ U then ENNReal.ofReal ((r : ℝ) * (M / k))
      else ∑ i ∈ Dgrp j, ENNReal.ofReal (M / k)
    have hcontrib_ge : ∀ j : Fin g,
        ENNReal.ofReal ((min (Dgrp j).card r : ℝ) * (M / k)) ≤ contrib j := by
      intro j
      simp only [contrib]
      by_cases h : FlowVertex.grpOut j ∈ U
      · rw [if_neg (not_not.mpr h), Finset.sum_const, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (min (Dgrp j).card r : ℝ) ≤ ((Dgrp j).card : ℝ) := by exact_mod_cast Nat.min_le_left _ _
        have hMk : 0 ≤ M / (k : ℝ) := div_nonneg hM.le (Nat.cast_nonneg k)
        nlinarith
      · rw [if_pos h]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (min (Dgrp j).card r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        have hMk : 0 ≤ M / (k : ℝ) := div_nonneg hM.le (Nat.cast_nonneg k)
        nlinarith
    -- Map each contributing vertex u to its group index, bounding flowCutCap below by ∑ j, contrib j.
    let grpContrib (u : FlowVertex k n r d) : ENNReal :=
      ∑' v : FlowVertex k n r d,
        @ite _ (u ∈ U ∧ v ∉ U) (Classical.propDecidable _) (flowCap k n r d M u v) 0
    have hgrp_edge : ∀ j : Fin g, FlowVertex.grpOut j ∉ U →
        ENNReal.ofReal ((r : ℝ) * (M / k)) ≤ grpContrib (FlowVertex.grpIn j) := by
      intro j hnot
      have h1 := ENNReal.le_tsum (f := fun v =>
        @ite _ (FlowVertex.grpIn j ∈ U ∧ v ∉ U) (Classical.propDecidable _)
          (flowCap k n r d M (FlowVertex.grpIn j) v) 0)
        (FlowVertex.grpOut j)
      simpa [grpContrib, hgrpIn_mem j, hnot, flowCap] using h1
    have hblk_edge : ∀ (j : Fin g) (i : Fin n), FlowVertex.grpOut j ∈ U → i ∈ Dgrp j →
        ENNReal.ofReal (M / k) ≤ grpContrib (FlowVertex.blkIn i) := by
      intro j i hgin hi
      have hdiv : i.val / (r + 1) = j.val := (Finset.mem_filter.mp hi).2
      have hiD : i ∈ D := (Finset.mem_filter.mp hi).1
      have hbi : FlowVertex.blkIn i ∈ U := by
        by_contra hn
        exact htop (FlowVertex.grpOut j) (FlowVertex.blkIn i) hgin hn (by simp [flowCap, hdiv])
      have hbo : FlowVertex.blkOut i ∉ U := fun hin =>
        htop (FlowVertex.blkOut i) (FlowVertex.dc D) hin hdc (by simp [flowCap, hDcard, hiD])
      have h1 := ENNReal.le_tsum (f := fun v =>
        @ite _ (FlowVertex.blkIn i ∈ U ∧ v ∉ U) (Classical.propDecidable _)
          (flowCap k n r d M (FlowVertex.blkIn i) v) 0)
        (FlowVertex.blkOut i)
      simpa [grpContrib, hbi, hbo, flowCap] using h1
    let activeVerts (j : Fin g) : Finset (FlowVertex k n r d) :=
      if FlowVertex.grpOut j ∉ U then {FlowVertex.grpIn j}
      else (Dgrp j).image FlowVertex.blkIn
    have hactive_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin g))) activeVerts := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun u h1 h2 => hne ?_
      simp only [activeVerts] at h1 h2
      by_cases hj1 : FlowVertex.grpOut j₁ ∈ U <;> by_cases hj2 : FlowVertex.grpOut j₂ ∈ U
      · simp only [hj1, hj2, not_true_eq_false, ite_false] at h1 h2
        obtain ⟨i₁, hi₁, h1e⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, h2e⟩ := Finset.mem_image.mp h2
        have hi : i₁ = i₂ := FlowVertex.blkIn.inj (h1e.trans h2e.symm)
        subst hi
        exact Fin.ext ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      · simp only [hj1, hj2, not_true_eq_false, not_false_eq_true, ite_false, ite_true] at h1 h2
        rw [Finset.mem_singleton] at h2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        rw [h2] at hi; exact absurd hi (by simp)
      · simp only [hj1, hj2, not_true_eq_false, not_false_eq_true, ite_false, ite_true] at h1 h2
        rw [Finset.mem_singleton] at h1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
        rw [h1] at hi; exact absurd hi (by simp)
      · simp only [hj1, hj2, not_false_eq_true, ite_true] at h1 h2
        rw [Finset.mem_singleton] at h1 h2
        exact FlowVertex.grpIn.inj (h1.symm.trans h2)
    have hactive_le : ∀ j : Fin g, contrib j ≤ ∑ u ∈ activeVerts j, grpContrib u := by
      intro j
      simp only [contrib, activeVerts]
      by_cases h : FlowVertex.grpOut j ∈ U
      · simp only [h, not_true_eq_false, ite_false]
        rw [Finset.sum_image (fun _ _ _ _ he => FlowVertex.blkIn.inj he)]
        exact Finset.sum_le_sum fun i hi => hblk_edge j i h hi
      · simp only [h, not_false_eq_true, ite_true, Finset.sum_singleton]
        exact hgrp_edge j h
    calc ENNReal.ofReal M
        = ENNReal.ofReal ((k : ℝ) * (M / k)) := by
            congr 1; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hkR]
      _ ≤ ENNReal.ofReal ((∑ j : Fin g, min (Dgrp j).card r : ℕ) * (M / k)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (k : ℝ) ≤ (∑ j : Fin g, min (Dgrp j).card r : ℕ) := by exact_mod_cast hmin_ge
            have hMk : 0 ≤ M / (k : ℝ) := div_nonneg hM.le (Nat.cast_nonneg k)
            nlinarith
      _ = ∑ j : Fin g, ENNReal.ofReal ((min (Dgrp j).card r : ℝ) * (M / k)) := by
            rw [Nat.cast_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
              mul_nonneg (Nat.cast_nonneg _) (div_nonneg hM.le (Nat.cast_nonneg k)))]
            refine Finset.sum_congr rfl fun j _ => by simp [Nat.cast_min]
      _ ≤ ∑ j : Fin g, contrib j := Finset.sum_le_sum fun j _ => hcontrib_ge j
      _ ≤ ∑ j : Fin g, ∑ u ∈ activeVerts j, grpContrib u :=
            Finset.sum_le_sum fun j _ => hactive_le j
      _ = ∑ u ∈ Finset.univ.biUnion activeVerts, grpContrib u :=
            (Finset.sum_biUnion hactive_disj).symm
      _ ≤ flowCutCap k n r d M U := sum_le_tsum _

-- =========================================================================
-- Claim 7: Theorem 3 (Feasible multicast on G(k, n-k, r, d) implies LRC)
-- =========================================================================

/-- A multicast session of rate `M` on `G(k, n-k, r, d)` over alphabet `α`:
    each non-overlapping (r+1)-group bottlenecks through `r` symbols of `α`,
    and every DC connected to `n - d + 1` blocks decodes all `k` source blocks. -/
def isMulticastFeasible (k n r d : ℕ) (α : Type) : Prop :=
  ∃ (hdvd : (r + 1) ∣ n)
    (encGrp : Fin (n / (r + 1)) → (Fin k → α) → (Fin r → α))
    (encBlk : Fin n → (Fin r → α) → α),
    let Y : (Fin k → α) → (Fin n → α) := fun x i =>
      encBlk i (encGrp ⟨i.val / (r + 1),
        Nat.div_lt_of_lt_mul (by
          have hng := Nat.div_mul_cancel hdvd
          have := i.isLt
          nlinarith)⟩ x)
    ∀ D : Finset (Fin n), D.card = n - d + 1 →
      ∃ dec : (D → α) → (Fin k → α), ∀ x : Fin k → α, dec (proj D Y x) = x

/-- Theorem 3: If a multicast session on `G(k, n-k, r, d)` is feasible, then there
    exists a (k, n-k) code of locality `r` and distance at least `d`. -/
def claim_7 : Prop :=
  ∀ (k n r d : ℕ) (M : ℝ) (α : Type) [Fintype α] [DecidableEq α],
    1 ≤ k → 1 ≤ r → (r + 1) ∣ n → 1 ≤ d → d ≤ n → 0 < M → 2 ≤ Fintype.card α →
    isMulticastFeasible k n r d α →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (G : (Fin k → F) → (Fin n → F)),
      (∀ i, codeEntropy M G {i} = M / k) ∧
      codeEntropy M G Finset.univ = M ∧
      hasUniformLocality G r ∧
      d ≤ codeDistance M G

theorem prove_claim_7 : claim_7 := by
  intro k n r d M α _ _ hk hr hdvd hd1 hdn hM hq hfeas
  obtain ⟨_, encGrp, encBlk, hdec⟩ := hfeas
  let g := n / (r + 1)
  have hng : g * (r + 1) = n := Nat.div_mul_cancel hdvd
  let Y : (Fin k → α) → (Fin n → α) := fun x i =>
    encBlk i (encGrp ⟨i.val / (r + 1), Nat.div_lt_of_lt_mul (by
      have hi := i.isLt; rw [mul_comm, hng]; exact hi)⟩ x)
  -- Step 1: k ≤ g * r by pigeonhole on any DC.
  have hkr : k ≤ g * r := by
    obtain ⟨D, _, hDcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simp; omega : n - d + 1 ≤ (Finset.univ : Finset (Fin n)).card)
    obtain ⟨dec, hdecD⟩ := hdec D hDcard
    have hinj : Function.Injective (fun (x : Fin k → α) (j : Fin g) => encGrp j x) := fun x₁ x₂ heq => by
      have hY : proj D Y x₁ = proj D Y x₂ := by
        funext ⟨i, _⟩
        simp only [proj, Y]
        exact congrArg (encBlk i) (congrFun heq ⟨i.val / (r + 1), Nat.div_lt_of_lt_mul (by
          have hi := i.isLt; rw [mul_comm, hng]; exact hi)⟩)
      calc x₁ = dec (proj D Y x₁) := (hdecD x₁).symm
        _ = dec (proj D Y x₂) := by rw [hY]
        _ = x₂ := hdecD x₂
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_fin] at hle
    have hpow : (Fintype.card α) ^ k ≤ (Fintype.card α) ^ (g * r) := by
      have hrw : ((Fintype.card α) ^ r) ^ g = (Fintype.card α) ^ (g * r) := by
        rw [← pow_mul, mul_comm]
      rwa [hrw] at hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hpow
  -- Step 2: k + ⌈k/r⌉ - 1 ≤ n - d + 1 by packing m = ⌈k/r⌉ - 1 full groups + (k - 1 - m*r) blocks.
  have hd_le : k + ⌈(k : ℚ) / r⌉₊ - 1 ≤ n - d + 1 := by
    by_contra hlt
    push Not at hlt
    let m := ⌈(k : ℚ) / r⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈(k : ℚ) / r⌉₊ :=
      Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    have hmr_le : m * r ≤ k - 1 := ceil_pred_mul_le hk hr
    have hm_lt_g : m < g := by
      have hceil_le_g : ⌈(k : ℚ) / r⌉₊ ≤ g := by
        refine Nat.ceil_le.mpr ?_
        have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
        exact (div_le_iff₀ hrQ).mpr (by exact_mod_cast hkr)
      omega
    let rem := k - 1 - m * r
    have hceil_le_m1 : k ≤ (m + 1) * r := by
      have : ⌈(k : ℚ) / r⌉₊ = m + 1 := by omega
      have hkrQ : (k : ℚ) / r ≤ (m + 1 : ℕ) := by
        rw [← this]; exact Nat.le_ceil _
      have hrQ : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
      exact_mod_cast (div_le_iff₀ hrQ).mp hkrQ
    have hrem_le : rem < r := by
      have hmul : (m + 1) * r = m * r + r := by ring
      omega
    let grpSet (j : Fin g) : Finset (Fin n) :=
      Finset.univ.filter (fun i => i.val / (r + 1) = j.val)
    have hgrpSet_card : ∀ j : Fin g, (grpSet j).card = r + 1 := by
      intro j
      let f : Fin (r + 1) → Fin n := fun s =>
        ⟨j.val * (r + 1) + s.val, by have := j.isLt; have := s.isLt; nlinarith⟩
      have heq : grpSet j = Finset.univ.image f := by
        ext c; simp only [grpSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hc
          refine ⟨⟨c.val % (r + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
          have hd := Nat.div_add_mod c.val (r + 1)
          change j.val * (r + 1) + c.val % (r + 1) = c.val
          rw [hc] at hd; linarith
        · rintro ⟨s, rfl⟩
          change (j.val * (r + 1) + s.val) / (r + 1) = j.val
          rw [mul_comm j.val, Nat.mul_add_div (by omega : 0 < r + 1), Nat.div_eq_of_lt s.isLt, add_zero]
      rw [heq, Finset.card_image_of_injective]
      · exact Fintype.card_fin _
      · intro s₁ s₂ hs; apply Fin.ext; have := congrArg Fin.val hs
        change j.val * (r + 1) + s₁.val = j.val * (r + 1) + s₂.val at this; omega
    let J : Finset (Fin g) := Finset.univ.filter (fun j => j.val < m)
    have hJcard : J.card = m := by
      have : J = Finset.univ.image (fun s : Fin m => (⟨s.val, by omega⟩ : Fin g)) := by
        ext j; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨s, hs⟩ => by subst hs; exact s.isLt⟩
      rw [this, Finset.card_image_of_injective]
      · exact Fintype.card_fin m
      · intro s₁ s₂ h; apply Fin.ext; simpa using congrArg Fin.val h
    let jm : Fin g := ⟨m, hm_lt_g⟩
    obtain ⟨Rset, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (s := grpSet jm)
      (by rw [hgrpSet_card]; omega : rem ≤ (grpSet jm).card)
    let S : Finset (Fin n) := J.biUnion grpSet ∪ Rset
    have hScard : S.card = k + ⌈(k : ℚ) / r⌉₊ - 2 := by
      have hdisj : Disjoint (J.biUnion grpSet) Rset :=
        Finset.disjoint_left.mpr fun c h1 h2 => by
          obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp h1
          have hltj : j.val < m := (Finset.mem_filter.mp hj).2
          have heq := (Finset.mem_filter.mp hcj).2.symm.trans (Finset.mem_filter.mp (hRsub h2)).2
          simp [jm] at heq; omega
      have hpJ : Set.PairwiseDisjoint (↑J) grpSet := fun j₁ _ j₂ _ hne =>
        Finset.disjoint_left.mpr fun c h1 h2 =>
          hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpJ, hRcard]
      simp [hgrpSet_card, hJcard]
      have hmul : m * (r + 1) = m * r + m := by ring
      omega
    have hS_le : n - d + 1 ≤ S.card := by omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hS_le
    obtain ⟨dec, hdecD⟩ := hdec D hDcard
    -- Map x ↦ (encGrp j x for j ∈ J, proj Rset Y x) has codomain size q^{m*r + rem} = q^{k-1} < q^k!
    let summary : (Fin k → α) → (J → (Fin r → α)) × (Rset → α) :=
      fun x => (fun j => encGrp j.val x, proj Rset Y x)
    have hcard_lt : Fintype.card ((J → (Fin r → α)) × (Rset → α)) < Fintype.card (Fin k → α) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        hJcard, hRcard]
      have heq_pow : ((Fintype.card α) ^ r) ^ m * (Fintype.card α) ^ rem =
          (Fintype.card α) ^ (k - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1; rw [mul_comm]; omega
      rw [heq_pow]
      exact Nat.pow_lt_pow_right (by omega : 1 < Fintype.card α) (by omega)
    obtain ⟨x₁, x₂, hne, hsum_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt summary hcard_lt
    apply hne
    have hYD : proj D Y x₁ = proj D Y x₂ := by
      funext ⟨i, hi⟩
      rcases Finset.mem_union.mp (hDsub hi) with h1 | hR
      · obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp h1
        have hdiv : i.val / (r + 1) = j.val := (Finset.mem_filter.mp hij).2
        have hge : encGrp j x₁ = encGrp j x₂ := congrFun (congrArg Prod.fst hsum_eq) ⟨j, hj⟩
        simp only [proj, Y]
        have hfin : (⟨i.val / (r + 1), Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩ : Fin g) = j :=
          Fin.ext hdiv
        rw [hfin, hge]
      · exact congrFun (congrArg Prod.snd hsum_eq) ⟨i, hR⟩
    calc x₁ = dec (proj D Y x₁) := (hdecD x₁).symm
      _ = dec (proj D Y x₂) := by rw [hYD]
      _ = x₂ := hdecD x₂
  -- Step 3: pick a prime p > C(n, k + ⌈k/r⌉ - 1) and apply exists_optimal_lrc over ZMod p.
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (Nat.choose n (k + ⌈(k : ℚ) / r⌉₊ - 1) + 1)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hF : Nat.choose n (k + ⌈(k : ℚ) / r⌉₊ - 1) < Fintype.card (ZMod p) := by
    rw [ZMod.card]; omega
  obtain ⟨G, hblk, hfull, hnonov, hd_eq, _⟩ :=
    prove_claim_5 k n r M (ZMod p) hk hr hdvd (by rwa [mul_comm]) hM hF
  have hloc : hasUniformLocality G r := by
    obtain ⟨Γ, hmem_card, _, hrep⟩ := hnonov
    intro i
    refine ⟨(Γ i).erase i, Finset.notMem_erase i (Γ i), ?_, hrep i⟩
    rw [Finset.card_erase_of_mem (hmem_card i).1, (hmem_card i).2]; omega
  refine ⟨ZMod p, inferInstance, inferInstance, inferInstance, G, hblk, hfull, hloc, ?_⟩
  rw [int_ceil_eq_nat_ceil] at hd_eq
  omega

-- =========================================================================
-- Claim 9: Theorem 4 (`theo:existence`) — REFUTED due to inverted fraction in H_2
-- =========================================================================

/-- Theorem 4 (`theo:existence`): as printed, claims both existence of an optimal
    (k, n-k, r) LRC over any field `F` with `|F| > C(n, k + ⌈k/r⌉ - 1)` AND the
    asymptotic bound `C(n, k + ⌈k/r⌉ - 1) = O(2^{n H_2(r / ((r+1) R))})` where `R = k / n`
    (plus explicit construction time `O(k^2 8^{n H_2(r / ((r+1) R))})`). -/
def claim_9 : Prop :=
  (∀ (k n r : ℕ) (M : ℝ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    1 ≤ k → 1 ≤ r → (r + 1) ∣ n → k ≤ r * (n / (r + 1)) → 0 < M →
    Nat.choose n (k + ⌈(k : ℚ) / r⌉₊ - 1) < Fintype.card F →
    ∃ (G : (Fin k → F) → (Fin n → F)),
      (∀ i, codeEntropy M G {i} = M / k) ∧
      codeEntropy M G Finset.univ = M ∧
      hasUniformLocality G r ∧
      (codeDistance M G : ℤ) = (n : ℤ) - ⌈(k : ℚ) / r⌉ - (k : ℤ) + 2) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (k n r : ℕ),
    N ≤ n → 1 ≤ k → 1 ≤ r → (r + 1) ∣ n → k ≤ r * (n / (r + 1)) →
    (Nat.choose n (k + ⌈(k : ℚ) / r⌉₊ - 1) : ℝ) ≤
      C * (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((r : ℝ) / (((r : ℝ) + 1) * ((k : ℝ) / (n : ℝ))))))

theorem refute_claim_9 : ¬ claim_9 := by
  rintro ⟨_, C, hC, N, hbound⟩
  let m : ℕ := max N ⌈C⌉₊ + 1
  have hm_ge_N : N ≤ 2 * m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hdvd : (1 + 1) ∣ (2 * m) := ⟨m, by ring⟩
  have hkr : m ≤ 1 * (2 * m / (1 + 1)) := by
    have : 2 * m / 2 = m := by omega
    simpa [this] using le_rfl
  have h := hbound m (2 * m) 1 hm_ge_N hm_pos (by norm_num) hdvd hkr
  have hceil : ⌈(m : ℚ) / (1 : ℕ)⌉₊ = m := by simp
  rw [hceil] at h
  have hchoose : Nat.choose (2 * m) (m + m - 1) = 2 * m := by
    have h1 : m + m - 1 = 2 * m - 1 := by omega
    rw [h1, ← Nat.choose_symm (by omega : 2 * m - 1 ≤ 2 * m)]
    have h2 : 2 * m - (2 * m - 1) = 1 := by omega
    rw [h2, Nat.choose_one_right]
  rw [hchoose] at h
  have harg : ((1 : ℕ) : ℝ) / ((((1 : ℕ) : ℝ) + 1) * ((m : ℝ) / ((2 * m : ℕ) : ℝ))) = 1 := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hmR]
    ring
  rw [harg] at h
  have hent : binaryEntropy 1 = 0 := by
    simp [binaryEntropy, Real.logb_one]
  rw [hent, mul_zero, Real.rpow_zero, mul_one] at h
  have hC_le : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hm_gt : (⌈C⌉₊ : ℝ) < (2 * m : ℕ) := by
    exact_mod_cast (show ⌈C⌉₊ < 2 * m by omega)
  linarith

-- =========================================================================
-- Claim 10: Theorem 5 (Explicit (16, 10, 5) RS + 2 XOR-parity LRC G_LRC)
-- =========================================================================

/-- The `4 × 14` Vandermonde parity-check matrix `[H]_{i,j} = α^{i*j}` for RS(14, 10). -/
def rsParityCheck {F : Type*} [Field F] (α : F) : Matrix (Fin 4) (Fin 14) F :=
  fun i j => α ^ (i.val * j.val)

/-- The `10 × 16` generator matrix `G_LRC = [G | ∑_{j=0}^4 g_j | ∑_{j=5}^9 g_j]`. -/
def gLRC {F : Type*} [Field F] (G : Matrix (Fin 10) (Fin 14) F) : Matrix (Fin 10) (Fin 16) F :=
  fun i j =>
    if h : j.val < 14 then G i ⟨j.val, h⟩
    else if j.val = 14 then ∑ s : Fin 5, G i ⟨s.val, by omega⟩
    else ∑ s : Fin 5, G i ⟨s.val + 5, by omega⟩

/-- Theorem 5: Over any binary extension field `F` of size `|F| ≥ 14` with primitive element `α`,
    for any full-rank `10 × 14` generator matrix `G` satisfying `G * Hᵀ = 0`, the length-16 code
    defined by `G_LRC` has locality `5` for all coded blocks and optimal minimum distance `d = 5`
    (optimal among all linear and nonlinear (10, 6) codes of length 16 and locality 5). -/
def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
    14 ≤ Fintype.card F →
    ∀ (α : F), (∀ x : F, x ≠ 0 → ∃ m : ℕ, α ^ m = x) →
    ∀ (G : Matrix (Fin 10) (Fin 14) F),
      Function.Injective (fun x : Fin 10 → F => Matrix.vecMul x G) →
      G * (rsParityCheck α).transpose = 0 →
      ∀ (M : ℝ), 0 < M →
      (∀ i : Fin 16, codeEntropy M (linEncode (gLRC G)) {i} = M / 10) ∧
      codeEntropy M (linEncode (gLRC G)) Finset.univ = M ∧
      hasUniformLocality (linEncode (gLRC G)) 5 ∧
      codeDistance M (linEncode (gLRC G)) = 5 ∧
      ∀ (M' : ℝ) (β : Type) [Fintype β] [DecidableEq β]
        (G' : (Fin 10 → β) → (Fin 16 → β)),
        0 < M' → 2 ≤ Fintype.card β →
        (∀ i : Fin 16, codeEntropy M' G' {i} = M' / 10) →
        codeEntropy M' G' Finset.univ = M' →
        hasUniformLocality G' 5 →
        codeDistance M' G' ≤ 5

theorem prove_claim_10 : claim_10 := by
  intro F _ _ _ _ hq14 α hprim G hGinj hGH M hM
  -- Step 1: |F| is a power of 2 and ≥ 14, hence ≥ 16, so α^0, ..., α^13 are distinct.
  have hq16 : 16 ≤ Fintype.card F := by
    letI : Algebra (ZMod 2) F := ZMod.algebra F 2
    let m : ℕ := Module.finrank (ZMod 2) F
    have hm : Fintype.card F = 2 ^ m := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
    have h4 : 4 ≤ m := by
      by_contra hlt; push Not at hlt
      interval_cases m <;> norm_num at hm <;> omega
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h4
      _ = Fintype.card F := hm.symm
  have hα_ne : α ≠ 0 := by
    intro h0
    have hcard3 : 2 < Fintype.card F := by omega
    have hex : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
      have hcard_pos : 0 < (Finset.univ.erase (0 : F) |>.erase 1).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩),
            Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
    obtain ⟨x, hx0, hx1⟩ := hex
    obtain ⟨m, hm⟩ := hprim x hx0
    cases m with
    | zero => simp at hm; exact hx1 hm.symm
    | succ m => simp [h0] at hm; exact hx0 hm.symm
  let αu : Fˣ := Units.mk0 α hα_ne
  have hord : orderOf αu = Fintype.card F - 1 := by
    have hpos : orderOf αu ≤ Fintype.card F - 1 := by
      have hdvd : orderOf αu ∣ Fintype.card Fˣ := orderOf_dvd_card
      have hle := Nat.le_of_dvd Fintype.card_pos hdvd
      rwa [Fintype.card_units] at hle
    have hge : Fintype.card F - 1 ≤ orderOf αu := by
      have hsurj : (Finset.univ.image (fun m : Fin (orderOf αu) => α ^ m.val)) =
          Finset.univ.erase (0 : F) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
        constructor
        · rintro ⟨m, rfl⟩; exact pow_ne_zero _ hα_ne
        · intro hx
          obtain ⟨m, rfl⟩ := hprim x hx
          refine ⟨⟨m % orderOf αu, Nat.mod_lt _ (orderOf_pos αu)⟩, ?_⟩
          exact congrArg Units.val (pow_mod_orderOf αu m)
      have hc := congrArg Finset.card hsurj
      have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin (orderOf αu))))
        (f := fun m => α ^ m.val)
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at hc
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    omega
  have hpow_inj : Function.Injective (fun j : Fin 14 => α ^ j.val) := by
    intro j₁ j₂ heq
    have hlt1 : j₁.val < orderOf αu := by omega
    have hlt2 : j₂.val < orderOf αu := by omega
    have hequ : αu ^ j₁.val = αu ^ j₂.val := Units.ext (by simpa [αu] using heq)
    exact Fin.ext (pow_injOn_Iio_orderOf hlt1 hlt2 hequ)
  -- Step 2: Any vector in ker(rsParityCheck α) of Hamming weight ≤ 4 is 0.
  have hker_mds : ∀ c : Fin 14 → F, (rsParityCheck α).mulVec c = 0 →
      (Finset.univ.filter (fun j : Fin 14 => c j ≠ 0)).card ≤ 4 → c = 0 := by
    intro c hc hcard
    let supp := Finset.univ.filter (fun j : Fin 14 => c j ≠ 0)
    have hpad : 4 - supp.card ≤ (Finset.univ \ supp).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hpad
    let T := supp ∪ E
    have hdisj : Disjoint supp E := Finset.disjoint_left.mpr fun j hj hje =>
      (Finset.mem_sdiff.mp (hEsub hje)).2 hj
    have hTcard : T.card = 4 := by
      change supp.card ≤ 4 at hcard
      rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
    let eT : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let V : Matrix (Fin 4) (Fin 4) F := (Matrix.vandermonde (fun p : Fin 4 => α ^ (eT p).val.val)).transpose
    have hVdet : V.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i < j := (Finset.mem_Ioi.mp hj)
      refine sub_ne_zero.mpr fun heq => hij.ne' ?_
      have := hpow_inj heq
      exact eT.injective (Subtype.ext this)
    have hmul : V.mulVec (fun p => c (eT p).val) = 0 := by
      funext i
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, rsParityCheck, Pi.zero_apply] at hi ⊢
      have hsum_eq : ∑ j : Fin 14, α ^ (i.val * j.val) * c j =
          ∑ j ∈ T, α ^ (i.val * j.val) * c j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => ?_
        have hns : j ∉ supp := fun hs => hjT (Finset.mem_union_left E hs)
        have hcj : c j = 0 := by
          by_contra hne; exact hns (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hcj]
      rw [hsum_eq, ← Finset.sum_coe_sort T (fun j => α ^ (i.val * j.val) * c j),
          ← Equiv.sum_comp eT] at hi
      simpa [V, Matrix.vandermonde, ← pow_mul, mul_comm] using hi
    have hz : (fun p => c (eT p).val) = 0 := by
      by_contra hne
      exact hVdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hmul⟩)
    funext j
    by_cases hcj : c j = 0
    · exact hcj
    · have hjT : j ∈ T := Finset.mem_union_left E (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
      have := congrFun hz (eT.symm ⟨j, hjT⟩)
      simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact this
  -- Step 3: Any 10 columns of G give an injective projection.
  have hG10_inj : ∀ S : Finset (Fin 14), 10 ≤ S.card →
      Function.Injective (proj S (linEncode G)) := by
    intro S hS x₁ x₂ heq
    let c : Fin 14 → F := Matrix.vecMul (x₁ - x₂) G
    have hHc : (rsParityCheck α).mulVec c = 0 := by
      have h1 : (rsParityCheck α).mulVec (Matrix.vecMul (x₁ - x₂) G) =
          Matrix.vecMul (x₁ - x₂) (G * (rsParityCheck α).transpose) := by
        funext i
        simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      show (rsParityCheck α).mulVec (Matrix.vecMul (x₁ - x₂) G) = 0
      rw [h1, hGH, Matrix.vecMul_zero]
    have hsupp : (Finset.univ.filter (fun j : Fin 14 => c j ≠ 0)).card ≤ 4 := by
      have hsub : Finset.univ.filter (fun j : Fin 14 => c j ≠ 0) ⊆ Finset.univ \ S := by
        intro j hj
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjS => ?_⟩
        have hcj := (Finset.mem_filter.mp hj).2
        apply hcj
        have := congrFun heq ⟨j, hjS⟩
        simp only [proj, linEncode, Matrix.vecMul, dotProduct] at this
        change ∑ l : Fin 10, (x₁ l - x₂ l) * G l j = 0
        have hsub' : ∑ l : Fin 10, (x₁ l - x₂ l) * G l j =
            (∑ l : Fin 10, x₁ l * G l j) - (∑ l : Fin 10, x₂ l * G l j) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [hsub', this, sub_self]
      calc (Finset.univ.filter (fun j : Fin 14 => c j ≠ 0)).card
          ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
        _ = 14 - S.card := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        _ ≤ 4 := by omega
    have hc0 : c = 0 := hker_mds c hHc hsupp
    have hv : Matrix.vecMul x₁ G = Matrix.vecMul x₂ G := by
      funext j
      have := congrFun hc0 j
      simp only [c, Matrix.vecMul, dotProduct, Pi.zero_apply] at this ⊢
      have hsub' : ∑ l : Fin 10, (x₁ l - x₂ l) * G l j =
          (∑ l : Fin 10, x₁ l * G l j) - (∑ l : Fin 10, x₂ l * G l j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
      change ∑ l : Fin 10, (x₁ l - x₂ l) * G l j = 0 at this
      rw [hsub', sub_eq_zero] at this
      exact this
    exact hGinj hv
  -- Helper identities in CharP F 2 for gLRC G.
  have hrow_sum0 : ∀ i : Fin 10, ∑ j : Fin 14, G i j = 0 := by
    intro i
    have := congrFun (congrFun hGH i) ⟨0, by norm_num⟩
    simpa [Matrix.mul_apply, Matrix.transpose_apply, rsParityCheck] using this
  have hLRC_sum14 : ∀ x : Fin 10 → F,
      linEncode (gLRC G) x ⟨14, by norm_num⟩ = ∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val, by omega⟩ := by
    intro x
    simp only [linEncode, Matrix.vecMul, dotProduct, gLRC, show ¬ (14 < 14) by omega,
      dite_false, if_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by simp [show s.val < 14 by omega]
  have hLRC_sum14' : ∀ x : Fin 10 → F,
      (∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val, by omega⟩) +
        linEncode (gLRC G) x ⟨14, by norm_num⟩ = 0 := by
    intro x; rw [hLRC_sum14 x, CharTwo.add_self_eq_zero]
  have hLRC_sum15 : ∀ x : Fin 10 → F,
      linEncode (gLRC G) x ⟨15, by norm_num⟩ = ∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val + 5, by omega⟩ := by
    intro x
    simp only [linEncode, Matrix.vecMul, dotProduct, gLRC, show ¬ (15 < 14) by omega,
      show 15 ≠ 14 by omega, dite_false, if_false]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by simp [show s.val + 5 < 14 by omega]
  have hLRC_sum15' : ∀ x : Fin 10 → F,
      (∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val + 5, by omega⟩) +
        linEncode (gLRC G) x ⟨15, by norm_num⟩ = 0 := by
    intro x; rw [hLRC_sum15 x, CharTwo.add_self_eq_zero]
  have hLRC_sum_tail : ∀ x : Fin 10 → F,
      linEncode (gLRC G) x ⟨14, by norm_num⟩ + linEncode (gLRC G) x ⟨15, by norm_num⟩ +
        ∑ s : Fin 4, linEncode (gLRC G) x ⟨s.val + 10, by omega⟩ = 0 := by
    intro x
    have htot : ∑ j : Fin 14, linEncode G x j = 0 := by
      simp only [linEncode, Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hrow_sum0 i, mul_zero]
    have hsplit : ∑ j : Fin 14, linEncode G x j =
        (∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val, by omega⟩) +
        (∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val + 5, by omega⟩) +
        (∑ s : Fin 4, linEncode (gLRC G) x ⟨s.val + 10, by omega⟩) := by
      have : ∀ (f : Fin 14 → F),
          ∑ j : Fin 14, f j =
            (∑ s : Fin 5, f ⟨s.val, by omega⟩) +
            (∑ s : Fin 5, f ⟨s.val + 5, by omega⟩) +
            (∑ s : Fin 4, f ⟨s.val + 10, by have := s.isLt; omega⟩) := by
        intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
          add_zero, zero_add]
        norm_num; ring
      rw [this (linEncode G x)]
      have hc1 : ∑ s : Fin 5, linEncode G x ⟨s.val, by omega⟩ =
          ∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val, by omega⟩ :=
        Finset.sum_congr rfl fun s _ => by simp [linEncode, Matrix.vecMul, dotProduct, gLRC, show s.val < 14 by omega]
      have hc2 : ∑ s : Fin 5, linEncode G x ⟨s.val + 5, by omega⟩ =
          ∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val + 5, by omega⟩ :=
        Finset.sum_congr rfl fun s _ => by simp [linEncode, Matrix.vecMul, dotProduct, gLRC, show s.val + 5 < 14 by omega]
      have hc3 : ∑ s : Fin 4, linEncode G x ⟨s.val + 10, by omega⟩ =
          ∑ s : Fin 4, linEncode (gLRC G) x ⟨s.val + 10, by omega⟩ :=
        Finset.sum_congr rfl fun s _ => by simp [linEncode, Matrix.vecMul, dotProduct, gLRC, show s.val + 10 < 14 by omega]
      rw [hc1, hc2, hc3]
    rw [hLRC_sum14 x, hLRC_sum15 x, ← hsplit, htot]
  have hcol_sum_eq : ∀ (x : Fin 10 → F) (Ggrp : Finset (Fin 16)),
      ∑ j ∈ Ggrp, linEncode (gLRC G) x j = 0 →
      ∀ j ∈ Ggrp, linEncode (gLRC G) x j = ∑ u ∈ Ggrp.erase j, linEncode (gLRC G) x u := by
    intro x Ggrp hsum j hj
    rw [← Finset.add_sum_erase _ _ hj] at hsum
    have := congrArg (· + ∑ u ∈ Ggrp.erase j, linEncode (gLRC G) x u) hsum
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  -- Step 4: Every column of gLRC G is nonzero, hence codeEntropy {i} = M / 10.
  have hblk : ∀ i : Fin 16, codeEntropy M (linEncode (gLRC G)) {i} = M / 10 := by
    intro i
    refine codeEntropy_linEncode_singleton (by norm_num) hM (gLRC G) i ?_
    by_contra hall0; push Not at hall0
    by_cases hi14 : i.val < 14
    · let S : Finset (Fin 14) := Finset.univ.erase ⟨i.val, hi14⟩
      have hScard : 10 ≤ S.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
      have hlin0 : ∀ j : Fin 10, G j ⟨i.val, hi14⟩ = 0 := fun j => by
        simpa [gLRC, hi14] using hall0 j
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (s := S) (by omega : 9 ≤ S.card)
      let D := insert ⟨i.val, hi14⟩ E
      have hDcard : 10 ≤ D.card := by
        rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hEsub h)).1 rfl), hEcard]
      have hlt : Fintype.card (E → F) < Fintype.card (Fin 10 → F) := by
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hEcard]
        exact Nat.pow_lt_pow_right Fintype.one_lt_card (by norm_num)
      obtain ⟨x₁, x₂, hne, heqE⟩ := Fintype.exists_ne_map_eq_of_card_lt (proj E (linEncode G)) hlt
      apply hne; apply hG10_inj D hDcard; funext ⟨u, hu⟩
      rcases Finset.mem_insert.mp hu with rfl | huE
      · simp [proj, linEncode, Matrix.vecMul, dotProduct, hlin0]
      · exact congrFun heqE ⟨u, huE⟩
    · -- i = 14 or 15: sum of 5 columns of G is nonzero because any 10 columns of G are independent.
      have h5_ne : ∀ (A : Finset (Fin 14)), A.card = 5 →
          ¬ (∀ l : Fin 10, ∑ u ∈ A, G l u = 0) := by
        intro A hA hsum0
        have hrem : 5 ≤ (Finset.univ \ A).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]; norm_num
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        let D := A ∪ B
        let S := A.erase a₀ ∪ B
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB =>
          (Finset.mem_sdiff.mp (hBsub huB)).2 huA
        have hDcard : 10 ≤ D.card := by
          rw [Finset.card_union_of_disjoint hdisj, hA, hBcard]
        have hScard : S.card = 9 := by
          have hd' : Disjoint (A.erase a₀) B := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
          rw [Finset.card_union_of_disjoint hd', Finset.card_erase_of_mem ha₀, hA, hBcard]
        have hlt : Fintype.card (S → F) < Fintype.card (Fin 10 → F) := by
          simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard]
          exact Nat.pow_lt_pow_right Fintype.one_lt_card (by norm_num)
        obtain ⟨x₁, x₂, hne, heqS⟩ := Fintype.exists_ne_map_eq_of_card_lt (proj S (linEncode G)) hlt
        apply hne; apply hG10_inj D hDcard; funext ⟨u, hu⟩
        by_cases hua : u = a₀
        · subst u
          have hsum_x : ∀ x : Fin 10 → F, ∑ w ∈ A, linEncode G x w = 0 := fun x => by
            simp only [linEncode, Matrix.vecMul, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun l _ => by rw [← Finset.mul_sum, hsum0 l, mul_zero]
          have h1 := hsum_x x₁; have h2 := hsum_x x₂
          rw [← Finset.add_sum_erase _ _ ha₀] at h1 h2
          have hs : ∑ w ∈ A.erase a₀, linEncode G x₁ w = ∑ w ∈ A.erase a₀, linEncode G x₂ w :=
            Finset.sum_congr rfl fun w hw => congrFun heqS ⟨w, Finset.mem_union_left B hw⟩
          simp only [proj]; linear_combination h1 - h2 - hs
        · have huS : u ∈ S := by
            rcases Finset.mem_union.mp hu with huA | huB
            · exact Finset.mem_union_left B (Finset.mem_erase.mpr ⟨hua, huA⟩)
            · exact Finset.mem_union_right _ huB
          exact congrFun heqS ⟨u, huS⟩
      by_cases hi14' : i.val = 14
      · let A : Finset (Fin 14) := Finset.univ.filter (fun u => u.val < 5)
        have hAcard : A.card = 5 := by decide
        refine h5_ne A hAcard fun l => ?_
        have := hall0 l
        simp only [gLRC, hi14', show ¬ (14 < 14) by omega, dite_false, if_true] at this
        have hseq : ∑ u ∈ A, G l u = ∑ s : Fin 5, G l ⟨s.val, by omega⟩ := by
          refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun s _ => ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hseq, this]
      · have hi15 : i.val = 15 := by have := i.isLt; omega
        let A : Finset (Fin 14) := Finset.univ.filter (fun u => 5 ≤ u.val ∧ u.val < 10)
        have hAcard : A.card = 5 := by decide
        refine h5_ne A hAcard fun l => ?_
        have := hall0 l
        simp only [gLRC, hi15, show ¬ (15 < 14) by omega, show 15 ≠ 14 by omega, dite_false, if_false] at this
        have hseq : ∑ u ∈ A, G l u = ∑ s : Fin 5, G l ⟨s.val + 5, by omega⟩ := by
          refine Finset.sum_bij (fun u hu => ⟨u.val - 5, by have := (Finset.mem_filter.mp hu).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun u₁ h₁ u₂ h₂ h => Fin.ext (by
              have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
              have hv : u₁.val - 5 = u₂.val - 5 := by simpa using congrArg Fin.val h
              omega))
            (fun s _ => ⟨⟨s.val + 5, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := s.isLt; omega, by dsimp only; have := s.isLt; omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            (fun u hu => by
              congr 1; apply Fin.ext; dsimp only; have := (Finset.mem_filter.mp hu).2; omega)
        rw [hseq, this]
  have hfull : codeEntropy M (linEncode (gLRC G)) Finset.univ = M := by
    refine (codeEntropy_eq_M_iff (by norm_num) hM Fintype.one_lt_card _ _).mpr fun x₁ x₂ heq => ?_
    exact hG10_inj Finset.univ (by simp) (funext fun ⟨j, _⟩ => by
      have := congrFun heq ⟨⟨j.val, by omega⟩, Finset.mem_univ _⟩
      simpa [proj, linEncode, Matrix.vecMul, dotProduct, gLRC, j.isLt] using this)
  -- Step 5: Locality 5 for all 16 coded blocks via the 3 aligned 6-groups.
  have hloc : hasUniformLocality (linEncode (gLRC G)) 5 := by
    let G1 : Finset (Fin 16) := Finset.univ.filter (fun j => j.val < 5 ∨ j.val = 14)
    let G2 : Finset (Fin 16) := Finset.univ.filter (fun j => (5 ≤ j.val ∧ j.val < 10) ∨ j.val = 15)
    let G3 : Finset (Fin 16) := Finset.univ.filter (fun j => 10 ≤ j.val)
    have hG1c : G1.card = 6 := by decide
    have hG2c : G2.card = 6 := by decide
    have hG3c : G3.card = 6 := by decide
    have hG1s : ∀ x : Fin 10 → F, ∑ j ∈ G1, linEncode (gLRC G) x j = 0 := fun x => by
      have h1 : ∑ j ∈ G1, linEncode (gLRC G) x j =
          (∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val, by omega⟩) +
          linEncode (gLRC G) x ⟨14, by norm_num⟩ := by
        have h : G1 = (Finset.univ.image (fun s : Fin 5 => (⟨s.val, by omega⟩ : Fin 16))) ∪
            {⟨14, by norm_num⟩} := by
          ext j; simp only [G1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro (h | h); exact Or.inl ⟨⟨j.val, h⟩, rfl⟩; exact Or.inr h
          · rintro (⟨s, hs⟩ | h); exact Or.inl (by rw [← hs]; exact s.isLt); exact Or.inr h
        rw [h, Finset.sum_union (Finset.disjoint_singleton_right.mpr fun hm => by
              obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
              have hv : s.val = 14 := congrArg Fin.val hs
              have := s.isLt; omega),
            Finset.sum_singleton, Finset.sum_image (fun s₁ _ s₂ _ he => Fin.ext (by
              simpa using congrArg Fin.val he))]
      rw [h1, hLRC_sum14' x]
    have hG2s : ∀ x : Fin 10 → F, ∑ j ∈ G2, linEncode (gLRC G) x j = 0 := fun x => by
      have h1 : ∑ j ∈ G2, linEncode (gLRC G) x j =
          (∑ s : Fin 5, linEncode (gLRC G) x ⟨s.val + 5, by omega⟩) +
          linEncode (gLRC G) x ⟨15, by norm_num⟩ := by
        have h : G2 = (Finset.univ.image (fun s : Fin 5 => (⟨s.val + 5, by omega⟩ : Fin 16))) ∪
            {⟨15, by norm_num⟩} := by
          ext j; simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro (⟨h5, h10⟩ | h)
            · exact Or.inl ⟨⟨j.val - 5, by omega⟩, by dsimp only; omega⟩
            · exact Or.inr h
          · rintro (⟨s, hs⟩ | h)
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr h
        rw [h, Finset.sum_union (Finset.disjoint_singleton_right.mpr fun hm => by
              obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
              have hv : s.val + 5 = 15 := congrArg Fin.val hs
              have := s.isLt; omega),
            Finset.sum_singleton, Finset.sum_image (fun s₁ _ s₂ _ he => Fin.ext (by
              have hv : s₁.val + 5 = s₂.val + 5 := congrArg Fin.val he; omega))]
      rw [h1, hLRC_sum15' x]
    have hG3s : ∀ x : Fin 10 → F, ∑ j ∈ G3, linEncode (gLRC G) x j = 0 := fun x => by
      have h1 : ∑ j ∈ G3, linEncode (gLRC G) x j =
          linEncode (gLRC G) x ⟨14, by norm_num⟩ + linEncode (gLRC G) x ⟨15, by norm_num⟩ +
          ∑ s : Fin 4, linEncode (gLRC G) x ⟨s.val + 10, by omega⟩ := by
        have h : G3 = {⟨14, by norm_num⟩, ⟨15, by norm_num⟩} ∪
            Finset.univ.image (fun s : Fin 4 => (⟨s.val + 10, by omega⟩ : Fin 16)) := by
          ext j; simp only [G3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Fin.ext_iff]
          constructor
          · intro h10
            by_cases h14 : j.val = 14
            · exact Or.inl (Or.inl h14)
            · by_cases h15 : j.val = 15
              · exact Or.inl (Or.inr h15)
              · exact Or.inr ⟨⟨j.val - 10, by have := j.isLt; omega⟩, by dsimp only; omega⟩
          · rintro ((h | h) | ⟨s, hs⟩)
            · omega
            · omega
            · omega
        have hd : Disjoint ({⟨14, by norm_num⟩, ⟨15, by norm_num⟩} : Finset (Fin 16))
            (Finset.univ.image (fun s : Fin 4 => (⟨s.val + 10, by omega⟩ : Fin 16))) := by
          refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1
          have := s.isLt; omega
        rw [h, Finset.sum_union hd, Finset.sum_pair (by decide),
            Finset.sum_image (fun s₁ _ s₂ _ he => Fin.ext (by
              have hv : s₁.val + 10 = s₂.val + 10 := congrArg Fin.val he; omega))]
      rw [h1, hLRC_sum_tail x]
    intro i
    by_cases h1 : i ∈ G1
    · refine ⟨G1.erase i, Finset.notMem_erase i G1,
        by rw [Finset.card_erase_of_mem h1, hG1c],
        fun y => ∑ u : G1.erase i, y u, fun x => ?_⟩
      dsimp only
      rw [hcol_sum_eq x G1 (hG1s x) i h1, ← Finset.sum_coe_sort (G1.erase i)]
      rfl
    · by_cases h2 : i ∈ G2
      · refine ⟨G2.erase i, Finset.notMem_erase i G2,
          by rw [Finset.card_erase_of_mem h2, hG2c],
          fun y => ∑ u : G2.erase i, y u, fun x => ?_⟩
        dsimp only
        rw [hcol_sum_eq x G2 (hG2s x) i h2, ← Finset.sum_coe_sort (G2.erase i)]
        rfl
      · have h3 : i ∈ G3 := by
          simp only [G1, G2, G3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
          omega
        refine ⟨G3.erase i, Finset.notMem_erase i G3,
          by rw [Finset.card_erase_of_mem h3, hG3c],
          fun y => ∑ u : G3.erase i, y u, fun x => ?_⟩
        dsimp only
        rw [hcol_sum_eq x G3 (hG3s x) i h3, ← Finset.sum_coe_sort (G3.erase i)]
        rfl
  -- Step 6: Distance d = 5.
  have hd_ge : 5 ≤ codeDistance M (linEncode (gLRC G)) := by
    refine le_codeDistance_of_forall M (linEncode (gLRC G)) (by norm_num) fun S hS => ?_
    refine (codeEntropy_eq_M_iff (by norm_num) hM Fintype.one_lt_card _ S).mpr fun x₁ x₂ heq => ?_
    let S14 : Finset (Fin 14) := Finset.univ.filter (fun j => (⟨j.val, by omega⟩ : Fin 16) ∈ S)
    have hS14 : 10 ≤ S14.card := by
      have hbad : (S.filter (fun j : Fin 16 => ¬ j.val < 14)).card ≤ 2 := by
        calc (S.filter (fun j : Fin 16 => ¬ j.val < 14)).card
            ≤ (Finset.univ.filter (fun j : Fin 16 => ¬ j.val < 14)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ = 2 := by decide
      have hgood : (S.filter (fun j : Fin 16 => j.val < 14)).card = S14.card := by
        refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).1⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩,
            Fin.ext rfl⟩)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun j : Fin 16 => j.val < 14)
      omega
    exact hG10_inj S14 hS14 (funext fun ⟨j, hj⟩ => by
      have := congrFun heq ⟨⟨j.val, by omega⟩, (Finset.mem_filter.mp hj).2⟩
      simpa [proj, linEncode, Matrix.vecMul, dotProduct, gLRC, j.isLt] using this)
  have hd_le : codeDistance M (linEncode (gLRC G)) ≤ 5 := by
    let S : Finset (Fin 16) := Finset.univ.filter (fun j => j.val < 5 ∨ 10 ≤ j.val)
    let S' : Finset (Fin 16) := Finset.univ.filter (fun j => j.val < 4 ∨ (10 ≤ j.val ∧ j.val ≠ 13))
    have hSc : S.card = 11 := by decide
    have hS'c : S'.card = 9 := by decide
    have hlt : codeEntropy M (linEncode (gLRC G)) S < M := by
      by_contra hge; push Not at hge
      have hinj := (codeEntropy_eq_M_iff (by norm_num) hM Fintype.one_lt_card _ S).mp
        (le_antisymm (codeEntropy_le_M (by norm_num) hM Fintype.one_lt_card _ S) hge)
      have hcard_lt : Fintype.card (S' → F) < Fintype.card (Fin 10 → F) := by
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hS'c]
        exact Nat.pow_lt_pow_right Fintype.one_lt_card (by norm_num)
      obtain ⟨x₁, x₂, hne, heqS'⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (proj S' (linEncode (gLRC G))) hcard_lt
      apply hne; apply hinj; funext ⟨j, hj⟩
      by_cases hmem : j ∈ S'
      · exact congrFun heqS' ⟨j, hmem⟩
      · have hcase : j.val = 4 ∨ j.val = 13 := by
          simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hj hmem; omega
        rcases hcase with h4 | h13
        · have hj_eq : j = ⟨4, by norm_num⟩ := Fin.ext h4
          subst hj_eq
          have h1 := hLRC_sum14 x₁; have h2 := hLRC_sum14 x₂
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd] at h1 h2
          have e0 := congrFun heqS' ⟨⟨0, by norm_num⟩, by decide⟩
          have e1 := congrFun heqS' ⟨⟨1, by norm_num⟩, by decide⟩
          have e2 := congrFun heqS' ⟨⟨2, by norm_num⟩, by decide⟩
          have e3 := congrFun heqS' ⟨⟨3, by norm_num⟩, by decide⟩
          have e14 := congrFun heqS' ⟨⟨14, by norm_num⟩, by decide⟩
          simp only [proj] at e0 e1 e2 e3 e14 ⊢
          linear_combination h2 - h1 - e0 - e1 - e2 - e3 + e14
        · have hj_eq : j = ⟨13, by norm_num⟩ := Fin.ext h13
          subst hj_eq
          have h1 := hLRC_sum_tail x₁; have h2 := hLRC_sum_tail x₂
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd] at h1 h2
          have e10 := congrFun heqS' ⟨⟨10, by norm_num⟩, by decide⟩
          have e11 := congrFun heqS' ⟨⟨11, by norm_num⟩, by decide⟩
          have e12 := congrFun heqS' ⟨⟨12, by norm_num⟩, by decide⟩
          have e14 := congrFun heqS' ⟨⟨14, by norm_num⟩, by decide⟩
          have e15 := congrFun heqS' ⟨⟨15, by norm_num⟩, by decide⟩
          simp only [proj] at e10 e11 e12 e14 e15 ⊢
          linear_combination h1 - h2 - e10 - e11 - e12 - e14 - e15
    have := codeDistance_le_of_exists M (linEncode (gLRC G)) S hlt
    omega
  -- Step 7: Optimality d ≤ 5 for ALL linear and nonlinear (10, 6) codes of length 16, locality 5.
  have hopt : ∀ (M' : ℝ) (β : Type) [Fintype β] [DecidableEq β]
      (G' : (Fin 10 → β) → (Fin 16 → β)),
      0 < M' → 2 ≤ Fintype.card β →
      (∀ i : Fin 16, codeEntropy M' G' {i} = M' / 10) →
      codeEntropy M' G' Finset.univ = M' →
      hasUniformLocality G' 5 →
      codeDistance M' G' ≤ 5 := by
    intro M' β _ _ G' hM' hq' _ hfull' hloc'
    have hqpos : 0 < Fintype.card β := by omega
    have hlogpos : 0 < Real.log (Fintype.card β) :=
      Real.log_pos (by exact_mod_cast (show 1 < Fintype.card β by omega))
    -- Pad each repair set R_i to exact card 5 so Γ i has exact card 6.
    have hexΓ : ∀ i : Fin 16, ∃ R : Finset (Fin 16), i ∉ R ∧ R.card = 5 ∧
        ∃ f : (R → β) → β, ∀ x, G' x i = f (proj R G' x) := by
      intro i
      obtain ⟨R₀, hiR₀, hR₀le, f₀, hf₀⟩ := hloc' i
      have hrem : 5 - R₀.card ≤ ((Finset.univ.erase i) \ R₀).card := by
        have hsub : R₀ ⊆ Finset.univ.erase i := fun u hu =>
          Finset.mem_erase.mpr ⟨fun he => hiR₀ (he ▸ hu), Finset.mem_univ u⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint R₀ E := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (hEsub h2)).2 h1
      refine ⟨R₀ ∪ E, by
        simp only [Finset.mem_union, not_or]
        exact ⟨hiR₀, fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hEsub h)).1).1 rfl⟩,
        by rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega,
        fun y => f₀ (fun u => y ⟨u.val, Finset.mem_union_left E u.property⟩),
        fun x => hf₀ x⟩
    choose R hRnot hRcard f hf using hexΓ
    let Γ (i : Fin 16) : Finset (Fin 16) := insert i (R i)
    have hΓcard : ∀ i : Fin 16, (Γ i).card = 6 := fun i => by
      rw [Finset.card_insert_of_notMem (hRnot i), hRcard i]
    -- Since 6 ∤ 16, there exist two distinct overlapping groups Γ i₁ ≠ Γ i₂.
    have hex_ov : ∃ i₁ i₂ : Fin 16, Γ i₁ ≠ Γ i₂ ∧ (Γ i₁ ∩ Γ i₂).Nonempty := by
      by_contra hno
      push Not at hno
      let fam : Finset (Finset (Fin 16)) := Finset.univ.image Γ
      have hdisj : Set.PairwiseDisjoint (fam : Set (Finset (Fin 16))) id := by
        intro A hA B hB hne
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hB
        exact Finset.disjoint_iff_inter_eq_empty.mpr (hno i₁ i₂ hne)
      have hunion : fam.biUnion id = Finset.univ := by
        ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        exact ⟨Γ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, Finset.mem_insert_self i (R i)⟩
      have hcard_eq : 16 = fam.card * 6 := by
        have hsum : ∑ A ∈ fam, (id A).card = fam.card * 6 := by
          have : ∀ A ∈ fam, (id A).card = 6 := fun A hA => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact hΓcard i
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
        calc 16 = (Finset.univ : Finset (Fin 16)).card := by simp
          _ = (fam.biUnion id).card := by rw [hunion]
          _ = ∑ A ∈ fam, (id A).card := Finset.card_biUnion hdisj
          _ = fam.card * 6 := hsum
      omega
    obtain ⟨i₁, i₂, hΓne, hnonempty⟩ := hex_ov
    -- Helper: any subset S with |S| ≤ 11 and rawEntropy G' S ≤ (|S| - 2) * log q yields d ≤ 5.
    have hfinish : ∀ S : Finset (Fin 16), S.card ≤ 11 →
        rawEntropy G' S < ((S.card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) →
        codeDistance M' G' ≤ 5 := by
      intro S hSc hSlt
      have hrem : 11 - S.card ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (hTsub h2)).2 h1
      have hSTcard : (S ∪ T).card = 11 := by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
      have hSpos : 1 ≤ S.card := by
        by_contra h0
        have : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst this
        have hnn := rawEntropy_nonneg hqpos G' ∅
        simp at hSlt; linarith
      have hraw_lt : rawEntropy G' (S ∪ T) < 10 * Real.log (Fintype.card β) := by
        calc rawEntropy G' (S ∪ T)
            ≤ rawEntropy G' S + rawEntropy G' T := rawEntropy_union_le hqpos G' S T
          _ ≤ rawEntropy G' S + (T.card : ℝ) * Real.log (Fintype.card β) := by
              linarith [rawEntropy_le_card_log hqpos G' T]
          _ < ((S.card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) +
              (T.card : ℝ) * Real.log (Fintype.card β) := by linarith
          _ = 10 * Real.log (Fintype.card β) := by
              rw [← add_mul]; congr 1
              exact_mod_cast (show (S.card - 1) + T.card = 10 by omega)
      have hce_lt : codeEntropy M' G' (S ∪ T) < M' := by
        rw [codeEntropy]
        have hs := codeEntropy_scale_pos (by norm_num : 1 ≤ 10) hM' hq'
        have := mul_lt_mul_of_pos_left hraw_lt hs
        have hsimp : (M' / ((10 : ℝ) * Real.log (Fintype.card β))) *
            (10 * Real.log (Fintype.card β)) = M' := by field_simp [hlogpos.ne']
        linarith
      have := codeDistance_le_of_exists M' G' (S ∪ T) hce_lt
      omega
    let I : Finset (Fin 16) := Γ i₁ ∩ Γ i₂
    have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr hnonempty
    have hI_le5 : I.card ≤ 5 := by
      by_contra hgt
      have hge6 : 6 ≤ I.card := by omega
      have he1 : I = Γ i₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hΓcard]; omega)
      have he2 : I = Γ i₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hΓcard]; omega)
      exact hΓne (he1.symm.trans he2)
    have hUcard : (Γ i₁ ∪ Γ i₂).card = 12 - I.card := by
      have := Finset.card_union_add_card_inter (Γ i₁) (Γ i₂)
      rw [hΓcard i₁, hΓcard i₂] at this
      change (Γ i₁ ∪ Γ i₂).card = 12 - (Γ i₁ ∩ Γ i₂).card
      omega
    have hU_le11 : (Γ i₁ ∪ Γ i₂).card ≤ 11 := by omega
    by_cases hcase : i₁ ∉ Γ i₂ ∨ i₂ ∉ Γ i₁
    · -- Case 1: one representative lies outside the other group ⇒ rawEntropy(G₁ ∪ G₂) ≤ |U| - 2.
      have hle2 : ∀ a b : Fin 16, a ∉ Γ b →
          rawEntropy G' (Γ a ∪ Γ b) ≤ (((Γ a ∪ Γ b).card - 2 : ℕ) : ℝ) * Real.log (Fintype.card β) := by
        intro a b hanb
        have hab : a ≠ b := fun he => hanb (by subst he; exact Finset.mem_insert_self a (R a))
        let U := Γ a ∪ Γ b
        let core := (U.erase a).erase b
        have hRa : R a ⊆ insert b core := fun u hu => by
          by_cases hub : u = b
          · exact hub ▸ Finset.mem_insert_self b core
          · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
            · exact fun he => hRnot a (he ▸ hu)
            · exact Finset.mem_union_left (Γ b) (Finset.mem_insert_of_mem hu)
        have hRb : R b ⊆ core := fun u hu =>
          Finset.mem_erase.mpr ⟨fun he => hRnot b (he ▸ hu), Finset.mem_erase.mpr
            ⟨fun he => hanb (he ▸ Finset.mem_insert_of_mem hu),
             Finset.mem_union_right (Γ a) (Finset.mem_insert_of_mem hu)⟩⟩
        have hUeq : U = insert a (insert b core) := by
          ext u; simp only [U, core, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hu
            by_cases ha : u = a; exact Or.inl ha
            by_cases hb : u = b; exact Or.inr (Or.inl hb)
            exact Or.inr (Or.inr ⟨hb, ha, hu⟩)
          · rintro (hu | hu | ⟨_, _, hu⟩)
            · rw [hu]; exact Finset.mem_union_left _ (Finset.mem_insert_self a (R a))
            · rw [hu]; exact Finset.mem_union_right _ (Finset.mem_insert_self b (R b))
            · exact hu
        have hcore_card : core.card = U.card - 2 := by
          have hb_mem : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_union_right _ (Finset.mem_insert_self b (R b))⟩
          have ha_mem : a ∈ U := Finset.mem_union_left _ (Finset.mem_insert_self a (R a))
          rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem]
          omega
        have hRHS : U.card - 2 = core.card := hcore_card.symm
        change rawEntropy G' U ≤ ((U.card - 2 : ℕ) : ℝ) * Real.log (Fintype.card β)
        rw [hRHS, hUeq, rawEntropy_union_det hqpos G' (insert b core) (R a) a hRa (f a) (hf a),
            rawEntropy_union_det hqpos G' core (R b) b hRb (f b) (hf b)]
        exact rawEntropy_le_card_log hqpos G' core
      rcases hcase with h1 | h2
      · have := hle2 i₁ i₂ h1
        have h2U : 2 ≤ (Γ i₁ ∪ Γ i₂).card := by omega
        exact hfinish (Γ i₁ ∪ Γ i₂) hU_le11 (lt_of_le_of_lt this (mul_lt_mul_of_pos_right
          (by exact_mod_cast (by omega : (Γ i₁ ∪ Γ i₂).card - 2 < (Γ i₁ ∪ Γ i₂).card - 1)) hlogpos))
      · have := hle2 i₂ i₁ h2
        rw [Finset.union_comm] at this
        have h2U : 2 ≤ (Γ i₁ ∪ Γ i₂).card := by omega
        exact hfinish (Γ i₁ ∪ Γ i₂) hU_le11 (lt_of_le_of_lt this (mul_lt_mul_of_pos_right
          (by exact_mod_cast (by omega : (Γ i₁ ∪ Γ i₂).card - 2 < (Γ i₁ ∪ Γ i₂).card - 1)) hlogpos))
    · -- Case 2: i₁ ∈ Γ i₂ and i₂ ∈ Γ i₁ (so |I| ≥ 2).
      push Not at hcase
      have hi12 : i₁ ≠ i₂ := fun he => hΓne (by rw [he])
      have hi1I : i₁ ∈ I := Finset.mem_inter.mpr ⟨Finset.mem_insert_self i₁ (R i₁), hcase.1⟩
      have hi2I : i₂ ∈ I := Finset.mem_inter.mpr ⟨hcase.2, Finset.mem_insert_self i₂ (R i₂)⟩
      have hU_le_1 : rawEntropy G' (Γ i₁ ∪ Γ i₂) ≤
          (((Γ i₁ ∪ Γ i₂).card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) := by
        have hRsub : R i₁ ⊆ (Γ i₁ ∪ Γ i₂).erase i₁ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun he => hRnot i₁ (he ▸ hu),
            Finset.mem_union_left _ (Finset.mem_insert_of_mem hu)⟩
        have hins : Γ i₁ ∪ Γ i₂ = insert i₁ ((Γ i₁ ∪ Γ i₂).erase i₁) :=
          (Finset.insert_erase (Finset.mem_union_left _ (Finset.mem_insert_self i₁ (R i₁)))).symm
        have hstep := rawEntropy_union_det hqpos G' ((Γ i₁ ∪ Γ i₂).erase i₁) (R i₁) i₁ hRsub (f i₁) (hf i₁)
        rw [← hins] at hstep
        rw [hstep]
        have := rawEntropy_le_card_log hqpos G' ((Γ i₁ ∪ Γ i₂).erase i₁)
        rw [Finset.card_erase_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self i₁ (R i₁)))] at this
        exact this
      by_cases hlt_max : rawEntropy G' (Γ i₁ ∪ Γ i₂) <
          (((Γ i₁ ∪ Γ i₂).card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β)
      · exact hfinish (Γ i₁ ∪ Γ i₂) hU_le11 hlt_max
      · -- Equality forces proj ((Γ i₁ ∪ Γ i₂).erase i₁) to be surjective, hence i₁ depends only on I \ {i₁}!
        have heq_max : rawEntropy G' (Γ i₁ ∪ Γ i₂) =
            (((Γ i₁ ∪ Γ i₂).card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) :=
          le_antisymm hU_le_1 (le_of_not_gt hlt_max)
        let D := (Γ i₁ ∪ Γ i₂).erase i₁
        have hDcard : D.card = (Γ i₁ ∪ Γ i₂).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self i₁ (R i₁)))
        have hRsub : R i₁ ⊆ D := fun u hu =>
          Finset.mem_erase.mpr ⟨fun he => hRnot i₁ (he ▸ hu),
            Finset.mem_union_left _ (Finset.mem_insert_of_mem hu)⟩
        have hDraw : rawEntropy G' D = (D.card : ℝ) * Real.log (Fintype.card β) := by
          have hins : Γ i₁ ∪ Γ i₂ = insert i₁ D :=
            (Finset.insert_erase (Finset.mem_union_left _ (Finset.mem_insert_self i₁ (R i₁)))).symm
          have hstep := rawEntropy_union_det hqpos G' D (R i₁) i₁ hRsub (f i₁) (hf i₁)
          rw [← hins] at hstep
          rw [hstep] at heq_max
          rwa [hDcard]
        have hsurj : Function.Surjective (proj D G') :=
          surjective_of_rawEntropy_eq_card_log hqpos G' D hDraw
        -- Using surjectivity on D, f i₁ does not depend on coordinates in R i₁ \ I!
        have hi2D : i₂ ∈ D := Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_union_right _ (Finset.mem_insert_self i₂ (R i₂))⟩
        have hdet_I : ∀ x₁ x₂ : Fin 10 → β,
            proj (I.erase i₁) G' x₁ = proj (I.erase i₁) G' x₂ →
            G' x₁ i₁ = G' x₂ i₁ := by
          intro x₁ x₂ heqI
          have hhi : i₂ ∈ R i₁ := by
            rcases Finset.mem_insert.mp hcase.2 with h | h
            · exact absurd h hi12.symm
            · exact h
          have hcomp : ∀ (y₂ : β) (yA : R i₁ → β) (yB : R i₂ → β)
              (hagree : ∀ u : Fin 16, ∀ h1 : u ∈ R i₁, ∀ h2 : u ∈ R i₂, yA ⟨u, h1⟩ = yB ⟨u, h2⟩)
              (hy2A : yA ⟨i₂, hhi⟩ = y₂),
              ∃ y1 : β, y1 = f i₁ yA ∧
                y₂ = f i₂ (fun u => if h1 : u.val = i₁ then y1 else yB u) := by
            intro y₂ yA yB hagree hy2A
            let target : D → β := fun ⟨u, huD⟩ =>
              if hu1 : u ∈ R i₁ then yA ⟨u, hu1⟩
              else yB ⟨u, by
                have huU := (Finset.mem_erase.mp huD).2
                have hu_ne1 := (Finset.mem_erase.mp huD).1
                rcases Finset.mem_union.mp huU with hΓ1 | hΓ2
                · rcases Finset.mem_insert.mp hΓ1 with rfl | hR1
                  · exact absurd rfl hu_ne1
                  · exact absurd hR1 hu1
                · rcases Finset.mem_insert.mp hΓ2 with rfl | hR2
                  · exact absurd hhi hu1
                  · exact hR2⟩
            obtain ⟨x, hx⟩ := hsurj target
            refine ⟨G' x i₁, ?_, ?_⟩
            · rw [hf i₁ x]; congr 1; funext ⟨u, hu⟩
              have := congrFun hx ⟨u, hRsub hu⟩
              simpa [proj, target, hu] using this
            · have hi2_eq : G' x i₂ = y₂ := by
                have hi2R1 : i₂ ∈ R i₁ := by
                  rcases Finset.mem_insert.mp hcase.2 with h | h
                  · exact absurd h hi12.symm
                  · exact h
                have := congrFun hx ⟨i₂, hi2D⟩
                simpa [proj, target, hi2R1, hy2A] using this
              rw [← hi2_eq, hf i₂ x]; congr 1; funext ⟨u, hu⟩
              by_cases hu1 : u = i₁
              · subst hu1; simp [proj]
              · have huD : u ∈ D := Finset.mem_erase.mpr ⟨hu1, Finset.mem_union_right _ (Finset.mem_insert_of_mem hu)⟩
                have := congrFun hx ⟨u, huD⟩
                simp only [proj, hu1, dite_false] at this ⊢
                rw [this]
                simp only [target]
                split_ifs with hr1
                · exact hagree u hr1 hu
                · rfl
          -- Fix an arbitrary b₀ ∈ β and any two completions agreeing on I.erase i₁.
          have hpair : ∀ (xA xB : Fin 10 → β),
              proj (I.erase i₁) G' xA = proj (I.erase i₁) G' xB →
              G' xA i₁ = G' xB i₁ := by
            intro xA xB heqAB
            let fA : β → β := fun y2 => f i₁ (fun u => if u.val = i₂ then y2 else G' xA u.val)
            let fB : β → β := fun y2 => f i₁ (fun u => if u.val = i₂ then y2 else G' xB u.val)
            let g0 : β → β := fun y1 => f i₂ (fun u => if u.val = i₁ then y1 else G' xA u.val)
            have hi2R1 : i₂ ∈ R i₁ := by
              rcases Finset.mem_insert.mp hcase.2 with h | h
              · exact absurd h hi12.symm
              · exact h
            have hleftA : ∀ y2 : β, g0 (fA y2) = y2 := fun y2 => by
              obtain ⟨y1, hy1, hy2⟩ := hcomp y2
                (fun u => if u.val = i₂ then y2 else G' xA u.val)
                (fun u => G' xA u.val)
                (fun u h1 h2 => by
                  have hne2 : u ≠ i₂ := fun he => hRnot i₂ (he ▸ h2)
                  simp [hne2])
                (by simp)
              rw [hy1] at hy2
              exact hy2.symm
            have hleftB : ∀ y2 : β, g0 (fB y2) = y2 := fun y2 => by
              obtain ⟨y1, hy1, hy2⟩ := hcomp y2
                (fun u => if u.val = i₂ then y2 else G' xB u.val)
                (fun u => G' xA u.val)
                (fun u h1 h2 => by
                  have hne2 : u ≠ i₂ := fun he => hRnot i₂ (he ▸ h2)
                  have hne1 : u ≠ i₁ := fun he => hRnot i₁ (he ▸ h1)
                  have huI : u ∈ I.erase i₁ := Finset.mem_erase.mpr ⟨hne1,
                    Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩⟩
                  simp only [hne2, if_false]
                  exact (congrFun heqAB ⟨u, huI⟩).symm)
                (by simp)
              rw [hy1] at hy2
              exact hy2.symm
            have hg0_surj : Function.Surjective g0 := fun y2 => ⟨fA y2, hleftA y2⟩
            have hg0_inj : Function.Injective g0 := Finite.injective_iff_surjective.mpr hg0_surj
            have hAB_eq : fA (G' xA i₂) = fB (G' xA i₂) :=
              hg0_inj ((hleftA (G' xA i₂)).trans (hleftB (G' xA i₂)).symm)
            have hxAi2 : G' xA i₂ = G' xB i₂ :=
              congrFun heqAB ⟨i₂, Finset.mem_erase.mpr ⟨hi12.symm, hi2I⟩⟩
            have h1 : G' xA i₁ = fA (G' xA i₂) := by
              rw [hf i₁ xA]; congr 1; funext ⟨u, _⟩
              by_cases hu : u = i₂ <;> simp [proj, hu]
            have h2 : G' xB i₁ = fB (G' xA i₂) := by
              rw [hf i₁ xB]; congr 1; funext ⟨u, _⟩
              by_cases hu : u = i₂ <;> simp [proj, hu, hxAi2]
            rw [h1, h2, hAB_eq]
          exact hpair x₁ x₂ heqI
        -- Hence rawEntropy G' I ≤ |I| - 1!
        have hI_ent : rawEntropy G' I ≤ ((I.card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) := by
          have hIeq : rawEntropy G' I = rawEntropy G' (I.erase i₁) := by
            refine rawEntropy_eq_of_fiber_equiv hqpos G' I (I.erase i₁) fun x x' => ?_
            constructor
            · intro h; funext u; exact congrFun h ⟨u.val, Finset.mem_of_mem_erase u.property⟩
            · intro h; funext u
              by_cases hu : u.val = i₁
              · have := hdet_I x x' h; simpa [proj, hu] using this
              · exact congrFun h ⟨u.val, Finset.mem_erase.mpr ⟨hu, u.property⟩⟩
          rw [hIeq]
          have := rawEntropy_le_card_log hqpos G' (I.erase i₁)
          rwa [Finset.card_erase_of_mem hi1I] at this
        -- Pick ANY a ∉ I; then |I ∪ Γ a| ≤ 5 + 6 = 11 and rawEntropy(I ∪ Γ a) ≤ |I ∪ Γ a| - 2!
        have hex_a : ∃ a : Fin 16, a ∉ I := by
          by_contra hall; push Not at hall
          have := Finset.card_le_univ I
          have h16 : (Finset.univ : Finset (Fin 16)).card ≤ I.card :=
            Finset.card_le_card (fun u _ => hall u)
          rw [Finset.card_univ, Fintype.card_fin] at h16; omega
        obtain ⟨a, haI⟩ := hex_a
        let S := I ∪ Γ a
        have haS : a ∈ Γ a \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self a (R a), haI⟩
        have hSc_le : S.card ≤ 11 := by
          have h1 := Finset.card_union_le I (Γ a)
          rw [hΓcard a] at h1
          change (I ∪ Γ a).card ≤ 11; omega
        have hdiff_pos : 1 ≤ (Γ a \ I).card := Finset.card_pos.mpr ⟨a, haS⟩
        have hS_card_eq : S.card = I.card + (Γ a \ I).card := by
          have h1 : S = I ∪ (Γ a \ I) := by simp [S, Finset.union_sdiff_self_eq_union]
          rw [h1, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        have hS_ent : rawEntropy G' S ≤ ((S.card - 2 : ℕ) : ℝ) * Real.log (Fintype.card β) := by
          have hset : S = insert a (I ∪ R a) := by
            ext u; simp [S, Γ, or_left_comm]
          have hrawS : rawEntropy G' S = rawEntropy G' (I ∪ R a) := by
            rw [hset, rawEntropy_union_det hqpos G' (I ∪ R a) (R a) a Finset.subset_union_right (f a) (hf a)]
          rw [hrawS]
          have h1 : I ∪ R a = I ∪ (R a \ I) := by simp [Finset.union_sdiff_self_eq_union]
          rw [h1]
          have h2 : rawEntropy G' (I ∪ (R a \ I)) ≤ rawEntropy G' I + rawEntropy G' (R a \ I) :=
            rawEntropy_union_le hqpos G' I (R a \ I)
          have h3 := rawEntropy_le_card_log hqpos G' (R a \ I)
          have hRdiff_card : (R a \ I).card = (Γ a \ I).card - 1 := by
            have heq : Γ a \ I = insert a (R a \ I) := by
              ext u; simp only [Γ, Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hu, hni⟩; exact Or.inl rfl; exact Or.inr ⟨hu, hni⟩
              · rintro (rfl | ⟨hu, hni⟩); exact ⟨Or.inl rfl, haI⟩; exact ⟨Or.inr hu, hni⟩
            have hna : a ∉ R a \ I := fun h => hRnot a (Finset.mem_sdiff.mp h).1
            rw [heq, Finset.card_insert_of_notMem hna]; omega
          have hcast : ((I.card - 1 : ℕ) : ℝ) + (((Γ a \ I).card - 1 : ℕ) : ℝ) =
              ((S.card - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show (I.card - 1) + ((Γ a \ I).card - 1) = S.card - 2 by omega)
          rw [hRdiff_card] at h3
          calc rawEntropy G' (I ∪ (R a \ I))
              ≤ rawEntropy G' I + rawEntropy G' (R a \ I) := h2
            _ ≤ ((I.card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) +
                (((Γ a \ I).card - 1 : ℕ) : ℝ) * Real.log (Fintype.card β) :=
                  add_le_add hI_ent h3
            _ = ((S.card - 2 : ℕ) : ℝ) * Real.log (Fintype.card β) := by
                  rw [← add_mul, hcast]
        have hS_ge2 : 2 ≤ S.card := by omega
        exact hfinish S hSc_le (lt_of_le_of_lt hS_ent (mul_lt_mul_of_pos_right
          (by exact_mod_cast (by omega : S.card - 2 < S.card - 1)) hlogpos))
  exact ⟨hblk, hfull, hloc, le_antisymm hd_le hd_ge, hopt⟩

-- =========================================================================
-- Claim 8: Lemma 3 (`lem:RLNC`) — RLNC success probability + Jaggi deterministic algorithm

/-- Standard basis vector `e_i : Fin k → F`. -/
private def stdBasis {F : Type*} [CommRing F] {k : ℕ} (i : Fin k) : Fin k → F :=
  fun j => if j = i then 1 else 0

/-- Dot product of two length-`k` vectors over a field. -/
private def vdot {F : Type*} [CommRing F] {k : ℕ} (u v : Fin k → F) : F :=
  ∑ j : Fin k, u j * v j

/-- Schwartz-Zippel Lemma for nonzero multivariate polynomials over a finite field. -/
private lemma schwartz_zippel_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) F), P ≠ 0 →
      (Finset.univ.filter (fun a : Fin m → F => MvPolynomial.eval a P = 0)).card ≤
        P.totalDegree * (Fintype.card F) ^ (m - 1) := by
  intro m
  induction m with
  | zero =>
    intro P hP
    have hsurj : Function.Surjective (MvPolynomial.C : F →+* MvPolynomial (Fin 0) F) := by
      intro q
      refine MvPolynomial.induction_on (motive := fun q => ∃ c : F, MvPolynomial.C c = q) q
        (fun c => ⟨c, rfl⟩) ?_ ?_
      · intro p₁ p₂ h₁ h₂
        obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
        exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
      · intro p i _; exact Fin.elim0 i
    obtain ⟨c, rfl⟩ := hsurj P
    have hc : c ≠ 0 := fun h0 => hP (by simp [h0])
    have hemp : Finset.univ.filter (fun a : Fin 0 → F => MvPolynomial.eval a (MvPolynomial.C c) = 0) = ∅ := by
      ext a; simp [MvPolynomial.eval_C, hc]
    simp [hemp, hc]
  | succ m ih =>
    intro P hP
    let Q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P
    have hQne : Q ≠ 0 := fun h0 => hP ((MvPolynomial.finSuccEquiv F m).injective (by simpa [Q] using h0))
    let d := Q.natDegree
    have hc_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hcoeff_eq : ∀ (p : MvPolynomial (Fin (m + 1)) F) (i : ℕ) (t : Fin m →₀ ℕ),
        ((MvPolynomial.finSuccEquiv F m p).coeff i).coeff t = p.coeff (t.cons i) := by
      intro p
      refine MvPolynomial.induction_on
        (motive := fun p => ∀ (i : ℕ) (t : Fin m →₀ ℕ),
          ((MvPolynomial.finSuccEquiv F m p).coeff i).coeff t = p.coeff (t.cons i))
        p ?_ ?_ ?_
      · intro c i t
        simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
          Polynomial.coeff_C, MvPolynomial.coeff_C]
        by_cases hi : i = 0
        · subst i
          by_cases ht : t = 0
          · subst t; simp
          · have hne : t.cons 0 ≠ 0 := fun h => ht (by
              ext u; simpa using congrArg (fun f => f u.succ) h)
            simp only [RingHom.comp_apply, Polynomial.coeff_C_zero, MvPolynomial.coeff_C,
              if_neg (Ne.symm ht), if_neg hne.symm]
        · have hne : t.cons i ≠ 0 := fun h => hi (by
            have := congrArg (fun f => f 0) h; simpa using this)
          simp [Polynomial.coeff_C, hi, hne.symm]
      · intro p₁ p₂ ih₁ ih₂ i t
        simp [map_add, Polynomial.coeff_add, ih₁, ih₂]
      · intro p j ihp i t
        rw [map_mul, MvPolynomial.coeff_mul_X']
        refine Fin.cases ?_ (fun j' => ?_) j
        · rw [MvPolynomial.finSuccEquiv_X_zero]
          by_cases hi : i = 0
          · subst i
            have hns : (0 : Fin (m + 1)) ∉ (t.cons 0).support := by
              simp [Finsupp.mem_support_iff]
            simp [Polynomial.coeff_mul_X_zero, hns]
          · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
            rw [Polynomial.coeff_mul_X]
            have hs : (0 : Fin (m + 1)) ∈ (t.cons (i' + 1)).support := by
              simp [Finsupp.mem_support_iff]
            simp only [hs, ite_true, ihp]
            exact congrArg p.coeff (Finsupp.ext fun u => Fin.cases (by simp) (fun _ => by simp) u)
        · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_mul_C, MvPolynomial.coeff_mul_X']
          by_cases ht : j' ∈ t.support
          · have hs : j'.succ ∈ (t.cons i).support := by
              simpa [Finsupp.mem_support_iff] using ht
            simp only [ht, hs, ite_true, ihp]
            exact congrArg p.coeff (Finsupp.ext fun u => Fin.cases (by simp) (fun u' => by
              by_cases hu : u' = j'
              · subst hu; simp
              · simp [hu]) u)
          · have hns : j'.succ ∉ (t.cons i).support := by
              simpa [Finsupp.mem_support_iff] using ht
            simp only [ht, hns, ite_false, MvPolynomial.coeff_zero]
    have hdeg_sum : (Q.coeff d).totalDegree + d ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
      by_cases hcs : (Q.coeff d).support.Nonempty
      · obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup _ hcs (fun t => t.sum fun _ e => e)
        rw [hmax]
        let s : Fin (m + 1) →₀ ℕ := t.cons d
        have hs_ne : P.coeff s ≠ 0 := by
          have h1 : (Q.coeff d).coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
          rwa [hcoeff_eq P d t] at h1
        have hs_mem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs_ne
        have hsum_s : (s.sum fun _ e => e) = (t.sum fun _ e => e) + d := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Fin.sum_univ_succ]
          simp [s, add_comm]
        rw [← hsum_s]
        exact Finset.le_sup (f := fun u => u.sum fun _ e => e) hs_mem
      · exfalso
        have hempty := Finset.not_nonempty_iff_eq_empty.mp hcs
        apply hc_ne
        ext t
        rw [MvPolynomial.coeff_zero]
        by_contra ht
        have : t ∈ (Q.coeff d).support := MvPolynomial.mem_support_iff.mpr ht
        rw [hempty] at this
        exact Finset.notMem_empty t this
    -- Split (Fin (m+1) → F) via Fin.cons into (b : F) × (a : Fin m → F).
    let equiv : F × (Fin m → F) ≃ (Fin (m + 1) → F) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨b, a⟩ => by simp
        right_inv := fun f => by funext i; refine Fin.cases (by simp) (fun j => by simp) i }
    have hcard_eq : (Finset.univ.filter (fun f : Fin (m + 1) → F => MvPolynomial.eval f P = 0)).card =
        ∑ a : Fin m → F, (Finset.univ.filter (fun b : F => (Q.map (MvPolynomial.eval a)).eval b = 0)).card := by
      have h1 : (Finset.univ.filter (fun f : Fin (m + 1) → F => MvPolynomial.eval f P = 0)).card =
          (Finset.univ.filter (fun p : F × (Fin m → F) => MvPolynomial.eval (Fin.cons p.1 p.2) P = 0)).card := by
        refine Finset.card_bij (fun f _ => equiv.symm f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          have : Fin.cons (equiv.symm f).1 (equiv.symm f).2 = f := equiv.apply_symm_apply f
          rwa [this]
        · intro f₁ _ f₂ _ h; exact equiv.symm.injective h
        · intro p hp
          refine ⟨equiv p, ?_, equiv.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hev : MvPolynomial.eval (Fin.cons b a) P = (Q.map (MvPolynomial.eval a)).eval b := by
        refine MvPolynomial.induction_on
          (motive := fun p => MvPolynomial.eval (Fin.cons b a) p =
            ((MvPolynomial.finSuccEquiv F m p).map (MvPolynomial.eval a)).eval b) P ?_ ?_ ?_
        · intro c; simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
        · intro p₁ p₂ ih₁ ih₂; simp [map_add, ih₁, ih₂]
        · intro p j ihp; simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ihp]
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.eval_X]
          · simp [MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.eval_X]
      rw [hev]
    rw [hcard_eq]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin m → F)))
      (p := fun a : Fin m → F => MvPolynomial.eval a (Q.coeff d) = 0)
      (f := fun a => (Finset.univ.filter (fun b : F => (Q.map (MvPolynomial.eval a)).eval b = 0)).card)
    rw [← hsplit]
    have hbad : ∑ a ∈ Finset.univ.filter (fun a : Fin m → F => MvPolynomial.eval a (Q.coeff d) = 0),
        (Finset.univ.filter (fun b : F => (Q.map (MvPolynomial.eval a)).eval b = 0)).card ≤
        (Q.coeff d).totalDegree * (Fintype.card F) ^ m := by
      calc _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin m → F => MvPolynomial.eval a (Q.coeff d) = 0),
              Fintype.card F := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
        _ = (Finset.univ.filter (fun a : Fin m → F => MvPolynomial.eval a (Q.coeff d) = 0)).card *
              Fintype.card F := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ((Q.coeff d).totalDegree * (Fintype.card F) ^ (m - 1)) * Fintype.card F :=
              Nat.mul_le_mul_right _ (ih (Q.coeff d) hc_ne)
        _ = (Q.coeff d).totalDegree * (Fintype.card F) ^ m := by
              cases m with
              | zero =>
                have : (Q.coeff d).totalDegree = 0 := by
                  rw [MvPolynomial.totalDegree]
                  refine le_antisymm (Finset.sup_le fun t _ => ?_) (Nat.zero_le _)
                  rw [Finsupp.sum]
                  exact (Finset.sum_eq_zero fun i _ => Fin.elim0 i).le
                simp [this]
              | succ m' => simp [pow_succ, mul_assoc]
    have hgood : ∑ a ∈ Finset.univ.filter (fun a : Fin m → F => ¬ MvPolynomial.eval a (Q.coeff d) = 0),
        (Finset.univ.filter (fun b : F => (Q.map (MvPolynomial.eval a)).eval b = 0)).card ≤
        d * (Fintype.card F) ^ m := by
      calc _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin m → F => ¬ MvPolynomial.eval a (Q.coeff d) = 0), d := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha_ne : MvPolynomial.eval a (Q.coeff d) ≠ 0 := (Finset.mem_filter.mp ha).2
              let q := Q.map (MvPolynomial.eval a)
              have hq_ne : q ≠ 0 := fun hq0 => by
                have := congrArg (fun p : Polynomial F => p.coeff d) hq0
                simp [q, Polynomial.coeff_map, ha_ne] at this
              have hsub : (Finset.univ.filter (fun b : F => q.eval b = 0)) ⊆ q.roots.toFinset := by
                intro b hb
                exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (Finset.mem_filter.mp hb).2)
              calc (Finset.univ.filter (fun b : F => q.eval b = 0)).card
                  ≤ q.roots.card := le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
                _ ≤ q.natDegree := q.card_roots'
                _ ≤ d := Polynomial.natDegree_map_le
        _ = (Finset.univ.filter (fun a : Fin m → F => ¬ MvPolynomial.eval a (Q.coeff d) = 0)).card * d := by
              simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (Fintype.card F) ^ m * d := by
              refine Nat.mul_le_mul_right d ?_
              simpa [Fintype.card_fun, Fintype.card_fin] using
                Finset.card_le_univ (Finset.univ.filter (fun a : Fin m → F => ¬ MvPolynomial.eval a (Q.coeff d) = 0))
        _ = d * (Fintype.card F) ^ m := mul_comm _ _
    simp only [Nat.add_sub_cancel]
    calc _ ≤ (Q.coeff d).totalDegree * (Fintype.card F) ^ m + d * (Fintype.card F) ^ m :=
            Nat.add_le_add hbad hgood
      _ = ((Q.coeff d).totalDegree + d) * (Fintype.card F) ^ m := (add_mul _ _ _).symm
      _ ≤ P.totalDegree * (Fintype.card F) ^ m := Nat.mul_le_mul_right _ hdeg_sum

/-- Schwartz-Zippel for any finite variable type `σ`. -/
private lemma schwartz_zippel {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial σ F) (hP : P ≠ 0) :
    (Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a P = 0)).card ≤
      P.totalDegree * (Fintype.card F) ^ (Fintype.card σ - 1) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) F := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := fun h0 => hP (by
    have := congrArg (MvPolynomial.rename e.symm) h0
    simpa [P', MvPolynomial.rename_rename] using this)
  have hdeg : P'.totalDegree ≤ P.totalDegree := by
    exact MvPolynomial.totalDegree_rename_le e P
  have hcard : (Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a P = 0)).card =
      (Finset.univ.filter (fun a' : Fin (Fintype.card σ) → F => MvPolynomial.eval a' P' = 0)).card := by
    refine Finset.card_bij (fun a _ j => a (e.symm j)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa [P', MvPolynomial.eval_rename, Function.comp_def] using ha
    · intro a₁ _ a₂ _ h
      funext i
      have := congrFun h (e i)
      simpa using this
    · intro a' ha'
      refine ⟨fun i => a' (e i), ?_, funext fun j => by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      simpa [P', MvPolynomial.eval_rename, Function.comp_def] using ha'
  rw [hcard]
  exact le_trans (schwartz_zippel_fin (Fintype.card σ) P' hP') (Nat.mul_le_mul_right _ hdeg)

/-- Degree of a polynomial `P` in a block of variables `S : Finset σ`. -/
private noncomputable def blockDeg {σ F : Type*} [CommRing F]
    (S : Finset σ) (P : MvPolynomial σ F) : ℕ :=
  P.support.sup (fun s => ∑ v ∈ S, s v)

/-- `blockDeg` of a product is at most the sum of `blockDeg`s. -/
private lemma blockDeg_prod_le {σ F ι : Type*} [CommRing F] [DecidableEq ι]
    (S : Finset σ) (t : Finset ι) (f : ι → MvPolynomial σ F) :
    blockDeg S (∏ i ∈ t, f i) ≤ ∑ i ∈ t, blockDeg S (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, blockDeg]
    refine Finset.sup_le fun s hs => ?_
    have : s = 0 := by
      have := MvPolynomial.mem_support_iff.mp hs
      by_contra hne
      simp [MvPolynomial.coeff_one, Ne.symm hne] at this
    simp [this]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    simp only [blockDeg]
    refine Finset.sup_le fun s hs => ?_
    have hcoeff := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨⟨s₁, s₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hs_eq : s₁ + s₂ = s := by simpa using hmem
    have h1 : s₁ ∈ (f i).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : s₂ ∈ (∏ j ∈ t, f j).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    rw [← hs_eq]
    have hsum : ∑ v ∈ S, (s₁ + s₂) v = (∑ v ∈ S, s₁ v) + (∑ v ∈ S, s₂ v) := by
      simp [Finsupp.add_apply, Finset.sum_add_distrib]
    rw [hsum]
    exact Nat.add_le_add (Finset.le_sup (f := fun u => ∑ v ∈ S, u v) h1)
      (Finset.le_sup (f := fun u => ∑ v ∈ S, u v) h2)

/-- Block-wise Schwartz-Zippel: if `η` disjoint blocks each have `blockDeg ≤ T ≤ |F|`,
    then `Pr[P(a) ≠ 0] ≥ (1 - T / |F|)^η`. -/
private lemma block_schwartz_zippel {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ (η : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ] (blocks : Fin η → Finset σ)
      (_hdisj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (blocks e₁) (blocks e₂))
      (T : ℕ) (_hT : T ≤ Fintype.card F)
      (P : MvPolynomial σ F) (_hP : P ≠ 0)
      (_hcover : ∀ v : σ, ∃ e : Fin η, v ∈ blocks e)
      (_hdeg : ∀ e : Fin η, blockDeg (blocks e) P ≤ T),
      (1 - (T : ℝ) / (Fintype.card F : ℝ)) ^ η ≤
        ((Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a P ≠ 0)).card : ℝ) /
          (Fintype.card F : ℝ) ^ (Fintype.card σ) := by
  intro η
  induction η with
  | zero =>
    intro σ _ _ blocks _ T _ P hP hcover _
    have hempty : IsEmpty σ := ⟨fun v => Fin.elim0 (hcover v).choose⟩
    have hsurj : Function.Surjective (MvPolynomial.C : F →+* MvPolynomial σ F) := by
      intro q
      refine MvPolynomial.induction_on (motive := fun q => ∃ c : F, MvPolynomial.C c = q) q
        (fun c => ⟨c, rfl⟩) ?_ ?_
      · rintro p₁ p₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, map_add _ _ _⟩
      · rintro p i _; exact hempty.elim i
    obtain ⟨c, rfl⟩ := hsurj P
    have hc : c ≠ 0 := fun h0 => hP (by simp [h0])
    have hall : Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a (MvPolynomial.C c) ≠ 0) = Finset.univ := by
      ext a; simp [MvPolynomial.eval_C, hc]
    rw [hall, pow_zero, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, div_self]
    exact (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _).ne'
  | succ η ih =>
    intro σ _ _ blocks hdisj T hT P hP hcover hdeg
    let B0 : Finset σ := blocks 0
    let R : Finset σ := Finset.univ \ B0
    have hBR_disj : Disjoint B0 R := Finset.disjoint_sdiff
    have hBR_union : B0 ∪ R = Finset.univ := by
      ext v; simp [B0, R, em]
    have hcard_split : B0.card + R.card = Fintype.card σ := by
      rw [← Finset.card_union_of_disjoint hBR_disj, hBR_union, Finset.card_univ]
    -- Re-express P as a polynomial over B0 with coefficients in MvPolynomial R F via sumAlgEquiv.
    let eσ : σ ≃ B0 ⊕ R :=
      { toFun := fun v => if hv : v ∈ B0 then Sum.inl ⟨v, hv⟩
                          else Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
        invFun := fun s => match s with | Sum.inl v => v.val | Sum.inr v => v.val
        left_inv := fun v => by by_cases hv : v ∈ B0 <;> simp [hv]
        right_inv := fun s => by
          cases s with
          | inl v => simp [v.property]
          | inr v => have := (Finset.mem_sdiff.mp v.property).2; simp [this] }
    let Q : MvPolynomial B0 (MvPolynomial R F) :=
      (MvPolynomial.sumAlgEquiv F B0 R) (MvPolynomial.rename eσ P)
    have hQne : Q ≠ 0 := by
      intro h0; apply hP
      have h1 : MvPolynomial.rename eσ P = 0 := (MvPolynomial.sumAlgEquiv F B0 R).injective (by simpa [Q] using h0)
      have h2 := congrArg (MvPolynomial.rename eσ.symm) h1
      simpa [MvPolynomial.rename_rename] using h2
    obtain ⟨m0, hm0⟩ : ∃ m0 : B0 →₀ ℕ, Q.coeff m0 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hQne (MvPolynomial.ext _ _ fun m => by simpa using hno m)
    -- Coefficient polynomial c := Q.coeff m0 has blockDeg ≤ T on all remaining blocks.
    let c : MvPolynomial R F := Q.coeff m0
    have hblocksR : ∀ e : Fin η, blocks e.succ ⊆ R := fun e v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
        Finset.disjoint_left.mp (hdisj e.succ 0 (Fin.succ_ne_zero e)) hv⟩
    let blocks' (e : Fin η) : Finset R := Finset.univ.filter (fun u : R => u.val ∈ blocks e.succ)
    let sOf (m0 : B0 →₀ ℕ) (r : R →₀ ℕ) : σ →₀ ℕ :=
      m0.mapDomain Subtype.val + r.mapDomain Subtype.val
    have hsOf_B0 : ∀ (m0 : B0 →₀ ℕ) (r : R →₀ ℕ) (u : B0), sOf m0 r u.val = m0 u := by
      intro m0 r u
      simp only [sOf, Finsupp.add_apply]
      have h1 : m0.mapDomain Subtype.val u.val = m0 u := by
        simp [Finsupp.mapDomain_apply, Subtype.val_injective]
      have h2 : r.mapDomain Subtype.val u.val = 0 :=
        Finsupp.mapDomain_notin_range r u.val fun ⟨⟨v, hv⟩, heq⟩ =>
          (Finset.mem_sdiff.mp hv).2 (by rw [show v = u.val from heq]; exact u.property)
      simp [h1, h2]
    have hsOf_R : ∀ (m0 : B0 →₀ ℕ) (r : R →₀ ℕ) (u : R), sOf m0 r u.val = r u := by
      intro m0 r u
      simp only [sOf, Finsupp.add_apply]
      have h1 : m0.mapDomain Subtype.val u.val = 0 :=
        Finsupp.mapDomain_notin_range m0 u.val fun ⟨⟨v, hv⟩, heq⟩ =>
          (Finset.mem_sdiff.mp u.property).2 (heq ▸ hv)
      have h2 : r.mapDomain Subtype.val u.val = r u := by
        simp [Finsupp.mapDomain_apply, Subtype.val_injective]
      simp [h1, h2]
    have hsplit_s : ∀ s : σ →₀ ℕ,
        s = sOf (s.comapDomain Subtype.val Subtype.val_injective.injOn)
                (s.comapDomain Subtype.val Subtype.val_injective.injOn) := by
      intro s; ext v
      by_cases hv : v ∈ B0
      · have := hsOf_B0 (s.comapDomain Subtype.val Subtype.val_injective.injOn)
          (s.comapDomain Subtype.val Subtype.val_injective.injOn) ⟨v, hv⟩
        simpa [Finsupp.comapDomain_apply] using this.symm
      · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        have := hsOf_R (s.comapDomain Subtype.val Subtype.val_injective.injOn)
          (s.comapDomain Subtype.val Subtype.val_injective.injOn) ⟨v, hvR⟩
        simpa [Finsupp.comapDomain_apply] using this.symm
    have hQ_coeff : ∀ (p : MvPolynomial σ F) (m : B0 →₀ ℕ) (r : R →₀ ℕ),
        (((MvPolynomial.sumAlgEquiv F B0 R) (MvPolynomial.rename eσ p)).coeff m).coeff r =
          p.coeff (sOf m r) := by
      intro p
      refine MvPolynomial.induction_on
        (motive := fun p => ∀ (m : B0 →₀ ℕ) (r : R →₀ ℕ),
          (((MvPolynomial.sumAlgEquiv F B0 R) (MvPolynomial.rename eσ p)).coeff m).coeff r =
            p.coeff (sOf m r))
        p ?_ ?_ ?_
      · intro a m r
        simp only [MvPolynomial.rename_C, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C]
        have hs0 : sOf m r = 0 ↔ m = 0 ∧ r = 0 := by
          constructor
          · intro h
            refine ⟨Finsupp.ext fun u => by simpa [hsOf_B0] using congrArg (fun f => f u.val) h,
                    Finsupp.ext fun u => by simpa [hsOf_R] using congrArg (fun f => f u.val) h⟩
          · rintro ⟨rfl, rfl⟩; simp [sOf]
        by_cases hm : m = 0
        · by_cases hr : r = 0
          · subst hm; subst hr
            simp [hs0.mpr ⟨rfl, rfl⟩]
          · subst hm
            have hns : sOf 0 r ≠ 0 := fun h => hr (hs0.mp h).2
            simp [MvPolynomial.coeff_C, hr, Ne.symm hr, hns, hns.symm]
        · have hns : sOf m r ≠ 0 := fun h => hm (hs0.mp h).1
          simp [MvPolynomial.coeff_C, hm, Ne.symm hm, hns, hns.symm]
      · intro p₁ p₂ ih₁ ih₂ m r
        simp [map_add, ih₁ m r, ih₂ m r]
      · intro p v ih m r
        rw [map_mul, map_mul, MvPolynomial.rename_X]
        by_cases hv : v ∈ B0
        · have hev : eσ v = Sum.inl ⟨v, hv⟩ := by simp [eσ, hv]
          rw [hev, MvPolynomial.sumAlgEquiv_X_inl]
          rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          by_cases hm : (⟨v, hv⟩ : B0) ∈ m.support
          · have hs : v ∈ (sOf m r).support := by
              rw [Finsupp.mem_support_iff, hsOf_B0 m r ⟨v, hv⟩]
              exact Finsupp.mem_support_iff.mp hm
            simp only [hm, hs, ite_true, ih]
            exact congrArg p.coeff (Finsupp.ext fun w => by
              by_cases hw : w ∈ B0
              · by_cases hwv : w = v
                · subst hwv
                  rw [hsOf_B0 (m - _) r ⟨w, hw⟩, Finsupp.tsub_apply, Finsupp.tsub_apply,
                      hsOf_B0 m r ⟨w, hw⟩, Finsupp.single_eq_same, Finsupp.single_eq_same]
                · have hne : (⟨w, hw⟩ : B0) ≠ ⟨v, hv⟩ := fun h => hwv (congrArg Subtype.val h)
                  rw [hsOf_B0 (m - _) r ⟨w, hw⟩, Finsupp.tsub_apply, Finsupp.tsub_apply,
                      hsOf_B0 m r ⟨w, hw⟩, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hwv]
              · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
                have hne : w ≠ v := fun h => hw (by rw [h]; exact hv)
                rw [hsOf_R (m - _) r ⟨w, hwR⟩, Finsupp.tsub_apply,
                    hsOf_R m r ⟨w, hwR⟩, Finsupp.single_eq_of_ne hne, Nat.sub_zero])
          · have hns : v ∉ (sOf m r).support := by
              rw [Finsupp.mem_support_iff, hsOf_B0 m r ⟨v, hv⟩]
              exact not_not.mpr (Finsupp.notMem_support_iff.mp hm)
            simp only [hm, hns, ite_false]
            rfl
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          have hev : eσ v = Sum.inr ⟨v, hvR⟩ := by simp [eσ, hv]
          rw [hev, MvPolynomial.sumAlgEquiv_X_inr]
          rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
              mul_comm (MvPolynomial.X (⟨v, hvR⟩ : R)) _, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          by_cases hr : (⟨v, hvR⟩ : R) ∈ r.support
          · have hs : v ∈ (sOf m r).support := by
              rw [Finsupp.mem_support_iff, hsOf_R m r ⟨v, hvR⟩]
              exact Finsupp.mem_support_iff.mp hr
            simp only [hr, hs, ite_true, ih]
            exact congrArg p.coeff (Finsupp.ext fun w => by
              by_cases hw : w ∈ B0
              · have hne : w ≠ v := fun h => hv (by rw [← h]; exact hw)
                rw [hsOf_B0 m (r - _) ⟨w, hw⟩, Finsupp.tsub_apply,
                    hsOf_B0 m r ⟨w, hw⟩, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
              · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
                by_cases hwv : w = v
                · subst hwv
                  rw [hsOf_R m (r - _) ⟨w, hwR⟩, Finsupp.tsub_apply, Finsupp.tsub_apply,
                      hsOf_R m r ⟨w, hwR⟩, Finsupp.single_eq_same, Finsupp.single_eq_same]
                · have hne : (⟨w, hwR⟩ : R) ≠ ⟨v, hvR⟩ := fun h => hwv (congrArg Subtype.val h)
                  rw [hsOf_R m (r - _) ⟨w, hwR⟩, Finsupp.tsub_apply, Finsupp.tsub_apply,
                      hsOf_R m r ⟨w, hwR⟩, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hwv])
          · have hns : v ∉ (sOf m r).support := by
              rw [Finsupp.mem_support_iff, hsOf_R m r ⟨v, hvR⟩]
              exact not_not.mpr (Finsupp.notMem_support_iff.mp hr)
            simp only [hr, hns, ite_false, MvPolynomial.coeff_zero]
    have hc_coeff_eq : ∀ (r : R →₀ ℕ), c.coeff r = P.coeff (sOf m0 r) :=
      fun r => hQ_coeff P m0 r
    -- Evaluate P at a pair (a0, aR) and apply IH on c + Schwartz-Zippel on Q.map (eval aR).
    have hqR : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hIH := ih (σ := R) blocks'
      (fun e₁ e₂ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
        Finset.disjoint_left.mp (hdisj e₁.succ e₂.succ (Fin.succ_inj.not.mpr hne))
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      T hT c hm0
      (fun u => by
        obtain ⟨e, he⟩ := hcover u.val
        cases e using Fin.cases with
        | zero => exact absurd he (Finset.mem_sdiff.mp u.property).2
        | succ e' => exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ u, he⟩⟩)
      (fun e => by
        simp only [blockDeg]
        refine Finset.sup_le fun r hr => ?_
        have hrc : c.coeff r ≠ 0 := MvPolynomial.mem_support_iff.mp hr
        rw [hc_coeff_eq r] at hrc
        have hs_mem := MvPolynomial.mem_support_iff.mpr hrc
        have hle := Finset.le_sup (f := fun s => ∑ v ∈ blocks e.succ, s v) hs_mem
        have heq_sum : ∑ u ∈ blocks' e, r u = ∑ v ∈ blocks e.succ, sOf m0 r v := by
          refine Finset.sum_bij (fun u _ => u.val)
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, hblocksR e hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
            (fun u _ => (hsOf_R m0 r u).symm)
        rw [heq_sum]
        exact le_trans hle (hdeg e.succ))
    have hgoodR_bound : ∀ aR : R → F, MvPolynomial.eval aR c ≠ 0 →
        (1 - (T : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ B0.card ≤
          ((Finset.univ.filter (fun a0 : B0 → F =>
            MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P ≠ 0)).card : ℝ) := by
      intro aR haR
      let p0 : MvPolynomial B0 F := MvPolynomial.map (MvPolynomial.eval aR) Q
      have hp0_ne : p0 ≠ 0 := fun h0 => by
        have := congrArg (fun q : MvPolynomial B0 F => q.coeff m0) h0
        simp [p0, MvPolynomial.coeff_map, c, haR] at this
      have hp0_deg : p0.totalDegree ≤ T := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hmc : (MvPolynomial.eval aR (Q.coeff m)) ≠ 0 := by
          simpa [p0, MvPolynomial.coeff_map] using MvPolynomial.mem_support_iff.mp hm
        have hQcm_ne : Q.coeff m ≠ 0 := fun h0 => hmc (by simp [h0])
        obtain ⟨r, hr⟩ : ∃ r : R →₀ ℕ, (Q.coeff m).coeff r ≠ 0 := by
          by_contra hno; push Not at hno
          exact hQcm_ne (MvPolynomial.ext _ _ fun r => by simpa using hno r)
        have hs_mem : sOf m r ∈ P.support :=
          MvPolynomial.mem_support_iff.mpr (by simpa [Q, hQ_coeff] using hr)
        have hle := Finset.le_sup (f := fun s => ∑ v ∈ B0, s v) hs_mem
        have heq_m : (m.sum fun _ e => e) = ∑ v ∈ B0, sOf m r v := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          refine Finset.sum_bij (fun u _ => u.val) (fun u _ => u.property)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
            (fun u _ => (hsOf_B0 m r u).symm)
        rw [heq_m]
        exact le_trans hle (hdeg 0)
      have hsz := schwartz_zippel p0 hp0_ne
      have hcard_B0 : Fintype.card B0 = B0.card := Fintype.card_coe B0
      have hcompl : (Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 ≠ 0)).card +
          (Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 = 0)).card =
          (Fintype.card F) ^ B0.card := by
        rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
            Fintype.card_fun, hcard_B0]
      have hzero_le : ((Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 = 0)).card : ℝ) ≤
          (T : ℝ) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ B0.card := by
        by_cases hB0 : B0.card = 0
        · have hdeg0 : p0.totalDegree = 0 := by
            rw [MvPolynomial.totalDegree]
            refine le_antisymm (Finset.sup_le fun s _ => ?_) (Nat.zero_le _)
            have hBe : B0 = ∅ := Finset.card_eq_zero.mp hB0
            rw [Finsupp.sum]
            exact (Finset.sum_eq_zero fun u _ =>
              False.elim (Finset.notMem_empty u.val (by rw [← hBe]; exact u.property))).le
          rw [hdeg0, zero_mul] at hsz
          have : (Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 = 0)).card = 0 := by omega
          rw [this, Nat.cast_zero]; positivity
        · have h1 : (Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 = 0)).card ≤
              T * (Fintype.card F) ^ (B0.card - 1) := by
            rw [hcard_B0] at hsz
            exact le_trans hsz (Nat.mul_le_mul_right _ hp0_deg)
          have h1R : ((Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 = 0)).card : ℝ) ≤
              (T : ℝ) * (Fintype.card F : ℝ) ^ (B0.card - 1) := by exact_mod_cast h1
          have hpow : (Fintype.card F : ℝ) ^ B0.card =
              (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (B0.card - 1) := by
            conv_lhs => rw [show B0.card = (B0.card - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow]; field_simp [hqR.ne']; linarith
      have htotR : ((Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 ≠ 0)).card : ℝ) +
          ((Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 = 0)).card : ℝ) =
          (Fintype.card F : ℝ) ^ B0.card := by exact_mod_cast hcompl
      have heq_f : ∀ a0 : B0 → F, MvPolynomial.eval a0 p0 =
          MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P := by
        intro a0
        refine MvPolynomial.induction_on
          (motive := fun P =>
            MvPolynomial.eval a0 (MvPolynomial.map (MvPolynomial.eval aR)
              ((MvPolynomial.sumAlgEquiv F B0 R) (MvPolynomial.rename eσ P))) =
            MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P)
          P ?_ ?_ ?_
        · intro x; simp [p0, Q]
        · intro p₁ p₂ ih₁ ih₂; simp [p0, Q, map_add, ih₁, ih₂]
        · intro p v ih
          simp only [p0, Q, map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X] at ih ⊢
          congr 1
          cases he : eσ v with
          | inl u =>
            rw [MvPolynomial.sumAlgEquiv_X_inl]; simp [MvPolynomial.eval_X]
          | inr u =>
            rw [MvPolynomial.sumAlgEquiv_X_inr]; simp [MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hcard_eq : (Finset.univ.filter (fun a0 : B0 → F => MvPolynomial.eval a0 p0 ≠ 0)).card =
          (Finset.univ.filter (fun a0 : B0 → F =>
            MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P ≠ 0)).card := by
        congr 1; ext a0; simp [heq_f a0]
      rw [← hcard_eq]; linarith
    have h1T_nn : 0 ≤ 1 - (T : ℝ) / (Fintype.card F : ℝ) := by
      have : (T : ℝ) / (Fintype.card F : ℝ) ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hT)
      linarith
    have htot_ge :
        ((Finset.univ.filter (fun aR : R → F => MvPolynomial.eval aR c ≠ 0)).card : ℝ) *
          ((1 - (T : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ B0.card) ≤
        ((Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a P ≠ 0)).card : ℝ) := by
      have hsplit : (Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a P ≠ 0)).card =
          ∑ aR : R → F, (Finset.univ.filter (fun a0 : B0 → F =>
            MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P ≠ 0)).card := by
        let eqA : (σ → F) ≃ (R → F) × (B0 → F) :=
          { toFun := fun a => (fun u => a u.val, fun u => a u.val)
            invFun := fun p v => match eσ v with | Sum.inl u => p.2 u | Sum.inr u => p.1 u
            left_inv := fun a => funext fun v => by
              cases he : eσ v with
              | inl u =>
                have hv : eσ.symm (eσ v) = eσ.symm (Sum.inl u) := congrArg eσ.symm he
                rw [eσ.symm_apply_apply] at hv
                have hu : eσ.symm (Sum.inl u) = u.val := rfl
                change (match eσ v with | Sum.inl u => a u.val | Sum.inr u => a u.val) = a v
                rw [he]
                exact (congrArg a (hv.trans hu)).symm
              | inr u =>
                have hv : eσ.symm (eσ v) = eσ.symm (Sum.inr u) := congrArg eσ.symm he
                rw [eσ.symm_apply_apply] at hv
                have hu : eσ.symm (Sum.inr u) = u.val := rfl
                change (match eσ v with | Sum.inl u => a u.val | Sum.inr u => a u.val) = a v
                rw [he]
                exact (congrArg a (hv.trans hu)).symm
            right_inv := fun ⟨aR, a0⟩ => Prod.ext
              (funext fun ⟨v, hv⟩ => by simp [eσ, (Finset.mem_sdiff.mp hv).2])
              (funext fun ⟨v, hv⟩ => by simp [eσ, hv]) }
        have h1 : (Finset.univ.filter (fun a : σ → F => MvPolynomial.eval a P ≠ 0)).card =
            (Finset.univ.filter (fun p : (R → F) × (B0 → F) =>
              MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => p.2 u | Sum.inr u => p.1 u) P ≠ 0)).card := by
          refine Finset.card_bij (fun a _ => eqA a) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            change MvPolynomial.eval (eqA.symm (eqA a)) P ≠ 0
            rwa [eqA.symm_apply_apply]
          · intro a₁ _ a₂ _ h; exact eqA.injective h
          · intro p hp
            exact ⟨eqA.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
              eqA.apply_symm_apply p⟩
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun aR _ => (Finset.card_filter _ _).symm
      rw [hsplit, Nat.cast_sum]
      calc _ = ∑ _aR ∈ Finset.univ.filter (fun aR : R → F => MvPolynomial.eval aR c ≠ 0),
              ((1 - (T : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ B0.card) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ aR ∈ Finset.univ.filter (fun aR : R → F => MvPolynomial.eval aR c ≠ 0),
              ((Finset.univ.filter (fun a0 : B0 → F =>
                MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P ≠ 0)).card : ℝ) :=
            Finset.sum_le_sum fun aR haR => hgoodR_bound aR (Finset.mem_filter.mp haR).2
        _ ≤ ∑ aR : R → F,
              ((Finset.univ.filter (fun a0 : B0 → F =>
                MvPolynomial.eval (fun v => match eσ v with | Sum.inl u => a0 u | Sum.inr u => aR u) P ≠ 0)).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    have hpow_split : (Fintype.card F : ℝ) ^ (Fintype.card σ) =
        (Fintype.card F : ℝ) ^ (Fintype.card R) * (Fintype.card F : ℝ) ^ B0.card := by
      rw [← pow_add, Fintype.card_coe R, add_comm, hcard_split]
    rw [pow_succ, hpow_split]
    have hRpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (Fintype.card R) := pow_pos hqR _
    have hB0pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ B0.card := pow_pos hqR _
    calc (1 - (T : ℝ) / (Fintype.card F : ℝ)) ^ η * (1 - (T : ℝ) / (Fintype.card F : ℝ))
        ≤ (((Finset.univ.filter (fun aR : R → F => MvPolynomial.eval aR c ≠ 0)).card : ℝ) /
            (Fintype.card F : ℝ) ^ (Fintype.card R)) * (1 - (T : ℝ) / (Fintype.card F : ℝ)) :=
          mul_le_mul_of_nonneg_right hIH h1T_nn
      _ = (((Finset.univ.filter (fun aR : R → F => MvPolynomial.eval aR c ≠ 0)).card : ℝ) *
            ((1 - (T : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ B0.card)) /
            ((Fintype.card F : ℝ) ^ (Fintype.card R) * (Fintype.card F : ℝ) ^ B0.card) := by
          rw [div_mul_eq_mul_div, ← mul_div_mul_right _ _ hB0pos.ne']
          ring_nf
      _ ≤ _ := div_le_div_of_nonneg_right htot_ge (mul_pos hRpos hB0pos).le

-- =========================================================================
-- Multicast DAG Network Model, RLNC Probability, and Jaggi LIF Algorithm
-- =========================================================================

/-- A finite topologically-ordered DAG multicast network with `numV` vertices, `E` edges,
    `k` sources, and `T` sinks, where each sink `t` has `k` edge-disjoint directed paths
    from the `k` distinct sources. -/
structure MulticastNet (numV E k T : ℕ) where
  src : Fin E → Fin numV
  dst : Fin E → Fin numV
  topo : ∀ e : Fin E, src e < dst e
  edgeOrder : ∀ e₁ e₂ : Fin E, dst e₁ = src e₂ → e₁ < e₂
  source : Fin k → Fin numV
  sink : Fin T → Fin numV
  path : Fin T → Fin k → List (Fin E)
  path_head : ∀ t i, match path t i with
    | [] => source i = sink t
    | e :: _ => src e = source i
  path_last : ∀ t i, match (path t i).getLast? with
    | none => source i = sink t
    | some e => dst e = sink t
  path_chain : ∀ t i, (path t i).IsChain (fun e₁ e₂ => dst e₁ = src e₂)
  path_disj : ∀ t i j, i ≠ j → List.Disjoint (path t i) (path t j)

/-- Input channels feeding edge `e`: source indices at `src e` and incoming edges ending at `src e`. -/
abbrev InChan {numV E k T : ℕ} (net : MulticastNet numV E k T) (e : Fin E) : Type :=
  {i : Fin k // net.source i = net.src e} ⊕ {e' : Fin E // net.dst e' = net.src e}

/-- Local linear-combination coefficients on all edges of `net`. -/
abbrev LocalAssign {numV E k T : ℕ} (net : MulticastNet numV E k T) (F : Type*) : Type _ :=
  ∀ e : Fin E, InChan net e → F

/-- Global encoding vector carried by edge `e`, computed by topological recursion on `e.val`. -/
private def globalVecAux {numV E k T : ℕ} {F : Type*} [CommRing F]
    (net : MulticastNet numV E k T) (α : LocalAssign net F) :
    ∀ (m : ℕ), m < E → Fin k → F
  | m, hm => fun j =>
    let e : Fin E := ⟨m, hm⟩
    (∑ i : {i : Fin k // net.source i = net.src e}, α e (Sum.inl i) * stdBasis i.val j) +
    (∑ e' : {e' : Fin E // net.dst e' = net.src e},
      α e (Sum.inr e') * globalVecAux net α e'.val.val e'.val.isLt j)
termination_by m _ => m
decreasing_by
  exact net.edgeOrder e'.val ⟨m, hm⟩ e'.property

/-- Global encoding vector on edge `e`. -/
private def globalVec {numV E k T : ℕ} {F : Type*} [CommRing F]
    (net : MulticastNet numV E k T) (α : LocalAssign net F) (e : Fin E) : Fin k → F :=
  globalVecAux net α e.val e.isLt

/-- Unfolding equation for `globalVec`. -/
private lemma globalVec_eq {numV E k T : ℕ} {F : Type*} [CommRing F]
    (net : MulticastNet numV E k T) (α : LocalAssign net F) (e : Fin E) :
    globalVec net α e = fun j =>
      (∑ i : {i : Fin k // net.source i = net.src e}, α e (Sum.inl i) * stdBasis i.val j) +
      (∑ e' : {e' : Fin E // net.dst e' = net.src e}, α e (Sum.inr e') * globalVec net α e'.val j) := by
  funext j
  unfold globalVec
  conv_lhs => rw [globalVecAux]

/-- Transfer matrix for sink `t`: row `i` is the global vector of the final edge on `path t i`
    (or `stdBasis i` if `path t i = []`). -/
private def transferMat {numV E k T : ℕ} {F : Type*} [CommRing F]
    (net : MulticastNet numV E k T) (α : LocalAssign net F) (t : Fin T) :
    Matrix (Fin k) (Fin k) F :=
  fun i j =>
    match (net.path t i).getLast? with
    | none => stdBasis i j
    | some e => globalVec net α e j

/-- Success predicate: every sink `t` receives a full-rank `k × k` transfer matrix. -/
private def allSinksDecode {numV E k T : ℕ} {F : Type*} [CommRing F]
    (net : MulticastNet numV E k T) (α : LocalAssign net F) : Prop :=
  ∀ t : Fin T, (transferMat net α t).det ≠ 0

private instance instDecidableAllSinksDecode {numV E k T : ℕ} {F : Type*}
    [CommRing F] [DecidableEq F]
    (net : MulticastNet numV E k T) (α : LocalAssign net F) :
    Decidable (allSinksDecode net α) := by
  unfold allSinksDecode; infer_instance

/-- Variable type for random coefficients on a subset `codingEdges` of edges. -/
abbrev CodingVar {numV E k T : ℕ} (net : MulticastNet numV E k T)
    (codingEdges : Finset (Fin E)) : Type :=
  Σ e : {e : Fin E // e ∈ codingEdges}, InChan net e.val

/-- Combine a fixed assignment `α₀` on non-coding edges with random values `ω` on `codingEdges`. -/
private def extendAssign {numV E k T : ℕ} {F : Type*}
    (net : MulticastNet numV E k T) (codingEdges : Finset (Fin E))
    (α₀ : LocalAssign net F) (ω : CodingVar net codingEdges → F) : LocalAssign net F :=
  fun e ch => if h : e ∈ codingEdges then ω ⟨⟨e, h⟩, ch⟩ else α₀ e ch

/-- Check that each path is strictly increasing in edge index. -/
private lemma path_pairwise_lt {numV E k T : ℕ} (net : MulticastNet numV E k T)
    (t : Fin T) (i : Fin k) : (net.path t i).Pairwise (· < ·) := by
  have hlt : ∀ {l : List (Fin E)}, l.IsChain (fun e₁ e₂ => net.dst e₁ = net.src e₂) →
      l.Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _; exact List.Pairwise.nil
    | cons a l ih =>
      cases l with
      | nil => intro _; simp
      | cons b l' =>
        intro hc
        rcases List.isChain_cons_cons.mp hc with ⟨hch, hct⟩
        have hab : a < b := net.edgeOrder a b hch
        have htail := ih hct
        refine List.Pairwise.cons (fun c hc' => ?_) htail
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact hab
        · exact lt_trans hab (List.rel_of_pairwise_cons htail hc'')
  exact hlt (net.path_chain t i)

/-- Predecessor edge of `e` in a list of edges (returns `none` if `e` is the first edge). -/
private def findPred {E : ℕ} (l : List (Fin E)) (e : Fin E) : Option (Option (Fin E)) :=
  match l with
  | [] => none
  | a :: rest =>
    if a = e then some none
    else
      let rec go (prev : Fin E) : List (Fin E) → Option (Option (Fin E))
        | [] => none
        | b :: bs => if b = e then some (some prev) else go b bs
      go a rest

/-- Specification of `findPred`: finds the predecessor of `e` iff `e ∈ l`. -/
private lemma findPred_isSome_iff {E : ℕ} (l : List (Fin E)) (e : Fin E) :
    (findPred l e).isSome ↔ e ∈ l := by
  cases l with
  | nil => simp [findPred]
  | cons a rest =>
    simp only [findPred]
    by_cases ha : a = e
    · subst ha; simp
    · simp only [if_neg ha, List.mem_cons, Ne.symm ha, false_or]
      have hgo : ∀ (prev : Fin E) (bs : List (Fin E)),
          (findPred.go e prev bs).isSome ↔ e ∈ bs := by
        intro prev bs
        induction bs generalizing prev with
        | nil => simp [findPred.go]
        | cons b bs ih =>
          simp only [findPred.go, List.mem_cons]
          by_cases hb : b = e
          · subst hb; simp
          · simp only [findPred.go, if_neg hb, Ne.symm hb, false_or]
            exact ih b
      exact hgo a rest

/-- Active (sink, path-index, predecessor) entries using edge `e`. -/
private def activeList {numV E k T : ℕ} (net : MulticastNet numV E k T) (e : Fin E) :
    List (Fin T × Fin k × Option (Fin E)) :=
  (List.finRange T).flatMap fun t =>
    (List.finRange k).filterMap fun i =>
      (findPred (net.path t i) e).map fun pred => (t, i, pred)

/-- `activeList net e` has length at most `T` (each sink `t` appears at most once). -/
private lemma activeList_length_le {numV E k T : ℕ} (net : MulticastNet numV E k T) (e : Fin E) :
    (activeList net e).length ≤ T := by
  unfold activeList
  have h1 : ∀ t : Fin T,
      ((List.finRange k).filterMap fun i =>
        (findPred (net.path t i) e).map fun pred => (t, i, pred)).length ≤ 1 := by
    intro t
    have hnodup : ((List.finRange k).filter (fun i => e ∈ net.path t i)).length ≤ 1 := by
      have hp : ((List.finRange k).filter (fun i => e ∈ net.path t i)).Pairwise (· ≠ ·) :=
        List.Pairwise.filter _ (List.nodup_finRange k)
      cases hl : (List.finRange k).filter (fun i => e ∈ net.path t i) with
      | nil => simp
      | cons i rest =>
        cases rest with
        | nil => simp
        | cons j rest' =>
          rw [hl] at hp
          have hij : i ≠ j := List.rel_of_pairwise_cons hp List.mem_cons_self
          have hi : e ∈ net.path t i := by
            have := List.mem_filter.mp (hl ▸ List.mem_cons_self)
            simpa using this.2
          have hj : e ∈ net.path t j := by
            have := List.mem_filter.mp (hl ▸ List.mem_cons_of_mem i List.mem_cons_self)
            simpa using this.2
          exact absurd hj (net.path_disj t i j hij hi)
    have hlen : ((List.finRange k).filterMap fun i =>
        (findPred (net.path t i) e).map fun pred => (t, i, pred)).length =
        ((List.finRange k).filter (fun i => e ∈ net.path t i)).length := by
      have hfm : ∀ {α β : Type} (l : List α) (f : α → Option β),
          (l.filterMap f).length = (l.filter (fun x => (f x).isSome)).length := by
        intro α β l f
        induction l with
        | nil => simp
        | cons x xs ih =>
          cases hfx : f x <;> simp [List.filterMap_cons, List.filter_cons, hfx, ih]
      have hlen_fm := hfm (List.finRange k) (fun i =>
        (findPred (net.path t i) e).map fun pred => (t, i, pred))
      rw [hlen_fm]
      exact congrArg List.length (List.filter_congr fun i _ =>
        Bool.eq_iff_iff.mpr (by simpa using findPred_isSome_iff (net.path t i) e))
    omega
  have hsum_le : ∀ {ι : Type} (l : List ι) (f : ι → ℕ),
      (∀ x ∈ l, f x ≤ 1) → (l.map f).sum ≤ l.length := by
    intro ι l f hf
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hf a List.mem_cons_self
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      omega
  rw [List.length_flatMap]
  calc ((List.finRange T).map fun t =>
          ((List.finRange k).filterMap fun i =>
            (findPred (net.path t i) e).map fun pred => (t, i, pred)).length).sum
      ≤ (List.finRange T).length :=
        hsum_le (List.finRange T)
          (fun t => ((List.finRange k).filterMap fun i =>
            (findPred (net.path t i) e).map fun pred => (t, i, pred)).length)
          (fun t _ => h1 t)
    _ = T := by simp

/-- Pure RAM-model helper: given `T` distinct elements `enum : Fin T ↪ F`, an `O(1)` inverse
    lookup `idx : F → Option (Fin T)`, and a list `forb : List F` of length `< T`, returns an
    element `α : F` not in `forb` along with its RAM step count `≤ 2 * T + forb.length`. -/
private def markAndPick {F : Type*} [DecidableEq F] [Zero F] {T : ℕ}
    (enum : Fin T ↪ F) (idx : F → Option (Fin T))
    (forb : List F) : F × ℕ :=
  let marked : List Bool := forb.foldl (fun arr x =>
    match idx x with
    | none => arr
    | some j => arr.set j.val true) (List.replicate T false)
  let rec scan (m : ℕ) : Fin T → F × ℕ :=
    fun j =>
      if marked.getD j.val false = false then (enum j, m + 1)
      else if h : j.val + 1 < T then scan (m + 1) ⟨j.val + 1, h⟩
      else (enum j, m + 1)
  if hT : 0 < T then
    let res := scan 0 ⟨0, hT⟩
    (res.1, T + forb.length + res.2)
  else (0, 0)

/-- State for Jaggi's deterministic LIF multicast coding algorithm. -/
private structure JaggiState {numV E k T : ℕ} (net : MulticastNet numV E k T) (F : Type*) where
  B : Fin T → Fin k → (Fin k → F)
  A : Fin T → Fin k → (Fin k → F)
  out : Fin E → (Fin k → F)
  assign : LocalAssign net F
  steps : ℕ

/-- Initial Jaggi state before processing any edges. -/
private def initJaggi {numV E k T : ℕ} {F : Type*} [CommRing F] (net : MulticastNet numV E k T) :
    JaggiState net F :=
  { B := fun _ i => stdBasis i
    A := fun _ i => stdBasis i
    out := fun _ _ => 0
    assign := fun _ _ => 0
    steps := 0 }

private noncomputable def jaggiS1Step {numV E k T : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (net : MulticastNet numV E k T) (enum : Fin T ↪ F) (idx : F → Option (Fin T))
    (st : JaggiState net F) (e : Fin E)
    (acc : (Fin k → F) × (InChan net e → F) × List ((Fin k → F) × (Fin k → F)) × ℕ)
    (entry : Fin T × Fin k × Option (Fin E)) :
    (Fin k → F) × (InChan net e → F) × List ((Fin k → F) × (Fin k → F)) × ℕ :=
  let (v, c, done, sc) := acc
  let (t, i, pred) := entry
  let a := st.A t i
  let b : Fin k → F := Option.elim pred (stdBasis i) st.out
  let av := vdot a v
  if av ≠ 0 then (v, c, (a, b) :: done, sc + 2 * k)
  else
    let forb : List F := done.map fun (p : (Fin k → F) × (Fin k → F)) => -(vdot p.1 b) * (vdot p.1 v)⁻¹
    let (α, ms) := markAndPick enum idx forb
    let v' : Fin k → F := fun j => α * v j + b j
    let c' : InChan net e → F := fun ch =>
      α * c ch +
        match pred, ch with
        | none, Sum.inl src_i => if src_i.val = i then 1 else 0
        | some e', Sum.inr in_e => if in_e.val = e' then 1 else 0
        | _, _ => 0
    (v', c', (a, b) :: done, sc + 2 * k + done.length * (2 * k + 2) + ms + 2 * k + (done.length + 1))

private noncomputable def jaggiS2Step {k T E : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (v : Fin k → F)
    (acc : (Fin T → Fin k → (Fin k → F)) × (Fin T → Fin k → (Fin k → F)) × ℕ)
    (entry : Fin T × Fin k × Option (Fin E)) :
    (Fin T → Fin k → (Fin k → F)) × (Fin T → Fin k → (Fin k → F)) × ℕ :=
  let (Bcur, Acur, sc) := acc
  let (t, i, _) := entry
  let γ := vdot (Acur t i) v
  let γinv := γ⁻¹
  let Bnext := Function.update Bcur t (Function.update (Bcur t) i v)
  let Anext := Function.update Acur t (fun j =>
    if j = i then fun l => γinv * Acur t i l
    else
      let μ := vdot (Acur t j) v * γinv
      fun l => Acur t j l - μ * Acur t i l)
  (Bnext, Anext, sc + 2 * k + 1 + k * (4 * k + 1) + k)

private noncomputable def jaggiStepFn {numV E k T : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (net : MulticastNet numV E k T) (enum : Fin T ↪ F) (idx : F → Option (Fin T))
    (st : JaggiState net F) (e : Fin E) : JaggiState net F :=
  let act := activeList net e
  let step1 := act.foldl (jaggiS1Step net enum idx st e) (fun _ => 0, fun _ => 0, [], 0)
  let v := step1.1
  let c := step1.2.1
  let sc1 := step1.2.2.2
  let step2 := act.foldl (jaggiS2Step v) (st.B, st.A, 0)
  { B := step2.1
    A := step2.2.1
    out := Function.update st.out e v
    assign := Function.update st.assign e c
    steps := st.steps + 2 * T * k + sc1 + step2.2.2 }

/-- Output of the deterministic Jaggi algorithm: local assignment and total step count. -/
private noncomputable def jaggiSolve {numV E k T : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (net : MulticastNet numV E k T)
    (enum : Fin T ↪ F) (idx : F → Option (Fin T)) :
    LocalAssign net F × ℕ :=
  let s_final := (List.finRange E).foldl (jaggiStepFn net enum idx) (initJaggi net)
  (s_final.assign, s_final.steps)

/-- Claim 8 (`Lemma 3`, `lem:RLNC`):
    (1) Over any finite field `F` with `|F| = q ≥ T`, if `η` links transmit independent uniform
        random linear combinations of their inputs (and the remaining links allow a feasible
        assignment), then RLNC succeeds with probability at least (1 - T / q)^η.
    (2) Using Jaggi et al.'s deterministic LIF algorithm, given a finite DAG multicast network
        with `E` edges, `k` sources, and `T` sinks (each equipped with `k` edge-disjoint paths),
        and a finite field `F` with `T ≤ |F|` (indexed by `enum : Fin T ↪ F`, `idx : F → Option (Fin T)`),
        `jaggiSolve` outputs a valid linear multicast code in at most `C * E * T * k * (k + T)` steps. -/
def claim_8 : Prop :=
  (∀ (numV E k T : ℕ) (net : MulticastNet numV E k T)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (codingEdges : Finset (Fin E)) (α₀ : LocalAssign net F),
    T ≤ Fintype.card F →
    (∃ ω₀ : CodingVar net codingEdges → F, allSinksDecode net (extendAssign net codingEdges α₀ ω₀)) →
    (1 - (T : ℝ) / (Fintype.card F : ℝ)) ^ codingEdges.card ≤
      ((Finset.univ.filter (fun ω : CodingVar net codingEdges → F =>
          allSinksDecode net (extendAssign net codingEdges α₀ ω))).card : ℝ) /
        (Fintype.card F : ℝ) ^ (Fintype.card (CodingVar net codingEdges))) ∧
  (∃ C : ℕ, 0 < C ∧
    ∀ (numV E k T : ℕ) (net : MulticastNet numV E k T)
      (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (enum : Fin T ↪ F) (idx : F → Option (Fin T)),
      (∀ j : Fin T, idx (enum j) = some j) →
      (∀ x j, idx x = some j → enum j = x) →
      let res := jaggiSolve net enum idx
      allSinksDecode net res.1 ∧ res.2 ≤ C * E * T * k * (k + T))

-- =========================================================================
-- Proof of Claim 8 (Part 1: RLNC via block Schwartz-Zippel; Part 2: Jaggi LIF)
-- =========================================================================

/-- Rank-1 update determinant lemma: `det (B₀ + μ ⊗ v)` has `blockDeg ≤ 1` in any block `S`
    when `B₀` and `μ` have `blockDeg = 0` in `S` and every entry of `v` has `blockDeg ≤ 1`. -/
private lemma blockDeg_det_rank_one {σ F : Type*} [DecidableEq σ] [CommRing F] {k : ℕ}
    (S : Finset σ)
    (B₀ : Matrix (Fin k) (Fin k) (MvPolynomial σ F))
    (μ v : Fin k → MvPolynomial σ F)
    (hB₀ : ∀ i j, blockDeg S (B₀ i j) = 0)
    (hμ : ∀ i, blockDeg S (μ i) = 0)
    (hv : ∀ j, blockDeg S (v j) ≤ 1) :
    blockDeg S (Matrix.of (fun i j => B₀ i j + μ i * v j)).det ≤ 1 := by
  classical
  have hbd_add : ∀ p q : MvPolynomial σ F, blockDeg S (p + q) ≤ max (blockDeg S p) (blockDeg S q) := by
    intro p q; simp only [blockDeg]
    refine Finset.sup_le fun s hs => ?_
    have hmem := MvPolynomial.support_add hs
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact le_trans (Finset.le_sup (f := fun u => ∑ w ∈ S, u w) h1) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := fun u => ∑ w ∈ S, u w) h2) (le_max_right _ _)
  have hbd_sum : ∀ {ι : Type} [DecidableEq ι] (t : Finset ι) (f : ι → MvPolynomial σ F),
      blockDeg S (∑ i ∈ t, f i) ≤ t.sup (fun i => blockDeg S (f i)) := by
    intro ι _ t f
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.sup_empty, bot_eq_zero, blockDeg]
      simp [MvPolynomial.support_zero]
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sup_insert]
      exact le_trans (hbd_add _ _) (max_le_max le_rfl ih)
  have hbd_mul : ∀ p q : MvPolynomial σ F, blockDeg S (p * q) ≤ blockDeg S p + blockDeg S q := by
    intro p q; simp only [blockDeg]
    refine Finset.sup_le fun s hs => ?_
    have hcoeff := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨⟨s₁, s₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hs_eq : s₁ + s₂ = s := by simpa using hmem
    rw [← hs_eq]
    have hsum : ∑ w ∈ S, (s₁ + s₂) w = (∑ w ∈ S, s₁ w) + (∑ w ∈ S, s₂ w) := by
      simp [Finsupp.add_apply, Finset.sum_add_distrib]
    rw [hsum]
    exact Nat.add_le_add
      (Finset.le_sup (f := fun u => ∑ w ∈ S, u w) (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
      (Finset.le_sup (f := fun u => ∑ w ∈ S, u w) (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))
  -- Expand det (fun i j => B₀ i j + μ i * v j) over subsets A ⊆ Fin k of rows choosing μ i * v j.
  let M_sel (A : Finset (Fin k)) : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
    fun i j => if i ∈ A then μ i * v j else B₀ i j
  have hexpand : ∀ (R : Finset (Fin k)) (Base : Matrix (Fin k) (Fin k) (MvPolynomial σ F)),
      (Matrix.of (fun i j => if i ∈ R then B₀ i j + μ i * v j else Base i j)).det =
        ∑ A ∈ R.powerset,
          (Matrix.of (fun i j => if i ∈ A then μ i * v j else if i ∈ R then B₀ i j else Base i j)).det := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro Base; simp
    | insert i₀ R hi₀ ih =>
      intro Base
      let B1 : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
        fun i j => if i = i₀ then B₀ i₀ j else Base i j
      let B2 : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
        fun i j => if i = i₀ then μ i₀ * v j else Base i j
      have hsplit_det :
          (Matrix.of (fun i j => if i ∈ insert i₀ R then B₀ i j + μ i * v j else Base i j)).det =
          (Matrix.of (fun i j => if i ∈ R then B₀ i j + μ i * v j else B1 i j)).det +
          (Matrix.of (fun i j => if i ∈ R then B₀ i j + μ i * v j else B2 i j)).det := by
        let M : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
          fun i j => if i ∈ insert i₀ R then B₀ i j + μ i * v j else Base i j
        have heq_u : M = Function.update M i₀ (fun j => B₀ i₀ j + μ i₀ * v j) := by
          ext i j; by_cases hi : i = i₀
          · subst hi; simp [M]
          · simp [M, hi]
        have hM1 : (Matrix.of (fun i j => if i ∈ R then B₀ i j + μ i * v j else B1 i j)) =
            M.updateRow i₀ (fun j => B₀ i₀ j) := Matrix.ext fun i j => by
          change (if i ∈ R then B₀ i j + μ i * v j else B1 i j) = Function.update M i₀ (fun j => B₀ i₀ j) i j
          by_cases hi : i = i₀
          · subst hi; rw [Function.update_self]; simp [hi₀, B1]
          · rw [Function.update_of_ne hi]; simp only [M, B1, hi, ite_false, Finset.mem_insert, false_or]
        have hM2 : (Matrix.of (fun i j => if i ∈ R then B₀ i j + μ i * v j else B2 i j)) =
            M.updateRow i₀ (fun j => μ i₀ * v j) := Matrix.ext fun i j => by
          change (if i ∈ R then B₀ i j + μ i * v j else B2 i j) = Function.update M i₀ (fun j => μ i₀ * v j) i j
          by_cases hi : i = i₀
          · subst hi; rw [Function.update_self]; simp [hi₀, B2]
          · rw [Function.update_of_ne hi]; simp only [M, B2, hi, ite_false, Finset.mem_insert, false_or]
        have heq_u' : M = M.updateRow i₀ ((fun j => B₀ i₀ j) + fun j => μ i₀ * v j) := Matrix.ext fun i j => by
          change M i j = Function.update M i₀ ((fun j => B₀ i₀ j) + fun j => μ i₀ * v j) i j
          by_cases hi : i = i₀
          · subst hi; rw [Function.update_self]; simp [M, Pi.add_apply]
          · rw [Function.update_of_ne hi]
        change M.det = _
        rw [hM1, hM2]
        conv_lhs => rw [heq_u']
        exact Matrix.det_updateRow_add M i₀ (fun j => B₀ i₀ j) (fun j => μ i₀ * v j)
      rw [hsplit_det, ih B1, ih B2]
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        · refine Finset.sum_congr rfl fun A hA => ?_
          congr 1; ext i j
          have hiA : i₀ ∉ A := fun h => hi₀ (Finset.mem_powerset.mp hA h)
          by_cases h1 : i ∈ A
          · simp [h1, Finset.mem_insert_of_mem (Finset.mem_powerset.mp hA h1)]
          · by_cases h2 : i = i₀
            · subst h2; simp [h1, hi₀, B1]
            · simp [h1, h2, B1]
        · rw [Finset.sum_image (fun A₁ hA₁ A₂ hA₂ heq => by
            have h1 : i₀ ∉ A₁ := fun h => hi₀ (Finset.mem_powerset.mp hA₁ h)
            have h2 : i₀ ∉ A₂ := fun h => hi₀ (Finset.mem_powerset.mp hA₂ h)
            ext u; by_cases hu : u = i₀
            · subst hu; simp [h1, h2]
            · have := congrArg (u ∈ ·) heq; simpa [hu] using this)]
          refine Finset.sum_congr rfl fun A hA => ?_
          congr 1; ext i j
          by_cases h1 : i = i₀
          · subst h1; simp [hi₀, B2]
          · simp [h1, B2]
      · refine Finset.disjoint_left.mpr fun A h1 h2 => ?_
        obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp h2
        exact hi₀ (Finset.mem_powerset.mp h1 (Finset.mem_insert_self i₀ A'))
  have hM_eq : Matrix.of (fun i j => B₀ i j + μ i * v j) =
      Matrix.of (fun i j => if i ∈ (Finset.univ : Finset (Fin k)) then B₀ i j + μ i * v j else B₀ i j) := by
    ext i j; simp
  rw [hM_eq, hexpand Finset.univ B₀]
  refine le_trans (hbd_sum (ι := Finset (Fin k)) (Finset.univ : Finset (Fin k)).powerset _) (Finset.sup_le fun A _ => ?_)
  by_cases hle1 : A.card ≤ 1
  · -- At most 1 row contains μ i * v j, so blockDeg ≤ 1!
    let MA : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
      fun i j => if i ∈ A then μ i * v j else B₀ i j
    have hsimp : (Matrix.of (fun i j => if i ∈ A then μ i * v j else if i ∈ Finset.univ then B₀ i j else B₀ i j)) = MA := by
      ext i j; simp [MA]
    rw [hsimp, Matrix.det_apply]
    refine le_trans (hbd_sum _ _) (Finset.sup_le fun π _ => ?_)
    have hmul_s : (Equiv.Perm.sign π • ∏ j : Fin k, MA (π j) j) =
        ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ F) * ∏ j : Fin k, MA (π j) j := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hmul_s]
    refine le_trans (hbd_mul _ _) ?_
    have hunit : blockDeg S ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ F) = 0 := by
      simp only [blockDeg]
      refine le_antisymm (Finset.sup_le fun s hs => ?_) (Nat.zero_le _)
      have : s = 0 := by
        have := MvPolynomial.mem_support_iff.mp hs
        by_contra hne
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
          simp [h, MvPolynomial.coeff_one, MvPolynomial.coeff_neg, Ne.symm hne] at this
      simp [this]
    rw [hunit, zero_add]
    refine le_trans (blockDeg_prod_le S Finset.univ _) ?_
    have hterm_le : ∀ j : Fin k, blockDeg S (MA (π j) j) ≤ if π j ∈ A then 1 else 0 := by
      intro j
      simp only [MA]
      split_ifs with hmem
      · calc blockDeg S (μ (π j) * v j)
            ≤ blockDeg S (μ (π j)) + blockDeg S (v j) := hbd_mul _ _
          _ ≤ 0 + 1 := Nat.add_le_add (hμ (π j)).le (hv j)
          _ = 1 := rfl
      · exact (hB₀ (π j) j).le
    calc ∑ j : Fin k, blockDeg S (MA (π j) j)
        ≤ ∑ j : Fin k, (if π j ∈ A then 1 else 0) := Finset.sum_le_sum fun j _ => hterm_le j
      _ = (Finset.univ.filter (fun j : Fin k => π j ∈ A)).card := by simp [Finset.sum_ite]
      _ = A.card := by
          refine Finset.card_bij (fun j _ => π j)
            (fun j hj => (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => π.injective h)
            (fun i hi => ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩,
              π.apply_symm_apply i⟩)
      _ ≤ 1 := hle1
  · -- At least 2 rows are scalar multiples of v, so determinant is identically 0!
    push Not at hle1
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hle1
    have hdet0 : (Matrix.of (fun i j => if i ∈ A then μ i * v j else
        if i ∈ Finset.univ then B₀ i j else B₀ i j)).det = 0 := by
      let MA : Matrix (Fin k) (Fin k) (MvPolynomial σ F) :=
        fun i j => if i ∈ A then μ i * v j else B₀ i j
      have hsimp : (Matrix.of (fun i j => if i ∈ A then μ i * v j else
          if i ∈ Finset.univ then B₀ i j else B₀ i j)) = MA := by ext i j; simp [MA]
      rw [hsimp]
      -- Multiply MA on the left by matrix? Easier: pair permutations π with (Equiv.swap i₁ i₂) * π!
      rw [Matrix.det_apply]
      let swapInv (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) := Equiv.swap i₁ i₂ * π
      have hinv : ∀ π, swapInv (swapInv π) = π := fun π => by
        simp [swapInv, ← mul_assoc, Equiv.swap_mul_self]
      have hfix : ∀ π, swapInv π ≠ π := fun π h => by
        have := congrArg (fun p : Equiv.Perm (Fin k) => p (π.symm i₁)) h
        simp [swapInv, Equiv.swap_apply_left, hne.symm] at this
      have hneg : ∀ π, (Equiv.Perm.sign (swapInv π) : ℤ) • (∏ j : Fin k, MA (swapInv π j) j) =
          - ((Equiv.Perm.sign π : ℤ) • (∏ j : Fin k, MA (π j) j)) := by
        intro π
        have hsign : Equiv.Perm.sign (swapInv π) = - Equiv.Perm.sign π := by
          simp [swapInv, Equiv.Perm.sign_swap hne]
        have hprod : ∏ j : Fin k, MA (swapInv π j) j = ∏ j : Fin k, MA (π j) j := by
          let j₁ := π.symm i₁
          let j₂ := π.symm i₂
          have hjne : j₁ ≠ j₂ := fun h => hne (by
            have := congrArg π h; simpa [j₁, j₂] using this)
          have hpair : ∀ j : Fin k, j ≠ j₁ → j ≠ j₂ → MA (swapInv π j) j = MA (π j) j := by
            intro j h1 h2
            have hne1 : π j ≠ i₁ := fun h => h1 (by simpa [j₁] using congrArg π.symm h)
            have hne2 : π j ≠ i₂ := fun h => h2 (by simpa [j₂] using congrArg π.symm h)
            simp [swapInv, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₂⟩)]
          conv_rhs =>
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₂⟩)]
          have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, MA (swapInv π j) j =
              ∏ j ∈ (Finset.univ.erase j₁).erase j₂, MA (π j) j :=
            Finset.prod_congr rfl fun j hj =>
              hpair j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
          rw [hrest]
          simp only [swapInv, Equiv.Perm.mul_apply, j₁, j₂, Equiv.apply_symm_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right, MA, hi₁, hi₂, if_true]
          ring
        rw [hsign, hprod]
        simp
      have hsum_neg : ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π : ℤ) • (∏ j : Fin k, MA (π j) j) = 0 := by
        let f : Equiv.Perm (Fin k) → MvPolynomial σ F :=
          fun π => (Equiv.Perm.sign π : ℤ) • (∏ j : Fin k, MA (π j) j)
        have heq_f : ∀ π, f (swapInv π) = - f π := hneg
        let pos : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter (fun π => Equiv.Perm.sign π = 1)
        let neg : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter (fun π => Equiv.Perm.sign π ≠ 1)
        have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
          (p := fun π => Equiv.Perm.sign π = 1) f
        rw [← hsplit]
        have hbij : ∑ π ∈ neg, f π = ∑ π ∈ pos, f (swapInv π) := by
          refine Finset.sum_bij (fun π _ => swapInv π) ?_ ?_ ?_ ?_
          · intro π hπ
            have hs := (Finset.mem_filter.mp hπ).2
            have hm1 : Equiv.Perm.sign π = -1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
              · exact absurd h hs
              · exact h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [swapInv, Equiv.Perm.sign_swap hne, hm1]⟩
          · intro π₁ _ π₂ _ h; rw [← hinv π₁, ← hinv π₂, h]
          · intro π hπ
            refine ⟨swapInv π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv π⟩
            have hs := (Finset.mem_filter.mp hπ).2
            simp [swapInv, Equiv.Perm.sign_swap hne, hs]
          · intro π _; rw [hinv π]
        rw [show (Finset.univ.filter (fun π => ¬ Equiv.Perm.sign π = 1)) = neg from rfl,
            show (Finset.univ.filter (fun π => Equiv.Perm.sign π = 1)) = pos from rfl,
            hbij, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun π _ => by rw [heq_f π, add_neg_cancel]
      simpa [Units.smul_def] using hsum_neg
    rw [hdet0]
    simp [blockDeg, MvPolynomial.support_zero]

/-- Helper: `markAndPick` finds an element not in `forb` in at most `2 * T + forb.length` steps. -/
private lemma markAndPick_spec {F : Type*} [DecidableEq F] [Zero F] {T : ℕ}
    (enum : Fin T ↪ F) (idx : F → Option (Fin T))
    (hidx1 : ∀ j : Fin T, idx (enum j) = some j)
    (hidx2 : ∀ x j, idx x = some j → enum j = x)
    (forb : List F) (hlt : forb.length < T) :
    (markAndPick enum idx forb).1 ∉ forb ∧
      (markAndPick enum idx forb).2 ≤ 2 * T + forb.length := by
  have hT : 0 < T := by omega
  let marked : List Bool := forb.foldl (fun arr x =>
    match idx x with
    | none => arr
    | some j => arr.set j.val true) (List.replicate T false)
  have hmlen : marked.length = T := by
    have hgo : ∀ (l : List F) (arr : List Bool),
        (l.foldl (fun a x => match idx x with | none => a | some j => a.set j.val true) arr).length =
          arr.length := by
      intro l
      induction l with
      | nil => intro arr; rfl
      | cons x xs ih =>
        intro arr; simp only [List.foldl_cons]
        rw [ih]; cases idx x <;> simp
    simpa [marked] using hgo forb (List.replicate T false)
  have hmark_iff : ∀ j : Fin T, marked.getD j.val false = true ↔ enum j ∈ forb := by
    have hgo : ∀ (l : List F) (arr : List Bool), arr.length = T →
        ∀ j : Fin T,
          (l.foldl (fun a x => match idx x with | none => a | some u => a.set u.val true) arr).getD j.val false = true ↔
            arr.getD j.val false = true ∨ enum j ∈ l := by
      intro l
      induction l with
      | nil => intro arr _ j; simp
      | cons x xs ih =>
        intro arr hlen j
        simp only [List.foldl_cons, List.mem_cons]
        cases hx : idx x with
        | none =>
          rw [ih arr hlen j]
          have hne : enum j ≠ x := fun he => by rw [← he, hidx1] at hx; simp at hx
          simp [hne]
        | some u =>
          have hlen' : (arr.set u.val true).length = T := by simpa using hlen
          rw [ih (arr.set u.val true) hlen' j]
          have hget : (arr.set u.val true).getD j.val false =
              if u = j then true else arr.getD j.val false := by
            by_cases huj : u = j
            · subst huj; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : u.val < arr.length)]
            · have hne : u.val ≠ j.val := fun h => huj (Fin.ext h)
              simp [huj, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          rw [hget]
          have hxu : enum u = x := hidx2 x u hx
          by_cases huj : u = j
          · subst huj; simp [hxu]
          · have hne : enum j ≠ x := fun he => huj (enum.injective (hxu.trans he.symm))
            simp [huj, hne]
    intro j
    simpa [marked, List.getD_eq_getElem?_getD, List.getElem?_replicate, j.isLt] using
      hgo forb (List.replicate T false) (by simp) j
  have hex_free : ∃ j : Fin T, marked.getD j.val false = false := by
    by_contra hall; push Not at hall
    have htrue : ∀ j : Fin T, enum j ∈ forb := fun j =>
      (hmark_iff j).mp (by cases hb : marked.getD j.val false <;> simp_all)
    have hsub : (Finset.univ.image enum) ⊆ forb.toFinset := fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (htrue j)
    have hc1 : (Finset.univ.image enum).card = T := by
      rw [Finset.card_image_of_injective _ enum.injective, Finset.card_univ, Fintype.card_fin]
    have hc2 : forb.toFinset.card ≤ forb.length := List.toFinset_card_le forb
    have := Finset.card_le_card hsub
    omega
  have hscan : ∀ (m : ℕ) (j : Fin T),
      (∃ j' : Fin T, j.val ≤ j'.val ∧ marked.getD j'.val false = false) →
      (markAndPick.scan enum marked m j).1 ∉ forb ∧
      (markAndPick.scan enum marked m j).2 ≤ m + (T - j.val) := by
    intro m j
    have hrec : ∀ (rem : ℕ) (m : ℕ) (j : Fin T), T - j.val = rem →
        (∃ j' : Fin T, j.val ≤ j'.val ∧ marked.getD j'.val false = false) →
        (markAndPick.scan enum marked m j).1 ∉ forb ∧
        (markAndPick.scan enum marked m j).2 ≤ m + rem := by
      intro rem
      induction rem with
      | zero => intro _ j hr; have := j.isLt; omega
      | succ rem ih =>
        intro m j hr hex
        unfold markAndPick.scan
        by_cases hf : marked.getD j.val false = false
        · rw [if_pos hf]
          refine ⟨fun hmem => ?_, by omega⟩
          have htrue := (hmark_iff j).mpr hmem
          rw [hf] at htrue; cases htrue
        · rw [if_neg hf]
          obtain ⟨j', hle, hfj'⟩ := hex
          have hlt' : j.val < j'.val := by
            by_contra hge
            have heq : j = j' := Fin.ext (by omega)
            subst heq; exact hf hfj'
          have hnext : j.val + 1 < T := by have := j'.isLt; omega
          rw [dif_pos hnext]
          obtain ⟨h1, h2⟩ := ih (m + 1) ⟨j.val + 1, hnext⟩ (by dsimp only; omega)
            ⟨j', by dsimp only; omega, hfj'⟩
          exact ⟨h1, by omega⟩
    exact hrec (T - j.val) m j rfl
  obtain ⟨j0, hj0⟩ := hex_free
  obtain ⟨h1, h2⟩ := hscan 0 ⟨0, hT⟩ ⟨j0, Nat.zero_le _, hj0⟩
  simp only [markAndPick, dif_pos hT]
  change (markAndPick.scan enum marked 0 ⟨0, hT⟩).1 ∉ forb ∧
    T + forb.length + (markAndPick.scan enum marked 0 ⟨0, hT⟩).2 ≤ 2 * T + forb.length
  exact ⟨h1, by omega⟩

/-- Proof of Claim 8 (`Lemma 3`, `lem:RLNC`). -/
theorem prove_claim_8 : claim_8 := by
  constructor
  · -- Part 1: RLNC success probability ≥ (1 - T / q)^η.
    intro numV E k T net F _ _ _ codingEdges α₀ hT ⟨ω₀, hfeas⟩
    let σ := CodingVar net codingEdges
    let symAssign : LocalAssign net (MvPolynomial σ F) := fun e ch =>
      if h : e ∈ codingEdges then MvPolynomial.X ⟨⟨e, h⟩, ch⟩
      else MvPolynomial.C (α₀ e ch)
    let symDet (t : Fin T) : MvPolynomial σ F := (transferMat net symAssign t).det
    let P : MvPolynomial σ F := ∏ t : Fin T, symDet t
    have heval_vec : ∀ (ω : σ → F) (e : Fin E) (j : Fin k),
        MvPolynomial.eval ω (globalVec net symAssign e j) =
          globalVec net (extendAssign net codingEdges α₀ ω) e j := by
      intro ω e
      have hrec : ∀ (m : ℕ) (hm : m < E) (j : Fin k),
          MvPolynomial.eval ω (globalVec net symAssign ⟨m, hm⟩ j) =
            globalVec net (extendAssign net codingEdges α₀ ω) ⟨m, hm⟩ j := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro hm j
          rw [globalVec_eq, globalVec_eq]
          simp only [map_add, map_sum, map_mul, symAssign, extendAssign]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            by_cases he : (⟨m, hm⟩ : Fin E) ∈ codingEdges
            · simp only [he, dite_true, MvPolynomial.eval_X, map_one, map_zero]
              by_cases hij : j = i.val <;> simp [stdBasis, hij]
            · simp only [he, dite_false, MvPolynomial.eval_C]
              by_cases hij : j = i.val <;> simp [stdBasis, hij]
          · refine Finset.sum_congr rfl fun e' _ => ?_
            have hlt : e'.val.val < m := net.edgeOrder e'.val ⟨m, hm⟩ e'.property
            rw [ih e'.val.val hlt e'.val.isLt j]
            by_cases he : (⟨m, hm⟩ : Fin E) ∈ codingEdges
            · simp only [he, dite_true, MvPolynomial.eval_X]
            · simp only [he, dite_false, MvPolynomial.eval_C]
      exact hrec e.val e.isLt
    have heval_det : ∀ (ω : σ → F) (t : Fin T),
        MvPolynomial.eval ω (symDet t) = (transferMat net (extendAssign net codingEdges α₀ ω) t).det := by
      intro ω t
      have hmat : (transferMat net symAssign t).map (MvPolynomial.eval ω) =
          transferMat net (extendAssign net codingEdges α₀ ω) t := by
        ext i j
        simp only [Matrix.map_apply, transferMat]
        cases (net.path t i).getLast? with
        | none =>
          by_cases hij : j = i <;> simp [stdBasis, hij]
        | some e => exact heval_vec ω e j
      rw [← hmat]
      show MvPolynomial.eval ω (transferMat net symAssign t).det =
        (RingHom.mapMatrix (MvPolynomial.eval ω) (transferMat net symAssign t)).det
      exact RingHom.map_det (MvPolynomial.eval ω) (transferMat net symAssign t)
    have hPne : P ≠ 0 := by
      intro h0
      have hev : MvPolynomial.eval ω₀ P = 0 := by simp [h0]
      rw [show MvPolynomial.eval ω₀ P = ∏ t : Fin T, (transferMat net (extendAssign net codingEdges α₀ ω₀) t).det by
        simp [P, map_prod, heval_det]] at hev
      exact (Finset.prod_ne_zero_iff.mpr fun t _ => hfeas t) hev
    -- Partition σ into η = codingEdges.card disjoint blocks indexed by codingEdges.
    let eBlock : Fin codingEdges.card ≃ {e : Fin E // e ∈ codingEdges} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe codingEdges)).symm
    let blocks (idx : Fin codingEdges.card) : Finset σ :=
      Finset.univ.filter (fun v => v.1 = eBlock idx)
    have hbd_global : ∀ (idx : Fin codingEdges.card) (f : Fin E),
        ∃ (c : Fin k → MvPolynomial σ F) (lam : MvPolynomial σ F),
          (∀ j, blockDeg (blocks idx) (c j) = 0) ∧
          blockDeg (blocks idx) lam = 0 ∧
          ∀ j, globalVec net symAssign f j =
            c j + lam * globalVec net symAssign (eBlock idx).val j := by
      intro idx f
      let e0 := (eBlock idx).val
      have hmem0 : e0 ∈ codingEdges := (eBlock idx).property
      have hbd_add : ∀ p q : MvPolynomial σ F,
          blockDeg (blocks idx) (p + q) ≤ max (blockDeg (blocks idx) p) (blockDeg (blocks idx) q) := by
        intro p q; simp only [blockDeg]
        refine Finset.sup_le fun s hs => ?_
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
        · exact le_trans (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w) h1) (le_max_left _ _)
        · exact le_trans (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w) h2) (le_max_right _ _)
      have hbd_mul : ∀ p q : MvPolynomial σ F,
          blockDeg (blocks idx) (p * q) ≤ blockDeg (blocks idx) p + blockDeg (blocks idx) q := by
        intro p q; simp only [blockDeg]
        refine Finset.sup_le fun s hs => ?_
        have hcoeff := MvPolynomial.mem_support_iff.mp hs
        rw [MvPolynomial.coeff_mul] at hcoeff
        obtain ⟨⟨s₁, s₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
        have hs_eq : s₁ + s₂ = s := by simpa using hmem
        rw [← hs_eq]
        have hsum : ∑ w ∈ blocks idx, (s₁ + s₂) w =
            (∑ w ∈ blocks idx, s₁ w) + (∑ w ∈ blocks idx, s₂ w) := by
          simp [Finsupp.add_apply, Finset.sum_add_distrib]
        rw [hsum]
        exact Nat.add_le_add
          (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w)
            (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
          (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w)
            (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))
      have hbd_sum0 : ∀ {ι : Type} [DecidableEq ι] (t : Finset ι) (g : ι → MvPolynomial σ F),
          (∀ i ∈ t, blockDeg (blocks idx) (g i) = 0) → blockDeg (blocks idx) (∑ i ∈ t, g i) = 0 := by
        intro ι _ t g hg
        induction t using Finset.induction_on with
        | empty => simp [blockDeg, MvPolynomial.support_zero]
        | insert i t hi ih =>
          rw [Finset.sum_insert hi]
          have h1 := hg i (Finset.mem_insert_self i t)
          have h2 := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
          have := hbd_add (g i) (∑ j ∈ t, g j)
          omega
      have hbd_C : ∀ x : F, blockDeg (blocks idx) (MvPolynomial.C x) = 0 := by
        intro x; simp only [blockDeg]
        refine le_antisymm (Finset.sup_le fun s hs => ?_) (Nat.zero_le _)
        have : s = 0 := by
          have := MvPolynomial.mem_support_iff.mp hs
          by_contra hne; simp [MvPolynomial.coeff_C, Ne.symm hne] at this
        simp [this]
      have hbd_X_ne : ∀ (e : Fin E) (he : e ∈ codingEdges) (ch : InChan net e), e ≠ e0 →
          blockDeg (blocks idx) (MvPolynomial.X ⟨⟨e, he⟩, ch⟩ : MvPolynomial σ F) = 0 := by
        intro e he ch hne; simp only [blockDeg]
        refine le_antisymm (Finset.sup_le fun s hs => ?_) (Nat.zero_le _)
        have : s = Finsupp.single ⟨⟨e, he⟩, ch⟩ 1 := by
          have := MvPolynomial.mem_support_iff.mp hs
          by_contra hne'
          simp [MvPolynomial.coeff_X', Ne.symm hne'] at this
        rw [this]
        exact (Finset.sum_eq_zero (s := blocks idx) fun (v : σ) hv => by
          have hveq : v.1 = eBlock idx := (Finset.mem_filter.mp hv).2
          have hne_v : (⟨⟨e, he⟩, ch⟩ : σ) ≠ v := fun h => hne (by
            have h1 := congrArg (fun x : σ => x.1.val) h
            exact h1.trans (congrArg Subtype.val hveq))
          exact Finsupp.single_eq_of_ne hne_v.symm).le
      have hbd_X_le1 : ∀ v : σ, blockDeg (blocks idx) (MvPolynomial.X v : MvPolynomial σ F) ≤ 1 := by
        intro v; simp only [blockDeg]
        refine Finset.sup_le fun s hs => ?_
        have : s = Finsupp.single v 1 := by
          have := MvPolynomial.mem_support_iff.mp hs
          by_contra hne'; simp [MvPolynomial.coeff_X', Ne.symm hne'] at this
        rw [this]
        by_cases hv : v ∈ blocks idx
        · rw [Finset.sum_eq_single v (fun w _ hw => Finsupp.single_eq_of_ne hw) (fun h => absurd hv h)]
          simp
        · rw [Finset.sum_eq_zero (fun w hw => Finsupp.single_eq_of_ne (fun h => hv (by rw [← h]; exact hw)))]
          omega
      have hrec : ∀ (m : ℕ) (hm : m < E),
          ∃ (c : Fin k → MvPolynomial σ F) (lam : MvPolynomial σ F),
            (∀ j, blockDeg (blocks idx) (c j) = 0) ∧
            blockDeg (blocks idx) lam = 0 ∧
            ∀ j, globalVec net symAssign ⟨m, hm⟩ j =
              c j + lam * globalVec net symAssign e0 j := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro hm
          let f' : Fin E := ⟨m, hm⟩
          by_cases hf0 : f' = e0
          · refine ⟨fun _ => 0, 1, fun _ => by simp [blockDeg, MvPolynomial.support_zero],
              by have h := hbd_C 1; change blockDeg (blocks idx) (MvPolynomial.C (1 : F)) = 0 at h; rwa [map_one] at h,
              fun j => by change globalVec net symAssign f' j = _; simp [hf0]⟩
          · have hprev : ∀ e' : {e' : Fin E // net.dst e' = net.src f'},
                ∃ (c' : Fin k → MvPolynomial σ F) (lam' : MvPolynomial σ F),
                  (∀ j, blockDeg (blocks idx) (c' j) = 0) ∧
                  blockDeg (blocks idx) lam' = 0 ∧
                  ∀ j, globalVec net symAssign e'.val j =
                    c' j + lam' * globalVec net symAssign e0 j :=
              fun e' => ih e'.val.val (net.edgeOrder e'.val f' e'.property) e'.val.isLt
            choose c' lam' hc' hlam' heq' using hprev
            let c : Fin k → MvPolynomial σ F := fun j =>
              (∑ i : {i : Fin k // net.source i = net.src f'},
                symAssign f' (Sum.inl i) * MvPolynomial.C (stdBasis i.val j)) +
              (∑ e' : {e' : Fin E // net.dst e' = net.src f'},
                symAssign f' (Sum.inr e') * c' e' j)
            let lam : MvPolynomial σ F :=
              ∑ e' : {e' : Fin E // net.dst e' = net.src f'},
                symAssign f' (Sum.inr e') * lam' e'
            have hbd_sym : ∀ ch : InChan net f', blockDeg (blocks idx) (symAssign f' ch) = 0 := by
              intro ch; simp only [symAssign]
              split_ifs with he
              · exact hbd_X_ne f' he ch hf0
              · exact hbd_C _
            refine ⟨c, lam, ?_, ?_, ?_⟩
            · intro j
              have h1 := hbd_sum0 (ι := {i : Fin k // net.source i = net.src f'})
                Finset.univ
                (fun i => symAssign f' (Sum.inl i) * MvPolynomial.C (stdBasis i.val j)) (fun i _ => by
                  have := hbd_mul (symAssign f' (Sum.inl i)) (MvPolynomial.C (stdBasis i.val j))
                  rw [hbd_sym, hbd_C] at this; omega)
              have h2 := hbd_sum0 (ι := {e' : Fin E // net.dst e' = net.src f'})
                Finset.univ
                (fun e' => symAssign f' (Sum.inr e') * c' e' j) (fun e' _ => by
                  have := hbd_mul (symAssign f' (Sum.inr e')) (c' e' j)
                  rw [hbd_sym, hc' e' j] at this; omega)
              have hadd := hbd_add
                (∑ i : {i : Fin k // net.source i = net.src f'},
                  symAssign f' (Sum.inl i) * MvPolynomial.C (stdBasis i.val j))
                (∑ e' : {e' : Fin E // net.dst e' = net.src f'},
                  symAssign f' (Sum.inr e') * c' e' j)
              rw [h1, h2] at hadd
              exact le_antisymm (by simpa [c] using hadd) (Nat.zero_le _)
            · exact hbd_sum0 (ι := {e' : Fin E // net.dst e' = net.src f'})
                Finset.univ
                (fun e' => symAssign f' (Sum.inr e') * lam' e') (fun e' _ => by
                  have := hbd_mul (symAssign f' (Sum.inr e')) (lam' e')
                  rw [hbd_sym, hlam' e'] at this; omega)
            · intro j
              rw [globalVec_eq]
              simp only [c, lam, Finset.sum_mul, add_assoc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                change symAssign f' (Sum.inl i) * _ = symAssign f' (Sum.inl i) * _
                congr 1
                by_cases hij : j = i.val
                · simp [stdBasis, hij]
                · simp [stdBasis, hij]
              · rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e' _ => by rw [heq' e' j]; ring
      exact hrec f.val f.isLt
    have hbd_e0 : ∀ (idx : Fin codingEdges.card) (j : Fin k),
        blockDeg (blocks idx) (globalVec net symAssign (eBlock idx).val j) ≤ 1 := by
      intro idx j
      let e0 := (eBlock idx).val
      have hmem0 : e0 ∈ codingEdges := (eBlock idx).property
      have hbd_add : ∀ p q : MvPolynomial σ F,
          blockDeg (blocks idx) (p + q) ≤ max (blockDeg (blocks idx) p) (blockDeg (blocks idx) q) := by
        intro p q; simp only [blockDeg]
        refine Finset.sup_le fun s hs => ?_
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
        · exact le_trans (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w) h1) (le_max_left _ _)
        · exact le_trans (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w) h2) (le_max_right _ _)
      have hbd_mul : ∀ p q : MvPolynomial σ F,
          blockDeg (blocks idx) (p * q) ≤ blockDeg (blocks idx) p + blockDeg (blocks idx) q := by
        intro p q; simp only [blockDeg]
        refine Finset.sup_le fun s hs => ?_
        have hcoeff := MvPolynomial.mem_support_iff.mp hs
        rw [MvPolynomial.coeff_mul] at hcoeff
        obtain ⟨⟨s₁, s₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
        have hs_eq : s₁ + s₂ = s := by simpa using hmem
        rw [← hs_eq]
        have hsum : ∑ w ∈ blocks idx, (s₁ + s₂) w =
            (∑ w ∈ blocks idx, s₁ w) + (∑ w ∈ blocks idx, s₂ w) := by
          simp [Finsupp.add_apply, Finset.sum_add_distrib]
        rw [hsum]
        exact Nat.add_le_add
          (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w)
            (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
          (Finset.le_sup (f := fun u => ∑ w ∈ blocks idx, u w)
            (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))
      have hbd_sum : ∀ {ι : Type} [DecidableEq ι] (t : Finset ι) (g : ι → MvPolynomial σ F),
          blockDeg (blocks idx) (∑ i ∈ t, g i) ≤ t.sup (fun i => blockDeg (blocks idx) (g i)) := by
        intro ι _ t g
        induction t using Finset.induction_on with
        | empty => simp [blockDeg, MvPolynomial.support_zero]
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sup_insert]
          exact le_trans (hbd_add _ _) (max_le_max le_rfl ih)
      have hbd_C0 : ∀ x : F, blockDeg (blocks idx) (MvPolynomial.C x) = 0 := fun x => by
        simp only [blockDeg]
        refine le_antisymm (Finset.sup_le fun s hs => ?_) (Nat.zero_le _)
        have : s = 0 := by
          have := MvPolynomial.mem_support_iff.mp hs
          by_contra hne; simp [MvPolynomial.coeff_C, Ne.symm hne] at this
        simp [this]
      have hbd_basis0 : ∀ (i : Fin k), blockDeg (blocks idx) (stdBasis i j : MvPolynomial σ F) = 0 := fun i => by
        by_cases hij : j = i
        · simpa [stdBasis, hij] using hbd_C0 1
        · simpa [stdBasis, hij] using hbd_C0 0
      have hbd_prev0 : ∀ (m : ℕ) (hm : m < e0.val) (j' : Fin k),
          blockDeg (blocks idx) (globalVec net symAssign ⟨m, lt_trans hm e0.isLt⟩ j') = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro hm j'
          let f' : Fin E := ⟨m, lt_trans hm e0.isLt⟩
          have hfne : f' ≠ e0 := fun h => (Nat.ne_of_lt hm) (congrArg Fin.val h)
          rw [globalVec_eq]
          have hsym0 : ∀ ch : InChan net f', blockDeg (blocks idx) (symAssign f' ch) = 0 := by
            intro ch; simp only [symAssign]
            split_ifs with he
            · simp only [blockDeg]
              refine le_antisymm (Finset.sup_le fun s hs => ?_) (Nat.zero_le _)
              have : s = Finsupp.single ⟨⟨f', he⟩, ch⟩ 1 := by
                have := MvPolynomial.mem_support_iff.mp hs
                by_contra hne'; simp [MvPolynomial.coeff_X', Ne.symm hne'] at this
              rw [this]; exact (Finset.sum_eq_zero (s := blocks idx) fun (v : σ) hv =>
                Finsupp.single_eq_of_ne (a := (⟨⟨f', he⟩, ch⟩ : σ)) (b := (1 : ℕ)) (a' := v)
                  (fun h : v = ⟨⟨f', he⟩, ch⟩ =>
                    hfne (Fin.ext ((congrArg (fun x : σ => x.1.val.val) h.symm).trans
                      (congrArg (fun x : {e : Fin E // e ∈ codingEdges} => x.val.val) (Finset.mem_filter.mp hv).2))))).le
            · exact hbd_C0 _
          have hbd_10 : ∀ (i : Fin k) (jj : Fin k), blockDeg (blocks idx) (stdBasis i jj : MvPolynomial σ F) = 0 := fun i jj => by
            by_cases hij : jj = i
            · simp only [stdBasis, hij, ite_true]
              simpa [MvPolynomial.C_1] using hbd_C0 1
            · simp only [stdBasis, hij, ite_false]
              simp [blockDeg, MvPolynomial.support_zero]
          have h1 : blockDeg (blocks idx) (∑ i : {i : Fin k // net.source i = net.src f'},
              symAssign f' (Sum.inl i) * (stdBasis i.val j' : MvPolynomial σ F)) ≤ 0 := by
            refine le_trans (hbd_sum Finset.univ _) (Finset.sup_le fun i _ => ?_)
            have := hbd_mul (symAssign f' (Sum.inl i)) (stdBasis i.val j' : MvPolynomial σ F)
            rw [hsym0, hbd_10] at this; exact this
          have h2 : blockDeg (blocks idx) (∑ e' : {e' : Fin E // net.dst e' = net.src f'},
              symAssign f' (Sum.inr e') * globalVec net symAssign e'.val j') ≤ 0 := by
            refine le_trans (hbd_sum Finset.univ _) (Finset.sup_le fun e' _ => ?_)
            have hlt' : e'.val.val < m := net.edgeOrder e'.val f' e'.property
            have := hbd_mul (symAssign f' (Sum.inr e')) (globalVec net symAssign e'.val j')
            rw [hsym0, ih e'.val.val hlt' (lt_trans hlt' hm) j'] at this; exact this
          have hadd := hbd_add
            (∑ i : {i : Fin k // net.source i = net.src f'},
              symAssign f' (Sum.inl i) * (stdBasis i.val j' : MvPolynomial σ F))
            (∑ e' : {e' : Fin E // net.dst e' = net.src f'},
              symAssign f' (Sum.inr e') * globalVec net symAssign e'.val j')
          exact le_antisymm (le_trans hadd (max_le h1 h2)) (Nat.zero_le _)
      have hX_le1 : ∀ ch : InChan net e0, blockDeg (blocks idx) (symAssign e0 ch) ≤ 1 := by
        intro ch; simp only [symAssign, hmem0, dite_true, blockDeg]
        refine Finset.sup_le fun s hs => ?_
        have : s = Finsupp.single ⟨⟨e0, hmem0⟩, ch⟩ 1 := by
          have := MvPolynomial.mem_support_iff.mp hs
          by_contra hne'; simp [MvPolynomial.coeff_X', Ne.symm hne'] at this
        rw [this]
        have hmem_v : (⟨⟨e0, hmem0⟩, ch⟩ : σ) ∈ blocks idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single _ (fun w _ hw => Finsupp.single_eq_of_ne hw) (fun h => absurd hmem_v h)]
        simp
      rw [globalVec_eq]
      have hbd_10j : ∀ (i : Fin k), blockDeg (blocks idx) (stdBasis i j : MvPolynomial σ F) = 0 := fun i => by
        by_cases hij : j = i
        · simp only [stdBasis, hij, ite_true]
          simpa [MvPolynomial.C_1] using hbd_C0 1
        · simp only [stdBasis, hij, ite_false]
          simp [blockDeg, MvPolynomial.support_zero]
      have h1 : blockDeg (blocks idx) (∑ i : {i : Fin k // net.source i = net.src e0},
          symAssign e0 (Sum.inl i) * (stdBasis i.val j : MvPolynomial σ F)) ≤ 1 := by
        refine le_trans (hbd_sum Finset.univ _) (Finset.sup_le fun i _ => ?_)
        have := hbd_mul (symAssign e0 (Sum.inl i)) (stdBasis i.val j : MvPolynomial σ F)
        rw [hbd_10j] at this; exact le_trans this (hX_le1 _)
      have h2 : blockDeg (blocks idx) (∑ e' : {e' : Fin E // net.dst e' = net.src e0},
          symAssign e0 (Sum.inr e') * globalVec net symAssign e'.val j) ≤ 1 := by
        refine le_trans (hbd_sum Finset.univ _) (Finset.sup_le fun e' _ => ?_)
        have hlt' : e'.val.val < e0.val := net.edgeOrder e'.val e0 e'.property
        have := hbd_mul (symAssign e0 (Sum.inr e')) (globalVec net symAssign e'.val j)
        rw [hbd_prev0 e'.val.val hlt' j] at this; exact le_trans this (hX_le1 _)
      have hadd := hbd_add
        (∑ i : {i : Fin k // net.source i = net.src e0},
          symAssign e0 (Sum.inl i) * (stdBasis i.val j : MvPolynomial σ F))
        (∑ e' : {e' : Fin E // net.dst e' = net.src e0},
          symAssign e0 (Sum.inr e') * globalVec net symAssign e'.val j)
      exact le_trans hadd (max_le h1 h2)
    have hdeg_P : ∀ idx : Fin codingEdges.card, blockDeg (blocks idx) P ≤ T := by
      intro idx
      calc blockDeg (blocks idx) P
          ≤ ∑ t : Fin T, blockDeg (blocks idx) (symDet t) := blockDeg_prod_le _ _ _
        _ ≤ ∑ _t : Fin T, 1 := Finset.sum_le_sum fun t _ => by
            have hrow : ∀ i : Fin k, ∃ (c : Fin k → MvPolynomial σ F) (lam : MvPolynomial σ F),
                (∀ j, blockDeg (blocks idx) (c j) = 0) ∧
                blockDeg (blocks idx) lam = 0 ∧
                ∀ j, transferMat net symAssign t i j =
                  c j + lam * globalVec net symAssign (eBlock idx).val j := by
              intro i
              cases hlast : (net.path t i).getLast? with
              | none =>
                refine ⟨fun j => (stdBasis i j : MvPolynomial σ F), 0, fun j => ?_,
                  by simp [blockDeg, MvPolynomial.support_zero], fun j => by simp [transferMat, hlast]⟩
                by_cases hij : j = i
                · simp only [stdBasis, hij, ite_true, blockDeg]
                  refine le_antisymm (Finset.sup_le fun s hs => ?_) (Nat.zero_le _)
                  have : s = 0 := by
                    have := MvPolynomial.mem_support_iff.mp hs
                    by_contra hne'; simp [MvPolynomial.coeff_one, Ne.symm hne'] at this
                  simp [this]
                · simp [stdBasis, hij, blockDeg, MvPolynomial.support_zero]
              | some f =>
                simpa [transferMat, hlast] using hbd_global idx f
            choose B₀ μ hB₀ hμ heq using hrow
            have hmat : transferMat net symAssign t =
                Matrix.of (fun i j => B₀ i j + μ i * globalVec net symAssign (eBlock idx).val j) :=
              Matrix.ext fun i j => heq i j
            simp only [symDet, hmat]
            exact blockDeg_det_rank_one (blocks idx) B₀ μ (globalVec net symAssign (eBlock idx).val)
              hB₀ hμ (hbd_e0 idx)
        _ = T := by simp
    have hsz := block_schwartz_zippel codingEdges.card blocks
      (fun e₁ e₂ hne => Finset.disjoint_left.mpr fun v h1 h2 =>
        hne (eBlock.injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))
      T hT P hPne
      (fun v => ⟨eBlock.symm v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩⟩)
      hdeg_P
    refine le_trans hsz (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro t ht0
      apply hω
      rw [show MvPolynomial.eval ω P = ∏ t : Fin T, (transferMat net (extendAssign net codingEdges α₀ ω) t).det by
        simp [P, map_prod, heval_det]]
      exact Finset.prod_eq_zero (Finset.mem_univ t) ht0
  · -- Part 2: Jaggi deterministic LIF algorithm, universal constant C = 14.
    refine ⟨14, by norm_num, ?_⟩
    intro numV E k T net F _ _ _ enum idx hidx1 hidx2
    -- Prove loop invariant on m ≤ E edges processed:
    -- (1) ∀ f < m, out f = globalVec net assign f
    -- (2) ∀ t i, B t i = match ((path t i).filter (·.val < m)).getLast? with none => stdBasis i | some f => out f
    -- (3) ∀ t i j, vdot (A t i) (B t j) = if i = j then 1 else 0
    -- (4) steps ≤ 14 * m * T * k * (k + T)
    let s1Step := jaggiS1Step net enum idx
    let s2Step := @jaggiS2Step k T E F _ _
    let stepFn := jaggiStepFn net enum idx
    have hpred_valid : ∀ (e : Fin E) (t : Fin T) (i : Fin k) (pred : Option (Fin E)),
        findPred (net.path t i) e = some pred →
        e ∈ net.path t i ∧
        match pred with
        | none => net.source i = net.src e
        | some e' => e' < e ∧ net.dst e' = net.src e ∧
            ((net.path t i).filter (fun f => f.val < e.val)).getLast? = some e' := by
      intro e t i pred hfp
      have hmem : e ∈ net.path t i := (findPred_isSome_iff _ _).mp (by simp [hfp])
      refine ⟨hmem, ?_⟩
      have hchain := net.path_chain t i
      have hhead := net.path_head t i
      have hpw := path_pairwise_lt net t i
      cases hl : net.path t i with
      | nil => simp [hl] at hmem
      | cons a rest =>
        rw [hl] at hfp hchain hhead hpw
        simp only [findPred] at hfp
        by_cases ha : a = e
        · subst ha; simp only [ite_true, Option.some.injEq] at hfp
          subst pred; exact hhead.symm
        · simp only [if_neg ha] at hfp
          have hgo : ∀ (prev : Fin E) (bs : List (Fin E)),
              (prev :: bs).IsChain (fun e₁ e₂ => net.dst e₁ = net.src e₂) →
              (prev :: bs).Pairwise (· < ·) →
              findPred.go e prev bs = some pred →
              ∃ e' : Fin E, pred = some e' ∧ e' < e ∧ net.dst e' = net.src e ∧
                ((prev :: bs).filter (fun f => f.val < e.val)).getLast? = some e' := by
            intro prev bs
            induction bs generalizing prev with
            | nil => simp [findPred.go]
            | cons b bs ih =>
              intro hc hp hf
              rcases List.isChain_cons_cons.mp hc with ⟨hch, hct⟩
              rcases List.pairwise_cons.mp hp with ⟨hph, hpt⟩
              simp only [findPred.go] at hf
              by_cases hb : b = e
              · subst hb
                simp only [ite_true, Option.some.injEq] at hf
                refine ⟨prev, hf.symm, net.edgeOrder prev b hch, hch, ?_⟩
                have hgt_bs : ∀ x ∈ bs, ¬ (x.val < b.val) := fun x hx => by
                  have hbx := List.rel_of_pairwise_cons hpt hx
                  exact not_lt.mpr (le_of_lt hbx)
                have hlt_p : prev.val < b.val := net.edgeOrder prev b hch
                have hfilt_bs : bs.filter (fun f => decide (f.val < b.val)) = [] :=
                  List.filter_eq_nil_iff.mpr fun x hx hd => hgt_bs x hx (decide_eq_true_eq.mp hd)
                rw [List.filter_cons, if_pos (decide_eq_true hlt_p),
                    List.filter_cons, if_neg (by simp), hfilt_bs]
                rfl
              · simp only [if_neg hb] at hf
                obtain ⟨e', hpe, hlt', hd', hlast'⟩ := ih b hct hpt hf
                refine ⟨e', hpe, hlt', hd', ?_⟩
                have hlt_pb : prev.val < b.val := net.edgeOrder prev b hch
                have hlt_be : b.val < e.val := by
                  have he_in : e ∈ bs := (by
                    have hgo_mem : ∀ (p : Fin E) (l : List (Fin E)),
                        (findPred.go e p l).isSome → e ∈ l := by
                      intro p l; induction l generalizing p with
                      | nil => simp [findPred.go]
                      | cons x xs ihx =>
                        simp only [findPred.go, List.mem_cons]
                        by_cases hx : x = e
                        · intro _; exact Or.inl hx.symm
                        · simp only [if_neg hx]; intro h; exact Or.inr (ihx x h)
                    exact hgo_mem b bs (by simp [hf]))
                  exact List.rel_of_pairwise_cons hpt he_in
                have hne_nil : ((b :: bs).filter (fun f => f.val < e.val)) ≠ [] := by
                  intro h; simp only [List.filter_cons, hlt_be, decide_true, ite_true] at h
                  exact List.cons_ne_nil _ _ h
                have hlt_pe : prev.val < e.val := lt_trans hlt_pb hlt_be
                conv_lhs => rw [List.filter_cons]
                rw [if_pos (decide_eq_true hlt_pe)]
                rw [List.getLast?_cons_of_ne_nil hne_nil]
                exact hlast'
          obtain ⟨e', rfl, hlt', hd', hlast'⟩ := hgo a rest hchain hpw hfp
          refine ⟨hlt', hd', ?_⟩
          exact hlast'
    have hinv_step : ∀ (m : ℕ) (hm : m ≤ E),
        let st := ((List.finRange E).take m).foldl stepFn (initJaggi net)
        (∀ f : Fin E, f.val < m → st.out f = globalVec net st.assign f) ∧
        (∀ t i, st.B t i = match ((net.path t i).filter (fun f => f.val < m)).getLast? with
          | none => stdBasis i | some f => st.out f) ∧
        (∀ t i j, vdot (st.A t i) (st.B t j) = if i = j then 1 else 0) ∧
        st.steps ≤ 14 * m * T * k * (k + T) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [List.take_zero, List.foldl_nil, initJaggi]
        refine ⟨fun f hf => by omega, fun t i => by simp, fun t i j => ?_, by simp⟩
        simp only [vdot, stdBasis]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]; refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hxi : x = i
          · subst hxi; simp [hij]
          · simp [hxi]
      | succ m ih =>
        intro hm
        have htake : (List.finRange E).take (m + 1) =
            (List.finRange E).take m ++ [⟨m, hm⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [List.getElem_finRange]
        rw [htake, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        obtain ⟨hout, hB, hAB, hsteps⟩ := ih (by omega)
        set st := ((List.finRange E).take m).foldl stepFn (initJaggi net)
        let e : Fin E := ⟨m, hm⟩
        let act := activeList net e
        have hact_len : act.length ≤ T := activeList_length_le net e
        have hact_nodup_t : (act.map Prod.fst).Nodup := by
          simp only [act, activeList, List.map_flatMap]
          have h1 : ∀ t ∈ List.finRange T,
              (((List.finRange k).filterMap fun i =>
                (findPred (net.path t i) e).map fun pred => (t, i, pred)).map Prod.fst).Nodup ∧
              ∀ x ∈ (((List.finRange k).filterMap fun i =>
                (findPred (net.path t i) e).map fun pred => (t, i, pred)).map Prod.fst), x = t := by
            intro t _
            have hle1 : ((List.finRange k).filterMap fun i =>
                (findPred (net.path t i) e).map fun pred => (t, i, pred)).length ≤ 1 := by
              have hlen : ((List.finRange k).filterMap fun i =>
                  (findPred (net.path t i) e).map fun pred => (t, i, pred)).length =
                  ((List.finRange k).filter (fun i => e ∈ net.path t i)).length := by
                have hfm : ∀ {α β : Type} (l : List α) (f : α → Option β),
                    (l.filterMap f).length = (l.filter (fun x => (f x).isSome)).length := by
                  intro α β l f; induction l with
                  | nil => simp
                  | cons x xs ih => cases hfx : f x <;> simp [List.filterMap_cons, List.filter_cons, hfx, ih]
                rw [hfm (List.finRange k) (fun i => (findPred (net.path t i) e).map fun pred => (t, i, pred))]
                exact congrArg List.length (List.filter_congr fun i _ =>
                  Bool.eq_iff_iff.mpr (by simpa using findPred_isSome_iff (net.path t i) e))
              rw [hlen]
              have hp := List.Pairwise.filter (fun i => e ∈ net.path t i) (List.nodup_finRange k)
              cases hl : (List.finRange k).filter (fun i => e ∈ net.path t i) with
              | nil => simp
              | cons i rest =>
                cases rest with
                | nil => simp
                | cons j rest' =>
                  rw [hl] at hp
                  have hij := List.rel_of_pairwise_cons hp List.mem_cons_self
                  have hmi : i ∈ (List.finRange k).filter (fun i => decide (e ∈ net.path t i)) :=
                    hl.symm ▸ List.mem_cons_self
                  have hmj : j ∈ (List.finRange k).filter (fun i => decide (e ∈ net.path t i)) :=
                    hl.symm ▸ List.mem_cons_of_mem i List.mem_cons_self
                  have hi : e ∈ net.path t i := decide_eq_true_eq.mp (List.mem_filter.mp hmi).2
                  have hj : e ∈ net.path t j := decide_eq_true_eq.mp (List.mem_filter.mp hmj).2
                  exact absurd hj (net.path_disj t i j hij hi)
            refine ⟨?_, fun x hx => ?_⟩
            · cases hl : ((List.finRange k).filterMap fun i =>
                (findPred (net.path t i) e).map fun pred => (t, i, pred)).map Prod.fst with
              | nil => simp
              | cons x xs =>
                cases xs with
                | nil => simp
                | cons y ys => have := congrArg List.length hl; simp at this; omega
            · obtain ⟨⟨t', i', p'⟩, hm', rfl⟩ := List.mem_map.mp hx
              obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hm'
              cases hfp : findPred (net.path t i) e with
              | none => simp [hfp] at hi
              | some pred => simp [hfp] at hi; exact hi.1.symm
          exact (List.nodup_flatMap).mpr ⟨fun t ht => (h1 t ht).1,
            List.Pairwise.imp (fun {t₁ t₂} hne x hx1 hx2 => by
              have h1e := (h1 t₁ (List.mem_finRange t₁)).2 x hx1
              have h2e := (h1 t₂ (List.mem_finRange t₂)).2 x hx2
              exact hne (h1e.symm.trans h2e)) (List.nodup_finRange T)⟩
        have hact_mem_iff : ∀ t i pred, (t, i, pred) ∈ act ↔ findPred (net.path t i) e = some pred := by
          intro t i pred
          simp only [act, activeList, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
          constructor
          · rintro ⟨t', _, i', _, p', hfp, heq⟩
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using heq
            exact hfp
          · intro hfp; exact ⟨t, List.mem_finRange t, i, List.mem_finRange i, pred, hfp, rfl⟩
        -- Step 1 invariant: v is in span of incoming channels with coefficients c,
        -- and vdot a v ≠ 0 for every processed entry.
        let s1Fn := s1Step st e
        have hs1_inv : ∀ (l : List (Fin T × Fin k × Option (Fin E))),
            (∀ x ∈ l, x ∈ act) → l.length ≤ T →
            let res := l.foldl s1Fn (fun _ => 0, fun _ => 0, [], 0)
            (∀ j, res.1 j =
              (∑ i : {i : Fin k // net.source i = net.src e}, res.2.1 (Sum.inl i) * stdBasis i.val j) +
              (∑ e' : {e' : Fin E // net.dst e' = net.src e}, res.2.1 (Sum.inr e') * st.out e'.val j)) ∧
            (∀ p ∈ res.2.2.1, vdot p.1 res.1 ≠ 0) ∧
            (∀ (t : Fin T) (i : Fin k) (pred : Option (Fin E)), (t, i, pred) ∈ l →
              ∃ b, (st.A t i, b) ∈ res.2.2.1) ∧
            res.2.2.1.length = l.length ∧
            res.2.2.2 ≤ l.length * (12 * T * k) := by
          intro l
          induction l using List.reverseRecOn with
          | nil =>
            intro _ _
            simp
          | append_singleton l entry ih =>
            intro hsub hlen
            obtain ⟨t, i, pred⟩ := entry
            have hmem_act : (t, i, pred) ∈ act := hsub (t, i, pred) (by simp)
            have hfp := (hact_mem_iff t i pred).mp hmem_act
            have hpv := hpred_valid e t i pred hfp
            obtain ⟨hv_eq, hdone_ne, hdone_mem, hdone_len, hsc_le⟩ :=
              ih (fun x hx => hsub x (by simp [hx])) (by simp at hlen; omega)
            rw [List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            set acc := l.foldl s1Fn (fun _ => 0, fun _ => 0, [], 0)
            set a := st.A t i
            set b : Fin k → F := Option.elim pred (stdBasis i) st.out
            have hab_one : vdot a b = 1 := by
              have hBt_gen : ∀ p : Option (Fin E), findPred (net.path t i) e = some p →
                  st.B t i = Option.elim p (stdBasis i) st.out := by
                intro p hfp'
                have hpv' := hpred_valid e t i p hfp'
                rw [hB t i]
                cases p with
                | none =>
                  have hemp : (net.path t i).filter (fun f => f.val < m) = [] := by
                    refine List.filter_eq_nil_iff.mpr fun f hf => ?_
                    simp only [decide_eq_true_eq, not_lt]
                    have hpw := path_pairwise_lt net t i
                    cases hl : net.path t i with
                    | nil => simp [hl] at hf
                    | cons x xs =>
                      rw [hl] at hfp' hpw hf
                      simp only [findPred] at hfp'
                      split_ifs at hfp' with hx
                      · subst hx
                        rcases List.mem_cons.mp hf with rfl | hf'
                        · exact le_rfl
                        · exact le_of_lt (List.rel_of_pairwise_cons hpw hf')
                      · exfalso
                        have hgo_some : ∀ q l, findPred.go e q l = some none → False := by
                          intro q l; induction l generalizing q with
                          | nil => simp [findPred.go]
                          | cons y ys ihy =>
                            intro h; simp only [findPred.go] at h
                            by_cases hy : y = e
                            · rw [if_pos hy] at h; cases h
                            · rw [if_neg hy] at h; exact ihy y h
                        exact hgo_some x xs hfp'
                  simp [hemp]
                | some e' =>
                  have hlast_e : ((net.path t i).filter (fun f => f.val < m)).getLast? = some e' :=
                    hpv'.2.2.2
                  simp [hlast_e]
              have hBt : st.B t i = b := hBt_gen pred hfp
              rw [← hBt, hAB t i i]; simp
            have hT1 : 1 ≤ T := by simp at hlen; omega
            have hk1 : 1 ≤ k := by have := i.isLt; omega
            simp only [s1Fn, s1Step, jaggiS1Step]
            by_cases hav : vdot a acc.1 ≠ 0
            · rw [if_pos hav]
              refine ⟨hv_eq, ?_, ?_, by simp [hdone_len], ?_⟩
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hav
                · exact hdone_ne p hp'
              · intro t' i' pred' hmem'
                rcases List.mem_append.mp hmem' with hl' | hs'
                · obtain ⟨b', hb'⟩ := hdone_mem t' i' pred' hl'
                  exact ⟨b', List.mem_cons_of_mem _ hb'⟩
                · simp only [List.mem_singleton, Prod.mk.injEq] at hs'
                  obtain ⟨rfl, rfl, rfl⟩ := hs'
                  exact ⟨_, List.mem_cons_self⟩
              · simp only [List.length_append, List.length_singleton]
                have h2k : 2 * k ≤ 12 * T * k := by nlinarith
                have hmul : (l.length + 1) * (12 * T * k) = l.length * (12 * T * k) + 12 * T * k := by ring
                rw [hmul]; exact Nat.add_le_add hsc_le h2k
            · push Not at hav
              rw [if_neg (not_not.mpr hav)]
              let forb : List F := acc.2.2.1.map fun (p : (Fin k → F) × (Fin k → F)) => -(vdot p.1 b) * (vdot p.1 acc.1)⁻¹
              have hforb_len : forb.length = l.length := by simp [forb, hdone_len]
              have hforb_lt : forb.length < T := by simp at hlen; omega
              obtain ⟨hα_nf, hms_le⟩ := markAndPick_spec enum idx hidx1 hidx2 forb hforb_lt
              let α := (markAndPick enum idx forb).1
              have hforb_eq : acc.2.2.1.map (fun (p : (Fin k → F) × (Fin k → F)) => -(vdot p.1 b) * (vdot p.1 acc.1)⁻¹) = forb := rfl
              refine ⟨?_, ?_, ?_, by simp [hdone_len], ?_⟩
              · intro j
                have hadd_b_gen : ∀ p : Option (Fin E), findPred (net.path t i) e = some p →
                    Option.elim p (stdBasis i) st.out j =
                    (∑ i' : {i' : Fin k // net.source i' = net.src e},
                      (match p, (Sum.inl i' : InChan net e) with
                        | none, Sum.inl src_i => if src_i.val = i then (1 : F) else 0
                        | some e', Sum.inr in_e => if in_e.val = e' then 1 else 0
                        | _, _ => 0) * stdBasis i'.val j) +
                    (∑ e' : {e' : Fin E // net.dst e' = net.src e},
                      (match p, (Sum.inr e' : InChan net e) with
                        | none, Sum.inl src_i => if src_i.val = i then (1 : F) else 0
                        | some e'', Sum.inr in_e => if in_e.val = e'' then 1 else 0
                        | _, _ => 0) * st.out e'.val j) := fun p hfp' => by
                  have hpv' := hpred_valid e t i p hfp'
                  cases p with
                  | none =>
                    have hsrc_i : net.source i = net.src e := hpv'.2
                    dsimp only [Option.elim]
                    have hsum2 : (∑ e' : {e' : Fin E // net.dst e' = net.src e}, (0 : F) * st.out e'.val j) = 0 := by
                      simp
                    change stdBasis i j =
                      (∑ i' : {i' : Fin k // net.source i' = net.src e},
                        (if i'.val = i then (1 : F) else 0) * stdBasis i'.val j) +
                      (∑ e' : {e' : Fin E // net.dst e' = net.src e}, (0 : F) * st.out e'.val j)
                    rw [hsum2, add_zero, Finset.sum_eq_single ⟨i, hsrc_i⟩]
                    · simp
                    · intro i' _ hi'
                      have hne : i'.val ≠ i := fun h => hi' (Subtype.ext h)
                      simp [hne]
                    · simp
                  | some e0 =>
                    have hdst_e : net.dst e0 = net.src e := hpv'.2.2.1
                    dsimp only [Option.elim]
                    have hsum1 : (∑ i' : {i' : Fin k // net.source i' = net.src e}, (0 : F) * stdBasis i'.val j) = 0 := by
                      simp
                    change st.out e0 j =
                      (∑ i' : {i' : Fin k // net.source i' = net.src e}, (0 : F) * stdBasis i'.val j) +
                      (∑ e' : {e' : Fin E // net.dst e' = net.src e},
                        (if e'.val = e0 then (1 : F) else 0) * st.out e'.val j)
                    rw [hsum1, zero_add, Finset.sum_eq_single ⟨e0, hdst_e⟩]
                    · simp
                    · intro e' _ he'
                      have hne : e'.val ≠ e0 := fun h => he' (Subtype.ext h)
                      simp [hne]
                    · simp
                dsimp only
                rw [hv_eq j, hadd_b_gen pred hfp]
                simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
                ring_nf
                congr 1
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · dsimp only
                  have hdot : vdot a (fun j => α * acc.1 j + b j) = α * vdot a acc.1 + vdot a b := by
                    simp only [vdot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
                  rw [hdot, hav, mul_zero, zero_add, hab_one]; exact one_ne_zero
                · dsimp only
                  have hdot : vdot p.1 (fun j => α * acc.1 j + b j) = α * vdot p.1 acc.1 + vdot p.1 b := by
                    simp only [vdot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
                  rw [hdot]
                  have hne : vdot p.1 acc.1 ≠ 0 := hdone_ne p hp'
                  intro h0
                  apply hα_nf
                  refine List.mem_map.mpr ⟨p, hp', ?_⟩
                  have hmul : α * vdot p.1 acc.1 = - vdot p.1 b := by linear_combination h0
                  calc -(vdot p.1 b) * (vdot p.1 acc.1)⁻¹
                      = (α * vdot p.1 acc.1) * (vdot p.1 acc.1)⁻¹ := by rw [hmul]
                    _ = α := by field_simp [hne]
              · intro t' i' pred' hmem'
                rcases List.mem_append.mp hmem' with hl' | hs'
                · obtain ⟨b', hb'⟩ := hdone_mem t' i' pred' hl'
                  exact ⟨b', List.mem_cons_of_mem _ hb'⟩
                · simp only [List.mem_singleton, Prod.mk.injEq] at hs'
                  obtain ⟨rfl, rfl, rfl⟩ := hs'
                  exact ⟨_, List.mem_cons_self⟩
              · simp only [List.length_append, List.length_singleton]
                rw [hdone_len]
                have hmul : (l.length + 1) * (12 * T * k) = l.length * (12 * T * k) + 12 * T * k := by ring
                rw [hmul]
                have hinc : 2 * k + l.length * (2 * k + 2) + (markAndPick enum idx forb).2 + 2 * k + (l.length + 1) ≤
                    12 * T * k := by
                  have hlt_T : l.length + 1 ≤ T := by simp at hlen; omega
                  have h4k : k ≤ T * k := Nat.le_mul_of_pos_left k hT1
                  have h2T : T ≤ T * k := Nat.le_mul_of_pos_right T hk1
                  have hlT : l.length ≤ T := by omega
                  have h2k3 : 2 * k + 3 ≤ 2 * k + 3 * k := by omega
                  have hlm : l.length * (2 * k + 3) ≤ T * (2 * k + 3 * k) := Nat.mul_le_mul hlT h2k3
                  have hms' : (markAndPick enum idx forb).2 ≤ 2 * T + l.length := by
                    simpa [hforb_len] using hms_le
                  have hstep : 2 * k + l.length * (2 * k + 2) + (2 * T + l.length) + 2 * k + (l.length + 1) ≤
                      12 * T * k := by
                    calc 2 * k + l.length * (2 * k + 2) + (2 * T + l.length) + 2 * k + (l.length + 1)
                        = 4 * k + 2 * T + (l.length + 1) + l.length * (2 * k + 3) := by ring
                      _ ≤ 4 * (T * k) + 2 * (T * k) + (T * k) + T * (2 * k + 3 * k) := by omega
                      _ = 12 * T * k := by ring
                  omega
                have hgoal_sum : acc.2.2.2 + (2 * k + l.length * (2 * k + 2) + (markAndPick enum idx forb).2 + 2 * k + (l.length + 1)) ≤
                    l.length * (12 * T * k) + 12 * T * k := Nat.add_le_add hsc_le hinc
                change acc.2.2.2 + 2 * k + l.length * (2 * k + 2) + (markAndPick enum idx forb).2 + 2 * k + (l.length + 1) ≤
                    l.length * (12 * T * k) + 12 * T * k
                exact le_trans (le_of_eq (by ring)) hgoal_sum
        obtain ⟨hv_eq, hdone_ne, hdone_mem, _, hsc1_le⟩ :=
          hs1_inv act (fun _ h => h) hact_len
        set s1 := act.foldl s1Fn (fun _ => 0, fun _ => 0, [], 0)
        have hdot_ne : ∀ t i pred, (t, i, pred) ∈ act → vdot (st.A t i) s1.1 ≠ 0 := by
          intro t i pred hm
          obtain ⟨b', hb'⟩ := hdone_mem t i pred hm
          exact hdone_ne (st.A t i, b') hb'
        -- Step 2 invariant: dual updates across distinct sinks in act.
        let s2Fn := s2Step s1.1
        have hs2_inv : ∀ (l : List (Fin T × Fin k × Option (Fin E))),
            (l.map Prod.fst).Nodup →
            (∀ x ∈ l, x ∈ act) →
            let res := l.foldl s2Fn (st.B, st.A, 0)
            (∀ t, t ∉ l.map Prod.fst → res.1 t = st.B t ∧ res.2.1 t = st.A t) ∧
            (∀ t i pred, (t, i, pred) ∈ l →
              res.1 t = Function.update (st.B t) i s1.1) ∧
            (∀ t i j, vdot (res.2.1 t i) (res.1 t j) = if i = j then 1 else 0) ∧
            res.2.2 ≤ l.length * (9 * k * k) := by
          intro l
          induction l using List.reverseRecOn with
          | nil =>
            intro _ _
            exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => by simp at h, hAB, by simp⟩
          | append_singleton l entry ih =>
            intro hnd hsub
            obtain ⟨t, i, pred⟩ := entry
            have hnd_l : (l.map Prod.fst).Nodup := by
              rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
            have ht_nl : t ∉ l.map Prod.fst := by
              rw [List.map_append, List.map_singleton] at hnd
              intro hmem
              exact (List.nodup_append.mp hnd).2.2 t hmem t (List.mem_singleton_self t) rfl
            obtain ⟨hother, hupd, hdual, hsc2⟩ := ih hnd_l (fun x hx => hsub x (by simp [hx]))
            rw [List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            set acc := l.foldl s2Fn (st.B, st.A, 0)
            have ht_eq := hother t ht_nl
            have hγ : vdot (acc.2.1 t i) s1.1 ≠ 0 := by
              rw [ht_eq.2]; exact hdot_ne t i pred (hsub (t, i, pred) (by simp))
            have hk1 : 1 ≤ k := by have := i.isLt; omega
            simp only [s2Fn, s2Step, jaggiS2Step]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro t' ht'
              rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or] at ht'
              rw [Function.update_of_ne ht'.2, Function.update_of_ne ht'.2]
              exact hother t' ht'.1
            · intro t' i' pred' hmem'
              rcases List.mem_append.mp hmem' with hl' | hs'
              · have hne : t' ≠ t := fun he => ht_nl (he ▸ List.mem_map.mpr ⟨(t', i', pred'), hl', rfl⟩)
                simp only [Function.update_of_ne hne]
                exact hupd t' i' pred' hl'
              · simp only [List.mem_singleton, Prod.mk.injEq] at hs'
                obtain ⟨rfl, rfl, rfl⟩ := hs'
                simp [ht_eq.1]
            · intro t' p q
              by_cases htt : t' = t
              · subst htt
                simp only [Function.update_self]
                by_cases hpi : p = i
                · subst hpi; simp only [ite_true]
                  by_cases hqi : q = p
                  · subst hqi; simp only [Function.update_self, ite_true]
                    have : vdot (fun l => (vdot (acc.2.1 t' q) s1.1)⁻¹ * acc.2.1 t' q l) s1.1 =
                        (vdot (acc.2.1 t' q) s1.1)⁻¹ * vdot (acc.2.1 t' q) s1.1 := by
                      simp [vdot, Finset.mul_sum, mul_assoc]
                    rw [this, inv_mul_cancel₀ hγ]
                  · simp only [Function.update_of_ne hqi, if_neg (Ne.symm hqi)]
                    have : vdot (fun l => (vdot (acc.2.1 t' p) s1.1)⁻¹ * acc.2.1 t' p l) (acc.1 t' q) =
                        (vdot (acc.2.1 t' p) s1.1)⁻¹ * vdot (acc.2.1 t' p) (acc.1 t' q) := by
                      simp [vdot, Finset.mul_sum, mul_assoc]
                    rw [this, hdual t' p q, if_neg (Ne.symm hqi), mul_zero]
                · simp only [if_neg hpi]
                  by_cases hqi : q = i
                  · subst hqi; simp only [Function.update_self, if_neg hpi]
                    have : vdot (fun l => acc.2.1 t' p l -
                          vdot (acc.2.1 t' p) s1.1 * (vdot (acc.2.1 t' q) s1.1)⁻¹ * acc.2.1 t' q l) s1.1 =
                        vdot (acc.2.1 t' p) s1.1 -
                          vdot (acc.2.1 t' p) s1.1 * (vdot (acc.2.1 t' q) s1.1)⁻¹ * vdot (acc.2.1 t' q) s1.1 := by
                      simp only [vdot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
                    rw [this]; field_simp [hγ]; ring
                  · simp only [Function.update_of_ne hqi]
                    have : vdot (fun l => acc.2.1 t' p l -
                          vdot (acc.2.1 t' p) s1.1 * (vdot (acc.2.1 t' i) s1.1)⁻¹ * acc.2.1 t' i l) (acc.1 t' q) =
                        vdot (acc.2.1 t' p) (acc.1 t' q) -
                          vdot (acc.2.1 t' p) s1.1 * (vdot (acc.2.1 t' i) s1.1)⁻¹ * vdot (acc.2.1 t' i) (acc.1 t' q) := by
                      simp only [vdot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
                    rw [this, hdual t' p q, hdual t' i q, if_neg (Ne.symm hqi), mul_zero, sub_zero]
              · simp only [Function.update_of_ne htt]
                exact hdual t' p q
            · simp only [List.length_append, List.length_singleton]
              nlinarith
        obtain ⟨hother2, hupd2, hdual2, hsc2_le⟩ := hs2_inv act hact_nodup_t (fun _ h => h)
        -- Helper: globalVec doesn't depend on assign at edges ≥ f.
        have hgv_cong : ∀ (α₁ α₂ : LocalAssign net F) (f : Fin E),
            (∀ f' : Fin E, f'.val ≤ f.val → α₁ f' = α₂ f') →
            globalVec net α₁ f = globalVec net α₂ f := by
          intro α₁ α₂ f
          have hrec : ∀ (q : ℕ) (hq : q < E),
              (∀ f' : Fin E, f'.val ≤ q → α₁ f' = α₂ f') →
              globalVec net α₁ ⟨q, hq⟩ = globalVec net α₂ ⟨q, hq⟩ := by
            intro q
            induction q using Nat.strong_induction_on with
            | _ q ih =>
              intro hq hα
              funext j
              rw [globalVec_eq, globalVec_eq]
              have heq_q := hα ⟨q, hq⟩ le_rfl
              rw [heq_q]
              dsimp only
              refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun e' _ => ?_)
              have hlt' : e'.val.val < q := net.edgeOrder e'.val ⟨q, hq⟩ e'.property
              rw [ih e'.val.val hlt' e'.val.isLt (fun f' hf' => hα f' (le_trans hf' hlt'.le))]
          exact hrec f.val f.isLt
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro f hf
          by_cases hfm : f.val < m
          · have hfne : f ≠ e := fun he => (Nat.ne_of_lt hfm) (congrArg Fin.val he)
            dsimp only [stepFn, jaggiStepFn]
            rw [Function.update_of_ne hfne, hout f hfm]
            exact hgv_cong st.assign (Function.update st.assign e s1.2.1) f
              (fun f' hf' => (Function.update_of_ne (fun he : f' = e => by
                have hv := congrArg Fin.val he; dsimp only [e] at hv; omega) _ _).symm)
          · have hfe : f = e := Fin.ext (by simp [e]; omega)
            subst hfe
            dsimp only [stepFn, jaggiStepFn]
            rw [Function.update_self]
            funext j
            rw [hv_eq j, globalVec_eq]
            dsimp only [e]
            simp only [Function.update_self]
            refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun e' _ => ?_)
            have hlt' : e'.val.val < m := net.edgeOrder e'.val e e'.property
            rw [hout e'.val hlt',
              hgv_cong st.assign (Function.update st.assign e s1.2.1) e'.val
                (fun f' hf' => (Function.update_of_ne (fun he => by
                  have := congrArg Fin.val he; simp [e] at this; omega) _ _).symm)]
        · intro t i
          by_cases he_in : e ∈ net.path t i
          · obtain ⟨pred, hfp⟩ := Option.isSome_iff_exists.mp ((findPred_isSome_iff _ _).mpr he_in)
            have hmem : (t, i, pred) ∈ act := (hact_mem_iff t i pred).mpr hfp
            have hupd_ti := hupd2 t i pred hmem
            have hlast : ((net.path t i).filter (fun f => f.val < m + 1)).getLast? = some e := by
              have hpw := path_pairwise_lt net t i
              have hmem_f : e ∈ (net.path t i).filter (fun f => f.val < m + 1) :=
                List.mem_filter.mpr ⟨he_in, by simp [e]⟩
              have hle_all : ∀ x ∈ (net.path t i).filter (fun f => f.val < m + 1), x ≤ e := by
                intro x hx
                have := (List.mem_filter.mp hx).2
                simp only [decide_eq_true_eq] at this
                exact Fin.le_def.mpr (by simp [e]; omega)
              have hne_nil : (net.path t i).filter (fun f => f.val < m + 1) ≠ [] :=
                List.ne_nil_of_mem hmem_f
              have hgl_mem : ((net.path t i).filter (fun f => f.val < m + 1)).getLast hne_nil ∈
                  (net.path t i).filter (fun f => f.val < m + 1) := List.getLast_mem hne_nil
              have hpw_f : ((net.path t i).filter (fun f => f.val < m + 1)).Pairwise (· < ·) :=
                hpw.filter _
              rw [List.getLast?_eq_some_getLast hne_nil]
              congr 1
              apply le_antisymm (hle_all _ hgl_mem)
              by_contra hlt'
              push Not at hlt'
              have hnot_last : ∀ {l : List (Fin E)} (hl : l ≠ []) {x : Fin E},
                  l.Pairwise (· < ·) → x ∈ l → l.getLast hl < x → False := by
                intro l hl x hp hx hlt
                induction l with
                | nil => contradiction
                | cons a rest ihr =>
                  cases rest with
                  | nil => simp at hx; subst hx; simp at hlt
                  | cons b rest' =>
                    simp only [List.getLast_cons (List.cons_ne_nil b rest')] at hlt
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · have hax := List.rel_of_pairwise_cons hp (List.getLast_mem (List.cons_ne_nil b rest'))
                      exact not_lt.mpr (le_of_lt hax) hlt
                    · exact ihr (List.cons_ne_nil b rest') (List.pairwise_cons.mp hp).2 hx' hlt
              exact hnot_last hne_nil hpw_f hmem_f hlt'
            dsimp only [stepFn, jaggiStepFn]
            rw [hlast]
            dsimp only [e]
            rw [Function.update_self]
            exact (congrFun hupd_ti i).trans (Function.update_self i s1.1 (st.B t))
          · have hfilt_eq : (net.path t i).filter (fun f => f.val < m + 1) =
                (net.path t i).filter (fun f => f.val < m) := by
              refine List.filter_congr fun f hf => ?_
              have hne : f ≠ e := fun he => he_in (he ▸ hf)
              have hne_val : f.val ≠ m := fun hv => hne (Fin.ext hv)
              simp only [decide_eq_decide]
              omega
            by_cases ht_act : t ∈ act.map Prod.fst
            · obtain ⟨⟨t', i', pred'⟩, hmem', rfl⟩ := List.mem_map.mp ht_act
              have hii : i ≠ i' := fun he => by
                subst he; exact he_in (hpred_valid e t' i pred' ((hact_mem_iff t' i pred').mp hmem')).1
              have hupd_ti := hupd2 t' i' pred' hmem'
              dsimp only [stepFn, jaggiStepFn]
              rw [hfilt_eq]
              change (act.foldl s2Fn (st.B, st.A, 0)).1 t' i = _
              rw [hupd_ti, Function.update_of_ne hii, hB t' i]
              cases hgl : ((net.path t' i).filter (fun f => f.val < m)).getLast? with
              | none => rfl
              | some f =>
                have hf_ne : f ≠ e := fun he => he_in (he ▸ (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
                exact (Function.update_of_ne hf_ne _ _).symm
            · dsimp only [stepFn, jaggiStepFn]
              rw [hfilt_eq]
              change (act.foldl s2Fn (st.B, st.A, 0)).1 t i = _
              rw [(hother2 t ht_act).1, hB t i]
              cases hgl : ((net.path t i).filter (fun f => f.val < m)).getLast? with
              | none => rfl
              | some f =>
                have hf_ne : f ≠ e := fun he => he_in (he ▸ (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
                exact (Function.update_of_ne hf_ne _ _).symm
        · intro t i j
          dsimp only [stepFn, jaggiStepFn]
          exact hdual2 t i j
        · -- Step bound: st.steps + 2*T*k + sc1 + sc2 ≤ 14 * (m + 1) * T * k * (k + T)
          dsimp only [stepFn, jaggiStepFn]
          have hsc1' : s1.2.2.2 ≤ T * (12 * T * k) := le_trans hsc1_le (Nat.mul_le_mul_right _ hact_len)
          have hsc2' : (act.foldl s2Fn (st.B, st.A, 0)).2.2 ≤ T * (9 * k * k) :=
            le_trans hsc2_le (Nat.mul_le_mul_right _ hact_len)
          have hadd_le : 2 * T * k + T * (12 * T * k) + T * (9 * k * k) ≤ 14 * T * k * (k + T) := by
            by_cases hTk : T = 0 ∨ k = 0
            · rcases hTk with rfl | rfl <;> simp
            · push Not at hTk
              have hT1 : 1 ≤ T := by omega
              have hk1 : 1 ≤ k := by omega
              nlinarith
          have hstep_goal : st.steps + 2 * T * k + s1.2.2.2 + (act.foldl s2Fn (st.B, st.A, 0)).2.2 ≤
              14 * (m + 1) * T * k * (k + T) :=
            calc st.steps + 2 * T * k + s1.2.2.2 + (act.foldl s2Fn (st.B, st.A, 0)).2.2
                ≤ 14 * m * T * k * (k + T) + 14 * T * k * (k + T) := by omega
              _ = 14 * (m + 1) * T * k * (k + T) := by ring
          exact hstep_goal
    obtain ⟨hout, hB, hAB, hsteps⟩ := hinv_step E le_rfl
    have htakeE : (List.finRange E).take E = List.finRange E := List.take_of_length_le (by simp)
    rw [htakeE] at hout hB hAB hsteps
    refine ⟨?_, hsteps⟩
    intro t
    let st := (List.finRange E).foldl stepFn (initJaggi net)
    have hmat : transferMat net st.assign t = Matrix.of (st.B t) := by
      ext i j
      simp only [transferMat, Matrix.of_apply]
      rw [hB t i]
      have hfilt_all : (net.path t i).filter (fun f => f.val < E) = net.path t i :=
        List.filter_eq_self.mpr fun f _ => by simp [f.isLt]
      rw [hfilt_all]
      cases (net.path t i).getLast? with
      | none => rfl
      | some f => exact (congrFun (hout f f.isLt) j).symm
    have hmul : Matrix.of (st.A t) * (Matrix.of (st.B t)).transpose = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
      exact hAB t i j
    have hdet1 : (Matrix.of (st.A t)).det * (Matrix.of (st.B t)).det = 1 := by
      have := congrArg Matrix.det hmul
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    show (transferMat net st.assign t).det ≠ 0
    rw [hmat]
    intro hd0; rw [hd0, mul_zero] at hdet1; exact zero_ne_one hdet1

end Audit.A8373
