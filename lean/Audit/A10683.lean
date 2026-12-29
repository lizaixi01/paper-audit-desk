import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10683

open MeasureTheory Finset
open scoped BigOperators

noncomputable def below58 {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => z j < z i)).card

noncomputable def good58 {n : ℕ} (z : Fin n → ℝ) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (below58 z i : ℝ) < r)

-- Left empirical quantile. r is the required number of observations
-- (real level multiplied by sample size). If unattainable, Q is +∞.
def inQuant58 {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) (r x : ℝ) : Prop :=
  ∀ q : ℝ, r ≤ ((S.filter (fun j => z j ≤ q)).card : ℝ) → x ≤ q

def event58 {Ω : Type} {n : ℕ} (Z : Ω → Fin n → ℝ) (r : ℝ) (i : Fin n) : Set Ω :=
  {w | (below58 (Z w) i : ℝ) < r}

def exchange58 {I X : Type} [MeasurableSpace X] (P : Measure (I → X)) : Prop :=
  ∀ e : Equiv.Perm I, MeasurePreserving (fun w => w ∘ e) P P

def perm58 {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (Z : Ω → Fin n → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Fin n), ∃ φ : Ω → Ω, MeasurePreserving φ P P ∧
    ∀ w i, Z (φ w) i = Z w (e i)


abbrev Data58 (X : Type) (t n : ℕ) := (Fin t ⊕ Fin n) → X × ℝ
abbrev Fit58 (X : Type) (t : ℕ) := (Fin t → X × ℝ) × X → ℝ

def pair58 {X : Type} {t n : ℕ} (w : Data58 X t n) (i : Fin n) : (Fin t → X × ℝ) × X :=
  ((fun j => w (.inl j)), (w (.inr i)).1)

noncomputable def score58 {X : Type} {t n : ℕ} (L H : Fit58 X t) (w : Data58 X t n) (i : Fin n) : ℝ :=
  max (L (pair58 w i) - (w (.inr i)).2) ((w (.inr i)).2 - H (pair58 w i))

def interval58 {X : Type} {t n : ℕ} (L H : Fit58 X t) (w : Data58 X t n) (i : Fin n) (a : ℝ) : Set ℝ :=
  {y | ∀ q : ℝ, (n:ℝ) * (1 - a) ≤
      (((Finset.univ.erase i).filter (fun j => score58 L H w j ≤ q)).card : ℝ) →
      L (pair58 w i) - q ≤ y ∧ y ≤ H (pair58 w i) + q}


theorem permScore58 {X : Type} [MeasurableSpace X] {t n : ℕ}
    (L H : Fit58 X t) (P : Measure (Data58 X t n)) (hp : exchange58 P) :
    perm58 P (score58 L H) := by
  intro e
  refine ⟨_, hp (Equiv.sumCongr (Equiv.refl (Fin t)) e), ?_⟩
  intro w i
  rfl

theorem measScore58 {X : Type} [MeasurableSpace X] {t n : ℕ}
    (L H : Fit58 X t) (hl : Measurable L) (hh : Measurable H) (i : Fin n) :
    Measurable (fun w : Data58 X t n => score58 L H w i) := by
  have ht : Measurable (fun w : Data58 X t n => fun j : Fin t => w (.inl j)) := by
    apply Measurable.of_eval
    intro j
    exact measurable_pi_apply (Sum.inl j : Fin t ⊕ Fin n)
  have hi : Measurable (fun w : Data58 X t n => w (.inr i)) :=
    measurable_pi_apply (Sum.inr i : Fin t ⊕ Fin n)
  have hp : Measurable (fun w : Data58 X t n => pair58 w i) :=
    ht.prodMk hi.fst
  exact ((hl.comp hp).sub hi.snd).max (hi.snd.sub (hh.comp hp))

theorem intervalScore58 {X : Type} {t n : ℕ} (L H : Fit58 X t)
    (w : Data58 X t n) (i : Fin n) (a : ℝ) :
    (w (.inr i)).2 ∈ interval58 L H w i a ↔
      inQuant58 (score58 L H w) (Finset.univ.erase i)
        ((n : ℝ) * (1 - a)) (score58 L H w i) := by
  simp only [interval58, Set.mem_ofPred_eq, inQuant58, score58, max_le_iff,
    sub_le_iff_le_add, add_comm]


theorem lower58 {n : ℕ} (z : Fin n → ℝ) (r : ℝ) (h : r ≤ n) :
    r ≤ ((good58 z r).card : ℝ) := by
  let bad := Finset.univ.filter (fun i => i ∉ good58 z r)
  by_cases hb : bad.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image bad z hb
    have hri : r ≤ (below58 z i : ℝ) := by
      apply le_of_not_gt
      intro hit
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩)
    have hcard : below58 z i ≤ (good58 z r).card := by
      unfold below58
      apply Finset.card_le_card
      intro j hj
      by_contra hj'
      have hji := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
      exact (not_lt_of_ge hji) (Finset.mem_filter.mp hj).2
    exact hri.trans (Nat.cast_le.mpr hcard)
  · have hall : good58 z r = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      exact hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simpa [hall] using h

theorem upper58 {n : ℕ} (z : Fin n → ℝ) (r : ℝ) (h : 0 ≤ r)
    (hi : Function.Injective z) : ((good58 z r).card : ℝ) ≤ r + 1 := by
  by_cases hg : (good58 z r).Nonempty
  · obtain ⟨i, hi', hmax⟩ := Finset.exists_max_image (good58 z r) z hg
    have hlt : (below58 z i : ℝ) < r := (Finset.mem_filter.mp hi').2
    have hcard : (good58 z r).card ≤ below58 z i + 1 := by
      let s := Finset.univ.filter (fun j => z j < z i)
      have hsub : good58 z r ⊆ insert i s := by
        intro j hj
        apply Finset.mem_insert.mpr
        rcases (hmax j hj).eq_or_lt with hji | hji
        · exact Or.inl (hi hji)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le i s)
    have hcast : ((good58 z r).card : ℝ) ≤ ((below58 z i + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    rw [Nat.cast_add, Nat.cast_one] at hcast
    exact hcast.trans (add_le_add hlt.le le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hg, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg h zero_le_one


theorem quant58 {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (r : ℝ)
    (hr : 0 < r) (hs : ∀ j, j ≠ i → j ∈ S) :
    inQuant58 z S r (z i) ↔ (below58 z i : ℝ) < r := by
  let T := Finset.univ.filter (fun j => z j < z i)
  change inQuant58 z S r (z i) ↔ (T.card : ℝ) < r
  constructor
  · intro h
    by_contra! hcard
    have hpos : 0 < T.card := Nat.cast_pos.mp (hr.trans_le hcard)
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image T z (Finset.card_pos.mp hpos)
    have hsub : T ⊆ S.filter (fun j => z j ≤ z k) := by
      intro j hj
      have hjlt : z j < z i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨hs j (fun e => hjlt.ne (congrArg z e)), hmax j hj⟩
    have hklt : z k < z i := (Finset.mem_filter.mp hk).2
    exact hklt.not_ge (h (z k) (hcard.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))))
  · intro h q hq
    by_contra! hlt
    have hsub : S.filter (fun j => z j ≤ q) ⊆ T := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((Finset.mem_filter.mp hj).2).trans_lt hlt⟩
    exact h.not_ge (hq.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))


private theorem below58_sum {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    (below58 z i : ℝ) = ∑ k : Fin n, if z k < z i then (1 : ℝ) else 0 := by
  simp only [below58, Finset.sum_boole]

theorem measurableEvent58 {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (Z : Ω → Fin n → ℝ) (hz : ∀ i, Measurable (fun w => Z w i)) (r : ℝ) (i : Fin n) :
    MeasurableSet (event58 Z r i) := by
  unfold event58
  simp_rw [below58_sum]
  exact measurableSet_lt (Finset.measurable_fun_sum _ fun k _ =>
    Measurable.ite (measurableSet_lt (hz k) (hz i)) measurable_const measurable_const)
    measurable_const

theorem equalProb58 {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Z : Ω → Fin n → ℝ) (hz : ∀ i, Measurable (fun w => Z w i))
    (hp : perm58 P Z) (r : ℝ) (i j : Fin n) :
    P.real (event58 Z r i) = P.real (event58 Z r j) := by
  obtain ⟨φ, hφ, hZ⟩ := hp (Equiv.swap i j)
  have he : φ ⁻¹' (event58 Z r i) = event58 Z r j := by
    ext w
    change (below58 (Z (φ w)) i : ℝ) < r ↔ (below58 (Z w) j : ℝ) < r
    rw [below58_sum, below58_sum]
    simp_rw [hZ, Equiv.swap_apply_left]
    rw [Equiv.sum_comp (Equiv.swap i j) (fun k => if Z w k < Z w j then (1 : ℝ) else 0)]
  rw [← he, hφ.measureReal_preimage (measurableEvent58 Z hz r i).nullMeasurableSet]



theorem level58 {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Fin n → ℝ)
    (hz : ∀ i, Measurable (fun w => Z w i)) (hp : perm58 P Z)
    (b : ℝ) (hb : 0 < b) (hb1 : b < 1) (i : Fin n) :
    b ≤ P.real (event58 Z (n*b) i) ∧
    ((∀ᵐ w ∂P, Function.Injective (Z w)) →
      P.real (event58 Z (n*b) i) ≤ b + 1/(n:ℝ)) := by
  classical
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  let r := (n:ℝ)*b
  let v := fun j => (event58 Z r j).indicator (1 : Ω → ℝ)
  have hi : ∀ j ∈ Finset.univ, Integrable (v j) P :=
    fun j _ => (integrable_const (1:ℝ)).indicator (measurableEvent58 Z hz r j)
  let cnt := fun w => ∑ j, v j w
  have hcnt : Integrable cnt P := integrable_finsetSum _ hi
  have count (w : Ω) : cnt w = ((good58 (Z w) r).card : ℝ) := by
    calc
      _ = ∑ j : Fin n, if (below58 (Z w) j : ℝ) < r then (1:ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases he : (below58 (Z w) j : ℝ) < r <;> simp [v, event58, he]
      _ = _ := by simp only [Finset.sum_boole, good58]
  have e : (∫ w, cnt w ∂P) = (n:ℝ) * P.real (event58 Z r i) := by
    unfold cnt
    rw [integral_finsetSum _ hi]
    calc
      _ = ∑ _j : Fin n, P.real (event58 Z r i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (integral_indicator_one (μ := P) (measurableEvent58 Z hz r j)).trans
          (equalProb58 P Z hz hp r j i)
      _ = _ := by simp
  constructor
  · have a : r ≤ (n:ℝ) := mul_le_of_le_one_right hn.le hb1.le
    have h : (∫ _w, r ∂P) ≤ ∫ w, cnt w ∂P :=
      integral_mono (integrable_const r) hcnt (fun w => (lower58 (Z w) r a).trans_eq (count w).symm)
    rw [e] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    exact le_of_mul_le_mul_left h hn
  · intro ht
    have h : (∫ w, cnt w ∂P) ≤ ∫ _w, r+1 ∂P :=
      integral_mono_ae hcnt (integrable_const (r+1)) (ht.mono fun w hw =>
        (count w).trans_le (upper58 (Z w) r (mul_pos hn hb).le hw))
    rw [e] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add, mul_one_div_cancel hn.ne']
    exact h

theorem bound58 {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Fin n → ℝ)
    (hz : ∀ i, Measurable (fun w => Z w i)) (hp : perm58 P Z)
    (b : ℝ) (hb : 0 < b) (hb1 : b < 1) (i : Fin n) (S : Finset (Fin n))
    (hs : ∀ j, j ≠ i → j ∈ S) :
    let E := {w | inQuant58 (Z w) S (n*b) (Z w i)}
    b ≤ P.real E ∧ ((∀ᵐ w ∂P, Function.Injective (Z w)) → P.real E ≤ b + 1/(n:ℝ)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have eq : {w | inQuant58 (Z w) S (n*b) (Z w i)} = event58 Z (n*b) i := by
    ext w
    exact quant58 (Z w) S i _ (mul_pos hn hb) hs
  dsimp only
  rw [eq]
  exact level58 P Z hz hp b hb hb1 i


-- Theorem 1. Proper training coordinates are fixed by all held-out
-- permutations. n is calibration size plus one, i is the test coordinate.
-- [REPAIR] IMPLICIT_GUARD Require 2 ≤ n. The n-1 calibration observations
-- must be nonempty to define the empirical CDF and the factor 1+1/(n-1).
-- [REPAIR] SAFE_GENERALIZATION Any measurable feature space and measurable
-- training-only predictors are allowed, including quantile regressors.
-- [REPAIR] IMPLICIT_GUARD Use measurable fitting maps so the probabilities
-- exist. Condition on any independent split and fit seed by fixing them.
-- [REPAIR] SAFE_GENERALIZATION The inflated empirical level can exceed 1.
-- Use inf of the empty set = +∞, i.e. the full line when no finite
-- calibration threshold suffices. At level 1 the maximum is used.
def claim_1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (t n : ℕ) (P : Measure (Data58 X t n))
    [IsProbabilityMeasure P] (L H : Fit58 X t) (i : Fin n) (a : ℝ),
    2 ≤ n → 0 < a → a < 1 → exchange58 P → Measurable L → Measurable H →
    let E := {w : Data58 X t n | (w (.inr i)).2 ∈ interval58 L H w i a}
    1-a ≤ P.real E ∧
      ((∀ᵐ w ∂P, Function.Injective (score58 L H w)) → P.real E ≤ 1-a+1/(n:ℝ))

-- Lemma 1. Quantile of all n observations at level b.
-- A distinguished i in Fin n requires n positive, as needed for the CDF
-- and 1/n. By exchangeability any fixed i can be called the last one.
def claim_2 : Prop :=
  ∀ (n : ℕ) (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] (i : Fin n) (b : ℝ),
    0 < b → b < 1 → exchange58 P →
    let E := {z : Fin n → ℝ | inQuant58 z Finset.univ (n*b) (z i)}
    b ≤ P.real E ∧ ((∀ᵐ z ∂P, Function.Injective z) → P.real E ≤ b+1/(n:ℝ))

-- Lemma 2. There are m calibration scores, the held-out score is i.
-- [REPAIR] IMPLICIT_GUARD Require m > 0 for the empirical CDF and 1/m.
-- By exchangeability any chosen i can be relabelled as the last one.
-- [REPAIR] SAFE_GENERALIZATION The +∞ extension above applies when (1+1/m)b>1.
-- The upper bound below uses the printed 1/m, even though the proof
-- gives the smaller 1/(m+1).
def claim_3 : Prop :=
  ∀ (m : ℕ) (P : Measure (Fin (m+1) → ℝ)) [IsProbabilityMeasure P]
    (i : Fin (m+1)) (b : ℝ), 0 < m → 0 < b → b < 1 → exchange58 P →
    let E := {z : Fin (m+1) → ℝ | inQuant58 z (Finset.univ.erase i)
      (((m+1:ℕ):ℝ)*b) (z i)}
    b ≤ P.real E ∧ ((∀ᵐ z ∂P, Function.Injective z) → P.real E ≤ b+1/(m:ℝ))

theorem prove_claim_1 : claim_1 := by
  intro X inst t n P ip L H i a _ ha ha1 hp hl hh
  have e : {w : Data58 X t n | (w (.inr i)).2 ∈ interval58 L H w i a} =
      {w : Data58 X t n | inQuant58 (score58 L H w) (Finset.univ.erase i)
        ((n:ℝ)*(1-a)) (score58 L H w i)} := by
    ext w
    exact intervalScore58 L H w i a
  dsimp only
  rw [e]
  exact bound58 P (score58 L H) (measScore58 L H hl hh) (permScore58 L H P hp)
    (1-a) (sub_pos.mpr ha1) (sub_lt_self _ ha) i _ fun j h =>
      Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩

theorem identity58 {n : ℕ} (P : Measure (Fin n → ℝ)) (hp : exchange58 P) :
    perm58 P (fun w => w) := fun e => ⟨_, hp e, fun _ _ => rfl⟩

theorem prove_claim_2 : claim_2 := by
  intro n P ip i b hb hb1 hp
  exact bound58 P (fun w => w) (fun j => measurable_pi_apply j) (identity58 P hp)
    b hb hb1 i Finset.univ (fun j _ => Finset.mem_univ j)

theorem prove_claim_3 : claim_3 := by
  intro m P ip i b hm hb hb1 hp
  have h := bound58 P (fun w => w) (fun j => measurable_pi_apply j) (identity58 P hp)
    b hb hb1 i (Finset.univ.erase i) (fun j h =>
      Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)
  refine ⟨h.1, fun inj => (h.2 inj).trans (add_le_add le_rfl ?_)⟩
  exact one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)

end Audit.A10683
