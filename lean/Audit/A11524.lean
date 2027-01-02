import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11524

open Finset Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Mask (n : ℕ) := Fin n → Finset (Fin n)

def rowMass (n : ℕ) (p : ℝ) (s : Finset (Fin n)) : ℝ :=
  p ^ s.card * (1 - p) ^ (n - s.card)

def bernoulliProb {n : ℕ} (p : ℝ) (S : Mask n) : ℝ :=
  ∏ a : Fin n, rowMass n p (S a)

def bernoulliExpect {n : ℕ} (p : ℝ) (F : Mask n → ℝ) : ℝ :=
  ∑ S : Mask n, bernoulliProb p S * F S

noncomputable def maxEntry {n : ℕ} (E : Mat n) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩)
    (fun ab : Fin n × Fin n => |E ab.1 ab.2|)

noncomputable def rowMax {n : ℕ} (E : Mat n) (S : Mask n) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun a : Fin n => ∑ b ∈ S a, (E a b) ^ 2)

-- [REPAIR] IMPLICIT_GUARD: `0 < n` excludes the degenerate empty `0 × 0` matrix where `max_a` and `‖E‖_∞` are undefined; `0 < m ∧ m ≤ n * n` enforces eq. (4.1) (`L1420`) `p = m / n^2 ∈ (0, 1]` for the i.i.d. Bernoulli sampling model.
def claim_1 : Prop :=
  ∀ (n m q : ℕ) (hn : 0 < n) (E : Mat n),
    0 < m → m ≤ n * n →
    let p : ℝ := (m : ℝ) / ((n : ℝ) * (n : ℝ))
    1 ≤ q → (q : ℝ) ≤ (n : ℝ) * p → 2 * Real.log (n : ℝ) ≤ (n : ℝ) * p →
    bernoulliExpect p (fun S => (rowMax E S hn) ^ q) ≤
      2 * (2 * (n : ℝ) * p * (maxEntry E hn) ^ 2) ^ q

private lemma rowMass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset (Fin n)) : 0 ≤ rowMass n p s := by
  unfold rowMass
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma bernoulliProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Mask n) : 0 ≤ bernoulliProb p S :=
  Finset.prod_nonneg fun a _ => rowMass_nonneg hp0 hp1 (S a)

private lemma sum_rowMass_eq_one (n : ℕ) (p : ℝ) :
    ∑ s : Finset (Fin n), rowMass n p s = 1 := by
  have hprod : (∏ _b ∈ (Finset.univ : Finset (Fin n)), (p + (1 - p))) = 1 := by
    simp
  rw [Finset.prod_add] at hprod
  rw [← hprod]
  have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext s; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold rowMass
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

private lemma sum_rowMass_card_eq (n k : ℕ) (p : ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k),
      rowMass n p s = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  have hfilt :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hcongr :
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), rowMass n p s =
        ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          p ^ k * (1 - p) ^ (n - k) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hc : s.card = k := (Finset.mem_powersetCard.mp hs).2
    simp [rowMass, hc]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private lemma sum_rowMass_card_lt_le (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card < k), rowMass n p s ≤
      1 - (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  let Slt := (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card < k)
  let Seq := (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k)
  have hdisj : Disjoint Slt Seq := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Slt, Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hsum_le : (∑ s ∈ Slt, rowMass n p s) + (∑ s ∈ Seq, rowMass n p s) ≤ 1 := by
    rw [← Finset.sum_union hdisj, ← sum_rowMass_eq_one n p]
    exact Finset.sum_le_univ_sum_of_nonneg fun s => rowMass_nonneg hp0 hp1 s
  have heq : ∑ s ∈ Seq, rowMass n p s = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
    sum_rowMass_card_eq n k p
  linarith

private lemma sum_bernoulliProb_eq_one (n : ℕ) (p : ℝ) :
    ∑ S : Mask n, bernoulliProb p S = 1 := by
  unfold bernoulliProb
  rw [← Fintype.prod_sum]
  simp [sum_rowMass_eq_one]

private lemma sum_bernoulliProb_all_lt (n k : ℕ) (p : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Mask n)).filter (fun S => ∀ a, (S a).card < k),
      bernoulliProb p S =
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card < k),
        rowMass n p s) ^ n := by
  have h1 :
      ∑ S ∈ (Finset.univ : Finset (Mask n)).filter (fun S => ∀ a, (S a).card < k),
        bernoulliProb p S =
      ∑ S : Mask n, ∏ a : Fin n, (if (S a).card < k then rowMass n p (S a) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : ∀ a : Fin n, (S a).card < k
    · simp [hS, bernoulliProb]
    · simp only [hS, ↓reduceIte]
      push Not at hS
      obtain ⟨a0, ha0⟩ := hS
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ a0) (by simp [not_lt.mpr ha0])
  rw [h1]
  have hpf := (Fintype.prod_sum
    (fun (_ : Fin n) (s : Finset (Fin n)) => if s.card < k then rowMass n p s else 0)).symm
  change (∑ S : Fin n → Finset (Fin n),
      ∏ a : Fin n, (if (S a).card < k then rowMass n p (S a) else 0)) = _
  rw [hpf, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_filter]

private lemma ones_maxEntry {n : ℕ} (hn : 0 < n) :
    maxEntry (Matrix.of fun (_ _ : Fin n) => (1 : ℝ)) hn = 1 := by
  unfold maxEntry
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun _ _ => by simp
  · simp

private lemma ones_rowMax_ge {n : ℕ} (hn : 0 < n) (S : Mask n) (a : Fin n) :
    ((S a).card : ℝ) ≤ rowMax (Matrix.of fun (_ _ : Fin n) => (1 : ℝ)) S hn := by
  unfold rowMax
  have h := Finset.le_sup'
    (f := fun a : Fin n => ∑ b ∈ S a, ((Matrix.of fun (_ _ : Fin n) => (1 : ℝ)) a b) ^ 2)
    (Finset.mem_univ a)
  have hsum : ∑ b ∈ S a, ((Matrix.of fun (_ _ : Fin n) => (1 : ℝ)) a b) ^ 2 = ((S a).card : ℝ) := by
    simp
  rwa [hsum] at h

private lemma ones_rowMax_nonneg {n : ℕ} (hn : 0 < n) (S : Mask n) :
    0 ≤ rowMax (Matrix.of fun (_ _ : Fin n) => (1 : ℝ)) S hn :=
  le_trans (Nat.cast_nonneg _) (ones_rowMax_ge hn S ⟨0, hn⟩)

private lemma expect_ones_ge {n k q : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let pk := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
    (k : ℝ) ^ q * (1 - (1 - pk) ^ n) ≤
      bernoulliExpect p (fun S => (rowMax (Matrix.of fun (_ _ : Fin n) => (1 : ℝ)) S hn) ^ q) := by
  intro pk
  let E : Mat n := Matrix.of fun _ _ => (1 : ℝ)
  let bad := (Finset.univ : Finset (Mask n)).filter (fun S => ∀ a, (S a).card < k)
  let good := (Finset.univ : Finset (Mask n)).filter (fun S => ∃ a, k ≤ (S a).card)
  have hgood_ge :
      (k : ℝ) ^ q * (∑ S ∈ good, bernoulliProb p S) ≤
        bernoulliExpect p (fun S => (rowMax E S hn) ^ q) := by
    rw [Finset.mul_sum]
    unfold bernoulliExpect
    calc
      ∑ S ∈ good, (k : ℝ) ^ q * bernoulliProb p S
          ≤ ∑ S ∈ good, bernoulliProb p S * (rowMax E S hn) ^ q := by
            refine Finset.sum_le_sum fun S hS => ?_
            simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hS
            obtain ⟨a, ha⟩ := hS
            have hrm : (k : ℝ) ≤ rowMax E S hn :=
              le_trans (by exact_mod_cast ha) (ones_rowMax_ge hn S a)
            have hpow : (k : ℝ) ^ q ≤ (rowMax E S hn) ^ q :=
              pow_le_pow_left₀ (Nat.cast_nonneg k) hrm q
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hpow (bernoulliProb_nonneg hp0 hp1 S)
      _ ≤ ∑ S : Mask n, bernoulliProb p S * (rowMax E S hn) ^ q := by
            refine Finset.sum_le_univ_sum_of_nonneg fun S => ?_
            exact mul_nonneg (bernoulliProb_nonneg hp0 hp1 S)
              (pow_nonneg (ones_rowMax_nonneg hn S) q)
  have hpart : (∑ S ∈ bad, bernoulliProb p S) + (∑ S ∈ good, bernoulliProb p S) = 1 := by
    have hdisj : Disjoint bad good := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [bad, good, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨a, ha⟩ := h2
      exact (not_le_of_gt (h1 a)) ha
    have hunion : bad ∪ good = Finset.univ := by
      ext S
      simp only [bad, good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases h : ∀ a : Fin n, (S a).card < k
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    rw [← Finset.sum_union hdisj, hunion, sum_bernoulliProb_eq_one]
  have hbad_le : ∑ S ∈ bad, bernoulliProb p S ≤ (1 - pk) ^ n := by
    rw [sum_bernoulliProb_all_lt]
    have hnn : 0 ≤ ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card < k),
        rowMass n p s := Finset.sum_nonneg fun s _ => rowMass_nonneg hp0 hp1 s
    exact pow_le_pow_left₀ hnn (sum_rowMass_card_lt_le n k hp0 hp1) n
  have hprob_ge : 1 - (1 - pk) ^ n ≤ ∑ S ∈ good, bernoulliProb p S := by linarith
  exact (mul_le_mul_of_nonneg_left hprob_ge (pow_nonneg (Nat.cast_nonneg k) q)).trans hgood_ge

private lemma one_sub_pow_le_inv (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
  have hpos : 0 < 1 + (n : ℝ) * x := by positivity
  rw [le_div_iff₀ hpos]
  have hbern : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n
  have h1 : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ (1 - x) ^ n * (1 + x) ^ n :=
    mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) n)
  have h2 : (1 - x) ^ n * (1 + x) ^ n = (1 - x ^ 2) ^ n := by
    rw [← mul_pow]; ring_nf
  have h3 : (1 - x ^ 2) ^ n ≤ (1 : ℝ) ^ n := by
    apply pow_le_pow_left₀
    · nlinarith
    · nlinarith
  linarith [h1, h2, h3, (one_pow n : (1 : ℝ) ^ n = 1)]

private lemma choose_mul_pow_ge (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (1 - (k : ℝ) ^ 2 / (n : ℝ)) / (k.factorial : ℝ) ≤ (n.choose k : ℝ) / (n : ℝ) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ hf_pos (pow_pos hn_pos k)]
  have hdesc_nat : n.choose k * k.factorial = ∏ j ∈ range k, (n - j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) = ∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) := by
    have h1 : ((n.choose k * k.factorial : ℕ) : ℝ) = ((∏ j ∈ range k, (n - j) : ℕ) : ℝ) := by
      exact_mod_cast hdesc_nat
    push_cast at h1
    rw [h1]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjn : j ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hj)) hk
    exact Nat.cast_sub hjn
  rw [hdesc]
  have hprod_ge : ((n : ℝ) - (k : ℝ)) ^ k ≤ ∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have haux : ∀ t : ℕ, t ≤ k → ((n : ℝ) - (k : ℝ)) ^ t ≤ ∏ j ∈ range t, ((n : ℝ) - (j : ℝ)) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have htk : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le ht
        exact mul_le_mul (ih (Nat.le_of_succ_le ht)) (by linarith) (by linarith)
          (Finset.prod_nonneg fun j hj => by
            have hjk : (j : ℝ) ≤ (k : ℝ) := by
              have : j ≤ k := le_trans (le_of_lt (Finset.mem_range.mp hj)) (Nat.le_of_succ_le ht)
              exact_mod_cast this
            linarith)
    exact haux k le_rfl
  have hbern : 1 - (k : ℝ) ^ 2 / (n : ℝ) ≤ (1 - (k : ℝ) / (n : ℝ)) ^ k := by
    have hkn : -2 ≤ -((k : ℝ) / (n : ℝ)) := by
      have : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
      linarith
    have hb := one_add_mul_le_pow hkn k
    have hlhs : 1 + (k : ℝ) * -((k : ℝ) / (n : ℝ)) = 1 - (k : ℝ) ^ 2 / (n : ℝ) := by ring
    have hrhs : 1 + -((k : ℝ) / (n : ℝ)) = 1 - (k : ℝ) / (n : ℝ) := by ring
    rwa [hlhs, hrhs] at hb
  have hscale : (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ) ^ k ≤ ((n : ℝ) - (k : ℝ)) ^ k := by
    have heq : (1 - (k : ℝ) / (n : ℝ)) ^ k * (n : ℝ) ^ k = ((n : ℝ) - (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    calc
      (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ) ^ k
          ≤ (1 - (k : ℝ) / (n : ℝ)) ^ k * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hbern (pow_nonneg hn_pos.le k)
      _ = ((n : ℝ) - (k : ℝ)) ^ k := heq
  exact hscale.trans hprod_ge

private lemma factorial_le_stirling (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    simp [he]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
      have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
        have hlin : (k : ℝ) / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) + 1 := by field_simp; ring
        rw [hlin]
        exact Real.add_one_le_exp _
      have h2 : ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ (Real.exp 1)⁻¹ := by
        calc
          ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1)
              ≤ (Real.exp (-(1 / ((k : ℝ) + 1)))) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) h1 (k + 1)
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-(1 / ((k : ℝ) + 1)))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-1) := by
                congr 1; push_cast; field_simp
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hinv := inv_anti₀ (pow_pos (by positivity) (k + 1)) h2
      rw [inv_inv, ← inv_pow, inv_div] at hinv
      exact hinv
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      ((k : ℝ) + 1) * (k.factorial : ℝ)
          ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
            mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ (k + 1) * Real.exp 1 := by
            rw [pow_succ]; field_simp
      _ ≤ ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ (k + 1) *
            (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
            rw [mul_assoc _ (((k : ℝ) / Real.exp 1) ^ (k + 1)), ← mul_pow]
            have hsimp : (k : ℝ) / Real.exp 1 * (((k : ℝ) + 1) / (k : ℝ)) =
                ((k : ℝ) + 1) / Real.exp 1 := by field_simp
            rw [hsimp]; ring

private lemma one_sub_pow_ge_exp_inv (n : ℕ) {p : ℝ} (hp1 : p < 1) :
    (Real.exp ((n : ℝ) * p / (1 - p)))⁻¹ ≤ (1 - p) ^ n := by
  have h1p : 0 < 1 - p := by linarith
  have hstep : (1 - p)⁻¹ ≤ Real.exp (p / (1 - p)) := by
    have heq : (1 - p)⁻¹ = p / (1 - p) + 1 := by field_simp; ring
    rw [heq]
    exact Real.add_one_le_exp (p / (1 - p))
  have hpow : ((1 - p)⁻¹) ^ n ≤ Real.exp ((n : ℝ) * p / (1 - p)) := by
    calc
      ((1 - p)⁻¹) ^ n ≤ (Real.exp (p / (1 - p))) ^ n :=
        pow_le_pow_left₀ (inv_nonneg.mpr h1p.le) hstep n
      _ = Real.exp ((n : ℝ) * (p / (1 - p))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp ((n : ℝ) * p / (1 - p)) := by ring_nf
  have hinv := inv_anti₀ (pow_pos (inv_pos.mpr h1p) n) hpow
  simpa [inv_pow] using hinv

private lemma alg_cancel (k : ℕ) (a b e r : ℝ) (hb : b ≠ 0) (he : e ≠ 0) :
    (99 / 100 : ℝ) / (e * b * (b / e) ^ k) * a ^ k * r =
      (99 / 100 : ℝ) * ((a / b) ^ k) * (e ^ k * e⁻¹ * r) / b := by
  rw [div_pow, div_pow]
  field_simp

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ 70 := ⟨2 ^ 70, rfl⟩
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = 98 := ⟨98, rfl⟩
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = 200 := ⟨200, rfl⟩
  let m : ℕ := 98 * n
  have hn : 0 < n := by rw [hn_eq]; norm_num
  have hm0 : 0 < m := by dsimp [m]; rw [hn_eq]; norm_num
  have hmn : m ≤ n * n := by dsimp [m]; rw [hn_eq]; norm_num
  let E : Mat n := Matrix.of fun _ _ => (1 : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_cast : (k : ℝ) = (200 : ℝ) := by rw [hk_eq]; norm_num
  have hp_eq : (m : ℝ) / ((n : ℝ) * (n : ℝ)) = (98 : ℝ) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp [m]
    push_cast
    field_simp
  have hnp_eq : (n : ℝ) * ((m : ℝ) / ((n : ℝ) * (n : ℝ))) = 98 := by
    rw [hp_eq]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hq1 : 1 ≤ q := by rw [hq_eq]; norm_num
  have hqnp : (q : ℝ) ≤ (n : ℝ) * ((m : ℝ) / ((n : ℝ) * (n : ℝ))) := by
    rw [hnp_eq, hq_eq]; norm_num
  have hlog : 2 * Real.log (n : ℝ) ≤ (n : ℝ) * ((m : ℝ) / ((n : ℝ) * (n : ℝ))) := by
    rw [hnp_eq]
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hln : Real.log (n : ℝ) = 70 * Real.log 2 := by
      rw [hn_eq]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  have hspec := hclaim n m q hn E hm0 hmn hq1 hqnp hlog
  rw [mul_assoc (2 : ℝ), hnp_eq, ones_maxEntry hn] at hspec
  have hrhs_base : (2 : ℝ) * 98 * (1 : ℝ) ^ 2 = (196 : ℝ) := by norm_num
  rw [hrhs_base] at hspec
  -- Lower bound LHS via single-point event {max_a sum_b delta_{ab} >= k}
  let p : ℝ := (m : ℝ) / ((n : ℝ) * (n : ℝ))
  have hp0 : 0 ≤ p := by dsimp [p]; rw [hp_eq]; positivity
  have hp1_lt : p < 1 := by dsimp [p]; rw [hp_eq, hn_eq]; norm_num
  have hp1 : p ≤ 1 := hp1_lt.le
  have hE_lb := expect_ones_ge (k := k) (q := q) hn hp0 hp1
  dsimp only at hE_lb
  let pk : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have hpk_nn : 0 ≤ pk := by
    dsimp [pk]
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hpk_le1 : pk ≤ 1 := by
    have h1 := sum_rowMass_card_lt_le n k hp0 hp1
    have hnn : 0 ≤ ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card < k),
        rowMass n p s := Finset.sum_nonneg fun s _ => rowMass_nonneg hp0 hp1 s
    linarith
  -- Step 1: Lower bound n * pk >= 3 using Stirling upper bound and small-exponent rational arithmetic
  have hnpk_ge : (3 : ℝ) ≤ (n : ℝ) * pk := by
    have hkn : k ≤ n := by rw [hk_eq, hn_eq]; norm_num
    have hchoose : (1 - (k : ℝ) ^ 2 / (n : ℝ)) / (k.factorial : ℝ) ≤
        (n.choose k : ℝ) / (n : ℝ) ^ k :=
      choose_mul_pow_ge n k hn hkn
    have h1m : (99 / 100 : ℝ) ≤ 1 - (k : ℝ) ^ 2 / (n : ℝ) := by rw [hk_cast, hn_eq]; norm_num
    have hstirl : (k.factorial : ℝ) ≤
        Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k :=
      factorial_le_stirling k (by rw [hk_eq]; norm_num)
    have hinv_fact :
        (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast Nat.factorial_pos k) hstirl
    have h1p_exp : (Real.exp (98 + 1 / 10 : ℝ))⁻¹ ≤ (1 - p) ^ (n - k) := by
      have h1 : (1 - p) ^ n ≤ (1 - p) ^ (n - k) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n k)
      have h2 : (Real.exp ((n : ℝ) * p / (1 - p)))⁻¹ ≤ (1 - p) ^ n :=
        one_sub_pow_ge_exp_inv n hp1_lt
      have harg : (n : ℝ) * p / (1 - p) ≤ 98 + 1 / 10 := by
        dsimp [p]; rw [hnp_eq, hp_eq, hn_eq]; norm_num
      have h3 : (Real.exp (98 + 1 / 10 : ℝ))⁻¹ ≤ (Real.exp ((n : ℝ) * p / (1 - p)))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr harg)
      exact h3.trans (h2.trans h1)
    have hpk_sym :
        (99 / 100 : ℝ) * ((49 / 100 : ℝ) ^ k) * Real.exp (100 + 9 / 10 : ℝ) / 200 ≤ pk := by
      have hp_k : (n.choose k : ℝ) * p ^ k =
          ((n.choose k : ℝ) / (n : ℝ) ^ k) * (98 : ℝ) ^ k := by
        dsimp [p]
        rw [hp_eq, div_pow, mul_div_assoc', mul_comm ((n.choose k : ℝ)) ((98 : ℝ) ^ k),
          ← mul_div_assoc', mul_comm]
      have hpart1 :
          (99 / 100 : ℝ) / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) * (98 : ℝ) ^ k ≤
            (n.choose k : ℝ) * p ^ k := by
        rw [hp_k]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) k)
        calc
          (99 / 100 : ℝ) / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)
              = (99 / 100 : ℝ) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)⁻¹ := by
                  rw [div_eq_mul_inv]
          _ ≤ (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (k.factorial : ℝ)⁻¹ :=
              mul_le_mul h1m hinv_fact
                (inv_nonneg.mpr (by positivity)) (by linarith)
          _ = (1 - (k : ℝ) ^ 2 / (n : ℝ)) / (k.factorial : ℝ) := (div_eq_mul_inv _ _).symm
          _ ≤ (n.choose k : ℝ) / (n : ℝ) ^ k := hchoose
      have hprod := mul_le_mul hpart1 h1p_exp (by positivity) (by positivity)
      refine le_trans ?_ hprod
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hexp_eq :
          (Real.exp 1) ^ k * (Real.exp 1)⁻¹ * (Real.exp (98 + 1 / 10 : ℝ))⁻¹ =
            Real.exp (100 + 9 / 10 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
          hk_cast]
        exact congrArg Real.exp (by norm_num)
      have halg := alg_cancel k (98 : ℝ) (k : ℝ) (Real.exp 1) (Real.exp (98 + 1 / 10 : ℝ))⁻¹
        (by rw [hk_cast]; norm_num) he_ne
      rw [halg, hexp_eq, hk_cast]
      have hfrac : (98 : ℝ) / (200 : ℝ) = (49 / 100 : ℝ) := by norm_num
      rw [hfrac]
    -- Small-exponent rational bounds (every norm_num exponent <= 7)
    have ha : (2824 / 100000 : ℝ) ≤ (49 / 100 : ℝ) ^ 5 := by norm_num
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hb : (1482 / 10 : ℝ) ≤ (Real.exp 1) ^ 5 :=
      le_trans (by norm_num : (1482 / 10 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5)
        (pow_le_pow_left₀ (by norm_num) he1 5)
    have hchunk : (178 / 100 : ℝ) ≤ (2 ^ 7 : ℝ) * ((49 / 100 : ℝ) ^ 20) * ((Real.exp 1) ^ 10) := by
      have h1 : (2824 / 100000 : ℝ) ^ 4 ≤ (49 / 100 : ℝ) ^ 20 := by
        rw [show (20 : ℕ) = 5 * 4 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) ha 4
      have h2 : (1482 / 10 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 10 := by
        rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) hb 2
      have h3 : (178 / 100 : ℝ) ≤ (2 ^ 7 : ℝ) * (2824 / 100000 : ℝ) ^ 4 * (1482 / 10 : ℝ) ^ 2 := by
        norm_num
      have h4 : (2 ^ 7 : ℝ) * (2824 / 100000 : ℝ) ^ 4 * (1482 / 10 : ℝ) ^ 2 ≤
          (2 ^ 7 : ℝ) * (49 / 100 : ℝ) ^ 20 * (Real.exp 1) ^ 10 := by
        have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h12' := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ (2 ^ 7 : ℝ))
        linarith
      exact h3.trans h4
    have hchunk10 : (178 / 100 : ℝ) ^ 10 ≤ (n : ℝ) * ((49 / 100 : ℝ) ^ k) * Real.exp 100 := by
      have hpow := pow_le_pow_left₀ (by norm_num) hchunk 10
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
      have hn_cast : (2 : ℝ) ^ (7 * 10) = (n : ℝ) := by
        rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat]
      have hk_pow : (49 / 100 : ℝ) ^ (20 * 10) = (49 / 100 : ℝ) ^ k := by
        rw [hk_eq]
      have he100 : (Real.exp 1) ^ (10 * 10) = Real.exp 100 := by
        rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by norm_num)
      rw [hn_cast, hk_pow, he100] at hpow
      exact hpow
    have hexp09 : (19 / 10 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (9 / 10 : ℝ)]
    have hfinal_npk : (3 : ℝ) ≤ (n : ℝ) * ((99 / 100 : ℝ) * ((49 / 100 : ℝ) ^ k) *
        Real.exp (100 + 9 / 10 : ℝ) / 200) := by
      have h5 : (1786 / 100 : ℝ) ≤ (178 / 100 : ℝ) ^ 5 := by norm_num
      have h10 : (1786 / 100 : ℝ) ^ 2 ≤ (178 / 100 : ℝ) ^ 10 := by
        rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) h5 2
      have hnum3 : (3 : ℝ) ≤ (99 / 100 : ℝ) * ((1786 / 100 : ℝ) ^ 2) * (19 / 10 : ℝ) / 200 := by
        norm_num
      have hmul1 :
          (1786 / 100 : ℝ) ^ 2 * (19 / 10 : ℝ) ≤
            (n : ℝ) * ((49 / 100 : ℝ) ^ k) * Real.exp 100 * Real.exp (9 / 10 : ℝ) :=
        mul_le_mul (h10.trans hchunk10) hexp09 (by norm_num) (by positivity)
      have hmul2 :
          (99 / 100 : ℝ) * ((1786 / 100 : ℝ) ^ 2) * (19 / 10 : ℝ) / 200 ≤
            (99 / 100 : ℝ) * ((n : ℝ) * ((49 / 100 : ℝ) ^ k) *
              Real.exp 100 * Real.exp (9 / 10 : ℝ)) / 200 := by
        have hstep := mul_le_mul_of_nonneg_left hmul1 (by norm_num : (0 : ℝ) ≤ 99 / 100)
        have hstep2 := div_le_div_of_nonneg_right hstep (by norm_num : (0 : ℝ) ≤ 200)
        rwa [← mul_assoc] at hstep2
      have heq_rhs :
          (n : ℝ) * ((99 / 100 : ℝ) * ((49 / 100 : ℝ) ^ k) * Real.exp (100 + 9 / 10 : ℝ) / 200) =
            (99 / 100 : ℝ) * ((n : ℝ) * ((49 / 100 : ℝ) ^ k) *
              Real.exp 100 * Real.exp (9 / 10 : ℝ)) / 200 := by
        rw [Real.exp_add]
        exact (fun x y z w : ℝ => by ring :
          ∀ x y z w : ℝ, x * (99 / 100 * y * (z * w) / 200) =
            99 / 100 * (x * y * z * w) / 200) _ _ _ _
      rw [heq_rhs]
      exact hnum3.trans hmul2
    exact hfinal_npk.trans (mul_le_mul_of_nonneg_left hpk_sym hn_pos.le)
  -- Step 2: Conclude 1 - (1 - pk) ^ n >= 3 / 4
  have hprob_ge : (3 / 4 : ℝ) ≤ 1 - (1 - pk) ^ n := by
    have h1 := one_sub_pow_le_inv n hpk_nn hpk_le1
    have h2 : 1 / (1 + (n : ℝ) * pk) ≤ 1 / (1 + (3 : ℝ)) := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  -- Step 3: Conclude k^q * (3/4) > 2 * 196^q using exponent 7
  have hratio : (2 : ℝ) < ((k : ℝ) / 196) ^ q * (3 / 4 : ℝ) := by
    have h7 : (23 / 20 : ℝ) ≤ ((k : ℝ) / 196) ^ 7 := by rw [hk_cast]; norm_num
    have h49 : (23 / 20 : ℝ) ^ 7 ≤ ((k : ℝ) / 196) ^ (7 * 7) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h7 7
    have h98 : ((23 / 20 : ℝ) ^ 7) ^ 2 ≤ ((k : ℝ) / 196) ^ q := by
      have hq_fac : q = (7 * 7) * 2 := by rw [hq_eq]
      rw [hq_fac, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) 7) h49 2
    have hnum : (2 : ℝ) < ((23 / 20 : ℝ) ^ 7) ^ 2 * (3 / 4 : ℝ) := by norm_num
    exact lt_of_lt_of_le hnum (mul_le_mul_of_nonneg_right h98 (by norm_num))
  have hfinal : 2 * (196 : ℝ) ^ q < (k : ℝ) ^ q * (3 / 4 : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hratio (pow_pos (by norm_num : (0 : ℝ) < 196) q)
    have hlhs : ((k : ℝ) / 196) ^ q * (3 / 4 : ℝ) * (196 : ℝ) ^ q = (k : ℝ) ^ q * (3 / 4 : ℝ) := by
      rw [mul_right_comm, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (196 : ℝ) ≠ 0)]
    rwa [hlhs] at hmul
  have hchain : (k : ℝ) ^ q * (3 / 4 : ℝ) ≤ 2 * (196 : ℝ) ^ q := by
    calc
      (k : ℝ) ^ q * (3 / 4 : ℝ)
          ≤ (k : ℝ) ^ q * (1 - (1 - pk) ^ n) :=
            mul_le_mul_of_nonneg_left hprob_ge (pow_nonneg (Nat.cast_nonneg k) q)
      _ ≤ bernoulliExpect p (fun S => (rowMax E S hn) ^ q) := hE_lb
      _ ≤ 2 * (196 : ℝ) ^ q := hspec
  exact not_lt_of_ge hchain hfinal

end Audit.A11524
