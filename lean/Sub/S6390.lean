import Mathlib
import Audit.A3370

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6390

open Audit.A3370
open Finset
open scoped BigOperators Classical

-- ============================================================
-- Part 1: Bernoulli Probability Helpers, Monotonicity & Event 1
-- ============================================================

private lemma bernoulli_weight_sum {G : Type*} [Fintype G] [DecidableEq G] (τ : ℝ) :
    (∑ Ω : Finset G, τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card)) = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow τ (1 - τ) (Finset.univ : Finset G)
  have h1 : (∑ s ∈ (Finset.univ : Finset G).powerset,
      τ ^ s.card * (1 - τ) ^ ((Finset.univ : Finset G).card - s.card)) =
      ∑ Ω : Finset G, τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card) := by
    rw [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro Ω _
    rw [Finset.card_univ]
  rw [← h1, h]
  ring

private lemma bernoulli_prob_nonneg {G : Type*} [Fintype G]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (E : Finset G → Prop) :
    0 ≤ bernoulliProbabilityGeneric τ E := by
  unfold bernoulliProbabilityGeneric
  apply Finset.sum_nonneg
  intro Ω _
  split_ifs
  · exact mul_nonneg (pow_nonneg hτ0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

private lemma bernoulli_prob_mono {G : Type*} [Fintype G]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {E F : Finset G → Prop}
    (hEF : ∀ Ω, E Ω → F Ω) :
    bernoulliProbabilityGeneric τ E ≤ bernoulliProbabilityGeneric τ F := by
  unfold bernoulliProbabilityGeneric
  apply Finset.sum_le_sum
  intro Ω _
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (hEF Ω h1))
  · exact mul_nonneg (pow_nonneg hτ0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

private lemma bernoulli_prob_compl {G : Type*} [Fintype G] [DecidableEq G]
    (τ : ℝ) (E : Finset G → Prop) :
    bernoulliProbabilityGeneric τ E + bernoulliProbabilityGeneric τ (fun Ω => ¬ E Ω) = 1 := by
  unfold bernoulliProbabilityGeneric
  rw [← Finset.sum_add_distrib]
  trans (∑ Ω : Finset G, τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card))
  · apply Finset.sum_congr rfl
    intro Ω _
    by_cases hE : E Ω <;> simp [hE]
  · exact bernoulli_weight_sum τ

private lemma bernoulli_prob_union_le {G : Type*} [Fintype G]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (E F : Finset G → Prop) :
    bernoulliProbabilityGeneric τ (fun Ω => E Ω ∨ F Ω) ≤
      bernoulliProbabilityGeneric τ E + bernoulliProbabilityGeneric τ F := by
  unfold bernoulliProbabilityGeneric
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Ω _
  have hw : 0 ≤ τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card) :=
    mul_nonneg (pow_nonneg hτ0 _) (pow_nonneg (by linarith) _)
  by_cases hE : E Ω <;> by_cases hF : F Ω <;> simp [hE, hF, hw]

private lemma bernoulli_prob_finset_union_le {G ι : Type*} [Fintype G]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (s : Finset ι) (E : ι → Finset G → Prop) :
    bernoulliProbabilityGeneric τ (fun Ω => ∃ i ∈ s, E i Ω) ≤
      ∑ i ∈ s, bernoulliProbabilityGeneric τ (E i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold bernoulliProbabilityGeneric
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (fun Ω => ∃ i ∈ insert a s, E i Ω) = (fun Ω => E a Ω ∨ ∃ i ∈ s, E i Ω) := by
      funext Ω; simp [Finset.mem_insert]
    rw [heq]
    exact (bernoulli_prob_union_le hτ0 hτ1 _ _).trans (by linarith)

private lemma bernoulli_prod_weight {G : Type*} [Fintype G] [DecidableEq G]
    (τ : ℝ) (Ω : Finset G) :
    τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card) =
      ∏ g : G, if g ∈ Ω then τ else 1 - τ := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 1
  · congr 1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  · congr 1
    have h1 : (Finset.univ.filter (fun g : G => g ∉ Ω)).card =
        (Finset.univ \ Ω).card := by
      congr 1; ext g; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ Ω), Finset.card_univ]

private lemma bernoulli_union_coupling {G : Type*} [Fintype G] [DecidableEq G]
    (p q : ℝ) (Ω : Finset G) :
    (∑ Ω1 : Finset G, ∑ Ω2 : Finset G,
      if Ω1 ∪ Ω2 = Ω then
        (p ^ Ω1.card * (1 - p) ^ (Fintype.card G - Ω1.card)) *
        (q ^ Ω2.card * (1 - q) ^ (Fintype.card G - Ω2.card))
      else 0) =
    (p + q - p * q) ^ Ω.card * (1 - (p + q - p * q)) ^ (Fintype.card G - Ω.card) := by
  have hbij : (∑ Ω1 : Finset G, ∑ Ω2 : Finset G,
      if Ω1 ∪ Ω2 = Ω then
        (∏ g : G, if g ∈ Ω1 then p else 1 - p) * (∏ g : G, if g ∈ Ω2 then q else 1 - q)
      else 0) =
      ∏ g : G, if g ∈ Ω then p + q - p * q else 1 - (p + q - p * q) := by
    let e : (G → Bool × Bool) ≃ Finset G × Finset G :=
      { toFun := fun f => (Finset.univ.filter (fun g => (f g).1 = true),
                           Finset.univ.filter (fun g => (f g).2 = true))
        invFun := fun p g => (decide (g ∈ p.1), decide (g ∈ p.2))
        left_inv := fun f => by
          funext g; ext <;> simp
        right_inv := fun ⟨s, t⟩ => by
          ext g <;> simp }
    have hlhs : (∑ Ω1 : Finset G, ∑ Ω2 : Finset G,
        if Ω1 ∪ Ω2 = Ω then
          (∏ g : G, if g ∈ Ω1 then p else 1 - p) * (∏ g : G, if g ∈ Ω2 then q else 1 - q)
        else 0) =
        ∑ f : G → Bool × Bool,
          ∏ g : G,
            if (g ∈ Ω ↔ ((f g).1 = true ∨ (f g).2 = true)) then
              (if (f g).1 = true then p else 1 - p) * (if (f g).2 = true then q else 1 - q)
            else 0 := by
      rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro f _
      dsimp [e]
      have hcond : (Finset.univ.filter (fun g => (f g).1 = true) ∪
          Finset.univ.filter (fun g => (f g).2 = true) = Ω) ↔
          ∀ g : G, (g ∈ Ω ↔ ((f g).1 = true ∨ (f g).2 = true)) := by
        rw [Finset.ext_iff]
        refine ⟨fun h g => ?_, fun h g => ?_⟩
        · have hg := h g; simp at hg; tauto
        · have hg := h g; simp; tauto
      by_cases hc : ∀ g : G, (g ∈ Ω ↔ ((f g).1 = true ∨ (f g).2 = true))
      · simp only [hcond.mpr hc, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro g _
        simp only [hc g, ↓reduceIte]
        simp
      · simp only [show ¬(Finset.univ.filter (fun g => (f g).1 = true) ∪
            Finset.univ.filter (fun g => (f g).2 = true) = Ω) from fun h => hc (hcond.mp h), ↓reduceIte]
        have ⟨g0, hg0⟩ : ∃ g0 : G, ¬ (g0 ∈ Ω ↔ ((f g0).1 = true ∨ (f g0).2 = true)) := by
          by_contra hall
          apply hc
          intro g
          by_contra hg
          exact hall ⟨g, hg⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ g0) (by simp [hg0])
    rw [hlhs]
    symm
    have hps := Fintype.prod_sum (fun g (b : Bool × Bool) =>
      if (g ∈ Ω ↔ (b.1 = true ∨ b.2 = true)) then
        (if b.1 = true then p else 1 - p) * (if b.2 = true then q else 1 - q)
      else 0)
    rw [← hps]
    apply Finset.prod_congr rfl
    intro g _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    by_cases hg : g ∈ Ω <;> simp [hg] <;> ring
  rw [bernoulli_prod_weight]
  rw [← hbij]
  apply Finset.sum_congr rfl
  intro Ω1 _
  apply Finset.sum_congr rfl
  intro Ω2 _
  split_ifs
  · rw [bernoulli_prod_weight, bernoulli_prod_weight]
  · rfl

private lemma bernoulli_prob_monotone_tau {G : Type*} [Fintype G] [DecidableEq G]
    {τ1 τ2 : ℝ} (hτ1 : 0 ≤ τ1) (hτ12 : τ1 ≤ τ2) (hτ2 : τ2 < 1)
    {E : Finset G → Prop} (hmono : ∀ Ω1 Ω2, Ω1 ⊆ Ω2 → E Ω1 → E Ω2) :
    bernoulliProbabilityGeneric τ1 E ≤ bernoulliProbabilityGeneric τ2 E := by
  set q : ℝ := (τ2 - τ1) / (1 - τ1)
  have h1m : 0 < 1 - τ1 := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h1m.le
  have hq1 : q ≤ 1 := by
    rw [div_le_one h1m]; linarith
  have hcomb : τ1 + q - τ1 * q = τ2 := by
    unfold q; field_simp [h1m.ne']; ring
  have hrew : bernoulliProbabilityGeneric τ2 E =
      ∑ Ω1 : Finset G, ∑ Ω2 : Finset G,
        if E (Ω1 ∪ Ω2) then
          (τ1 ^ Ω1.card * (1 - τ1) ^ (Fintype.card G - Ω1.card)) *
          (q ^ Ω2.card * (1 - q) ^ (Fintype.card G - Ω2.card))
        else 0 := by
    unfold bernoulliProbabilityGeneric
    have hstep : ∀ Ω : Finset G,
        (if E Ω then τ2 ^ Ω.card * (1 - τ2) ^ (Fintype.card G - Ω.card) else 0) =
        ∑ Ω1 : Finset G, ∑ Ω2 : Finset G,
          if E Ω ∧ Ω1 ∪ Ω2 = Ω then
            (τ1 ^ Ω1.card * (1 - τ1) ^ (Fintype.card G - Ω1.card)) *
            (q ^ Ω2.card * (1 - q) ^ (Fintype.card G - Ω2.card))
          else 0 := by
      intro Ω
      by_cases hE : E Ω
      · simp only [hE, ↓reduceIte]
        rw [← hcomb, ← bernoulli_union_coupling τ1 q Ω]
        apply Finset.sum_congr rfl; intro Ω1 _
        apply Finset.sum_congr rfl; intro Ω2 _
        simp only [true_and]
      · simp only [hE, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero; intro Ω1 _
        apply Finset.sum_eq_zero; intro Ω2 _
        simp only [false_and, ↓reduceIte]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Ω1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Ω2 _
    rw [Finset.sum_eq_single (Ω1 ∪ Ω2)]
    · simp
    · intro Ω _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hrew]
  have hlhs : bernoulliProbabilityGeneric τ1 E =
      ∑ Ω1 : Finset G, ∑ Ω2 : Finset G,
        if E Ω1 then
          (τ1 ^ Ω1.card * (1 - τ1) ^ (Fintype.card G - Ω1.card)) *
          (q ^ Ω2.card * (1 - q) ^ (Fintype.card G - Ω2.card))
        else 0 := by
    unfold bernoulliProbabilityGeneric
    apply Finset.sum_congr rfl
    intro Ω1 _
    by_cases hE : E Ω1
    · simp only [hE, ↓reduceIte]
      rw [← Finset.mul_sum, bernoulli_weight_sum, mul_one]
    · simp [hE]
  rw [hlhs]
  apply Finset.sum_le_sum
  intro Ω1 _
  apply Finset.sum_le_sum
  intro Ω2 _
  have hw : 0 ≤ (τ1 ^ Ω1.card * (1 - τ1) ^ (Fintype.card G - Ω1.card)) *
      (q ^ Ω2.card * (1 - q) ^ (Fintype.card G - Ω2.card)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hτ1 _) (pow_nonneg (by linarith) _))
      (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _))
  by_cases h1 : E Ω1
  · have h2 : E (Ω1 ∪ Ω2) := hmono Ω1 (Ω1 ∪ Ω2) Finset.subset_union_left h1
    simp [h1, h2]
  · split_ifs <;> linarith

-- Event 1: Lower-tail Chernoff for |Ω| < τ N / 2
private lemma bernoulli_card_lower_tail {N : ℕ} [NeZero N] {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    bernoulliProbabilityGeneric τ (fun Ω : Finset (ZMod N) => (Ω.card : ℝ) < τ * (N : ℝ) / 2) ≤
      Real.exp (-((1 - Real.log 2) / 2) * (τ * (N : ℝ))) := by
  have hmgf : (∑ Ω : Finset (ZMod N),
      (τ ^ Ω.card * (1 - τ) ^ (Fintype.card (ZMod N) - Ω.card)) *
        Real.exp (-(Real.log 2) * (Ω.card : ℝ))) = (1 - τ / 2) ^ N := by
    have hstep : ∀ Ω : Finset (ZMod N),
        (τ ^ Ω.card * (1 - τ) ^ (Fintype.card (ZMod N) - Ω.card)) *
          Real.exp (-(Real.log 2) * (Ω.card : ℝ)) =
        (τ / 2) ^ Ω.card * (1 - τ) ^ (Fintype.card (ZMod N) - Ω.card) := by
      intro Ω
      have hexp : Real.exp (-(Real.log 2) * (Ω.card : ℝ)) = ((2 : ℝ)⁻¹) ^ Ω.card := by
        rw [show -(Real.log 2) * (Ω.card : ℝ) = (Ω.card : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hexp, div_eq_mul_inv, mul_pow]
      ring
    simp_rw [hstep]
    have h := Finset.sum_pow_mul_eq_add_pow (τ / 2) (1 - τ) (Finset.univ : Finset (ZMod N))
    have h1 : (∑ s ∈ (Finset.univ : Finset (ZMod N)).powerset,
        (τ / 2) ^ s.card * (1 - τ) ^ ((Finset.univ : Finset (ZMod N)).card - s.card)) =
        ∑ Ω : Finset (ZMod N), (τ / 2) ^ Ω.card * (1 - τ) ^ (Fintype.card (ZMod N) - Ω.card) := by
      rw [Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro Ω _
      rw [Finset.card_univ]
    rw [← h1, h, Finset.card_univ, ZMod.card N]
    congr 1; ring
  have hmarkov : Real.exp (-(Real.log 2) * (τ * (N : ℝ) / 2)) *
      bernoulliProbabilityGeneric τ (fun Ω : Finset (ZMod N) => (Ω.card : ℝ) < τ * (N : ℝ) / 2) ≤
      (1 - τ / 2) ^ N := by
    rw [← hmgf]
    unfold bernoulliProbabilityGeneric
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Ω _
    have hw : 0 ≤ τ ^ Ω.card * (1 - τ) ^ (Fintype.card (ZMod N) - Ω.card) :=
      mul_nonneg (pow_nonneg hτ0.le _) (pow_nonneg (by linarith) _)
    split_ifs with hlt
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hw
      apply Real.exp_le_exp.mpr
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg hw (Real.exp_pos _).le
  have h1mt : (1 - τ / 2) ^ N ≤ Real.exp (-(τ * (N : ℝ) / 2)) := by
    have hbase : 1 - τ / 2 ≤ Real.exp (-(τ / 2)) := by
      have := Real.add_one_le_exp (-(τ / 2)); linarith
    calc (1 - τ / 2) ^ N ≤ (Real.exp (-(τ / 2))) ^ N :=
          pow_le_pow_left₀ (by linarith) hbase N
      _ = Real.exp ((N : ℝ) * (-(τ / 2))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-(τ * (N : ℝ) / 2)) := by congr 1; ring
  have hle : Real.exp (-(Real.log 2) * (τ * (N : ℝ) / 2)) *
      bernoulliProbabilityGeneric τ (fun Ω : Finset (ZMod N) => (Ω.card : ℝ) < τ * (N : ℝ) / 2) ≤
      Real.exp (-(τ * (N : ℝ) / 2)) := hmarkov.trans h1mt
  have hpos := Real.exp_pos (-(Real.log 2) * (τ * (N : ℝ) / 2))
  calc bernoulliProbabilityGeneric τ (fun Ω : Finset (ZMod N) => (Ω.card : ℝ) < τ * (N : ℝ) / 2)
      ≤ Real.exp (-(τ * (N : ℝ) / 2)) / Real.exp (-(Real.log 2) * (τ * (N : ℝ) / 2)) :=
        (le_div_iff₀' hpos).mpr hle
    _ = Real.exp (-(τ * (N : ℝ) / 2) - (-(Real.log 2) * (τ * (N : ℝ) / 2))) :=
        (Real.exp_sub _ _).symm
    _ = Real.exp (-((1 - Real.log 2) / 2) * (τ * (N : ℝ))) := by congr 1; ring

-- ============================================================
-- Part 2: DFT Orthogonality, Dual Certificate Sufficiency & Spectral Inverse
-- ============================================================

private lemma zmod_char_sum {N : ℕ} [NeZero N] (a : ZMod N) :
    (∑ w : ZMod N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (w.val : ℂ) * (a.val : ℂ) / (N : ℂ))) = if a = 0 then (N : ℂ) else 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.val_zero, ZMod.card N]
  · simp only [ha, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ))
    have hpow : ∀ w : ZMod N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (a.val : ℂ) / (N : ℂ)) =
        ζ ^ w.val := by
      intro w
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    have hsum_range : (∑ w : ZMod N, ζ ^ w.val) = ∑ j ∈ Finset.range N, ζ ^ j := by
      let e : Fin N ≃ ZMod N :=
        { toFun := fun j => (j.val : ZMod N)
          invFun := fun w => ⟨w.val, ZMod.val_lt w⟩
          left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          right_inv := fun w => ZMod.natCast_zmod_val w }
      rw [← Equiv.sum_comp e]
      have hval : ∀ j : Fin N, (e j).val = j.val := fun j => ZMod.val_natCast_of_lt j.isLt
      simp_rw [hval]
      exact Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) N
    rw [hsum_range]
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ)) =
          (a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hNne]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (a.val : ℂ) / (N : ℂ) = (m : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc ((a.val : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ) := by ring
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      have hmul : (a.val : ℂ) = (m : ℂ) * (N : ℂ) := (div_eq_iff hNne).mp hrat
      have hre := congrArg Complex.re hmul
      simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_im, mul_zero, sub_zero] at hre
      have hint : (a.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hre
      have ha_pos : 0 < a.val := by
        by_contra h0
        have : a.val = 0 := by omega
        exact ha ((ZMod.val_eq_zero a).mp this)
      have ha_lt : a.val < N := ZMod.val_lt a
      have hm_lt : m < 1 := by nlinarith
      have hm_gt : 0 < m := by nlinarith
      omega
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact mul_right_cancel₀ (sub_ne_zero.mpr hζne) (by simpa using hgeom)

private lemma dft_parseval_inner {N : ℕ} [NeZero N] (P h : ZMod N → ℂ) :
    (∑ k : ZMod N, star (dft N P k) * dft N h k) =
      (N : ℂ) * ∑ t : ZMod N, star (P t) * h t := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [dft, star_sum, star_mul']
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ t : ZMod N,
      (∑ k : ZMod N, ∑ s : ZMod N,
        star (P t) * star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) *
        (h s * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (k.val : ℂ) * (s.val : ℂ) / (N : ℂ)))) =
      (N : ℂ) * (star (P t) * h t) := by
    intro t
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t]
    · have h1 : ∀ k : ZMod N,
          star (P t) * star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) *
          (h t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) = star (P t) * h t := by
        intro k
        have hexp_conj : star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)) = 1 := by
          rw [Complex.star_def, ← Complex.exp_conj]
          rw [← Complex.exp_add]
          have hzero : (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I *
              (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)) +
              -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ) = 0 := by
            simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_natCast]
            ring
          rw [hzero, Complex.exp_zero]
        calc star (P t) * star (Complex.exp _) * (h t * Complex.exp _)
            = star (P t) * h t * (star (Complex.exp _) * Complex.exp _) := by ring
          _ = star (P t) * h t := by rw [hexp_conj, mul_one]
      simp_rw [h1]
      simp [ZMod.card N]
    · intro s _ hst
      have hdiff_ne : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
      have hfactor : ∀ k : ZMod N,
          star (P t) * star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) *
          (h s * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (s.val : ℂ) / (N : ℂ))) =
          (star (P t) * h s) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * ((t - s).val : ℂ) / (N : ℂ)) := by
        intro k
        have hconj : star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * (s.val : ℂ) / (N : ℂ)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (k.val : ℂ) * ((t - s).val : ℂ) / (N : ℂ)) := by
          rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          rw [Complex.exp_eq_exp_iff_exists_int]
          have hmod : ((t.val : ℤ) - (s.val : ℤ)) % (N : ℤ) = ((t - s).val : ℤ) := by
            have h1 : (((t.val : ℤ) - (s.val : ℤ) : ℤ) : ZMod N) = t - s := by simp
            have h2 := congrArg (fun x : ZMod N => (x.val : ℤ)) h1
            rw [ZMod.val_intCast] at h2
            exact h2
          refine ⟨(k.val : ℤ) * (((t.val : ℤ) - (s.val : ℤ)) / (N : ℤ)), ?_⟩
          have hdiv : ((t.val : ℤ) - (s.val : ℤ)) =
              ((t - s).val : ℤ) + (N : ℤ) * (((t.val : ℤ) - (s.val : ℤ)) / (N : ℤ)) := by
            have := Int.emod_add_mul_ediv ((t.val : ℤ) - (s.val : ℤ)) (N : ℤ)
            omega
          have hdivC : (t.val : ℂ) - (s.val : ℂ) =
              ((t - s).val : ℂ) + (N : ℂ) * ((((t.val : ℤ) - (s.val : ℤ)) / (N : ℤ) : ℤ) : ℂ) := by
            exact_mod_cast hdiv
          simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast, Int.cast_mul, Int.cast_natCast]
          have hnum : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) *
              ((t.val : ℂ) - (s.val : ℂ)) / (N : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((t - s).val : ℂ) / (N : ℂ) +
              (k.val : ℂ) * ((((t.val : ℤ) - (s.val : ℤ)) / (N : ℤ) : ℤ) : ℂ) *
                (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [hdivC]; field_simp [hNne]
          calc -2 * (Real.pi : ℂ) * -Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ) +
                -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (s.val : ℂ) / (N : ℂ)
              = 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) *
                  ((t.val : ℂ) - (s.val : ℂ)) / (N : ℂ) := by ring
            _ = _ := hnum
        calc star (P t) * star (Complex.exp _) * (h s * Complex.exp _)
            = (star (P t) * h s) * (star (Complex.exp _) * Complex.exp _) := by ring
          _ = _ := by rw [hconj]
      simp_rw [hfactor]
      rw [← Finset.mul_sum, zmod_char_sum (t - s)]
      simp only [hdiff_ne, ↓reduceIte, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ t))
  have hsum_eq : (∑ t : ZMod N, ∑ k : ZMod N, ∑ s : ZMod N,
      star (P t) * star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))) *
      (h s * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (k.val : ℂ) * (s.val : ℂ) / (N : ℂ)))) =
      ∑ t : ZMod N, (N : ℂ) * (star (P t) * h t) :=
    Finset.sum_congr rfl (fun t _ => hstep t)
  rw [hsum_eq, ← Finset.mul_sum]

private lemma dft_idft_of_freq {N : ℕ} [NeZero N] (c : ZMod N → ℂ) (k : ZMod N) :
    dft N (fun t => ∑ w : ZMod N, c w * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (w.val : ℂ) * (t.val : ℂ) / (N : ℂ))) k = (N : ℂ) * c k := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold dft
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · have h1 : ∀ t : ZMod N,
        c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)) =
        c k := by
      intro t
      rw [mul_assoc, ← Complex.exp_add]
      have hz : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ) +
          -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, mul_one]
    simp_rw [h1]
    simp [ZMod.card N]
  · intro w _ hwk
    have hdiff_ne : w - k ≠ 0 := sub_ne_zero.mpr hwk
    have hfactor : ∀ t : ZMod N,
        c w * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (t.val : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)) =
        c w * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * ((w - k).val : ℂ) / (N : ℂ)) := by
      intro t
      rw [mul_assoc, ← Complex.exp_add]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      have hmod : ((w.val : ℤ) - (k.val : ℤ)) % (N : ℤ) = ((w - k).val : ℤ) := by
        have h1 : (((w.val : ℤ) - (k.val : ℤ) : ℤ) : ZMod N) = w - k := by simp
        have h2 := congrArg (fun x : ZMod N => (x.val : ℤ)) h1
        rw [ZMod.val_intCast] at h2
        exact h2
      refine ⟨(t.val : ℤ) * (((w.val : ℤ) - (k.val : ℤ)) / (N : ℤ)), ?_⟩
      have hdiv : ((w.val : ℤ) - (k.val : ℤ)) =
          ((w - k).val : ℤ) + (N : ℤ) * (((w.val : ℤ) - (k.val : ℤ)) / (N : ℤ)) := by
        have := Int.emod_add_mul_ediv ((w.val : ℤ) - (k.val : ℤ)) (N : ℤ)
        omega
      have hdivC : (w.val : ℂ) - (k.val : ℂ) =
          ((w - k).val : ℂ) + (N : ℂ) * ((((w.val : ℤ) - (k.val : ℤ)) / (N : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hdiv
      simp only [Int.cast_mul, Int.cast_natCast]
      have hnum : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) *
          ((w.val : ℂ) - (k.val : ℂ)) / (N : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * ((w - k).val : ℂ) / (N : ℂ) +
          (t.val : ℂ) * ((((w.val : ℤ) - (k.val : ℤ)) / (N : ℤ) : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hdivC]; field_simp [hNne]
      calc 2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (t.val : ℂ) / (N : ℂ) +
            -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * ((w.val : ℂ) - (k.val : ℂ)) / (N : ℂ) := by ring
        _ = _ := hnum
    simp_rw [hfactor]
    rw [← Finset.mul_sum, zmod_char_sum (w - k)]
    simp only [hdiff_ne, ↓reduceIte, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ k))

private lemma hasDualCert_imp_uniqueL1 {N : ℕ} [NeZero N] {Ω : Finset (ZMod N)}
    {f : ZMod N → ℂ} (hcert : hasDualCert N Ω f)
    (hinj : Function.Injective (restrictedDFT N (supp f) Ω)) :
    isUniqueL1Minimizer N Ω f := by
  obtain ⟨P, hPfreq, hPon, hPoff⟩ := hcert
  intro g hgf
  let h : ZMod N → ℂ := fun t => g t - f t
  have hdh : ∀ k ∈ Ω, dft N h k = 0 := by
    intro k hk
    have := audit_dft_sub g f k
    change dft N h k = dft N g k - dft N f k at this
    rw [this, hgf k hk, sub_self]
  have horth : ∑ t : ZMod N, star (P t) * h t = 0 := by
    have hparse := dft_parseval_inner P h
    have hlhs : (∑ k : ZMod N, star (dft N P k) * dft N h k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ Ω
      · rw [hdh k hk, mul_zero]
      · rw [hPfreq k hk, star_zero, zero_mul]
    rw [hlhs] at hparse
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact mul_left_cancel₀ hNne (by simpa using hparse.symm)
  have horth_re : ∑ t : ZMod N, (star (P t) * h t).re = 0 := by
    have := congrArg Complex.re horth
    simpa using this
  have hterm : ∀ t : ZMod N,
      ‖f t‖ + (star (P t) * h t).re +
        (if t ∈ supp f then (0 : ℝ) else (1 - ‖P t‖) * ‖h t‖) ≤ ‖g t‖ := by
    intro t
    by_cases ht : t ∈ supp f
    · simp only [ht, ↓reduceIte, add_zero, hPon t ht]
      have hft_ne : f t ≠ 0 := (Finset.mem_filter.mp ht).2
      have hnorm_pos : 0 < ‖f t‖ := norm_pos_iff.mpr hft_ne
      have hsgn : sgn_vec f t = f t / (‖f t‖ : ℂ) := by simp [sgn_vec, hft_ne]
      have hre_eq : ‖f t‖ + (star (sgn_vec f t) * h t).re = (star (sgn_vec f t) * g t).re := by
        have h1 : (star (sgn_vec f t) * f t).re = ‖f t‖ := by
          rw [hsgn, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
            Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div]
          simp [pow_two, mul_div_cancel_right₀ _ hnorm_pos.ne']
        have h2 : star (sgn_vec f t) * h t =
            star (sgn_vec f t) * g t - star (sgn_vec f t) * f t := by
          change star (sgn_vec f t) * (g t - f t) = _
          ring
        rw [h2, Complex.sub_re, h1]
        ring
      rw [hre_eq]
      have hsgn_norm : ‖sgn_vec f t‖ = 1 := by
        rw [hsgn, norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          div_self hnorm_pos.ne']
      calc (star (sgn_vec f t) * g t).re ≤ ‖star (sgn_vec f t) * g t‖ := Complex.re_le_norm _
        _ = ‖sgn_vec f t‖ * ‖g t‖ := by rw [norm_mul, norm_star]
        _ = ‖g t‖ := by rw [hsgn_norm, one_mul]
    · simp only [ht, ↓reduceIte]
      have hft0 : f t = 0 := by
        by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
      have hht : h t = g t := by simp [h, hft0]
      rw [hft0, norm_zero, zero_add, hht]
      have hre_le : (star (P t) * g t).re ≤ ‖P t‖ * ‖g t‖ := by
        calc (star (P t) * g t).re ≤ ‖star (P t) * g t‖ := Complex.re_le_norm _
          _ = ‖P t‖ * ‖g t‖ := by rw [norm_mul, norm_star]
      linarith
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
  simp only [Finset.sum_add_distrib] at hsum
  rw [horth_re, add_zero] at hsum
  have hslack_nonneg : ∀ t : ZMod N, 0 ≤ if t ∈ supp f then (0 : ℝ) else (1 - ‖P t‖) * ‖h t‖ := by
    intro t
    split_ifs with ht
    · exact le_rfl
    · exact mul_nonneg (by linarith [hPoff t ht]) (norm_nonneg _)
  have hslack_sum : 0 ≤ ∑ t : ZMod N, if t ∈ supp f then (0 : ℝ) else (1 - ‖P t‖) * ‖h t‖ :=
    Finset.sum_nonneg (fun t _ => hslack_nonneg t)
  refine ⟨by unfold l1_norm; linarith, fun heq => ?_⟩
  unfold l1_norm at heq
  have hslack_zero : (∑ t : ZMod N, if t ∈ supp f then (0 : ℝ) else (1 - ‖P t‖) * ‖h t‖) = 0 := by
    linarith
  have hsupp_h : ∀ t : ZMod N, t ∉ supp f → h t = 0 := by
    intro t ht
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hslack_nonneg s)).mp hslack_zero t
      (Finset.mem_univ t)
    simp only [ht, ↓reduceIte] at h0
    have hpos : 0 < 1 - ‖P t‖ := by linarith [hPoff t ht]
    have hnorm0 : ‖h t‖ = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
    exact norm_eq_zero.mp hnorm0
  let hT : supp f → ℂ := fun t => h t.val
  have hrestr : restrictedDFT N (supp f) Ω hT = restrictedDFT N (supp f) Ω 0 := by
    funext k
    have hext : (fun t => if ht : t ∈ supp f then hT ⟨t, ht⟩ else 0) = h := by
      funext t
      by_cases ht : t ∈ supp f
      · simp [ht, hT]
      · simp [ht, hsupp_h t ht]
    have h0ext : (fun t => if ht : t ∈ supp f then (0 : supp f → ℂ) ⟨t, ht⟩ else 0) = 0 := by
      funext t; simp
    change dft N (fun t => if ht : t ∈ supp f then hT ⟨t, ht⟩ else 0) k.val =
      dft N (fun t => if ht : t ∈ supp f then (0 : supp f → ℂ) ⟨t, ht⟩ else 0) k.val
    rw [hext, h0ext, hdh k.val k.property]
    simp [dft]
  have hT0 : hT = 0 := hinj hrestr
  funext t
  by_cases ht : t ∈ supp f
  · have := congrFun hT0 ⟨t, ht⟩
    change g t - f t = 0 at this
    exact sub_eq_zero.mp this
  · exact sub_eq_zero.mp (hsupp_h t ht)

-- ============================================================
-- Part 3: Universal F_poly Bound, Stirling Setoid Count & Mobius Expectation
-- ============================================================

private lemma pow_div_exp_le_factorial (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hterm
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m)]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hfac] at hterm
  linarith

private lemma log_nineteen_gt_exp_one : Real.exp 1 < Real.log 19 := by
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h19 : Real.exp 2.72 < 19 := by
    have h272 : (2.72 : ℝ) = (272 : ℝ) / 100 := by norm_num
    have h1 : Real.exp (2.72 : ℝ) ≤ Real.exp (2.75 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp (2.75 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (3 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    have h3 : Real.exp (3 / 4 : ℝ) ≤ 1 + (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2 := by
      have := Real.exp_bound (x := (3 / 4 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [abs_le] at this
      have hsum : (∑ m ∈ Finset.range 2, (3 / 4 : ℝ) ^ m / (m.factorial : ℝ)) = 1 + 3 / 4 := by
        simp [Finset.sum_range_succ]
      rw [hsum] at this
      norm_num at this
      linarith
    have h4 : Real.exp 1 * Real.exp 1 * Real.exp (3 / 4) < 2.72 * 2.72 * (1 + 3 / 4 + (3 / 4) ^ 2) := by
      have hp1 : 0 < Real.exp 1 := Real.exp_pos 1
      have hp2 : 0 < Real.exp (3 / 4) := Real.exp_pos (3 / 4)
      have hsq : Real.exp 1 * Real.exp 1 < 2.72 * 2.72 := by nlinarith
      nlinarith
    have h5 : (2.72 : ℝ) * 2.72 * (1 + 3 / 4 + (3 / 4) ^ 2) < 19 := by norm_num
    linarith
  have hlog : (2.72 : ℝ) < Real.log 19 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 19)]
    exact h19
  linarith

private lemma abs_F_poly_le_two_tau_factorial {b : ℕ} (hb : 2 ≤ b) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ20 : τ ≤ 1 / 20) :
    |F_poly b τ| ≤ 2 * τ * ((b - 1).factorial : ℝ) := by
  have h5 := prove_claim_5 b (by omega) τ hτ0.le (by linarith)
  have h1m : 0 < 1 - τ := by linarith
  have hratio : τ / (1 - τ) ≤ 2 * τ := by
    rw [div_le_iff₀ h1m]; nlinarith
  by_cases hreg : τ / (1 - τ) ≤ Real.exp (1 - (b : ℝ))
  · have hle := h5.1 hreg
    have hfac : (1 : ℝ) ≤ ((b - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (b - 1)
    nlinarith
  · push Not at hreg
    have hle := h5.2 hreg
    set L : ℝ := Real.log ((1 - τ) / τ)
    have h19 : (19 : ℝ) ≤ (1 - τ) / τ := by
      rw [le_div_iff₀ hτ0]; linarith
    have hL_gt_e : Real.exp 1 < L :=
      lt_of_lt_of_le log_nineteen_gt_exp_one (Real.log_le_log (by norm_num) h19)
    have hL_pos : 0 < L := lt_trans (Real.exp_pos 1) hL_gt_e
    have hlogL : 1 < Real.log L := by
      rw [Real.lt_log_iff_exp_lt hL_pos]
      exact hL_gt_e
    have hb1_gt_L : L < (b : ℝ) - 1 := by
      have h1 : Real.exp (-(L)) = τ / (1 - τ) := by
        rw [Real.exp_neg, Real.exp_log (div_pos h1m hτ0), inv_div]
      rw [← h1] at hreg
      have h2 := Real.exp_lt_exp.mp hreg
      linarith
    have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := lt_trans hL_pos hb1_gt_L
    have hfac_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have hsplit : Real.exp (((b : ℝ) - 1) * (Real.log ((b : ℝ) - 1) - Real.log L - 1)) =
        (((b - 1 : ℕ) : ℝ) / Real.exp 1) ^ (b - 1) * Real.exp (-(((b : ℝ) - 1) * Real.log L)) := by
      have hpow : (((b - 1 : ℕ) : ℝ) / Real.exp 1) ^ (b - 1) =
          Real.exp (((b : ℝ) - 1) * (Real.log ((b : ℝ) - 1) - 1)) := by
        rw [← hfac_cast, Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hfac_cast.symm ▸ hb1_pos)]
      rw [hpow, ← Real.exp_add]
      congr 1; ring
    have hL_exp : Real.exp (-(((b : ℝ) - 1) * Real.log L)) ≤ 2 * τ := by
      have h1 : L ≤ ((b : ℝ) - 1) * Real.log L := by nlinarith
      calc Real.exp (-(((b : ℝ) - 1) * Real.log L))
          ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
        _ = τ / (1 - τ) := by rw [Real.exp_neg, Real.exp_log (div_pos h1m hτ0), inv_div]
        _ ≤ 2 * τ := hratio
    have hfac_le := pow_div_exp_le_factorial (b - 1)
    have hpow_nonneg : 0 ≤ (((b - 1 : ℕ) : ℝ) / Real.exp 1) ^ (b - 1) := by positivity
    calc |F_poly b τ|
        ≤ Real.exp (((b : ℝ) - 1) * (Real.log ((b : ℝ) - 1) - Real.log L - 1)) := hle
      _ = (((b - 1 : ℕ) : ℝ) / Real.exp 1) ^ (b - 1) * Real.exp (-(((b : ℝ) - 1) * Real.log L)) :=
          hsplit
      _ ≤ ((b - 1).factorial : ℝ) * (2 * τ) :=
          mul_le_mul hfac_le hL_exp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = 2 * τ * ((b - 1).factorial : ℝ) := by ring

-- ============================================================
-- Part 4: Setoid Restriction, Stirling Count & Derangement Weight Bound
-- ============================================================

private lemma mem_blocks_auditBlock {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (a : A) : auditBlock r a ∈ blocks r :=
  (audit_mem_blocks r _).mpr ⟨a, rfl⟩

private lemma block_eq_auditBlock {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) {B : Finset A} (hB : B ∈ blocks r) {a : A} (ha : a ∈ B) :
    B = auditBlock r a := by
  obtain ⟨b, rfl⟩ := (audit_mem_blocks r B).mp hB
  have hba : r.r b a := (Finset.mem_filter.mp ha).2
  ext x
  simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hbx => r.trans (r.symm hba) hbx, fun hax => r.trans hba hax⟩

private lemma setoid_blocks_sum_card {A : Type*} [Fintype A] [DecidableEq A] (r : Setoid A) :
    (∑ B ∈ blocks r, B.card) = Fintype.card A := by
  have hpart : (blocks r).biUnion id = Finset.univ := by
    ext a
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨auditBlock r a, mem_blocks_auditBlock r a, by simp [auditBlock]⟩
  have hdisj : (blocks r : Set (Finset A)).PairwiseDisjoint id := by
    intro B1 hB1 B2 hB2 hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext a
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    rintro ⟨ha1, ha2⟩
    have h1 := block_eq_auditBlock r hB1 ha1
    have h2 := block_eq_auditBlock r hB2 ha2
    exact hne (h1.trans h2.symm)
  have hcard := Finset.card_biUnion hdisj
  rw [hpart, Finset.card_univ] at hcard
  exact hcard.symm

private lemma setoid_block_nonempty {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) {B : Finset A} (hB : B ∈ blocks r) : B.Nonempty := by
  unfold blocks at hB
  rw [Finset.mem_image] at hB
  rcases hB with ⟨a, _, rfl⟩
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, r.refl a⟩⟩

private def extendSetoidSingleton {m : ℕ} (r : Setoid (Fin m)) : Setoid (Fin (m + 1)) where
  r x y :=
    if hx : x = Fin.last m then y = Fin.last m
    else if hy : y = Fin.last m then False
    else r.r (x.castPred hx) (y.castPred hy)
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
    · by_cases hx : x = Fin.last m <;> simp [hx]
    · by_cases hx : x = Fin.last m <;> by_cases hy : y = Fin.last m <;>
        simp [hx, hy] at h ⊢
      exact r.symm h
    · by_cases hx : x = Fin.last m <;> by_cases hy : y = Fin.last m <;>
        by_cases hz : z = Fin.last m <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact r.trans h1 h2

private def extendSetoidJoin {m : ℕ} (r : Setoid (Fin m)) (B : Finset (Fin m))
    (hB : B ∈ blocks r) : Setoid (Fin (m + 1)) where
  r x y :=
    if hx : x = Fin.last m then
      if hy : y = Fin.last m then True else y.castPred hy ∈ B
    else if hy : y = Fin.last m then
      x.castPred hx ∈ B
    else
      r.r (x.castPred hx) (y.castPred hy)
  iseqv := by
    have hBmem : ∀ a b : Fin m, a ∈ B → (r.r a b ↔ b ∈ B) := by
      intro a b ha
      have hBeq := block_eq_auditBlock r hB ha
      rw [hBeq]
      simp [auditBlock]
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
    · by_cases hx : x = Fin.last m <;> simp [hx]
    · by_cases hx : x = Fin.last m <;> by_cases hy : y = Fin.last m <;> simp [hx, hy] at h ⊢
      · exact h
      · exact h
      · exact r.symm h
    · by_cases hx : x = Fin.last m <;> by_cases hy : y = Fin.last m <;>
        by_cases hz : z = Fin.last m <;> simp [hx, hy, hz] at h1 h2 ⊢
      · exact h2
      · exact (hBmem _ _ h1).mp h2
      · exact h1
      · have hBeq := block_eq_auditBlock r hB h1
        rw [hBeq] at h2
        exact (Finset.mem_filter.mp h2).2
      · exact (hBmem _ _ h2).mp (r.symm h1)
      · exact r.trans h1 h2

private lemma extendSetoidSingleton_rel {m : ℕ} (r : Setoid (Fin m)) (x y : Fin (m + 1)) :
    (extendSetoidSingleton r).r x y ↔
      if hx : x = Fin.last m then y = Fin.last m
      else if hy : y = Fin.last m then False
      else r.r (x.castPred hx) (y.castPred hy) := Iff.rfl

private lemma extendSetoidJoin_rel {m : ℕ} (r : Setoid (Fin m)) (B : Finset (Fin m))
    (hB : B ∈ blocks r) (x y : Fin (m + 1)) :
    (extendSetoidJoin r B hB).r x y ↔
      if hx : x = Fin.last m then
        if hy : y = Fin.last m then True else y.castPred hy ∈ B
      else if hy : y = Fin.last m then
        x.castPred hx ∈ B
      else
        r.r (x.castPred hx) (y.castPred hy) := Iff.rfl

private def restrictLast {m : ℕ} (r : Setoid (Fin (m + 1))) : Setoid (Fin m) :=
  Setoid.comap Fin.castSucc r

private lemma restrictLast_rel {m : ℕ} (r : Setoid (Fin (m + 1))) (a b : Fin m) :
    (restrictLast r).r a b ↔ r.r a.castSucc b.castSucc := Iff.rfl

private lemma restrictLast_blocks_of_singleton {m : ℕ} (r : Setoid (Fin (m + 1)))
    (hsing : auditBlock r (Fin.last m) = {Fin.last m}) :
    r = extendSetoidSingleton (restrictLast r) ∧
    blocks r = insert {Fin.last m} ((blocks (restrictLast r)).image (Finset.image Fin.castSucc)) := by
  have hnot_rel : ∀ x : Fin m, ¬ r.r (Fin.last m) x.castSucc := by
    intro x hrel
    have hmem : x.castSucc ∈ auditBlock r (Fin.last m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩
    rw [hsing, Finset.mem_singleton] at hmem
    exact Fin.castSucc_ne_last x hmem
  have heq : r = extendSetoidSingleton (restrictLast r) := by
    ext x y
    simp only [extendSetoidSingleton_rel, restrictLast_rel]
    by_cases hx : x = Fin.last m
    · subst hx
      simp only [↓reduceDIte]
      constructor
      · intro hrel
        have hmem : y ∈ auditBlock r (Fin.last m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩
        rwa [hsing, Finset.mem_singleton] at hmem
      · rintro rfl; exact r.refl _
    · simp only [hx, ↓reduceDIte]
      by_cases hy : y = Fin.last m
      · subst hy
        simp only [↓reduceDIte, iff_false]
        intro hrel
        have h1 : x = (x.castPred hx).castSucc := (Fin.castSucc_castPred x hx).symm
        rw [h1] at hrel
        exact hnot_rel _ (r.symm hrel)
      · simp only [hy, ↓reduceDIte]
        rw [Fin.castSucc_castPred x hx, Fin.castSucc_castPred y hy]
  refine ⟨heq, ?_⟩
  ext C
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hC
    obtain ⟨x, hxC⟩ := setoid_block_nonempty r hC
    have hCeq := block_eq_auditBlock r hC hxC
    by_cases hx : x = Fin.last m
    · left; rw [hCeq, hx, hsing]
    · right
      refine ⟨auditBlock (restrictLast r) (x.castPred hx), mem_blocks_auditBlock _ _, ?_⟩
      rw [hCeq]
      ext z
      simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
        restrictLast_rel]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [Fin.castSucc_castPred x hx] at hw
      · intro hxz
        have hz : z ≠ Fin.last m := by
          intro hzlast; subst hzlast
          have h1 : x = (x.castPred hx).castSucc := (Fin.castSucc_castPred x hx).symm
          rw [h1] at hxz
          exact hnot_rel _ (r.symm hxz)
        refine ⟨z.castPred hz, ?_, Fin.castSucc_castPred z hz⟩
        rwa [Fin.castSucc_castPred x hx, Fin.castSucc_castPred z hz]
  · rintro (rfl | ⟨B, hB, rfl⟩)
    · rw [← hsing]; exact mem_blocks_auditBlock r (Fin.last m)
    · obtain ⟨a, haB⟩ := setoid_block_nonempty _ hB
      have hBeq := block_eq_auditBlock _ hB haB
      have hEq : B.image Fin.castSucc = auditBlock r a.castSucc := by
        rw [hBeq]
        ext z
        simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
          restrictLast_rel]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro haz
          have hz : z ≠ Fin.last m := by
            intro hzlast; subst hzlast; exact hnot_rel a (r.symm haz)
          refine ⟨z.castPred hz, ?_, Fin.castSucc_castPred z hz⟩
          rwa [Fin.castSucc_castPred z hz]
      rw [hEq]
      exact mem_blocks_auditBlock r a.castSucc

private lemma restrictLast_blocks_of_nonsingleton {m : ℕ} (r : Setoid (Fin (m + 1)))
    (hnonsing : 2 ≤ (auditBlock r (Fin.last m)).card) :
    let B0 : Finset (Fin m) := (auditBlock r (Fin.last m)).preimage Fin.castSucc
      (Set.injOn_of_injective (Fin.castSucc_injective m))
    B0 ∈ blocks (restrictLast r) ∧
    r = extendSetoidJoin (restrictLast r) B0 (by
      have ⟨x, hx, hxne⟩ : ∃ x ∈ auditBlock r (Fin.last m), x ≠ Fin.last m := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (auditBlock r (Fin.last m)).card)
        by_cases ha' : a = Fin.last m
        · exact ⟨b, hb, fun hb' => hab (ha'.trans hb'.symm)⟩
        · exact ⟨a, ha, ha'⟩
      have hBeq : B0 = auditBlock (restrictLast r) (x.castPred hxne) := by
        ext w
        simp only [B0, Finset.mem_preimage, auditBlock, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hxrel : r.r (Fin.last m) x := (Finset.mem_filter.mp hx).2
        exact ⟨fun h => r.trans (r.symm hxrel) h, fun h => r.trans hxrel h⟩
      rw [hBeq]; exact mem_blocks_auditBlock _ _) ∧
    blocks r = ((blocks (restrictLast r)).image (fun B =>
      if B = B0 then insert (Fin.last m) (B.image Fin.castSucc) else B.image Fin.castSucc)) := by
  intro B0
  have hex : ∃ x ∈ auditBlock r (Fin.last m), x ≠ Fin.last m := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (auditBlock r (Fin.last m)).card)
    by_cases ha' : a = Fin.last m
    · exact ⟨b, hb, fun hb' => hab (ha'.trans hb'.symm)⟩
    · exact ⟨a, ha, ha'⟩
  obtain ⟨x0, hx0, hx0ne⟩ := hex
  have hB0_eq : B0 = auditBlock (restrictLast r) (x0.castPred hx0ne) := by
    ext w
    simp only [B0, Finset.mem_preimage, auditBlock, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hxrel : r.r (Fin.last m) x0 := (Finset.mem_filter.mp hx0).2
    exact ⟨fun h => r.trans (r.symm hxrel) h, fun h => r.trans hxrel h⟩
  have hB0_mem : B0 ∈ blocks (restrictLast r) := hB0_eq ▸ mem_blocks_auditBlock _ _
  have hr_eq : r = extendSetoidJoin (restrictLast r) B0 hB0_mem := by
    ext x y
    simp only [extendSetoidJoin_rel, restrictLast_rel]
    by_cases hx : x = Fin.last m
    · subst hx
      simp only [↓reduceDIte]
      by_cases hy : y = Fin.last m
      · subst hy; simp
      · simp only [hy, ↓reduceDIte, B0, Finset.mem_preimage, auditBlock, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.castSucc_castPred]
    · simp only [hx, ↓reduceDIte]
      by_cases hy : y = Fin.last m
      · subst hy
        simp only [↓reduceDIte, B0, Finset.mem_preimage, auditBlock, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.castSucc_castPred]
        exact ⟨fun h => r.symm h, fun h => r.symm h⟩
      · simp only [hy, ↓reduceDIte, Fin.castSucc_castPred]
  refine ⟨hB0_mem, hr_eq, ?_⟩
  ext C
  simp only [Finset.mem_image]
  constructor
  · intro hC
    obtain ⟨a, haC⟩ := setoid_block_nonempty r hC
    have hCeq := block_eq_auditBlock r hC haC
    by_cases hlast : Fin.last m ∈ C
    · refine ⟨B0, hB0_mem, ?_⟩
      simp only [↓reduceIte]
      have hCeq2 := block_eq_auditBlock r hC hlast
      rw [hCeq2]
      ext z
      simp only [Finset.mem_insert, Finset.mem_image, B0, Finset.mem_preimage, auditBlock,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact r.refl _
        · exact hw
      · intro hz
        by_cases hzl : z = Fin.last m
        · exact Or.inl hzl
        · exact Or.inr ⟨z.castPred hzl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred z hzl⟩
    · have ha_ne : a ≠ Fin.last m := fun h => hlast (h ▸ haC)
      set B := auditBlock (restrictLast r) (a.castPred ha_ne)
      have hB_ne : B ≠ B0 := by
        intro hEq
        have haB : a.castPred ha_ne ∈ B := by simp [B, auditBlock]
        rw [hEq] at haB
        have hrel : r.r (Fin.last m) a := by
          have := Finset.mem_preimage.mp haB
          rw [Fin.castSucc_castPred] at this
          exact (Finset.mem_filter.mp this).2
        have hmem : Fin.last m ∈ C := by
          rw [hCeq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.symm hrel⟩
        exact hlast hmem
      refine ⟨B, mem_blocks_auditBlock _ _, ?_⟩
      simp only [hB_ne, ↓reduceIte]
      rw [hCeq]
      ext z
      simp only [Finset.mem_image, B, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
        restrictLast_rel, Fin.castSucc_castPred]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro haz
        have hzl : z ≠ Fin.last m := fun h => hlast (hCeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ haz⟩)
        exact ⟨z.castPred hzl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred z hzl⟩
  · rintro ⟨B, hB, rfl⟩
    split_ifs with hEq
    · subst hEq
      have h1 : insert (Fin.last m) (B0.image Fin.castSucc) = auditBlock r (Fin.last m) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_image, B0, Finset.mem_preimage, auditBlock,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact r.refl _
          · exact hw
        · intro hz
          by_cases hzl : z = Fin.last m
          · exact Or.inl hzl
          · exact Or.inr ⟨z.castPred hzl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred z hzl⟩
      rw [h1]; exact mem_blocks_auditBlock r (Fin.last m)
    · obtain ⟨a, haB⟩ := setoid_block_nonempty _ hB
      have hBeq := block_eq_auditBlock _ hB haB
      have hnot_rel : ¬ r.r (Fin.last m) a.castSucc := by
        intro hrel
        have haB0 : a ∈ B0 := Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩)
        exact hEq ((block_eq_auditBlock _ hB haB).trans (block_eq_auditBlock _ hB0_mem haB0).symm)
      have h1 : B.image Fin.castSucc = auditBlock r a.castSucc := by
        rw [hBeq]
        ext z
        simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
          restrictLast_rel]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro haz
          have hzl : z ≠ Fin.last m := fun h => hnot_rel (r.symm (h ▸ haz))
          exact ⟨z.castPred hzl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred z hzl⟩
      rw [h1]; exact mem_blocks_auditBlock r a.castSucc

private lemma card_setoids_fin_eq_stirling (n k : ℕ) :
    ((Finset.univ : Finset (Setoid (Fin n))).filter (fun r => numClasses r = k)).card =
      Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have : Unique (Setoid (Fin 0)) := ⟨⟨⊥⟩, fun r => by ext x; exact Fin.elim0 x⟩
      have huniv : (Finset.univ : Finset (Setoid (Fin 0))).filter (fun r => numClasses r = 0) =
          Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        unfold numClasses blocks
        simp
      rw [huniv, Finset.card_univ, Fintype.card_unique]
      rfl
    | succ k =>
      have hemp : (Finset.univ : Finset (Setoid (Fin 0))).filter (fun r => numClasses r = k + 1) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        unfold numClasses blocks; simp
      rw [hemp, Finset.card_empty]
      rfl
  | succ m ih =>
    cases k with
    | zero =>
      have hemp : (Finset.univ : Finset (Setoid (Fin (m + 1)))).filter (fun r => numClasses r = 0) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hpos : 0 < numClasses r := Finset.card_pos.mpr ⟨_, mem_blocks_auditBlock r (Fin.last m)⟩
        omega
      rw [hemp, Finset.card_empty]
      rfl
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      set S := (Finset.univ : Finset (Setoid (Fin (m + 1)))).filter (fun r => numClasses r = k + 1)
      set S1 := S.filter (fun r => auditBlock r (Fin.last m) = {Fin.last m})
      set S2 := S.filter (fun r => auditBlock r (Fin.last m) ≠ {Fin.last m})
      have hsplit : S.card = S1.card + S2.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext r; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_iff_inter_eq_empty]
          ext r; simp only [S1, S2, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]; tauto
      have hS1 : S1.card = Nat.stirlingSecond m k := by
        rw [← ih k]
        apply Finset.card_bij (fun r _ => restrictLast r)
        · intro r hr
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have ⟨_, hbl⟩ := restrictLast_blocks_of_singleton r hr.2
          have hnotmem : {Fin.last m} ∉ (blocks (restrictLast r)).image (Finset.image Fin.castSucc) := by
            intro hmem
            rw [Finset.mem_image] at hmem
            rcases hmem with ⟨B, _, hBeq⟩
            have hlast : Fin.last m ∈ B.image Fin.castSucc := hBeq.symm ▸ Finset.mem_singleton_self _
            rw [Finset.mem_image] at hlast
            rcases hlast with ⟨w, _, hw⟩
            exact Fin.castSucc_ne_last w hw
          have hcard : numClasses r = numClasses (restrictLast r) + 1 := by
            unfold numClasses
            rw [hbl, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _
              (Finset.image_injective (Fin.castSucc_injective m))]
          omega
        · intro r1 hr1 r2 hr2 heq
          have h1 := (restrictLast_blocks_of_singleton r1 (Finset.mem_filter.mp hr1).2).1
          have h2 := (restrictLast_blocks_of_singleton r2 (Finset.mem_filter.mp hr2).2).1
          rw [h1, h2, heq]
        · intro r0 hr0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr0
          refine ⟨extendSetoidSingleton r0, ?_, ?_⟩
          · have hsing : auditBlock (extendSetoidSingleton r0) (Fin.last m) = {Fin.last m} := by
              ext z; simp [auditBlock, extendSetoidSingleton_rel]
            have hres : restrictLast (extendSetoidSingleton r0) = r0 := by
              ext a b
              simp only [restrictLast_rel, extendSetoidSingleton_rel, Fin.castSucc_ne_last,
                ↓reduceDIte, Fin.castPred_castSucc]
            have ⟨_, hbl⟩ := restrictLast_blocks_of_singleton (extendSetoidSingleton r0) hsing
            have hnotmem : {Fin.last m} ∉ (blocks r0).image (Finset.image Fin.castSucc) := by
              intro hmem
              rw [Finset.mem_image] at hmem
              rcases hmem with ⟨B, _, hBeq⟩
              have hlast : Fin.last m ∈ B.image Fin.castSucc := hBeq.symm ▸ Finset.mem_singleton_self _
              rw [Finset.mem_image] at hlast
              rcases hlast with ⟨w, _, hw⟩
              exact Fin.castSucc_ne_last w hw
            have hnc : numClasses (extendSetoidSingleton r0) = k + 1 := by
              unfold numClasses
              rw [hbl, hres, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _
                (Finset.image_injective (Fin.castSucc_injective m))]
              exact congrArg (· + 1) hr0
            simp [S1, S, hnc, hsing]
          · ext a b
            simp only [restrictLast_rel, extendSetoidSingleton_rel, Fin.castSucc_ne_last,
              ↓reduceDIte, Fin.castPred_castSucc]
      have hS2 : S2.card = (k + 1) * Nat.stirlingSecond m (k + 1) := by
        set T0 := (Finset.univ : Finset (Setoid (Fin m))).filter (fun r => numClasses r = k + 1)
        set Pairs := T0.sigma (fun r => blocks r)
        have hPairs_card : Pairs.card = (k + 1) * Nat.stirlingSecond m (k + 1) := by
          rw [Finset.card_sigma, ← ih (k + 1)]
          calc ∑ r ∈ T0, (blocks r).card = ∑ _r ∈ T0, (k + 1) :=
                Finset.sum_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2)
            _ = (k + 1) * T0.card := by simp [mul_comm]
        rw [← hPairs_card]
        apply Finset.card_bij (fun r _ =>
          ⟨restrictLast r, (auditBlock r (Fin.last m)).preimage Fin.castSucc
            (Set.injOn_of_injective (Fin.castSucc_injective m))⟩)
        · intro r hr
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hge2 : 2 ≤ (auditBlock r (Fin.last m)).card := by
            have hmem : Fin.last m ∈ auditBlock r (Fin.last m) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.refl _⟩
            by_contra hlt
            have hle1 : (auditBlock r (Fin.last m)).card ≤ 1 := by omega
            have hcard1 : (auditBlock r (Fin.last m)).card = 1 :=
              le_antisymm hle1 (Finset.card_pos.mpr ⟨_, hmem⟩)
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
            rw [ha, Finset.mem_singleton] at hmem
            exact hr.2 (ha.trans (by rw [hmem]))
          have ⟨hB0_mem, _, hbl⟩ := restrictLast_blocks_of_nonsingleton r hge2
          have hinj : Function.Injective (fun B : Finset (Fin m) =>
              if B = (auditBlock r (Fin.last m)).preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective m))
              then insert (Fin.last m) (B.image Fin.castSucc)
              else B.image Fin.castSucc) := by
            intro B1 B2 heq
            dsimp only at heq
            split_ifs at heq with h1 h2 h2
            · exact h1.trans h2.symm
            · exfalso
              have hmem : Fin.last m ∈ B2.image Fin.castSucc := heq ▸ Finset.mem_insert_self _ _
              rw [Finset.mem_image] at hmem
              rcases hmem with ⟨w, _, hw⟩
              exact Fin.castSucc_ne_last w hw
            · exfalso
              have hmem : Fin.last m ∈ B1.image Fin.castSucc := heq.symm ▸ Finset.mem_insert_self _ _
              rw [Finset.mem_image] at hmem
              rcases hmem with ⟨w, _, hw⟩
              exact Fin.castSucc_ne_last w hw
            · exact Finset.image_injective (Fin.castSucc_injective m) heq
          have hnc : numClasses (restrictLast r) = k + 1 := by
            have h := hr.1
            unfold numClasses at h ⊢
            rw [hbl, Finset.card_image_of_injective _ hinj] at h
            exact h
          simp [Pairs, T0, hnc, hB0_mem]
        · intro r1 hr1 r2 hr2 heq
          have hge1 : 2 ≤ (auditBlock r1 (Fin.last m)).card := by
            have hmem : Fin.last m ∈ auditBlock r1 (Fin.last m) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1.refl _⟩
            by_contra hlt
            have hcard1 : (auditBlock r1 (Fin.last m)).card = 1 :=
              le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hmem⟩)
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
            rw [ha, Finset.mem_singleton] at hmem
            exact (Finset.mem_filter.mp hr1).2 (ha.trans (by rw [hmem]))
          have hge2 : 2 ≤ (auditBlock r2 (Fin.last m)).card := by
            have hmem : Fin.last m ∈ auditBlock r2 (Fin.last m) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r2.refl _⟩
            by_contra hlt
            have hcard1 : (auditBlock r2 (Fin.last m)).card = 1 :=
              le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hmem⟩)
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
            rw [ha, Finset.mem_singleton] at hmem
            exact (Finset.mem_filter.mp hr2).2 (ha.trans (by rw [hmem]))
          have ⟨hB1, hr1_eq, _⟩ := restrictLast_blocks_of_nonsingleton r1 hge1
          have ⟨hB2, hr2_eq, _⟩ := restrictLast_blocks_of_nonsingleton r2 hge2
          have hfst : restrictLast r1 = restrictLast r2 := congrArg Sigma.fst heq
          have hsnd : (auditBlock r1 (Fin.last m)).preimage Fin.castSucc
              (Set.injOn_of_injective (Fin.castSucc_injective m)) =
              (auditBlock r2 (Fin.last m)).preimage Fin.castSucc
              (Set.injOn_of_injective (Fin.castSucc_injective m)) := by
            exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          rw [hr1_eq, hr2_eq]
          ext x y
          change (extendSetoidJoin _ _ hB1).r x y ↔ (extendSetoidJoin _ _ hB2).r x y
          simp only [extendSetoidJoin_rel, hsnd]
          rw [hfst]
        · rintro ⟨r0, B0⟩ hpair
          simp only [Pairs, T0, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
          obtain ⟨hr0, hB0⟩ := hpair
          refine ⟨extendSetoidJoin r0 B0 hB0, ?_, ?_⟩
          · have hres : restrictLast (extendSetoidJoin r0 B0 hB0) = r0 := by
              ext a b
              simp only [restrictLast_rel, extendSetoidJoin_rel, Fin.castSucc_ne_last,
                ↓reduceDIte, Fin.castPred_castSucc]
            have hpre : (auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last m)).preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective m)) = B0 := by
              ext w
              simp [auditBlock, extendSetoidJoin_rel, Fin.castSucc_ne_last, Fin.castPred_castSucc]
            obtain ⟨a0, ha0⟩ := setoid_block_nonempty r0 hB0
            have hge2 : 2 ≤ (auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last m)).card := by
              have hsub : {Fin.last m, a0.castSucc} ⊆ auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last m) := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · simp [auditBlock, extendSetoidJoin_rel]
                · simp [auditBlock, extendSetoidJoin_rel, Fin.castSucc_ne_last, Fin.castPred_castSucc, ha0]
              calc 2 = ({Fin.last m, a0.castSucc} : Finset (Fin (m + 1))).card :=
                    (Finset.card_pair (Fin.castSucc_ne_last a0).symm).symm
                _ ≤ _ := Finset.card_le_card hsub
            have hne_sing : auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last m) ≠ {Fin.last m} := by
              intro hEq; rw [hEq, Finset.card_singleton] at hge2; omega
            have ⟨_, _, hbl⟩ := restrictLast_blocks_of_nonsingleton (extendSetoidJoin r0 B0 hB0) hge2
            have hinj : Function.Injective (fun B : Finset (Fin m) =>
                if B = B0 then insert (Fin.last m) (B.image Fin.castSucc) else B.image Fin.castSucc) := by
              intro B1 B2 heq
              dsimp only at heq
              split_ifs at heq with h1 h2 h2
              · exact h1.trans h2.symm
              · exfalso
                have hmem : Fin.last m ∈ B2.image Fin.castSucc := heq ▸ Finset.mem_insert_self _ _
                rw [Finset.mem_image] at hmem
                rcases hmem with ⟨w, _, hw⟩
                exact Fin.castSucc_ne_last w hw
              · exfalso
                have hmem : Fin.last m ∈ B1.image Fin.castSucc := heq.symm ▸ Finset.mem_insert_self _ _
                rw [Finset.mem_image] at hmem
                rcases hmem with ⟨w, _, hw⟩
                exact Fin.castSucc_ne_last w hw
              · exact Finset.image_injective (Fin.castSucc_injective m) heq
            have hnc : numClasses (extendSetoidJoin r0 B0 hB0) = k + 1 := by
              unfold numClasses
              rw [hbl, hres, hpre, Finset.card_image_of_injective _ hinj]
              exact hr0
            simp [S2, S, hnc, hne_sing]
          · apply Sigma.ext
            · ext a b
              simp only [restrictLast_rel, extendSetoidJoin_rel, Fin.castSucc_ne_last,
                ↓reduceDIte, Fin.castPred_castSucc]
            · apply heq_of_eq
              ext w
              simp [auditBlock, extendSetoidJoin_rel, Fin.castSucc_ne_last, Fin.castPred_castSucc]
      rw [hsplit, hS1, hS2]
      ring

-- Derangement-cycle weight bound: sum over partitions of Fin m into b blocks of size >= 2
private lemma sum_derangement_weight_le (m b : ℕ) :
    (∑ r ∈ (Finset.univ : Finset (Setoid (Fin m))).filter
        (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card),
      ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) ≤
    (2 * m : ℝ) ^ (m - b) := by
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    rcases m with _ | m
    · by_cases hb : b = 0
      · subst hb
        have h1 : (Finset.univ : Finset (Setoid (Fin 0))).filter
            (fun r => numClasses r = 0 ∧ ∀ B ∈ blocks r, 2 ≤ B.card) = Finset.univ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨by unfold numClasses blocks; simp, fun B hB => ?_⟩
          unfold blocks at hB; simp at hB
        rw [h1]
        have : Unique (Setoid (Fin 0)) := ⟨⟨⊥⟩, fun r => by ext x; exact Fin.elim0 x⟩
        have hsum : (∑ r : Setoid (Fin 0), ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) = 1 := by
          have : ∀ r : Setoid (Fin 0), (∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) = 1 := by
            intro r; unfold blocks; simp
          simp_rw [this]
          simp
        rw [hsum]; simp
      · have hemp : (Finset.univ : Finset (Setoid (Fin 0))).filter
            (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hb (by unfold numClasses blocks at h; simpa using h.1.symm)
        rw [hemp, Finset.sum_empty]
        positivity
    · rcases m with _ | m
      · have hemp : (Finset.univ : Finset (Setoid (Fin 1))).filter
            (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, hge⟩
          have h1 := hge (auditBlock r 0) (mem_blocks_auditBlock r 0)
          have hle : (auditBlock r 0).card ≤ 1 := by
            calc (auditBlock r 0).card ≤ (Finset.univ : Finset (Fin 1)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = 1 := by simp
          omega
        rw [hemp, Finset.sum_empty]
        positivity
      · -- m + 2 elements (m ≥ 0)
        set D := (Finset.univ : Finset (Setoid (Fin (m + 2)))).filter
          (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card)
        set D1 := D.filter (fun r => 3 ≤ (auditBlock r (Fin.last (m + 1))).card)
        set D2 := D.filter (fun r => (auditBlock r (Fin.last (m + 1))).card = 2)
        have hpart : D = D1 ∪ D2 := by
          ext r
          simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hr
            have hge2 := (Finset.mem_filter.mp hr).2.2 _ (mem_blocks_auditBlock r (Fin.last (m + 1)))
            by_cases h3 : 3 ≤ (auditBlock r (Fin.last (m + 1))).card
            · exact Or.inl ⟨hr, h3⟩
            · exact Or.inr ⟨hr, by omega⟩
          · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
        have hdisj : Disjoint D1 D2 := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          ext r; simp only [D1, D2, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
          omega
        rw [hpart, Finset.sum_union hdisj]
        -- If D is empty, bound is trivial; otherwise 1 ≤ b and 2 * b ≤ m + 2, so b ≤ m + 1
        by_cases hb_range : b = 0 ∨ m + 1 < b
        · have hD_empty : ∀ r ∈ D1 ∪ D2, False := by
            intro r hr
            rw [← hpart] at hr
            have ⟨hnc, hge2⟩ := (Finset.mem_filter.mp hr).2
            rcases hb_range with rfl | hgt
            · have hpos : 0 < numClasses r := Finset.card_pos.mpr ⟨_, mem_blocks_auditBlock r 0⟩
              omega
            · have hsum := setoid_blocks_sum_card r
              have hge : 2 * (blocks r).card ≤ ∑ B ∈ blocks r, B.card := by
                calc 2 * (blocks r).card = ∑ _B ∈ blocks r, 2 := by simp [mul_comm]
                  _ ≤ ∑ B ∈ blocks r, B.card := Finset.sum_le_sum (fun B hB => hge2 B hB)
              rw [hsum, Fintype.card_fin] at hge
              unfold numClasses at hnc
              omega
          have h1 : D1 = ∅ := Finset.eq_empty_of_forall_notMem (fun r hr => hD_empty r (Finset.mem_union_left _ hr))
          have h2 : D2 = ∅ := Finset.eq_empty_of_forall_notMem (fun r hr => hD_empty r (Finset.mem_union_right _ hr))
          rw [h1, h2, Finset.sum_empty, add_zero]
          positivity
        · push Not at hb_range
          obtain ⟨hb_ne, hb_le⟩ := hb_range
          have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb_ne
          -- Bound D1 by (m + 1) * sum_{r0 ∈ D'(m+1, b)} weight(r0)
          set D' := (Finset.univ : Finset (Setoid (Fin (m + 1)))).filter
            (fun r0 => numClasses r0 = b ∧ ∀ B ∈ blocks r0, 2 ≤ B.card)
          have hD1_le : (∑ r ∈ D1, ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) * ∑ r0 ∈ D', ∏ B ∈ blocks r0, ((B.card - 1).factorial : ℝ) := by
            set Pairs := D'.sigma (fun r0 => blocks r0)
            have hPairs_eq : (∑ p ∈ Pairs, (p.2.card : ℝ) * ∏ B ∈ blocks p.1, ((B.card - 1).factorial : ℝ)) =
                ((m + 1 : ℕ) : ℝ) * ∑ r0 ∈ D', ∏ B ∈ blocks r0, ((B.card - 1).factorial : ℝ) := by
              rw [Finset.sum_sigma, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r0 _
              dsimp only
              rw [← Finset.sum_mul]
              congr 1
              have hs := setoid_blocks_sum_card r0
              rw [Fintype.card_fin] at hs
              exact_mod_cast hs
            rw [← hPairs_eq]
            apply le_of_eq
            apply Finset.sum_bij (fun r _ =>
              ⟨restrictLast r, (auditBlock r (Fin.last (m + 1))).preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective (m + 1)))⟩)
            · intro r hr
              simp only [D1, D, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              have ⟨hB0_mem, _, hbl⟩ := restrictLast_blocks_of_nonsingleton r (by omega)
              set B0 := (auditBlock r (Fin.last (m + 1))).preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective (m + 1)))
              have hinj : Function.Injective (fun B : Finset (Fin (m + 1)) =>
                  if B = B0 then insert (Fin.last (m + 1)) (B.image Fin.castSucc) else B.image Fin.castSucc) := by
                intro B1 B2 heq
                dsimp only at heq
                split_ifs at heq with h1 h2 h2
                · exact h1.trans h2.symm
                · exfalso
                  have hmem : Fin.last (m + 1) ∈ B2.image Fin.castSucc := heq ▸ Finset.mem_insert_self _ _
                  rw [Finset.mem_image] at hmem; rcases hmem with ⟨w, _, hw⟩
                  exact Fin.castSucc_ne_last w hw
                · exfalso
                  have hmem : Fin.last (m + 1) ∈ B1.image Fin.castSucc := heq.symm ▸ Finset.mem_insert_self _ _
                  rw [Finset.mem_image] at hmem; rcases hmem with ⟨w, _, hw⟩
                  exact Fin.castSucc_ne_last w hw
                · exact Finset.image_injective (Fin.castSucc_injective (m + 1)) heq
              have hnc : numClasses (restrictLast r) = b := by
                have h := hr.1.1; unfold numClasses at h ⊢
                rwa [hbl, Finset.card_image_of_injective _ hinj] at h
              have hge2 : ∀ B ∈ blocks (restrictLast r), 2 ≤ B.card := by
                intro B hB
                have hmem_r : (if B = B0 then insert (Fin.last (m + 1)) (B.image Fin.castSucc)
                    else B.image Fin.castSucc) ∈ blocks r := by
                  rw [hbl]; exact Finset.mem_image_of_mem _ hB
                by_cases hEq : B = B0
                · subst hEq
                  have h1 : insert (Fin.last (m + 1)) (B0.image Fin.castSucc) = auditBlock r (Fin.last (m + 1)) := by
                    ext z
                    simp only [Finset.mem_insert, Finset.mem_image, B0, Finset.mem_preimage, auditBlock,
                      Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · rintro (rfl | ⟨w, hw, rfl⟩)
                      · exact r.refl _
                      · exact hw
                    · intro hz
                      by_cases hzl : z = Fin.last (m + 1)
                      · exact Or.inl hzl
                      · exact Or.inr ⟨z.castPred hzl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred z hzl⟩
                  have hnot : Fin.last (m + 1) ∉ B0.image Fin.castSucc := by
                    intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨w, _, hw⟩
                    exact Fin.castSucc_ne_last w hw
                  have hc : (auditBlock r (Fin.last (m + 1))).card = B0.card + 1 := by
                    rw [← h1, Finset.card_insert_of_notMem hnot,
                      Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1))]
                  omega
                · simp only [hEq, ↓reduceIte] at hmem_r
                  have hc := hr.1.2 _ hmem_r
                  rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1))] at hc
              exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hge2⟩, hB0_mem⟩
            · intro r1 hr1 r2 hr2 heq
              have hge1 : 2 ≤ (auditBlock r1 (Fin.last (m + 1))).card := by
                have := (Finset.mem_filter.mp hr1).2; omega
              have hge2 : 2 ≤ (auditBlock r2 (Fin.last (m + 1))).card := by
                have := (Finset.mem_filter.mp hr2).2; omega
              have ⟨hB1, hr1_eq, _⟩ := restrictLast_blocks_of_nonsingleton r1 hge1
              have ⟨hB2, hr2_eq, _⟩ := restrictLast_blocks_of_nonsingleton r2 hge2
              have hfst : restrictLast r1 = restrictLast r2 := congrArg Sigma.fst heq
              have hsnd : (auditBlock r1 (Fin.last (m + 1))).preimage Fin.castSucc
                  (Set.injOn_of_injective (Fin.castSucc_injective (m + 1))) =
                  (auditBlock r2 (Fin.last (m + 1))).preimage Fin.castSucc
                  (Set.injOn_of_injective (Fin.castSucc_injective (m + 1))) :=
                eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              rw [hr1_eq, hr2_eq]
              ext x y
              change (extendSetoidJoin _ _ hB1).r x y ↔ (extendSetoidJoin _ _ hB2).r x y
              simp only [extendSetoidJoin_rel, hsnd]
              rw [hfst]
            · rintro ⟨r0, B0⟩ hpair
              simp only [Pairs, D', Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
              obtain ⟨⟨hr0nc, hr0ge2⟩, hB0⟩ := hpair
              refine ⟨extendSetoidJoin r0 B0 hB0, ?_, ?_⟩
              · have hres : restrictLast (extendSetoidJoin r0 B0 hB0) = r0 := by
                  ext a b
                  simp only [restrictLast_rel, extendSetoidJoin_rel, Fin.castSucc_ne_last,
                    ↓reduceDIte, Fin.castPred_castSucc]
                have hpre : (auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last (m + 1))).preimage Fin.castSucc
                    (Set.injOn_of_injective (Fin.castSucc_injective (m + 1))) = B0 := by
                  ext w
                  simp only [Finset.mem_preimage, auditBlock, Finset.mem_filter, Finset.mem_univ,
                    true_and, extendSetoidJoin_rel, ↓reduceDIte, Fin.castSucc_ne_last,
                    Fin.castPred_castSucc]
                have hbl_last : auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last (m + 1)) =
                    insert (Fin.last (m + 1)) (B0.image Fin.castSucc) := by
                  ext z
                  simp only [auditBlock, extendSetoidJoin_rel, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_image, ↓reduceDIte]
                  by_cases hz : z = Fin.last (m + 1)
                  · subst hz; simp
                  · simp only [hz, ↓reduceDIte, false_or]
                    constructor
                    · intro hmem; exact ⟨z.castPred hz, hmem, Fin.castSucc_castPred z hz⟩
                    · rintro ⟨w, hw, rfl⟩; simpa [Fin.castPred_castSucc] using hw
                have hnot : Fin.last (m + 1) ∉ B0.image Fin.castSucc := by
                  intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨w, _, hw⟩
                  exact Fin.castSucc_ne_last w hw
                have hcard_last : (auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last (m + 1))).card =
                    B0.card + 1 := by
                  rw [hbl_last, Finset.card_insert_of_notMem hnot,
                    Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1))]
                have hge3 : 3 ≤ (auditBlock (extendSetoidJoin r0 B0 hB0) (Fin.last (m + 1))).card := by
                  have := hr0ge2 B0 hB0; omega
                have ⟨_, _, hbl⟩ := restrictLast_blocks_of_nonsingleton (extendSetoidJoin r0 B0 hB0) (by omega)
                have hinj : Function.Injective (fun B : Finset (Fin (m + 1)) =>
                    if B = B0 then insert (Fin.last (m + 1)) (B.image Fin.castSucc) else B.image Fin.castSucc) := by
                  intro B1 B2 heq
                  dsimp only at heq
                  split_ifs at heq with h1 h2 h2
                  · exact h1.trans h2.symm
                  · exfalso
                    have hmem : Fin.last (m + 1) ∈ B2.image Fin.castSucc := heq ▸ Finset.mem_insert_self _ _
                    rw [Finset.mem_image] at hmem; rcases hmem with ⟨w, _, hw⟩
                    exact Fin.castSucc_ne_last w hw
                  · exfalso
                    have hmem : Fin.last (m + 1) ∈ B1.image Fin.castSucc := heq.symm ▸ Finset.mem_insert_self _ _
                    rw [Finset.mem_image] at hmem; rcases hmem with ⟨w, _, hw⟩
                    exact Fin.castSucc_ne_last w hw
                  · exact Finset.image_injective (Fin.castSucc_injective (m + 1)) heq
                have hnc : numClasses (extendSetoidJoin r0 B0 hB0) = b := by
                  unfold numClasses
                  rw [hbl, hres, hpre, Finset.card_image_of_injective _ hinj]
                  exact hr0nc
                have hge2_all : ∀ B ∈ blocks (extendSetoidJoin r0 B0 hB0), 2 ≤ B.card := by
                  intro B hB
                  rw [hbl, hres, hpre, Finset.mem_image] at hB
                  rcases hB with ⟨B', hB', rfl⟩
                  split_ifs with hEq
                  · subst hEq; rw [← hbl_last]; omega
                  · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1))]; exact hr0ge2 B' hB'
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hge2_all⟩, hge3⟩
              · apply Sigma.ext
                · ext a b
                  change (restrictLast (extendSetoidJoin r0 B0 hB0)).r a b ↔ r0.r a b
                  simp only [restrictLast_rel, extendSetoidJoin_rel, Fin.castSucc_ne_last,
                    ↓reduceDIte, Fin.castPred_castSucc]
                · apply heq_of_eq
                  ext w
                  simp only [Finset.mem_preimage, auditBlock, Finset.mem_filter, Finset.mem_univ,
                    true_and, extendSetoidJoin_rel, ↓reduceDIte, Fin.castSucc_ne_last,
                    Fin.castPred_castSucc]
            · intro r hr
              have hge3 : 3 ≤ (auditBlock r (Fin.last (m + 1))).card := (Finset.mem_filter.mp hr).2
              have ⟨hB0_mem, _, hbl⟩ := restrictLast_blocks_of_nonsingleton r (by omega)
              set B0 := (auditBlock r (Fin.last (m + 1))).preimage Fin.castSucc
                (Set.injOn_of_injective (Fin.castSucc_injective (m + 1)))
              have hinj : Function.Injective (fun B : Finset (Fin (m + 1)) =>
                  if B = B0 then insert (Fin.last (m + 1)) (B.image Fin.castSucc) else B.image Fin.castSucc) := by
                intro B1 B2 heq
                dsimp only at heq
                split_ifs at heq with h1 h2 h2
                · exact h1.trans h2.symm
                · exfalso
                  have hmem : Fin.last (m + 1) ∈ B2.image Fin.castSucc := heq ▸ Finset.mem_insert_self _ _
                  rw [Finset.mem_image] at hmem; rcases hmem with ⟨w, _, hw⟩
                  exact Fin.castSucc_ne_last w hw
                · exfalso
                  have hmem : Fin.last (m + 1) ∈ B1.image Fin.castSucc := heq.symm ▸ Finset.mem_insert_self _ _
                  rw [Finset.mem_image] at hmem; rcases hmem with ⟨w, _, hw⟩
                  exact Fin.castSucc_ne_last w hw
                · exact Finset.image_injective (Fin.castSucc_injective (m + 1)) heq
              rw [hbl, Finset.prod_image (fun x _ y _ h => hinj h)]
              rw [← Finset.mul_prod_erase (blocks (restrictLast r)) _ hB0_mem]
              rw [← Finset.mul_prod_erase (blocks (restrictLast r)) _ hB0_mem]
              have hnot : Fin.last (m + 1) ∉ B0.image Fin.castSucc := by
                intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨w, _, hw⟩
                exact Fin.castSucc_ne_last w hw
              have hB0_pos : 1 ≤ B0.card := by
                have hc : (insert (Fin.last (m + 1)) (B0.image Fin.castSucc)).card = B0.card + 1 := by
                  rw [Finset.card_insert_of_notMem hnot,
                    Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1))]
                have h1 : insert (Fin.last (m + 1)) (B0.image Fin.castSucc) = auditBlock r (Fin.last (m + 1)) := by
                  ext z
                  simp only [Finset.mem_insert, Finset.mem_image, B0, Finset.mem_preimage, auditBlock,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro (rfl | ⟨w, hw, rfl⟩)
                    · exact r.refl _
                    · exact hw
                  · intro hz
                    by_cases hzl : z = Fin.last (m + 1)
                    · exact Or.inl hzl
                    · exact Or.inr ⟨z.castPred hzl, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred z hzl⟩
                rw [h1] at hc; omega
              have hfac_B0 : (((insert (Fin.last (m + 1)) (B0.image Fin.castSucc)).card - 1).factorial : ℝ) =
                  (B0.card : ℝ) * ((B0.card - 1).factorial : ℝ) := by
                rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1)),
                  Nat.add_sub_cancel]
                have h1 : B0.card.factorial = B0.card * (B0.card - 1).factorial := by
                  cases hc : B0.card with
                  | zero => omega
                  | succ t => simp [Nat.factorial_succ]
                rw [h1, Nat.cast_mul]
              simp only [↓reduceIte]
              rw [hfac_B0, mul_assoc]
              congr 2
              apply Finset.prod_congr rfl
              intro B hB
              have hne : B ≠ B0 := (Finset.mem_erase.mp hB).1
              simp only [hne, ↓reduceIte, Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1))]
          -- Bound D2 by (m + 1) * sum_{r0 ∈ D''(m, b - 1)} weight(r0)
          set D'' := (Finset.univ : Finset (Setoid (Fin m))).filter
            (fun r0 => numClasses r0 = b - 1 ∧ ∀ B ∈ blocks r0, 2 ≤ B.card)
          let embPair : Fin (m + 1) → Fin m → Fin (m + 2) := fun j x => (j.succAbove x).castSucc
          have hemb_inj : ∀ j : Fin (m + 1), Function.Injective (embPair j) := fun j =>
            (Fin.castSucc_injective (m + 1)).comp (Fin.succAbove_right_injective)
          let mkPair : Fin (m + 1) → Setoid (Fin m) → Setoid (Fin (m + 2)) := fun j r0 =>
            { r := fun x y =>
                if hx : x = Fin.last (m + 1) ∨ x = j.castSucc then
                  y = Fin.last (m + 1) ∨ y = j.castSucc
                else if hy : y = Fin.last (m + 1) ∨ y = j.castSucc then
                  False
                else
                  ∃ a b : Fin m, embPair j a = x ∧ embPair j b = y ∧ r0.r a b
              iseqv := by
                have hsurj : ∀ z : Fin (m + 2), ¬ (z = Fin.last (m + 1) ∨ z = j.castSucc) →
                    ∃ a : Fin m, embPair j a = z := by
                  intro z hz
                  push Not at hz
                  obtain ⟨hz1, hz2⟩ := hz
                  have hne : z.castPred hz1 ≠ j := fun h =>
                    hz2 (by rw [← h, Fin.castSucc_castPred])
                  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
                  exact ⟨a, by dsimp [embPair]; rw [ha, Fin.castSucc_castPred]⟩
                refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
                · by_cases hx : x = Fin.last (m + 1) ∨ x = j.castSucc
                  · simp [hx]
                  · simp only [hx, ↓reduceDIte]
                    obtain ⟨a, ha⟩ := hsurj x hx
                    exact ⟨a, a, ha, ha, r0.refl a⟩
                · by_cases hx : x = Fin.last (m + 1) ∨ x = j.castSucc <;>
                    by_cases hy : y = Fin.last (m + 1) ∨ y = j.castSucc <;>
                    simp [hx, hy] at h ⊢
                  rcases h with ⟨a, ha, b, hb, hab⟩
                  exact ⟨b, hb, a, ha, r0.symm hab⟩
                · by_cases hx : x = Fin.last (m + 1) ∨ x = j.castSucc <;>
                    by_cases hy : y = Fin.last (m + 1) ∨ y = j.castSucc <;>
                    by_cases hz : z = Fin.last (m + 1) ∨ z = j.castSucc <;>
                    simp [hx, hy, hz] at h1 h2 ⊢
                  rcases h1 with ⟨a, ha, b1, hb1, h1'⟩
                  rcases h2 with ⟨b2, hb2, c, hc, h2'⟩
                  have hb : b1 = b2 := hemb_inj j (hb1.trans hb2.symm)
                  subst hb
                  exact ⟨a, ha, c, hc, r0.trans h1' h2'⟩ }
          have hpair_blocks : ∀ (j : Fin (m + 1)) (r : Setoid (Fin (m + 2))),
              auditBlock r (Fin.last (m + 1)) = {Fin.last (m + 1), j.castSucc} →
              r = mkPair j (Setoid.comap (embPair j) r) ∧
              blocks r = insert {Fin.last (m + 1), j.castSucc}
                ((blocks (Setoid.comap (embPair j) r)).image (Finset.image (embPair j))) := by
            intro j r hpair
            have hmem_pair : ∀ z : Fin (m + 2),
                r.r (Fin.last (m + 1)) z ↔ z = Fin.last (m + 1) ∨ z = j.castSucc := by
              intro z
              have h1 : z ∈ auditBlock r (Fin.last (m + 1)) ↔ z ∈ ({Fin.last (m + 1), j.castSucc} : Finset _) := by
                rw [hpair]
              simpa [auditBlock] using h1
            have hsurj : ∀ z : Fin (m + 2), ¬ (z = Fin.last (m + 1) ∨ z = j.castSucc) →
                ∃ a : Fin m, embPair j a = z := by
              intro z hz
              push Not at hz
              have hne : z.castPred hz.1 ≠ j := fun h => hz.2 (by rw [← h, Fin.castSucc_castPred])
              obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
              exact ⟨a, by dsimp [embPair]; rw [ha, Fin.castSucc_castPred]⟩
            have heq_r : r = mkPair j (Setoid.comap (embPair j) r) := by
              ext x y
              change r.r x y ↔
                if hx : x = Fin.last (m + 1) ∨ x = j.castSucc then
                  y = Fin.last (m + 1) ∨ y = j.castSucc
                else if hy : y = Fin.last (m + 1) ∨ y = j.castSucc then
                  False
                else
                  ∃ a b : Fin m, embPair j a = x ∧ embPair j b = y ∧ r.r (embPair j a) (embPair j b)
              by_cases hx : x = Fin.last (m + 1) ∨ x = j.castSucc
              · simp only [hx, ↓reduceDIte]
                have hxr : r.r (Fin.last (m + 1)) x := (hmem_pair x).mpr hx
                exact ⟨fun hxy => (hmem_pair y).mp (r.trans hxr hxy),
                       fun hy => r.trans (r.symm hxr) ((hmem_pair y).mpr hy)⟩
              · simp only [hx, ↓reduceDIte]
                by_cases hy : y = Fin.last (m + 1) ∨ y = j.castSucc
                · simp only [hy, ↓reduceDIte, iff_false]
                  intro hxy
                  exact hx ((hmem_pair x).mp (r.trans ((hmem_pair y).mpr hy) (r.symm hxy)))
                · simp only [hy, ↓reduceDIte]
                  obtain ⟨a, ha⟩ := hsurj x hx
                  obtain ⟨b, hb⟩ := hsurj y hy
                  constructor
                  · intro hxy; exact ⟨a, b, ha, hb, by rw [ha, hb]; exact hxy⟩
                  · rintro ⟨a', b', ha', hb', hab'⟩; rwa [← ha', ← hb']
            refine ⟨heq_r, ?_⟩
            ext C
            simp only [Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hC
              obtain ⟨x, hxC⟩ := setoid_block_nonempty r hC
              have hCeq := block_eq_auditBlock r hC hxC
              by_cases hx : x = Fin.last (m + 1) ∨ x = j.castSucc
              · left
                have hxr : r.r (Fin.last (m + 1)) x := (hmem_pair x).mpr hx
                have hlastC : Fin.last (m + 1) ∈ C :=
                  hCeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.symm hxr⟩
                rw [block_eq_auditBlock r hC hlastC, hpair]
              · right
                obtain ⟨a, ha⟩ := hsurj x hx
                refine ⟨auditBlock (Setoid.comap (embPair j) r) a, mem_blocks_auditBlock _ _, ?_⟩
                rw [hCeq, ← ha]
                ext z
                simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                constructor
                · rintro ⟨w, hw, rfl⟩; exact hw
                · intro haz
                  have hz : ¬ (z = Fin.last (m + 1) ∨ z = j.castSucc) := by
                    intro hzp
                    exact hx ((hmem_pair x).mp (r.trans ((hmem_pair z).mpr hzp) (r.symm (ha.symm ▸ haz))))
                  obtain ⟨w, hw⟩ := hsurj z hz
                  exact ⟨w, by change r.r (embPair j a) (embPair j w); rwa [hw], hw⟩
            · rintro (rfl | ⟨B, hB, rfl⟩)
              · rw [← hpair]; exact mem_blocks_auditBlock r (Fin.last (m + 1))
              · obtain ⟨a, haB⟩ := setoid_block_nonempty _ hB
                have hBeq := block_eq_auditBlock _ hB haB
                have ha_not : ¬ (embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc) := by
                  rintro (h1 | h2)
                  · exact Fin.castSucc_ne_last _ h1
                  · exact Fin.succAbove_ne j a (Fin.castSucc_injective (m + 1) h2)
                have hEq : B.image (embPair j) = auditBlock r (embPair j a) := by
                  rw [hBeq]
                  ext z
                  simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ,
                    true_and]
                  constructor
                  · rintro ⟨w, hw, rfl⟩; exact hw
                  · intro haz
                    have hz : ¬ (z = Fin.last (m + 1) ∨ z = j.castSucc) := by
                      intro hzp
                      exact ha_not ((hmem_pair _).mp (r.trans ((hmem_pair z).mpr hzp) (r.symm haz)))
                    obtain ⟨w, hw⟩ := hsurj z hz
                    exact ⟨w, by change r.r (embPair j a) (embPair j w); rwa [hw], hw⟩
                rw [hEq]; exact mem_blocks_auditBlock r (embPair j a)
          have hD2_le : (∑ r ∈ D2, ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) * ∑ r0 ∈ D'', ∏ B ∈ blocks r0, ((B.card - 1).factorial : ℝ) := by
            have hrhs_eq : ((m + 1 : ℕ) : ℝ) * ∑ r0 ∈ D'', ∏ B ∈ blocks r0, ((B.card - 1).factorial : ℝ) =
                ∑ p ∈ (Finset.univ : Finset (Fin (m + 1))) ×ˢ D'',
                  ∏ B ∈ blocks p.2, ((B.card - 1).factorial : ℝ) := by
              rw [Finset.sum_product]
              dsimp only
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [hrhs_eq]
            apply le_of_eq
            have hex_partner : ∀ r ∈ D2, ∃ j : Fin (m + 1),
                auditBlock r (Fin.last (m + 1)) = {Fin.last (m + 1), j.castSucc} := by
              intro r hr
              have hcard2 : (auditBlock r (Fin.last (m + 1))).card = 2 := (Finset.mem_filter.mp hr).2
              have hlast : Fin.last (m + 1) ∈ auditBlock r (Fin.last (m + 1)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.refl _⟩
              have hcard1 : ((auditBlock r (Fin.last (m + 1))).erase (Fin.last (m + 1))).card = 1 := by
                rw [Finset.card_erase_of_mem hlast, hcard2]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
              have hy_mem : y ∈ (auditBlock r (Fin.last (m + 1))).erase (Fin.last (m + 1)) :=
                hy.symm ▸ Finset.mem_singleton_self y
              have hy_ne : y ≠ Fin.last (m + 1) := (Finset.mem_erase.mp hy_mem).1
              refine ⟨y.castPred hy_ne, ?_⟩
              rw [Fin.castSucc_castPred]
              have h1 := Finset.insert_erase hlast
              rw [hy] at h1
              exact h1.symm
            let partner : Setoid (Fin (m + 2)) → Fin (m + 1) := fun r =>
              if h : r ∈ D2 then (hex_partner r h).choose else ⟨0, Nat.zero_lt_succ m⟩
            have hpartner_spec : ∀ r (hr : r ∈ D2),
                auditBlock r (Fin.last (m + 1)) = {Fin.last (m + 1), (partner r).castSucc} := by
              intro r hr
              dsimp [partner]; simp only [hr, ↓reduceDIte]; exact (hex_partner r hr).choose_spec
            apply Finset.sum_bij (fun r _ => (partner r, Setoid.comap (embPair (partner r)) r))
            · intro r hr
              have hpair := hpartner_spec r hr
              have ⟨_, hbl⟩ := hpair_blocks (partner r) r hpair
              have hnotmem : {Fin.last (m + 1), (partner r).castSucc} ∉
                  (blocks (Setoid.comap (embPair (partner r)) r)).image (Finset.image (embPair (partner r))) := by
                intro hm
                rw [Finset.mem_image] at hm
                rcases hm with ⟨B, _, hBeq⟩
                have hlast : Fin.last (m + 1) ∈ B.image (embPair (partner r)) :=
                  hBeq.symm ▸ Finset.mem_insert_self _ _
                rw [Finset.mem_image] at hlast
                rcases hlast with ⟨w, _, hw⟩
                exact Fin.castSucc_ne_last _ hw
              have hnc : numClasses (Setoid.comap (embPair (partner r)) r) = b - 1 := by
                have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1
                unfold numClasses at h ⊢
                rw [hbl, Finset.card_insert_of_notMem hnotmem,
                  Finset.card_image_of_injective _ (Finset.image_injective (hemb_inj (partner r)))] at h
                omega
              have hge2 : ∀ B ∈ blocks (Setoid.comap (embPair (partner r)) r), 2 ≤ B.card := by
                intro B hB
                have hmem_r : B.image (embPair (partner r)) ∈ blocks r := by
                  rw [hbl]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB)
                have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2 _ hmem_r
                rwa [Finset.card_image_of_injective _ (hemb_inj (partner r))] at hc
              exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hge2⟩⟩
            · intro r1 hr1 r2 hr2 heq
              have hfst : partner r1 = partner r2 := congrArg Prod.fst heq
              have hsnd : Setoid.comap (embPair (partner r1)) r1 =
                  Setoid.comap (embPair (partner r2)) r2 := congrArg Prod.snd heq
              have h1 := (hpair_blocks (partner r1) r1 (hpartner_spec r1 hr1)).1
              have h2 := (hpair_blocks (partner r2) r2 (hpartner_spec r2 hr2)).1
              rw [h1, h2, hsnd, hfst]
            · rintro ⟨j, r0⟩ hp
              simp only [Finset.mem_product, Finset.mem_univ, true_and, D'', Finset.mem_filter] at hp
              obtain ⟨hr0nc, hr0ge2⟩ := hp
              refine ⟨mkPair j r0, ?_, ?_⟩
              · have hpair_mk : auditBlock (mkPair j r0) (Fin.last (m + 1)) =
                    {Fin.last (m + 1), j.castSucc} := by
                  ext z
                  simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton]
                  change (if hx : Fin.last (m + 1) = Fin.last (m + 1) ∨ Fin.last (m + 1) = j.castSucc then
                      z = Fin.last (m + 1) ∨ z = j.castSucc else _) ↔ _
                  simp
                have hcomap_mk : Setoid.comap (embPair j) (mkPair j r0) = r0 := by
                  ext a b
                  have ha_not : ¬ (embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc) := by
                    rintro (h1 | h2)
                    · exact Fin.castSucc_ne_last _ h1
                    · exact Fin.succAbove_ne j a (Fin.castSucc_injective (m + 1) h2)
                  have hb_not : ¬ (embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc) := by
                    rintro (h1 | h2)
                    · exact Fin.castSucc_ne_last _ h1
                    · exact Fin.succAbove_ne j b (Fin.castSucc_injective (m + 1) h2)
                  change (if hx : embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc then
                      embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc
                    else if hy : embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc then
                      False
                    else
                      ∃ a' b' : Fin m, embPair j a' = embPair j a ∧ embPair j b' = embPair j b ∧ r0.r a' b') ↔ r0.r a b
                  simp only [ha_not, hb_not, ↓reduceDIte]
                  constructor
                  · rintro ⟨a', b', ha', hb', hab'⟩
                    have h1 := hemb_inj j ha'; have h2 := hemb_inj j hb'
                    rwa [← h1, ← h2]
                  · intro hab; exact ⟨a, b, rfl, rfl, hab⟩
                have ⟨_, hbl⟩ := hpair_blocks j (mkPair j r0) hpair_mk
                rw [hcomap_mk] at hbl
                have hnotmem : {Fin.last (m + 1), j.castSucc} ∉
                    (blocks r0).image (Finset.image (embPair j)) := by
                  intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨B, _, hBeq⟩
                  have hlast : Fin.last (m + 1) ∈ B.image (embPair j) :=
                    hBeq.symm ▸ Finset.mem_insert_self _ _
                  rw [Finset.mem_image] at hlast; rcases hlast with ⟨w, _, hw⟩
                  exact Fin.castSucc_ne_last _ hw
                have hnc : numClasses (mkPair j r0) = b := by
                  unfold numClasses at hr0nc ⊢
                  rw [hbl, Finset.card_insert_of_notMem hnotmem,
                    Finset.card_image_of_injective _ (Finset.image_injective (hemb_inj j))]
                  omega
                have hge2 : ∀ B ∈ blocks (mkPair j r0), 2 ≤ B.card := by
                  intro B hB
                  rw [hbl, Finset.mem_insert, Finset.mem_image] at hB
                  rcases hB with rfl | ⟨B', hB', rfl⟩
                  · rw [Finset.card_pair (Fin.castSucc_ne_last j).symm]
                  · rw [Finset.card_image_of_injective _ (hemb_inj j)]; exact hr0ge2 B' hB'
                have hcard2 : (auditBlock (mkPair j r0) (Fin.last (m + 1))).card = 2 := by
                  rw [hpair_mk, Finset.card_pair (Fin.castSucc_ne_last j).symm]
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hge2⟩, hcard2⟩
              · have hmemD2 : mkPair j r0 ∈ D2 := by
                  have hpair_mk : auditBlock (mkPair j r0) (Fin.last (m + 1)) =
                      {Fin.last (m + 1), j.castSucc} := by
                    ext z
                    simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Finset.mem_singleton]
                    change (if hx : Fin.last (m + 1) = Fin.last (m + 1) ∨ Fin.last (m + 1) = j.castSucc then
                        z = Fin.last (m + 1) ∨ z = j.castSucc else _) ↔ _
                    simp
                  have hcomap_mk : Setoid.comap (embPair j) (mkPair j r0) = r0 := by
                    ext a b
                    have ha_not : ¬ (embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc) := by
                      rintro (h1 | h2)
                      · exact Fin.castSucc_ne_last _ h1
                      · exact Fin.succAbove_ne j a (Fin.castSucc_injective (m + 1) h2)
                    have hb_not : ¬ (embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc) := by
                      rintro (h1 | h2)
                      · exact Fin.castSucc_ne_last _ h1
                      · exact Fin.succAbove_ne j b (Fin.castSucc_injective (m + 1) h2)
                    change (if hx : embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc then
                        embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc
                      else if hy : embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc then
                        False
                      else
                        ∃ a' b' : Fin m, embPair j a' = embPair j a ∧ embPair j b' = embPair j b ∧ r0.r a' b') ↔ r0.r a b
                    simp only [ha_not, hb_not, ↓reduceDIte]
                    exact ⟨fun ⟨a', b', ha', hb', hab'⟩ => by
                      have := hemb_inj j ha'; have := hemb_inj j hb'; subst this; rwa [← ‹a' = a›],
                      fun hab => ⟨a, b, rfl, rfl, hab⟩⟩
                  have ⟨_, hbl⟩ := hpair_blocks j (mkPair j r0) hpair_mk
                  rw [hcomap_mk] at hbl
                  have hnotmem : {Fin.last (m + 1), j.castSucc} ∉
                      (blocks r0).image (Finset.image (embPair j)) := by
                    intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨B, _, hBeq⟩
                    have hlast : Fin.last (m + 1) ∈ B.image (embPair j) :=
                      hBeq.symm ▸ Finset.mem_insert_self _ _
                    rw [Finset.mem_image] at hlast; rcases hlast with ⟨w, _, hw⟩
                    exact Fin.castSucc_ne_last _ hw
                  have hnc : numClasses (mkPair j r0) = b := by
                    unfold numClasses at hr0nc ⊢
                    rw [hbl, Finset.card_insert_of_notMem hnotmem,
                      Finset.card_image_of_injective _ (Finset.image_injective (hemb_inj j))]
                    omega
                  have hge2 : ∀ B ∈ blocks (mkPair j r0), 2 ≤ B.card := by
                    intro B hB
                    rw [hbl, Finset.mem_insert, Finset.mem_image] at hB
                    rcases hB with rfl | ⟨B', hB', rfl⟩
                    · rw [Finset.card_pair (Fin.castSucc_ne_last j).symm]
                    · rw [Finset.card_image_of_injective _ (hemb_inj j)]; exact hr0ge2 B' hB'
                  have hcard2 : (auditBlock (mkPair j r0) (Fin.last (m + 1))).card = 2 := by
                    rw [hpair_mk, Finset.card_pair (Fin.castSucc_ne_last j).symm]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc, hge2⟩, hcard2⟩
                have hpeq : partner (mkPair j r0) = j := by
                  have h1 := hpartner_spec (mkPair j r0) hmemD2
                  have h2 : auditBlock (mkPair j r0) (Fin.last (m + 1)) = {Fin.last (m + 1), j.castSucc} := by
                    ext z
                    simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Finset.mem_singleton]
                    change (if hx : Fin.last (m + 1) = Fin.last (m + 1) ∨ Fin.last (m + 1) = j.castSucc then
                        z = Fin.last (m + 1) ∨ z = j.castSucc else _) ↔ _
                    simp
                  rw [h2] at h1
                  have hmem : (partner (mkPair j r0)).castSucc ∈ ({Fin.last (m + 1), j.castSucc} : Finset _) := by
                    rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with hbad | hok
                  · exact False.elim (Fin.castSucc_ne_last _ hbad)
                  · exact Fin.castSucc_injective (m + 1) hok
                apply Prod.ext
                · exact hpeq
                · rw [hpeq]
                  ext a b
                  have ha_not : ¬ (embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc) := by
                    rintro (h1 | h2)
                    · exact Fin.castSucc_ne_last _ h1
                    · exact Fin.succAbove_ne j a (Fin.castSucc_injective (m + 1) h2)
                  have hb_not : ¬ (embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc) := by
                    rintro (h1 | h2)
                    · exact Fin.castSucc_ne_last _ h1
                    · exact Fin.succAbove_ne j b (Fin.castSucc_injective (m + 1) h2)
                  change (if hx : embPair j a = Fin.last (m + 1) ∨ embPair j a = j.castSucc then
                      embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc
                    else if hy : embPair j b = Fin.last (m + 1) ∨ embPair j b = j.castSucc then
                      False
                    else
                      ∃ a' b' : Fin m, embPair j a' = embPair j a ∧ embPair j b' = embPair j b ∧ r0.r a' b') ↔ r0.r a b
                  simp only [ha_not, hb_not, ↓reduceDIte]
                  exact ⟨fun ⟨a', b', ha', hb', hab'⟩ => by
                    have h1 := hemb_inj j ha'; have h2 := hemb_inj j hb'
                    rwa [← h1, ← h2],
                    fun hab => ⟨a, b, rfl, rfl, hab⟩⟩
            · intro r hr
              have hpair := hpartner_spec r hr
              have ⟨_, hbl⟩ := hpair_blocks (partner r) r hpair
              have hnotmem : {Fin.last (m + 1), (partner r).castSucc} ∉
                  (blocks (Setoid.comap (embPair (partner r)) r)).image (Finset.image (embPair (partner r))) := by
                intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨B, _, hBeq⟩
                have hlast : Fin.last (m + 1) ∈ B.image (embPair (partner r)) :=
                  hBeq.symm ▸ Finset.mem_insert_self _ _
                rw [Finset.mem_image] at hlast; rcases hlast with ⟨w, _, hw⟩
                exact Fin.castSucc_ne_last _ hw
              rw [hbl, Finset.prod_insert hnotmem, Finset.card_pair (Fin.castSucc_ne_last _).symm]
              simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul]
              rw [Finset.prod_image (fun x _ y _ h => Finset.image_injective (hemb_inj (partner r)) h)]
              apply Finset.prod_congr rfl
              intro B _
              rw [Finset.card_image_of_injective _ (hemb_inj (partner r))]
          have hih1 := ih (m + 1) (by omega) b
          have hih2 := ih m (by omega) (b - 1)
          have hexp1 : m + 1 - b = m + 2 - b - 1 := by omega
          have hexp2 : m - (b - 1) = m + 2 - b - 1 := by omega
          have hbase1 : (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 1 - b) ≤ (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) := by
            rw [hexp1]
            exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
          have hbase2 : (2 * (m : ℝ)) ^ (m - (b - 1)) ≤ (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) := by
            rw [hexp2]
            exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
          have hterm1 : ((m + 1 : ℕ) : ℝ) * (∑ r0 ∈ D', ∏ B ∈ blocks r0, ((B.card - 1).factorial : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) :=
            mul_le_mul_of_nonneg_left (hih1.trans hbase1) (Nat.cast_nonneg _)
          have hterm2 : ((m + 1 : ℕ) : ℝ) * (∑ r0 ∈ D'', ∏ B ∈ blocks r0, ((B.card - 1).factorial : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) :=
            mul_le_mul_of_nonneg_left (hih2.trans hbase2) (Nat.cast_nonneg _)
          have hpow_step : (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b) =
              (2 * ((m + 2 : ℕ) : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) := by
            have hpos_exp : 1 ≤ m + 2 - b := by omega
            conv_lhs => rw [show m + 2 - b = (m + 2 - b - 1) + 1 by omega, pow_succ']
          have hcoeff : ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) := by
            push_cast; linarith
          calc (∑ r ∈ D1, ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) +
                (∑ r ∈ D2, ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ))
              ≤ ((m + 1 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) +
                ((m + 1 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) :=
                add_le_add (hD1_le.trans hterm1) (hD2_le.trans hterm2)
            _ = (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) := by ring
            _ ≤ (2 * ((m + 2 : ℕ) : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b - 1) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
            _ = (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 2 - b) := hpow_step.symm


-- =========================================================================
-- Part 5: Partition-Cumulant Expectation, Character Sums & Vertex-Sweep Counting
-- =========================================================================

private lemma bernoulli_prob_subset {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ : ℝ) :
    (∑ Ω : Finset (ZMod N),
      if S ⊆ Ω then τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) else 0) = τ ^ S.card := by
  classical
  let Sc := {x : ZMod N // x ∉ S}
  have hcardSc : Fintype.card Sc = N - S.card := by
    have h1 : Fintype.card Sc = (Finset.univ.filter (fun x : ZMod N => x ∉ S)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun x : ZMod N => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card N]
  have hsum : (∑ Ω : Finset (ZMod N),
      if S ⊆ Ω then τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) else 0) =
      ∑ Ω ∈ (Finset.univ : Finset (Finset (ZMod N))).filter (fun Ω => S ⊆ Ω),
        τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) := by
    rw [Finset.sum_filter]
  rw [hsum]
  have hbij : (∑ Ω ∈ (Finset.univ : Finset (Finset (ZMod N))).filter (fun Ω => S ⊆ Ω),
        τ ^ Ω.card * (1 - τ) ^ (N - Ω.card)) =
      ∑ Ω' : Finset Sc, τ ^ S.card * (τ ^ Ω'.card * (1 - τ) ^ (Fintype.card Sc - Ω'.card)) := by
    symm
    apply Finset.sum_bij (fun (Ω' : Finset Sc) _ => S ∪ Ω'.image Subtype.val)
    · intro Ω' _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro A _ B _ heq
      ext ⟨x, hx⟩
      have hmem : x ∈ S ∪ A.image Subtype.val ↔ x ∈ S ∪ B.image Subtype.val := by rw [heq]
      simpa [Finset.mem_union, Finset.mem_image, hx] using hmem
    · intro Ω hΩ
      have hsub : S ⊆ Ω := (Finset.mem_filter.mp hΩ).2
      refine ⟨(Ω \ S).subtype (fun x => x ∉ S), Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_subtype, Finset.mem_sdiff,
        Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x ∈ S
      · simp [hx, hsub hx]
      · simp [hx]
    · intro Ω' _
      have hdisj : Disjoint S (Ω'.image Subtype.val) := by
        rw [Finset.disjoint_left]
        intro x hxS hxI
        rw [Finset.mem_image] at hxI
        rcases hxI with ⟨⟨y, hy⟩, _, rfl⟩
        exact hy hxS
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Subtype.val_injective,
        pow_add, hcardSc, Nat.sub_sub, mul_assoc]
  rw [hbij, ← Finset.mul_sum, bernoulli_weight_sum (G := Sc) τ, mul_one]

private lemma card_image_eq_numClasses_of_omegaExact {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (r : Setoid (Fin m)) (w : Fin m → G) (hw : w ∈ omegaExact r) :
    (Finset.univ.image w).card = numClasses r := by
  classical
  have hker : ∀ a b : Fin m, w a = w b ↔ r.r a b := by
    unfold omegaExact at hw
    simpa using hw
  unfold numClasses
  symm
  apply Finset.card_bij (fun B hB => w (setoid_block_nonempty r hB).choose)
  · intro B _
    exact Finset.mem_image_of_mem w (Finset.mem_univ _)
  · intro B1 hB1 B2 hB2 heq
    have ha1 := (setoid_block_nonempty r hB1).choose_spec
    have ha2 := (setoid_block_nonempty r hB2).choose_spec
    have hrel : r.r (setoid_block_nonempty r hB1).choose (setoid_block_nonempty r hB2).choose :=
      (hker _ _).mp heq
    rw [block_eq_auditBlock r hB1 ha1, block_eq_auditBlock r hB2 ha2]
    exact (audit_block_eq r _ _).mpr hrel
  · intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨a, _, rfl⟩
    refine ⟨auditBlock r a, mem_blocks_auditBlock r a, ?_⟩
    have hc := (setoid_block_nonempty r (mem_blocks_auditBlock r a)).choose_spec
    have hrel : r.r a (setoid_block_nonempty r (mem_blocks_auditBlock r a)).choose :=
      (Finset.mem_filter.mp hc).2
    exact ((hker _ _).mpr (r.symm hrel))

private lemma bernoulli_sum_tuple_eq {N : ℕ} [NeZero N] (m : ℕ) (τ : ℝ)
    (f : (Fin m → ZMod N) → ℂ) :
    E_bernoulli N τ (fun Ω => ∑ w : Fin m → ZMod N, if (∀ j, w j ∈ Ω) then f w else 0) =
      ∑ r : Setoid (Fin m), (τ : ℂ) ^ numClasses r * ∑ w ∈ omegaExact r, f w := by
  classical
  unfold E_bernoulli
  have hlhs : (∑ Ω : Finset (ZMod N),
      ((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) *
        ∑ w : Fin m → ZMod N, if (∀ j, w j ∈ Ω) then f w else 0) =
      ∑ w : Fin m → ZMod N, (τ : ℂ) ^ (Finset.univ.image w).card * f w := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    have hinner : ∀ Ω : Finset (ZMod N),
        ((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) *
          (if (∀ j, w j ∈ Ω) then f w else 0) =
        (((if Finset.univ.image w ⊆ Ω then τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) else 0 : ℝ) : ℂ)) * f w := by
      intro Ω
      have hiff : (∀ j, w j ∈ Ω) ↔ Finset.univ.image w ⊆ Ω := by
        simp [Finset.subset_iff]
      by_cases h : ∀ j, w j ∈ Ω
      · have h' : Finset.univ.image w ⊆ Ω := hiff.mp h
        simp [h, h']
      · have h' : ¬ (Finset.univ.image w ⊆ Ω) := fun hs => h (hiff.mpr hs)
        simp [h, h']
    simp_rw [hinner, ← Finset.sum_mul, ← Complex.ofReal_sum,
      bernoulli_prob_subset (Finset.univ.image w) τ, Complex.ofReal_pow]
  rw [hlhs]
  have hrhs : (∑ r : Setoid (Fin m), (τ : ℂ) ^ numClasses r * ∑ w ∈ omegaExact r, f w) =
      ∑ r : Setoid (Fin m), ∑ w ∈ omegaExact r, (τ : ℂ) ^ (Finset.univ.image w).card * f w := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [card_image_eq_numClasses_of_omegaExact r w hw]
  rw [hrhs]
  have hfib : (∑ w : Fin m → ZMod N, (τ : ℂ) ^ (Finset.univ.image w).card * f w) =
      ∑ r : Setoid (Fin m), ∑ w ∈ Finset.univ.filter (fun w => Setoid.ker w = r),
        (τ : ℂ) ^ (Finset.univ.image w).card * f w := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hfib]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ext w
  simp only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a b
    have h1 := congrArg (fun s : Setoid (Fin m) => s.r a b) h
    exact eq_iff_iff.mp h1
  · intro h
    ext a b
    exact h a b

private lemma numClasses_equiv {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (r : Setoid B) :
    numClasses (Setoid.comap e r) = numClasses r := by
  classical
  have hbl : blocks (Setoid.comap e r) = (blocks r).image (Finset.image e.symm) := by
    ext C
    simp only [Finset.mem_image]
    constructor
    · intro hC
      obtain ⟨a, haC⟩ := setoid_block_nonempty _ hC
      have hCeq := block_eq_auditBlock _ hC haC
      refine ⟨auditBlock r (e a), mem_blocks_auditBlock r (e a), ?_⟩
      rw [hCeq]
      ext x
      simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change r.r (e a) (e (e.symm y))
        simpa using hy
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨b, hbD⟩ := setoid_block_nonempty _ hD
      have hDeq := block_eq_auditBlock _ hD hbD
      have hEq : D.image e.symm = auditBlock (Setoid.comap e r) (e.symm b) := by
        rw [hDeq]
        ext x
        simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩
          change r.r (e (e.symm b)) (e (e.symm y))
          simpa using hy
        · intro hx
          change r.r (e (e.symm b)) (e x) at hx
          rw [e.apply_symm_apply] at hx
          exact ⟨e x, hx, e.symm_apply_apply x⟩
      rw [hEq]
      exact mem_blocks_auditBlock _ _
  unfold numClasses
  rw [hbl, Finset.card_image_of_injective _ (Finset.image_injective e.symm.injective)]

private lemma sum_setoid_cumulant_factor {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (τ : ℝ) :
    (∑ s : Setoid α,
      (τ : ℂ) ^ numClasses s * (-1 : ℂ) ^ (numClasses s - 1) * ((numClasses s - 1).factorial : ℂ)) =
      (-1 : ℂ) ^ (Fintype.card α - 1) * (F_poly (Fintype.card α) τ : ℂ) := by
  classical
  set n := Fintype.card α
  have hn_pos : 1 ≤ n := Fintype.card_pos
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  let eqv : Setoid α ≃ Setoid (Fin n) :=
    { toFun := fun s => Setoid.comap e s
      invFun := fun s => Setoid.comap e.symm s
      left_inv := fun s => by ext x y; change s.r (e (e.symm x)) (e (e.symm y)) ↔ s.r x y; simp
      right_inv := fun s => by ext x y; change s.r (e.symm (e x)) (e.symm (e y)) ↔ s.r x y; simp }
  have hlhs : (∑ s : Setoid α,
        (τ : ℂ) ^ numClasses s * (-1 : ℂ) ^ (numClasses s - 1) * ((numClasses s - 1).factorial : ℂ)) =
      ∑ s : Setoid (Fin n),
        (τ : ℂ) ^ numClasses s * (-1 : ℂ) ^ (numClasses s - 1) * ((numClasses s - 1).factorial : ℂ) := by
    rw [← Equiv.sum_comp eqv.symm]
    apply Finset.sum_congr rfl
    intro s _
    have hc : numClasses (eqv.symm s) = numClasses s := numClasses_equiv e.symm s
    rw [hc]
  rw [hlhs]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Setoid (Fin n))), numClasses s ∈ Finset.Icc 1 n := by
    intro s _
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have : 0 < numClasses s := Finset.card_pos.mpr ⟨_, mem_blocks_auditBlock s ⟨0, hn_pos⟩⟩
      omega
    · have hle := audit_numClasses_le_card s
      simpa using hle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold F_poly stirling2
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_neg, Complex.ofReal_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hconst : (∑ s ∈ (Finset.univ : Finset (Setoid (Fin n))).filter (fun s => numClasses s = k),
      (τ : ℂ) ^ numClasses s * (-1 : ℂ) ^ (numClasses s - 1) * ((numClasses s - 1).factorial : ℂ)) =
      ∑ _s ∈ (Finset.univ : Finset (Setoid (Fin n))).filter (fun s => numClasses s = k),
        ((τ : ℂ) ^ k * (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, card_setoids_fin_eq_stirling n k, nsmul_eq_mul]
  have hsign : (-1 : ℂ) ^ (k - 1) = (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - k) := by
    rw [← pow_add]
    have hsplit : (n - 1) + (n - k) = (k - 1) + 2 * (n - k) := by omega
    rw [hsplit, pow_add, pow_mul]
    norm_num
  rw [hsign]
  ring

private lemma setoid_cumulant_expansion {N : ℕ} [NeZero N] {m : ℕ} (hm : 1 ≤ m) (τ : ℝ)
    (f : (Fin m → ZMod N) → ℂ) :
    (∑ r : Setoid (Fin m), (τ : ℂ) ^ numClasses r * ∑ w ∈ omegaExact r, f w) =
      ∑ r1 : Setoid (Fin m), (∑ w ∈ omegaLe r1, f w) *
        ∏ B ∈ blocks r1, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (ZMod N) := ⟨0⟩
  have hstep1 : ∀ r : Setoid (Fin m),
      (τ : ℂ) ^ numClasses r * ∑ w ∈ omegaExact r, f w =
      ∑ r1 : Setoid (Fin m), if isCoarser r1 r then
        (∑ w ∈ omegaLe r1, f w) *
          ((τ : ℂ) ^ numClasses r * (-1 : ℂ) ^ (numClasses r - numClasses r1) *
            ∏ B ∈ blocks r1, ((numSubClasses B r - 1).factorial : ℂ))
      else 0 := by
    intro r
    rw [prove_claim_3 (Fin m) (ZMod N) r f, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r1 _
    by_cases hc : isCoarser r1 r
    · simp only [hc, ↓reduceIte]; ring
    · simp only [hc, ↓reduceIte]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r1 _
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  let BType := {B : Finset (Fin m) // B ∈ blocks r1}
  let toBlocks : Setoid (Fin m) → (∀ B : BType, Setoid B.1) :=
    fun r B => Setoid.comap Subtype.val r
  let ofBlocks : (∀ B : BType, Setoid B.1) → Setoid (Fin m) := fun g =>
    { r := fun a b =>
        r1.r a b ∧ ∀ (B : BType) (ha : a ∈ B.1) (hb : b ∈ B.1), (g B).r ⟨a, ha⟩ ⟨b, hb⟩
      iseqv := by
        refine ⟨fun a => ⟨r1.refl a, fun B ha _ => (g B).refl ⟨a, ha⟩⟩,
                fun {a b} ⟨h1, h2⟩ => ⟨r1.symm h1, fun B hb ha => (g B).symm (h2 B ha hb)⟩,
                fun {a b c} ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨r1.trans h1 h3, fun B ha hc => ?_⟩⟩
        have hBeq := block_eq_auditBlock r1 B.2 ha
        have hb : b ∈ B.1 := hBeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        exact (g B).trans (h2 B ha hb) (h4 B hb hc) }
  have hof_coarser : ∀ g, isCoarser r1 (ofBlocks g) := fun g a b h => h.1
  have hto_of : ∀ g, toBlocks (ofBlocks g) = g := by
    intro g
    funext B
    ext ⟨x, hx⟩ ⟨y, hy⟩
    change (ofBlocks g).r x y ↔ (g B).r ⟨x, hx⟩ ⟨y, hy⟩
    constructor
    · intro h; exact h.2 B hx hy
    · intro hxy
      have hBeq := block_eq_auditBlock r1 B.2 hx
      have h1 : r1.r x y := (Finset.mem_filter.mp (hBeq ▸ hy)).2
      refine ⟨h1, fun B' hx' hy' => ?_⟩
      have hBB' : B' = B := Subtype.ext ((block_eq_auditBlock r1 B'.2 hx').trans hBeq.symm)
      subst hBB'
      exact hxy
  have hof_to : ∀ r, isCoarser r1 r → ofBlocks (toBlocks r) = r := by
    intro r hrc
    ext a b
    change (r1.r a b ∧ ∀ (B : BType) (ha : a ∈ B.1) (hb : b ∈ B.1), r.r a b) ↔ r.r a b
    constructor
    · rintro ⟨h1, h2⟩
      have ha : a ∈ auditBlock r1 a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1.refl a⟩
      have hb : b ∈ auditBlock r1 a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      exact h2 ⟨auditBlock r1 a, mem_blocks_auditBlock r1 a⟩ ha hb
    · intro hab
      exact ⟨hrc a b hab, fun _ _ _ => hab⟩
  have hsub_eq : ∀ r, isCoarser r1 r → ∀ B : BType,
      (blocks r).filter (fun C => C ⊆ B.1) = (blocks (toBlocks r B)).image (Finset.image Subtype.val) := by
    intro r hrc B
    ext C
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hC, hCB⟩
      obtain ⟨a, haC⟩ := setoid_block_nonempty r hC
      have haB : a ∈ B.1 := hCB haC
      have hCeq := block_eq_auditBlock r hC haC
      refine ⟨auditBlock (toBlocks r B) ⟨a, haB⟩, mem_blocks_auditBlock _ _, ?_⟩
      rw [hCeq]
      ext z
      simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w, hw⟩, hrw, rfl⟩; exact hrw
      · intro haz
        have hzB : z ∈ B.1 := hCB (hCeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩)
        exact ⟨⟨z, hzB⟩, haz, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨⟨a, haB⟩, haD⟩ := setoid_block_nonempty _ hD
      have hDeq := block_eq_auditBlock _ hD haD
      have hsubB : D.image Subtype.val ⊆ B.1 := by
        intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
      have hEq : D.image Subtype.val = auditBlock r a := by
        rw [hDeq]
        ext z
        simp only [Finset.mem_image, auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w, hw⟩, hrw, rfl⟩; exact hrw
        · intro haz
          have hBeq := block_eq_auditBlock r1 B.2 haB
          have hzB : z ∈ B.1 := hBeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc a z haz⟩
          exact ⟨⟨z, hzB⟩, haz, rfl⟩
      exact ⟨hEq ▸ mem_blocks_auditBlock r a, hsubB⟩
  have hnumSub : ∀ r, isCoarser r1 r → ∀ B : BType,
      numSubClasses B.1 r = numClasses (toBlocks r B) := by
    intro r hrc B
    unfold numSubClasses numClasses
    rw [hsub_eq r hrc B,
      Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective)]
  have hnumClasses_sum : ∀ r, isCoarser r1 r →
      numClasses r = ∑ B : BType, numClasses (toBlocks r B) := by
    intro r hrc
    have hbiU : blocks r = (Finset.univ : Finset BType).biUnion (fun B => (blocks r).filter (fun C => C ⊆ B.1)) := by
      ext C
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hC
        obtain ⟨a, haC⟩ := setoid_block_nonempty r hC
        have hCeq := block_eq_auditBlock r hC haC
        refine ⟨⟨auditBlock r1 a, mem_blocks_auditBlock r1 a⟩, hC, ?_⟩
        intro z hz
        rw [hCeq] at hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc a z (Finset.mem_filter.mp hz).2⟩
      · rintro ⟨_, hC, _⟩; exact hC
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset BType))
        (fun B : BType => (blocks r).filter (fun C => C ⊆ B.1)) := by
      intro B1 _ B2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      simp only [Finset.mem_filter] at hC1 hC2
      obtain ⟨a, haC⟩ := setoid_block_nonempty r hC1.1
      have hEq1 := block_eq_auditBlock r1 B1.2 (hC1.2 haC)
      have hEq2 := block_eq_auditBlock r1 B2.2 (hC2.2 haC)
      exact hne (Subtype.ext (hEq1.trans hEq2.symm))
    unfold numClasses
    rw [hbiU, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro B _
    exact hnumSub r hrc B
  have hbij : (∑ r ∈ (Finset.univ : Finset (Setoid (Fin m))).filter (fun r => isCoarser r1 r),
        (τ : ℂ) ^ numClasses r * (-1 : ℂ) ^ (numClasses r - numClasses r1) *
          ∏ B ∈ blocks r1, ((numSubClasses B r - 1).factorial : ℂ)) =
      ∑ g : (∀ B : BType, Setoid B.1),
        ∏ B : BType, ((τ : ℂ) ^ numClasses (g B) * (-1 : ℂ) ^ (numClasses (g B) - 1) *
          ((numClasses (g B) - 1).factorial : ℂ)) := by
    apply Finset.sum_bij (fun r _ => toBlocks r)
    · intro _ _; exact Finset.mem_univ _
    · intro rA hrA rB hrB heq
      have hA := (Finset.mem_filter.mp hrA).2
      have hB := (Finset.mem_filter.mp hrB).2
      rw [← hof_to rA hA, ← hof_to rB hB, heq]
    · intro g _
      exact ⟨ofBlocks g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hof_coarser g⟩, hto_of g⟩
    · intro r hr
      have hrc := (Finset.mem_filter.mp hr).2
      have hpos : ∀ B : BType, 1 ≤ numClasses (toBlocks r B) := by
        intro B
        obtain ⟨a, ha⟩ := setoid_block_nonempty r1 B.2
        exact Finset.card_pos.mpr ⟨_, mem_blocks_auditBlock (toBlocks r B) ⟨a, ha⟩⟩
      have hsub_sum : numClasses r - numClasses r1 = ∑ B : BType, (numClasses (toBlocks r B) - 1) := by
        have h1 : numClasses r = ∑ B : BType, numClasses (toBlocks r B) := hnumClasses_sum r hrc
        have h2 : numClasses r1 = ∑ _B : BType, 1 := by
          unfold numClasses; simp [BType]
        have h3 : (∑ B : BType, (numClasses (toBlocks r B) - 1)) + ∑ _B : BType, 1 =
            ∑ B : BType, numClasses (toBlocks r B) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro B _
          have := hpos B; omega
        omega
      have hprod_attach : (∏ B ∈ blocks r1, ((numSubClasses B r - 1).factorial : ℂ)) =
          ∏ B : BType, ((numClasses (toBlocks r B) - 1).factorial : ℂ) := by
        rw [← Finset.prod_coe_sort (blocks r1)]
        apply Finset.prod_congr rfl
        intro B _
        rw [hnumSub r hrc B]
      rw [hsub_sum, hnumClasses_sum r hrc, hprod_attach, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hbij]
  have hps := Fintype.prod_sum (fun (B : BType) (s : Setoid B.1) =>
    (τ : ℂ) ^ numClasses s * (-1 : ℂ) ^ (numClasses s - 1) * ((numClasses s - 1).factorial : ℂ))
  rw [← hps, ← Finset.prod_coe_sort (blocks r1)]
  apply Finset.prod_congr rfl
  intro B _
  have : Nonempty B.1 := by
    obtain ⟨a, ha⟩ := setoid_block_nonempty r1 B.2
    exact ⟨⟨a, ha⟩⟩
  have hfac := sum_setoid_cumulant_factor (α := B.1) τ
  simpa [Fintype.card_coe] using hfac

private lemma exp_zmod_add {N : ℕ} [NeZero N] (w a b : ZMod N) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (a.val : ℂ) / (N : ℂ)) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (b.val : ℂ) / (N : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((a + b).val : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨((w.val * ((a.val + b.val) / N) : ℕ) : ℤ), ?_⟩
  have hmod : (a + b).val = (a.val + b.val) % N := ZMod.val_add a b
  have hdiv : a.val + b.val = (a + b).val + N * ((a.val + b.val) / N) := by
    rw [hmod]
    have := Nat.div_add_mod (a.val + b.val) N
    omega
  have hdivC : (a.val : ℂ) + (b.val : ℂ) =
      ((a + b).val : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hq : (((w.val * ((a.val + b.val) / N) : ℕ) : ℤ) : ℂ) =
      (w.val : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ) := by
    rw [Int.cast_natCast, Nat.cast_mul]
  rw [hq]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (a.val : ℂ) / (N : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (b.val : ℂ) / (N : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((a.val : ℂ) + (b.val : ℂ)) / (N : ℂ) := by ring
  rw [h1, hdivC]
  field_simp [hNne]

private lemma exp_zmod_prod {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
    (w : ZMod N) (B : Finset ι) (Δ : ι → ZMod N) :
    (∏ e ∈ B, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((Δ e).val : ℂ) / (N : ℂ))) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((∑ e ∈ B, Δ e).val : ℂ) / (N : ℂ)) := by
  induction B using Finset.induction with
  | empty => simp [ZMod.val_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, exp_zmod_add]

private lemma exp_zmod_sub {N : ℕ} [NeZero N] (w a b : ZMod N) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((a - b).val : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hmod : ((a.val : ℤ) - (b.val : ℤ)) % (N : ℤ) = ((a - b).val : ℤ) := by
    have h1 : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod N) = a - b := by simp
    have h2 := congrArg (fun x : ZMod N => (x.val : ℤ)) h1
    rw [ZMod.val_intCast] at h2
    exact h2
  refine ⟨(w.val : ℤ) * (((a.val : ℤ) - (b.val : ℤ)) / (N : ℤ)), ?_⟩
  have hdiv : ((a.val : ℤ) - (b.val : ℤ)) =
      ((a - b).val : ℤ) + (N : ℤ) * (((a.val : ℤ) - (b.val : ℤ)) / (N : ℤ)) := by
    have := Int.emod_add_mul_ediv ((a.val : ℤ) - (b.val : ℤ)) (N : ℤ)
    omega
  have hdivC : (a.val : ℂ) - (b.val : ℂ) =
      ((a - b).val : ℂ) + (N : ℂ) * ((((a.val : ℤ) - (b.val : ℤ)) / (N : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast hdiv
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [hdivC]
  field_simp [hNne]

private lemma exp_zmod_neg {N : ℕ} [NeZero N] (w a : ZMod N) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (a.val : ℂ) / (N : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((-a).val : ℂ) / (N : ℂ)) := by
  have h := exp_zmod_sub w 0 a
  simpa [ZMod.val_zero, zero_sub, neg_mul] using h

private lemma omegaLe_char_sum {N : ℕ} [NeZero N] {m : ℕ} (r : Setoid (Fin m))
    (Δ : Fin m → ZMod N) :
    (∑ w ∈ (omegaLe r : Finset (Fin m → ZMod N)), ∏ e : Fin m,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((w e).val : ℂ) * ((Δ e).val : ℂ) / (N : ℂ))) =
    if (∀ B ∈ blocks r, ∑ e ∈ B, Δ e = 0) then (N : ℂ) ^ numClasses r else 0 := by
  classical
  let BType := {B : Finset (Fin m) // B ∈ blocks r}
  have hbij : (∑ w ∈ (omegaLe r : Finset (Fin m → ZMod N)), ∏ e : Fin m,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((w e).val : ℂ) * ((Δ e).val : ℂ) / (N : ℂ))) =
      ∑ v : BType → ZMod N, ∏ B : BType,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((v B).val : ℂ) * ((∑ e ∈ B.1, Δ e).val : ℂ) / (N : ℂ)) := by
    symm
    apply Finset.sum_bij (fun (v : BType → ZMod N) _ =>
      fun e : Fin m => v ⟨auditBlock r e, mem_blocks_auditBlock r e⟩)
    · intro v _
      simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab
      have hEq : auditBlock r a = auditBlock r b := (audit_block_eq r a b).mpr hab
      congr 1; exact Subtype.ext hEq
    · intro v1 _ v2 _ heq
      funext B
      obtain ⟨a, haB⟩ := setoid_block_nonempty r B.2
      have hBeq : B = ⟨auditBlock r a, mem_blocks_auditBlock r a⟩ :=
        Subtype.ext (block_eq_auditBlock r B.2 haB)
      rw [hBeq]
      exact congrFun heq a
    · intro w hw
      have hconst : ∀ a b, r.r a b → w a = w b := by
        unfold omegaLe at hw; simpa using hw
      refine ⟨fun B => w (setoid_block_nonempty r B.2).choose, Finset.mem_univ _, ?_⟩
      funext e
      have hc := (setoid_block_nonempty r (mem_blocks_auditBlock r e)).choose_spec
      exact hconst _ _ (r.symm (Finset.mem_filter.mp hc).2)
    · intro v _
      have huniv : (Finset.univ : Finset (Fin m)) = (Finset.univ : Finset BType).biUnion (fun B => B.1) := by
        ext e
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
        exact ⟨⟨auditBlock r e, mem_blocks_auditBlock r e⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.refl e⟩⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset BType)) (fun B : BType => B.1) := by
        intro B1 _ B2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact hne (Subtype.ext ((block_eq_auditBlock r B1.2 he1).trans (block_eq_auditBlock r B2.2 he2).symm))
      rw [huniv, Finset.prod_biUnion hdisj]
      apply Finset.prod_congr rfl
      intro B _
      have hinner : ∀ e ∈ B.1,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((v ⟨auditBlock r e, mem_blocks_auditBlock r e⟩).val : ℂ) * ((Δ e).val : ℂ) / (N : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((v B).val : ℂ) * ((Δ e).val : ℂ) / (N : ℂ)) := by
        intro e he
        have hEq : (⟨auditBlock r e, mem_blocks_auditBlock r e⟩ : BType) = B :=
          Subtype.ext (block_eq_auditBlock r B.2 he).symm
        rw [hEq]
      rw [Finset.prod_congr rfl hinner, exp_zmod_prod]
  rw [hbij]
  have hps := Fintype.prod_sum (fun (B : BType) (u : ZMod N) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) * ((∑ e ∈ B.1, Δ e).val : ℂ) / (N : ℂ)))
  rw [← hps]
  simp_rw [zmod_char_sum]
  split_ifs with hall
  · have h1 : ∀ B : BType, (if ∑ e ∈ B.1, Δ e = 0 then (N : ℂ) else 0) = (N : ℂ) := by
      intro B; simp [hall B.1 B.2]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]; rfl
  · push Not at hall
    obtain ⟨B0, hB0, hne0⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨B0, hB0⟩ : BType))
      (by change (if ∑ e ∈ B0, Δ e = 0 then (N : ℂ) else 0) = 0; simp [hne0])

-- Abstract triangular determination counting lemma
private lemma card_fin_fun_of_determined {α : Type*} [Fintype α] [DecidableEq α]
    {L : ℕ} (T : Finset α) (S : Finset (Fin L → α))
    (hmem : ∀ x ∈ S, ∀ i, x i ∈ T)
    (D : Finset (Fin L))
    (hdet : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∉ D, x i = y i) →
      ∀ j : Fin L, (∀ k : Fin L, k < j → x k = y k) → j ∈ D → x j = y j) :
    S.card ≤ T.card ^ (L - D.card) := by
  classical
  let F : Finset (Fin L) := Finset.univ \ D
  have hFcard : F.card = L - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  let proj : (Fin L → α) → (F → α) := fun x i => x i.1
  have hinj : Set.InjOn proj S := by
    intro x hx y hy hxy
    have hfree : ∀ i ∉ D, x i = y i := by
      intro i hi
      have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      exact congrFun hxy ⟨i, hiF⟩
    funext j
    have hall : ∀ m : ℕ, ∀ j : Fin L, j.val = m → x j = y j := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro j hj
        by_cases hjD : j ∈ D
        · apply hdet x hx y hy hfree j _ hjD
          intro k hkj
          exact ih k.val (by omega) k rfl
        · exact hfree j hjD
    exact hall j.val j rfl
  have hsub : S.image proj ⊆ Fintype.piFinset (fun _ : F => T) := by
    intro g hg
    rw [Finset.mem_image] at hg
    rcases hg with ⟨x, hx, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact hmem x hx i.1
  calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset (fun _ : F => T)).card := Finset.card_le_card hsub
    _ = ∏ _i : F, T.card := Fintype.card_piFinset _
    _ = T.card ^ F.card := by simp
    _ = T.card ^ (L - D.card) := by rw [hFcard]

private lemma card_validTuples_le {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    {n : ℕ} (hn : 1 ≤ n) (r : Setoid (Fin (2 * n))) :
    (validTuples N T n r).card ≤ T.card ^ (2 * n - numClasses r + 1) := by
  classical
  have h2n : 0 < 2 * n := by omega
  let lastIdx : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let Blast : Finset (Fin (2 * n)) := auditBlock r lastIdx
  have hBlast_mem : Blast ∈ blocks r := mem_blocks_auditBlock r lastIdx
  let R := (blocks r).erase Blast
  have hR_card : R.card = numClasses r - 1 := by
    unfold numClasses
    exact Finset.card_erase_of_mem hBlast_mem
  have hmax_lt : ∀ B ∈ R, ∀ e ∈ B, e.val < 2 * n - 1 := by
    intro B hB e he
    have hBne : B ≠ Blast := (Finset.mem_erase.mp hB).1
    have hBmem : B ∈ blocks r := (Finset.mem_erase.mp hB).2
    have hne_last : e ≠ lastIdx := by
      intro hEq
      subst hEq
      exact hBne (block_eq_auditBlock r hBmem he)
    have hlt := e.isLt
    have hval_ne : e.val ≠ 2 * n - 1 := fun hv => hne_last (Fin.ext hv)
    omega
  let maxNext : Finset (Fin (2 * n)) → Fin (2 * n) := fun B =>
    if h : B ∈ R then
      ⟨(B.max' (setoid_block_nonempty r (Finset.mem_erase.mp h).2)).val + 1, by
        have hm := hmax_lt B h _ (Finset.max'_mem B (setoid_block_nonempty r (Finset.mem_erase.mp h).2))
        omega⟩
    else ⟨0, h2n⟩
  let D : Finset (Fin (2 * n)) := R.image maxNext
  have hD_card : D.card = numClasses r - 1 := by
    rw [← hR_card]
    apply Finset.card_image_of_injOn
    intro B1 hB1 B2 hB2 heq
    have hB1' : B1 ∈ R := hB1
    have hB2' : B2 ∈ R := hB2
    dsimp only [maxNext] at heq
    simp only [hB1', hB2', ↓reduceDIte] at heq
    simp only [Fin.mk.injEq] at heq
    have hm1 := Finset.max'_mem B1 (setoid_block_nonempty r (Finset.mem_erase.mp hB1).2)
    have hm2 := Finset.max'_mem B2 (setoid_block_nonempty r (Finset.mem_erase.mp hB2).2)
    have heq_el : B1.max' (setoid_block_nonempty r (Finset.mem_erase.mp hB1).2) =
        B2.max' (setoid_block_nonempty r (Finset.mem_erase.mp hB2).2) := Fin.ext (by omega)
    rw [← heq_el] at hm2
    exact (block_eq_auditBlock r (Finset.mem_erase.mp hB1).2 hm1).trans
      (block_eq_auditBlock r (Finset.mem_erase.mp hB2).2 hm2).symm
  have hnum_pos : 1 ≤ numClasses r := Finset.card_pos.mpr ⟨Blast, hBlast_mem⟩
  have hnum_le : numClasses r ≤ 2 * n := by
    have h := audit_numClasses_le_card r
    simpa using h
  have hexp : 2 * n - D.card = 2 * n - numClasses r + 1 := by omega
  rw [← hexp]
  apply card_fin_fun_of_determined T (validTuples N T n r)
  · intro x hx i
    exact ((Finset.mem_filter.mp hx).2.1 i).1
  · intro x hx y hy _ j hlt hjD
    rw [Finset.mem_image] at hjD
    rcases hjD with ⟨B, hB, rfl⟩
    have hBmem : B ∈ blocks r := (Finset.mem_erase.mp hB).2
    have hBne : B.Nonempty := setoid_block_nonempty r hBmem
    set e0 := B.max' hBne
    have he0_mem : e0 ∈ B := Finset.max'_mem B hBne
    have he0_lt : e0.val < 2 * n - 1 := hmax_lt B hB e0 he0_mem
    have hnext_e0 : nextIndex n e0 = maxNext B := by
      apply Fin.ext
      simp only [nextIndex, maxNext, hB, ↓reduceDIte]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum_x : (∑ e ∈ B, (x e - x (nextIndex n e))) = 0 := (Finset.mem_filter.mp hx).2.2 B hBmem
    have hsum_y : (∑ e ∈ B, (y e - y (nextIndex n e))) = 0 := (Finset.mem_filter.mp hy).2.2 B hBmem
    rw [← Finset.add_sum_erase B _ he0_mem] at hsum_x hsum_y
    have hrest_eq : (∑ e ∈ B.erase e0, (x e - x (nextIndex n e))) =
        ∑ e ∈ B.erase e0, (y e - y (nextIndex n e)) := by
      apply Finset.sum_congr rfl
      intro e he
      have he_ne : e ≠ e0 := (Finset.mem_erase.mp he).1
      have he_B : e ∈ B := (Finset.mem_erase.mp he).2
      have he_le : e ≤ e0 := Finset.le_max' B e he_B
      have he_lt_e0 : e.val < e0.val := lt_of_le_of_ne he_le (fun hv => he_ne (Fin.ext hv))
      have he_lt_j : e < maxNext B := by
        simp only [Fin.lt_def, maxNext, hB, ↓reduceDIte]; omega
      have hne_lt_j : nextIndex n e < maxNext B := by
        simp only [Fin.lt_def, nextIndex, maxNext, hB, ↓reduceDIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hlt e he_lt_j, hlt (nextIndex n e) hne_lt_j]
    have he0_lt_j : e0 < maxNext B := by
      simp only [Fin.lt_def, maxNext, hB, ↓reduceDIte]; omega
    have hxe0 : x e0 = y e0 := hlt e0 he0_lt_j
    rw [hnext_e0, hxe0, hrest_eq] at hsum_x
    rw [hnext_e0] at hsum_y
    have hdiff : y e0 - x (maxNext B) = y e0 - y (maxNext B) := by
      have := hsum_x.trans hsum_y.symm
      exact add_right_cancel this
    exact sub_right_inj.mp hdiff

private noncomputable def chainPrev {N : ℕ} [NeZero N] {r k : ℕ} (t₀ : ZMod N)
    (v : Fin (2 * (k * r)) → ZMod N) (e : Fin (2 * (k * r))) : ZMod N :=
  if h : e.val % r = 0 then t₀ else v ⟨e.val - 1, by have := e.isLt; omega⟩

private noncomputable def chainSign {N : ℕ} [NeZero N] (r k : ℕ)
    (e : Fin (2 * (k * r))) : ZMod N :=
  if e.val < k * r then 1 else -1

private noncomputable def chainDiff {N : ℕ} [NeZero N] {r k : ℕ} (t₀ : ZMod N)
    (v : Fin (2 * (k * r)) → ZMod N) (e : Fin (2 * (k * r))) : ZMod N :=
  chainSign r k e * (chainPrev t₀ v e - v e)

private noncomputable def validChainTuples (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (r k : ℕ) (t₀ : ZMod N) (p : Setoid (Fin (2 * (k * r)))) :
    Finset (Fin (2 * (k * r)) → ZMod N) := by
  classical
  exact Finset.univ.filter (fun v =>
    (∀ e, v e ∈ T ∧ chainPrev t₀ v e ≠ v e) ∧
    ∀ B ∈ blocks p, (∑ e ∈ B, chainDiff t₀ v e) = 0)

private lemma chainSign_mul_self {N : ℕ} [NeZero N] (r k : ℕ) (e : Fin (2 * (k * r))) :
    chainSign (N := N) r k e * chainSign (N := N) r k e = 1 := by
  unfold chainSign
  split_ifs <;> ring

private lemma card_validChainTuples_le {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (t₀ : ZMod N) (p : Setoid (Fin (2 * (k * r)))) :
    (validChainTuples N T r k t₀ p).card ≤ T.card ^ (2 * (k * r) - numClasses p) := by
  classical
  have h2kr : 0 < 2 * (k * r) := by
    have : 1 ≤ k * r := Nat.mul_le_mul hk hr
    omega
  let maxEl : Finset (Fin (2 * (k * r))) → Fin (2 * (k * r)) := fun B =>
    if h : B ∈ blocks p then B.max' (setoid_block_nonempty p h) else ⟨0, h2kr⟩
  let D : Finset (Fin (2 * (k * r))) := (blocks p).image maxEl
  have hD_card : D.card = numClasses p := by
    unfold numClasses
    apply Finset.card_image_of_injOn
    intro B1 hB1 B2 hB2 heq
    have hB1' : B1 ∈ blocks p := hB1
    have hB2' : B2 ∈ blocks p := hB2
    dsimp only [maxEl] at heq
    simp only [hB1', hB2', ↓reduceDIte] at heq
    have hm1 := Finset.max'_mem B1 (setoid_block_nonempty p hB1)
    have hm2 := Finset.max'_mem B2 (setoid_block_nonempty p hB2)
    rw [← heq] at hm2
    exact (block_eq_auditBlock p hB1 hm1).trans (block_eq_auditBlock p hB2 hm2).symm
  rw [← hD_card]
  apply card_fin_fun_of_determined T (validChainTuples N T r k t₀ p)
  · intro x hx i
    exact ((Finset.mem_filter.mp hx).2.1 i).1
  · intro x hx y hy _ j hlt hjD
    rw [Finset.mem_image] at hjD
    rcases hjD with ⟨B, hB, rfl⟩
    have hBne : B.Nonempty := setoid_block_nonempty p hB
    set e0 := B.max' hBne
    have he0_mem : e0 ∈ B := Finset.max'_mem B hBne
    have hmax_eq : maxEl B = e0 := by simp [maxEl, hB, e0]
    rw [hmax_eq] at hlt ⊢
    have hprev_eq : ∀ e : Fin (2 * (k * r)), e ≤ e0 → chainPrev t₀ x e = chainPrev t₀ y e := by
      intro e he
      unfold chainPrev
      split_ifs with hmod
      · rfl
      · apply hlt
        have hpos : 0 < e.val := by
          by_contra h0
          have hv : e.val = 0 := by omega
          exact hmod (by simp [hv])
        simp only [Fin.lt_def]
        have : e.val ≤ e0.val := he
        omega
    have hsum_x : (∑ e ∈ B, chainDiff t₀ x e) = 0 := (Finset.mem_filter.mp hx).2.2 B hB
    have hsum_y : (∑ e ∈ B, chainDiff t₀ y e) = 0 := (Finset.mem_filter.mp hy).2.2 B hB
    rw [← Finset.add_sum_erase B _ he0_mem] at hsum_x hsum_y
    have hrest_eq : (∑ e ∈ B.erase e0, chainDiff t₀ x e) = ∑ e ∈ B.erase e0, chainDiff t₀ y e := by
      apply Finset.sum_congr rfl
      intro e he
      have he_ne : e ≠ e0 := (Finset.mem_erase.mp he).1
      have he_B : e ∈ B := (Finset.mem_erase.mp he).2
      have he_le : e ≤ e0 := Finset.le_max' B e he_B
      have he_lt : e < e0 := lt_of_le_of_ne he_le he_ne
      unfold chainDiff
      rw [hprev_eq e he_le, hlt e he_lt]
    rw [hrest_eq] at hsum_x
    have hdiff_eq : chainDiff t₀ x e0 = chainDiff t₀ y e0 :=
      add_right_cancel (hsum_x.trans hsum_y.symm)
    unfold chainDiff at hdiff_eq
    have hmul := congrArg (fun z => chainSign (N := N) r k e0 * z) hdiff_eq
    simp only [← mul_assoc, chainSign_mul_self, one_mul] at hmul
    rw [hprev_eq e0 le_rfl] at hmul
    exact sub_right_inj.mp hmul



-- =========================================================================
-- Part 6: Master Moment Bounds (Event 2 & Event 3)
-- =========================================================================

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma prod_le_one_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  have h := prod_le_prod_nonneg s f (fun _ => 1) hf0 hf1
  simpa using h

private lemma bernoulli_markov {N : ℕ} [NeZero N] {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (E : Finset (ZMod N) → Prop) (X : Finset (ZMod N) → ℝ)
    (hXnn : ∀ Ω, 0 ≤ X Ω) {c : ℝ} (hc : 0 < c)
    (hEc : ∀ Ω, E Ω → c ≤ X Ω) :
    bernoulliProbabilityGeneric τ E ≤ (E_bernoulli N τ (fun Ω => (X Ω : ℂ))).re / c := by
  classical
  rw [le_div_iff₀ hc]
  unfold bernoulliProbabilityGeneric E_bernoulli
  rw [Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_le_sum
  intro Ω _
  have hw : 0 ≤ τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) :=
    mul_nonneg (pow_nonneg hτ0 _) (pow_nonneg (by linarith) _)
  rw [ZMod.card N]
  have hre : (((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) * (X Ω : ℂ)).re =
      τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) * X Ω := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  by_cases hE : E Ω
  · simp only [hE, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hEc Ω hE) hw
  · simp only [hE, ↓reduceIte, zero_mul]
    exact mul_nonneg hw (hXnn Ω)

private lemma exp_neg_three_ge : (16 / 1000 : ℝ) ≤ Real.exp (-3 : ℝ) := by
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp (3 : ℝ) ≤ 27 := by
    have h1 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [Real.exp_neg]
  calc (16 / 1000 : ℝ) ≤ (27 : ℝ)⁻¹ := by norm_num
    _ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) he3

private lemma exp_neg_three_ge_inv40 : (1 / 40 : ℝ) ≤ Real.exp (-3 : ℝ) := by
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp (3 : ℝ) ≤ 27 := by
    have h1 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [Real.exp_neg]
  calc (1 / 40 : ℝ) ≤ (27 : ℝ)⁻¹ := by norm_num
    _ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) he3

private lemma mat_pow_apply_tuple {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ∀ (m : ℕ) (i j : ι),
    (A ^ (m + 1)) i j =
      ∑ t : Fin m → ι,
        ∏ e : Fin (m + 1),
          A (if h0 : e.val = 0 then i else t ⟨e.val - 1, by have := e.isLt; omega⟩)
            (if hm : e.val = m then j else t ⟨e.val, by have := e.isLt; omega⟩) := by
  intro m
  induction m with
  | zero =>
    intro i j
    simp only [zero_add, pow_one]
    have : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩, fun f => funext (fun x => Fin.elim0 x)⟩
    rw [Fintype.sum_unique]
    simp
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hsum : (∑ k : ι, (∑ t : Fin m → ι,
        ∏ e : Fin (m + 1),
          A (if h0 : e.val = 0 then i else t ⟨e.val - 1, by have := e.isLt; omega⟩)
            (if hm : e.val = m then k else t ⟨e.val, by have := e.isLt; omega⟩)) * A k j) =
      ∑ p : (Fin m → ι) × ι,
        (∏ e : Fin (m + 1),
          A (if h0 : e.val = 0 then i else p.1 ⟨e.val - 1, by have := e.isLt; omega⟩)
            (if hm : e.val = m then p.2 else p.1 ⟨e.val, by have := e.isLt; omega⟩)) * A p.2 j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [hsum]
    let splitEquiv : (Fin (m + 1) → ι) ≃ (Fin m → ι) × ι :=
      { toFun := fun t => (fun e => t e.castSucc, t (Fin.last m))
        invFun := fun p e => if h : e = Fin.last m then p.2 else p.1 (e.castPred h)
        left_inv := fun t => by
          funext e
          by_cases h : e = Fin.last m
          · subst h; simp
          · simp [h, Fin.castSucc_castPred]
        right_inv := fun ⟨t, k⟩ => by
          ext e
          · simp [Fin.castSucc_ne_last, Fin.castPred_castSucc]
          · simp }
    rw [← Equiv.sum_comp splitEquiv]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [splitEquiv]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl
      intro e _
      have he_ne_last : e.val ≠ m + 1 := by have := e.isLt; omega
      simp only [Fin.val_castSucc, he_ne_last, ↓reduceDIte]
      have harg1 : (if h0 : e.val = 0 then i else t (Fin.castSucc ⟨e.val - 1, by have := e.isLt; omega⟩)) =
          (if h0 : e.val = 0 then i else t ⟨e.val - 1, by have := e.isLt; omega⟩) := by
        by_cases h0 : e.val = 0 <;> simp [h0]
      have harg2 : (if hm : e.val = m then t (Fin.last m) else t (Fin.castSucc ⟨e.val, by have := e.isLt; omega⟩)) =
          t ⟨e.val, by have := e.isLt; omega⟩ := by
        by_cases hm : e.val = m
        · simp only [hm, ↓reduceDIte]; exact congrArg t (Fin.ext (by simp))
        · simp only [hm, ↓reduceDIte]; exact congrArg t (Fin.ext rfl)
      exact congrArg₂ A harg1 harg2
    · simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      rfl

private lemma trace_pow_succ_eq_cycle {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (m : ℕ) :
    (A ^ (m + 1)).trace =
      ∑ t : Fin (m + 1) → ι, ∏ e : Fin (m + 1),
        A (t e) (t ⟨(e.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
  have htr : (A ^ (m + 1)).trace = ∑ i : ι, (A ^ (m + 1)) i i := rfl
  have htr2 : (∑ i : ι, (A ^ (m + 1)) i i) =
      ∑ i : ι, ∑ u : Fin m → ι,
        ∏ e : Fin (m + 1),
          A (if h0 : e.val = 0 then i else u ⟨e.val - 1, by have := e.isLt; omega⟩)
            (if hm : e.val = m then i else u ⟨e.val, by have := e.isLt; omega⟩) :=
    Finset.sum_congr rfl (fun i _ => mat_pow_apply_tuple A m i i)
  rw [htr, htr2]
  have hsum_prod : (∑ i : ι, ∑ u : Fin m → ι,
        ∏ e : Fin (m + 1),
          A (if h0 : e.val = 0 then i else u ⟨e.val - 1, by have := e.isLt; omega⟩)
            (if hm : e.val = m then i else u ⟨e.val, by have := e.isLt; omega⟩)) =
      ∑ p : ι × (Fin m → ι),
        ∏ e : Fin (m + 1),
          A (if h0 : e.val = 0 then p.1 else p.2 ⟨e.val - 1, by have := e.isLt; omega⟩)
            (if hm : e.val = m then p.1 else p.2 ⟨e.val, by have := e.isLt; omega⟩) :=
    (Fintype.sum_prod_type (fun p : ι × (Fin m → ι) =>
      ∏ e : Fin (m + 1),
        A (if h0 : e.val = 0 then p.1 else p.2 ⟨e.val - 1, by have := e.isLt; omega⟩)
          (if hm : e.val = m then p.1 else p.2 ⟨e.val, by have := e.isLt; omega⟩))).symm
  rw [hsum_prod]
  symm
  apply Finset.sum_bij (fun (t : Fin (m + 1) → ι) _ => (t 0, fun e : Fin m => t e.succ))
  · intro _ _; exact Finset.mem_univ _
  · intro t1 _ t2 _ heq
    have h0 : t1 0 = t2 0 := congrArg Prod.fst heq
    have hrest := congrArg Prod.snd heq
    funext e
    refine Fin.cases h0 (fun j => congrFun hrest j) e
  · intro ⟨i, u⟩ _
    refine ⟨Fin.cons i u, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · simp
    · funext j; simp
  · intro t _
    dsimp only
    apply Finset.prod_congr rfl
    intro e _
    have harg1 : t e = (if h0 : e.val = 0 then t 0 else t (Fin.succ ⟨e.val - 1, by have := e.isLt; omega⟩)) := by
      by_cases h0 : e.val = 0
      · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0
      · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
    have harg2 : t ⟨(e.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
        (if hm : e.val = m then t 0 else t (Fin.succ ⟨e.val, by have := e.isLt; omega⟩)) := by
      by_cases hm : e.val = m
      · simp only [hm, ↓reduceDIte]; congr 1; exact Fin.ext (by simp [Nat.mod_self])
      · simp only [hm, ↓reduceDIte]; congr 1; exact Fin.ext (by
          have := e.isLt; simp [Nat.mod_eq_of_lt (by omega : e.val + 1 < m + 1)])
    exact congrArg₂ A harg1 harg2

private lemma trace_pow_eq_cycle {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    (A ^ (2 * n)).trace = ∑ t : Fin (2 * n) → ι, ∏ e : Fin (2 * n), A (t e) (t (nextIndex n e)) := by
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  have htr : (A ^ (2 * n)).trace = (A ^ ((2 * n - 1) + 1)).trace := by rw [← h2n]
  rw [htr, trace_pow_succ_eq_cycle]
  let ef : Fin (2 * n) ≃ Fin ((2 * n - 1) + 1) := finCongr h2n
  symm
  apply Finset.sum_bij (fun (t : Fin (2 * n) → ι) _ => fun e => t (ef.symm e))
  · intro _ _; exact Finset.mem_univ _
  · intro t1 _ t2 _ heq
    funext e
    have h := congrFun heq (ef e)
    simpa using h
  · intro u _
    refine ⟨fun e => u (ef e), Finset.mem_univ _, ?_⟩
    funext e; simp
  · intro t _
    symm
    rw [← Equiv.prod_comp ef]
    apply Finset.prod_congr rfl
    intro e _
    have h1 : ef.symm (ef e) = e := ef.symm_apply_apply e
    have h2 : ef.symm ⟨((ef e).val + 1) % ((2 * n - 1) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
        nextIndex n e := by
      apply Fin.ext
      change ((e.val + 1) % ((2 * n - 1) + 1)) = (e.val + 1) % (2 * n)
      rw [← h2n]
    exact congrArg₂ A (congrArg t h1) (congrArg t h2)

private lemma trace_H0_pow_eq {N : ℕ} [NeZero N] (T Ω : Finset (ZMod N))
    {n : ℕ} (hn : 1 ≤ n) :
    ((H0_mat N T Ω) ^ (2 * n)).trace =
    ∑ t ∈ (Finset.univ : Finset (Fin (2 * n) → ZMod N)).filter
        (fun t => ∀ j, t j ∈ T ∧ t j ≠ t (nextIndex n j)),
      ∑ w : Fin (2 * n) → ZMod N,
        if (∀ j, w j ∈ Ω) then
          ∏ e : Fin (2 * n), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((w e).val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ))
        else 0 := by
  classical
  set ValidEdge := (Finset.univ : Finset (Fin (2 * n) → ZMod N)).filter
    (fun t => ∀ j, t j ∈ T ∧ t j ≠ t (nextIndex n j))
  rw [trace_pow_eq_cycle (H0_mat N T Ω) hn]
  have hbij : (∑ t : Fin (2 * n) → T, ∏ e : Fin (2 * n), H0_mat N T Ω (t e) (t (nextIndex n e))) =
      ∑ t ∈ ValidEdge, ∏ e : Fin (2 * n),
        (- ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (w.val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ))) := by
    have hsub_sum : (∑ t : Fin (2 * n) → T, ∏ e : Fin (2 * n), H0_mat N T Ω (t e) (t (nextIndex n e))) =
        ∑ t ∈ (Finset.univ : Finset (Fin (2 * n) → T)).filter (fun t => ∀ e, t e ≠ t (nextIndex n e)),
          ∏ e : Fin (2 * n), H0_mat N T Ω (t e) (t (nextIndex n e)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro t _ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at ht
      rcases ht with ⟨e0, he0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e0) (by simp [H0_mat, he0])
    rw [hsub_sum]
    apply Finset.sum_bij (fun t _ e => (t e).val)
    · intro t ht
      have hne := (Finset.mem_filter.mp ht).2
      simp only [ValidEdge, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      exact ⟨(t j).property, fun h => hne j (Subtype.ext h)⟩
    · intro t1 _ t2 _ heq
      funext e
      exact Subtype.ext (congrFun heq e)
    · intro t ht
      have hprop := (Finset.mem_filter.mp ht).2
      refine ⟨fun e => ⟨t e, (hprop e).1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      exact (hprop e).2 (congrArg Subtype.val he)
    · intro t ht
      have hne := (Finset.mem_filter.mp ht).2
      apply Finset.prod_congr rfl
      intro e _
      unfold H0_mat
      simp only [hne e, ↓reduceIte]
      apply congrArg (fun z : ℂ => -z)
      apply Finset.sum_congr rfl
      intro w _
      exact exp_zmod_sub w (t e).val (t (nextIndex n e)).val
  rw [hbij]
  apply Finset.sum_congr rfl
  intro t _
  have hneg : (∏ e : Fin (2 * n),
      (- ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (w.val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ)))) =
      ∏ e : Fin (2 * n), ∑ w : ZMod N,
        if w ∈ Ω then
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (w.val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ))
        else 0 := by
    have h1 : (∏ e : Fin (2 * n),
        (- ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (w.val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ)))) =
        (-1 : ℂ) ^ (2 * n) * ∏ e : Fin (2 * n),
          ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (w.val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ)) := by
      simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    rw [h1, pow_mul, neg_one_sq, one_pow, one_mul]
    apply Finset.prod_congr rfl
    intro e _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr (by ext w; simp) (fun _ _ => rfl)
  rw [hneg, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : ∀ j, w j ∈ Ω
  · simp only [hw, implies_true, ↓reduceIte]
  · simp only [eq_false hw, ↓reduceIte]
    push Not at hw
    rcases hw with ⟨j0, hj0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])

private lemma expected_trace_H0_pow_le {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 20) :
    (E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace)).re ≤
      ∑ b ∈ Finset.Icc 1 n,
        (4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b := by
  classical
  set ValidEdge := (Finset.univ : Finset (Fin (2 * n) → ZMod N)).filter
    (fun t => ∀ j, t j ∈ T ∧ t j ≠ t (nextIndex n j))
  have htrace_eq : ∀ Ω : Finset (ZMod N),
      ((H0_mat N T Ω) ^ (2 * n)).trace =
      ∑ t ∈ ValidEdge, ∑ w : Fin (2 * n) → ZMod N,
        if (∀ j, w j ∈ Ω) then
          ∏ e : Fin (2 * n), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((w e).val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ))
        else 0 := fun Ω => trace_H0_pow_eq T Ω hn
  have hE_eq : E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace) =
      ∑ r : Setoid (Fin (2 * n)),
        (((validTuples N T n r).card : ℂ) * (N : ℂ) ^ numClasses r *
          ∏ B ∈ blocks r, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))) := by
    have hE_lin : E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace) =
        ∑ t ∈ ValidEdge,
          E_bernoulli N τ (fun Ω => ∑ w : Fin (2 * n) → ZMod N,
            if (∀ j, w j ∈ Ω) then
              ∏ e : Fin (2 * n), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((w e).val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ))
            else 0) := by
      unfold E_bernoulli
      simp_rw [htrace_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hE_lin]
    have hinner : ∀ t ∈ ValidEdge,
        E_bernoulli N τ (fun Ω => ∑ w : Fin (2 * n) → ZMod N,
          if (∀ j, w j ∈ Ω) then
            ∏ e : Fin (2 * n), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((w e).val : ℂ) * ((t e - t (nextIndex n e)).val : ℂ) / (N : ℂ))
          else 0) =
        ∑ r : Setoid (Fin (2 * n)),
          (if (∀ B ∈ blocks r, ∑ e ∈ B, (t e - t (nextIndex n e)) = 0) then (N : ℂ) ^ numClasses r else 0) *
            ∏ B ∈ blocks r, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)) := by
      intro t _
      rw [bernoulli_sum_tuple_eq, setoid_cumulant_expansion (by omega)]
      apply Finset.sum_congr rfl
      intro r _
      rw [omegaLe_char_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : ValidEdge.filter (fun t => ∀ B ∈ blocks r, ∑ e ∈ B, (t e - t (nextIndex n e)) = 0) =
        validTuples N T n r := by
      ext t
      simp only [ValidEdge, validTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hE_eq]
  have hre_le : (∑ r : Setoid (Fin (2 * n)),
        (((validTuples N T n r).card : ℂ) * (N : ℂ) ^ numClasses r *
          ∏ B ∈ blocks r, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)))).re ≤
      ∑ r ∈ (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
          (fun r => ∀ B ∈ blocks r, 2 ≤ B.card),
        ((T.card : ℝ) ^ (2 * n - numClasses r + 1) * (2 * τ * (N : ℝ)) ^ numClasses r *
          ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) := by
    calc _
        ≤ ‖∑ r : Setoid (Fin (2 * n)),
            (((validTuples N T n r).card : ℂ) * (N : ℂ) ^ numClasses r *
              ∏ B ∈ blocks r, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)))‖ := Complex.re_le_norm _
      _ ≤ ∑ r : Setoid (Fin (2 * n)),
            ‖((validTuples N T n r).card : ℂ) * (N : ℂ) ^ numClasses r *
              ∏ B ∈ blocks r, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ r ∈ (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
              (fun r => ∀ B ∈ blocks r, 2 ≤ B.card),
            ‖((validTuples N T n r).card : ℂ) * (N : ℂ) ^ numClasses r *
              ∏ B ∈ blocks r, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))‖ := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro r _ hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hr
          rcases hr with ⟨B, hB, hBlt⟩
          have hBcard1 : B.card = 1 := le_antisymm (by omega) (Finset.card_pos.mpr (setoid_block_nonempty r hB))
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hBcard1
          have hemp : validTuples N T n r = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro t ht
            have h1 := (Finset.mem_filter.mp ht).2.1 e0
            have h2 := (Finset.mem_filter.mp ht).2.2 B hB
            rw [he0, Finset.sum_singleton] at h2
            exact h1.2 (sub_eq_zero.mp h2)
          simp [hemp]
      _ ≤ ∑ r ∈ (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
              (fun r => ∀ B ∈ blocks r, 2 ≤ B.card),
            ((T.card : ℝ) ^ (2 * n - numClasses r + 1) * (2 * τ * (N : ℝ)) ^ numClasses r *
              ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hge2 : ∀ B ∈ blocks r, 2 ≤ B.card := (Finset.mem_filter.mp hr).2
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast, norm_prod]
          have hcard_le : ((validTuples N T n r).card : ℝ) ≤ (T.card : ℝ) ^ (2 * n - numClasses r + 1) := by
            exact_mod_cast card_validTuples_le T hn r
          have hprod_le : (∏ B ∈ blocks r, ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖) ≤
              (2 * τ) ^ numClasses r * ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ) := by
            have h1 : ∀ B ∈ blocks r,
                ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖ ≤
                  (2 * τ) * ((B.card - 1).factorial : ℝ) := by
              intro B hB
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
                Real.norm_eq_abs]
              exact abs_F_poly_le_two_tau_factorial (hge2 B hB) hτ0 hτ1
            calc (∏ B ∈ blocks r, ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖)
                ≤ ∏ B ∈ blocks r, ((2 * τ) * ((B.card - 1).factorial : ℝ)) :=
                  prod_le_prod_nonneg _ _ _ (fun _ _ => norm_nonneg _) h1
              _ = (2 * τ) ^ numClasses r * ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
          have hmul_le : ((validTuples N T n r).card : ℝ) * (N : ℝ) ^ numClasses r *
              (∏ B ∈ blocks r, ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖) ≤
              ((T.card : ℝ) ^ (2 * n - numClasses r + 1)) * (N : ℝ) ^ numClasses r *
                ((2 * τ) ^ numClasses r * ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
            · exact hprod_le
            · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
            · positivity
          calc _ ≤ _ := hmul_le
            _ = (T.card : ℝ) ^ (2 * n - numClasses r + 1) * (2 * τ * (N : ℝ)) ^ numClasses r *
                  ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ) := by
                rw [mul_pow]; ring
  refine hre_le.trans ?_
  have hmaps : ∀ r ∈ (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
      (fun r => ∀ B ∈ blocks r, 2 ≤ B.card), numClasses r ∈ Finset.Icc 1 n := by
    intro r hr
    have hge2 := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_Icc]
    refine ⟨Finset.card_pos.mpr ⟨_, mem_blocks_auditBlock r ⟨0, by omega⟩⟩, ?_⟩
    have hsum := setoid_blocks_sum_card r
    have hge : 2 * (blocks r).card ≤ ∑ B ∈ blocks r, B.card := by
      calc 2 * (blocks r).card = ∑ _B ∈ blocks r, 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ blocks r, B.card := Finset.sum_le_sum (fun B hB => hge2 B hB)
    rw [hsum, Fintype.card_fin] at hge
    unfold numClasses; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro b _
  have hfilt_eq : ((Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
      (fun r => ∀ B ∈ blocks r, 2 ≤ B.card)).filter (fun r => numClasses r = b) =
      (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
        (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hfilt_eq]
  have hpull : (∑ r ∈ (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
        (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card),
        (T.card : ℝ) ^ (2 * n - numClasses r + 1) * (2 * τ * (N : ℝ)) ^ numClasses r *
          ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ)) =
      (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b *
        ∑ r ∈ (Finset.univ : Finset (Setoid (Fin (2 * n)))).filter
          (fun r => numClasses r = b ∧ ∀ B ∈ blocks r, 2 ≤ B.card),
          ∏ B ∈ blocks r, ((B.card - 1).factorial : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [(Finset.mem_filter.mp hr).2.1]
  rw [hpull]
  have hdw := sum_derangement_weight_le (2 * n) b
  have h4n : (2 * ((2 * n : ℕ) : ℝ)) = 4 * (n : ℝ) := by push_cast; ring
  rw [h4n] at hdw
  calc (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b * _
      ≤ (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b * (4 * (n : ℝ)) ^ (2 * n - b) :=
        mul_le_mul_of_nonneg_left hdw (by positivity)
    _ = (4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b := by ring

private lemma hermitian_trace_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ i : ι, ((hA.eigenvalues i : ℂ) ^ m) := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = U * D * U.conjTranspose := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hU : U.conjTranspose * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hU2 : U * U.conjTranspose = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have hpow : A ^ m = U * D ^ m * U.conjTranspose := by
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact hU2.symm
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      calc U * D ^ m * U.conjTranspose * (U * D * U.conjTranspose)
          = U * D ^ m * (U.conjTranspose * U) * D * U.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * U.conjTranspose := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  have hDpow : D ^ m = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ m) := by
    simp [D, Matrix.diagonal_pow]
  rw [hDpow, Matrix.trace_diagonal]

private lemma event2_eigenvalue_tail {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 20)
    (hsmall : 32 * (n : ℝ) * (T.card : ℝ) ≤ (1 / 1000 : ℝ) * (τ * (N : ℝ))) :
    bernoulliProbabilityGeneric τ (fun Ω =>
      ∃ i : T, τ * (N : ℝ) / 8 < |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i|) ≤
      (T.card : ℝ) * (n : ℝ) * Real.exp (-3 * (n : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < (τ * (N : ℝ) / 8) ^ (2 * n) := by positivity
  have hmarkov := bernoulli_markov (le_of_lt hτ0) (by linarith)
    (fun Ω => ∃ i : T, τ * (N : ℝ) / 8 < |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i|)
    (fun Ω => (((H0_mat N T Ω) ^ (2 * n)).trace).re)
    (fun Ω => by
      rw [hermitian_trace_pow_eq_sum_eigenvalues (Matrix.IsHermitian.ext (H0_conjugate N T Ω)) (2 * n)]
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro i _
      rw [← Complex.ofReal_pow, Complex.ofReal_re, pow_mul]
      exact pow_nonneg (sq_nonneg _) n)
    hc_pos
    (fun Ω ⟨i0, hi0⟩ => by
      rw [hermitian_trace_pow_eq_sum_eigenvalues (Matrix.IsHermitian.ext (H0_conjugate N T Ω)) (2 * n)]
      rw [Complex.re_sum]
      have hterm : (τ * (N : ℝ) / 8) ^ (2 * n) ≤
          ((((Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i0 : ℂ) ^ (2 * n))).re := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have habs : ((Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i0) ^ (2 * n) =
            |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i0| ^ (2 * n) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [habs]
        exact pow_le_pow_left₀ (by positivity) (le_of_lt hi0) (2 * n)
      exact hterm.trans (Finset.single_le_sum
        (f := fun i : T => (((Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i : ℂ) ^ (2 * n)).re)
        (fun i _ => by
          rw [← Complex.ofReal_pow, Complex.ofReal_re, pow_mul]
          exact pow_nonneg (sq_nonneg _) n) (Finset.mem_univ i0)))
  have hEre_eq : (E_bernoulli N τ (fun Ω => ((((H0_mat N T Ω) ^ (2 * n)).trace).re : ℂ))).re =
      (E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace)).re := by
    unfold E_bernoulli
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro Ω _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  rw [hEre_eq] at hmarkov
  refine hmarkov.trans ?_
  have hexp := expected_trace_H0_pow_le T hn hτ0 hτ1
  have hdiv : (E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace)).re /
      (τ * (N : ℝ) / 8) ^ (2 * n) ≤
      (∑ b ∈ Finset.Icc 1 n,
        (4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b) /
      (τ * (N : ℝ) / 8) ^ (2 * n) :=
    div_le_div_of_nonneg_right hexp (le_of_lt hc_pos)
  refine hdiv.trans ?_
  rw [Finset.sum_div]
  calc ∑ b ∈ Finset.Icc 1 n,
        (4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b + 1) * (2 * τ * (N : ℝ)) ^ b /
        (τ * (N : ℝ) / 8) ^ (2 * n)
      ≤ ∑ _b ∈ Finset.Icc 1 n, (T.card : ℝ) * Real.exp (-3 * (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro b hb
        rw [Finset.mem_Icc] at hb
        have hτN : 0 < τ * (N : ℝ) := mul_pos hτ0 hNpos
        have hsplit : 2 * n = (2 * n - b) + b := by omega
        have hden : (τ * (N : ℝ) / 8) ^ (2 * n) =
            (τ * (N : ℝ) / 8) ^ (2 * n - b) * (τ * (N : ℝ) / 8) ^ b := by
          conv_lhs => rw [hsplit, pow_add]
        have hterm_eq : (4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b + 1) *
              (2 * τ * (N : ℝ)) ^ b / (τ * (N : ℝ) / 8) ^ (2 * n) =
            (T.card : ℝ) * (32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * n - b) * (16 : ℝ) ^ b := by
          rw [hden, pow_succ]
          have h1 : (4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b) /
              (τ * (N : ℝ) / 8) ^ (2 * n - b) =
              (32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * n - b) := by
            rw [← mul_pow, ← div_pow]
            congr 1
            rw [div_div_eq_mul_div]; ring
          have h2 : (2 * τ * (N : ℝ)) ^ b / (τ * (N : ℝ) / 8) ^ b = (16 : ℝ) ^ b := by
            rw [← div_pow]
            congr 1
            rw [div_div_eq_mul_div, show 2 * τ * (N : ℝ) * 8 = 16 * (τ * (N : ℝ)) by ring,
              mul_div_cancel_right₀ _ (ne_of_gt hτN)]
          calc (4 * (n : ℝ)) ^ (2 * n - b) * ((T.card : ℝ) ^ (2 * n - b) * (T.card : ℝ)) *
                (2 * τ * (N : ℝ)) ^ b /
                ((τ * (N : ℝ) / 8) ^ (2 * n - b) * (τ * (N : ℝ) / 8) ^ b)
              = (T.card : ℝ) *
                ((4 * (n : ℝ)) ^ (2 * n - b) * (T.card : ℝ) ^ (2 * n - b) / (τ * (N : ℝ) / 8) ^ (2 * n - b)) *
                ((2 * τ * (N : ℝ)) ^ b / (τ * (N : ℝ) / 8) ^ b) := by ring
            _ = _ := by rw [h1, h2]
        rw [hterm_eq]
        have hratio : 32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ)) ≤ 1 / 1000 :=
          (div_le_iff₀ hτN).mpr hsmall
        have hratio_nn : 0 ≤ 32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ)) :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (le_of_lt hτN)
        have hpow1 : (32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * n - b) ≤ (1 / 1000 : ℝ) ^ n := by
          calc (32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * n - b)
              ≤ (1 / 1000 : ℝ) ^ (2 * n - b) := pow_le_pow_left₀ hratio_nn hratio _
            _ ≤ (1 / 1000 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow2 : (16 : ℝ) ^ b ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hb.2
        have hexp_n : (16 / 1000 : ℝ) ^ n ≤ Real.exp (-3 * (n : ℝ)) := by
          have h1 : Real.exp (-3 * (n : ℝ)) = (Real.exp (-3 : ℝ)) ^ n := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [h1]
          exact pow_le_pow_left₀ (by norm_num) exp_neg_three_ge n
        calc (T.card : ℝ) * (32 * (n : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * n - b) * (16 : ℝ) ^ b
            ≤ (T.card : ℝ) * (1 / 1000 : ℝ) ^ n * (16 : ℝ) ^ n := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
              · exact hpow2
              · exact pow_nonneg (by norm_num) _
              · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
          _ = (T.card : ℝ) * (16 / 1000 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
          _ ≤ (T.card : ℝ) * Real.exp (-3 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_n (Nat.cast_nonneg _)
    _ = (T.card : ℝ) * (n : ℝ) * Real.exp (-3 * (n : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private noncomputable def negOmegaCharSum {N : ℕ} [NeZero N]
    (Ω : Finset (ZMod N)) (Δ : ZMod N) : ℂ :=
  - ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (Δ.val : ℂ) / (N : ℂ))

private lemma star_negOmegaCharSum {N : ℕ} [NeZero N]
    (Ω : Finset (ZMod N)) (Δ : ZMod N) :
    star (negOmegaCharSum Ω Δ) = negOmegaCharSum Ω (-Δ) := by
  unfold negOmegaCharSum
  rw [Complex.star_def, map_neg, map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro w _
  rw [← Complex.exp_conj]
  have hconj_arg : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (Δ.val : ℂ) / (N : ℂ)) =
      -2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (Δ.val : ℂ) / (N : ℂ) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hconj_arg, exp_zmod_neg]

private lemma Hextend_eq_negOmegaCharSum {N : ℕ} [NeZero N] (T Ω : Finset (ZMod N))
    (t : ZMod N) (s : T) :
    Hextend N T Ω t s = if t = s.val then 0 else negOmegaCharSum Ω (t - s.val) := by
  unfold Hextend negOmegaCharSum
  by_cases h : t = s.val
  · simp [h]
  · simp only [h, ↓reduceIte]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro w _
    exact exp_zmod_sub w t s.val

private def chainStepPrev {N : ℕ} [NeZero N] {r : ℕ} (t₀ : ZMod N)
    (v : Fin r → ZMod N) (j : Fin r) : ZMod N :=
  if h : j.val = 0 then t₀ else v ⟨j.val - 1, by have := j.isLt; omega⟩

private def isValidChain {N : ℕ} [NeZero N] (T : Finset (ZMod N)) {r : ℕ}
    (t₀ : ZMod N) (v : Fin r → ZMod N) : Prop :=
  ∀ j : Fin r, v j ∈ T ∧ chainStepPrev t₀ v j ≠ v j

private lemma X_value_eq_chain_sum {N : ℕ} [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : ∀ (r : ℕ) (hr : 1 ≤ r) (t₀ : ZMod N),
    X_value N T Ω f r t₀ =
      ∑ v : Fin r → ZMod N,
        if isValidChain T t₀ v then
          sgn_vec f (v ⟨r - 1, by omega⟩) *
          ∏ j : Fin r, negOmegaCharSum Ω (chainStepPrev t₀ v j - v j)
        else 0 := by
  classical
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro t₀
    cases r with
    | zero =>
      simp only [X_value]
      let e1 : (Fin 1 → ZMod N) ≃ ZMod N := Equiv.funUnique (Fin 1) (ZMod N)
      rw [← Equiv.sum_comp e1.symm]
      have hLHS : (∑ s : T, Hextend N T Ω t₀ s * sgn_vec f s.val) =
          ∑ x : ZMod N, if x ∈ T ∧ t₀ ≠ x then sgn_vec f x * negOmegaCharSum Ω (t₀ - x) else 0 := by
        have h1 : (∑ s : T, Hextend N T Ω t₀ s * sgn_vec f s.val) =
            ∑ s : T, if t₀ = s.val then 0 else sgn_vec f s.val * negOmegaCharSum Ω (t₀ - s.val) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Hextend_eq_negOmegaCharSum]
          split_ifs <;> ring
        rw [h1, Finset.sum_coe_sort T (fun x => if t₀ = x then 0 else sgn_vec f x * negOmegaCharSum Ω (t₀ - x))]
        have h2 : (∑ x ∈ T, if t₀ = x then 0 else sgn_vec f x * negOmegaCharSum Ω (t₀ - x)) =
            ∑ x : ZMod N, if x ∈ T then (if t₀ = x then 0 else sgn_vec f x * negOmegaCharSum Ω (t₀ - x)) else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext x; simp
        rw [h2]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ T <;> by_cases htx : t₀ = x <;> simp [hx, htx]
      rw [hLHS]
      apply Finset.sum_congr rfl
      intro x _
      have hvc : isValidChain T t₀ (e1.symm x) ↔ x ∈ T ∧ t₀ ≠ x := by
        unfold isValidChain chainStepPrev
        simp [e1]
      by_cases hx : x ∈ T ∧ t₀ ≠ x
      · have hv : isValidChain T t₀ (e1.symm x) := hvc.mpr hx
        simp only [hx, hv, ↓reduceIte]
        rw [Fin.prod_univ_one]
        simp [e1, chainStepPrev, hx.2]
      · have hv : ¬ isValidChain T t₀ (e1.symm x) := fun h => hx (hvc.mp h)
        simp only [hx, hv, ↓reduceIte]
    | succ r' =>
      have hr' : 1 ≤ r' + 1 := by omega
      change (∑ s : T, Hextend N T Ω t₀ s * X_value N T Ω f (r' + 1) s.val) = _
      simp_rw [ih hr']
      simp only [Nat.add_sub_cancel]
      have hLHS : (∑ s : T, Hextend N T Ω t₀ s *
            ∑ u : Fin (r' + 1) → ZMod N,
              if isValidChain T s.val u then
                sgn_vec f (u ⟨r', by omega⟩) *
                ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev s.val u j - u j)
              else 0) =
          ∑ x : ZMod N, ∑ u : Fin (r' + 1) → ZMod N,
            if x ∈ T ∧ t₀ ≠ x then
              if isValidChain T x u then
                sgn_vec f (u ⟨r', by omega⟩) *
                (negOmegaCharSum Ω (t₀ - x) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev x u j - u j))
              else 0
            else 0 := by
        have hstep : (∑ s : T, Hextend N T Ω t₀ s *
              ∑ u : Fin (r' + 1) → ZMod N,
                if isValidChain T s.val u then
                  sgn_vec f (u ⟨r', by omega⟩) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev s.val u j - u j)
                else 0) =
            ∑ x ∈ T, (if t₀ = x then 0 else negOmegaCharSum Ω (t₀ - x)) *
              ∑ u : Fin (r' + 1) → ZMod N,
                if isValidChain T x u then
                  sgn_vec f (u ⟨r', by omega⟩) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev x u j - u j)
                else 0 := by
          rw [← Finset.sum_coe_sort T]
          apply Finset.sum_congr rfl
          intro s _
          rw [Hextend_eq_negOmegaCharSum]
        rw [hstep]
        have hT_to_univ : (∑ x ∈ T, (if t₀ = x then 0 else negOmegaCharSum Ω (t₀ - x)) *
              ∑ u : Fin (r' + 1) → ZMod N,
                if isValidChain T x u then
                  sgn_vec f (u ⟨r', by omega⟩) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev x u j - u j)
                else 0) =
            ∑ x : ZMod N, if x ∈ T then (if t₀ = x then 0 else negOmegaCharSum Ω (t₀ - x)) *
              ∑ u : Fin (r' + 1) → ZMod N,
                if isValidChain T x u then
                  sgn_vec f (u ⟨r', by omega⟩) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev x u j - u j)
                else 0
            else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext x; simp
        rw [hT_to_univ]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hxT : x ∈ T
        · by_cases htx : t₀ = x
          · simp [hxT, htx]
          · simp only [hxT, htx, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            split_ifs
            · ring
            · simp
        · simp [hxT]
      have hprod_sum : (∑ x : ZMod N, ∑ u : Fin (r' + 1) → ZMod N,
            if x ∈ T ∧ t₀ ≠ x then
              if isValidChain T x u then
                sgn_vec f (u ⟨r', by omega⟩) *
                (negOmegaCharSum Ω (t₀ - x) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev x u j - u j))
              else 0
            else 0) =
          ∑ p : ZMod N × (Fin (r' + 1) → ZMod N),
            if p.1 ∈ T ∧ t₀ ≠ p.1 then
              if isValidChain T p.1 p.2 then
                sgn_vec f (p.2 ⟨r', by omega⟩) *
                (negOmegaCharSum Ω (t₀ - p.1) *
                  ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev p.1 p.2 j - p.2 j))
              else 0
            else 0 := (Fintype.sum_prod_type (fun p : ZMod N × (Fin (r' + 1) → ZMod N) =>
              if p.1 ∈ T ∧ t₀ ≠ p.1 then
                if isValidChain T p.1 p.2 then
                  sgn_vec f (p.2 ⟨r', by omega⟩) *
                  (negOmegaCharSum Ω (t₀ - p.1) *
                    ∏ j : Fin (r' + 1), negOmegaCharSum Ω (chainStepPrev p.1 p.2 j - p.2 j))
                else 0
              else 0)).symm
      rw [hLHS, hprod_sum]
      symm
      apply Finset.sum_bij (fun (v : Fin (r' + 2) → ZMod N) _ => (v 0, fun j : Fin (r' + 1) => v j.succ))
      · intro _ _; exact Finset.mem_univ _
      · intro v1 _ v2 _ heq
        have h0 : v1 0 = v2 0 := congrArg Prod.fst heq
        have ht := congrArg Prod.snd heq
        funext j
        refine Fin.cases h0 (fun i => congrFun ht i) j
      · intro ⟨x, u⟩ _
        refine ⟨Fin.cons x u, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · simp
        · funext i; simp
      · intro v _
        dsimp only
        have hprev_succ : ∀ j : Fin (r' + 1),
            chainStepPrev t₀ v j.succ = chainStepPrev (v 0) (fun i => v i.succ) j := by
          intro j
          unfold chainStepPrev
          by_cases hj : j.val = 0
          · have h1 : j.succ.val ≠ 0 := by simp
            simp only [h1, hj, ↓reduceDIte]
            exact congrArg v (Fin.ext (by simp [hj]))
          · have h1 : j.succ.val ≠ 0 := by simp
            simp only [h1, hj, ↓reduceDIte]
            exact congrArg v (Fin.ext (by simp; omega))
        have hvc : isValidChain T t₀ v ↔
            ((v 0 ∈ T ∧ t₀ ≠ v 0) ∧ isValidChain T (v 0) (fun i => v i.succ)) := by
          unfold isValidChain
          rw [Fin.forall_fin_succ]
          constructor
          · rintro ⟨h0, ht⟩
            refine ⟨?_, fun j => ?_⟩
            · simpa [chainStepPrev] using h0
            · have := ht j; rwa [hprev_succ j] at this
          · rintro ⟨h0, ht⟩
            refine ⟨?_, fun j => ?_⟩
            · simpa [chainStepPrev] using h0
            · have := ht j; rwa [← hprev_succ j] at this
        by_cases h1 : v 0 ∈ T ∧ t₀ ≠ v 0
        · by_cases h2 : isValidChain T (v 0) (fun i => v i.succ)
          · have hall : isValidChain T t₀ v := hvc.mpr ⟨h1, h2⟩
            simp only [h1.1, h1.2, h2, hall, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            rw [Fin.prod_univ_succ]
            have h0 : chainStepPrev t₀ v 0 = t₀ := by simp [chainStepPrev]
            rw [h0]
            apply congrArg₂ (· * ·)
            · exact congrArg (sgn_vec f) (congrArg v (Fin.ext (by simp)))
            · apply congrArg (negOmegaCharSum Ω (t₀ - v 0) * ·)
              apply Finset.prod_congr rfl
              intro j _
              rw [hprev_succ j]
          · have hall : ¬ isValidChain T t₀ v := fun h => h2 (hvc.mp h).2
            simp only [h1.1, h1.2, h2, hall, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        · have hall : ¬ isValidChain T t₀ v := fun h => h1 (hvc.mp h).1
          simp only [h1, hall, ↓reduceIte]

private lemma expected_X_value_moment_le {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (f : ZMod N → ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (t₀ : ZMod N)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 20) :
    (E_bernoulli N τ (fun Ω => ((‖X_value N T Ω f r t₀‖ ^ (2 * k) : ℝ) : ℂ))).re ≤
      ∑ b ∈ Finset.Icc 1 (k * r),
        (4 * ((k * r : ℕ) : ℝ)) ^ (2 * (k * r) - b) *
          (T.card : ℝ) ^ (2 * (k * r) - b) * (2 * τ * (N : ℝ)) ^ b := by
  classical
  have hs_pos : 1 ≤ k * r := Nat.mul_le_mul hk hr
  set ValidV := (Finset.univ : Finset (Fin (2 * (k * r)) → ZMod N)).filter
    (fun v => ∀ e, v e ∈ T ∧ chainPrev t₀ v e ≠ v e)
  let sgnProd : (Fin (2 * (k * r)) → ZMod N) → ℂ := fun v =>
    (∏ q : Fin k, sgn_vec f (v ⟨q.val * r + (r - 1), by
        have hq := q.isLt
        have : q.val * r + r ≤ k * r := by
          calc q.val * r + r = (q.val + 1) * r := by ring
            _ ≤ k * r := Nat.mul_le_mul_right r (by omega)
        omega⟩)) *
    (∏ q : Fin k, star (sgn_vec f (v ⟨(k + q.val) * r + (r - 1), by
        have hq := q.isLt
        have : (k + q.val) * r + r ≤ 2 * (k * r) := by
          calc (k + q.val) * r + r = (k + q.val + 1) * r := by ring
            _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
            _ = 2 * (k * r) := by ring
        omega⟩)))
  have hsgn_norm : ∀ v, ‖sgnProd v‖ ≤ 1 := by
    intro v
    dsimp [sgnProd]
    rw [norm_mul, norm_prod, norm_prod]
    have h1 : (∏ q : Fin k, ‖sgn_vec f (v ⟨q.val * r + (r - 1), by
        have hq := q.isLt
        have : q.val * r + r ≤ k * r := by
          calc q.val * r + r = (q.val + 1) * r := by ring
            _ ≤ k * r := Nat.mul_le_mul_right r (by omega)
        omega⟩)‖) ≤ 1 :=
      prod_le_one_nonneg Finset.univ _ (fun _ _ => norm_nonneg _) (fun q _ => audit22_sign_le_one N f _)
    have h2 : (∏ q : Fin k, ‖star (sgn_vec f (v ⟨(k + q.val) * r + (r - 1), by
        have hq := q.isLt
        have : (k + q.val) * r + r ≤ 2 * (k * r) := by
          calc (k + q.val) * r + r = (k + q.val + 1) * r := by ring
            _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
            _ = 2 * (k * r) := by ring
        omega⟩))‖) ≤ 1 :=
      prod_le_one_nonneg Finset.univ _ (fun _ _ => norm_nonneg _) (fun q _ => by
        rw [norm_star]; exact audit22_sign_le_one N f _)
    exact (mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one).trans
      (by norm_num)
  have hmom_eq : ∀ Ω : Finset (ZMod N),
      ((‖X_value N T Ω f r t₀‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ v ∈ ValidV, sgnProd v * ∑ w : Fin (2 * (k * r)) → ZMod N,
        if (∀ e, w e ∈ Ω) then
          ∏ e : Fin (2 * (k * r)), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((w e).val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ))
        else 0 := by
    intro Ω
    have hnorm2k : ((‖X_value N T Ω f r t₀‖ ^ (2 * k) : ℝ) : ℂ) =
        (X_value N T Ω f r t₀) ^ k * (star (X_value N T Ω f r t₀)) ^ k := by
      rw [pow_mul, ← mul_pow, Complex.ofReal_pow]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hnorm2k]
    let termPos : (Fin r → ZMod N) → ℂ := fun u =>
      if isValidChain T t₀ u then
        sgn_vec f (u ⟨r - 1, by omega⟩) *
        ∏ j : Fin r, negOmegaCharSum Ω (chainStepPrev t₀ u j - u j)
      else 0
    let termNeg : (Fin r → ZMod N) → ℂ := fun u =>
      if isValidChain T t₀ u then
        star (sgn_vec f (u ⟨r - 1, by omega⟩)) *
        ∏ j : Fin r, negOmegaCharSum Ω (-(chainStepPrev t₀ u j - u j))
      else 0
    have hXpos : X_value N T Ω f r t₀ = ∑ u : Fin r → ZMod N, termPos u :=
      X_value_eq_chain_sum T Ω f r hr t₀
    have hXneg : star (X_value N T Ω f r t₀) = ∑ u : Fin r → ZMod N, termNeg u := by
      rw [hXpos, star_sum]
      apply Finset.sum_congr rfl
      intro u _
      dsimp [termPos, termNeg]
      split_ifs with h
      · rw [map_mul, map_prod]
        apply congrArg ((starRingEnd ℂ) (sgn_vec f (u ⟨r - 1, by omega⟩)) * ·)
        apply Finset.prod_congr rfl
        intro j _
        exact star_negOmegaCharSum Ω _
      · simp
    rw [hXneg, hXpos]
    have hpow_prod : (∑ u : Fin r → ZMod N, termPos u) ^ k * (∑ u : Fin r → ZMod N, termNeg u) ^ k =
        ∏ q : Fin (2 * k), ∑ u : Fin r → ZMod N, if q.val < k then termPos u else termNeg u := by
      have h1 : (∏ q : Fin (2 * k), ∑ u : Fin r → ZMod N, if q.val < k then termPos u else termNeg u) =
          (∏ q : Fin k, ∑ u : Fin r → ZMod N, termPos u) *
          (∏ q : Fin k, ∑ u : Fin r → ZMod N, termNeg u) := by
        have heq : 2 * k = k + k := by omega
        let e2k : Fin (k + k) ≃ Fin (2 * k) := finCongr heq.symm
        rw [← Equiv.prod_comp e2k, Fin.prod_univ_add]
        congr 1
        · apply Finset.prod_congr rfl
          intro q _
          have hlt : (e2k (Fin.castAdd k q)).val < k := by
            change (Fin.castAdd k q).val < k; exact q.isLt
          simp [hlt]
        · apply Finset.prod_congr rfl
          intro q _
          have hge : ¬ (e2k (q.addNat k)).val < k := by
            change ¬ (q.val + k) < k; omega
          simp [hge]
      rw [h1, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow_prod, Fintype.prod_sum]
    let packEquiv : (Fin (2 * (k * r)) → ZMod N) ≃ (Fin (2 * k) → Fin r → ZMod N) :=
      { toFun := fun v q j => v ⟨q.val * r + j.val, by
          have hq := q.isLt; have hj := j.isLt
          have : q.val * r + r ≤ 2 * (k * r) := by
            calc q.val * r + r = (q.val + 1) * r := by ring
              _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
              _ = 2 * (k * r) := by ring
          omega⟩
        invFun := fun U e => U ⟨e.val / r, by
            have := e.isLt
            exact Nat.div_lt_of_lt_mul (by linarith)⟩
          ⟨e.val % r, Nat.mod_lt _ (by omega)⟩
        left_inv := fun v => by
          funext e
          dsimp only
          congr 1; apply Fin.ext
          dsimp only
          have := Nat.div_add_mod e.val r
          linarith
        right_inv := fun U => by
          funext q j
          dsimp only
          have hq : (q.val * r + j.val) / r = q.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add]
          have hj : (q.val * r + j.val) % r = j.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          exact congrArg₂ U (Fin.ext hq) (Fin.ext hj) }
    rw [← Equiv.sum_comp packEquiv]
    have hsplit_valid : (∑ v : Fin (2 * (k * r)) → ZMod N,
          ∏ q : Fin (2 * k), if q.val < k then termPos (packEquiv v q) else termNeg (packEquiv v q)) =
        ∑ v ∈ ValidV,
          ∏ q : Fin (2 * k), if q.val < k then termPos (packEquiv v q) else termNeg (packEquiv v q) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v _ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hv
      rcases hv with ⟨e0, he0⟩
      let q0 : Fin (2 * k) := ⟨e0.val / r, Nat.div_lt_of_lt_mul (by have := e0.isLt; linarith)⟩
      let j0 : Fin r := ⟨e0.val % r, Nat.mod_lt _ (by omega)⟩
      have hbad : ¬ isValidChain T t₀ (packEquiv v q0) := by
        intro hgood
        have hg0 := hgood j0
        have heq_cur : packEquiv v q0 j0 = v e0 := by
          dsimp [packEquiv, q0, j0]; congr 1; apply Fin.ext
          have := Nat.div_add_mod e0.val r; linarith
        have heq_prev : chainStepPrev t₀ (packEquiv v q0) j0 = chainPrev t₀ v e0 := by
          unfold chainStepPrev chainPrev
          dsimp [j0]
          split_ifs with hmod
          · rfl
          · dsimp [packEquiv, q0]; congr 1; apply Fin.ext
            dsimp only
            have hdm := Nat.div_add_mod e0.val r
            have hcomm : e0.val / r * r = r * (e0.val / r) := mul_comm _ _
            have hpos : 0 < e0.val % r := Nat.pos_of_ne_zero hmod
            omega
        rw [heq_cur, heq_prev] at hg0
        exact he0 hg0
      apply Finset.prod_eq_zero (Finset.mem_univ q0)
      by_cases hlt : q0.val < k
      · simp [hlt, termPos, hbad]
      · simp [hlt, termNeg, hbad]
    rw [hsplit_valid]
    apply Finset.sum_congr rfl
    intro v hv
    have hvalid := (Finset.mem_filter.mp hv).2
    have hgood_q : ∀ q : Fin (2 * k), isValidChain T t₀ (packEquiv v q) := by
      intro q j
      let e : Fin (2 * (k * r)) := ⟨q.val * r + j.val, by
        have hq := q.isLt; have hj := j.isLt
        have : q.val * r + r ≤ 2 * (k * r) := by
          calc q.val * r + r = (q.val + 1) * r := by ring
            _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
            _ = 2 * (k * r) := by ring
        omega⟩
      have hv_e := hvalid e
      have hcur : packEquiv v q j = v e := rfl
      have hprev : chainStepPrev t₀ (packEquiv v q) j = chainPrev t₀ v e := by
        unfold chainStepPrev chainPrev
        have hmod : e.val % r = j.val := by
          dsimp [e]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        by_cases hj0 : j.val = 0
        · simp [hj0, hmod]
        · have hmod' : e.val % r ≠ 0 := by rw [hmod]; exact hj0
          simp only [hj0, hmod', ↓reduceDIte]
          dsimp [packEquiv, e]; congr 1; apply Fin.ext; dsimp only
          have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
          omega
      rw [hcur, hprev]
      exact hv_e
    have hprod_factor : (∏ q : Fin (2 * k),
          if q.val < k then termPos (packEquiv v q) else termNeg (packEquiv v q)) =
        sgnProd v * ∏ e : Fin (2 * (k * r)), negOmegaCharSum Ω (chainDiff t₀ v e) := by
      have hstep : ∀ q : Fin (2 * k),
          (if q.val < k then termPos (packEquiv v q) else termNeg (packEquiv v q)) =
          (if q.val < k then sgn_vec f (packEquiv v q ⟨r - 1, by omega⟩)
           else star (sgn_vec f (packEquiv v q ⟨r - 1, by omega⟩))) *
          ∏ j : Fin r, negOmegaCharSum Ω (chainDiff t₀ v ⟨q.val * r + j.val, by
              have hq := q.isLt; have hj := j.isLt
              have : q.val * r + r ≤ 2 * (k * r) := by
                calc q.val * r + r = (q.val + 1) * r := by ring
                  _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
                  _ = 2 * (k * r) := by ring
              omega⟩) := by
        intro q
        have hprev_eq : ∀ j : Fin r,
            chainStepPrev t₀ (packEquiv v q) j =
            chainPrev t₀ v ⟨q.val * r + j.val, by
              have hq := q.isLt; have hj := j.isLt
              have : q.val * r + r ≤ 2 * (k * r) := by
                calc q.val * r + r = (q.val + 1) * r := by ring
                  _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
                  _ = 2 * (k * r) := by ring
              omega⟩ := by
          intro j
          unfold chainStepPrev chainPrev
          have hmod : (q.val * r + j.val) % r = j.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · have hmod' : (q.val * r + j.val) % r ≠ 0 := by rw [hmod]; exact hj0
            simp only [hj0, hmod', ↓reduceDIte]
            dsimp [packEquiv]; congr 1; apply Fin.ext; dsimp only
            have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
            omega
        by_cases hqlt : q.val < k
        · simp only [hqlt, ↓reduceIte, termPos, hgood_q q]
          apply congrArg (sgn_vec f (packEquiv v q ⟨r - 1, by omega⟩) * ·)
          apply Finset.prod_congr rfl
          intro j _
          have hlt_kr : q.val * r + j.val < k * r := by
            have hj := j.isLt
            calc q.val * r + j.val < q.val * r + r := by omega
              _ = (q.val + 1) * r := by ring
              _ ≤ k * r := Nat.mul_le_mul_right r (by omega)
          have hdiff : chainDiff t₀ v ⟨q.val * r + j.val, by
              have hq := q.isLt; have hj := j.isLt
              have : q.val * r + r ≤ 2 * (k * r) := by
                calc q.val * r + r = (q.val + 1) * r := by ring
                  _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
                  _ = 2 * (k * r) := by ring
              omega⟩ = chainStepPrev t₀ (packEquiv v q) j - packEquiv v q j := by
            unfold chainDiff chainSign
            simp only [hlt_kr, ↓reduceIte, one_mul, hprev_eq j]; rfl
          rw [hdiff]
        · simp only [hqlt, ↓reduceIte, termNeg, hgood_q q]
          apply congrArg (star (sgn_vec f (packEquiv v q ⟨r - 1, by omega⟩)) * ·)
          apply Finset.prod_congr rfl
          intro j _
          have hge_kr : ¬ (q.val * r + j.val < k * r) := by
            have h1 : k * r ≤ q.val * r := Nat.mul_le_mul_right r (by omega)
            omega
          have hdiff : chainDiff t₀ v ⟨q.val * r + j.val, by
              have hq := q.isLt; have hj := j.isLt
              have : q.val * r + r ≤ 2 * (k * r) := by
                calc q.val * r + r = (q.val + 1) * r := by ring
                  _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
                  _ = 2 * (k * r) := by ring
              omega⟩ = -(chainStepPrev t₀ (packEquiv v q) j - packEquiv v q j) := by
            unfold chainDiff chainSign
            simp only [hge_kr, ↓reduceIte, neg_one_mul, hprev_eq j]; rfl
          rw [hdiff]
      simp_rw [hstep, Finset.prod_mul_distrib]
      have hfac1 : (∏ q : Fin (2 * k),
            if q.val < k then sgn_vec f (packEquiv v q ⟨r - 1, by omega⟩)
            else star (sgn_vec f (packEquiv v q ⟨r - 1, by omega⟩))) = sgnProd v := by
        have heq : 2 * k = k + k := by omega
        let e2k : Fin (k + k) ≃ Fin (2 * k) := finCongr heq.symm
        rw [← Equiv.prod_comp e2k, Fin.prod_univ_add]
        dsimp [sgnProd]
        congr 1
        · apply Finset.prod_congr rfl
          intro q _
          have hlt : (e2k (Fin.castAdd k q)).val < k := by
            change (Fin.castAdd k q).val < k; exact q.isLt
          simp only [hlt, ↓reduceIte]
          rfl
        · apply Finset.prod_congr rfl
          intro q _
          have hge : ¬ (e2k (Fin.natAdd k q)).val < k := by
            change ¬ (k + q.val) < k; omega
          simp only [hge, ↓reduceIte]
          rfl
      have hfac2 : (∏ q : Fin (2 * k), ∏ j : Fin r, negOmegaCharSum Ω (chainDiff t₀ v ⟨q.val * r + j.val, by
              have hq := q.isLt; have hj := j.isLt
              have : q.val * r + r ≤ 2 * (k * r) := by
                calc q.val * r + r = (q.val + 1) * r := by ring
                  _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
                  _ = 2 * (k * r) := by ring
              omega⟩)) =
          ∏ e : Fin (2 * (k * r)), negOmegaCharSum Ω (chainDiff t₀ v e) := by
        let eProd : Fin (2 * k) × Fin r ≃ Fin (2 * (k * r)) :=
          { toFun := fun p => ⟨p.1.val * r + p.2.val, by
              have hq := p.1.isLt; have hj := p.2.isLt
              have : p.1.val * r + r ≤ 2 * (k * r) := by
                calc p.1.val * r + r = (p.1.val + 1) * r := by ring
                  _ ≤ (2 * k) * r := Nat.mul_le_mul_right r (by omega)
                  _ = 2 * (k * r) := by ring
              omega⟩
            invFun := fun e => (⟨e.val / r, Nat.div_lt_of_lt_mul (by have := e.isLt; linarith)⟩,
              ⟨e.val % r, Nat.mod_lt _ (by omega)⟩)
            left_inv := fun ⟨q, j⟩ => by
              apply Prod.ext
              · apply Fin.ext
                dsimp only
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add]
              · apply Fin.ext
                dsimp only
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
            right_inv := fun e => by
              apply Fin.ext; dsimp only
              have := Nat.div_add_mod e.val r; linarith }
        rw [← Fintype.prod_prod_type', ← Equiv.prod_comp eProd]
        rfl
      rw [hfac1, hfac2]
    rw [hprod_factor]
    congr 1
    have hneg : (∏ e : Fin (2 * (k * r)), negOmegaCharSum Ω (chainDiff t₀ v e)) =
        ∏ e : Fin (2 * (k * r)), ∑ w : ZMod N,
          if w ∈ Ω then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (w.val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ))
          else 0 := by
      unfold negOmegaCharSum
      have h1 : (∏ e : Fin (2 * (k * r)),
          (- ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (w.val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ)))) =
          (-1 : ℂ) ^ (2 * (k * r)) * ∏ e : Fin (2 * (k * r)),
            ∑ w ∈ Ω, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (w.val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ)) := by
        simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [h1, pow_mul, neg_one_sq, one_pow, one_mul]
      apply Finset.prod_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      congr 1; ext w; simp
    rw [hneg, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : ∀ e, w e ∈ Ω
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      push Not at hw
      rcases hw with ⟨e0, he0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e0) (by simp [he0])
  have hE_eq : E_bernoulli N τ (fun Ω => ((‖X_value N T Ω f r t₀‖ ^ (2 * k) : ℝ) : ℂ)) =
      ∑ p : Setoid (Fin (2 * (k * r))),
        ((∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v) * (N : ℂ) ^ numClasses p *
          ∏ B ∈ blocks p, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))) := by
    have hE_lin : E_bernoulli N τ (fun Ω => ((‖X_value N T Ω f r t₀‖ ^ (2 * k) : ℝ) : ℂ)) =
        ∑ v ∈ ValidV, sgnProd v *
          E_bernoulli N τ (fun Ω => ∑ w : Fin (2 * (k * r)) → ZMod N,
            if (∀ e, w e ∈ Ω) then
              ∏ e : Fin (2 * (k * r)), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((w e).val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ))
            else 0) := by
      unfold E_bernoulli
      simp_rw [hmom_eq]
      have h1 : ∀ Ω : Finset (ZMod N),
          ((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) *
            (∑ v ∈ ValidV, sgnProd v * ∑ w : Fin (2 * (k * r)) → ZMod N,
              if (∀ e, w e ∈ Ω) then
                ∏ e : Fin (2 * (k * r)), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((w e).val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ))
              else 0) =
          ∑ v ∈ ValidV, sgnProd v *
            (((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) *
              ∑ w : Fin (2 * (k * r)) → ZMod N,
                if (∀ e, w e ∈ Ω) then
                  ∏ e : Fin (2 * (k * r)), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    ((w e).val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ))
                else 0) := by
        intro Ω
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.mul_sum]
    rw [hE_lin]
    have hinner : ∀ v ∈ ValidV,
        sgnProd v * E_bernoulli N τ (fun Ω => ∑ w : Fin (2 * (k * r)) → ZMod N,
          if (∀ e, w e ∈ Ω) then
            ∏ e : Fin (2 * (k * r)), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((w e).val : ℂ) * ((chainDiff t₀ v e).val : ℂ) / (N : ℂ))
          else 0) =
        ∑ p : Setoid (Fin (2 * (k * r))),
          (if (∀ B ∈ blocks p, ∑ e ∈ B, chainDiff t₀ v e = 0) then sgnProd v else 0) *
            ((N : ℂ) ^ numClasses p * ∏ B ∈ blocks p, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))) := by
      intro v _
      rw [bernoulli_sum_tuple_eq, setoid_cumulant_expansion (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [omegaLe_char_sum]
      by_cases hall : ∀ B ∈ blocks p, ∑ e ∈ B, chainDiff t₀ v e = 0
      · simp only [eq_true hall, ↓reduceIte, mul_assoc]
      · simp only [eq_false hall, ↓reduceIte, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_mul, ← Finset.sum_filter, mul_assoc]
    congr 2
    ext v
    simp only [ValidV, validChainTuples, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hE_eq]
  have hre_le : (∑ p : Setoid (Fin (2 * (k * r))),
        ((∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v) * (N : ℂ) ^ numClasses p *
          ∏ B ∈ blocks p, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)))).re ≤
      ∑ p ∈ (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
          (fun p => ∀ B ∈ blocks p, 2 ≤ B.card),
        ((T.card : ℝ) ^ (2 * (k * r) - numClasses p) * (2 * τ * (N : ℝ)) ^ numClasses p *
          ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ)) := by
    calc _
        ≤ ‖∑ p : Setoid (Fin (2 * (k * r))),
            ((∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v) * (N : ℂ) ^ numClasses p *
              ∏ B ∈ blocks p, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)))‖ := Complex.re_le_norm _
      _ ≤ ∑ p : Setoid (Fin (2 * (k * r))),
            ‖(∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v) * (N : ℂ) ^ numClasses p *
              ∏ B ∈ blocks p, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ p ∈ (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
              (fun p => ∀ B ∈ blocks p, 2 ≤ B.card),
            ‖(∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v) * (N : ℂ) ^ numClasses p *
              ∏ B ∈ blocks p, ((-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ))‖ := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p _ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hp
          rcases hp with ⟨B, hB, hBlt⟩
          have hBcard1 : B.card = 1 := le_antisymm (by omega) (Finset.card_pos.mpr (setoid_block_nonempty p hB))
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hBcard1
          have hemp : validChainTuples N T r k t₀ p = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            have h1 := (Finset.mem_filter.mp hv).2.1 e0
            have h2 := (Finset.mem_filter.mp hv).2.2 B hB
            rw [he0, Finset.sum_singleton] at h2
            unfold chainDiff at h2
            have hmul := congrArg (fun z => chainSign (N := N) r k e0 * z) h2
            simp only [← mul_assoc, chainSign_mul_self, one_mul, mul_zero] at hmul
            exact h1.2 (sub_eq_zero.mp hmul)
          simp [hemp]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
              (fun p => ∀ B ∈ blocks p, 2 ≤ B.card),
            ((T.card : ℝ) ^ (2 * (k * r) - numClasses p) * (2 * τ * (N : ℝ)) ^ numClasses p *
              ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hge2 : ∀ B ∈ blocks p, 2 ≤ B.card := (Finset.mem_filter.mp hp).2
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_prod]
          have hsum_sgn : ‖∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v‖ ≤
              (T.card : ℝ) ^ (2 * (k * r) - numClasses p) := by
            calc ‖∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v‖
                ≤ ∑ v ∈ validChainTuples N T r k t₀ p, ‖sgnProd v‖ := norm_sum_le _ _
              _ ≤ ∑ _v ∈ validChainTuples N T r k t₀ p, (1 : ℝ) :=
                  Finset.sum_le_sum (fun v _ => hsgn_norm v)
              _ = ((validChainTuples N T r k t₀ p).card : ℝ) := by simp
              _ ≤ (T.card : ℝ) ^ (2 * (k * r) - numClasses p) := by
                  exact_mod_cast card_validChainTuples_le T hr hk t₀ p
          have hprod_le : (∏ B ∈ blocks p, ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖) ≤
              (2 * τ) ^ numClasses p * ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ) := by
            have h1 : ∀ B ∈ blocks p,
                ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖ ≤
                  (2 * τ) * ((B.card - 1).factorial : ℝ) := by
              intro B hB
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
                Real.norm_eq_abs]
              exact abs_F_poly_le_two_tau_factorial (hge2 B hB) hτ0 hτ1
            calc (∏ B ∈ blocks p, ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖)
                ≤ ∏ B ∈ blocks p, ((2 * τ) * ((B.card - 1).factorial : ℝ)) :=
                  prod_le_prod_nonneg _ _ _ (fun _ _ => norm_nonneg _) h1
              _ = (2 * τ) ^ numClasses p * ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
          have hmul_le : ‖∑ v ∈ validChainTuples N T r k t₀ p, sgnProd v‖ * (N : ℝ) ^ numClasses p *
              (∏ B ∈ blocks p, ‖(-1 : ℂ) ^ (B.card - 1) * (F_poly B.card τ : ℂ)‖) ≤
              ((T.card : ℝ) ^ (2 * (k * r) - numClasses p)) * (N : ℝ) ^ numClasses p *
                ((2 * τ) ^ numClasses p * ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hsum_sgn (by positivity)
            · exact hprod_le
            · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
            · positivity
          calc _ ≤ _ := hmul_le
            _ = (T.card : ℝ) ^ (2 * (k * r) - numClasses p) * (2 * τ * (N : ℝ)) ^ numClasses p *
                  ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ) := by
                rw [mul_pow]; ring
  refine hre_le.trans ?_
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
      (fun p => ∀ B ∈ blocks p, 2 ≤ B.card), numClasses p ∈ Finset.Icc 1 (k * r) := by
    intro p hp
    have hge2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_Icc]
    refine ⟨Finset.card_pos.mpr ⟨_, mem_blocks_auditBlock p ⟨0, by omega⟩⟩, ?_⟩
    have hsum := setoid_blocks_sum_card p
    have hge : 2 * (blocks p).card ≤ ∑ B ∈ blocks p, B.card := by
      calc 2 * (blocks p).card = ∑ _B ∈ blocks p, 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ blocks p, B.card := Finset.sum_le_sum (fun B hB => hge2 B hB)
    rw [hsum, Fintype.card_fin] at hge
    unfold numClasses; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro b _
  have hfilt_eq : ((Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
      (fun p => ∀ B ∈ blocks p, 2 ≤ B.card)).filter (fun p => numClasses p = b) =
      (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
        (fun p => numClasses p = b ∧ ∀ B ∈ blocks p, 2 ≤ B.card) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hfilt_eq]
  have hpull : (∑ p ∈ (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
        (fun p => numClasses p = b ∧ ∀ B ∈ blocks p, 2 ≤ B.card),
        (T.card : ℝ) ^ (2 * (k * r) - numClasses p) * (2 * τ * (N : ℝ)) ^ numClasses p *
          ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ)) =
      (T.card : ℝ) ^ (2 * (k * r) - b) * (2 * τ * (N : ℝ)) ^ b *
        ∑ p ∈ (Finset.univ : Finset (Setoid (Fin (2 * (k * r))))).filter
          (fun p => numClasses p = b ∧ ∀ B ∈ blocks p, 2 ≤ B.card),
          ∏ B ∈ blocks p, ((B.card - 1).factorial : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.1]
  rw [hpull]
  have hdw := sum_derangement_weight_le (2 * (k * r)) b
  have h4s : (2 * ((2 * (k * r) : ℕ) : ℝ)) = 4 * ((k * r : ℕ) : ℝ) := by push_cast; ring
  rw [h4s] at hdw
  calc (T.card : ℝ) ^ (2 * (k * r) - b) * (2 * τ * (N : ℝ)) ^ b * _
      ≤ (T.card : ℝ) ^ (2 * (k * r) - b) * (2 * τ * (N : ℝ)) ^ b *
          (4 * ((k * r : ℕ) : ℝ)) ^ (2 * (k * r) - b) :=
        mul_le_mul_of_nonneg_left hdw (by positivity)
    _ = (4 * ((k * r : ℕ) : ℝ)) ^ (2 * (k * r) - b) * (T.card : ℝ) ^ (2 * (k * r) - b) *
          (2 * τ * (N : ℝ)) ^ b := by ring

private lemma sum_inv_two_pow_le (n : ℕ) :
    (∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (m + 2)) ≤ 1 / 2 := by
  have h : ∀ n : ℕ, (∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (m + 2)) = 1 / 2 - ((2 : ℝ)⁻¹) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : 0 ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := by positivity
  linarith

private lemma event3_P0_tail {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (f : ZMod N → ℂ)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 20)
    (hsmall : 1024 * (n : ℝ) * (T.card : ℝ) ≤ (1 / 40 : ℝ) * (τ * (N : ℝ))) :
    bernoulliProbabilityGeneric τ (fun Ω =>
      τ * (N : ℝ) / 2 ≤ (Ω.card : ℝ) ∧ ∃ t₀ : ZMod N, t₀ ∉ T ∧ (1 / 2 : ℝ) < ‖P0_value N T Ω f n t₀‖) ≤
      (N : ℝ) * (n : ℝ) * (2 * (n : ℝ) * Real.exp (-3 * (n : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hτN : 0 < τ * (N : ℝ) := mul_pos hτ0 hNpos
  have hsub : ∀ Ω : Finset (ZMod N),
      (τ * (N : ℝ) / 2 ≤ (Ω.card : ℝ) ∧ ∃ t₀ : ZMod N, t₀ ∉ T ∧ (1 / 2 : ℝ) < ‖P0_value N T Ω f n t₀‖) →
      ∃ t₀ ∈ (Finset.univ : Finset (ZMod N)), ∃ r ∈ Finset.Icc 1 n,
        (2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r < ‖X_value N T Ω f r t₀‖ := by
    intro Ω ⟨hcard, t₀, _, hP0⟩
    refine ⟨t₀, Finset.mem_univ t₀, ?_⟩
    by_contra hall
    push Not at hall
    have hΩpos : 0 < (Ω.card : ℝ) := by linarith
    have hle : ‖P0_value N T Ω f n t₀‖ ≤ 1 / 2 := by
      unfold P0_value truncated_value
      calc ‖∑ m ∈ Finset.range n, ((Ω.card : ℂ)⁻¹) ^ (m + 1) * X_value N T Ω f (m + 1) t₀‖
          ≤ ∑ m ∈ Finset.range n, ‖((Ω.card : ℂ)⁻¹) ^ (m + 1) * X_value N T Ω f (m + 1) t₀‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (m + 2) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_range] at hm
            rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
            have hX := hall (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hinv : ((Ω.card : ℝ)⁻¹) ^ (m + 1) ≤ ((τ * (N : ℝ) / 2)⁻¹) ^ (m + 1) :=
              pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hcard) _
            calc ((Ω.card : ℝ)⁻¹) ^ (m + 1) * ‖X_value N T Ω f (m + 1) t₀‖
                ≤ ((τ * (N : ℝ) / 2)⁻¹) ^ (m + 1) *
                    ((2 : ℝ)⁻¹ ^ (m + 1 + 1) * (τ * (N : ℝ) / 2) ^ (m + 1)) :=
                  mul_le_mul hinv hX (norm_nonneg _) (by positivity)
              _ = (2 : ℝ)⁻¹ ^ (m + 2) * (((τ * (N : ℝ) / 2)⁻¹ * (τ * (N : ℝ) / 2)) ^ (m + 1)) := by
                  rw [mul_pow]; ring
              _ = (2 : ℝ)⁻¹ ^ (m + 2) := by
                  rw [inv_mul_cancel₀ (by linarith), one_pow, mul_one]
        _ ≤ 1 / 2 := sum_inv_two_pow_le n
    linarith
  have hmono := bernoulli_prob_mono (le_of_lt hτ0) (by linarith) hsub
  have hunion1 := bernoulli_prob_finset_union_le (le_of_lt hτ0) (by linarith)
    (Finset.univ : Finset (ZMod N))
    (fun t₀ Ω => ∃ r ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r < ‖X_value N T Ω f r t₀‖)
  refine (hmono.trans hunion1).trans ?_
  have hsingle : ∀ t₀ : ZMod N, ∀ r ∈ Finset.Icc 1 n,
      bernoulliProbabilityGeneric τ (fun Ω =>
        (2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r < ‖X_value N T Ω f r t₀‖) ≤
      2 * (n : ℝ) * Real.exp (-3 * (n : ℝ)) := by
    intro t₀ r hr
    rw [Finset.mem_Icc] at hr
    set k : ℕ := (n + r - 1) / r
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) (by omega)
    set s : ℕ := k * r
    have hs_ge : n ≤ s := by
      have hdm : r * k + (n + r - 1) % r = n + r - 1 := Nat.div_add_mod (n + r - 1) r
      have hlt : (n + r - 1) % r < r := Nat.mod_lt (n + r - 1) (by omega)
      have hs_eq : s = r * k := mul_comm k r
      omega
    have hs_le : s ≤ 2 * n := by
      have hdm : r * k + (n + r - 1) % r = n + r - 1 := Nat.div_add_mod (n + r - 1) r
      have hs_eq : s = r * k := mul_comm k r
      omega
    set c : ℝ := ((2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r) ^ (2 * k)
    have hc_pos : 0 < c := by positivity
    have hmarkov := bernoulli_markov (le_of_lt hτ0) (by linarith)
      (fun Ω => (2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r < ‖X_value N T Ω f r t₀‖)
      (fun Ω => ‖X_value N T Ω f r t₀‖ ^ (2 * k))
      (fun Ω => pow_nonneg (norm_nonneg _) _)
      hc_pos
      (fun Ω hΩ => pow_le_pow_left₀ (by positivity) (le_of_lt hΩ) (2 * k))
    refine hmarkov.trans ?_
    have hmom := expected_X_value_moment_le T f hr.1 hk_pos t₀ hτ0 hτ1
    have hdiv : (E_bernoulli N τ (fun Ω => ((‖X_value N T Ω f r t₀‖ ^ (2 * k) : ℝ) : ℂ))).re / c ≤
        (∑ b ∈ Finset.Icc 1 s,
          (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) * (2 * τ * (N : ℝ)) ^ b) / c :=
      div_le_div_of_nonneg_right hmom (le_of_lt hc_pos)
    refine hdiv.trans ?_
    rw [Finset.sum_div]
    have hc_ge : ((2 : ℝ)⁻¹) ^ (6 * s) * (τ * (N : ℝ)) ^ (2 * s) ≤ c := by
      have hc_eq : c = ((2 : ℝ)⁻¹) ^ (2 * k * (r + 1) + 2 * s) * (τ * (N : ℝ)) ^ (2 * s) := by
        dsimp [c]
        rw [mul_pow, ← pow_mul, div_eq_mul_inv, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have hkr : r * (2 * k) = 2 * s := by dsimp [s]; ring
        have h1 : (r + 1) * (2 * k) = 2 * k * (r + 1) := by ring
        rw [hkr, h1, pow_add]; ring
      rw [hc_eq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hexp : 2 * k * (r + 1) + 2 * s ≤ 6 * s := by
        have hkr : k ≤ s := Nat.le_mul_of_pos_right k (by omega)
        have h1 : 2 * k * (r + 1) = 2 * s + 2 * k := by dsimp [s]; ring
        omega
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    calc ∑ b ∈ Finset.Icc 1 s,
          (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) * (2 * τ * (N : ℝ)) ^ b / c
        ≤ ∑ _b ∈ Finset.Icc 1 s, Real.exp (-3 * (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro b hb
          rw [Finset.mem_Icc] at hb
          have hstep1 : (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) * (2 * τ * (N : ℝ)) ^ b / c ≤
              (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) * (2 * τ * (N : ℝ)) ^ b /
                (((2 : ℝ)⁻¹) ^ (6 * s) * (τ * (N : ℝ)) ^ (2 * s)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hc_ge
          refine hstep1.trans ?_
          have hsplit : 2 * s = (2 * s - b) + b := by omega
          have hterm_eq : (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) * (2 * τ * (N : ℝ)) ^ b /
                (((2 : ℝ)⁻¹) ^ (6 * s) * (τ * (N : ℝ)) ^ (2 * s)) =
              (4 * (s : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * s - b) * (2 : ℝ) ^ b * (64 : ℝ) ^ s := by
            have hpow_tau : (τ * (N : ℝ)) ^ (2 * s) = (τ * (N : ℝ)) ^ (2 * s - b) * (τ * (N : ℝ)) ^ b := by
              conv_lhs => rw [hsplit, pow_add]
            have hinv64 : (((2 : ℝ)⁻¹) ^ (6 * s))⁻¹ = (64 : ℝ) ^ s := by
              rw [inv_pow, inv_inv, pow_mul]; norm_num
            have h1 : (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) / (τ * (N : ℝ)) ^ (2 * s - b) =
                (4 * (s : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * s - b) := by
              rw [← mul_pow, ← div_pow]
            have h2 : (2 * τ * (N : ℝ)) ^ b / (τ * (N : ℝ)) ^ b = (2 : ℝ) ^ b := by
              rw [← div_pow]; congr 1; field_simp [ne_of_gt hτN]
            calc (4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) * (2 * τ * (N : ℝ)) ^ b /
                  (((2 : ℝ)⁻¹) ^ (6 * s) * (τ * (N : ℝ)) ^ (2 * s))
                = ((4 * (s : ℝ)) ^ (2 * s - b) * (T.card : ℝ) ^ (2 * s - b) / (τ * (N : ℝ)) ^ (2 * s - b)) *
                  ((2 * τ * (N : ℝ)) ^ b / (τ * (N : ℝ)) ^ b) * (((2 : ℝ)⁻¹) ^ (6 * s))⁻¹ := by
                    rw [hpow_tau]; ring
              _ = _ := by rw [h1, h2, hinv64]
          rw [hterm_eq]
          have hratio : 4 * (s : ℝ) * (T.card : ℝ) / (τ * (N : ℝ)) ≤ 1 / (40 * 128) := by
            rw [div_le_iff₀ hτN]
            have hs_real : (s : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hs_le
            have hmul : 4 * (s : ℝ) * (T.card : ℝ) * (40 * 128) ≤ 40 * (1024 * (n : ℝ) * (T.card : ℝ)) := by
              have hT0 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
              nlinarith
            nlinarith
          have hratio_nn : 0 ≤ 4 * (s : ℝ) * (T.card : ℝ) / (τ * (N : ℝ)) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (le_of_lt hτN)
          have hpow1 : (4 * (s : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * s - b) ≤
              (1 / (40 * 128) : ℝ) ^ s := by
            calc _ ≤ (1 / (40 * 128) : ℝ) ^ (2 * s - b) := pow_le_pow_left₀ hratio_nn hratio _
              _ ≤ (1 / (40 * 128) : ℝ) ^ s := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hpow2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hb.2
          calc (4 * (s : ℝ) * (T.card : ℝ) / (τ * (N : ℝ))) ^ (2 * s - b) * (2 : ℝ) ^ b * (64 : ℝ) ^ s
              ≤ (1 / (40 * 128) : ℝ) ^ s * (2 : ℝ) ^ s * (64 : ℝ) ^ s := by
                apply mul_le_mul_of_nonneg_right
                · exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
                · positivity
            _ = (1 / 40 : ℝ) ^ s := by rw [← mul_pow, ← mul_pow]; norm_num
            _ ≤ (1 / 40 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs_ge
            _ ≤ (Real.exp (-3 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) exp_neg_three_ge_inv40 n
            _ = Real.exp (-3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = (s : ℝ) * Real.exp (-3 * (n : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 2 * (n : ℝ) * Real.exp (-3 * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          exact_mod_cast hs_le
  calc ∑ t₀ : ZMod N, bernoulliProbabilityGeneric τ
        (fun Ω => ∃ r ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r < ‖X_value N T Ω f r t₀‖)
      ≤ ∑ t₀ : ZMod N, ∑ r ∈ Finset.Icc 1 n, bernoulliProbabilityGeneric τ
          (fun Ω => (2 : ℝ)⁻¹ ^ (r + 1) * (τ * (N : ℝ) / 2) ^ r < ‖X_value N T Ω f r t₀‖) :=
        Finset.sum_le_sum (fun t₀ _ => bernoulli_prob_finset_union_le (le_of_lt hτ0) (by linarith) _ _)
    _ ≤ ∑ _t₀ : ZMod N, ∑ _r ∈ Finset.Icc 1 n, (2 * (n : ℝ) * Real.exp (-3 * (n : ℝ))) :=
        Finset.sum_le_sum (fun t₀ _ => Finset.sum_le_sum (fun r hr => hsingle t₀ r hr))
    _ = (N : ℝ) * (n : ℝ) * (2 * (n : ℝ) * Real.exp (-3 * (n : ℝ))) := by
        simp [ZMod.card N, Nat.card_Icc, mul_assoc]


-- =========================================================================
-- Part 7: Deterministic Spectral Dual Certificate & Main Theorem (claim_15)
-- =========================================================================

private noncomputable def colNormSq {ι : Type*} [Fintype ι] (v : Matrix ι Unit ℂ) : ℝ :=
  ∑ i : ι, ‖v i ()‖ ^ 2

private lemma colNormSq_nonneg {ι : Type*} [Fintype ι] (v : Matrix ι Unit ℂ) :
    0 ≤ colNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma colNormSq_eq_conjTranspose {ι : Type*} [Fintype ι] (v : Matrix ι Unit ℂ) :
    ((colNormSq v : ℝ) : ℂ) = (v.conjTranspose * v) () () := by
  unfold colNormSq
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma colNormSq_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (v : Matrix ι Unit ℂ) :
    colNormSq (U * v) = colNormSq v := by
  apply Complex.ofReal_injective
  rw [colNormSq_eq_conjTranspose, colNormSq_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U v, hU, Matrix.one_mul]

private lemma colNormSq_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {L : ℝ} (_hL : 0 ≤ L) (hd : ∀ i, ‖d i‖ ≤ L) (v : Matrix ι Unit ℂ) :
    colNormSq (Matrix.diagonal d * v) ≤ L ^ 2 * colNormSq v := by
  unfold colNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.diagonal_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

private lemma norm_row_mul_col_le {ι : Type*} [Fintype ι]
    (r : Matrix Unit ι ℂ) (v : Matrix ι Unit ℂ) :
    ‖(r * v) () ()‖ ≤ Real.sqrt (∑ i : ι, ‖r () i‖ ^ 2) * Real.sqrt (colNormSq v) := by
  rw [Matrix.mul_apply]
  calc ‖∑ i : ι, r () i * v i ()‖
      ≤ ∑ i : ι, ‖r () i * v i ()‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖r () i‖ * ‖v i ()‖ := Finset.sum_congr rfl (fun i _ => norm_mul _ _)
    _ ≤ Real.sqrt (∑ i : ι, ‖r () i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖v i ()‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖r () i‖) (fun i => ‖v i ()‖)

private lemma spectral_dual_cert_of_events {N : ℕ} [NeZero N]
    (T Ω : Finset (ZMod N)) (f : ZMod N → ℂ) (hT : T = supp f)
    {n : ℕ} (_hn : 1 ≤ n) (hΩpos : 0 < Ω.card)
    (heig : ∀ i : T, |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i| ≤ (Ω.card : ℝ) / 4)
    (hP0 : ∀ t₀ : ZMod N, t₀ ∉ T → ‖P0_value N T Ω f n t₀‖ ≤ 1 / 2)
    (htail : (4 / 3 : ℝ) * (T.card : ℝ) * ((1 / 4 : ℝ) ^ n) ≤ 1 / 4) :
    isUniqueL1Minimizer N Ω f := by
  classical
  have hΩreal_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩpos
  have hΩne : (Ω.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hΩpos)
  set hH0 : (H0_mat N T Ω).IsHermitian := Matrix.IsHermitian.ext (H0_conjugate N T Ω)
  set M : Matrix T T ℂ := scaled_H0 N T Ω
  let U : Matrix T T ℂ := (hH0.eigenvectorUnitary : Matrix T T ℂ)
  have hU_left : U.conjTranspose * U = 1 := by
    have h := Unitary.coe_star_mul_self hH0.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hU_right : U * U.conjTranspose = 1 := by
    have h := Unitary.coe_mul_star_self hH0.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  let μ : T → ℝ := fun i => hH0.eigenvalues i / (Ω.card : ℝ)
  have hμ_abs : ∀ i : T, |μ i| ≤ 1 / 4 := by
    intro i
    dsimp [μ]
    rw [abs_div, abs_of_pos hΩreal_pos, div_le_iff₀ hΩreal_pos]
    linarith [heig i]
  have h1mμ_ge : ∀ i : T, (3 / 4 : ℝ) ≤ 1 - μ i := by
    intro i
    have := (abs_le.mp (hμ_abs i)).2
    linarith
  have h1mμ_ne : ∀ i : T, ((1 - μ i : ℝ) : ℂ) ≠ 0 := by
    intro i
    exact Complex.ofReal_ne_zero.mpr (by linarith [h1mμ_ge i])
  have hM_spec : M = U * Matrix.diagonal (fun i => (μ i : ℂ)) * U.conjTranspose := by
    have hspec : H0_mat N T Ω = U * Matrix.diagonal (fun i => (hH0.eigenvalues i : ℂ)) * U.conjTranspose := by
      have h := hH0.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
      exact h
    change (Ω.card : ℂ)⁻¹ • H0_mat N T Ω = _
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, μ, Complex.ofReal_div,
        Complex.ofReal_natCast]
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have h1mM_spec : (1 - M) = U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)) * U.conjTranspose := by
    rw [hM_spec]
    have h1 : (1 : Matrix T T ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * U.conjTranspose := by
      simp [hU_right]
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_sub]
    · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  let B : Matrix T T ℂ := U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹) * U.conjTranspose
  have h1mM_B : (1 - M) * B = 1 := by
    rw [h1mM_spec]
    dsimp [B]
    calc U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)) * U.conjTranspose *
          (U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹) * U.conjTranspose)
        = U * (Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)) *
            (U.conjTranspose * U) *
            Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹)) * U.conjTranspose := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ) * ((1 - μ i : ℝ) : ℂ)⁻¹) * U.conjTranspose := by
            rw [hU_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix T T ℂ) * U.conjTranspose := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              exact mul_inv_cancel₀ (h1mμ_ne i)
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hU_right]
  have hB_1mM : B * (1 - M) = 1 := by
    rw [h1mM_spec]
    dsimp [B]
    calc U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹) * U.conjTranspose *
          (U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)) * U.conjTranspose)
        = U * (Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹) *
            (U.conjTranspose * U) *
            Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ))) * U.conjTranspose := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹ * ((1 - μ i : ℝ) : ℂ)) * U.conjTranspose := by
            rw [hU_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix T T ℂ) * U.conjTranspose := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              exact inv_mul_cancel₀ (h1mμ_ne i)
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hU_right]
  have hGram_M : (sprint22_K N T Ω).conjTranspose * sprint22_K N T Ω = (Ω.card : ℂ) • (1 - M) := by
    rw [sprint22_gram_identity, smul_sub]
    congr 1
    change H0_mat N T Ω = (Ω.card : ℂ) • ((Ω.card : ℂ)⁻¹ • H0_mat N T Ω)
    rw [smul_smul, mul_inv_cancel₀ hΩne, one_smul]
  have hK_dft : ∀ (g : T → ℂ) (w : Ω),
      (sprint22_K N T Ω * Matrix.of (fun t _ => g t)) w () = restrictedDFT N T Ω g w := by
    intro g w
    rw [Matrix.mul_apply]
    unfold restrictedDFT dft sprint22_K
    have hsplit : (∑ t : ZMod N, (if h : t ∈ T then g ⟨t, h⟩ else 0) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w.val.val : ℂ) * (t.val : ℂ) / (N : ℂ))) =
        ∑ t ∈ T, (if h : t ∈ T then g ⟨t, h⟩ else 0) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w.val.val : ℂ) * (t.val : ℂ) / (N : ℂ)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ T)
      intro t _ ht
      simp [ht]
    rw [hsplit, ← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro t _
    simp only [t.property, ↓reduceDIte, Matrix.of_apply]
    ring
  have hinj_T : Function.Injective (restrictedDFT N T Ω) := by
    intro g1 g2 heq
    let v1 : Matrix T Unit ℂ := Matrix.of (fun t _ => g1 t)
    let v2 : Matrix T Unit ℂ := Matrix.of (fun t _ => g2 t)
    have hKv : sprint22_K N T Ω * (v1 - v2) = 0 := by
      ext w u
      cases u
      rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.zero_apply, hK_dft g1 w, hK_dft g2 w, heq, sub_self]
    have hzero : v1 - v2 = 0 := by
      calc v1 - v2 = (1 : Matrix T T ℂ) * (v1 - v2) := (Matrix.one_mul _).symm
        _ = (B * (1 - M)) * (v1 - v2) := by rw [hB_1mM]
        _ = (Ω.card : ℂ)⁻¹ • (B * ((Ω.card : ℂ) • (1 - M)) * (v1 - v2)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hΩne, one_smul]
        _ = (Ω.card : ℂ)⁻¹ • (B * ((sprint22_K N T Ω).conjTranspose * sprint22_K N T Ω) * (v1 - v2)) := by
            rw [← hGram_M]
        _ = (Ω.card : ℂ)⁻¹ • (B * (sprint22_K N T Ω).conjTranspose * (sprint22_K N T Ω * (v1 - v2))) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hKv, Matrix.mul_zero, smul_zero]
    funext t
    have ht := congrFun (congrFun hzero t) ()
    exact sub_eq_zero.mp ht
  have hinj_supp : Function.Injective (restrictedDFT N (supp f) Ω) := by
    subst hT; exact hinj_T
  -- Construct the dual certificate P
  let x_col : Matrix T Unit ℂ := B * sign_col22 N T f
  let c : ZMod N → ℂ := fun w =>
    if h : w ∈ Ω then (Ω.card : ℂ)⁻¹ * (sprint22_K N T Ω * x_col) ⟨w, h⟩ () else 0
  let P : ZMod N → ℂ := fun t =>
    ∑ w : ZMod N, c w * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (t.val : ℂ) / (N : ℂ))
  have hP_eq_Rrow : ∀ t : ZMod N,
      P t = (Ω.card : ℂ)⁻¹ * (sprint_Rrow N Ω t * (sprint22_K N T Ω * x_col)) () () := by
    intro t
    dsimp [P]
    have hsupp_c : (∑ w : ZMod N, c w *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (t.val : ℂ) / (N : ℂ))) =
        ∑ w ∈ Ω, c w *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * (t.val : ℂ) / (N : ℂ)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ Ω)
      intro w _ hw
      simp [c, hw]
    rw [hsupp_c, ← Finset.sum_coe_sort Ω, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [c, sprint_Rrow, w.property]
    ring
  have hcert : hasDualCert N Ω f := by
    refine ⟨P, ?_, ?_, ?_⟩
    · intro k hk
      rw [dft_idft_of_freq c k]
      simp [c, hk]
    · intro t ht
      have htT : t ∈ T := hT.symm ▸ ht
      rw [hP_eq_Rrow t]
      have hRK : ∀ w : Ω, sprint_Rrow N Ω t () w = (sprint22_K N T Ω).conjTranspose ⟨t, htT⟩ w := by
        intro w
        simp only [sprint_Rrow, Matrix.conjTranspose_apply, sprint22_K, Complex.star_def,
          ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      have hmul_eq : (sprint_Rrow N Ω t * (sprint22_K N T Ω * x_col)) () () =
          ((sprint22_K N T Ω).conjTranspose * (sprint22_K N T Ω * x_col)) ⟨t, htT⟩ () := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro w _
        rw [hRK w]
      rw [hmul_eq, ← Matrix.mul_assoc, hGram_M]
      dsimp [x_col]
      rw [Matrix.smul_mul, ← Matrix.mul_assoc, h1mM_B, Matrix.one_mul, Matrix.smul_apply,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hΩne, one_mul]
      rfl
    · intro t ht
      have htT : t ∉ T := fun h => ht (hT ▸ h)
      rw [hP_eq_Rrow t, ← Matrix.mul_assoc,
        show sprint_Rrow N Ω t * sprint22_K N T Ω = - Hrow22 N T Ω t by
          rw [sprint_Hrow_factor N T Ω t htT, neg_neg],
        Matrix.neg_mul, Matrix.neg_apply, mul_neg]
      have hB_step : B = 1 + M * B := by
        have h := h1mM_B
        rw [sub_mul, Matrix.one_mul] at h
        calc B = B - M * B + M * B := by abel
          _ = 1 + M * B := by rw [h]
      have hB_tele : ∀ m : ℕ, B = (∑ j ∈ Finset.range m, M ^ j) + M ^ m * B := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, add_assoc]
          conv_lhs => rw [ih]
          congr 1
          conv_lhs => rw [hB_step, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ]
      have hx_split : x_col = (∑ j ∈ Finset.range n, M ^ j) * sign_col22 N T f +
          (M ^ n * B) * sign_col22 N T f := by
        dsimp [x_col]
        conv_lhs => rw [hB_tele n, Matrix.add_mul]
      rw [hx_split, Matrix.mul_add, Matrix.add_apply, mul_add, neg_add]
      have hmain_eq : (Ω.card : ℂ)⁻¹ * (Hrow22 N T Ω t * ((∑ j ∈ Finset.range n, M ^ j) * sign_col22 N T f)) () () =
          P0_value N T Ω f n t := by
        rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum]
        unfold P0_value truncated_value
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_apply]
        have hXstep : (∑ s : T, Hrow22 N T Ω t () s * (M ^ j * sign_col22 N T f) s ()) =
            (Ω.card : ℂ)⁻¹ ^ j * X_value N T Ω f (j + 1) t := by
          simp only [X_value, Hrow22, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [audit22_scaled_X_column N T Ω f j s]
          ring
        rw [hXstep, pow_succ']
        ring
      rw [hmain_eq]
      have hMnB_spec : M ^ n * B =
          U * Matrix.diagonal (fun i => ((μ i ^ n / (1 - μ i) : ℝ) : ℂ)) * U.conjTranspose := by
        have hMpow : ∀ m : ℕ, M ^ m = U * Matrix.diagonal (fun i => ((μ i : ℂ) ^ m)) * U.conjTranspose := by
          intro m
          induction m with
          | zero => simp [hU_right]
          | succ m ih =>
            rw [pow_succ, ih, hM_spec]
            calc U * Matrix.diagonal (fun i => (μ i : ℂ) ^ m) * U.conjTranspose *
                  (U * Matrix.diagonal (fun i => (μ i : ℂ)) * U.conjTranspose)
                = U * (Matrix.diagonal (fun i => (μ i : ℂ) ^ m) * (U.conjTranspose * U) *
                    Matrix.diagonal (fun i => (μ i : ℂ))) * U.conjTranspose := by
                    simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i => (μ i : ℂ) ^ (m + 1)) * U.conjTranspose := by
                    rw [hU_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                    simp only [← pow_succ]
        rw [hMpow n]
        dsimp [B]
        calc U * Matrix.diagonal (fun i => (μ i : ℂ) ^ n) * U.conjTranspose *
              (U * Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹) * U.conjTranspose)
            = U * (Matrix.diagonal (fun i => (μ i : ℂ) ^ n) * (U.conjTranspose * U) *
                Matrix.diagonal (fun i => ((1 - μ i : ℝ) : ℂ)⁻¹)) * U.conjTranspose := by
                simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => ((μ i ^ n / (1 - μ i) : ℝ) : ℂ)) * U.conjTranspose := by
                rw [hU_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                congr 3; ext i
                dsimp [μ]
                push_cast
                ring
      set L : ℝ := (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ n)
      have hL_nn : 0 ≤ L := by positivity
      have hd_le : ∀ i : T, ‖((μ i ^ n / (1 - μ i) : ℝ) : ℂ)‖ ≤ L := by
        intro i
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (by linarith [h1mμ_ge i] : 0 < 1 - μ i)]
        have hnum : |μ i| ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (abs_nonneg _) (hμ_abs i) n
        have hden : (1 - μ i)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith [h1mμ_ge i]) (by norm_num)]
          norm_num; exact h1mμ_ge i
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul hden hnum (pow_nonneg (abs_nonneg _) _) (by norm_num)
      have hcol_le : colNormSq ((M ^ n * B) * sign_col22 N T f) ≤ L ^ 2 * (T.card : ℝ) := by
        rw [hMnB_spec, Matrix.mul_assoc, Matrix.mul_assoc,
          colNormSq_unitary_mul U hU_left]
        have h1 := colNormSq_diagonal_mul (fun i => ((μ i ^ n / (1 - μ i) : ℝ) : ℂ)) hL_nn hd_le
          (U.conjTranspose * sign_col22 N T f)
        have h2 : colNormSq (U.conjTranspose * sign_col22 N T f) = colNormSq (sign_col22 N T f) :=
          colNormSq_unitary_mul U.conjTranspose (by rw [Matrix.conjTranspose_conjTranspose]; exact hU_right) _
        have h3 : colNormSq (sign_col22 N T f) ≤ (T.card : ℝ) := by
          unfold colNormSq
          calc ∑ s : T, ‖sign_col22 N T f s ()‖ ^ 2
              ≤ ∑ _s : T, (1 : ℝ) := Finset.sum_le_sum (fun s _ => by
                  dsimp [sign_col22]
                  have := audit22_sign_le_one N f s.val
                  nlinarith [norm_nonneg (sgn_vec f s.val)])
            _ = (T.card : ℝ) := by simp
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg L))
      have hrow_le : ∑ s : T, ‖Hrow22 N T Ω t () s‖ ^ 2 ≤ (Ω.card : ℝ) ^ 2 * (T.card : ℝ) := by
        calc ∑ s : T, ‖Hrow22 N T Ω t () s‖ ^ 2
            ≤ ∑ _s : T, (Ω.card : ℝ) ^ 2 := Finset.sum_le_sum (fun s _ =>
                pow_le_pow_left₀ (norm_nonneg _) (audit22_Hentry_bound N T Ω t s) 2)
          _ = (T.card : ℝ) * (Ω.card : ℝ) ^ 2 := by simp
          _ = (Ω.card : ℝ) ^ 2 * (T.card : ℝ) := by ring
      have hrem_le : ‖-((Ω.card : ℂ)⁻¹ * (Hrow22 N T Ω t * (M ^ n * B * sign_col22 N T f)) () ())‖ ≤ 1 / 4 := by
        rw [norm_neg, norm_mul, norm_inv, Complex.norm_natCast]
        have hcs := norm_row_mul_col_le (Hrow22 N T Ω t) ((M ^ n * B) * sign_col22 N T f)
        have hsqrt1 : Real.sqrt (∑ s : T, ‖Hrow22 N T Ω t () s‖ ^ 2) ≤
            (Ω.card : ℝ) * Real.sqrt (T.card : ℝ) := by
          calc Real.sqrt (∑ s : T, ‖Hrow22 N T Ω t () s‖ ^ 2)
              ≤ Real.sqrt ((Ω.card : ℝ) ^ 2 * (T.card : ℝ)) := Real.sqrt_le_sqrt hrow_le
            _ = (Ω.card : ℝ) * Real.sqrt (T.card : ℝ) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hΩreal_pos)]
        have hsqrt2 : Real.sqrt (colNormSq ((M ^ n * B) * sign_col22 N T f)) ≤
            L * Real.sqrt (T.card : ℝ) := by
          calc Real.sqrt (colNormSq ((M ^ n * B) * sign_col22 N T f))
              ≤ Real.sqrt (L ^ 2 * (T.card : ℝ)) := Real.sqrt_le_sqrt hcol_le
            _ = L * Real.sqrt (T.card : ℝ) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL_nn]
        have hprod : ‖(Hrow22 N T Ω t * (M ^ n * B * sign_col22 N T f)) () ()‖ ≤
            (Ω.card : ℝ) * (L * (T.card : ℝ)) := by
          calc _ ≤ ((Ω.card : ℝ) * Real.sqrt (T.card : ℝ)) * (L * Real.sqrt (T.card : ℝ)) :=
                hcs.trans (mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _)
                  (mul_nonneg (le_of_lt hΩreal_pos) (Real.sqrt_nonneg _)))
            _ = (Ω.card : ℝ) * (L * (Real.sqrt (T.card : ℝ) * Real.sqrt (T.card : ℝ))) := by ring
            _ = (Ω.card : ℝ) * (L * (T.card : ℝ)) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        calc (Ω.card : ℝ)⁻¹ * ‖(Hrow22 N T Ω t * (M ^ n * B * sign_col22 N T f)) () ()‖
            ≤ (Ω.card : ℝ)⁻¹ * ((Ω.card : ℝ) * (L * (T.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (le_of_lt hΩreal_pos))
          _ = L * (T.card : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hΩreal_pos), one_mul]
          _ = (4 / 3 : ℝ) * (T.card : ℝ) * ((1 / 4 : ℝ) ^ n) := by dsimp [L]; ring
          _ ≤ 1 / 4 := htail
      have hmain_le : ‖-P0_value N T Ω f n t‖ ≤ 1 / 2 := by
        rw [norm_neg]; exact hP0 t htT
      calc ‖-P0_value N T Ω f n t + -((Ω.card : ℂ)⁻¹ * (Hrow22 N T Ω t * (M ^ n * B * sign_col22 N T f)) () ())‖
          ≤ ‖-P0_value N T Ω f n t‖ +
            ‖-((Ω.card : ℂ)⁻¹ * (Hrow22 N T Ω t * (M ^ n * B * sign_col22 N T f)) () ())‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 / 4 := add_le_add hmain_le hrem_le
        _ < 1 := by norm_num
  exact hasDualCert_imp_uniqueL1 hcert hinj_supp

private lemma isUniqueL1Minimizer_mono {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    {Ω1 Ω2 : Finset (ZMod N)} (hsub : Ω1 ⊆ Ω2)
    (h1 : isUniqueL1Minimizer N Ω1 f) : isUniqueL1Minimizer N Ω2 f := by
  intro g hg
  exact h1 g (fun k hk => hg k (hsub hk))

private lemma isUniqueL1Minimizer_of_supp_empty {N : ℕ} [NeZero N] (Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (hemp : supp f = ∅) : isUniqueL1Minimizer N Ω f := by
  have hf0 : ∀ t : ZMod N, f t = 0 := by
    intro t
    by_contra hne
    have : t ∈ supp f := by unfold supp; simp [hne]
    rw [hemp] at this
    exact Finset.notMem_empty t this
  have hl1f : l1_norm f = 0 := by unfold l1_norm; simp [hf0]
  intro g _
  refine ⟨?_, ?_⟩
  · rw [hl1f]; unfold l1_norm; exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · intro heq
    rw [hl1f] at heq
    unfold l1_norm at heq
    have hg0 : ∀ t : ZMod N, ‖g t‖ = 0 := by
      intro t
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp heq t (Finset.mem_univ t)
    funext t
    rw [hf0 t]
    exact norm_eq_zero.mp (hg0 t)

theorem solution : Audit.A3370.claim_15 := by
  intro M hM
  set K : ℝ := M + 10
  have hK_gt : 10 < K := by dsimp [K]; linarith
  have hK_pos : 0 < K := by linarith
  set α : ℝ := 1 / (1000000 * K)
  have hα_pos : 0 < α := by positivity
  set N₀ : ℕ := max 81 (Nat.ceil (K ^ 2) + 1)
  have hN₀_ge81 : 81 ≤ N₀ := le_max_left _ _
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  set C : ℝ := (N₀ : ℝ) ^ M + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨α, hα_pos, C, hC_pos, ?_⟩
  intro N instN hN τ hτ0 hτ1 f hcard_f
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Case 1: N < N₀
  by_cases hN_small : N < N₀
  · have hle_one : 1 ≤ C * (N : ℝ) ^ (-M) := by
      have hN_le : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hN_small
      have hpow_le : (N : ℝ) ^ M ≤ (N₀ : ℝ) ^ M := Real.rpow_le_rpow (le_of_lt hN_pos) hN_le (le_of_lt hM)
      have hNpow_pos : 0 < (N : ℝ) ^ M := Real.rpow_pos_of_pos hN_pos M
      have hinv : (N : ℝ) ^ (-M) = ((N : ℝ) ^ M)⁻¹ := Real.rpow_neg (le_of_lt hN_pos) M
      rw [hinv]
      calc (1 : ℝ) = (N : ℝ) ^ M * ((N : ℝ) ^ M)⁻¹ := (mul_inv_cancel₀ (ne_of_gt hNpow_pos)).symm
        _ ≤ C * ((N : ℝ) ^ M)⁻¹ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    have hprob_nn : 0 ≤ bernoulliProbabilityGeneric τ (fun Ω => isUniqueL1Minimizer N Ω f) :=
      bernoulli_prob_nonneg (le_of_lt hτ0) (le_of_lt hτ1) _
    linarith
  push Not at hN_small
  -- Case 2: supp f = ∅
  by_cases hsupp_emp : supp f = ∅
  · have hall : bernoulliProbabilityGeneric τ (fun Ω => isUniqueL1Minimizer N Ω f) = 1 := by
      unfold bernoulliProbabilityGeneric
      trans (∑ Ω : Finset (ZMod N), τ ^ Ω.card * (1 - τ) ^ (Fintype.card (ZMod N) - Ω.card))
      · apply Finset.sum_congr rfl
        intro Ω _
        simp [isUniqueL1Minimizer_of_supp_empty Ω f hsupp_emp]
      · exact bernoulli_weight_sum τ
    rw [hall]
    have hneg : 0 ≤ C * (N : ℝ) ^ (-M) := mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hN_pos) _)
    linarith
  -- Case 3: N ≥ N₀ ≥ 81 and (supp f).Nonempty
  set T : Finset (ZMod N) := supp f
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsupp_emp)
  have hN_ge81 : 81 ≤ N := le_trans hN₀_ge81 hN_small
  have hK2_le_N : K ^ 2 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (K ^ 2) + 1 ≤ N₀ := le_max_right _ _
    have h2 : K ^ 2 ≤ (Nat.ceil (K ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (K ^ 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (K ^ 2) ≤ N)
    exact h2.trans h3
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 ≤ (N : ℝ) := by
      have h1 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 4
        _ = 81 := by norm_num
        _ ≤ (N : ℝ) := by exact_mod_cast hN_ge81
    have h := Real.log_le_log (Real.exp_pos 4) he4
    rwa [Real.log_exp] at h
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  -- Monotonicity reduction to τ₀ = min τ (1 / 20)
  set τ₀ : ℝ := min τ (1 / 20)
  have hτ₀_pos : 0 < τ₀ := lt_min hτ0 (by norm_num)
  have hτ₀_le20 : τ₀ ≤ 1 / 20 := min_le_right _ _
  have hτ₀_le_τ : τ₀ ≤ τ := min_le_left _ _
  have hprob_mono_tau :
      bernoulliProbabilityGeneric τ₀ (fun Ω => isUniqueL1Minimizer N Ω f) ≤
      bernoulliProbabilityGeneric τ (fun Ω => isUniqueL1Minimizer N Ω f) :=
    bernoulli_prob_monotone_tau (le_of_lt hτ₀_pos) hτ₀_le_τ hτ1
      (fun Ω1 Ω2 hsub h1 => isUniqueL1Minimizer_mono f hsub h1)
  have hT_bound : (T.card : ℝ) ≤ (1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ)) := by
    have hτ_le_20τ₀ : τ ≤ 20 * τ₀ := by
      by_cases hle : τ ≤ 1 / 20
      · have : τ₀ = τ := min_eq_left hle
        rw [this]; linarith
      · have : τ₀ = 1 / 20 := min_eq_right (le_of_not_ge hle)
        rw [this]; linarith
    have hcoeff : α * (Real.log (N : ℝ))⁻¹ * (τ * (N : ℝ)) ≤
        (1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ)) := by
      have h1 : α * τ ≤ (1 / (50000 * K)) * τ₀ := by
        dsimp [α]
        have hposK : 0 < 1000000 * K := by positivity
        calc 1 / (1000000 * K) * τ ≤ 1 / (1000000 * K) * (20 * τ₀) :=
              mul_le_mul_of_nonneg_left hτ_le_20τ₀ (by positivity)
          _ = 1 / (50000 * K) * τ₀ := by field_simp [ne_of_gt hK_pos]; ring
      have hfac : 0 ≤ (Real.log (N : ℝ))⁻¹ * (N : ℝ) := by positivity
      calc α * (Real.log (N : ℝ))⁻¹ * (τ * (N : ℝ))
          = (α * τ) * ((Real.log (N : ℝ))⁻¹ * (N : ℝ)) := by ring
        _ ≤ ((1 / (50000 * K)) * τ₀) * ((Real.log (N : ℝ))⁻¹ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hfac
        _ = (1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ)) := by ring
    exact hcard_f.trans hcoeff
  have hτ₀N_ge : 50000 * K * Real.log (N : ℝ) ≤ τ₀ * (N : ℝ) := by
    have hT1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT_pos
    have h1 : (1 : ℝ) ≤ (1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ)) := hT1.trans hT_bound
    have hden_pos : 0 < 50000 * K * Real.log (N : ℝ) := by positivity
    have h2 : (1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ)) =
        (τ₀ * (N : ℝ)) / (50000 * K * Real.log (N : ℝ)) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hlogN_pos]
    rw [h2, one_le_div hden_pos] at h1
    exact h1
  have hτ₀N_pos : 0 < τ₀ * (N : ℝ) := mul_pos hτ₀_pos hN_pos
  -- Choose moment order n
  set n : ℕ := Nat.ceil ((M + 6) * Real.log (N : ℝ))
  have hn_ge : (M + 6) * Real.log (N : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_pos : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  have hn_le : (n : ℝ) ≤ K * Real.log (N : ℝ) := by
    have hlt : (n : ℝ) < (M + 6) * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [K]
    nlinarith
  have hnT_bound : (n : ℝ) * (T.card : ℝ) ≤ (1 / 50000 : ℝ) * (τ₀ * (N : ℝ)) := by
    have h1 : (n : ℝ) * (T.card : ℝ) ≤
        (K * Real.log (N : ℝ)) * ((1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ))) :=
      mul_le_mul hn_le hT_bound (Nat.cast_nonneg _) (by positivity)
    have h2 : (K * Real.log (N : ℝ)) * ((1 / (50000 * K)) * (Real.log (N : ℝ))⁻¹ * (τ₀ * (N : ℝ))) =
        (1 / 50000 : ℝ) * (τ₀ * (N : ℝ)) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hlogN_pos]
    linarith
  -- Exp(-3n) <= N^(-18) * N^(-M)
  have hexp_3n : Real.exp (-3 * (n : ℝ)) ≤ (N : ℝ) ^ (-(18 : ℝ)) * (N : ℝ) ^ (-M) := by
    have h1 : -(3 * (n : ℝ)) ≤ (-(18 : ℝ) + (-M)) * Real.log (N : ℝ) := by nlinarith
    calc Real.exp (-3 * (n : ℝ))
        = Real.exp (-(3 * (n : ℝ))) := by congr 1; ring
      _ ≤ Real.exp ((-(18 : ℝ) + (-M)) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr h1
      _ = Real.exp (-(18 : ℝ) * Real.log (N : ℝ) + (-M) * Real.log (N : ℝ)) := by congr 1; ring
      _ = Real.exp (-(18 : ℝ) * Real.log (N : ℝ)) * Real.exp ((-M) * Real.log (N : ℝ)) := Real.exp_add _ _
      _ = (N : ℝ) ^ (-(18 : ℝ)) * (N : ℝ) ^ (-M) := by
          rw [Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)),
            mul_comm (Real.log (N : ℝ))]
  -- Define the three bad events
  let E1 : Finset (ZMod N) → Prop := fun Ω => (Ω.card : ℝ) < τ₀ * (N : ℝ) / 2
  let E2 : Finset (ZMod N) → Prop := fun Ω =>
    ∃ i : T, τ₀ * (N : ℝ) / 8 < |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i|
  let E3 : Finset (ZMod N) → Prop := fun Ω =>
    τ₀ * (N : ℝ) / 2 ≤ (Ω.card : ℝ) ∧ ∃ t₀ : ZMod N, t₀ ∉ T ∧ (1 / 2 : ℝ) < ‖P0_value N T Ω f n t₀‖
  -- Bound Event 1
  have hP_E1 : bernoulliProbabilityGeneric τ₀ E1 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-M) := by
    have htail1 := bernoulli_card_lower_tail (N := N) hτ₀_pos (by linarith)
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hcoeff : (15 / 100 : ℝ) ≤ (1 - Real.log 2) / 2 := by linarith
    have hexp_arg : -((1 - Real.log 2) / 2) * (τ₀ * (N : ℝ)) ≤ (-(1 : ℝ) + (-M)) * Real.log (N : ℝ) := by
      have h1 : (15 / 100 : ℝ) * (50000 * K * Real.log (N : ℝ)) ≤ ((1 - Real.log 2) / 2) * (τ₀ * (N : ℝ)) :=
        mul_le_mul hcoeff hτ₀N_ge (by positivity) (by linarith)
      dsimp [K] at h1
      nlinarith
    have hpow1 : (N : ℝ) ^ (-(1 : ℝ)) = (N : ℝ)⁻¹ := by
      rw [Real.rpow_neg_one]
    calc bernoulliProbabilityGeneric τ₀ E1
        ≤ Real.exp (-((1 - Real.log 2) / 2) * (τ₀ * (N : ℝ))) := htail1
      _ ≤ Real.exp ((-(1 : ℝ) + (-M)) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (-(1 : ℝ) * Real.log (N : ℝ)) * Real.exp ((-M) * Real.log (N : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = (N : ℝ)⁻¹ * (N : ℝ) ^ (-M) := by
          rw [show -(1 : ℝ) * Real.log (N : ℝ) = -Real.log (N : ℝ) by ring, Real.exp_neg,
            Real.exp_log hN_pos, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-M) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hN_pos) _)
          have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
          rw [one_div]
          exact inv_anti₀ (by norm_num) hN4
  -- Bound Event 2
  have hP_E2 : bernoulliProbabilityGeneric τ₀ E2 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-M) := by
    have hsmall2 : 32 * (n : ℝ) * (T.card : ℝ) ≤ (1 / 1000 : ℝ) * (τ₀ * (N : ℝ)) := by linarith
    have h2 := event2_eigenvalue_tail T hn_pos hτ₀_pos hτ₀_le20 hsmall2
    have hT_le_N : (T.card : ℝ) ≤ (N : ℝ) := by
      have : T.card ≤ Fintype.card (ZMod N) := Finset.card_le_univ T
      rw [ZMod.card N] at this
      exact_mod_cast this
    have hn_le_N2 : (n : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hK_le_N : K ≤ (N : ℝ) := by nlinarith
      calc (n : ℝ) ≤ K * Real.log (N : ℝ) := hn_le
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hK_le_N hlogN_le_N (le_of_lt hlogN_pos) (le_of_lt hN_pos)
        _ = (N : ℝ) ^ 2 := by ring
    have hN18 : (N : ℝ) ^ 3 * (N : ℝ) ^ (-(18 : ℝ)) ≤ 1 / 4 := by
      have h1 : (N : ℝ) ^ 3 * (N : ℝ) ^ (-(18 : ℝ)) = (N : ℝ) ^ (-(15 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN_pos]
        norm_num
      rw [h1, Real.rpow_neg (le_of_lt hN_pos), show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
      apply inv_anti₀ (by norm_num)
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
      calc (4 : ℝ) ≤ (N : ℝ) := hN4
        _ = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 15 := pow_le_pow_right₀ (by linarith) (by omega)
    calc bernoulliProbabilityGeneric τ₀ E2
        ≤ (T.card : ℝ) * (n : ℝ) * Real.exp (-3 * (n : ℝ)) := h2
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 2) * ((N : ℝ) ^ (-(18 : ℝ)) * (N : ℝ) ^ (-M)) := by
          apply mul_le_mul
          · exact mul_le_mul hT_le_N hn_le_N2 (Nat.cast_nonneg _) (le_of_lt hN_pos)
          · exact hexp_3n
          · exact le_of_lt (Real.exp_pos _)
          · positivity
      _ = ((N : ℝ) ^ 3 * (N : ℝ) ^ (-(18 : ℝ))) * (N : ℝ) ^ (-M) := by ring
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-M) :=
          mul_le_mul_of_nonneg_right hN18 (Real.rpow_nonneg (le_of_lt hN_pos) _)
  -- Bound Event 3
  have hP_E3 : bernoulliProbabilityGeneric τ₀ E3 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-M) := by
    have hsmall3 : 1024 * (n : ℝ) * (T.card : ℝ) ≤ (1 / 40 : ℝ) * (τ₀ * (N : ℝ)) := by linarith
    have h3 := event3_P0_tail T f hn_pos hτ₀_pos hτ₀_le20 hsmall3
    have hn2_le_N3 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      calc (n : ℝ) ^ 2 ≤ (K * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 2
        _ = K ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 :=
            mul_le_mul hK2_le_N (pow_le_pow_left₀ (le_of_lt hlogN_pos) hlogN_le_N 2) (sq_nonneg _) (le_of_lt hN_pos)
        _ = (N : ℝ) ^ 3 := by ring
    have h2N4 : 2 * (N : ℝ) ^ 4 * (N : ℝ) ^ (-(18 : ℝ)) ≤ 1 / 4 := by
      have h1 : (N : ℝ) ^ 4 * (N : ℝ) ^ (-(18 : ℝ)) = (N : ℝ) ^ (-(14 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_add hN_pos]
        norm_num
      rw [mul_assoc, h1, Real.rpow_neg (le_of_lt hN_pos), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      have hN8 : (8 : ℝ) ≤ (N : ℝ) ^ 14 := by
        have h1 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 8 ≤ N)
        calc (8 : ℝ) ≤ (N : ℝ) := h1
          _ = (N : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (N : ℝ) ^ 14 := pow_le_pow_right₀ (by linarith) (by omega)
      have hinv : ((N : ℝ) ^ 14)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN8
      linarith
    calc bernoulliProbabilityGeneric τ₀ E3
        ≤ (N : ℝ) * (n : ℝ) * (2 * (n : ℝ) * Real.exp (-3 * (n : ℝ))) := h3
      _ = 2 * (N : ℝ) * (n : ℝ) ^ 2 * Real.exp (-3 * (n : ℝ)) := by ring
      _ ≤ 2 * (N : ℝ) * (N : ℝ) ^ 3 * ((N : ℝ) ^ (-(18 : ℝ)) * (N : ℝ) ^ (-M)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hn2_le_N3 (by positivity)
          · exact hexp_3n
          · exact le_of_lt (Real.exp_pos _)
          · positivity
      _ = (2 * (N : ℝ) ^ 4 * (N : ℝ) ^ (-(18 : ℝ))) * (N : ℝ) ^ (-M) := by ring
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (-M) :=
          mul_le_mul_of_nonneg_right h2N4 (Real.rpow_nonneg (le_of_lt hN_pos) _)
  -- Deterministic implication on ¬(E1 ∨ E2 ∨ E3)
  have htail_det : (4 / 3 : ℝ) * (T.card : ℝ) * ((1 / 4 : ℝ) ^ n) ≤ 1 / 4 := by
    have hT_le_N : (T.card : ℝ) ≤ (N : ℝ) := by
      have : T.card ≤ Fintype.card (ZMod N) := Finset.card_le_univ T
      rw [ZMod.card N] at this
      exact_mod_cast this
    have hinv4_le : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [Real.exp_neg]
      calc (1 / 4 : ℝ) ≤ (3 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he1
    have h4pow : ((1 / 4 : ℝ) ^ n) ≤ (N : ℝ) ^ (-(6 : ℝ)) := by
      have hn6 : -(n : ℝ) ≤ -(6 : ℝ) * Real.log (N : ℝ) := by nlinarith
      calc ((1 / 4 : ℝ) ^ n) ≤ (Real.exp (-1 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) hinv4_le n
        _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(6 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hn6
        _ = (N : ℝ) ^ (-(6 : ℝ)) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
    have hN5 : (N : ℝ) * (N : ℝ) ^ (-(6 : ℝ)) ≤ (1 / 81 : ℝ) := by
      have h1 : (N : ℝ) * (N : ℝ) ^ (-(6 : ℝ)) = (N : ℝ) ^ (-(5 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; norm_num
      rw [h1, Real.rpow_neg (le_of_lt hN_pos), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
      apply inv_anti₀ (by norm_num)
      have hN81 : (81 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge81
      calc (81 : ℝ) ≤ (N : ℝ) := hN81
        _ = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
    calc (4 / 3 : ℝ) * (T.card : ℝ) * ((1 / 4 : ℝ) ^ n)
        ≤ (4 / 3 : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(6 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT_le_N (by norm_num)) h4pow (by positivity) (by positivity)
      _ = (4 / 3 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-(6 : ℝ))) := by ring
      _ ≤ (4 / 3 : ℝ) * (1 / 81 : ℝ) := mul_le_mul_of_nonneg_left hN5 (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hgood_imp : ∀ Ω : Finset (ZMod N), ¬ (E1 Ω ∨ E2 Ω ∨ E3 Ω) → isUniqueL1Minimizer N Ω f := by
    intro Ω hgood
    push Not at hgood
    obtain ⟨h1, h2, h3⟩ := hgood
    have hcard : τ₀ * (N : ℝ) / 2 ≤ (Ω.card : ℝ) := not_lt.mp h1
    have hΩpos : 0 < Ω.card := by
      have : (0 : ℝ) < (Ω.card : ℝ) := by linarith
      exact_mod_cast this
    have heig : ∀ i : T, |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i| ≤ (Ω.card : ℝ) / 4 := by
      intro i
      have hi : |(Matrix.IsHermitian.ext (H0_conjugate N T Ω)).eigenvalues i| ≤ τ₀ * (N : ℝ) / 8 := by
        by_contra hgt
        exact h2 ⟨i, lt_of_not_ge hgt⟩
      linarith
    have hP0 : ∀ t₀ : ZMod N, t₀ ∉ T → ‖P0_value N T Ω f n t₀‖ ≤ 1 / 2 := by
      intro t₀ ht₀
      by_contra hgt
      exact h3 ⟨hcard, t₀, ht₀, lt_of_not_ge hgt⟩
    exact spectral_dual_cert_of_events T Ω f rfl hn_pos hΩpos heig hP0 htail_det
  -- Combine probabilities via union bound and complement
  have hbad_le : bernoulliProbabilityGeneric τ₀ (fun Ω => E1 Ω ∨ E2 Ω ∨ E3 Ω) ≤
      (3 / 4 : ℝ) * (N : ℝ) ^ (-M) := by
    have hu1 := bernoulli_prob_union_le (le_of_lt hτ₀_pos) (by linarith) E1 (fun Ω => E2 Ω ∨ E3 Ω)
    have hu2 := bernoulli_prob_union_le (le_of_lt hτ₀_pos) (by linarith) E2 E3
    linarith
  have hcompl := bernoulli_prob_compl τ₀ (fun Ω => E1 Ω ∨ E2 Ω ∨ E3 Ω)
  have hmono_good := bernoulli_prob_mono (le_of_lt hτ₀_pos) (by linarith) hgood_imp
  have hC_ge1 : (3 / 4 : ℝ) ≤ C := by
    dsimp [C]
    have : 0 ≤ (N₀ : ℝ) ^ M := Real.rpow_nonneg (le_of_lt hN₀_pos) M
    linarith
  have hfinal_tau0 : 1 - C * (N : ℝ) ^ (-M) ≤
      bernoulliProbabilityGeneric τ₀ (fun Ω => isUniqueL1Minimizer N Ω f) := by
    have h1 : (3 / 4 : ℝ) * (N : ℝ) ^ (-M) ≤ C * (N : ℝ) ^ (-M) :=
      mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg (le_of_lt hN_pos) _)
    linarith
  exact hfinal_tau0.trans hprob_mono_tau

end Sub.S6390
