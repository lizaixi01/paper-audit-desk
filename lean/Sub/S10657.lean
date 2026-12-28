import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10657

open scoped BigOperators

private lemma bernoulliProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℕ} (ω : Fin t → Bool) : 0 ≤ Audit.A9083.bernoulliProb p ω := by
  unfold Audit.A9083.bernoulliProb
  refine Finset.prod_nonneg ?_
  intro j _
  cases ω j <;> simp <;> linarith

private lemma sum_bernoulliProb (p : ℝ) (t : ℕ) :
    ∑ ω : Fin t → Bool, Audit.A9083.bernoulliProb p ω = 1 := by
  induction t with
  | zero =>
    simp [Audit.A9083.bernoulliProb]
  | succ k ih =>
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ω => (ω (Fin.last k), fun j => ω j.castSucc)
        invFun := fun bω => Fin.snoc bω.2 bω.1
        left_inv := fun ω => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc]
          · intro j; simp [Fin.snoc]
        right_inv := fun ⟨b, ω⟩ => by
          ext
          · simp [Fin.snoc]
          · simp [Fin.snoc] }
    have hbij :
        ∑ ω : Fin (k + 1) → Bool, Audit.A9083.bernoulliProb p ω =
          ∑ bω : Bool × (Fin k → Bool),
            (if bω.1 then p else 1 - p) * Audit.A9083.bernoulliProb p bω.2 := by
      refine Fintype.sum_equiv e _ _ ?_
      intro ω
      unfold Audit.A9083.bernoulliProb
      rw [Fin.prod_univ_castSucc, mul_comm]
      rfl
    rw [hbij, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, ih, mul_one]
    ring

private lemma sum_split_last {p : ℝ} {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∑ ω : Fin (k + 1) → Bool, Audit.A9083.bernoulliProb p ω * F ω =
      ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' *
        (p * F (Fin.snoc ω' true) + (1 - p) * F (Fin.snoc ω' false)) := by
  let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun ω => (ω (Fin.last k), fun j => ω j.castSucc)
      invFun := fun bω => Fin.snoc bω.2 bω.1
      left_inv := fun ω => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro j; simp [Fin.snoc]
      right_inv := fun ⟨b, ω⟩ => by
        ext
        · simp [Fin.snoc]
        · simp [Fin.snoc] }
  have hbij :
      ∑ ω : Fin (k + 1) → Bool, Audit.A9083.bernoulliProb p ω * F ω =
        ∑ bω : Bool × (Fin k → Bool),
          ((if bω.1 then p else 1 - p) * Audit.A9083.bernoulliProb p bω.2) *
            F (Fin.snoc bω.2 bω.1) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro ω
    have hprob : Audit.A9083.bernoulliProb p ω =
        (if ω (Fin.last k) then p else 1 - p) *
          Audit.A9083.bernoulliProb p (fun j => ω j.castSucc) := by
      unfold Audit.A9083.bernoulliProb
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hsnoc : Fin.snoc (fun j : Fin k => ω j.castSucc) (ω (Fin.last k)) = ω :=
      e.left_inv ω
    change Audit.A9083.bernoulliProb p ω * F ω =
      ((if ω (Fin.last k) then p else 1 - p) * Audit.A9083.bernoulliProb p (fun j => ω j.castSucc)) *
        F (Fin.snoc (fun j => ω j.castSucc) (ω (Fin.last k)))
    rw [hprob, hsnoc]
  rw [hbij, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ω' _
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private lemma bernoulliAdamV_nonneg {β₂ C : ℝ} (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (t : ℕ) (ω : Fin t → Bool) : 0 ≤ Audit.A9083.bernoulliAdamV β₂ C t ω := by
  induction t with
  | zero => simp [Audit.A9083.bernoulliAdamV]
  | succ k ih =>
    simp only [Audit.A9083.bernoulliAdamV]
    have h1 := ih (fun j => ω j.castSucc)
    have h2 : 0 ≤ 1 - β₂ := by linarith
    positivity

private lemma bernoulliAdamM_le_C {β₁ C : ℝ} (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hC : 0 ≤ C)
    (t : ℕ) (ω : Fin t → Bool) : Audit.A9083.bernoulliAdamM β₁ C t ω ≤ C := by
  induction t with
  | zero => simp [Audit.A9083.bernoulliAdamM, hC]
  | succ k ih =>
    simp only [Audit.A9083.bernoulliAdamM]
    have h1 := ih (fun j => ω j.castSucc)
    have hg : (if ω (Fin.last k) then C else (-1 : ℝ)) ≤ C := by
      cases ω (Fin.last k) <;> simp <;> linarith
    nlinarith

private lemma bernoulliAdamM_formula (β₁ C : ℝ) (t : ℕ) (ω : Fin t → Bool) :
    Audit.A9083.bernoulliAdamM β₁ C t ω =
      (1 - β₁) * ∑ i : Fin t, β₁ ^ (t - 1 - i.val) * (if ω i then C else -1) := by
  induction t with
  | zero => simp [Audit.A9083.bernoulliAdamM]
  | succ k ih =>
    simp only [Audit.A9083.bernoulliAdamM]
    rw [ih (fun j => ω j.castSucc), Fin.sum_univ_castSucc]
    have hlast : k + 1 - 1 - (Fin.last k).val = 0 := by simp
    rw [hlast, pow_zero, one_mul]
    have hshift :
        ∑ i : Fin k, β₁ ^ (k + 1 - 1 - (i.castSucc : Fin (k + 1)).val) * (if ω i.castSucc then C else -1) =
          β₁ * ∑ i : Fin k, β₁ ^ (k - 1 - i.val) * (if ω i.castSucc then C else -1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hexp : k + 1 - 1 - (i.castSucc : Fin (k + 1)).val = (k - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [hexp, pow_succ]
      ring
    rw [hshift]
    ring

private lemma bernoulliAdamV_formula (β₂ C : ℝ) (t : ℕ) (ω : Fin t → Bool) :
    Audit.A9083.bernoulliAdamV β₂ C t ω =
      (1 - β₂) * ∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2 := by
  induction t with
  | zero => simp [Audit.A9083.bernoulliAdamV]
  | succ k ih =>
    simp only [Audit.A9083.bernoulliAdamV]
    rw [ih (fun j => ω j.castSucc), Fin.sum_univ_castSucc]
    have hlast : k + 1 - 1 - (Fin.last k).val = 0 := by simp
    rw [hlast, pow_zero, one_mul]
    have hshift :
        ∑ i : Fin k, β₂ ^ (k + 1 - 1 - (i.castSucc : Fin (k + 1)).val) * (if ω i.castSucc then C else -1) ^ 2 =
          β₂ * ∑ i : Fin k, β₂ ^ (k - 1 - i.val) * (if ω i.castSucc then C else -1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hexp : k + 1 - 1 - (i.castSucc : Fin (k + 1)).val = (k - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [hexp, pow_succ]
      ring
    rw [hshift]
    ring

private lemma geom_sum_le_inv_b (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hden : 0 < 1 - r := by linarith
  have h1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have : r - 1 = -(1 - r) := by ring
    rw [this, div_neg, ← neg_div]
    congr 1; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (le_of_lt hden)

private lemma bernoulliAdamM_sq_le_A_mul_V {β₁ β₂ C : ℝ}
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hβ_lt : β₁ < Real.sqrt β₂) (t : ℕ) (ω : Fin t → Bool) :
    (Audit.A9083.bernoulliAdamM β₁ C t ω) ^ 2 ≤
      ((1 - β₁) ^ 2 * β₂ / ((1 - β₂) * (β₂ - β₁ ^ 2))) *
        Audit.A9083.bernoulliAdamV β₂ C t ω := by
  have hβ1sq_lt : β₁ ^ 2 < β₂ := by
    calc β₁ ^ 2 < (Real.sqrt β₂) ^ 2 := pow_lt_pow_left₀ hβ_lt hβ1_0 (by norm_num)
      _ = β₂ := Real.sq_sqrt (le_of_lt hβ2_0)
  have hdiff : 0 < β₂ - β₁ ^ 2 := by linarith
  have h1β2 : 0 < 1 - β₂ := by linarith
  let r : ℝ := β₁ ^ 2 / β₂
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hβ2_0).mpr hβ1sq_lt
  rw [bernoulliAdamM_formula, bernoulliAdamV_formula, mul_pow]
  have hcs :
      (∑ i : Fin t, β₁ ^ (t - 1 - i.val) * (if ω i then C else -1)) ^ 2 ≤
        (∑ i : Fin t, r ^ (t - 1 - i.val)) *
          (∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2) := by
    have hrew :
        ∑ i : Fin t, β₁ ^ (t - 1 - i.val) * (if ω i then C else -1) =
          ∑ i : Fin t,
            (β₁ / Real.sqrt β₂) ^ (t - 1 - i.val) *
              ((Real.sqrt β₂) ^ (t - 1 - i.val) * (if ω i then C else -1)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ2_0))]
    rw [hrew]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t))
      (fun i => (β₁ / Real.sqrt β₂) ^ (t - 1 - i.val))
      (fun i => (Real.sqrt β₂) ^ (t - 1 - i.val) * (if ω i then C else -1))
    have hl : ∑ i : Fin t, ((β₁ / Real.sqrt β₂) ^ (t - 1 - i.val)) ^ 2 =
        ∑ i : Fin t, r ^ (t - 1 - i.val) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← pow_mul, mul_comm (t - 1 - i.val) 2, pow_mul, div_pow, Real.sq_sqrt (le_of_lt hβ2_0)]
    have hr' : ∑ i : Fin t, ((Real.sqrt β₂) ^ (t - 1 - i.val) * (if ω i then C else -1)) ^ 2 =
        ∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_pow, ← pow_mul, mul_comm (t - 1 - i.val) 2, pow_mul, Real.sq_sqrt (le_of_lt hβ2_0)]
    rwa [hl, hr'] at hcs0
  have hgeom : ∑ i : Fin t, r ^ (t - 1 - i.val) ≤ 1 / (1 - r) := by
    have hbij : ∑ i : Fin t, r ^ (t - 1 - i.val) = ∑ j ∈ Finset.range t, r ^ j := by
      refine Finset.sum_bij (fun i _ => t - 1 - i.val) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_range]; omega
      · intro i1 _ i2 _ h; exact Fin.ext (by omega)
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨⟨t - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _; rfl
    rw [hbij]
    exact geom_sum_le_inv_b r hr0 hr1 t
  have hinv_eq : 1 / (1 - r) = β₂ / (β₂ - β₁ ^ 2) := by
    dsimp only [r]
    field_simp [ne_of_gt hβ2_0, ne_of_gt hdiff]
  have hsum_nn : 0 ≤ ∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (le_of_lt hβ2_0) _) (sq_nonneg _))
  have h1 : (1 - β₁) ^ 2 * (∑ i : Fin t, β₁ ^ (t - 1 - i.val) * (if ω i then C else -1)) ^ 2 ≤
      (1 - β₁) ^ 2 * ((β₂ / (β₂ - β₁ ^ 2)) *
        ∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right (hinv_eq ▸ hgeom) hsum_nn)
  have hrew : (1 - β₁) ^ 2 * ((β₂ / (β₂ - β₁ ^ 2)) *
        ∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2) =
      ((1 - β₁) ^ 2 * β₂ / ((1 - β₂) * (β₂ - β₁ ^ 2))) *
        ((1 - β₂) * ∑ i : Fin t, β₂ ^ (t - 1 - i.val) * (if ω i then C else -1) ^ 2) := by
    field_simp [ne_of_gt h1β2, ne_of_gt hdiff]
  linarith

private lemma expected_bernoulliAdamV (β₂ C p : ℝ) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ∑ ω : Fin t → Bool, Audit.A9083.bernoulliProb p ω * Audit.A9083.bernoulliAdamV β₂ C t ω ≤
      p * C ^ 2 + (1 - p) := by
  have hnn : 0 ≤ p * C ^ 2 + (1 - p) := by nlinarith [sq_nonneg C]
  induction t with
  | zero =>
    simp only [Audit.A9083.bernoulliAdamV, mul_zero, Finset.sum_const_zero]
    exact hnn
  | succ k ih =>
    rw [sum_split_last (fun ω => Audit.A9083.bernoulliAdamV β₂ C (k + 1) ω)]
    have hstep : ∀ ω' : Fin k → Bool,
        p * Audit.A9083.bernoulliAdamV β₂ C (k + 1) (Fin.snoc ω' true) +
        (1 - p) * Audit.A9083.bernoulliAdamV β₂ C (k + 1) (Fin.snoc ω' false) =
        β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) * (p * C ^ 2 + (1 - p)) := by
      intro ω'
      simp only [Audit.A9083.bernoulliAdamV, Fin.snoc_last, Fin.snoc_castSucc,
        ↓reduceIte, Bool.false_eq_true]
      ring
    have hterm : ∀ ω' : Fin k → Bool,
        Audit.A9083.bernoulliProb p ω' *
          (p * Audit.A9083.bernoulliAdamV β₂ C (k + 1) (Fin.snoc ω' true) +
           (1 - p) * Audit.A9083.bernoulliAdamV β₂ C (k + 1) (Fin.snoc ω' false)) =
        β₂ * (Audit.A9083.bernoulliProb p ω' * Audit.A9083.bernoulliAdamV β₂ C k ω') +
          Audit.A9083.bernoulliProb p ω' * ((1 - β₂) * (p * C ^ 2 + (1 - p))) := by
      intro ω'; rw [hstep ω']; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_bernoulliProb, one_mul]
    nlinarith

private lemma one_sub_pow_ge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg p)]

private lemma prob_all_false_tail (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k r : ℕ) :
    1 - (r : ℝ) * p ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ∀ i : Fin k, k - r ≤ i.val → ω i = false),
        Audit.A9083.bernoulliProb p ω := by
  -- Use induction on k and r: the exact probability is (1 - p)^(min k r)
  have hexact : ∀ m s : ℕ,
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool => ∀ i : Fin m, m - s ≤ i.val → ω i = false),
        Audit.A9083.bernoulliProb p ω = (1 - p) ^ (min m s) := by
    intro m
    induction m with
    | zero =>
      intro s
      simp [Audit.A9083.bernoulliProb]
    | succ m ih =>
      intro s
      by_cases hs : s = 0
      · subst hs
        have hfilt : Finset.univ.filter (fun ω : Fin (m + 1) → Bool =>
            ∀ i : Fin (m + 1), m + 1 - 0 ≤ i.val → ω i = false) = Finset.univ := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro i hi; omega
        rw [hfilt, sum_bernoulliProb]
        simp
      · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
        let P : (Fin (m + 1) → Bool) → Prop := fun ω => ∀ i : Fin (m + 1), m + 1 - s ≤ i.val → ω i = false
        let P' : (Fin m → Bool) → Prop := fun ω' => ∀ i : Fin m, m - (s - 1) ≤ i.val → ω' i = false
        classical
        have h1 :
            ∑ ω ∈ Finset.univ.filter P, Audit.A9083.bernoulliProb p ω =
              ∑ ω : Fin (m + 1) → Bool, Audit.A9083.bernoulliProb p ω * (if P ω then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro ω _; split_ifs <;> ring
        rw [h1, sum_split_last (fun ω => if P ω then (1 : ℝ) else 0)]
        have htrue : ∀ ω' : Fin m → Bool, ¬ P (Fin.snoc ω' true) := by
          intro ω' hP
          have := hP (Fin.last m) (by simp; omega)
          rw [Fin.snoc_last] at this
          exact Bool.noConfusion this
        have hfalse : ∀ ω' : Fin m → Bool, P (Fin.snoc ω' false) ↔ P' ω' := by
          intro ω'
          constructor
          · intro hP i hi
            have := hP i.castSucc (by simp only [Fin.val_castSucc]; omega)
            simpa [Fin.snoc] using this
          · intro hP' i
            refine Fin.lastCases ?_ ?_ i
            · intro _; exact Fin.snoc_last _ _
            · intro j hi
              have hj : m - (s - 1) ≤ j.val := by
                simp only [Fin.val_castSucc] at hi
                omega
              rw [Fin.snoc_castSucc]
              exact hP' j hj
        have hrew :
            ∑ ω' : Fin m → Bool, Audit.A9083.bernoulliProb p ω' *
              (p * (if P (Fin.snoc ω' true) then (1 : ℝ) else 0) +
               (1 - p) * (if P (Fin.snoc ω' false) then (1 : ℝ) else 0)) =
            (1 - p) * ∑ ω' ∈ Finset.univ.filter P', Audit.A9083.bernoulliProb p ω' := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro ω' _
          rw [if_neg (htrue ω'), if_congr (hfalse ω') rfl rfl]
          split_ifs <;> ring
        rw [hrew, ih (s - 1)]
        have hmin : min (m + 1) s = min m (s - 1) + 1 := by omega
        rw [hmin, pow_succ']
  rw [hexact k r]
  have h1 := one_sub_pow_ge p hp0 hp1 (min k r)
  have hle : ((min k r : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.min_le_right k r)
  nlinarith

private lemma bernoulliAdamM_nonpos_of_tail_false {β₁ C : ℝ}
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hC : 0 ≤ C) {k r : ℕ}
    (hpow : β₁ ^ r * (C + 1) ≤ 1)
    {ω : Fin k → Bool} (hfalse : ∀ i : Fin k, k - r ≤ i.val → ω i = false) :
    Audit.A9083.bernoulliAdamM β₁ C k ω ≤ 0 := by
  rw [bernoulliAdamM_formula]
  have h1β1 : 0 < 1 - β₁ := by linarith
  refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1β1) ?_
  by_cases hkr : k ≤ r
  · refine Finset.sum_nonpos ?_
    intro i _
    have hfi : ω i = false := hfalse i (by omega)
    rw [hfi]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
    linarith [pow_nonneg hβ1_0 (k - 1 - i.val)]
  · push_neg at hkr
    -- Split into head (i.val < k - r) where coeff ≤ C, and tail (k - r ≤ i.val) where coeff = -1
    have hsum_le :
        ∑ i : Fin k, β₁ ^ (k - 1 - i.val) * (if ω i then C else -1) ≤
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < k - r), β₁ ^ (k - 1 - i.val) * C) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => k - r ≤ i.val), -(β₁ ^ (k - 1 - i.val))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin k => i.val < k - r)]
      have hnot : Finset.univ.filter (fun i : Fin k => ¬ i.val < k - r) =
          Finset.univ.filter (fun i : Fin k => k - r ≤ i.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hnot]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum ?_
        intro i _
        have hg : (if ω i then C else (-1 : ℝ)) ≤ C := by cases ω i <;> simp <;> linarith
        exact mul_le_mul_of_nonneg_left hg (pow_nonneg hβ1_0 _)
      · refine Finset.sum_le_sum ?_
        intro i hi
        have hfi : ω i = false := hfalse i (Finset.mem_filter.mp hi).2
        rw [hfi]; simp
    have hhead :
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < k - r), β₁ ^ (k - 1 - i.val) * C ≤
          β₁ ^ r * C / (1 - β₁) := by
      rw [← Finset.sum_mul]
      have hbij :
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < k - r), β₁ ^ (k - 1 - i.val) =
            β₁ ^ r * ∑ j ∈ Finset.range (k - r), β₁ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => k - 1 - i.val - r) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter] at hi; simp only [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_filter] at hi1 hi2; exact Fin.ext (by omega)
        · intro j hj; simp only [Finset.mem_range] at hj
          refine ⟨⟨k - 1 - r - j, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
        · intro i hi
          simp only [Finset.mem_filter] at hi
          have hexp : k - 1 - i.val = r + (k - 1 - i.val - r) := by omega
          conv_lhs => rw [hexp, pow_add]
      rw [hbij]
      have hgeom := geom_sum_le_inv_b β₁ hβ1_0 hβ1_1 (k - r)
      have h1 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hβ1_0 r)
      have h2 := mul_le_mul_of_nonneg_right h1 hC
      have hrew : β₁ ^ r * (1 / (1 - β₁)) * C = β₁ ^ r * C / (1 - β₁) := by ring
      linarith
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => k - r ≤ i.val), -(β₁ ^ (k - 1 - i.val)) =
          -((1 - β₁ ^ r) / (1 - β₁)) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      have hbij :
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => k - r ≤ i.val), β₁ ^ (k - 1 - i.val) =
            ∑ j ∈ Finset.range r, β₁ ^ j := by
        refine Finset.sum_bij (fun i _ => k - 1 - i.val) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter] at hi; simp only [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_filter] at hi1 hi2; exact Fin.ext (by omega)
        · intro j hj; simp only [Finset.mem_range] at hj
          refine ⟨⟨k - 1 - j, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
        · intro i _; rfl
      rw [hbij, geom_sum_eq (ne_of_lt hβ1_1)]
      have : β₁ - 1 = -(1 - β₁) := by ring
      rw [this, div_neg, ← neg_div]
      congr 1; ring
    have hcomb : β₁ ^ r * C / (1 - β₁) + -((1 - β₁ ^ r) / (1 - β₁)) ≤ 0 := by
      have hrew : β₁ ^ r * C / (1 - β₁) + -((1 - β₁ ^ r) / (1 - β₁)) =
          (β₁ ^ r * (C + 1) - 1) / (1 - β₁) := by ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1β1)
    linarith

-- [REPAIR] NON_DEGENERACY: Added δ < C₀ so that p = (1 + δ) / (C + 1) lies
-- strictly in (0, 1) and defines a valid Bernoulli probability.
theorem prove_claim_8 : Audit.A9083.claim_8 := by
  intro β₁ β₂ δ hβ1_0 hβ1_1 hβ2_0 hβ2_1 hβ_lt hδ
  have hβ2_pos : 0 < β₂ := by
    by_contra hnot
    have h0 : β₂ = 0 := le_antisymm (not_lt.mp hnot) hβ2_0
    rw [h0, Real.sqrt_zero] at hβ_lt
    linarith
  have h1β1 : 0 < 1 - β₁ := by linarith
  have h1β2 : 0 < 1 - β₂ := by linarith
  have hs1β2 : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1β2
  have hβ1sq_lt : β₁ ^ 2 < β₂ := by
    calc β₁ ^ 2 < (Real.sqrt β₂) ^ 2 := pow_lt_pow_left₀ hβ_lt hβ1_0 (by norm_num)
      _ = β₂ := Real.sq_sqrt hβ2_0
  have hdiff : 0 < β₂ - β₁ ^ 2 := by linarith
  -- Choose C₀ > δ large enough
  let M₂ : ℝ := β₁ * (1 - β₁) / Real.sqrt ((1 - β₂) * (β₂ - β₁ ^ 2))
  let L : ℝ := if h : 0 < β₁ then Real.log (1 / β₁) else 1
  have hL_pos : 0 < L := by
    dsimp only [L]
    split_ifs with h
    · exact Real.log_pos ((one_lt_div h).mpr hβ1_1)
    · norm_num
  let c3 : ℝ := (1 - β₁) / (4 * Real.sqrt (2 * (1 + δ)))
  have hc3_pos : 0 < c3 := by positivity
  let c1 : ℝ := (1 + δ) / Real.sqrt (1 - β₂)
  let c2 : ℝ := M₂ * (4 / L + 1) * (1 + δ)
  let Y0 : ℝ := max 1 ((c1 + c2) / c3 + 1)
  have hY0_ge1 : 1 ≤ Y0 := le_max_left _ _
  let C0 : ℝ := max (2 * (1 + δ) + 1) (Y0 ^ 4)
  have hC0_gt_δ : δ < C0 := by
    have : 2 * (1 + δ) + 1 ≤ C0 := le_max_left _ _
    linarith
  refine ⟨C0, hC0_gt_δ, ?_⟩
  intro C hCC0 t α_t ht1 hαt
  rcases t with _ | k
  · omega
  unfold Audit.A9083.expectedAdamDelta
  dsimp only
  let p : ℝ := (1 + δ) / (C + 1)
  have hC_ge : 2 * (1 + δ) + 1 ≤ C := le_trans (le_max_left _ _) hCC0
  have hC_pos : 0 < C := by linarith
  have hC1_pos : 0 < C + 1 := by linarith
  have hp0 : 0 < p := div_pos (by linarith) hC1_pos
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_iff₀ hC1_pos]
    linarith
  have hp1 : p ≤ 1 := by linarith
  -- Factor out α_t > 0 and split last bit
  have hfactor :
      (∑ ω : Fin (k + 1) → Bool,
        Audit.A9083.bernoulliProb p ω *
          (-(α_t * Audit.A9083.bernoulliAdamM β₁ C (k + 1) ω) /
            Real.sqrt (Audit.A9083.bernoulliAdamV β₂ C (k + 1) ω))) =
      α_t * ∑ ω : Fin (k + 1) → Bool,
        Audit.A9083.bernoulliProb p ω *
          (-Audit.A9083.bernoulliAdamM β₁ C (k + 1) ω /
            Real.sqrt (Audit.A9083.bernoulliAdamV β₂ C (k + 1) ω)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ω _; ring
  rw [hfactor]
  refine mul_nonneg (le_of_lt hαt) ?_
  rw [sum_split_last (fun ω =>
    -Audit.A9083.bernoulliAdamM β₁ C (k + 1) ω /
      Real.sqrt (Audit.A9083.bernoulliAdamV β₂ C (k + 1) ω))]
  let T1 : (Fin k → Bool) → ℝ := fun ω' =>
    -(β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' + (1 - β₁) * C) /
      Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) * C ^ 2)
  let T2 : (Fin k → Bool) → ℝ := fun ω' =>
    -(β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω') /
      Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂))
  let T3 : (Fin k → Bool) → ℝ := fun ω' =>
    (1 - β₁) / Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂))
  have hdecomp :
      ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' *
        (p * (-Audit.A9083.bernoulliAdamM β₁ C (k + 1) (Fin.snoc ω' true) /
            Real.sqrt (Audit.A9083.bernoulliAdamV β₂ C (k + 1) (Fin.snoc ω' true))) +
         (1 - p) * (-Audit.A9083.bernoulliAdamM β₁ C (k + 1) (Fin.snoc ω' false) /
            Real.sqrt (Audit.A9083.bernoulliAdamV β₂ C (k + 1) (Fin.snoc ω' false)))) =
      p * (∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T1 ω') +
      (1 - p) * (∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T2 ω') +
      (1 - p) * (∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T3 ω') := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω' _
    simp only [Audit.A9083.bernoulliAdamM, Audit.A9083.bernoulliAdamV,
      Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, Bool.false_eq_true, T1, T2, T3]
    have hneg1sq : ((-1 : ℝ) ^ 2) = 1 := by norm_num
    rw [hneg1sq, mul_one]
    ring
  rw [hdecomp]
  let y : ℝ := Real.sqrt (Real.sqrt (C + 1))
  have hy4 : y ^ 4 = C + 1 := by
    have h1 : y ^ 2 = Real.sqrt (C + 1) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (C + 1)) ^ 2 := by rw [h1]
      _ = C + 1 := Real.sq_sqrt (le_of_lt hC1_pos)
  have hy_ge_Y0 : Y0 ≤ y := by
    have hY4 : Y0 ^ 4 ≤ y ^ 4 := by
      rw [hy4]
      have : Y0 ^ 4 ≤ C := le_trans (le_max_right _ _) hCC0
      linarith
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    by_contra hlt
    push_neg at hlt
    have hstrict : y ^ 4 < Y0 ^ 4 := pow_lt_pow_left₀ hlt hy0 (by norm_num)
    linarith
  have hy_ge1 : 1 ≤ y := le_trans hY0_ge1 hy_ge_Y0
  have hy_pos : 0 < y := by linarith
  -- Bound 1: E[p * T1] ≥ -c1 / y^3
  have hET1 : -(c1 / y ^ 3) ≤ p * ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T1 ω' := by
    have hT1_ge : ∀ ω' : Fin k → Bool, -(1 / Real.sqrt (1 - β₂)) ≤ T1 ω' := by
      intro ω'
      dsimp only [T1]
      have hm_le := bernoulliAdamM_le_C hβ1_0 hβ1_1 (le_of_lt hC_pos) k ω'
      have hv_nn := bernoulliAdamV_nonneg (C := C) hβ2_0 hβ2_1 k ω'
      have hnum : β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' + (1 - β₁) * C ≤ C := by nlinarith
      have hden_ge : Real.sqrt (1 - β₂) * C ≤
          Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) * C ^ 2) := by
        have hsq : (Real.sqrt (1 - β₂) * C) ^ 2 = (1 - β₂) * C ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt h1β2)]
        calc Real.sqrt (1 - β₂) * C = Real.sqrt ((Real.sqrt (1 - β₂) * C) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt ((1 - β₂) * C ^ 2) := by rw [hsq]
          _ ≤ Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) * C ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
      have hden_pos : 0 < Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) * C ^ 2) :=
        lt_of_lt_of_le (by positivity) hden_ge
      have hdiv_le : (β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' + (1 - β₁) * C) /
          Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) * C ^ 2) ≤
          1 / Real.sqrt (1 - β₂) := by
        rw [div_le_div_iff₀ hden_pos hs1β2]
        have h1 : (β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' + (1 - β₁) * C) * Real.sqrt (1 - β₂) ≤
            C * Real.sqrt (1 - β₂) := mul_le_mul_of_nonneg_right hnum (le_of_lt hs1β2)
        linarith
      rw [neg_div]
      linarith
    have hsum_ge : -(1 / Real.sqrt (1 - β₂)) ≤
        ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T1 ω' := by
      calc -(1 / Real.sqrt (1 - β₂))
          = ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * -(1 / Real.sqrt (1 - β₂)) := by
            rw [← Finset.sum_mul, sum_bernoulliProb, one_mul]
        _ ≤ ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T1 ω' :=
            Finset.sum_le_sum (fun ω' _ =>
              mul_le_mul_of_nonneg_left (hT1_ge ω') (bernoulliProb_nonneg (le_of_lt hp0) hp1 ω'))
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hp0)
    have hp_eq : p * -(1 / Real.sqrt (1 - β₂)) = -(c1 / y ^ 4) := by
      dsimp only [p, c1]
      rw [← hy4]
      ring
    have hy34 : c1 / y ^ 4 ≤ c1 / y ^ 3 := by
      have hc1_nn : 0 ≤ c1 := by positivity
      have hpow : y ^ 3 ≤ y ^ 4 := by nlinarith [pow_nonneg (le_of_lt hy_pos) 3]
      exact div_le_div_of_nonneg_left hc1_nn (by positivity) hpow
    linarith
  -- Bound 2: E[(1-p) * T2] ≥ -c2 / y^3
  have hET2 : -(c2 / y ^ 3) ≤
      (1 - p) * ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T2 ω' := by
    by_cases hβ1_zero : β₁ = 0
    · have hT2_0 : ∀ ω' : Fin k → Bool, T2 ω' = 0 := fun ω' => by simp [T2, hβ1_zero]
      simp_rw [hT2_0, mul_zero, Finset.sum_const_zero, mul_zero]
      have hc2_nn : 0 ≤ c2 := by dsimp only [c2, M₂]; positivity
      exact neg_nonpos.mpr (div_nonneg hc2_nn (by positivity))
    · have hβ1_pos : 0 < β₁ := lt_of_le_of_ne hβ1_0 (Ne.symm hβ1_zero)
      have hL_eq : L = Real.log (1 / β₁) := by dsimp only [L]; rw [dif_pos hβ1_pos]
      -- Pick r = Nat.ceil (Real.log (C + 1) / L)
      let r : ℕ := Nat.ceil (Real.log (C + 1) / L)
      have hr_pow : β₁ ^ r * (C + 1) ≤ 1 := by
        have hr_ge : Real.log (C + 1) / L ≤ (r : ℝ) := Nat.le_ceil _
        have hlog_le : Real.log (C + 1) ≤ (r : ℝ) * Real.log (1 / β₁) := by
          rw [← hL_eq]
          exact (div_le_iff₀ hL_pos).mp hr_ge
        have h1 : Real.log (β₁ ^ r * (C + 1)) ≤ 0 := by
          rw [Real.log_div one_ne_zero (ne_of_gt hβ1_pos), Real.log_one, zero_sub] at hlog_le
          rw [Real.log_mul (pow_ne_zero r (ne_of_gt hβ1_pos)) (ne_of_gt hC1_pos), Real.log_pow]
          linarith
        have hpos_prod : 0 < β₁ ^ r * (C + 1) := by positivity
        have hexp := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hpos_prod, Real.exp_zero] at hexp
      have hr_le : (r : ℝ) ≤ (4 / L + 1) * y := by
        have hlog_y : Real.log (C + 1) ≤ 4 * y := by
          rw [← hy4, Real.log_pow]
          have h1 := Real.log_le_sub_one_of_pos hy_pos
          push_cast; linarith
        have hdiv_le : Real.log (C + 1) / L ≤ (4 / L) * y := by
          rw [show (4 / L) * y = (4 * y) / L by ring]
          exact div_le_div_of_nonneg_right hlog_y (le_of_lt hL_pos)
        have hceil : (r : ℝ) < Real.log (C + 1) / L + 1 :=
          Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hL_pos))
        nlinarith
      -- Pointwise lower bound T2 ω' ≥ -M₂
      have hT2_low : ∀ ω' : Fin k → Bool, -M₂ ≤ T2 ω' := by
        intro ω'
        dsimp only [T2, M₂]
        have hm_sq := bernoulliAdamM_sq_le_A_mul_V (C := C) hβ1_0 hβ1_1 hβ2_pos hβ2_1 hβ_lt k ω'
        have hv_nn := bernoulliAdamV_nonneg (C := C) hβ2_0 hβ2_1 k ω'
        have hden_pos : 0 < Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) :=
          Real.sqrt_pos.mpr (by nlinarith)
        have hrad_pos : 0 < Real.sqrt ((1 - β₂) * (β₂ - β₁ ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos h1β2 hdiff)
        rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hden_pos hrad_pos]
        by_cases hm_nonpos : Audit.A9083.bernoulliAdamM β₁ C k ω' ≤ 0
        · have hl : β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' *
              Real.sqrt ((1 - β₂) * (β₂ - β₁ ^ 2)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ1_0 hm_nonpos)
              (le_of_lt hrad_pos)
          have hr' : 0 ≤ β₁ * (1 - β₁) *
              Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) := by positivity
          linarith
        · push_neg at hm_nonpos
          have hsq : (β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' *
                Real.sqrt ((1 - β₂) * (β₂ - β₁ ^ 2))) ^ 2 ≤
              (β₁ * (1 - β₁) *
                Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (mul_pos h1β2 hdiff)),
              mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
            have h1 := mul_le_mul_of_nonneg_right hm_sq (le_of_lt (mul_pos h1β2 hdiff))
            have hrew : ((1 - β₁) ^ 2 * β₂ / ((1 - β₂) * (β₂ - β₁ ^ 2))) *
                  Audit.A9083.bernoulliAdamV β₂ C k ω' * ((1 - β₂) * (β₂ - β₁ ^ 2)) =
                (1 - β₁) ^ 2 * (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω') := by
              field_simp [ne_of_gt h1β2, ne_of_gt hdiff]
            rw [hrew] at h1
            have h2 : (Audit.A9083.bernoulliAdamM β₁ C k ω') ^ 2 * ((1 - β₂) * (β₂ - β₁ ^ 2)) ≤
                (1 - β₁) ^ 2 * (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) := by
              nlinarith [sq_nonneg (1 - β₁)]
            have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β₁)
            linarith
          have hsum_pos : 0 < β₁ * Audit.A9083.bernoulliAdamM β₁ C k ω' *
                Real.sqrt ((1 - β₂) * (β₂ - β₁ ^ 2)) +
              β₁ * (1 - β₁) *
                Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) := by positivity
          nlinarith
      -- Split expectation of T2 on Good event E (last r bits all false) vs ¬E
      classical
      let E : Finset (Fin k → Bool) :=
        Finset.univ.filter (fun ω' : Fin k → Bool => ∀ i : Fin k, k - r ≤ i.val → ω' i = false)
      have hT2_onE : ∀ ω' ∈ E, 0 ≤ T2 ω' := by
        intro ω' hω'
        have hfalse := (Finset.mem_filter.mp hω').2
        have hm0 := bernoulliAdamM_nonpos_of_tail_false hβ1_0 hβ1_1 (le_of_lt hC_pos) hr_pow hfalse
        dsimp only [T2]
        have hv_nn := bernoulliAdamV_nonneg (C := C) hβ2_0 hβ2_1 k ω'
        have hden_pos : 0 < Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) :=
          Real.sqrt_pos.mpr (by nlinarith)
        exact div_nonneg (by nlinarith) (le_of_lt hden_pos)
      have hprob_notE : ∑ ω' ∈ Finset.univ \ E, Audit.A9083.bernoulliProb p ω' ≤ (r : ℝ) * p := by
        have htot : ∑ ω' ∈ Finset.univ \ E, Audit.A9083.bernoulliProb p ω' +
            ∑ ω' ∈ E, Audit.A9083.bernoulliProb p ω' = 1 := by
          rw [Finset.sum_sdiff (Finset.subset_univ E), sum_bernoulliProb]
        have hE_ge := prob_all_false_tail p (le_of_lt hp0) hp1 k r
        linarith
      have hET2_ge : -M₂ * ((r : ℝ) * p) ≤
          ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T2 ω' := by
        rw [← Finset.sum_sdiff (Finset.subset_univ E)]
        have hE_nn : 0 ≤ ∑ ω' ∈ E, Audit.A9083.bernoulliProb p ω' * T2 ω' :=
          Finset.sum_nonneg (fun ω' hω' =>
            mul_nonneg (bernoulliProb_nonneg (le_of_lt hp0) hp1 ω') (hT2_onE ω' hω'))
        have hnotE_ge : -M₂ * ∑ ω' ∈ Finset.univ \ E, Audit.A9083.bernoulliProb p ω' ≤
            ∑ ω' ∈ Finset.univ \ E, Audit.A9083.bernoulliProb p ω' * T2 ω' := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum ?_
          intro ω' _
          have h1 := mul_le_mul_of_nonneg_left (hT2_low ω')
            (bernoulliProb_nonneg (le_of_lt hp0) hp1 ω')
          linarith
        have hM2_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
        have hmul := mul_le_mul_of_nonneg_left hprob_notE hM2_nn
        linarith
      have h1p_le1 : 1 - p ≤ 1 := by linarith
      have h1p_nn : 0 ≤ 1 - p := by linarith
      have hM2rp_le : M₂ * ((r : ℝ) * p) ≤ c2 / y ^ 3 := by
        have hM2_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
        have h1 : M₂ * ((r : ℝ) * p) ≤ M₂ * (((4 / L + 1) * y) * p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le (le_of_lt hp0)) hM2_nn
        have heq : M₂ * (((4 / L + 1) * y) * p) = c2 / y ^ 3 := by
          dsimp only [c2, p]
          rw [← hy4]
          field_simp [ne_of_gt hy_pos]
        linarith
      have hstep1 := mul_le_mul_of_nonneg_left hET2_ge h1p_nn
      have hM2rp_nn : 0 ≤ M₂ * ((r : ℝ) * p) := by dsimp only [M₂]; positivity
      nlinarith
  -- Bound 3: E[(1-p) * T3] ≥ c3 / y^2 via Markov's inequality
  have hET3 : c3 / y ^ 2 ≤
      (1 - p) * ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T3 ω' := by
    have hEV : ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' *
        Audit.A9083.bernoulliAdamV β₂ C k ω' ≤ (1 + δ) * C := by
      have h1 := expected_bernoulliAdamV β₂ C p hβ2_0 hβ2_1 (le_of_lt hC_pos) (le_of_lt hp0) hp1 k
      have h2 : p * C ^ 2 + (1 - p) ≤ (1 + δ) * C := by
        have heq : p * C ^ 2 + (1 - p) = (1 + δ) * C - δ := by
          dsimp only [p]
          field_simp [ne_of_gt hC1_pos]
          ring
        linarith
      linarith
    classical
    let G : Finset (Fin k → Bool) :=
      Finset.univ.filter (fun ω' : Fin k → Bool =>
        Audit.A9083.bernoulliAdamV β₂ C k ω' ≤ 2 * (1 + δ) * C)
    have hprob_notG : ∑ ω' ∈ Finset.univ \ G, Audit.A9083.bernoulliProb p ω' ≤ 1 / 2 := by
      have hmarkov : (2 * (1 + δ) * C) *
          ∑ ω' ∈ Finset.univ \ G, Audit.A9083.bernoulliProb p ω' ≤ (1 + δ) * C := by
        rw [Finset.mul_sum]
        have h1 : ∑ ω' ∈ Finset.univ \ G,
            (2 * (1 + δ) * C) * Audit.A9083.bernoulliProb p ω' ≤
          ∑ ω' ∈ Finset.univ \ G,
            Audit.A9083.bernoulliProb p ω' * Audit.A9083.bernoulliAdamV β₂ C k ω' := by
          refine Finset.sum_le_sum ?_
          intro ω' hω'
          have hgt : 2 * (1 + δ) * C < Audit.A9083.bernoulliAdamV β₂ C k ω' := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, G, Finset.mem_filter,
              not_le] at hω'
            exact hω'
          have hpr := bernoulliProb_nonneg (le_of_lt hp0) hp1 ω'
          nlinarith
        have h2 : ∑ ω' ∈ Finset.univ \ G,
            Audit.A9083.bernoulliProb p ω' * Audit.A9083.bernoulliAdamV β₂ C k ω' ≤
          ∑ ω' : Fin k → Bool,
            Audit.A9083.bernoulliProb p ω' * Audit.A9083.bernoulliAdamV β₂ C k ω' := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro ω' _ _
          exact mul_nonneg (bernoulliProb_nonneg (le_of_lt hp0) hp1 ω')
            (bernoulliAdamV_nonneg (C := C) hβ2_0 hβ2_1 k ω')
        linarith
      have hpos : 0 < (1 + δ) * C := by positivity
      nlinarith
    have hprob_G : 1 / 2 ≤ ∑ ω' ∈ G, Audit.A9083.bernoulliProb p ω' := by
      have htot : ∑ ω' ∈ Finset.univ \ G, Audit.A9083.bernoulliProb p ω' +
          ∑ ω' ∈ G, Audit.A9083.bernoulliProb p ω' = 1 := by
        rw [Finset.sum_sdiff (Finset.subset_univ G), sum_bernoulliProb]
      linarith
    have hT3_nn : ∀ ω' : Fin k → Bool, 0 ≤ T3 ω' := by
      intro ω'
      dsimp only [T3]
      exact div_nonneg (le_of_lt h1β1) (Real.sqrt_nonneg _)
    have hT3_onG : ∀ ω' ∈ G, (1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2) ≤ T3 ω' := by
      intro ω' hω'
      have hv_le : Audit.A9083.bernoulliAdamV β₂ C k ω' ≤ 2 * (1 + δ) * C :=
        (Finset.mem_filter.mp hω').2
      have hrad_le : β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂) ≤
          2 * (1 + δ) * (C + 1) := by
        have hv_nn := bernoulliAdamV_nonneg (C := C) hβ2_0 hβ2_1 k ω'
        nlinarith
      have hsqrt_le : Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) ≤
          Real.sqrt (2 * (1 + δ)) * y ^ 2 := by
        have hsq : (Real.sqrt (2 * (1 + δ)) * y ^ 2) ^ 2 = 2 * (1 + δ) * (C + 1) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), show (y ^ 2) ^ 2 = y ^ 4 by ring, hy4]
        calc Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂))
            ≤ Real.sqrt (2 * (1 + δ) * (C + 1)) := Real.sqrt_le_sqrt hrad_le
          _ = Real.sqrt ((Real.sqrt (2 * (1 + δ)) * y ^ 2) ^ 2) := by rw [hsq]
          _ = Real.sqrt (2 * (1 + δ)) * y ^ 2 := Real.sqrt_sq (by positivity)
      have hv_nn := bernoulliAdamV_nonneg (C := C) hβ2_0 hβ2_1 k ω'
      have hden_pos : 0 < Real.sqrt (β₂ * Audit.A9083.bernoulliAdamV β₂ C k ω' + (1 - β₂)) :=
        Real.sqrt_pos.mpr (by nlinarith)
      exact div_le_div_of_nonneg_left (le_of_lt h1β1) hden_pos hsqrt_le
    have hsum_G : (1 / 2 : ℝ) * ((1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2)) ≤
        ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T3 ω' := by
      have hsub : ∑ ω' ∈ G, Audit.A9083.bernoulliProb p ω' * T3 ω' ≤
          ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T3 ω' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
          (fun ω' _ _ => mul_nonneg (bernoulliProb_nonneg (le_of_lt hp0) hp1 ω') (hT3_nn ω'))
      have hG_ge : (∑ ω' ∈ G, Audit.A9083.bernoulliProb p ω') *
          ((1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2)) ≤
          ∑ ω' ∈ G, Audit.A9083.bernoulliProb p ω' * T3 ω' := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun ω' hω' =>
          mul_le_mul_of_nonneg_left (hT3_onG ω' hω')
            (bernoulliProb_nonneg (le_of_lt hp0) hp1 ω'))
      have hbase := mul_le_mul_of_nonneg_right hprob_G
        (show 0 ≤ (1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2) by positivity)
      linarith
    have h1p_ge : (1 / 2 : ℝ) ≤ 1 - p := by linarith
    have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2))) ≤
        (1 - p) * ∑ ω' : Fin k → Bool, Audit.A9083.bernoulliProb p ω' * T3 ω' := by
      have hnn_rhs : 0 ≤ (1 / 2 : ℝ) * ((1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2)) := by positivity
      exact mul_le_mul h1p_ge hsum_G hnn_rhs (by linarith)
    have heq : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((1 - β₁) / (Real.sqrt (2 * (1 + δ)) * y ^ 2))) =
        c3 / y ^ 2 := by
      dsimp only [c3]
      ring
    linarith
  -- Final combination: c3 / y^2 - c1 / y^3 - c2 / y^3 ≥ 0
  have hfinal : 0 ≤ c3 / y ^ 2 - c1 / y ^ 3 - c2 / y ^ 3 := by
    have hrew : c3 / y ^ 2 - c1 / y ^ 3 - c2 / y ^ 3 = (c3 * y - (c1 + c2)) / y ^ 3 := by
      field_simp [ne_of_gt hy_pos]
      ring
    rw [hrew]
    refine div_nonneg ?_ (by positivity)
    have hY_ge : (c1 + c2) / c3 + 1 ≤ Y0 := le_max_right _ _
    have hy_ge' : (c1 + c2) / c3 ≤ y := by linarith
    have hmul : c1 + c2 ≤ y * c3 := (div_le_iff₀ hc3_pos).mp hy_ge'
    linarith
  linarith

end Sub.S10657
