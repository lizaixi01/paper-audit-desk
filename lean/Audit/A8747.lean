import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8747

open scoped BigOperators Matrix

-- Core definitions for Candes-Tao (arXiv:math/0410542v3)

def l1Norm {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  ∑ t : Fin N, |f t|

def l1NormOn {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) : ℝ :=
  ∑ t ∈ S, |f t|

def l2NormSqOn {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) : ℝ :=
  ∑ t ∈ S, (f t) ^ 2

noncomputable def l2NormOn {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) : ℝ :=
  Real.sqrt (l2NormSqOn S f)

noncomputable def l2Norm {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ t : Fin N, (f t) ^ 2)

-- Decreasing rearrangement |f|_{(k+1)}
noncomputable def sortedAbs {N : ℕ} (f : Fin N → ℝ) (k : Fin N) : ℝ :=
  |f ((Tuple.sort (fun t : Fin N => -|f t|)) k)|

-- Weak-l_p ball of radius R (0 < p < 1) or l_1 ball of radius R (p = 1), equation (weak)
def InWeakLp {N : ℕ} (p R : ℝ) (f : Fin N → ℝ) : Prop :=
  (0 < p ∧ p < 1 ∧ ∀ k : Fin N, sortedAbs f k ≤ R * ((k.val + 1 : ℝ) ^ (-(1 / p)))) ∨
  (p = 1 ∧ l1Norm f ≤ R)

-- Problem (P_1): l_1 minimizer matching measurements F *ᵥ f
def IsL1Minimizer {N K : ℕ} (F : Matrix (Fin K) (Fin N) ℝ) (f fsharp : Fin N → ℝ) : Prop :=
  F *ᵥ fsharp = F *ᵥ f ∧ ∀ g : Fin N → ℝ, F *ᵥ g = F *ᵥ f → l1Norm fsharp ≤ l1Norm g

-- Uniform Uncertainty Principle (UUP), equations (eq:TK)-(uup-2)
def HoldsUUP {N K : ℕ} (F : Matrix (Fin K) (Fin N) ℝ) (α lam : ℝ) : Prop :=
  ∀ (T : Finset (Fin N)) (u : Fin N → ℝ),
    (T.card : ℝ) ≤ α * (K : ℝ) / lam →
    (∀ t, t ∉ T → u t = 0) →
    (1 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) * (l2Norm u) ^ 2 ≤ (l2Norm (F *ᵥ u)) ^ 2 ∧
    (l2Norm (F *ᵥ u)) ^ 2 ≤ (3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) * (l2Norm u) ^ 2

-- Exact Reconstruction Principle (ERP), Definition def:ERP
def HoldsERP {N K : ℕ} (F : Matrix (Fin K) (Fin N) ℝ) (T : Finset (Fin N)) (σ : Fin N → ℝ) : Prop :=
  (∀ t ∈ T, |σ t| = 1) →
  ∃ V : Fin K → ℝ,
    (∀ t ∈ T, (Fᵀ *ᵥ V) t = σ t) ∧
    (∀ t, t ∉ T → |(Fᵀ *ᵥ V) t| ≤ 1 / 2)

-- Basic norm helpers
private theorem l1Norm_nonneg {N : ℕ} (f : Fin N → ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem l1NormOn_nonneg {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) : 0 ≤ l1NormOn S f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem l2NormSqOn_nonneg {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) : 0 ≤ l2NormSqOn S f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem l2NormOn_nonneg {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) : 0 ≤ l2NormOn S f :=
  Real.sqrt_nonneg _

private theorem l2NormOn_sq {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) :
    (l2NormOn S f) ^ 2 = l2NormSqOn S f :=
  Real.sq_sqrt (l2NormSqOn_nonneg S f)

private theorem l2Norm_nonneg {N : ℕ} (f : Fin N → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

private theorem l2Norm_sq {N : ℕ} (f : Fin N → ℝ) : (l2Norm f) ^ 2 = ∑ t : Fin N, (f t) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem l2Norm_sq_eq_dot {N : ℕ} (f : Fin N → ℝ) : (l2Norm f) ^ 2 = f ⬝ᵥ f := by
  rw [l2Norm_sq]; simp only [dotProduct, sq]

private theorem l2Norm_eq_zero {N : ℕ} {f : Fin N → ℝ} : l2Norm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hsq : ∑ t : Fin N, (f t) ^ 2 = 0 := by rw [← l2Norm_sq, h]; norm_num
    ext t
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hsq t (Finset.mem_univ t)
    exact sq_eq_zero_iff.mp ht
  · rintro rfl; simp [l2Norm]

private theorem l2Norm_le_l1Norm {N : ℕ} (f : Fin N → ℝ) : l2Norm f ≤ l1Norm f := by
  have hsq : (l2Norm f) ^ 2 ≤ (l1Norm f) ^ 2 := by
    rw [l2Norm_sq]
    unfold l1Norm
    have h1 : ∑ t : Fin N, (f t) ^ 2 = ∑ t : Fin N, |f t| * |f t| := by
      apply Finset.sum_congr rfl; intro t _; rw [← sq, sq_abs]
    rw [h1, sq, Finset.sum_mul]
    apply Finset.sum_le_sum; intro t _
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg (f t))
    exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ t)
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (l2Norm_nonneg f), Real.sqrt_sq (l1Norm_nonneg f)] at h2

private theorem l1Norm_add_le {N : ℕ} (f g : Fin N → ℝ) : l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  unfold l1Norm; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => abs_add_le (f t) (g t)

private theorem l1Norm_sub_le {N : ℕ} (f g : Fin N → ℝ) : l1Norm (f - g) ≤ l1Norm f + l1Norm g := by
  unfold l1Norm; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => abs_sub (f t) (g t)

private theorem l1NormOn_sub_le {N : ℕ} (S : Finset (Fin N)) (f g : Fin N → ℝ) :
    l1NormOn S (f - g) ≤ l1NormOn S f + l1NormOn S g := by
  unfold l1NormOn; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => abs_sub (f t) (g t)

private theorem dotProduct_transpose_mulVec {N K : ℕ} (F : Matrix (Fin K) (Fin N) ℝ)
    (u : Fin N → ℝ) (V : Fin K → ℝ) :
    u ⬝ᵥ (Fᵀ *ᵥ V) = (F *ᵥ u) ⬝ᵥ V := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro t _; ring

private theorem cauchy_schwarz_on {N : ℕ} (S : Finset (Fin N)) (u v : Fin N → ℝ) :
    |∑ t ∈ S, u t * v t| ≤ l2NormOn S u * l2NormOn S v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
  have h1 : (∑ t ∈ S, u t * v t) ^ 2 ≤ (l2NormOn S u * l2NormOn S v) ^ 2 := by
    rw [mul_pow, l2NormOn_sq, l2NormOn_sq]; exact hcs
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (l2NormOn_nonneg S u) (l2NormOn_nonneg S v))] at h2

private theorem card_filter_lt_fin (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
  have himg : (Finset.univ.filter (fun i : Fin N => i.val < m)).image Fin.val = Finset.range m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx hm⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private theorem sortedAbs_antitone {N : ℕ} (f : Fin N → ℝ) {i j : Fin N} (hij : i ≤ j) :
    sortedAbs f j ≤ sortedAbs f i := by
  have h := Tuple.monotone_sort (fun t : Fin N => -|f t|) hij
  simp only [Function.comp_apply, neg_le_neg_iff] at h
  exact h

-- Lemma 2.1 (teo:l1-stability): l_1 stability under ERP
def claim_2 : Prop :=
  ∀ (N K : ℕ) (F : Matrix (Fin K) (Fin N) ℝ) (T : Finset (Fin N)) (f₀ h fsharp : Fin N → ℝ),
    (∀ t, t ∉ T → f₀ t = 0) →
    IsL1Minimizer F (f₀ + h) fsharp →
    (∀ σ : Fin N → ℝ, HoldsERP F T σ) →
    l1NormOn Tᶜ fsharp ≤ 4 * l1Norm h

theorem prove_claim_2 : claim_2 := by
  intro N K F T f₀ h fsharp hf₀_supp ⟨hmeas, hmin⟩ hERP
  have hl1_triv : l1Norm fsharp ≤ l1Norm f₀ + l1Norm h :=
    le_trans (hmin (f₀ + h) rfl) (l1Norm_add_le f₀ h)
  let σ : Fin N → ℝ := fun t => if 0 ≤ f₀ t then 1 else -1
  have hσ : ∀ t ∈ T, |σ t| = 1 := fun t _ => by dsimp only [σ]; split_ifs <;> norm_num
  obtain ⟨V, hPT, hPTc⟩ := hERP σ hσ
  set P : Fin N → ℝ := Fᵀ *ᵥ V
  have hid : fsharp ⬝ᵥ P = (f₀ + h) ⬝ᵥ P := by
    dsimp only [P]
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, hmeas]
  have hP_le1 : ∀ t : Fin N, |P t| ≤ 1 := by
    intro t
    by_cases ht : t ∈ T
    · rw [hPT t ht, hσ t ht]
    · linarith [hPTc t ht]
  have hlow : l1Norm f₀ - l1Norm h ≤ fsharp ⬝ᵥ P := by
    rw [hid, add_dotProduct]
    have hf₀_dot : f₀ ⬝ᵥ P = l1Norm f₀ := by
      unfold dotProduct l1Norm
      apply Finset.sum_congr rfl; intro t _
      by_cases ht : t ∈ T
      · rw [hPT t ht]; dsimp only [σ]; split_ifs with hnn
        · rw [mul_one, abs_of_nonneg hnn]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hnn)]
      · rw [hf₀_supp t ht, zero_mul, abs_zero]
    have hh_dot : -(l1Norm h) ≤ h ⬝ᵥ P := by
      have habs : |h ⬝ᵥ P| ≤ l1Norm h := by
        unfold dotProduct l1Norm
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg (h t)) (hP_le1 t)
      linarith [(abs_le.mp habs).1]
    linarith
  have hupp : fsharp ⬝ᵥ P ≤ l1Norm fsharp - (1 / 2 : ℝ) * l1NormOn Tᶜ fsharp := by
    have hsplit : fsharp ⬝ᵥ P = (∑ t ∈ T, fsharp t * P t) + (∑ t ∈ Tᶜ, fsharp t * P t) := by
      unfold dotProduct; rw [← Finset.sum_add_sum_compl T]
    have h1 : ∑ t ∈ T, fsharp t * P t ≤ ∑ t ∈ T, |fsharp t| := by
      apply Finset.sum_le_sum; intro t ht
      calc fsharp t * P t ≤ |fsharp t * P t| := le_abs_self _
        _ = |fsharp t| * |P t| := abs_mul _ _
        _ = |fsharp t| := by rw [hPT t ht, hσ t ht, mul_one]
    have h2 : ∑ t ∈ Tᶜ, fsharp t * P t ≤ (1 / 2 : ℝ) * l1NormOn Tᶜ fsharp := by
      unfold l1NormOn
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t ht
      have hnt : t ∉ T := Finset.mem_compl.mp ht
      calc fsharp t * P t ≤ |fsharp t * P t| := le_abs_self _
        _ = |fsharp t| * |P t| := abs_mul _ _
        _ ≤ |fsharp t| * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (hPTc t hnt) (abs_nonneg _)
        _ = (1 / 2 : ℝ) * |fsharp t| := mul_comm _ _
    have hl1_split : l1Norm fsharp = (∑ t ∈ T, |fsharp t|) + l1NormOn Tᶜ fsharp := by
      unfold l1Norm l1NormOn; rw [← Finset.sum_add_sum_compl T]
    linarith
  linarith

-- Elementary power-sum tail bound for weak-l_p (0 < p < 1)
private theorem rpow_tail_sum_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S N : ℕ) (hS : 1 ≤ S) :
    ∑ k ∈ Finset.Ico S N, ((k + 1 : ℝ) ^ (-(1 / p))) ≤ (p / (1 - p)) * ((S : ℝ) ^ (1 - 1 / p)) := by
  have hq : 0 < 1 / p - 1 := by
    have : 1 < 1 / p := (one_lt_div hp0).mpr hp1
    linarith
  have hexp_eq : 1 - 1 / p = -(1 / p - 1) := by ring
  -- Telescoping bound via convexity of x ↦ x^(1 - 1/p):
  -- For m >= 1, (m+1)^(-1/p) <= (p/(1-p)) * (m^(1-1/p) - (m+1)^(1-1/p))
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℝ) ^ (-(1 / p))) ≤
      (p / (1 - p)) * (((m : ℝ) ^ (1 - 1 / p)) - ((m + 1 : ℝ) ^ (1 - 1 / p))) := by
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
    -- Equivalently: (1/p - 1) * (m+1)^(-1/p) <= m^(1 - 1/p) - (m+1)^(1 - 1/p)
    -- Multiply by (m+1)^(1/p): (1/p - 1) <= (m+1) * ((m/(m+1))^(1-1/p) - 1) = (m+1) * (((m+1)/m)^(1/p - 1) - 1)
    -- By Bernoulli / MVT on t ↦ t^(1 - 1/p) on [m, m+1]:
    -- f'(x) = (1 - 1/p) * x^(-1/p), and since -1/p < 0, x^(-1/p) >= (m+1)^(-1/p) on [m, m+1],
    -- so f(m) - f(m+1) = -f'(c) = (1/p - 1) * c^(-1/p) >= (1/p - 1) * (m+1)^(-1/p)!
    let f : ℝ → ℝ := fun x => x ^ (1 - 1 / p)
    have hcont : ContinuousOn f (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hmpos hx.1
      exact (Real.continuousAt_rpow_const x (1 - 1 / p) (Or.inl hxpos.ne')).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ),
        HasDerivAt f ((1 - 1 / p) * x ^ (1 - 1 / p - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_trans hmpos hx.1
      exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f _ (by linarith : (m : ℝ) < m + 1) hcont hdiff
    have hc_pos : 0 < c := lt_trans hmpos hc.1
    have hsub1 : (m + 1 : ℝ) - (m : ℝ) = 1 := by ring
    rw [hsub1, div_one] at hmv
    have hpow_le : (m + 1 : ℝ) ^ (-(1 / p)) ≤ c ^ (-(1 / p)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by have := div_pos one_pos hp0; linarith)
    have hexp2 : 1 - 1 / p - 1 = -(1 / p) := by ring
    rw [hexp2] at hmv
    have hdiff_eq : f (m : ℝ) - f (m + 1 : ℝ) = (1 / p - 1) * c ^ (-(1 / p)) := by linarith
    have hlow : (1 / p - 1) * ((m + 1 : ℝ) ^ (-(1 / p))) ≤ f (m : ℝ) - f (m + 1 : ℝ) := by
      rw [hdiff_eq]; exact mul_le_mul_of_nonneg_left hpow_le hq.le
    have hinv : (p / (1 - p)) * (1 / p - 1) = 1 := by
      have hpne : p ≠ 0 := ne_of_gt hp0
      have h1pne : 1 - p ≠ 0 := by linarith
      field_simp [hpne, h1pne]
    have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg hp0.le (by linarith : 0 ≤ 1 - p))
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hmul
  by_cases hSN : S ≤ N
  · calc ∑ k ∈ Finset.Ico S N, ((k + 1 : ℝ) ^ (-(1 / p)))
        ≤ ∑ k ∈ Finset.Ico S N, (p / (1 - p)) * (((k : ℝ) ^ (1 - 1 / p)) - ((k + 1 : ℝ) ^ (1 - 1 / p))) :=
          Finset.sum_le_sum fun k hk => hstep k (le_trans hS (Finset.mem_Ico.mp hk).1)
      _ = (p / (1 - p)) * ∑ k ∈ Finset.Ico S N, (((k : ℝ) ^ (1 - 1 / p)) - (((k + 1 : ℕ) : ℝ) ^ (1 - 1 / p))) := by
          rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro k _; push_cast; rfl
      _ = (p / (1 - p)) * (((S : ℝ) ^ (1 - 1 / p)) - ((N : ℝ) ^ (1 - 1 / p))) := by
          congr 1
          have htele : ∀ d : ℕ, ∑ k ∈ Finset.Ico S (S + d),
              (((k : ℝ) ^ (1 - 1 / p)) - (((k + 1 : ℕ) : ℝ) ^ (1 - 1 / p))) =
              ((S : ℝ) ^ (1 - 1 / p)) - (((S + d : ℕ) : ℝ) ^ (1 - 1 / p)) := by
            intro d
            induction d with
            | zero => simp
            | succ d ih =>
              rw [show S + (d + 1) = (S + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
              ring
          have hN : S + (N - S) = N := by omega
          simpa [hN] using htele (N - S)
      _ ≤ (p / (1 - p)) * ((S : ℝ) ^ (1 - 1 / p)) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hp0.le (by linarith))
          have : 0 ≤ (N : ℝ) ^ (1 - 1 / p) := Real.rpow_nonneg (Nat.cast_nonneg N) _
          linarith
  · have hemp : Finset.Ico S N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (div_nonneg hp0.le (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg S) _)

private theorem weakLp_full_l1_le {N : ℕ} (p R : ℝ) (hR : 0 ≤ R) (f : Fin N → ℝ)
    (hf : InWeakLp p R f) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    l1Norm f ≤ (if p < 1 then 1 + p / (1 - p) else 1) * R := by
  rcases hf with ⟨_, hplt, hwk⟩ | ⟨rfl, hl1⟩
  · rw [if_pos hplt]
    let e := Tuple.sort (fun t : Fin N => -|f t|)
    have hl1_eq : l1Norm f = ∑ k : Fin N, sortedAbs f k := by
      unfold l1Norm sortedAbs
      exact (Equiv.sum_comp e (fun t => |f t|)).symm
    rw [hl1_eq]
    by_cases hN0 : N = 0
    · subst hN0; simp; exact mul_nonneg (by have := div_nonneg hp0.le (by linarith : 0 ≤ 1 - p); linarith) hR
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hsum_le : ∑ k : Fin N, sortedAbs f k ≤ ∑ k ∈ Finset.range N, R * ((k + 1 : ℝ) ^ (-(1 / p))) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => R * ((k + 1 : ℝ) ^ (-(1 / p))))]
        exact Finset.sum_le_sum fun k _ => hwk k
      have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 N), ← Finset.mul_sum] at hsum_le
      have h0 : ((0 : ℕ) + 1 : ℝ) ^ (-(1 / p)) = 1 := by simp
      rw [h0, mul_one] at hsum_le
      have htail := rpow_tail_sum_le p hp0 hplt 1 N le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail
      have h2 := mul_le_mul_of_nonneg_left htail hR
      linarith
  · simp [hl1]

private theorem weakLp_tail_l1_le {N : ℕ} (p R : ℝ) (hR : 0 ≤ R) (f : Fin N → ℝ)
    (T : Finset (Fin N)) (hTpos : 0 < T.card)
    (hf : InWeakLp p R f)
    (hTtop : ∀ t ∈ T, ∀ u, u ∉ T → |f u| ≤ |f t|) :
    l1NormOn Tᶜ f ≤ (if p < 1 then p / (1 - p) else 1) * R * ((T.card : ℝ) ^ (1 - 1 / p)) := by
  rcases hf with ⟨hp0, hplt, hwk⟩ | ⟨rfl, hl1⟩
  · rw [if_pos hplt]
    -- The |Tᶜ| entries in Tᶜ are at most the |Tᶜ| smallest entries of sortedAbs f, i.e., indices Ico T.card N!
    let e := Tuple.sort (fun t : Fin N => -|f t|)
    -- Compare l1NormOn Tᶜ f with ∑ k ∈ Ico T.card N, sortedAbs f k
    -- Since |f t| ≥ |f u| for all t ∈ T, u ∉ T, we have l1NormOn T f ≥ ∑_{k < T.card} sortedAbs f k,
    -- wait: even simpler, l1NormOn T f is a sum of T.card elements each ≥ every element of Tᶜ!
    -- Therefore, the sum of the T.card largest elements of |f| equals l1NormOn T f!
    have htop_eq : l1NormOn T f = ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < T.card), sortedAbs f k := by
      let S₁ : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.val < T.card)
      let T' : Finset (Fin N) := S₁.map e.toEmbedding
      have hT'_card : T'.card = T.card := by
        dsimp only [T', S₁]
        rw [Finset.card_map]
        have hTle : T.card ≤ N := by simpa using Finset.card_le_univ T
        exact card_filter_lt_fin N T.card hTle
      have hT_eq_T' : l1NormOn T f = l1NormOn T' f := by
        -- Both T and T' have same card; elements in T \ T' are ≤ elements in T' \ T (since T' is top)
        -- AND elements in T' \ T are ≤ elements in T \ T' (since T is top)!
        have hcard_diff : (T \ T').card = (T' \ T).card := by
          have h1 := Finset.card_sdiff_add_card_inter T T'
          have h2 := Finset.card_sdiff_add_card_inter T' T
          rw [Finset.inter_comm] at h2
          omega
        have hT'_top : ∀ t ∈ T', ∀ u, u ∉ T' → |f u| ≤ |f t| := by
          intro t ht u hu
          simp only [T', S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply] at ht hu
          obtain ⟨kt, hkt, rfl⟩ := ht
          have hku : T.card ≤ (e.symm u).val := by
            by_contra hlt
            push_neg at hlt
            exact hu ⟨e.symm u, hlt, e.apply_symm_apply u⟩
          have hle := sortedAbs_antitone f (show kt ≤ e.symm u by change kt.val ≤ (e.symm u).val; omega)
          simpa [sortedAbs, e] using hle
        have hle1 : l1NormOn (T \ T') f ≤ l1NormOn (T' \ T) f := by
          by_cases hemp : (T \ T').Nonempty
          · obtain ⟨a, ha⟩ := hemp
            have hT'ne : (T' \ T).Nonempty := by
              rw [← Finset.card_pos, ← hcard_diff, Finset.card_pos]; exact ⟨a, ha⟩
            obtain ⟨b, hb⟩ := hT'ne
            have h1 : ∀ x ∈ T \ T', |f x| ≤ |f b| := fun x hx =>
              hT'_top b (Finset.mem_sdiff.mp hb).1 x (Finset.mem_sdiff.mp hx).2
            have h2 : ∀ y ∈ T' \ T, |f b| ≤ |f y| := fun y hy =>
              le_trans (hTtop a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).2)
                (hT'_top y (Finset.mem_sdiff.mp hy).1 a (Finset.mem_sdiff.mp ha).2)
            calc l1NormOn (T \ T') f ≤ ∑ _x ∈ T \ T', |f b| := Finset.sum_le_sum h1
              _ = ((T \ T').card : ℝ) * |f b| := by simp
              _ = ((T' \ T).card : ℝ) * |f b| := by rw [hcard_diff]
              _ = ∑ _y ∈ T' \ T, |f b| := by simp
              _ ≤ l1NormOn (T' \ T) f := Finset.sum_le_sum h2
          · rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hemp2 : T' \ T = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_diff, hemp, Finset.card_empty])
            simp [l1NormOn, hemp, hemp2]
        have hle2 : l1NormOn (T' \ T) f ≤ l1NormOn (T \ T') f := by
          by_cases hemp : (T' \ T).Nonempty
          · obtain ⟨b, hb⟩ := hemp
            have hTne : (T \ T').Nonempty := by
              rw [← Finset.card_pos, hcard_diff, Finset.card_pos]; exact ⟨b, hb⟩
            obtain ⟨a, ha⟩ := hTne
            have h1 : ∀ y ∈ T' \ T, |f y| ≤ |f a| := fun y hy =>
              hTtop a (Finset.mem_sdiff.mp ha).1 y (Finset.mem_sdiff.mp hy).2
            have h2 : ∀ x ∈ T \ T', |f a| ≤ |f x| := fun x hx =>
              le_trans (hT'_top b (Finset.mem_sdiff.mp hb).1 a (Finset.mem_sdiff.mp ha).2)
                (hTtop x (Finset.mem_sdiff.mp hx).1 b (Finset.mem_sdiff.mp hb).2)
            calc l1NormOn (T' \ T) f ≤ ∑ _y ∈ T' \ T, |f a| := Finset.sum_le_sum h1
              _ = ((T' \ T).card : ℝ) * |f a| := by simp
              _ = ((T \ T').card : ℝ) * |f a| := by rw [hcard_diff]
              _ = ∑ _x ∈ T \ T', |f a| := by simp
              _ ≤ l1NormOn (T \ T') f := Finset.sum_le_sum h2
          · rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hemp2 : T \ T' = ∅ := Finset.card_eq_zero.mp (by rw [hcard_diff, hemp, Finset.card_empty])
            simp [l1NormOn, hemp, hemp2]
        have hs1 : l1NormOn T f = l1NormOn (T \ T') f + l1NormOn (T ∩ T') f := by
          unfold l1NormOn
          have hdisj : Disjoint (T \ T') (T ∩ T') := Finset.disjoint_sdiff_inter T T'
          have hunion : (T \ T') ∪ (T ∩ T') = T := Finset.sdiff_union_inter T T'
          rw [← Finset.sum_union hdisj, hunion]
        have hs2 : l1NormOn T' f = l1NormOn (T' \ T) f + l1NormOn (T ∩ T') f := by
          unfold l1NormOn
          have hdisj : Disjoint (T' \ T) (T' ∩ T) := Finset.disjoint_sdiff_inter T' T
          have hunion : (T' \ T) ∪ (T' ∩ T) = T' := Finset.sdiff_union_inter T' T
          rw [Finset.inter_comm T T', ← Finset.sum_union hdisj, hunion]
        linarith
      rw [hT_eq_T']
      unfold l1NormOn sortedAbs
      dsimp only [T', S₁, e]
      rw [Finset.sum_map]
      simp only [Equiv.toEmbedding_apply]
    have hcompl_eq : l1NormOn Tᶜ f = ∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.val < T.card), sortedAbs f k := by
      have htot1 : l1Norm f = l1NormOn T f + l1NormOn Tᶜ f := by
        unfold l1Norm l1NormOn; rw [← Finset.sum_add_sum_compl T]
      have htot2 : l1Norm f = ∑ k : Fin N, sortedAbs f k := by
        unfold l1Norm sortedAbs; exact (Equiv.sum_comp e (fun t => |f t|)).symm
      have hsplit2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k.val < T.card) (sortedAbs f)
      linarith
    rw [hcompl_eq]
    have hsum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.val < T.card), sortedAbs f k ≤
        ∑ k ∈ Finset.Ico T.card N, R * ((k + 1 : ℝ) ^ (-(1 / p))) := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.val < T.card)) => hwk k
      refine le_trans h1 ?_
      have heq : ∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.val < T.card), R * ((k.val + 1 : ℝ) ^ (-(1 / p))) =
          ∑ k ∈ Finset.Ico T.card N, R * ((k + 1 : ℝ) ^ (-(1 / p))) := by
        refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter] at hk; rw [Finset.mem_Ico]; exact ⟨by omega, k.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_Ico] at hy
          refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only; omega
        · intro k _; rfl
      rw [heq]
    rw [← Finset.mul_sum] at hsum_le
    have htail := rpow_tail_sum_le p hp0 hplt T.card N hTpos
    have hmul := mul_le_mul_of_nonneg_left htail hR
    linarith
  · simp only [lt_self_iff_false, ↓reduceIte, one_mul, div_one, sub_self, Real.rpow_zero, mul_one]
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun t => abs_nonneg (f t)) hl1

-- Corollary 2.2 (teo:linfty-stability): Entrywise bound on sorted magnitudes of fsharp
def claim_3 : Prop :=
  ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ) (F : Matrix (Fin K) (Fin N) ℝ) (T : Finset (Fin N)) (R : ℝ) (f fsharp : Fin N → ℝ),
        0 < T.card → 0 ≤ R → InWeakLp p R f →
        (∀ t ∈ T, ∀ u, u ∉ T → |f u| ≤ |f t|) →
        IsL1Minimizer F f fsharp →
        (∀ σ : Fin N → ℝ, HoldsERP F T σ) →
        ∀ k : Fin N, 2 * T.card < k.val + 1 →
          sortedAbs fsharp k ≤ C * R * ((T.card : ℝ) ^ (-(1 / p)))

theorem prove_claim_3 : claim_3 := by
  intro p hp0 hp1
  let Cp : ℝ := if p < 1 then p / (1 - p) else 1
  have hCp_pos : 0 < Cp := by
    dsimp only [Cp]; split_ifs with hlt
    · exact div_pos hp0 (by linarith)
    · norm_num
  refine ⟨4 * Cp, by positivity, ?_⟩
  intro N K F T R f fsharp hTpos hR hf hTtop hmin hERP k hk
  -- Apply Lemma 2.1 with f₀ = f · 1_T and h = f · 1_{Tᶜ}
  let f₀ : Fin N → ℝ := fun t => if t ∈ T then f t else 0
  let h : Fin N → ℝ := fun t => if t ∈ T then 0 else f t
  have hsplit : f₀ + h = f := by ext t; simp only [Pi.add_apply, f₀, h]; split_ifs <;> ring
  have hmin' : IsL1Minimizer F (f₀ + h) fsharp := by rwa [hsplit]
  have hl1_stab := prove_claim_2 N K F T f₀ h fsharp (fun t ht => by simp [f₀, ht]) hmin' hERP
  have hl1_h : l1Norm h = l1NormOn Tᶜ f := by
    unfold l1Norm l1NormOn
    rw [← Finset.sum_add_sum_compl T]
    have hz : ∑ t ∈ T, |h t| = 0 := Finset.sum_eq_zero fun t ht => by simp [h, ht]
    rw [hz, zero_add]
    apply Finset.sum_congr rfl; intro t ht
    simp [h, Finset.mem_compl.mp ht]
  have htail := weakLp_tail_l1_le p R hR f T hTpos hf hTtop
  rw [hl1_h] at hl1_stab
  have hbound : l1NormOn Tᶜ fsharp ≤ 4 * Cp * R * ((T.card : ℝ) ^ (1 - 1 / p)) := by
    have : l1NormOn Tᶜ f ≤ Cp * R * ((T.card : ℝ) ^ (1 - 1 / p)) := htail
    linarith
  -- Let E_m = top (k.val + 1) entries of |fsharp|; |E_m ∩ Tᶜ| >= k.val + 1 - T.card >= T.card
  let e := Tuple.sort (fun t : Fin N => -|fsharp t|)
  let Em : Finset (Fin N) := (Finset.univ.filter (fun i : Fin N => i.val ≤ k.val)).map e.toEmbedding
  have hEm_card : Em.card = k.val + 1 := by
    dsimp only [Em]; rw [Finset.card_map]
    have hfilt : Finset.univ.filter (fun i : Fin N => i.val ≤ k.val) =
        Finset.univ.filter (fun i : Fin N => i.val < k.val + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    exact card_filter_lt_fin N (k.val + 1) k.isLt
  have hcard_inter : T.card ≤ (Em ∩ Tᶜ).card := by
    have h1 := Finset.card_sdiff_add_card_inter Em T
    have h2 : Em \ T = Em ∩ Tᶜ := by ext x; simp
    have h3 : (Em ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    rw [h2, hEm_card] at h1; omega
  have hlow : (T.card : ℝ) * sortedAbs fsharp k ≤ l1NormOn Tᶜ fsharp := by
    calc (T.card : ℝ) * sortedAbs fsharp k
        ≤ ((Em ∩ Tᶜ).card : ℝ) * sortedAbs fsharp k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inter) (abs_nonneg _)
      _ = ∑ _t ∈ Em ∩ Tᶜ, sortedAbs fsharp k := by simp
      _ ≤ ∑ t ∈ Em ∩ Tᶜ, |fsharp t| := by
          apply Finset.sum_le_sum; intro t ht
          have htEm : t ∈ Em := (Finset.mem_inter.mp ht).1
          simp only [Em, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply] at htEm
          obtain ⟨i, hi, rfl⟩ := htEm
          exact sortedAbs_antitone fsharp (show i ≤ k from hi)
      _ ≤ l1NormOn Tᶜ fsharp :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
  have hTposR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTpos
  have hpow : (T.card : ℝ) * ((T.card : ℝ) ^ (-(1 / p))) = (T.card : ℝ) ^ (1 - 1 / p) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (T.card : ℝ)]
    rw [← Real.rpow_add hTposR, ← sub_eq_add_neg]
  have hmul : (T.card : ℝ) * sortedAbs fsharp k ≤ (T.card : ℝ) * (4 * Cp * R * ((T.card : ℝ) ^ (-(1 / p)))) := by
    calc (T.card : ℝ) * sortedAbs fsharp k
        ≤ 4 * Cp * R * ((T.card : ℝ) ^ (1 - 1 / p)) := le_trans hlow hbound
      _ = 4 * Cp * R * ((T.card : ℝ) * ((T.card : ℝ) ^ (-(1 / p)))) := by rw [hpow]
      _ = (T.card : ℝ) * (4 * Cp * R * ((T.card : ℝ) ^ (-(1 / p)))) := by ring
  exact le_of_mul_le_mul_left hmul hTposR

-- Matrix helper for Corollary 3.1: symmetric positive definite invertibility & norm bound
private theorem sym_pos_def_inv_bound {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (c : ℝ) (hc : 0 < c)
    (hGsym : Gᵀ = G) (hGlow : ∀ x : Fin M → ℝ, c * (l2Norm x) ^ 2 ≤ x ⬝ᵥ (G *ᵥ x)) :
    IsUnit G.det ∧ ∀ y : Fin M → ℝ, l2Norm (G⁻¹ *ᵥ y) ≤ c⁻¹ * l2Norm y := by
  have hu : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨x, hxne, hxeq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h1 := hGlow x
    rw [hxeq, dotProduct_zero] at h1
    have h2 : l2Norm x = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    exact hxne (l2Norm_eq_zero.mp h2)
  refine ⟨hu, fun y => ?_⟩
  let x : Fin M → ℝ := G⁻¹ *ᵥ y
  have hGx : G *ᵥ x = y := by
    dsimp only [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hu, Matrix.one_mulVec]
  have h1 := hGlow x
  rw [hGx] at h1
  have hcs : x ⬝ᵥ y ≤ l2Norm x * l2Norm y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) x y
    have hsq : (x ⬝ᵥ y) ^ 2 ≤ (l2Norm x * l2Norm y) ^ 2 := by
      rw [mul_pow, l2Norm_sq, l2Norm_sq]; simpa [dotProduct] using h
    have h2 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y))] at h2
    exact le_trans (le_abs_self _) h2
  have hle : c * (l2Norm x) ^ 2 ≤ l2Norm x * l2Norm y := le_trans h1 hcs
  by_cases hx0 : l2Norm x = 0
  · rw [hx0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (l2Norm_nonneg y)
  · have hxpos : 0 < l2Norm x := lt_of_le_of_ne (l2Norm_nonneg x) (Ne.symm hx0)
    have hcx : c * l2Norm x ≤ l2Norm y := by nlinarith
    have := mul_le_mul_of_nonneg_left hcx (inv_pos.mpr hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul] at this

-- Corollary 3.1 (choose): Extension theorem under UUP
def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N K : ℕ) (F : Matrix (Fin K) (Fin N) ℝ) (α lam : ℝ) (T : Finset (Fin N)) (f : Fin N → ℝ),
      0 < N → 0 < K → 0 < α → 0 < lam →
      HoldsUUP F α lam →
      (T.card : ℝ) ≤ α * (K : ℝ) / lam →
      ∃ V : Fin K → ℝ,
        (∀ t ∈ T, (Fᵀ *ᵥ V) t = f t) ∧
        ∀ E : Finset (Fin N),
          l2NormOn E (Fᵀ *ᵥ V) ≤
            C * Real.sqrt (1 + (E.card : ℝ) / (α * (K : ℝ) / lam)) * l2NormOn T f

private theorem ext_single_block {N K : ℕ} (F : Matrix (Fin K) (Fin N) ℝ) (α lam : ℝ)
    (T : Finset (Fin N)) (f : Fin N → ℝ)
    (hN : 0 < N) (hK : 0 < K) (hUUP : HoldsUUP F α lam) (hT : (T.card : ℝ) ≤ α * (K : ℝ) / lam) :
    ∃ V : Fin K → ℝ,
      (∀ t ∈ T, (Fᵀ *ᵥ V) t = f t) ∧
      (∀ E : Finset (Fin N), (E.card : ℝ) ≤ α * (K : ℝ) / lam →
        l2NormOn E (Fᵀ *ᵥ V) ≤ 3 * l2NormOn T f) := by
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let FT : Matrix (Fin K) (Fin T.card) ℝ := fun k i => F k (eT i).1
  let G : Matrix (Fin T.card) (Fin T.card) ℝ := FTᵀ * FT
  let fT : Fin T.card → ℝ := fun i => f (eT i).1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcpos : 0 < (1 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) := by positivity
  -- Lift any vector x : Fin T.card → ℝ to Fin N → ℝ supported on T
  let liftT : (Fin T.card → ℝ) → (Fin N → ℝ) := fun x t =>
    if ht : t ∈ T then x (eT.symm ⟨t, ht⟩) else 0
  have hlift_supp : ∀ x t, t ∉ T → liftT x t = 0 := fun x t ht => by simp [liftT, ht]
  have hlift_l2 : ∀ x, (l2Norm (liftT x)) ^ 2 = (l2Norm x) ^ 2 := by
    intro x; rw [l2Norm_sq, l2Norm_sq]
    rw [← Finset.sum_add_sum_compl T]
    have hz : ∑ t ∈ Tᶜ, (liftT x t) ^ 2 = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [liftT, Finset.mem_compl.mp ht]
    rw [hz, add_zero]
    rw [← Finset.sum_coe_sort T (fun t => (liftT x t) ^ 2), ← Equiv.sum_comp eT]
    apply Finset.sum_congr rfl; intro i _
    simp [liftT, (eT i).2]
  have hlift_F : ∀ x, F *ᵥ liftT x = FT *ᵥ x := by
    intro x; ext k
    simp only [Matrix.mulVec, dotProduct, FT]
    rw [← Finset.sum_add_sum_compl T]
    have hz : ∑ t ∈ Tᶜ, F k t * liftT x t = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [liftT, Finset.mem_compl.mp ht]
    rw [hz, add_zero, ← Finset.sum_coe_sort T (fun t => F k t * liftT x t), ← Equiv.sum_comp eT]
    apply Finset.sum_congr rfl; intro i _
    simp [liftT, (eT i).2]
  have hGsym : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hGlow : ∀ x : Fin T.card → ℝ, (1 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) * (l2Norm x) ^ 2 ≤ x ⬝ᵥ (G *ᵥ x) := by
    intro x
    have hdot : x ⬝ᵥ (G *ᵥ x) = (l2Norm (FT *ᵥ x)) ^ 2 := by
      dsimp only [G]
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, l2Norm_sq_eq_dot]
    rw [hdot, ← hlift_F x, ← hlift_l2 x]
    exact (hUUP T (liftT x) hT (hlift_supp x)).1
  obtain ⟨hu, hinv_bd⟩ := sym_pos_def_inv_bound G ((1 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) hcpos hGsym hGlow
  let w : Fin T.card → ℝ := G⁻¹ *ᵥ fT
  let V : Fin K → ℝ := FT *ᵥ w
  refine ⟨V, ?_, ?_⟩
  · intro t ht
    have hFTV : FTᵀ *ᵥ V = fT := by
      dsimp only [V, w]
      rw [Matrix.mulVec_mulVec]
      change G *ᵥ (G⁻¹ *ᵥ fT) = fT
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hu, Matrix.one_mulVec]
    have hidx := congr_fun hFTV (eT.symm ⟨t, ht⟩)
    have hlhs : (FTᵀ *ᵥ V) (eT.symm ⟨t, ht⟩) = (Fᵀ *ᵥ V) t := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      apply Finset.sum_congr rfl; intro k _
      dsimp only [FT]
      have h1 : (eT (eT.symm ⟨t, ht⟩)).1 = t := by simp
      rw [h1]
    have hrhs : fT (eT.symm ⟨t, ht⟩) = f t := by
      dsimp only [fT]; simp
    linarith
  · intro E hE
    -- Bound l2NormOn E (Fᵀ *ᵥ V) by duality:
    -- For u = (Fᵀ *ᵥ V) · 1_E (supported on E), (l2NormOn E (Fᵀ *ᵥ V))^2 = u ⬝ᵥ (Fᵀ *ᵥ V) = (F *ᵥ u) ⬝ᵥ V
    -- <= l2Norm (F *ᵥ u) * l2Norm V <= sqrt(3K/2N) * l2NormOn E (Fᵀ *ᵥ V) * l2Norm V!
    let u : Fin N → ℝ := fun t => if t ∈ E then (Fᵀ *ᵥ V) t else 0
    have hu_supp : ∀ t, t ∉ E → u t = 0 := fun t ht => by simp [u, ht]
    have hu_l2 : l2Norm u = l2NormOn E (Fᵀ *ᵥ V) := by
      unfold l2Norm l2NormOn l2NormSqOn
      congr 1
      rw [← Finset.sum_add_sum_compl E]
      have hz : ∑ t ∈ Eᶜ, (u t) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by simp [u, Finset.mem_compl.mp ht]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro t ht; simp [u, ht]
    have hFu_sq : (l2Norm (F *ᵥ u)) ^ 2 ≤ (3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) * (l2NormOn E (Fᵀ *ᵥ V)) ^ 2 := by
      rw [← hu_l2]; exact (hUUP E u hE hu_supp).2
    have hV_sq : (l2Norm V) ^ 2 ≤ (3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) * (l2Norm w) ^ 2 := by
      dsimp only [V]; rw [← hlift_F w, ← hlift_l2 w]
      exact (hUUP T (liftT w) hT (hlift_supp w)).2
    have hfT_l2 : l2Norm fT = l2NormOn T f := by
      unfold l2Norm l2NormOn l2NormSqOn
      congr 1; dsimp only [fT]
      rw [← Finset.sum_coe_sort T (fun t => (f t) ^ 2), ← Equiv.sum_comp eT]
    have hw_bd : l2Norm w ≤ (2 * (N : ℝ) / (K : ℝ)) * l2NormOn T f := by
      have h1 := hinv_bd fT
      rw [hfT_l2] at h1
      have hinv_eq : ((1 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)))⁻¹ = 2 * (N : ℝ) / (K : ℝ) := by
        field_simp [ne_of_gt hKpos, ne_of_gt hNpos]
      rwa [hinv_eq] at h1
    have hdot_eq : (l2NormOn E (Fᵀ *ᵥ V)) ^ 2 = (F *ᵥ u) ⬝ᵥ V := by
      rw [← dotProduct_transpose_mulVec, l2NormOn_sq]
      unfold l2NormSqOn dotProduct
      rw [← Finset.sum_add_sum_compl E]
      have hz : ∑ t ∈ Eᶜ, u t * (Fᵀ *ᵥ V) t = 0 := Finset.sum_eq_zero fun t ht => by simp [u, Finset.mem_compl.mp ht]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro t ht; simp [u, ht, sq]
    have hcs : (F *ᵥ u) ⬝ᵥ V ≤ l2Norm (F *ᵥ u) * l2Norm V := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) (F *ᵥ u) V
      have hsq : ((F *ᵥ u) ⬝ᵥ V) ^ 2 ≤ (l2Norm (F *ᵥ u) * l2Norm V) ^ 2 := by
        rw [mul_pow, l2Norm_sq, l2Norm_sq]; simpa [dotProduct] using h
      have h2 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at h2
      exact le_trans (le_abs_self _) h2
    have hFu_le : l2Norm (F *ᵥ u) ≤ Real.sqrt ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2NormOn E (Fᵀ *ᵥ V) := by
      have h := Real.sqrt_le_sqrt hFu_sq
      rwa [Real.sqrt_sq (l2Norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (l2NormOn_nonneg _ _)] at h
    have hV_le : l2Norm V ≤ Real.sqrt ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w := by
      have h := Real.sqrt_le_sqrt hV_sq
      rwa [Real.sqrt_sq (l2Norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (l2Norm_nonneg _)] at h
    have hprod_le : (l2NormOn E (Fᵀ *ᵥ V)) ^ 2 ≤ (3 * l2NormOn T f) * l2NormOn E (Fᵀ *ᵥ V) := by
      have hcomb : l2Norm (F *ᵥ u) * l2Norm V ≤
          ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w * l2NormOn E (Fᵀ *ᵥ V) := by
        have h32 : 0 ≤ (3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) := by positivity
        calc l2Norm (F *ᵥ u) * l2Norm V
            ≤ (Real.sqrt ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2NormOn E (Fᵀ *ᵥ V)) *
              (Real.sqrt ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w) :=
              mul_le_mul hFu_le hV_le (l2Norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (l2NormOn_nonneg _ _))
          _ = (Real.sqrt ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * Real.sqrt ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)))) *
              l2Norm w * l2NormOn E (Fᵀ *ᵥ V) := by ring
          _ = ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w * l2NormOn E (Fᵀ *ᵥ V) := by
              rw [Real.mul_self_sqrt h32]
      have hcoef : ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w ≤ 3 * l2NormOn T f := by
        calc ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w
            ≤ ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * ((2 * (N : ℝ) / (K : ℝ)) * l2NormOn T f) :=
              mul_le_mul_of_nonneg_left hw_bd (by positivity)
          _ = 3 * l2NormOn T f := by field_simp [ne_of_gt hKpos, ne_of_gt hNpos]
      calc (l2NormOn E (Fᵀ *ᵥ V)) ^ 2
          = (F *ᵥ u) ⬝ᵥ V := hdot_eq
        _ ≤ l2Norm (F *ᵥ u) * l2Norm V := hcs
        _ ≤ ((3 / 2 : ℝ) * ((K : ℝ) / (N : ℝ))) * l2Norm w * l2NormOn E (Fᵀ *ᵥ V) := hcomb
        _ ≤ (3 * l2NormOn T f) * l2NormOn E (Fᵀ *ᵥ V) :=
            mul_le_mul_of_nonneg_right hcoef (l2NormOn_nonneg _ _)
    by_cases h0 : l2NormOn E (Fᵀ *ᵥ V) = 0
    · rw [h0]; exact mul_nonneg (by norm_num) (l2NormOn_nonneg _ _)
    · have hpos : 0 < l2NormOn E (Fᵀ *ᵥ V) := lt_of_le_of_ne (l2NormOn_nonneg _ _) (Ne.symm h0)
      nlinarith

theorem prove_claim_4 : claim_4 := by
  refine ⟨5, by norm_num, ?_⟩
  intro N K F α lam T f hN hK hα hlam hUUP hT
  have hQpos : 0 < α * (K : ℝ) / lam := by positivity
  by_cases hlt1 : α * (K : ℝ) / lam < 1
  · have hT0 : T = ∅ := by
      have : T.card = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith
      exact Finset.card_eq_zero.mp this
    refine ⟨0, fun t ht => by simp [hT0] at ht, fun E => ?_⟩
    simp [l2NormOn, l2NormSqOn]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · push_neg at hlt1
    obtain ⟨V, hagree, hblk⟩ := ext_single_block F α lam T f hN hK hUUP hT
    refine ⟨V, hagree, fun E => ?_⟩
    let M : ℕ := Nat.floor (α * (K : ℝ) / lam)
    have hMpos : 0 < M := Nat.floor_pos.mpr hlt1
    have hMle : (M : ℝ) ≤ α * (K : ℝ) / lam := Nat.floor_le hQpos.le
    have hMgt : α * (K : ℝ) / lam < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    -- Partition E into q = E.card / M + 1 blocks of size <= M
    let eE : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
    let q : ℕ := E.card / M + 1
    let blk : ℕ → Finset (Fin N) := fun j =>
      (Finset.univ.filter (fun i : Fin E.card => j * M ≤ i.val ∧ i.val < (j + 1) * M)).image (fun i => (eE i).1)
    have hblk_card : ∀ j, ((blk j).card : ℝ) ≤ α * (K : ℝ) / lam := by
      intro j
      refine le_trans ?_ hMle
      have h1 : (blk j).card ≤ (Finset.univ.filter (fun i : Fin E.card => j * M ≤ i.val ∧ i.val < (j + 1) * M)).card :=
        Finset.card_image_le
      have hsub : (Finset.univ.filter (fun i : Fin E.card => j * M ≤ i.val ∧ i.val < (j + 1) * M)).image Fin.val ⊆
          Finset.Ico (j * M) ((j + 1) * M) := by
        intro x hx; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨i, hi, rfl⟩ := hx; exact Finset.mem_Ico.mpr hi
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
      have hdiff : (j + 1) * M - j * M = M := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      rw [hdiff] at h2
      exact_mod_cast le_trans h1 h2
    have hE_cover : E ⊆ (Finset.range q).biUnion blk := by
      intro t ht
      rw [Finset.mem_biUnion]
      let i := eE.symm ⟨t, ht⟩
      refine ⟨i.val / M, ?_, ?_⟩
      · rw [Finset.mem_range]; dsimp only [q]
        have : i.val / M ≤ E.card / M := Nat.div_le_div_right (le_of_lt i.isLt)
        omega
      · simp only [blk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, ⟨Nat.div_mul_le_self _ _, ?_⟩, by simp [i]⟩
        rw [Nat.add_mul, one_mul]
        have := Nat.lt_div_mul_add hMpos (a := i.val); omega
    have hsq : (l2NormOn E (Fᵀ *ᵥ V)) ^ 2 ≤
        (5 * Real.sqrt (1 + (E.card : ℝ) / (α * (K : ℝ) / lam)) * l2NormOn T f) ^ 2 := by
      rw [l2NormOn_sq]
      have hsum_le : l2NormSqOn E (Fᵀ *ᵥ V) ≤ ∑ j ∈ Finset.range q, l2NormSqOn (blk j) (Fᵀ *ᵥ V) := by
        unfold l2NormSqOn
        have hbi : ∀ (s : Finset ℕ), ∑ t ∈ s.biUnion blk, ((Fᵀ *ᵥ V) t) ^ 2 ≤
            ∑ j ∈ s, ∑ t ∈ blk j, ((Fᵀ *ᵥ V) t) ^ 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hu := Finset.sum_union_inter (s₁ := blk a) (s₂ := s.biUnion blk) (f := fun t => ((Fᵀ *ᵥ V) t) ^ 2)
            have hi : 0 ≤ ∑ t ∈ blk a ∩ s.biUnion blk, ((Fᵀ *ᵥ V) t) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hE_cover (fun _ _ _ => sq_nonneg _))
          (hbi (Finset.range q))
      have hblk_sq : ∀ j, l2NormSqOn (blk j) (Fᵀ *ᵥ V) ≤ 9 * (l2NormOn T f) ^ 2 := by
        intro j
        have h1 := hblk (blk j) (hblk_card j)
        rw [← l2NormOn_sq]
        nlinarith [l2NormOn_nonneg (blk j) (Fᵀ *ᵥ V), l2NormOn_nonneg T f]
      have hq_le : (q : ℝ) ≤ 2 * (1 + (E.card : ℝ) / (α * (K : ℝ) / lam)) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
        have h2M : α * (K : ℝ) / lam ≤ 2 * (M : ℝ) := by linarith
        have hdiv : ((E.card / M : ℕ) : ℝ) ≤ (E.card : ℝ) / (M : ℝ) :=
          Nat.cast_div_le
        have hdiv2 : (E.card : ℝ) / (M : ℝ) ≤ 2 * ((E.card : ℝ) / (α * (K : ℝ) / lam)) := by
          have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
          rw [mul_div_assoc', div_le_div_iff₀ hMp hQpos]
          nlinarith [Nat.cast_nonneg (α := ℝ) E.card]
        dsimp only [q]; push_cast; linarith
      calc l2NormSqOn E (Fᵀ *ᵥ V)
          ≤ ∑ j ∈ Finset.range q, l2NormSqOn (blk j) (Fᵀ *ᵥ V) := hsum_le
        _ ≤ ∑ _j ∈ Finset.range q, 9 * (l2NormOn T f) ^ 2 := Finset.sum_le_sum fun j _ => hblk_sq j
        _ = (q : ℝ) * (9 * (l2NormOn T f) ^ 2) := by simp
        _ ≤ (2 * (1 + (E.card : ℝ) / (α * (K : ℝ) / lam))) * (9 * (l2NormOn T f) ^ 2) :=
            mul_le_mul_of_nonneg_right hq_le (by positivity)
        _ ≤ 25 * (1 + (E.card : ℝ) / (α * (K : ℝ) / lam)) * (l2NormOn T f) ^ 2 := by
            have h1 : 0 ≤ (1 + (E.card : ℝ) / (α * (K : ℝ) / lam)) * (l2NormOn T f) ^ 2 := by positivity
            linarith
        _ = (5 * Real.sqrt (1 + (E.card : ℝ) / (α * (K : ℝ) / lam)) * l2NormOn T f) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (l2NormOn_nonneg _ _),
      Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (l2NormOn_nonneg _ _))] at h2

-- Theorem 1.2 (general-lp-control, Main Theorem): Near-optimal l_2 recovery under UUP + ERP
def claim_1 : Prop :=
  ∀ (p α : ℝ), 0 < p → p ≤ 1 → 0 < α →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ) (F : Matrix (Fin K) (Fin N) ℝ) (lam₁ lam₂ R : ℝ) (f fsharp : Fin N → ℝ),
        0 < N → 0 < K → 0 < lam₁ → 0 < lam₂ → max lam₁ lam₂ ≤ (K : ℝ) → 0 ≤ R →
        InWeakLp p R f →
        IsL1Minimizer F f fsharp →
        HoldsUUP F α lam₁ →
        (∀ T : Finset (Fin N), (T.card : ℝ) ≤ α * (K : ℝ) / lam₂ → ∀ σ : Fin N → ℝ, HoldsERP F T σ) →
        l2Norm (f - fsharp) ≤ C * R * (((K : ℝ) / max lam₁ lam₂) ^ (-(1 / p - 1 / 2)))

theorem prove_claim_1 : claim_1 := by
  intro p α hp0 hp1 hα0
  let Cp : ℝ := if p < 1 then p / (1 - p) else 1
  have hCp_pos : 0 < Cp := by
    dsimp only [Cp]; split_ifs with hlt
    · exact div_pos hp0 (by linarith)
    · norm_num
  let r : ℝ := 1 / p - 1 / 2
  have hr_pos : 0 < r := by
    have : (1 : ℝ) ≤ 1 / p := (one_le_div hp0).mpr hp1
    dsimp only [r]; linarith
  let Csmall : ℝ := 2 * (1 + Cp) * ((3 / α) ^ r)
  let Cbig : ℝ := (6 * (1 + 5 * Cp) + 20 * (1 + 5 * Cp)) * ((6 / α) ^ r)
  let C : ℝ := max Csmall Cbig + 1
  have hCpos : 0 < C := by
    have : 0 ≤ max Csmall Cbig := le_trans (by positivity : 0 ≤ Csmall) (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hCpos, ?_⟩
  intro N K F lam₁ lam₂ R f fsharp hN hK hlam₁ hlam₂ hKge hR hf hmin hUUP hERP
  set lam : ℝ := max lam₁ lam₂
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₁ (le_max_left _ _)
  have hKlam_ge1 : 1 ≤ (K : ℝ) / lam := (one_le_div hlam_pos).mpr hKge
  have hKlam_pos : 0 < (K : ℝ) / lam := lt_of_lt_of_le zero_lt_one hKlam_ge1
  have hUUP_lam : HoldsUUP F α lam := by
    intro T u hT hu
    have hle : α * (K : ℝ) / lam ≤ α * (K : ℝ) / lam₁ :=
      div_le_div_of_nonneg_left (by positivity) hlam₁ (le_max_left _ _)
    exact hUUP T u (le_trans hT hle) hu
  have hERP_lam : ∀ T : Finset (Fin N), (T.card : ℝ) ≤ α * (K : ℝ) / lam → ∀ σ, HoldsERP F T σ := by
    intro T hT σ
    have hle : α * (K : ℝ) / lam ≤ α * (K : ℝ) / lam₂ :=
      div_le_div_of_nonneg_left (by positivity) hlam₂ (le_max_right _ _)
    exact hERP T (le_trans hT hle) σ
  by_cases hsmall : α * (K : ℝ) / lam < 3
  · -- Small regime: (K / lam) < 3 / α, use trivial l2 <= l1 <= 2 ||f||_1
    have hKl_lt : (K : ℝ) / lam < 3 / α := by
      have hmul : ((K : ℝ) / lam) * α < 3 := by
        have h1 : ((K : ℝ) / lam) * α = α * (K : ℝ) / lam := by ring
        linarith
      exact (lt_div_iff₀ hα0).mpr hmul
    have hpow_ge : (3 / α) ^ (-r) ≤ ((K : ℝ) / lam) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos hKlam_pos hKl_lt.le (by linarith)
    have hf_l1 : l1Norm f ≤ (1 + Cp) * R := by
      have h1 := weakLp_full_l1_le p R hR f hf hp0 hp1
      dsimp only [Cp]
      split_ifs at h1 ⊢
      · exact h1
      · linarith
    have hdiff_l1 : l1Norm (f - fsharp) ≤ 2 * (1 + Cp) * R := by
      have h1 := l1Norm_sub_le f fsharp
      have h2 := hmin.2 f rfl
      linarith
    have hcancel : ((3 / α) ^ r) * ((3 / α) ^ (-r)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    have hrew_sm : 2 * (1 + Cp) * R = Csmall * R * ((3 / α) ^ (-r)) := by
      dsimp only [Csmall]
      calc 2 * (1 + Cp) * R
          = 2 * (1 + Cp) * R * (((3 / α) ^ r) * ((3 / α) ^ (-r))) := by rw [hcancel, mul_one]
        _ = 2 * (1 + Cp) * (3 / α) ^ r * R * (3 / α) ^ (-r) := by ring
    calc l2Norm (f - fsharp)
        ≤ l1Norm (f - fsharp) := l2Norm_le_l1Norm _
      _ ≤ 2 * (1 + Cp) * R := hdiff_l1
      _ = Csmall * R * ((3 / α) ^ (-r)) := hrew_sm
      _ ≤ Csmall * R * (((K : ℝ) / lam) ^ (-r)) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ ≤ C * R * (((K : ℝ) / lam) ^ (-r)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hKlam_pos.le _)
          apply mul_le_mul_of_nonneg_right _ hR
          dsimp only [C]; linarith [le_max_left Csmall Cbig]
  · -- Main regime: α * K / lam >= 3
    push_neg at hsmall
    let S₀ : ℕ := Nat.floor (α * (K : ℝ) / (3 * lam))
    have hS₀_pos : 1 ≤ S₀ := by
      apply Nat.floor_pos.mpr
      have : 3 * lam ≤ α * (K : ℝ) := by
        have h1 := (le_div_iff₀ hlam_pos).mp hsmall; linarith
      exact (one_le_div (by positivity : 0 < 3 * lam)).mpr this
    have hS₀_le : (3 * S₀ : ℝ) ≤ α * (K : ℝ) / lam := by
      have h1 : (S₀ : ℝ) ≤ α * (K : ℝ) / (3 * lam) := Nat.floor_le (by positivity)
      have h2 : 3 * (α * (K : ℝ) / (3 * lam)) = α * (K : ℝ) / lam := by
        field_simp [ne_of_gt hlam_pos]
      linarith
    have hS₀_ge : α * (K : ℝ) / (6 * lam) ≤ (S₀ : ℝ) := by
      have h1 : α * (K : ℝ) / (3 * lam) < (S₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
      have h3 : α * (K : ℝ) / (3 * lam) = 2 * (α * (K : ℝ) / (6 * lam)) := by ring
      linarith
    by_cases hNle : N ≤ 3 * S₀
    · -- Full support fits inside UUP budget: fsharp = f directly!
      have hsupp : ∀ t : Fin N, t ∉ (Finset.univ : Finset (Fin N)) → (f - fsharp) t = 0 := by simp
      have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ α * (K : ℝ) / lam := by
        simp only [Finset.card_univ, Fintype.card_fin]
        exact le_trans (by exact_mod_cast hNle) hS₀_le
      have hlow := (hUUP_lam Finset.univ (f - fsharp) hcard hsupp).1
      have hF0 : F *ᵥ (f - fsharp) = 0 := by rw [Matrix.mulVec_sub, hmin.1, sub_self]
      rw [hF0, show l2Norm (0 : Fin K → ℝ) = 0 from l2Norm_eq_zero.mpr rfl] at hlow
      have h0 : l2Norm (f - fsharp) = 0 := by
        have hsq : (l2Norm (f - fsharp)) ^ 2 = 0 := by
          have hc : 0 < (1 / 2 : ℝ) * ((K : ℝ) / (N : ℝ)) := by positivity
          nlinarith [sq_nonneg (l2Norm (f - fsharp))]
        exact sq_eq_zero_iff.mp hsq
      rw [h0]
      exact mul_nonneg (mul_nonneg hCpos.le hR) (Real.rpow_nonneg hKlam_pos.le _)
    · -- Genuine regime: 3 * S₀ < N
      push_neg at hNle
      have hS₀_ltN : S₀ < N := by omega
      have h2S₀_ltN : 2 * S₀ < N := by omega
      let ef := Tuple.sort (fun t : Fin N => -|f t|)
      let es := Tuple.sort (fun t : Fin N => -|fsharp t|)
      let T₀ : Finset (Fin N) := (Finset.univ.filter (fun i : Fin N => i.val < S₀)).map ef.toEmbedding
      let T₁ : Finset (Fin N) := (Finset.univ.filter (fun i : Fin N => i.val < 2 * S₀)).map es.toEmbedding
      let T : Finset (Fin N) := T₀ ∪ T₁
      have hT₀_card : T₀.card = S₀ := by
        dsimp only [T₀]; rw [Finset.card_map]
        exact card_filter_lt_fin N S₀ (le_of_lt hS₀_ltN)
      have hT₁_card : T₁.card = 2 * S₀ := by
        dsimp only [T₁]; rw [Finset.card_map]
        exact card_filter_lt_fin N (2 * S₀) (le_of_lt h2S₀_ltN)
      have hT_card_lo : S₀ ≤ T.card := by
        rw [← hT₀_card]; exact Finset.card_le_card Finset.subset_union_left
      have hT_card_hi : T.card ≤ 3 * S₀ := by
        have h1 : T.card ≤ T₀.card + T₁.card := Finset.card_union_le T₀ T₁
        rw [hT₀_card, hT₁_card] at h1
        omega
      have hT_budget : (T.card : ℝ) ≤ α * (K : ℝ) / lam :=
        le_trans (by exact_mod_cast hT_card_hi) hS₀_le
      have hT₀_budget : (T₀.card : ℝ) ≤ α * (K : ℝ) / lam := by
        rw [hT₀_card]; exact le_trans (by exact_mod_cast (show S₀ ≤ 3 * S₀ by omega)) hS₀_le
      have hT₀_top : ∀ t ∈ T₀, ∀ u, u ∉ T₀ → |f u| ≤ |f t| := by
        intro t ht u hu
        simp only [T₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply] at ht hu
        obtain ⟨it, hit, rfl⟩ := ht
        have hiu : S₀ ≤ (ef.symm u).val := by
          by_contra hlt; push_neg at hlt
          exact hu ⟨ef.symm u, hlt, ef.apply_symm_apply u⟩
        have hle := sortedAbs_antitone f (show it ≤ ef.symm u by change it.val ≤ (ef.symm u).val; omega)
        simpa [sortedAbs, ef] using hle
      -- Step 1: l1 bound on Tᶜ
      have hl1_f_T₀c : l1NormOn T₀ᶜ f ≤ Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p)) := by
        have h := weakLp_tail_l1_le p R hR f T₀ (by omega) hf hT₀_top
        rwa [hT₀_card] at h
      have hl1_fs_T₀c : l1NormOn T₀ᶜ fsharp ≤ 4 * Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p)) := by
        let f₀ : Fin N → ℝ := fun t => if t ∈ T₀ then f t else 0
        let h : Fin N → ℝ := fun t => if t ∈ T₀ then 0 else f t
        have hsp : f₀ + h = f := by ext t; simp only [Pi.add_apply, f₀, h]; split_ifs <;> ring
        have hmin' : IsL1Minimizer F (f₀ + h) fsharp := by rwa [hsp]
        have h1 := prove_claim_2 N K F T₀ f₀ h fsharp (fun t ht => by simp [f₀, ht]) hmin' (hERP_lam T₀ hT₀_budget)
        have h2 : l1Norm h = l1NormOn T₀ᶜ f := by
          unfold l1Norm l1NormOn; rw [← Finset.sum_add_sum_compl T₀]
          have hz : ∑ t ∈ T₀, |h t| = 0 := Finset.sum_eq_zero fun t ht => by simp [h, ht]
          rw [hz, zero_add]; apply Finset.sum_congr rfl; intro t ht; simp [h, Finset.mem_compl.mp ht]
        linarith
      have hTc_sub : Tᶜ ⊆ T₀ᶜ := Finset.compl_subset_compl.mpr Finset.subset_union_left
      have hl1_Tc : l1NormOn Tᶜ (f - fsharp) ≤ 5 * Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p)) := by
        calc l1NormOn Tᶜ (f - fsharp)
            ≤ l1NormOn Tᶜ f + l1NormOn Tᶜ fsharp := l1NormOn_sub_le Tᶜ f fsharp
          _ ≤ l1NormOn T₀ᶜ f + l1NormOn T₀ᶜ fsharp :=
              add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hTc_sub (fun _ _ _ => abs_nonneg _))
                (Finset.sum_le_sum_of_subset_of_nonneg hTc_sub (fun _ _ _ => abs_nonneg _))
          _ ≤ 5 * Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p)) := by linarith
      -- Step 2: l_infty bound on Tᶜ
      have hS₀_posR : (0 : ℝ) < (S₀ : ℝ) := Nat.cast_pos.mpr hS₀_pos
      have hlinf_Tc : ∀ t ∈ Tᶜ, |(f - fsharp) t| ≤ (1 + 4 * Cp) * R * ((S₀ : ℝ) ^ (-(1 / p))) := by
        intro t ht
        have hnt : t ∉ T := Finset.mem_compl.mp ht
        have hnt0 : t ∉ T₀ := fun h => hnt (Finset.mem_union_left T₁ h)
        have hnt1 : t ∉ T₁ := fun h => hnt (Finset.mem_union_right T₀ h)
        -- Bound |f t| <= R * S₀^(-1/p)
        have hf_t : |f t| ≤ R * ((S₀ : ℝ) ^ (-(1 / p))) := by
          have hk0 : S₀ ≤ (ef.symm t).val := by
            by_contra hlt; push_neg at hlt
            exact hnt0 (Finset.mem_map.mpr ⟨ef.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              by simp [ef]⟩)
          rcases hf with ⟨_, hplt, hwk⟩ | ⟨rfl, hl1⟩
          · have h1 := hwk (ef.symm t)
            have h2 : sortedAbs f (ef.symm t) = |f t| := by simp [sortedAbs, ef]
            rw [h2] at h1
            have h3 : (((ef.symm t).val + 1 : ℝ) ^ (-(1 / p))) ≤ (S₀ : ℝ) ^ (-(1 / p)) :=
              Real.rpow_le_rpow_of_nonpos hS₀_posR (by exact_mod_cast (show S₀ ≤ (ef.symm t).val + 1 by omega))
                (by have := div_pos one_pos hp0; linarith)
            exact le_trans h1 (mul_le_mul_of_nonneg_left h3 hR)
          · -- For p = 1: T₀ has S₀ elements all >= |f t|, so S₀ * |f t| <= l1Norm f <= R
            have h1 : (S₀ : ℝ) * |f t| ≤ l1Norm f := by
              calc (S₀ : ℝ) * |f t| = ∑ _u ∈ T₀, |f t| := by rw [Finset.sum_const, nsmul_eq_mul, hT₀_card]
                _ ≤ ∑ u ∈ T₀, |f u| := Finset.sum_le_sum fun u hu => hT₀_top u hu t hnt0
                _ ≤ l1Norm f := Finset.sum_le_univ_sum_of_nonneg fun u => abs_nonneg (f u)
            have h2 : (S₀ : ℝ) * |f t| ≤ R := le_trans h1 hl1
            rw [div_one, Real.rpow_neg_one]
            have := mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hS₀_posR).le
            rwa [mul_comm ((S₀ : ℝ)), mul_assoc, mul_inv_cancel₀ (ne_of_gt hS₀_posR), mul_one] at this
        -- Bound |fsharp t| <= 4 * Cp * R * S₀^(-1/p) via Corollary 2.2 argument
        have hfs_t : |fsharp t| ≤ 4 * Cp * R * ((S₀ : ℝ) ^ (-(1 / p))) := by
          have hk1 : 2 * S₀ ≤ (es.symm t).val := by
            by_contra hlt; push_neg at hlt
            exact hnt1 (Finset.mem_map.mpr ⟨es.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              by simp [es]⟩)
          -- Every element in T₁ has |fsharp u| >= |fsharp t|, and |T₁ ∩ T₀ᶜ| >= 2S₀ - S₀ = S₀!
          have hcard_i : S₀ ≤ (T₁ ∩ T₀ᶜ).card := by
            have h1 := Finset.card_sdiff_add_card_inter T₁ T₀
            have h2 : T₁ \ T₀ = T₁ ∩ T₀ᶜ := by ext x; simp
            have h3 : (T₁ ∩ T₀).card ≤ T₀.card := Finset.card_le_card Finset.inter_subset_right
            rw [h2, hT₁_card] at h1
            rw [hT₀_card] at h3
            omega
          have hlow : (S₀ : ℝ) * |fsharp t| ≤ l1NormOn T₀ᶜ fsharp := by
            calc (S₀ : ℝ) * |fsharp t|
                ≤ ((T₁ ∩ T₀ᶜ).card : ℝ) * |fsharp t| :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_i) (abs_nonneg _)
              _ = ∑ _u ∈ T₁ ∩ T₀ᶜ, |fsharp t| := by simp
              _ ≤ ∑ u ∈ T₁ ∩ T₀ᶜ, |fsharp u| := by
                  apply Finset.sum_le_sum; intro u hu
                  have huT₁ := (Finset.mem_inter.mp hu).1
                  simp only [T₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Equiv.toEmbedding_apply] at huT₁
                  obtain ⟨iu, hiu, rfl⟩ := huT₁
                  have hle := sortedAbs_antitone fsharp (show iu ≤ es.symm t by change iu.val ≤ (es.symm t).val; omega)
                  simpa [sortedAbs, es] using hle
              _ ≤ l1NormOn T₀ᶜ fsharp :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
          have hpow : (S₀ : ℝ) * ((S₀ : ℝ) ^ (-(1 / p))) = (S₀ : ℝ) ^ (1 - 1 / p) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (S₀ : ℝ)]
            rw [← Real.rpow_add hS₀_posR, ← sub_eq_add_neg]
          have hmul : (S₀ : ℝ) * |fsharp t| ≤ (S₀ : ℝ) * (4 * Cp * R * ((S₀ : ℝ) ^ (-(1 / p)))) := by
            calc (S₀ : ℝ) * |fsharp t|
                ≤ 4 * Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p)) := le_trans hlow hl1_fs_T₀c
              _ = 4 * Cp * R * ((S₀ : ℝ) * ((S₀ : ℝ) ^ (-(1 / p)))) := by rw [hpow]
              _ = (S₀ : ℝ) * (4 * Cp * R * ((S₀ : ℝ) ^ (-(1 / p)))) := by ring
          exact le_of_mul_le_mul_left hmul hS₀_posR
        have htri : |(f - fsharp) t| ≤ |f t| + |fsharp t| := abs_sub (f t) (fsharp t)
        linarith
      -- Step 3: l_2 bound on Tᶜ via interpolation
      have hpow_half : ((S₀ : ℝ) ^ (-(1 / p))) * ((S₀ : ℝ) ^ (1 - 1 / p)) = ((S₀ : ℝ) ^ (-r)) ^ 2 := by
        rw [← Real.rpow_add hS₀_posR, sq, ← Real.rpow_add hS₀_posR]
        congr 1; dsimp only [r]; ring
      have hl2_Tc : l2NormOn Tᶜ (f - fsharp) ≤ (1 + 5 * Cp) * R * ((S₀ : ℝ) ^ (-r)) := by
        have hsq : (l2NormOn Tᶜ (f - fsharp)) ^ 2 ≤ ((1 + 5 * Cp) * R * ((S₀ : ℝ) ^ (-r))) ^ 2 := by
          rw [l2NormOn_sq]
          calc l2NormSqOn Tᶜ (f - fsharp)
              = ∑ t ∈ Tᶜ, |(f - fsharp) t| * |(f - fsharp) t| := by
                  unfold l2NormSqOn; apply Finset.sum_congr rfl; intro t _; rw [← sq, sq_abs]
            _ ≤ ∑ t ∈ Tᶜ, ((1 + 4 * Cp) * R * ((S₀ : ℝ) ^ (-(1 / p)))) * |(f - fsharp) t| :=
                Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hlinf_Tc t ht) (abs_nonneg _)
            _ = ((1 + 4 * Cp) * R * ((S₀ : ℝ) ^ (-(1 / p)))) * l1NormOn Tᶜ (f - fsharp) := by
                rw [← Finset.mul_sum]; rfl
            _ ≤ ((1 + 4 * Cp) * R * ((S₀ : ℝ) ^ (-(1 / p)))) * (5 * Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p))) :=
                mul_le_mul_of_nonneg_left hl1_Tc (by positivity)
            _ = ((1 + 4 * Cp) * (5 * Cp)) * R ^ 2 * ((S₀ : ℝ) ^ (-r)) ^ 2 := by
                rw [← hpow_half]; ring
            _ ≤ (1 + 5 * Cp) ^ 2 * R ^ 2 * ((S₀ : ℝ) ^ (-r)) ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                nlinarith
            _ = ((1 + 5 * Cp) * R * ((S₀ : ℝ) ^ (-r))) ^ 2 := by ring
        have h2 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (l2NormOn_nonneg _ _),
          Real.sqrt_sq (by positivity)] at h2
      -- Step 4: l_2 bound on T via Extension Theorem (ext_single_block) + block decomposition of Tᶜ
      obtain ⟨V, hV_agree, hV_blk⟩ := ext_single_block F α lam T (f - fsharp) hN hK hUUP_lam hT_budget
      set g : Fin N → ℝ := Fᵀ *ᵥ V
      have horth_fg : (f - fsharp) ⬝ᵥ g = 0 := by
        dsimp only [g]
        rw [dotProduct_transpose_mulVec, Matrix.mulVec_sub, hmin.1, sub_self, zero_dotProduct]
      have hT_eq_negTc : (l2NormOn T (f - fsharp)) ^ 2 = -(∑ t ∈ Tᶜ, (f - fsharp) t * g t) := by
        have hsp : (f - fsharp) ⬝ᵥ g = (∑ t ∈ T, (f - fsharp) t * g t) + (∑ t ∈ Tᶜ, (f - fsharp) t * g t) := by
          unfold dotProduct; rw [← Finset.sum_add_sum_compl T]
        have hTsum : ∑ t ∈ T, (f - fsharp) t * g t = (l2NormOn T (f - fsharp)) ^ 2 := by
          rw [l2NormOn_sq]; unfold l2NormSqOn
          apply Finset.sum_congr rfl; intro t ht; rw [hV_agree t ht, sq]
        linarith
      -- Sort Tᶜ in decreasing order of |f - fsharp| and partition into blocks of size S₀
      let Tc : Finset (Fin N) := Tᶜ
      let eTc : Fin Tc.card ≃ Tc := (Fintype.equivFinOfCardEq (Fintype.card_coe Tc)).symm
      let permTc : Equiv.Perm (Fin Tc.card) := Tuple.sort (fun i : Fin Tc.card => -|(f - fsharp) (eTc i).1|)
      let idx : Fin Tc.card ≃ Tc := permTc.trans eTc
      have hidx_anti : ∀ i j : Fin Tc.card, i ≤ j →
          |(f - fsharp) (idx j).1| ≤ |(f - fsharp) (idx i).1| := by
        intro i j hij
        have h := Tuple.monotone_sort (fun k : Fin Tc.card => -|(f - fsharp) (eTc k).1|) hij
        simp only [Function.comp_apply, neg_le_neg_iff] at h
        exact h
      let B : ℕ → Finset (Fin N) := fun J =>
        (Finset.univ.filter (fun i : Fin Tc.card => J * S₀ ≤ i.val ∧ i.val < (J + 1) * S₀)).map
          ⟨fun i => (idx i).1, fun a b hab => idx.injective (Subtype.ext hab)⟩
      have hB_card_le : ∀ J, (B J).card ≤ S₀ := by
        intro J; dsimp only [B]; rw [Finset.card_map]
        have hsub : (Finset.univ.filter (fun i : Fin Tc.card => J * S₀ ≤ i.val ∧ i.val < (J + 1) * S₀)).image Fin.val ⊆
            Finset.Ico (J * S₀) ((J + 1) * S₀) := by
          intro x hx; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨i, hi, rfl⟩ := hx; exact Finset.mem_Ico.mpr hi
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
        have hdiff : (J + 1) * S₀ - J * S₀ = S₀ := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
        rwa [hdiff] at h2
      have hB_budget : ∀ J, ((B J).card : ℝ) ≤ α * (K : ℝ) / lam := fun J =>
        le_trans (by exact_mod_cast (le_trans (hB_card_le J) (show S₀ ≤ 3 * S₀ by omega))) hS₀_le
      have hB_disj : Set.PairwiseDisjoint (↑(Finset.range (Tc.card + 1)) : Set ℕ) B := by
        intro J₁ _ J₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro t ht₁ ht₂
        simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at ht₁ ht₂
        obtain ⟨i₁, ⟨a₁, b₁⟩, rfl⟩ := ht₁
        obtain ⟨i₂, ⟨a₂, b₂⟩, heq⟩ := ht₂
        have hi : i₁ = i₂ := idx.injective (Subtype.ext heq.symm)
        subst hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (J₁ + 1) * S₀ ≤ J₂ * S₀ := Nat.mul_le_mul_right S₀ hlt; omega
        · have : (J₂ + 1) * S₀ ≤ J₁ * S₀ := Nat.mul_le_mul_right S₀ hgt; omega
      have hTc_eq_biUnion : Tᶜ = (Finset.range (Tc.card + 1)).biUnion B := by
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · intro ht
          let i := idx.symm ⟨t, ht⟩
          refine ⟨i.val / S₀, ?_, i, ⟨Nat.div_mul_le_self _ _, ?_⟩,
            congr_arg Subtype.val (idx.apply_symm_apply ⟨t, ht⟩)⟩
          · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt i.isLt)
          · rw [Nat.add_mul, one_mul]
            have := Nat.lt_div_mul_add hS₀_pos (a := i.val); omega
        · rintro ⟨_, _, i, _, rfl⟩; exact (idx i).2
      have hB_tail : ∀ J : ℕ, 1 ≤ J →
          l2NormOn (B J) (f - fsharp) ≤ (1 / Real.sqrt (S₀ : ℝ)) * l1NormOn (B (J - 1)) (f - fsharp) := by
        intro J hJ
        by_cases hemp : (B J).Nonempty
        · have hprev_card : (B (J - 1)).card = S₀ := by
            obtain ⟨t0, ht0⟩ := hemp
            simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at ht0
            obtain ⟨i0, ⟨hi0_lo, _⟩, _⟩ := ht0
            have hJS_le : J * S₀ ≤ Tc.card := le_trans hi0_lo (le_of_lt i0.isLt)
            dsimp only [B]; rw [Finset.card_map]
            have hJm : (J - 1 + 1) * S₀ = J * S₀ := by congr 1; omega
            have himg : (Finset.univ.filter (fun i : Fin Tc.card => (J - 1) * S₀ ≤ i.val ∧ i.val < (J - 1 + 1) * S₀)).image Fin.val =
                Finset.Ico ((J - 1) * S₀) (J * S₀) := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, hJm]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · rintro ⟨h1, h2⟩; exact ⟨⟨x, lt_of_lt_of_le h2 hJS_le⟩, ⟨h1, h2⟩, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
            have hadd : (J - 1) * S₀ + S₀ = J * S₀ := by
              calc (J - 1) * S₀ + S₀ = (J - 1 + 1) * S₀ := by ring
                _ = J * S₀ := hJm
            rw [← hadd, Nat.add_sub_cancel_left]
          have hpt : ∀ t ∈ B J, |(f - fsharp) t| ≤ (1 / (S₀ : ℝ)) * l1NormOn (B (J - 1)) (f - fsharp) := by
            intro t ht
            have hle_all : ∀ u ∈ B (J - 1), |(f - fsharp) t| ≤ |(f - fsharp) u| := by
              intro u hu
              simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk] at ht hu
              obtain ⟨it, ⟨hit1, _⟩, rfl⟩ := ht
              obtain ⟨iu, ⟨_, hiu2⟩, rfl⟩ := hu
              have hJm : (J - 1 + 1) * S₀ = J * S₀ := by congr 1; omega
              exact hidx_anti iu it (by change iu.val ≤ it.val; omega)
            have hsum := Finset.sum_le_sum hle_all
            rw [Finset.sum_const, nsmul_eq_mul, hprev_card] at hsum
            rw [one_div, inv_mul_eq_div]
            exact (le_div_iff₀ hS₀_posR).mpr (by rw [mul_comm]; exact hsum)
          set Sprev := l1NormOn (B (J - 1)) (f - fsharp)
          have hSprev_nn : 0 ≤ Sprev := l1NormOn_nonneg _ _
          have hsq : (l2NormOn (B J) (f - fsharp)) ^ 2 ≤ ((1 / Real.sqrt (S₀ : ℝ)) * Sprev) ^ 2 := by
            rw [l2NormOn_sq]
            have h1 : l2NormSqOn (B J) (f - fsharp) ≤ ∑ _t ∈ B J, ((1 / (S₀ : ℝ)) * Sprev) ^ 2 := by
              unfold l2NormSqOn
              apply Finset.sum_le_sum; intro t ht
              have hle := hpt t ht
              have habs_sq : ((f - fsharp) t) ^ 2 = |(f - fsharp) t| ^ 2 := (sq_abs _).symm
              rw [habs_sq]
              nlinarith [abs_nonneg ((f - fsharp) t)]
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            have hcard_leR : ((B J).card : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hB_card_le J
            have h2 : ((B J).card : ℝ) * ((1 / (S₀ : ℝ)) * Sprev) ^ 2 ≤ (S₀ : ℝ) * ((1 / (S₀ : ℝ)) * Sprev) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_leR (sq_nonneg _)
            have hrhs : (S₀ : ℝ) * ((1 / (S₀ : ℝ)) * Sprev) ^ 2 = ((1 / Real.sqrt (S₀ : ℝ)) * Sprev) ^ 2 := by
              rw [mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow, Real.sq_sqrt hS₀_posR.le]
              field_simp [ne_of_gt hS₀_posR]
            linarith
          have h2 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (l2NormOn_nonneg _ _),
            Real.sqrt_sq (mul_nonneg (by positivity) hSprev_nn)] at h2
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [l2NormOn, l2NormSqOn, hemp]
          exact mul_nonneg (by positivity) (l1NormOn_nonneg _ _)
      have hsum_I : ∑ J ∈ Finset.range (Tc.card + 1), l2NormOn (B J) (f - fsharp) ≤
          (1 + 10 * Cp) * R * ((S₀ : ℝ) ^ (-r)) := by
        have hsplit_range : Finset.range (Tc.card + 1) = insert 0 (Finset.Ico 1 (Tc.card + 1)) := by
          ext J; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit_range, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 (Tc.card + 1))]
        have hI0 : l2NormOn (B 0) (f - fsharp) ≤ (1 + 5 * Cp) * R * ((S₀ : ℝ) ^ (-r)) := by
          have hsub0 : B 0 ⊆ Tᶜ := by
            intro t ht; rw [hTc_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), ht⟩
          have hle0 : l2NormOn (B 0) (f - fsharp) ≤ l2NormOn Tᶜ (f - fsharp) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun _ _ _ => sq_nonneg _))
          exact le_trans hle0 hl2_Tc
        have hItail : ∑ J ∈ Finset.Ico 1 (Tc.card + 1), l2NormOn (B J) (f - fsharp) ≤
            5 * Cp * R * ((S₀ : ℝ) ^ (-r)) := by
          have h1 : ∑ J ∈ Finset.Ico 1 (Tc.card + 1), l2NormOn (B J) (f - fsharp) ≤
              (1 / Real.sqrt (S₀ : ℝ)) * ∑ J ∈ Finset.Ico 1 (Tc.card + 1), l1NormOn (B (J - 1)) (f - fsharp) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun J hJ => hB_tail J (Finset.mem_Ico.mp hJ).1
          have h2 : ∑ J ∈ Finset.Ico 1 (Tc.card + 1), l1NormOn (B (J - 1)) (f - fsharp) ≤ l1NormOn Tᶜ (f - fsharp) := by
            have hreidx : ∑ J ∈ Finset.Ico 1 (Tc.card + 1), l1NormOn (B (J - 1)) (f - fsharp) =
                ∑ J ∈ Finset.range Tc.card, l1NormOn (B J) (f - fsharp) := by
              refine Finset.sum_nbij' (fun J => J - 1) (fun J => J + 1) ?_ ?_ ?_ ?_ ?_
              · intro J hJ; rw [Finset.mem_Ico] at hJ; rw [Finset.mem_range]; omega
              · intro J hJ; rw [Finset.mem_range] at hJ; rw [Finset.mem_Ico]; omega
              · intro J hJ; rw [Finset.mem_Ico] at hJ; omega
              · intro J _; omega
              · intro J _; rfl
            rw [hreidx]
            have hsub_disj : Set.PairwiseDisjoint (↑(Finset.range Tc.card) : Set ℕ) B :=
              hB_disj.subset (by intro x hx; rw [Finset.mem_coe, Finset.mem_range] at hx ⊢; omega)
            unfold l1NormOn
            rw [← Finset.sum_biUnion hsub_disj]
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
            intro t ht; rw [hTc_eq_biUnion]
            obtain ⟨J, hJ, htJ⟩ := Finset.mem_biUnion.mp ht
            exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_range.mpr (by have := Finset.mem_range.mp hJ; omega), htJ⟩
          have hpow_m : (1 / Real.sqrt (S₀ : ℝ)) * ((S₀ : ℝ) ^ (1 - 1 / p)) = (S₀ : ℝ) ^ (-r) := by
            rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hS₀_posR.le, ← Real.rpow_add hS₀_posR]
            congr 1; dsimp only [r]; ring
          calc ∑ J ∈ Finset.Ico 1 (Tc.card + 1), l2NormOn (B J) (f - fsharp)
              ≤ (1 / Real.sqrt (S₀ : ℝ)) * l1NormOn Tᶜ (f - fsharp) :=
                le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ ≤ (1 / Real.sqrt (S₀ : ℝ)) * (5 * Cp * R * ((S₀ : ℝ) ^ (1 - 1 / p))) :=
                mul_le_mul_of_nonneg_left hl1_Tc (by positivity)
            _ = 5 * Cp * R * ((1 / Real.sqrt (S₀ : ℝ)) * ((S₀ : ℝ) ^ (1 - 1 / p))) := by ring
            _ = 5 * Cp * R * ((S₀ : ℝ) ^ (-r)) := by rw [hpow_m]
        linarith
      have hl2_T : l2NormOn T (f - fsharp) ≤ 3 * (1 + 10 * Cp) * R * ((S₀ : ℝ) ^ (-r)) := by
        have hcross : (l2NormOn T (f - fsharp)) ^ 2 ≤
            (3 * l2NormOn T (f - fsharp)) * ((1 + 10 * Cp) * R * ((S₀ : ℝ) ^ (-r))) := by
          have habs_Tc : |∑ t ∈ Tᶜ, (f - fsharp) t * g t| ≤
              (3 * l2NormOn T (f - fsharp)) * ∑ J ∈ Finset.range (Tc.card + 1), l2NormOn (B J) (f - fsharp) := by
            rw [hTc_eq_biUnion, Finset.sum_biUnion hB_disj]
            calc |∑ J ∈ Finset.range (Tc.card + 1), ∑ t ∈ B J, (f - fsharp) t * g t|
                ≤ ∑ J ∈ Finset.range (Tc.card + 1), |∑ t ∈ B J, (f - fsharp) t * g t| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ J ∈ Finset.range (Tc.card + 1), l2NormOn (B J) (f - fsharp) * l2NormOn (B J) g :=
                  Finset.sum_le_sum fun J _ => cauchy_schwarz_on (B J) (f - fsharp) g
              _ ≤ ∑ J ∈ Finset.range (Tc.card + 1), l2NormOn (B J) (f - fsharp) * (3 * l2NormOn T (f - fsharp)) :=
                  Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hV_blk (B J) (hB_budget J)) (l2NormOn_nonneg _ _)
              _ = (3 * l2NormOn T (f - fsharp)) * ∑ J ∈ Finset.range (Tc.card + 1), l2NormOn (B J) (f - fsharp) := by
                  rw [← Finset.sum_mul, mul_comm]
          have h1 : -(∑ t ∈ Tᶜ, (f - fsharp) t * g t) ≤ |∑ t ∈ Tᶜ, (f - fsharp) t * g t| := neg_le_abs _
          rw [hT_eq_negTc]
          exact le_trans h1 (le_trans habs_Tc
            (mul_le_mul_of_nonneg_left hsum_I (mul_nonneg (by norm_num) (l2NormOn_nonneg T (f - fsharp)))))
        by_cases h0 : l2NormOn T (f - fsharp) = 0
        · rw [h0]; positivity
        · have hpos : 0 < l2NormOn T (f - fsharp) := lt_of_le_of_ne (l2NormOn_nonneg _ _) (Ne.symm h0)
          nlinarith
      -- Combine T and Tᶜ, and replace S₀^(-r) by (6/α)^r * (K/lam)^(-r)
      have htot_S₀ : l2Norm (f - fsharp) ≤ (6 * (1 + 5 * Cp) + 20 * (1 + 5 * Cp)) * R * ((S₀ : ℝ) ^ (-r)) := by
        have hsplit_sq : (l2Norm (f - fsharp)) ^ 2 = (l2NormOn T (f - fsharp)) ^ 2 + (l2NormOn Tᶜ (f - fsharp)) ^ 2 := by
          rw [l2Norm_sq, l2NormOn_sq, l2NormOn_sq]; unfold l2NormSqOn
          rw [← Finset.sum_add_sum_compl T]
        have hle_sum : l2Norm (f - fsharp) ≤ l2NormOn T (f - fsharp) + l2NormOn Tᶜ (f - fsharp) := by
          have hsq : (l2Norm (f - fsharp)) ^ 2 ≤ (l2NormOn T (f - fsharp) + l2NormOn Tᶜ (f - fsharp)) ^ 2 := by
            rw [hsplit_sq]
            nlinarith [l2NormOn_nonneg T (f - fsharp), l2NormOn_nonneg Tᶜ (f - fsharp)]
          have h2 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (l2Norm_nonneg _),
            Real.sqrt_sq (add_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _))] at h2
        have hcoeff : 3 * (1 + 10 * Cp) + (1 + 5 * Cp) ≤ 6 * (1 + 5 * Cp) + 20 * (1 + 5 * Cp) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hR (Real.rpow_nonneg hS₀_posR.le (-r)))
        linarith
      have hS₀_pow : (S₀ : ℝ) ^ (-r) ≤ ((6 / α) ^ r) * (((K : ℝ) / lam) ^ (-r)) := by
        have h1 : (S₀ : ℝ) ^ (-r) ≤ (α * (K : ℝ) / (6 * lam)) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hS₀_ge (by linarith)
        have h2 : α * (K : ℝ) / (6 * lam) = (α / 6) * ((K : ℝ) / lam) := by ring
        rw [h2, Real.mul_rpow (by positivity) hKlam_pos.le] at h1
        have h3 : (α / 6) ^ (-r) = (6 / α) ^ r := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        rwa [h3] at h1
      calc l2Norm (f - fsharp)
          ≤ (6 * (1 + 5 * Cp) + 20 * (1 + 5 * Cp)) * R * ((S₀ : ℝ) ^ (-r)) := htot_S₀
        _ ≤ (6 * (1 + 5 * Cp) + 20 * (1 + 5 * Cp)) * R * (((6 / α) ^ r) * (((K : ℝ) / lam) ^ (-r))) :=
            mul_le_mul_of_nonneg_left hS₀_pow (by positivity)
        _ = Cbig * R * (((K : ℝ) / lam) ^ (-r)) := by dsimp only [Cbig]; ring
        _ ≤ C * R * (((K : ℝ) / lam) ^ (-r)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hKlam_pos.le _)
            apply mul_le_mul_of_nonneg_right _ hR
            dsimp only [C]; linarith [le_max_right Csmall Cbig]

-- Proposition 6.4 (teo:simple-binary): Hoeffding tail bound for Rademacher weighted sum P^c(t)
def claim_5 : Prop :=
  ∀ (N K : ℕ) (V : Fin K → ℝ) (lam : ℝ),
    0 < N → 0 ≤ lam → V ≠ 0 →
    let S := Finset.univ.filter (fun ε : Fin K → Bool =>
      lam < |∑ k : Fin K, (if ε k then (1 : ℝ) else -1) / Real.sqrt (N : ℝ) * V k|)
    (S.card : ℝ) / ((2 : ℝ) ^ K) ≤ 2 * Real.exp (-(lam ^ 2 * (N : ℝ)) / (2 * (l2Norm V) ^ 2))

private theorem cosh_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  -- Use Real.cosh_le_exp_half_sq or Taylor comparison via Real.cosh_eq
  have h1 : (Real.exp x + Real.exp (-x)) / 2 = Real.cosh x := (Real.cosh_eq x).symm
  rw [h1]
  exact Real.cosh_le_exp_half_sq x

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

private theorem rademacher_mgf_sum (K : ℕ) (a : Fin K → ℝ) :
    (∑ ε : Fin K → Bool, Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k)) / ((2 : ℝ) ^ K) =
      ∏ k : Fin K, ((Real.exp (a k) + Real.exp (-a k)) / 2) := by
  have hprod : ∑ ε : Fin K → Bool, Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k) =
      ∏ k : Fin K, (Real.exp (a k) + Real.exp (-a k)) := by
    have h1 : ∀ ε : Fin K → Bool,
        Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k) =
        ∏ k : Fin K, Real.exp ((if ε k then (1 : ℝ) else -1) * a k) := fun ε => Real.exp_sum _ _
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (k : Fin K) (b : Bool) => Real.exp ((if b then (1 : ℝ) else -1) * a k))]
    apply Finset.prod_congr rfl; intro k _
    simp [add_comm]
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem prove_claim_5 : claim_5 := by
  intro N K V lam hN hlam hVne
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVpos : 0 < (l2Norm V) ^ 2 := by
    have hne : l2Norm V ≠ 0 := fun h => hVne (l2Norm_eq_zero.mp h)
    exact sq_pos_of_ne_zero hne
  let a : Fin K → ℝ := fun k => V k / Real.sqrt (N : ℝ)
  have ha_sq : ∑ k : Fin K, (a k) ^ 2 = (l2Norm V) ^ 2 / (N : ℝ) := by
    rw [l2Norm_sq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    dsimp only [a]; rw [div_pow, Real.sq_sqrt hNpos.le]
  let t : ℝ := lam * (N : ℝ) / (l2Norm V) ^ 2
  have ht0 : 0 ≤ t := by positivity
  -- Bound both upper and lower tails via Chernoff / Markov
  have htail_one : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      ((Finset.univ.filter (fun ε : Fin K → Bool =>
        lam < sgn * ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k)).card : ℝ) / ((2 : ℝ) ^ K) ≤
      Real.exp (-(lam ^ 2 * (N : ℝ)) / (2 * (l2Norm V) ^ 2)) := by
    intro sgn hsgn
    let E := Finset.univ.filter (fun ε : Fin K → Bool =>
      lam < sgn * ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k)
    have hmarkov : (E.card : ℝ) * Real.exp (t * lam) ≤
        ∑ ε : Fin K → Bool, Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * (t * sgn * a k)) := by
      calc (E.card : ℝ) * Real.exp (t * lam)
          = ∑ _ε ∈ E, Real.exp (t * lam) := by simp
        _ ≤ ∑ ε ∈ E, Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * (t * sgn * a k)) := by
            apply Finset.sum_le_sum; intro ε hε
            have hlt : lam < sgn * ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k :=
              (Finset.mem_filter.mp hε).2
            have heq : ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * (t * sgn * a k) =
                t * (sgn * ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k) := by
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            rw [heq]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le ht0)
        _ ≤ ∑ ε : Fin K → Bool, Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * (t * sgn * a k)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hmgf : (∑ ε : Fin K → Bool, Real.exp (∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * (t * sgn * a k))) / ((2 : ℝ) ^ K) ≤
        Real.exp (t ^ 2 * (l2Norm V) ^ 2 / (2 * (N : ℝ))) := by
      rw [rademacher_mgf_sum]
      calc ∏ k : Fin K, ((Real.exp (t * sgn * a k) + Real.exp (-(t * sgn * a k))) / 2)
          ≤ ∏ k : Fin K, Real.exp ((t * sgn * a k) ^ 2 / 2) := by
            apply prod_le_prod_real
            · intro k _; exact div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num)
            · intro k _; exact cosh_le_exp_half_sq _
        _ = Real.exp (∑ k : Fin K, (t * sgn * a k) ^ 2 / 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (t ^ 2 * (l2Norm V) ^ 2 / (2 * (N : ℝ))) := by
            congr 1
            have hsum : ∑ k : Fin K, (t * sgn * a k) ^ 2 / 2 = (t ^ 2 / 2) * ∑ k : Fin K, (a k) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
              have : (t * sgn * a k) ^ 2 = t ^ 2 * sgn ^ 2 * (a k) ^ 2 := by ring
              rw [this, hsgn, mul_one]; ring
            rw [hsum, ha_sq]; ring
    have hdiv : ((E.card : ℝ) / ((2 : ℝ) ^ K)) * Real.exp (t * lam) ≤
        Real.exp (t ^ 2 * (l2Norm V) ^ 2 / (2 * (N : ℝ))) := by
      have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have h1 := div_le_div_of_nonneg_right hmarkov h2K.le
      rw [mul_div_right_comm] at h1
      exact le_trans h1 hmgf
    have hexp_sub : Real.exp (t ^ 2 * (l2Norm V) ^ 2 / (2 * (N : ℝ))) / Real.exp (t * lam) =
        Real.exp (-(lam ^ 2 * (N : ℝ)) / (2 * (l2Norm V) ^ 2)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp only [t]
      field_simp [ne_of_gt hNpos, ne_of_gt hVpos]
      ring
    rw [← hexp_sub]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr hdiv
  let S := Finset.univ.filter (fun ε : Fin K → Bool =>
    lam < |∑ k : Fin K, (if ε k then (1 : ℝ) else -1) / Real.sqrt (N : ℝ) * V k|)
  let Sp := Finset.univ.filter (fun ε : Fin K → Bool =>
    lam < (1 : ℝ) * ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k)
  let Sm := Finset.univ.filter (fun ε : Fin K → Bool =>
    lam < (-1 : ℝ) * ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k)
  have hsub : S ⊆ Sp ∪ Sm := by
    intro ε hε
    simp only [S, Sp, Sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    have heq : ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) / Real.sqrt (N : ℝ) * V k =
        ∑ k : Fin K, (if ε k then (1 : ℝ) else -1) * a k := by
      apply Finset.sum_congr rfl; intro k _; dsimp only [a]; ring
    rw [heq, lt_abs] at hε
    rcases hε with h1 | h2
    · left; linarith
    · right; linarith
  have hcard_le : (S.card : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le Sp Sm)
  have hp := htail_one 1 (by norm_num)
  have hm := htail_one (-1) (by norm_num)
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  calc (S.card : ℝ) / ((2 : ℝ) ^ K)
      ≤ ((Sp.card : ℝ) + (Sm.card : ℝ)) / ((2 : ℝ) ^ K) := div_le_div_of_nonneg_right hcard_le h2K.le
    _ = (Sp.card : ℝ) / ((2 : ℝ) ^ K) + (Sm.card : ℝ) / ((2 : ℝ) ^ K) := add_div _ _ _
    _ ≤ 2 * Real.exp (-(lam ^ 2 * (N : ℝ)) / (2 * (l2Norm V) ^ 2)) := by linarith

end Audit.A8747
