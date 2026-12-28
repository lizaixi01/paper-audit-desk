import Mathlib
import Audit.A2710
import Audit.A2710s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s8

open scoped BigOperators
open scoped Classical
open Metric

private lemma a2710_kl_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · have hxz : x = 0 := hx0.symm
    subst x
    simpa using hy.le
  · have ht : 0 < x / y := div_pos hxpos hy
    have hlog_le : Real.log (x / y)⁻¹ ≤ (x / y)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hlog_le
    have hlog : 1 - (x / y)⁻¹ ≤ Real.log (x / y) := by linarith
    have hmul : (x / y) * (1 - (x / y)⁻¹) ≤ (x / y) * Real.log (x / y) :=
      mul_le_mul_of_nonneg_left hlog ht.le
    have hsimp : (x / y) * (1 - (x / y)⁻¹) = x / y - 1 := by
      field_simp [ne_of_gt ht, ne_of_gt hy]

    have hcore : 0 ≤ (x / y) * Real.log (x / y) - x / y + 1 := by linarith
    have hpos : 0 ≤ y * ((x / y) * Real.log (x / y) - x / y + 1) :=
      mul_nonneg hy.le hcore
    have heq : y * ((x / y) * Real.log (x / y) - x / y + 1) =
        x * Real.log (x / y) - x + y := by
      field_simp [ne_of_gt hy, ne_of_gt ht]

    rwa [← heq]

private lemma a2710_kl_ge_of_large {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hxy : y * Real.exp 2 ≤ x) :
    x ≤ x * Real.log (x / y) - x + y := by
  have hdiv : Real.exp 2 ≤ x / y := by
    rw [le_div_iff₀ hy]
    simpa [mul_comm] using hxy
  have hlog : 2 ≤ Real.log (x / y) := by
    have h := Real.log_le_log (Real.exp_pos 2) hdiv
    simpa [Real.log_exp] using h
  have hmul : x * 2 ≤ x * Real.log (x / y) :=
    mul_le_mul_of_nonneg_left hlog hx
  linarith

private lemma a2710_phi_ge_neg_one {x : ℝ} (hx : 0 ≤ x) :
    -1 ≤ x * (Real.log x - 1) := by
  have h := a2710_kl_nonneg hx (by norm_num : (0 : ℝ) < 1)
  have h' : 0 ≤ x * Real.log (x / 1) - x + 1 := h
  rw [div_one] at h'
  have heq : x * (Real.log x - 1) = x * Real.log x - x := by ring
  rw [heq]
  linarith

private lemma a2710_sum_const_fin (n : ℕ) (c : ℝ) :
    (∑ _i : Fin n, c) = (n : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma a2710_sum_neg_one_fin (n : ℕ) :
    (∑ _i : Fin n, (-1 : ℝ)) = -(n : ℝ) := by
  rw [a2710_sum_const_fin n (-1)]
  ring

private lemma a2710_sum_neg_nat_fin (n : ℕ) :
    (∑ _i : Fin n, (-(n : ℝ))) = -((n : ℝ) * (n : ℝ)) := by
  rw [a2710_sum_const_fin n (-(n : ℝ))]
  ring

private lemma a2710_continuousOn_kl (y : ℝ) (hy : 0 < y) :
    ContinuousOn (fun x : ℝ => x * Real.log (x / y) - x + y) (Set.Ici 0) := by
  have hfun : ∀ x ∈ Set.Ici (0 : ℝ),
      x * Real.log (x / y) - x + y =
        x * Real.log x - Real.log y * x - x + y := by
    intro x hx
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with hx0 | hxpos
    · have hxz : x = 0 := hx0.symm
      subst x
      simp
    · rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hy)]
      ring
  have hcont : ContinuousOn (fun x : ℝ => x * Real.log x - Real.log y * x - x + y)
      (Set.Ici 0) := by
    have h1 : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ici 0) :=
      Real.continuous_mul_log.continuousOn
    have h2 : ContinuousOn (fun x : ℝ => Real.log y * x) (Set.Ici 0) :=
      ((continuous_const : Continuous (fun _ : ℝ => Real.log y)).mul
        (continuous_id : Continuous fun x : ℝ => x)).continuousOn
    have h3 : ContinuousOn (fun x : ℝ => x) (Set.Ici 0) :=
      (continuous_id : Continuous fun x : ℝ => x).continuousOn
    have h4 : ContinuousOn (fun _ : ℝ => y) (Set.Ici 0) :=
      (continuous_const : Continuous (fun _ : ℝ => y)).continuousOn
    exact ((h1.sub h2).sub h3).add h4
  refine hcont.congr ?_
  intro x hx
  exact hfun x hx

private lemma a2710_continuous_coord {n : ℕ} (i j : Fin n) :
    Continuous (fun X : Fin n → Fin n → ℝ => X i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma a2710_continuous_rowSum {n : ℕ} (i : Fin n) :
    Continuous (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotRowSums X i) := by
  have h := continuous_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ => a2710_continuous_coord i j)
  simpa [Audit.A2710s8.uotRowSums] using h

private lemma a2710_continuous_colSum {n : ℕ} (j : Fin n) :
    Continuous (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotColSums X j) := by
  have h := continuous_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => a2710_continuous_coord i j)
  simpa [Audit.A2710s8.uotColSums] using h

private lemma a2710_rowSum_nonneg {n : ℕ} {X : Fin n → Fin n → ℝ}
    (hX : Audit.A2710s8.uotNonneg X) (i : Fin n) :
    0 ≤ Audit.A2710s8.uotRowSums X i := by
  unfold Audit.A2710s8.uotRowSums
  exact Finset.sum_nonneg (fun j _ => hX i j)

private lemma a2710_colSum_nonneg {n : ℕ} {X : Fin n → Fin n → ℝ}
    (hX : Audit.A2710s8.uotNonneg X) (j : Fin n) :
    0 ≤ Audit.A2710s8.uotColSums X j := by
  unfold Audit.A2710s8.uotColSums
  exact Finset.sum_nonneg (fun i _ => hX i j)

private lemma a2710_continuousOn_kl_rows {n : ℕ} (A : Fin n → ℝ) (hA : ∀ i, 0 < A i) :
    ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      Audit.A2710s8.uotKL (Audit.A2710s8.uotRowSums X) A)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} := by
  have hterm : ∀ i : Fin n, ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      Audit.A2710s8.uotRowSums X i *
        Real.log (Audit.A2710s8.uotRowSums X i / A i) -
        Audit.A2710s8.uotRowSums X i + A i)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} := by
    intro i
    have hcomp := (a2710_continuousOn_kl (A i) (hA i)).comp
      ((a2710_continuous_rowSum i).continuousOn (s := {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}))
      (by intro X hX; exact a2710_rowSum_nonneg hX i)
    exact hcomp
  have hsum := continuousOn_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => hterm i)
  simpa [Audit.A2710s8.uotKL] using hsum

private lemma a2710_continuousOn_kl_cols {n : ℕ} (B : Fin n → ℝ) (hB : ∀ j, 0 < B j) :
    ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      Audit.A2710s8.uotKL (Audit.A2710s8.uotColSums X) B)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} := by
  have hterm : ∀ j : Fin n, ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      Audit.A2710s8.uotColSums X j *
        Real.log (Audit.A2710s8.uotColSums X j / B j) -
        Audit.A2710s8.uotColSums X j + B j)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} := by
    intro j
    have hcomp := (a2710_continuousOn_kl (B j) (hB j)).comp
      ((a2710_continuous_colSum j).continuousOn (s := {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}))
      (by intro X hX; exact a2710_colSum_nonneg hX j)
    exact hcomp
  have hsum := continuousOn_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ => hterm j)
  simpa [Audit.A2710s8.uotKL] using hsum

private lemma a2710_continuous_inner {n : ℕ} (C : Fin n → Fin n → ℝ) :
    Continuous (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotInner C X) := by
  have hrow : ∀ i : Fin n, Continuous (fun X : Fin n → Fin n → ℝ =>
      ∑ j : Fin n, C i j * X i j) := by
    intro i
    have h := continuous_finsetSum (Finset.univ : Finset (Fin n))
      (fun j _ =>
        (continuous_const : Continuous (fun _ : Fin n → Fin n → ℝ => C i j)).mul
          (a2710_continuous_coord i j))
    simpa using h
  have h := continuous_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => hrow i)
  simpa [Audit.A2710s8.uotInner] using h

private lemma a2710_continuous_entropy {n : ℕ} :
    Continuous (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotEntropy X) := by
  have hterm : Continuous (fun t : ℝ => t * (Real.log t - 1)) := by
    have h : (fun t : ℝ => t * (Real.log t - 1)) = fun t : ℝ => t * Real.log t - t := by
      funext t
      ring
    rw [h]
    exact Real.continuous_mul_log.sub (continuous_id : Continuous fun t : ℝ => t)
  have hrow : ∀ i : Fin n, Continuous (fun X : Fin n → Fin n → ℝ =>
      ∑ j : Fin n, X i j * (Real.log (X i j) - 1)) := by
    intro i
    have h := continuous_finsetSum (Finset.univ : Finset (Fin n))
      (fun j _ => hterm.comp (a2710_continuous_coord i j))
    simpa using h
  have h := continuous_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => hrow i)
  simpa [Audit.A2710s8.uotEntropy] using h.neg

private lemma a2710_continuousOn_F {n : ℕ} (C : Fin n → Fin n → ℝ)
    (A B : Fin n → ℝ) (τ : ℝ) (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) :
    ContinuousOn (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotF C A B τ X)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} := by
  unfold Audit.A2710s8.uotF
  have hinner : ContinuousOn (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotInner C X)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (a2710_continuous_inner C).continuousOn
  have hklr := a2710_continuousOn_kl_rows A hA
  have hklc := a2710_continuousOn_kl_cols B hB
  have hmulr : ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotRowSums X) A)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (continuousOn_const : ContinuousOn (fun _ : Fin n → Fin n → ℝ => τ)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}).mul hklr
  have hmulc : ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotColSums X) B)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (continuousOn_const : ContinuousOn (fun _ : Fin n → Fin n → ℝ => τ)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}).mul hklc
  exact (hinner.add hmulr).add hmulc

private lemma a2710_continuousOn_G {n : ℕ} (C : Fin n → Fin n → ℝ)
    (A B : Fin n → ℝ) (η τ : ℝ) (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) :
    ContinuousOn (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotG C A B η τ X)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} := by
  unfold Audit.A2710s8.uotG
  have hinner : ContinuousOn (fun X : Fin n → Fin n → ℝ => Audit.A2710s8.uotInner C X)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (a2710_continuous_inner C).continuousOn
  have hent : ContinuousOn (fun X : Fin n → Fin n → ℝ => η * Audit.A2710s8.uotEntropy X)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (continuousOn_const : ContinuousOn (fun _ : Fin n → Fin n → ℝ => η)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}).mul
      (a2710_continuous_entropy (n := n)).continuousOn
  have hklr := a2710_continuousOn_kl_rows A hA
  have hklc := a2710_continuousOn_kl_cols B hB
  have hmulr : ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotRowSums X) A)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (continuousOn_const : ContinuousOn (fun _ : Fin n → Fin n → ℝ => τ)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}).mul hklr
  have hmulc : ContinuousOn (fun X : Fin n → Fin n → ℝ =>
      τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotColSums X) B)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    (continuousOn_const : ContinuousOn (fun _ : Fin n → Fin n → ℝ => τ)
      {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X}).mul hklc
  exact ((hinner.sub hent).add hmulr).add hmulc

private lemma a2710_inner_nonneg {n : ℕ} {C X : Fin n → Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hX : Audit.A2710s8.uotNonneg X) :
    0 ≤ Audit.A2710s8.uotInner C X := by
  unfold Audit.A2710s8.uotInner
  exact Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hC i j) (hX i j)))

private lemma a2710_kl_nonneg_vec {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    0 ≤ Audit.A2710s8.uotKL x y := by
  unfold Audit.A2710s8.uotKL
  exact Finset.sum_nonneg (fun i _ => a2710_kl_nonneg (hx i) (hy i))

private lemma a2710_uotF_zero {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (τ : ℝ) :
    Audit.A2710s8.uotF C A B τ 0 =
      τ * (Audit.A2710s8.uotVecSum A + Audit.A2710s8.uotVecSum B) := by
  simp [Audit.A2710s8.uotF, Audit.A2710s8.uotInner, Audit.A2710s8.uotKL,
    Audit.A2710s8.uotRowSums, Audit.A2710s8.uotColSums, Audit.A2710s8.uotVecSum]
  ring

private lemma a2710_uotG_ge_F_sub {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ)
    (η τ : ℝ) (hη : 0 ≤ η) {X : Fin n → Fin n → ℝ}
    (hX : Audit.A2710s8.uotNonneg X) :
    Audit.A2710s8.uotF C A B τ X - η * (n : ℝ) ^ 2 ≤
      Audit.A2710s8.uotG C A B η τ X := by
  have hterm : ∀ i j : Fin n, -1 ≤ X i j * (Real.log (X i j) - 1) :=
    fun i j => a2710_phi_ge_neg_one (hX i j)
  have hinner : ∀ i : Fin n, -(n : ℝ) ≤
      ∑ j : Fin n, X i j * (Real.log (X i j) - 1) := by
    intro i
    have h : (∑ j : Fin n, (-1 : ℝ)) ≤
        ∑ j : Fin n, X i j * (Real.log (X i j) - 1) :=
      Finset.sum_le_sum (fun j _ => hterm i j)
    rwa [a2710_sum_neg_one_fin n] at h
  have hsum : -((n : ℝ) * (n : ℝ)) ≤
      ∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1) := by
    have h : (∑ i : Fin n, (-(n : ℝ))) ≤
        ∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1) :=
      Finset.sum_le_sum (fun i _ => hinner i)
    rwa [a2710_sum_neg_nat_fin n] at h
  have hsum' : -((n : ℝ) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1) := by
    have hpow : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := by ring
    rw [hpow]; exact hsum
  have hG_eq : Audit.A2710s8.uotG C A B η τ X =
      Audit.A2710s8.uotF C A B τ X +
        η * (∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1)) := by
    unfold Audit.A2710s8.uotG Audit.A2710s8.uotF Audit.A2710s8.uotEntropy
    ring
  rw [hG_eq]
  have hmul : η * (-((n : ℝ) ^ 2)) ≤
      η * (∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1)) :=
    mul_le_mul_of_nonneg_left hsum' hη
  nlinarith

private lemma a2710_norm_le_totalMass {n : ℕ} {X : Fin n → Fin n → ℝ}
    (hX : Audit.A2710s8.uotNonneg X) :
    ‖X‖ ≤ Audit.A2710s8.uotTotalMass X := by
  have htot_nonneg : 0 ≤ Audit.A2710s8.uotTotalMass X := by
    unfold Audit.A2710s8.uotTotalMass
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hX i j))
  rw [pi_norm_le_iff_of_nonneg htot_nonneg]
  intro i
  have hrow_nonneg : 0 ≤ Audit.A2710s8.uotRowSums X i := a2710_rowSum_nonneg hX i
  have hinner : ‖X i‖ ≤ Audit.A2710s8.uotRowSums X i := by
    rw [pi_norm_le_iff_of_nonneg hrow_nonneg]
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hX i j)]
    change X i j ≤ ∑ k : Fin n, X i k
    exact Finset.single_le_sum (fun k _ => hX i k) (Finset.mem_univ j)
  have hrow_le_tot : Audit.A2710s8.uotRowSums X i ≤ Audit.A2710s8.uotTotalMass X := by
    have h : Audit.A2710s8.uotRowSums X i ≤
        ∑ k : Fin n, Audit.A2710s8.uotRowSums X k :=
      Finset.single_le_sum (fun k _ => a2710_rowSum_nonneg hX k) (Finset.mem_univ i)
    simpa [Audit.A2710s8.uotTotalMass, Audit.A2710s8.uotRowSums] using h
  exact le_trans hinner hrow_le_tot

private lemma a2710_exists_min_on_nonneg {n : ℕ}
    (h : (Fin n → Fin n → ℝ) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hcont : ContinuousOn h {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X})
    (hbound : ∀ X : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg X → h X ≤ h 0 → ‖X‖ ≤ R) :
    ∃ X : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg X ∧
      ∀ Y : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg Y → h X ≤ h Y := by
  let S : Set (Fin n → Fin n → ℝ) := {X | Audit.A2710s8.uotNonneg X}
  have hSclosed : IsClosed S := by
    have hset : S = ⋂ i : Fin n, ⋂ j : Fin n,
        {X : Fin n → Fin n → ℝ | 0 ≤ X i j} := by
      ext X
      simp [S, Audit.A2710s8.uotNonneg]
    rw [hset]
    refine isClosed_iInter (fun i => isClosed_iInter (fun j => ?_))
    exact isClosed_le
      (continuous_const : Continuous (fun _ : Fin n → Fin n → ℝ => (0 : ℝ)))
      (a2710_continuous_coord i j)
  let K : Set (Fin n → Fin n → ℝ) := Metric.closedBall (0 : Fin n → Fin n → ℝ) R ∩ S
  have hKcompact : IsCompact K := by
    exact (isCompact_closedBall (0 : Fin n → Fin n → ℝ) R).inter_right hSclosed
  have hKne : K.Nonempty := by
    refine ⟨0, ?_⟩
    constructor
    · rw [Metric.mem_closedBall]
      simpa using hR
    · change Audit.A2710s8.uotNonneg (0 : Fin n → Fin n → ℝ)
      intro i j
      exact le_refl 0
  have hcontK : ContinuousOn h K := hcont.mono (fun X hX => hX.2)
  obtain ⟨x, hxK, hxmin⟩ := hKcompact.exists_isMinOn hKne hcontK
  have hxS : Audit.A2710s8.uotNonneg x := hxK.2
  refine ⟨x, hxS, ?_⟩
  intro Y hY
  by_cases hYK : Y ∈ K
  · exact hxmin hYK
  · have hYnorm : R < ‖Y‖ := by
      by_contra hle
      have hle' : ‖Y‖ ≤ R := le_of_not_gt hle
      exact hYK ⟨by rw [Metric.mem_closedBall]; simpa using hle', hY⟩
    have hYgt : h 0 < h Y := by
      by_contra hle
      have hle' : h Y ≤ h 0 := le_of_not_gt hle
      have hnorm := hbound Y hY hle'
      linarith
    have h0K : (0 : Fin n → Fin n → ℝ) ∈ K := by
      constructor
      · rw [Metric.mem_closedBall]
        simpa using hR
      · change Audit.A2710s8.uotNonneg (0 : Fin n → Fin n → ℝ)
        intro i j
        exact le_refl 0
    have hxle0 : h x ≤ h 0 := hxmin h0K
    linarith

private lemma a2710_F_norm_bound {n : ℕ} (hn : 2 ≤ n)
    (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (τ : ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hC : ∀ i j, 0 ≤ C i j) (hτ : 0 < τ)
    (X : Fin n → Fin n → ℝ) (hX : Audit.A2710s8.uotNonneg X) (Bnd : ℝ)
    (hle : Audit.A2710s8.uotF C A B τ X ≤ Bnd) :
    ‖X‖ ≤ (n : ℝ) * max ((∑ i : Fin n, A i) * Real.exp 2) (Bnd / τ) := by
  let SA : ℝ := ∑ i : Fin n, A i
  let M : ℝ := max (SA * Real.exp 2) (Bnd / τ)
  have hinner_nonneg : 0 ≤ Audit.A2710s8.uotInner C X :=
    a2710_inner_nonneg hC hX
  have hklc_nonneg : 0 ≤ Audit.A2710s8.uotKL (Audit.A2710s8.uotColSums X) B :=
    a2710_kl_nonneg_vec (fun k => a2710_colSum_nonneg hX k) hB
  have hrow_le_M : ∀ i : Fin n, Audit.A2710s8.uotRowSums X i ≤ M := by
    intro i
    let ri : ℝ := Audit.A2710s8.uotRowSums X i
    have hri_nonneg : 0 ≤ ri := a2710_rowSum_nonneg hX i
    have hrow_i_le_sum : ri * Real.log (ri / A i) - ri + A i ≤
        Audit.A2710s8.uotKL (Audit.A2710s8.uotRowSums X) A := by
      have h : Audit.A2710s8.uotRowSums X i *
            Real.log (Audit.A2710s8.uotRowSums X i / A i) -
            Audit.A2710s8.uotRowSums X i + A i ≤
          ∑ k : Fin n, (Audit.A2710s8.uotRowSums X k *
            Real.log (Audit.A2710s8.uotRowSums X k / A k) -
            Audit.A2710s8.uotRowSums X k + A k) :=
        Finset.single_le_sum (fun k _ =>
          a2710_kl_nonneg (a2710_rowSum_nonneg hX k) (hA k)) (Finset.mem_univ i)
      dsimp [ri]
      simpa [Audit.A2710s8.uotKL] using h
    have hmul_le : τ * (ri * Real.log (ri / A i) - ri + A i) ≤
        Audit.A2710s8.uotF C A B τ X := by
      have h1 : τ * (ri * Real.log (ri / A i) - ri + A i) ≤
          τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotRowSums X) A :=
        mul_le_mul_of_nonneg_left hrow_i_le_sum (le_of_lt hτ)
      have h2 : τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotRowSums X) A ≤
          Audit.A2710s8.uotF C A B τ X := by
        unfold Audit.A2710s8.uotF
        have h3 : 0 ≤ τ * Audit.A2710s8.uotKL (Audit.A2710s8.uotColSums X) B :=
          mul_nonneg (le_of_lt hτ) hklc_nonneg
        linarith
      exact le_trans h1 h2
    have hKL_le : ri * Real.log (ri / A i) - ri + A i ≤ Bnd / τ := by
      have hdiv : ri * Real.log (ri / A i) - ri + A i ≤
          Audit.A2710s8.uotF C A B τ X / τ := by
        rw [le_div_iff₀ hτ]
        have hm := hmul_le
        rw [mul_comm τ (ri * Real.log (ri / A i) - ri + A i)] at hm
        exact hm
      exact le_trans hdiv (div_le_div_of_nonneg_right hle (le_of_lt hτ))
    have hAi_le_SA : A i ≤ SA := by
      dsimp [SA]
      exact Finset.single_le_sum (fun k _ => le_of_lt (hA k)) (Finset.mem_univ i)
    have hAi_e2_le_M : A i * Real.exp 2 ≤ M := by
      have h : A i * Real.exp 2 ≤ SA * Real.exp 2 :=
        mul_le_mul_of_nonneg_right hAi_le_SA (le_of_lt (Real.exp_pos 2))
      exact le_trans h (le_max_left _ _)
    by_cases hlarge : A i * Real.exp 2 ≤ ri
    · have hle_KL : ri ≤ ri * Real.log (ri / A i) - ri + A i :=
        a2710_kl_ge_of_large hri_nonneg (hA i) hlarge
      have hle_Bnd : ri ≤ Bnd / τ := le_trans hle_KL hKL_le
      exact le_trans hle_Bnd (le_max_right _ _)
    · have hlt : ri < A i * Real.exp 2 := lt_of_not_ge hlarge
      exact le_trans (le_of_lt hlt) hAi_e2_le_M
  have htot_le : Audit.A2710s8.uotTotalMass X ≤ (n : ℝ) * M := by
    have hsum : (∑ i : Fin n, Audit.A2710s8.uotRowSums X i) ≤ (n : ℝ) * M := by
      have h1 : (∑ i : Fin n, Audit.A2710s8.uotRowSums X i) ≤ ∑ i : Fin n, M :=
        Finset.sum_le_sum (fun i _ => hrow_le_M i)
      rw [a2710_sum_const_fin n M] at h1
      exact h1
    simpa [Audit.A2710s8.uotTotalMass, Audit.A2710s8.uotRowSums] using hsum
  have hnorm := a2710_norm_le_totalMass hX
  exact le_trans hnorm htot_le

private lemma a2710_exists_minF {n : ℕ} (hn : 2 ≤ n)
    (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (τ : ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hC : ∀ i j, 0 ≤ C i j) (hτ : 0 < τ) :
    ∃ X : Fin n → Fin n → ℝ, Audit.A2710s8.uotIsMinF C A B τ X := by
  let f : (Fin n → Fin n → ℝ) → ℝ := fun X => Audit.A2710s8.uotF C A B τ X
  let R : ℝ := (n : ℝ) * max ((∑ i : Fin n, A i) * Real.exp 2)
    (Audit.A2710s8.uotF C A B τ 0 / τ)
  have hSA : 0 ≤ ∑ i : Fin n, A i :=
    Finset.sum_nonneg (fun i _ => le_of_lt (hA i))
  have hF0 : 0 ≤ Audit.A2710s8.uotF C A B τ 0 := by
    rw [a2710_uotF_zero C A B τ]
    have hSB : 0 ≤ ∑ j : Fin n, B j :=
      Finset.sum_nonneg (fun j _ => le_of_lt (hB j))
    exact mul_nonneg (le_of_lt hτ) (add_nonneg hSA hSB)
  have hR : 0 ≤ R := by
    dsimp [R]
    have hM : 0 ≤ max ((∑ i : Fin n, A i) * Real.exp 2)
        (Audit.A2710s8.uotF C A B τ 0 / τ) :=
      le_trans (mul_nonneg hSA (le_of_lt (Real.exp_pos 2))) (le_max_left _ _)
    exact mul_nonneg (Nat.cast_nonneg n) hM
  have hcont : ContinuousOn f {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    a2710_continuousOn_F C A B τ hA hB
  have hbound : ∀ X : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg X →
      f X ≤ f 0 → ‖X‖ ≤ R := by
    intro X hX hle
    exact a2710_F_norm_bound hn C A B τ hA hB hC hτ X hX
      (Audit.A2710s8.uotF C A B τ 0) hle
  obtain ⟨X, hXnonneg, hmin⟩ := a2710_exists_min_on_nonneg f R hR hcont hbound
  refine ⟨X, ?_⟩
  change Audit.A2710s8.uotNonneg X ∧
    ∀ Y : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg Y →
      Audit.A2710s8.uotF C A B τ X ≤ Audit.A2710s8.uotF C A B τ Y
  exact ⟨hXnonneg, fun Y hY => hmin Y hY⟩

private lemma a2710_exists_minG {n : ℕ} (hn : 2 ≤ n)
    (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (η τ : ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hC : ∀ i j, 0 ≤ C i j) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ X : Fin n → Fin n → ℝ, Audit.A2710s8.uotIsMinG C A B η τ X := by
  let g : (Fin n → Fin n → ℝ) → ℝ := fun X => Audit.A2710s8.uotG C A B η τ X
  let R : ℝ := (n : ℝ) * max ((∑ i : Fin n, A i) * Real.exp 2)
    ((Audit.A2710s8.uotG C A B η τ 0 + η * (n : ℝ) ^ 2) / τ)
  have hSA : 0 ≤ ∑ i : Fin n, A i :=
    Finset.sum_nonneg (fun i _ => le_of_lt (hA i))
  have hR : 0 ≤ R := by
    dsimp [R]
    have hM : 0 ≤ max ((∑ i : Fin n, A i) * Real.exp 2)
        ((Audit.A2710s8.uotG C A B η τ 0 + η * (n : ℝ) ^ 2) / τ) :=
      le_trans (mul_nonneg hSA (le_of_lt (Real.exp_pos 2))) (le_max_left _ _)
    exact mul_nonneg (Nat.cast_nonneg n) hM
  have hcont : ContinuousOn g {X : Fin n → Fin n → ℝ | Audit.A2710s8.uotNonneg X} :=
    a2710_continuousOn_G C A B η τ hA hB
  have hbound : ∀ X : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg X →
      g X ≤ g 0 → ‖X‖ ≤ R := by
    intro X hX hle
    have hFG : Audit.A2710s8.uotF C A B τ X - η * (n : ℝ) ^ 2 ≤ g X :=
      a2710_uotG_ge_F_sub C A B η τ (le_of_lt hη) hX
    have hFle : Audit.A2710s8.uotF C A B τ X ≤ g 0 + η * (n : ℝ) ^ 2 := by
      linarith
    exact a2710_F_norm_bound hn C A B τ hA hB hC hτ X hX
      (g 0 + η * (n : ℝ) ^ 2) hFle
  obtain ⟨X, hXnonneg, hmin⟩ := a2710_exists_min_on_nonneg g R hR hcont hbound
  refine ⟨X, ?_⟩
  change Audit.A2710s8.uotNonneg X ∧
    ∀ Y : Fin n → Fin n → ℝ, Audit.A2710s8.uotNonneg Y →
      Audit.A2710s8.uotG C A B η τ X ≤ Audit.A2710s8.uotG C A B η τ Y
  exact ⟨hXnonneg, fun Y hY => hmin Y hY⟩

private lemma a2710_UH_eq_uotEntropy {n : ℕ} (X : Audit.A2710.UPlan n) :
    Audit.A2710.UH X = Audit.A2710s8.uotEntropy X := rfl

private lemma a2710_Uf_eq_uotF {n : ℕ} (P : Audit.A2710.UData n) (X : Audit.A2710.UPlan n) :
    Audit.A2710.Uf P X =
      Audit.A2710s8.uotF P.cost P.a P.b P.τ X := rfl

private lemma a2710_Ug_eq_uotG {n : ℕ} (P : Audit.A2710.UData n) (η : ℝ)
    (X : Audit.A2710.UPlan n) :
    Audit.A2710.Ug P η X =
      Audit.A2710s8.uotG P.cost P.a P.b η P.τ X := by
  have hf := a2710_Uf_eq_uotF P X
  have hH := a2710_UH_eq_uotEntropy X
  unfold Audit.A2710.Ug
  rw [hf, hH]
  unfold Audit.A2710s8.uotG Audit.A2710s8.uotF
  ring

private lemma a2710_Umin_G_to_isMinG {n : ℕ} (P : Audit.A2710.UData n) (η : ℝ)
    (X : Audit.A2710.UPlan n)
    (hX : Audit.A2710.Umin (Audit.A2710.Ug P η) X) :
    Audit.A2710s8.uotIsMinG P.cost P.a P.b η P.τ X := by
  refine ⟨hX.1, ?_⟩
  intro Y hY
  have hle := hX.2 Y hY
  rw [a2710_Ug_eq_uotG P η X, a2710_Ug_eq_uotG P η Y] at hle
  exact hle

private lemma a2710_Umin_F_to_isMinF {n : ℕ} (P : Audit.A2710.UData n)
    (X : Audit.A2710.UPlan n)
    (hX : Audit.A2710.Umin (Audit.A2710.Uf P) X) :
    Audit.A2710s8.uotIsMinF P.cost P.a P.b P.τ X := by
  refine ⟨hX.1, ?_⟩
  intro Y hY
  have hle := hX.2 Y hY
  rw [a2710_Uf_eq_uotF P X, a2710_Uf_eq_uotF P Y] at hle
  exact hle

private lemma a2710_isMinG_to_Umin_G {n : ℕ} (P : Audit.A2710.UData n) (η : ℝ)
    (X : Audit.A2710.UPlan n)
    (hX : Audit.A2710s8.uotIsMinG P.cost P.a P.b η P.τ X) :
    Audit.A2710.Umin (Audit.A2710.Ug P η) X := by
  refine ⟨hX.1, ?_⟩
  intro Y hY
  have hle := hX.2 Y hY
  rw [← a2710_Ug_eq_uotG P η X, ← a2710_Ug_eq_uotG P η Y] at hle
  exact hle

private lemma a2710_isMinF_to_Umin_F {n : ℕ} (P : Audit.A2710.UData n)
    (X : Audit.A2710.UPlan n)
    (hX : Audit.A2710s8.uotIsMinF P.cost P.a P.b P.τ X) :
    Audit.A2710.Umin (Audit.A2710.Uf P) X := by
  refine ⟨hX.1, ?_⟩
  intro Y hY
  have hle := hX.2 Y hY
  rw [← a2710_Uf_eq_uotF P X, ← a2710_Uf_eq_uotF P Y] at hle
  exact hle

theorem solution : Audit.A2710.claim_8 ↔ Audit.A2710s8.claim_1 := by
  constructor
  · intro h8
    intro n hn A B C τ η hA hB hC hsumA hsumB hτ hη hbound Xstar Xhat hXstar hXhat
    let P : Audit.A2710.UData n :=
      { a := A, b := B, cost := C, τ := τ, size := hn, pa := hA, pb := hB, pc := hC, pt := hτ }
    have h8P := h8 n P η hη (by simpa [P] using hbound)
    have hXstarU : Audit.A2710.Umin (Audit.A2710.Ug P η) Xstar :=
      a2710_isMinG_to_Umin_G P η Xstar hXstar
    have hXhatU : Audit.A2710.Umin (Audit.A2710.Uf P) Xhat :=
      a2710_isMinF_to_Umin_F P Xhat hXhat
    have h1 := h8P.1 Xstar hXstarU
    have h2 := h8P.2 Xhat hXhatU
    constructor
    · have htot : Audit.A2710.Utot Xstar = Audit.A2710s8.uotTotalMass Xstar := rfl
      have hmass : Audit.A2710.UMass P =
          Audit.A2710s8.uotVecSum A + Audit.A2710s8.uotVecSum B := rfl
      simpa [htot, hmass] using h1
    · have htot : Audit.A2710.Utot Xhat = Audit.A2710s8.uotTotalMass Xhat := rfl
      have hmass : Audit.A2710.UMass P =
          Audit.A2710s8.uotVecSum A + Audit.A2710s8.uotVecSum B := rfl
      simpa [htot, hmass] using h2
  · intro h1
    intro m P η hη hbound
    have hmass : Audit.A2710.UMass P =
        Audit.A2710s8.uotVecSum P.a + Audit.A2710s8.uotVecSum P.b := rfl
    have hsumA : 0 < Audit.A2710s8.uotVecSum P.a := by
      unfold Audit.A2710s8.uotVecSum
      have hm0 : 0 < m := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) P.size
      exact Finset.sum_pos (fun i _ => P.pa i) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have hsumB : 0 < Audit.A2710s8.uotVecSum P.b := by
      unfold Audit.A2710s8.uotVecSum
      have hm0 : 0 < m := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) P.size
      exact Finset.sum_pos (fun j _ => P.pb j) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have h1P := h1 m P.size P.a P.b P.cost P.τ η P.pa P.pb P.pc hsumA hsumB P.pt hη hbound
    obtain ⟨Xhat0, hXhat0⟩ :=
      a2710_exists_minF P.size P.cost P.a P.b P.τ P.pa P.pb P.pc P.pt
    obtain ⟨Xstar0, hXstar0⟩ :=
      a2710_exists_minG P.size P.cost P.a P.b η P.τ P.pa P.pb P.pc P.pt hη
    constructor
    · intro X hX
      have hXG : Audit.A2710s8.uotIsMinG P.cost P.a P.b η P.τ X :=
        a2710_Umin_G_to_isMinG P η X hX
      have h := (h1P X Xhat0 hXG hXhat0).1
      have htot : Audit.A2710.Utot X = Audit.A2710s8.uotTotalMass X := rfl
      simpa [htot, hmass] using h
    · intro Y hY
      have hYF : Audit.A2710s8.uotIsMinF P.cost P.a P.b P.τ Y :=
        a2710_Umin_F_to_isMinF P Y hY
      have h := (h1P Xstar0 Y hXstar0 hYF).2
      have htot : Audit.A2710.Utot Y = Audit.A2710s8.uotTotalMass Y := rfl
      simpa [htot, hmass] using h

end Sub.S2710s8
