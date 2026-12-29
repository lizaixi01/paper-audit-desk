import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10678

open Finset Real

abbrev Vec55 (N : ℕ) := Fin N → ℝ

noncomputable def mass55 {N : ℕ} (x : Vec55 N) : ℝ := ∑ i, |x i|
noncomputable def sq55 {N : ℕ} (x : Vec55 N) : ℝ := ∑ i, (x i)^2
noncomputable def dot55 {N : ℕ} (x y : Vec55 N) : ℝ := ∑ i, x i * y i
noncomputable def supp55 {N : ℕ} (x : Vec55 N) : Finset (Fin N) :=
  univ.filter fun i => x i ≠ 0
noncomputable def tail55 {N : ℕ} (x : Vec55 N) (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ Sᶜ, |x i|

-- The two-sided uniform uncertainty inequality on all sparse inputs.
def restricted55 {N M : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (c : ℝ) (m : ℕ) : Prop :=
  ∀ x : Vec55 N, (supp55 x).card ≤ m →
    c * sq55 x ≤ 2 * sq55 (F x) ∧ 2 * sq55 (F x) ≤ 3 * c * sq55 x

noncomputable def qform55 {N M : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (c : ℝ)
    (x : Vec55 N) : ℝ := c * sq55 x - 2 * sq55 (F x)

noncomputable def atom55 {N : ℕ} (h : Vec55 N) (i : Fin N) : Vec55 N :=
  fun k => if k = i then (if h i < 0 then -mass55 h else mass55 h) else 0

-- A permutation of the coordinates, strongest first (zero-based rank).
def decay55 {N : ℕ} (p R : ℝ) (f : Vec55 N) : Prop :=
  (p = 1 ∧ mass55 f ≤ R) ∨
  (p < 1 ∧ ∃ σ : Equiv.Perm (Fin N), ∀ j : Fin N,
     |f (σ j)| ≤ R * ((j.val : ℝ) + 1) ^ (-(1 / p)))

noncomputable def coeff55 (p : ℝ) : ℝ := if p = 1 then 1 else 1 + 1 / (1 / p - 1)


theorem atomMean55 {N : ℕ} (h : Vec55 N) :
    (∑ i, |h i| • atom55 h i) = mass55 h • h := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · by_cases hk : h k < 0
    · simp [atom55, hk, abs_of_neg hk, mul_comm]
    · simp [atom55, hk, abs_of_nonneg (le_of_not_gt hk), mul_comm]
  · intro i _ hi
    simp [atom55, Ne.symm hi]

theorem atomSq55 {N : ℕ} (h : Vec55 N) (i : Fin N) :
    sq55 (atom55 h i) = (mass55 h)^2 := by
  unfold sq55
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · by_cases hi : h i < 0 <;> simp [atom55, hi]
  · intro k _ hk
    simp [atom55, hk]

theorem atomSupp55 {N : ℕ} (h : Vec55 N) (i : Fin N) :
    (supp55 (atom55 h i)).card ≤ 1 := by
  have hs : supp55 (atom55 h i) ⊆ {i} := by
    intro k hk
    apply Finset.mem_singleton.mpr
    by_contra hki
    exact (Finset.mem_filter.mp hk).2 (by simp [atom55, hki])
  exact (Finset.card_le_card hs).trans_eq (Finset.card_singleton i)

theorem addSupp55 {N : ℕ} (z h : Vec55 N) (i : Fin N) :
    (supp55 (z + atom55 h i)).card ≤ (supp55 z).card + 1 := by
  apply le_trans _ (Finset.card_insert_le i (supp55 z))
  apply Finset.card_le_card
  intro k hk
  apply Finset.mem_insert.mpr
  by_cases hki : k = i
  · exact Or.inl hki
  · right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    simpa [atom55, hki] using (Finset.mem_filter.mp hk).2


noncomputable def dotLinCross55 {N : ℕ} (z : Vec55 N) : Vec55 N →ₗ[ℝ] ℝ where
  toFun x := dot55 x z
  map_add' x y := by
    simp only [dot55, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    change dot55 (a • x) z = a * dot55 x z
    simp only [dot55, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem weightMapCross55 {N : ℕ} (L : Vec55 N →ₗ[ℝ] ℝ) (h : Vec55 N)
    (ha : (∑ i, |h i| • atom55 h i) = mass55 h • h) :
    (∑ i, |h i| * L (atom55 h i)) = mass55 h * L h := by
  have e := congrArg L ha
  simpa only [map_sum, map_smul, smul_eq_mul] using e

theorem sqAddCross55 {N : ℕ} (x y : Vec55 N) :
    sq55 (x + y) = sq55 x + 2 * dot55 y x + sq55 y := by
  simp only [sq55, dot55, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cross55 {N M : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (c : ℝ) (z h : Vec55 N)
    (ker : F h = 0) (ha : (∑ i, |h i| • atom55 h i) = mass55 h • h) :
    (∑ i, |h i| * qform55 F c (z + atom55 h i)) =
      mass55 h * (qform55 F c z + 2 * c * dot55 z h) +
        ∑ i, |h i| * qform55 F c (atom55 h i) := by
  let D := dotLinCross55 z
  let E := (dotLinCross55 (F z)).comp F
  have eker : E h = 0 := by
    change (dotLinCross55 (F z)) (F h) = 0
    rw [ker, map_zero]
  have edot : D h = dot55 z h := by
    change dot55 h z = dot55 z h
    unfold dot55
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  calc
    _ = ∑ i, (|h i| * qform55 F c z + 2 * c * (|h i| * D (atom55 h i)) -
          4 * (|h i| * E (atom55 h i)) + |h i| * qform55 F c (atom55 h i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change _ = |h i| * qform55 F c z + 2 * c * (|h i| * dot55 (atom55 h i) z) -
          4 * (|h i| * dot55 (F (atom55 h i)) (F z)) + |h i| * qform55 F c (atom55 h i)
      unfold qform55
      rw [map_add, sqAddCross55, sqAddCross55]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
          weightMapCross55 D h ha, weightMapCross55 E h ha, eker, edot]
      unfold mass55
      ring

theorem dotCross55 {N : ℕ} (z h : Vec55 N)
    (ha : (∑ i, |h i| • atom55 h i) = mass55 h • h) :
    (∑ i, |h i| * dot55 (z + atom55 h i) h) = mass55 h * (dot55 z h + sq55 h) := by
  let D := dotLinCross55 h
  have esq : D h = sq55 h := by
    change dot55 h h = sq55 h
    simp only [dot55, sq55, pow_two]
  calc
    _ = ∑ i, (|h i| * dot55 z h + |h i| * D (atom55 h i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change |h i| * D (z + atom55 h i) = |h i| * D z + |h i| * D (atom55 h i)
      rw [map_add, mul_add]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, weightMapCross55 D h ha, esq, mul_add]
      rfl


-- A finite-sum version of the coordinate averaging argument of
-- Lecué and Mendelson, Sparse recovery under weak moment assumptions,
-- Lemma 2.7. Induction uses unnormalized weights |h i|. No probability
-- assumptions or sampling oracle enter this deterministic lemma.
theorem average55 {N M m : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (c : ℝ)
    (R : restricted55 F c m) (h : Vec55 N) (ker : F h = 0) (hm : 0 < mass55 h)
    (j : ℕ) (z : Vec55 N) (sz : (supp55 z).card + j ≤ m) :
    qform55 F c z + 2 * (j : ℝ) * c * dot55 z h +
      (j : ℝ) * (j - 1 : ℝ) * c * sq55 h ≤ 2 * (j : ℝ) * c * (mass55 h)^2 := by
  induction j generalizing z with
  | zero =>
    have hz := (R z (by omega)).1
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, qform55]
    exact sub_nonpos.mpr hz
  | succ j ih =>
    have atomlb (i : Fin N) :
        -(2*c*(mass55 h)^2) ≤ qform55 F c (atom55 h i) := by
      have hi := (R (atom55 h i) ((atomSupp55 h i).trans (by omega))).2
      unfold qform55
      rw [atomSq55] at hi ⊢
      linarith only [hi]
    have lower : mass55 h * (-(2*c*(mass55 h)^2)) ≤
        ∑ i, |h i| * qform55 F c (atom55 h i) := by
      change (∑ i, |h i|) * _ ≤ _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (atomlb i) (abs_nonneg _)
    let T := 2 * (j : ℝ) * c
    let W := (j : ℝ) * (j - 1 : ℝ) * c * sq55 h
    let D := 2 * (j : ℝ) * c * (mass55 h)^2
    have weighted :
        (∑ i, |h i| * qform55 F c (z + atom55 h i)) +
        T * (∑ i, |h i| * dot55 (z + atom55 h i) h) +
        mass55 h * W ≤ mass55 h * D := by
      change _ + _ + (∑ i, |h i|) * W ≤ (∑ i, |h i|) * D
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hs := addSupp55 z h i
      have hi := mul_le_mul_of_nonneg_left (ih (z + atom55 h i) (by omega))
        (abs_nonneg (h i))
      unfold T W D
      linarith only [hi]
    rw [cross55 F c z h ker (atomMean55 h), dotCross55 z h (atomMean55 h)] at weighted
    apply (mul_le_mul_iff_of_pos_left hm).mp
    rw [Nat.cast_succ]
    unfold T W D at weighted
    linarith only [weighted,lower]

theorem kernel55 {N M s : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (c : ℝ)
    (hc : 0 < c) (R : restricted55 F c (32*s+1)) (h : Vec55 N) (ker : F h = 0) :
    32 * (s:ℝ) * sq55 h ≤ 2 * (mass55 h)^2 := by
  by_cases hz : h = 0
  · simp [hz, sq55, mass55]
  have hm : 0 < mass55 h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩
  have sz : (supp55 (0 : Vec55 N)).card + (32*s+1) ≤ 32*s+1 := by simp [supp55]
  have hq := average55 F c R h ker hm (32*s+1) 0 sz
  have hq0 : qform55 F c 0 = 0 := by simp [qform55, sq55]
  have hd : dot55 0 h = 0 := by simp [dot55]
  rw [hq0, hd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hq
  apply (mul_le_mul_iff_of_pos_left (show 0 < (32*(s:ℝ)+1)*c by positivity)).mp
  linarith only [hq]


lemma partial_triangle_cone55 {N : ℕ} (x y : Vec55 N) (S : Finset (Fin N)) :
    (∑ i ∈ S, |x i|) ≤ (∑ i ∈ S, |(x + y) i|) + ∑ i ∈ S, |y i| := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Pi.add_apply, add_sub_cancel_right] using abs_sub (x i + y i) (y i)

lemma cone55 {N s : ℕ} (f h : Vec55 N) (S : Finset (Fin N)) (hs : S.card ≤ s)
    (opt : mass55 (f + h) ≤ mass55 f) :
    mass55 h ≤ 2 * Real.sqrt (s : ℝ) * Real.sqrt (sq55 h) + 2 * tail55 f S := by
  have head : (∑ i ∈ S, |h i|) ≤ Real.sqrt (s : ℝ) * Real.sqrt (sq55 h) := by
    have hsq : (∑ i ∈ S, (h i)^2) ≤ sq55 h :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => sq_nonneg _
    calc
      _ ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, (h i)^2) := by
        simpa [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun i => |h i|)
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hs)) (Real.sqrt_le_sqrt hsq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have split (x : Vec55 N) :
      mass55 x = (∑ i ∈ S, |x i|) + ∑ i ∈ Sᶜ, |x i| :=
    (Finset.sum_add_sum_compl S (fun i => |x i|)).symm
  have inside := partial_triangle_cone55 f h S
  have outside := partial_triangle_cone55 h f Sᶜ
  rw [add_comm h f] at outside
  rw [split (f + h), split f] at opt
  rw [split h, tail55]
  linarith only [head, inside, outside, opt]

lemma rough55 {N : ℕ} (f h : Vec55 N) (opt : mass55 (f + h) ≤ mass55 f) :
    Real.sqrt (sq55 h) ≤ 2 * mass55 f := by
  have tri : mass55 h ≤ mass55 (h + f) + mass55 f :=
    partial_triangle_cone55 h f Finset.univ
  rw [add_comm h f] at tri
  calc
    _ ≤ mass55 h := by
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => abs_nonneg (h i), ?_⟩
      simpa only [sq55, mass55, sq_abs] using
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |h i|)
          fun i _ => abs_nonneg _)
    _ ≤ _ := by linarith only [tri, opt]


lemma absorb55 {N s : ℕ} (f h : Vec55 N) (S : Finset (Fin N)) (hs : S.card ≤ s)
    (hs1 : 1 ≤ s) (opt : mass55 (f + h) ≤ mass55 f)
    (kernel : 32 * (s : ℝ) * sq55 h ≤ 2 * (mass55 h)^2) :
    Real.sqrt (sq55 h) ≤ tail55 f S / Real.sqrt (s : ℝ) := by
  have hpos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hsq : 0 ≤ sq55 h := Finset.sum_nonneg fun i _ => sq_nonneg (h i)
  have hmass : 0 ≤ mass55 h := Finset.sum_nonneg fun i _ => abs_nonneg (h i)
  have lower : 4 * Real.sqrt (s : ℝ) * Real.sqrt (sq55 h) ≤ mass55 h := by
    refine le_of_sq_le_sq ?_ hmass
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt hsq]
    linarith only [kernel]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
  linarith only [lower, cone55 f h S hs opt]



-- Bernoulli's inequality at 1 / x gives a difference that telescopes.
theorem stepSeries55 (q : ℝ) (hq : 1 < q) (x : ℝ) (hx : 0 < x) :
    (q - 1) * (x + 1) ^ (-q) ≤ x ^ (1 - q) - (x + 1) ^ (1 - q) := by
  have hx1 : 0 < x + 1 := by positivity
  have hb : (x + q) / x ≤ (x + 1) ^ q / x ^ q := by
    rw [← Real.div_rpow hx1.le hx.le, add_div, add_div, div_self hx.ne',
      div_eq_mul_one_div q x]
    exact one_add_mul_self_le_rpow_one_add
      (le_trans (neg_nonpos.mpr zero_le_one) (by positivity)) hq.le
  rw [Real.rpow_neg hx1.le, Real.rpow_sub hx, Real.rpow_sub hx1,
    Real.rpow_one, Real.rpow_one, le_sub_iff_add_le, ← div_eq_mul_inv, ← add_div,
    show q - 1 + (x + 1) = x + q by ring]
  have hp := Real.rpow_pos_of_pos hx q
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hx1 q) hp, mul_comm x]
  exact (div_le_div_iff₀ hx hp).mp hb

theorem tailSeries55 (q : ℝ) (hq : 1 < q) (s n : ℕ) (hs : 1 ≤ s) :
    (∑ j ∈ Finset.Ico s n, ((j : ℝ) + 1) ^ (-q)) ≤
      1 / (q - 1) * (s : ℝ) ^ (1 - q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  by_cases hsn : s ≤ n
  · rw [one_div_mul_eq_div, le_div_iff₀ hq', mul_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.Ico s n, ((j : ℝ) ^ (1 - q) - ((j + 1 : ℕ) : ℝ) ^ (1 - q)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : 0 < j := hs.trans (Finset.mem_Ico.mp hj).1
        rw [Nat.cast_add, Nat.cast_one]
        exact stepSeries55 q hq j (Nat.cast_pos.mpr hj')
      _ = (s : ℝ) ^ (1 - q) - (n : ℝ) ^ (1 - q) := by
        simpa only [neg_sub_neg] using
          Finset.sum_Ico_sub (fun j : ℕ => -((j : ℝ) ^ (1 - q))) hsn
      _ ≤ _ := sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hsn), Finset.sum_empty]
    positivity

theorem series55 (q : ℝ) (hq : 1 < q) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-q)) ≤ 1 + 1 / (q - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.range_zero, Finset.sum_empty]
    have hq' : 0 < q - 1 := sub_pos.mpr hq
    positivity
  · rw [Finset.sum_range_eq_add_Ico _ hn, Nat.cast_zero, zero_add, Real.one_rpow]
    exact add_le_add_right (by simpa using tailSeries55 q hq 1 n le_rfl) _



theorem decTail55 {N : ℕ} {q R : ℝ} (f : Vec55 N) (σ : Equiv.Perm (Fin N))
    (hd : ∀ j : Fin N, |f (σ j)| ≤ R * ((j.val : ℝ) + 1) ^ (-q)) (s : ℕ) :
    ∃ S : Finset (Fin N), S.card ≤ s ∧
      tail55 f S ≤ R * ∑ j ∈ Finset.Ico s N, ((j : ℝ) + 1) ^ (-q) := by
  let rank : Fin N → ℕ := fun i => (σ.symm i).val
  have hinj : Function.Injective rank := fun _ _ h => σ.symm.injective (Fin.ext h)
  let S := Finset.univ.filter fun i : Fin N => rank i < s
  have htail (i : Fin N) : i ∈ Sᶜ ↔ s ≤ rank i := by simp [S]
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ (Finset.range s).card := by
        refine Finset.card_le_card_of_injOn rank ?_ hinj.injOn
        exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = s := Finset.card_range s
  · calc
      tail55 f S ≤ ∑ i ∈ Sᶜ, R * ((rank i : ℝ) + 1) ^ (-q) := by
        unfold tail55
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [rank, Equiv.apply_symm_apply] using hd (σ.symm i)
      _ = R * ∑ j ∈ Finset.Ico s N, ((j : ℝ) + 1) ^ (-q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij rank ?_ hinj.injOn ?_ (fun _ _ => rfl)
        · exact fun i hi => Finset.mem_Ico.mpr ⟨(htail i).mp hi, (σ.symm i).isLt⟩
        · intro j hj
          obtain ⟨hs, hn⟩ := Finset.mem_Ico.mp hj
          have hr : rank (σ ⟨j, hn⟩) = j := by simp [rank]
          exact ⟨σ ⟨j, hn⟩, (htail _).mpr (hr.symm ▸ hs), hr⟩

theorem decMass55 {N : ℕ} {q R : ℝ} (f : Vec55 N) (σ : Equiv.Perm (Fin N))
    (hd : ∀ j : Fin N, |f (σ j)| ≤ R * ((j.val : ℝ) + 1) ^ (-q)) :
    mass55 f ≤ R * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (-q) := by
  obtain ⟨S, hS, h⟩ := decTail55 f σ hd 0
  have hzero : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  simpa [tail55, mass55, hzero, Nat.Ico_zero_eq_range] using h


theorem coeffPos55 {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : 0 < coeff55 p := by
  rcases hp1.eq_or_lt with rfl | hlt
  · simp [coeff55]
  · have hq : 1 < 1 / p := (lt_div_iff₀ hp).mpr (by simpa using hlt)
    rw [coeff55, ite_eq_right hlt.ne]
    exact add_pos zero_lt_one (div_pos zero_lt_one (sub_pos.mpr hq))

theorem decayBound55 {N : ℕ} {p R : ℝ} (f : Vec55 N) (hp : 0 < p)
    (hp1 : p ≤ 1) (hR : 0 ≤ R) (hd : decay55 p R f) :
    mass55 f ≤ coeff55 p * R ∧
      ∀ s : ℕ, 1 ≤ s → ∃ S : Finset (Fin N), S.card ≤ s ∧
        tail55 f S ≤ coeff55 p * R * (s : ℝ) ^ (1 - 1 / p : ℝ) := by
  rcases hp1.eq_or_lt with rfl | hlt
  · have hm : mass55 f ≤ R := by simpa [decay55] using hd
    constructor
    · simpa [coeff55] using hm
    · intro s _
      refine ⟨∅, by simp, ?_⟩
      simpa [coeff55, tail55, mass55] using hm
  · obtain ⟨_, σ, hσ⟩ := Or.resolve_left hd (fun h => hlt.ne h.1)
    have hq : 1 < 1 / p := (lt_div_iff₀ hp).mpr (by simpa using hlt)
    rw [coeff55, ite_eq_right hlt.ne]
    constructor
    · calc
        mass55 f ≤ _ := decMass55 f σ hσ
        _ ≤ R * (1 + 1 / (1 / p - 1)) :=
          mul_le_mul_of_nonneg_left (series55 _ hq N) hR
        _ = _ := mul_comm _ _
    · intro s hs
      obtain ⟨S, hS, ht⟩ := decTail55 f σ hσ s
      refine ⟨S, hS, ht.trans ?_⟩
      calc
        _ ≤ R * (1 / (1 / p - 1) * (s : ℝ) ^ (1 - 1 / p : ℝ)) :=
          mul_le_mul_of_nonneg_left (tailSeries55 _ hq s N hs) hR
        _ ≤ R * ((1 + 1 / (1 / p - 1)) * (s : ℝ) ^ (1 - 1 / p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (Nat.cast_nonneg s) _)) hR
        _ = _ := by rw [← mul_assoc, mul_comm R]


theorem scale55 (q B R α t Y : ℝ)
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hR : 0 ≤ R) (ha : 0 < α) (ht : 0 < t)
    (rough : Y ≤ 2 * (B * R))
    (fine : ∀ s : ℕ, 1 ≤ s → (32 : ℝ) * s + 1 ≤ α * t →
      Y ≤ (B * R * (s : ℝ) ^ (1 - q)) / Real.sqrt (s : ℝ)) :
    Y ≤ (2 * B * (128 / α) ^ (q - 1/2 : ℝ)) * R * t ^ (-(q - 1/2 : ℝ)) := by
  have hbr : 0 ≤ B * R := mul_nonneg hB hR
  have hexp : -(q - 1/2 : ℝ) ≤ 0 := by linarith only [hq]
  have hbase : 0 < α * t / 128 := by positivity
  calc
    Y ≤ 2 * (B * R) * (α * t / 128) ^ (-(q - 1/2 : ℝ)) := by
      by_cases hsmall : α * t < 64
      · have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hbase
          (by linarith only [hsmall]) hexp
        exact rough.trans (le_mul_of_one_le_right (by positivity) hp)
      · have hlarge : 64 ≤ α * t := le_of_not_gt hsmall
        let s := ⌊α * t / 64⌋₊
        have hs : 1 ≤ s := (Nat.one_le_floor_iff _).mpr (by linarith only [hlarge])
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
        have hspos : 0 < (s : ℝ) := lt_of_lt_of_le zero_lt_one hs1
        have hupper : (s : ℝ) ≤ α * t / 64 := Nat.floor_le (by positivity)
        have hnext : α * t / 64 < (s : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlower : α * t / 128 ≤ (s : ℝ) := by linarith only [hnext, hs1]
        refine (fine s hs (by linarith only [hupper, hlarge])).trans ?_
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hspos,
            show 1 - q - 1/2 = -(q - 1/2) by ring]
        exact mul_le_mul (by linarith only [hbr])
          (Real.rpow_le_rpow_of_nonpos hbase hlower hexp)
          (Real.rpow_nonneg hspos.le _) (by positivity)
    _ = (2 * B * (128 / α) ^ (q - 1/2 : ℝ)) * R * t ^ (-(q - 1/2 : ℝ)) := by
      rw [show α * t / 128 = (α / 128) * t by ring,
          Real.mul_rpow (by positivity : 0 ≤ α / 128) ht.le,
          Real.rpow_neg_eq_inv_rpow (α / 128), inv_div]
      ring


-- The standard finite-dimensional l1 minimization, with all minimizers.
def minimizes55 {N M : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (f g : Vec55 N) : Prop :=
  F g = F f ∧ ∀ z : Vec55 N, F z = F f → mass55 g ≤ mass55 z

def uup55 {N M : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M) (K α lam₁ : ℝ) : Prop :=
  ∀ x : Vec55 N, ((supp55 x).card : ℝ) ≤ α * (K / lam₁) →
    (K / N) * sq55 x ≤ 2 * sq55 (F x) ∧
    2 * sq55 (F x) ≤ 3 * (K / N) * sq55 x

noncomputable def const55 (p α : ℝ) : ℝ :=
  2 * coeff55 p * (128 / α) ^ (1 / p - 1/2 : ℝ)

theorem deterministic55 {N M : ℕ} (F : Vec55 N →ₗ[ℝ] Vec55 M)
    (K α lam₁ lam p R : ℝ) (hN : 0 < N) (hk : 0 < K) (ha : 0 < α)
    (hl : 0 < lam₁) (hlt : lam₁ ≤ lam) (hp : 0 < p) (hp1 : p ≤ 1)
    (uup : uup55 F K α lam₁) (f g : Vec55 N)
    (hd : decay55 p R f) (hopt : minimizes55 F f g) :
    Real.sqrt (sq55 (g - f)) ≤ const55 p α * R * (K / lam) ^ (-(1/p - 1/2 : ℝ)) := by
  have hR : 0 ≤ R := by
    rcases hd with hd1 | hd'
    · exact le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hd1.2
    · obtain ⟨σ,hσ⟩ := hd'.2
      have he := hσ ⟨0,hN⟩
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at he
      exact (abs_nonneg _).trans he
  have hq : 1 ≤ 1/p := (le_div_iff₀ hp).mpr (by simpa using hp1)
  have hl' := hl.trans_le hlt
  have opt : mass55 (f + (g - f)) ≤ mass55 f := by
    rw [add_sub_cancel]
    exact hopt.2 f rfl
  obtain ⟨bnd,tail⟩ := decayBound55 f hp hp1 hR hd
  refine scale55 (1/p) (coeff55 p) R α (K/lam) (Real.sqrt (sq55 (g-f))) hq
    (coeffPos55 hp hp1).le hR ha (div_pos hk hl') ?_ ?_
  · exact (rough55 f (g-f) opt).trans (mul_le_mul_of_nonneg_left bnd (by norm_num))
  · intro s hs hsz
    have rs : restricted55 F (K/N) (32*s+1) := by
      intro x hx
      apply uup
      have hxc : ((supp55 x).card : ℝ) ≤ 32*(s:ℝ)+1 := by exact_mod_cast hx
      exact hxc.trans (hsz.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hk.le hl hlt) ha.le))
    have ker : F (g - f) = 0 := by rw [map_sub, hopt.1, sub_self]
    have hkern := kernel55 F (K/N) (by positivity) rs (g-f) ker
    obtain ⟨S,hS,hTail⟩ := tail s hs
    exact (absorb55 f (g-f) S hS hs opt hkern).trans
      (div_le_div_of_nonneg_right hTail (Real.sqrt_nonneg _))



open MeasureTheory

-- High probability is witnessed by a measurable good set. This avoids
-- hidden measurability conditions on a supremum over all signals.
def high55 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (δ : ℝ)
    (event : Ω → Prop) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ ∀ ω ∈ E, event ω

-- Section 1, general-lp-control, equation (1.19).
-- [REPAIR] SAFE_GENERALIZATION We do not require ERP: UUP at lam₁ alone
-- implies the estimate, even when lam₂ is any positive oversampling factor.
-- The proof yields one event uniform in R, f and the choice of minimizer.
-- [REPAIR] SAFE_GENERALIZATION The row count m is measurable but the
-- family F itself need not be measurable. We transfer the given measurable
-- UUP event pointwise. This covers every random matrix in the paper.
-- [REPAIR] IMPLICIT_GUARD Positive oversampling factors and dimensions
-- are used in the ratios of (1.19) and in the definition of UUP.
-- B and N₀ record respectively the O-constant and the dimension threshold
-- for each α. The input probability and threshold are preserved exactly.
def claim_1 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 →
  ∃ C : ℝ → ℝ, (∀ α : ℝ, 0 < α → 0 < C α) ∧
  ∀ (α₀ ρ : ℝ) (B : ℝ → ℝ) (N₀ : ℝ → ℕ),
    0 < α₀ → 0 < ρ → (∀ α, 0 < α → α < α₀ → 0 ≤ B α) →
  ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → ℕ) (F : (ω : Ω) → Vec55 N →ₗ[ℝ] Vec55 (m ω))
    (K lam₁ lam₂ : ℝ),
    0 < N → Measurable m → (∀ ω, 1 ≤ m ω ∧ m ω ≤ N) →
    K = (∫ ω, (m ω : ℝ) ∂P) → 0 < lam₁ → 0 < lam₂ → max lam₁ lam₂ ≤ K →
    (∀ α : ℝ, 0 < α → α < α₀ → N₀ α ≤ N →
      high55 P (B α * (N : ℝ) ^ (-ρ / α)) (fun ω => uup55 (F ω) K α lam₁)) →
    ∀ α : ℝ, 0 < α → α < α₀ → N₀ α ≤ N →
      high55 P (B α * (N : ℝ) ^ (-ρ / α)) (fun ω =>
        ∀ (R : ℝ) (f g : Vec55 N), decay55 p R f → minimizes55 (F ω) f g →
          Real.sqrt (sq55 (g - f)) ≤ C α * R * (K / max lam₁ lam₂) ^ (-(1/p - 1/2 : ℝ)))

theorem prove_claim_1 : claim_1 := by
  intro p hp hp1
  refine ⟨const55 p, ?_, ?_⟩
  · intro α ha
    unfold const55
    have hB := coeffPos55 hp hp1
    positivity
  · intro α₀ ρ B N₀ _ _ _ N Ω _ P _ m F K lam₁ lam₂ hN _ _ _ hl _ hK hU α ha hα hN₀
    obtain ⟨E,me,pe,good⟩ := hU α ha hα hN₀
    refine ⟨E,me,pe,?_⟩
    intro ω hω R f g hd hopt
    have hh : lam₁ ≤ max lam₁ lam₂ := le_max_left _ _
    have hk := hl.trans_le (hh.trans hK)
    exact deterministic55 (F ω) K α lam₁ (max lam₁ lam₂) p R hN hk ha hl hh hp hp1
      (good ω hω) f g hd hopt

end Audit.A10678
