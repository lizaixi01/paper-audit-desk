import Audit.A8808
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10527

open Finset Audit.A8808

theorem power48 (L l : ℝ) (hL : (5 : ℝ)^10 ≤ L) (hl : 0 < l) :
    ((⌊l⌋₊ : ℝ) + 1) * (2 : ℝ)^⌊l⌋₊ * Real.rpow L (-(9/10 : ℝ)*l) <
      Real.rpow L (-(8/10 : ℝ)*l) := by
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hk : ⌊l⌋₊ + 1 ≤ 2 ^ ⌊l⌋₊ := Nat.lt_pow_self (by decide : 1 < 2)
  have hk' : (⌊l⌋₊ : ℝ) + 1 ≤ (2 : ℝ)^⌊l⌋₊ := by exact_mod_cast hk
  have hbound : ((⌊l⌋₊ : ℝ) + 1) * (2 : ℝ)^⌊l⌋₊ < L ^ (l / 10) := by
    calc
      _ ≤ (2 : ℝ)^⌊l⌋₊ * 2^⌊l⌋₊ := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = (4 : ℝ)^⌊l⌋₊ := by rw [← mul_pow]; norm_num
      _ = (4 : ℝ)^(⌊l⌋₊ : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (4 : ℝ)^l := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hl.le)
      _ < (5 : ℝ)^l := Real.rpow_lt_rpow (by norm_num) (by norm_num) hl
      _ = ((5 : ℝ)^10)^(l / 10) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5)]
        congr 1
        push_cast
        ring
      _ ≤ L ^ (l / 10) := Real.rpow_le_rpow (by positivity) hL (by positivity)
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
  calc
    _ < L ^ (l / 10) * L ^ (-(9/10 : ℝ)*l) :=
      mul_lt_mul_of_pos_right hbound (Real.rpow_pos_of_pos hpos _)
    _ = _ := by rw [← Real.rpow_add hpos]; congr 1; ring

theorem shift48 (L l : ℝ) (hL : 1 < L) (m : ℕ) (hm : (9/10 : ℝ)*l ≤ (m : ℝ)) :
    (L⁻¹)^m ≤ Real.rpow L (-(9/10 : ℝ)*l) := by
  rw [Real.rpow_eq_pow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), neg_mul]
  exact Real.rpow_le_rpow_of_exponent_le hL.le (neg_le_neg hm)


theorem ratio48 (n w m : ℕ) (L p : ℝ) (hL : 1 < L) (hp : 0 ≤ p)
    (hw : w = min n ⌈L * p * (n : ℝ)⌉₊) :
    (n.choose (w+m) : ℝ) * p^m ≤ (n.choose w : ℝ) * (L⁻¹)^m := by
  have hL0 : 0 < L := lt_trans zero_lt_one hL
  have step (k : ℕ) (hk : w ≤ k) :
      (n.choose (k+1) : ℝ) * p ≤ (n.choose k : ℝ) * L⁻¹ := by
    apply (le_mul_inv_iff₀ hL0).mpr
    by_cases hkn : k < n
    · have hceil : ⌈L * p * (n : ℝ)⌉₊ ≤ k + 1 := by omega
      have hbound : L * p * ((n-k : ℕ) : ℝ) ≤ ((k+1 : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n k))
          (mul_nonneg hL0.le hp)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil))
      have hchoose := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n k)
      simp only [Nat.cast_mul] at hchoose
      apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.succ_pos k))
      calc
        _ = (n.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) * (L * p) := by ac_rfl
        _ = (n.choose k : ℝ) * (L * p * ((n-k : ℕ) : ℝ)) := by rw [hchoose]; ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega), Nat.cast_zero, zero_mul,
        zero_mul]
      exact Nat.cast_nonneg _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, pow_succ, pow_succ]
    calc
      _ = (n.choose (w+m+1) : ℝ) * p * p^m := by ac_rfl
      _ ≤ (n.choose (w+m) : ℝ) * L⁻¹ * p^m :=
        mul_le_mul_of_nonneg_right (step (w+m) (Nat.le_add_right _ _)) (pow_nonneg hp _)
      _ = (n.choose (w+m) : ℝ) * p^m * L⁻¹ := by ac_rfl
      _ ≤ (n.choose w : ℝ) * (L⁻¹)^m * L⁻¹ :=
        mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr hL0.le)
      _ = _ := mul_assoc _ _ _


open Finset Audit.A8808

theorem count48 {X : Type} [Fintype X] [DecidableEq X] (H : Finset (Finset X))
    (l : ℝ) (w : ℕ) (T : Finset X → Finset X → Finset X) (hb : koBound H l)
    (ht : ∀ W ∈ koSamples X w, ∀ S ∈ H, koChoice H W S (T S W)) (m : ℕ) :
    (∑ W ∈ koSamples X w, ((koLarge H l T W).filter (fun U => U.card = m)).card) ≤
      (Fintype.card X).choose (w+m) * 2^⌊l⌋₊ := by
  classical
  let edge := fun Z : Finset X => if h : koHit H Z then Classical.choose h else ∅
  have edge_spec (Z : Finset X) (h : koHit H Z) : edge Z ∈ H ∧ edge Z ⊆ Z := by
    unfold edge
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have edge_size (Z : Finset X) : (edge Z).card ≤ ⌊l⌋₊ := by
    by_cases h : koHit H Z
    · exact Nat.le_floor (hb _ (edge_spec Z h).1)
    · simp [edge, h]
  let F := fun W => (koLarge H l T W).filter (fun U => U.card = m)
  let G := fun Z => (edge Z).powerset
  calc
    _ = ((koSamples X w).sigma (α := fun _ => Finset X) F).card :=
      (card_sigma _ _).symm
    _ ≤ ((koSamples X (w+m)).sigma (α := fun _ => Finset X) G).card := by
      apply card_le_card_of_surjOn (fun q => ⟨q.1 \ q.2, q.2⟩)
      rintro ⟨W,U⟩ hp
      obtain ⟨hw,hu⟩ := mem_sigma.mp hp
      change W ∈ koSamples X w at hw
      change U ∈ F W at hu
      obtain ⟨hlarge,hm⟩ := mem_filter.mp hu
      obtain ⟨S,hs,heq⟩ := mem_image.mp hlarge
      have hc : koChoice H W S U := heq ▸ ht W hw S (mem_filter.mp hs).1
      obtain ⟨A,ha,has,huA⟩ := hc.1
      have hd : Disjoint W U := by rw [huA]; exact disjoint_sdiff
      have hh : koHit H (W ∪ U) := by
        rw [huA, union_sdiff_self_eq_union]
        exact ⟨A,ha,subset_union_right⟩
      have hsub : W ∪ U ⊆ W ∪ S := by
        rw [huA, union_sdiff_self_eq_union]
        exact union_subset subset_union_left has
      obtain ⟨he,hz⟩ := edge_spec _ hh
      have hsmall : edge (W ∪ U) \ W ⊆ U := by
        intro x hx
        obtain ⟨hxE,hxW⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (hz hxE)).resolve_left hxW
      have hmin := eq_of_subset_of_card_le hsmall (hc.2 _ he (Subset.trans hz hsub))
      refine ⟨⟨W ∪ U,U⟩, mem_sigma.mpr ⟨?_,?_⟩,?_⟩
      · apply mem_powersetCard.mpr
        refine ⟨subset_univ _,?_⟩
        change (W ∪ U).card = w + m
        rw [card_union_of_disjoint hd, (mem_powersetCard.mp hw).2, hm]
      · apply mem_powerset.mpr
        exact Subset.trans (show U ⊆ edge (W ∪ U) \ W from hmin.symm.subset) sdiff_subset
      · change (⟨(W ∪ U) \ U,U⟩ : Σ _ : Finset X, Finset X) = ⟨W,U⟩
        rw [union_sdiff_cancel_right hd]
    _ = ∑ Z ∈ koSamples X (w+m), (G Z).card := card_sigma _ _
    _ ≤ ∑ _Z ∈ koSamples X (w+m), 2^⌊l⌋₊ := by
      apply sum_le_sum
      intro Z _
      rw [show G Z = (edge Z).powerset from rfl, card_powerset]
      exact Nat.pow_le_pow_right (by decide) (edge_size Z)
    _ = _ := by
      rw [sum_const_nat (fun _ _ => rfl), koSamples, card_powersetCard, card_univ]


open Finset Audit.A8808

-- [REPAIR] The paper suppresses rounding of w = Lpn. As in the frozen statement we round up and cap at n. For every integral w in the printed domain this leaves w unchanged.
-- [REPAIR] Use positive real edge bounds l and probability p in [0,1]. The proof also covers p = 0, p = 1 and the saturated sample w = n.
theorem prove_claim_4 : Audit.A8808.claim_4 := by
  refine ⟨(5:ℝ)^10, by norm_num, ?_⟩
  intro L hL X _ _ H p l hp _ hl hb n A T ht
  have h1 : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have h0 : 0 < L := lt_trans zero_lt_one h1
  let w := koSize n (L * p * n)
  have hA : A.card = n.choose w := by
    simp only [A, koSamples, card_powersetCard, card_univ, w, n]
  have ha : (0:ℝ) < A.card := by
    rw [hA]
    exact_mod_cast Nat.choose_pos (show w ≤ n from min_le_left _ _)
  let F := koLarge H l T
  let k := ⌊l⌋₊
  let R := Real.rpow L (-(9/10:ℝ)*l)
  have hR : 0 < R := Real.rpow_pos_of_pos h0 _
  have bounds (W : Finset X) (hw : W ∈ A) (U : Finset X) (hu : U ∈ F W) :
      (9/10:ℝ)*l ≤ (U.card : ℝ) ∧ U.card ≤ k := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨hS,hbig⟩ := mem_filter.mp hs
    obtain ⟨E,he,_,eq⟩ := (ht W hw S hS).1
    refine ⟨hbig, Nat.le_floor ?_⟩
    rw [eq]
    exact le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) (hb E he)
  let C := fun (W : Finset X) (m : ℕ) => ((F W).filter (fun U => U.card = m)).card
  have groupW (W : Finset X) (hw : W ∈ A) :
      (∑ U ∈ F W, p ^ U.card) = ∑ m ∈ range (k+1), (C W m : ℝ) * p^m := by
    calc
      _ = ∑ U ∈ F W, ∑ m ∈ range (k+1), if U.card = m then p^m else 0 := by
        apply sum_congr rfl
        intro U hu
        have hm := mem_range.mpr (Nat.lt_succ_of_le (bounds W hw U hu).2)
        simp [hm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
  have col (m : ℕ) : (∑ W ∈ A, (C W m : ℝ) * p^m) ≤ (A.card : ℝ) * 2^k * R := by
    rw [← sum_mul, ← Nat.cast_sum]
    by_cases hm : (9/10:ℝ)*l ≤ (m:ℝ)
    · have cnt : ∑ W ∈ A, C W m ≤ n.choose (w+m) * 2^k := count48 H l w T hb ht m
      have hc : (↑(∑ W ∈ A, C W m) : ℝ) ≤ (n.choose (w+m) : ℝ) * 2^k := by exact_mod_cast cnt
      have ratio := ratio48 n w m L p h1 hp rfl
      have shift : (L⁻¹)^m ≤ R := shift48 L l h1 m hm
      rw [hA]
      calc
        _ ≤ (n.choose (w+m) : ℝ) * 2^k * p^m := mul_le_mul_of_nonneg_right hc (pow_nonneg hp _)
        _ = (n.choose (w+m) : ℝ) * p^m * 2^k := by ring
        _ ≤ ((n.choose w : ℝ) * R) * 2^k := by
          exact mul_le_mul_of_nonneg_right (le_trans ratio
            (mul_le_mul_of_nonneg_left shift (Nat.cast_nonneg _))) (by positivity)
        _ = _ := by ring
    · have empty : ∑ W ∈ A, C W m = 0 := by
        apply sum_eq_zero
        intro W hw
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro U hu
        obtain ⟨hU,heq⟩ := mem_filter.mp hu
        exact hm (heq ▸ (bounds W hw U hU).1)
      rw [empty, Nat.cast_zero, zero_mul]
      positivity
  change (∑ W ∈ A, ∑ U ∈ F W, p ^ U.card) < _
  rw [sum_congr rfl groupW, sum_comm]
  refine lt_of_le_of_lt (sum_le_sum (fun m _ => col m)) ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = (A.card:ℝ) * (((k:ℝ) + 1) * 2^k * R) := by ring
    _ < _ := mul_lt_mul_of_pos_left (power48 L l hL hl) ha

end Sub.S10527
