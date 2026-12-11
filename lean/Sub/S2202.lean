import Mathlib
import Audit.A1640

set_option autoImplicit false

namespace Sub.S2202

open MeasureTheory
open scoped BigOperators

theorem rounding_integrable (a : ℝ) :
    IntervalIntegrable (fun t : ℝ => (⌊a + t⌋ : ℝ)) volume 0 1 := by
  apply Monotone.intervalIntegrable
  intro s t h
  exact Int.cast_le.mpr (Int.floor_mono (by linarith : a + s ≤ a + t))

set_option maxRecDepth 1000 in
theorem rounding_integral (a : ℝ) :
    (∫ t : ℝ in 0..1, (⌊a + t⌋ : ℝ)) = a := by
  let c : ℝ := 1 - Int.fract a
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [Int.fract_lt_one a]
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [Int.fract_nonneg a]
  have hm : Monotone (fun t : ℝ => (⌊a + t⌋ : ℝ)) := by
    intro s t h
    exact Int.cast_le.mpr (Int.floor_mono (by linarith : a + s ≤ a + t))
  have hleft : (∫ t : ℝ in 0..c, (⌊a + t⌋ : ℝ)) = c * (⌊a⌋ : ℝ) := by
    calc
      _ = ∫ _t : ℝ in 0..c, (⌊a⌋ : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        rw [Set.uIoo_of_le hc0] at ht
        change (⌊a + t⌋ : ℝ) = (⌊a⌋ : ℝ)
        apply Int.cast_inj.mpr
        apply Int.floor_eq_iff.mpr
        have ha := Int.floor_le a
        have haf := Int.fract_nonneg a
        change 0 < t ∧ t < 1 - (a - (⌊a⌋ : ℝ)) at ht
        constructor <;> linarith
      _ = _ := by simp
  have hright : (∫ t : ℝ in c..1, (⌊a + t⌋ : ℝ)) = (1 - c) * ((⌊a⌋ : ℝ) + 1) := by
    calc
      _ = ∫ _t : ℝ in c..1, ((⌊a⌋ : ℝ) + 1) := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        rw [Set.uIoo_of_le hc1] at ht
        have heq : ⌊a + t⌋ = ⌊a⌋ + 1 := by
          apply Int.floor_eq_iff.mpr
          have ha := Int.lt_floor_add_one a
          change 1 - (a - (⌊a⌋ : ℝ)) < t ∧ t < 1 at ht
          simp only [Int.cast_add, Int.cast_one]
          constructor <;> linarith
        simp [heq]
      _ = _ := by simp; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (a := 0) (b := c))
    (hm.intervalIntegrable (a := c) (b := 1)), hleft, hright]
  change (1 - (a - (⌊a⌋ : ℝ))) * (⌊a⌋ : ℝ) +
    (1 - (1 - (a - (⌊a⌋ : ℝ)))) * ((⌊a⌋ : ℝ) + 1) = a
  ring

noncomputable def accum {N : ℕ} (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), x i

theorem accum_zero {N : ℕ} (x : Fin N → ℝ) : accum x 0 = 0 := by
  simp [accum]

theorem accum_all {N : ℕ} (x : Fin N → ℝ) : accum x N = ∑ i, x i := by
  simp [accum]

theorem accum_step {N : ℕ} (x : Fin N → ℝ) (k : Fin N) :
    accum x (k.val + 1) = accum x k.val + x k := by
  classical
  have heq : Finset.univ.filter (fun i : Fin N => i.val < k.val + 1) =
      insert k (Finset.univ.filter (fun i : Fin N => i.val < k.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : i = k
      · exact Or.inl he
      · right
        have hne : i.val ≠ k.val := fun h => he (Fin.ext h)
        omega
    · rintro (rfl | h) <;> omega
  unfold accum
  rw [heq, Finset.sum_insert]
  · ring
  · simp

noncomputable def rounded {N : ℕ} (x : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun i => (⌊accum x (i.val + 1) + t⌋ : ℝ) - (⌊accum x i.val + t⌋ : ℝ)

theorem rounded_accum {N : ℕ} (x : Fin N → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    accum (rounded x t) k = (⌊accum x k + t⌋ : ℝ) - (⌊t⌋ : ℝ) := by
  induction k with
  | zero => simp [accum_zero]
  | succ k ih =>
    have hlt : k < N := by omega
    rw [show k + 1 = (⟨k, hlt⟩ : Fin N).val + 1 from rfl,
      accum_step, ih (by omega)]
    simp only [rounded, Fin.val_mk]
    ring

theorem rounded_integrable {N : ℕ} (x : Fin N → ℝ) :
    Integrable (rounded x) (volume.restrict (Set.Ioc 0 1)) := by
  rw [integrable_pi_iff]
  intro i
  exact ((rounding_integrable (accum x (i.val + 1))).sub
    (rounding_integrable (accum x i.val))).1

theorem rounded_mean {N : ℕ} (x : Fin N → ℝ) :
    (∫ t, rounded x t ∂volume.restrict (Set.Ioc 0 1)) = x := by
  ext i
  have hi := (rounded_integrable x)
  have he := (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hi
  change (∫ t, rounded x t i ∂volume.restrict (Set.Ioc 0 1)) =
    (∫ t, rounded x t ∂volume.restrict (Set.Ioc 0 1)) i at he
  rw [← he, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  unfold rounded
  rw [intervalIntegral.integral_sub (rounding_integrable _) (rounding_integrable _),
    rounding_integral, rounding_integral, accum_step]
  ring

theorem rounded_hull {N : ℕ} (x : Fin N → ℝ) (s : Set (Fin N → ℝ))
    (hs : s.Finite) (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, rounded x t ∈ s) :
    x ∈ convexHull ℝ s := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  rw [← rounded_mean x]
  apply (convex_convexHull ℝ s).integral_mem (hs.isClosed_convexHull ℝ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact subset_convexHull ℝ s (h t ht)
  · exact rounded_integrable x

open Audit.A1640

theorem basisVec_sum {N : ℕ} (B : Finset (Fin N)) :
    ∑ i, basisVec B i = (B.card : ℝ) := by
  classical
  simp [basisVec]

theorem uniform_basis_iff {N k : ℕ} (hk : k ≤ N) (B : Finset (Fin N)) :
    isBasis (uniformMatroid k N) B ↔ B.card = k := by
  classical
  constructor
  · rintro ⟨hB, hmax⟩
    change B.card ≤ k at hB
    by_contra he
    have hlt : B.card < N := by omega
    obtain ⟨i, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show B.card < (Finset.univ : Finset (Fin N)).card by simpa)
    have hm := hmax (insert i B) (by
      change (insert i B).card ≤ k
      rw [Finset.card_insert_of_notMem hi.2]
      omega) (Finset.subset_insert i B)
    have := Finset.mem_insert_self i B
    rw [hm] at this
    exact hi.2 this
  · intro hB
    refine ⟨?_, ?_⟩
    · change B.card ≤ k
      omega
    · intro I hI hsub
      symm
      apply Finset.eq_of_subset_of_card_le hsub
      change I.card ≤ k at hI
      omega

theorem rounded_binary {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (t : ℝ) (i : Fin N) :
    rounded x t i = 0 ∨ rounded x t i = 1 := by
  have h₀ : ⌊accum x i.val + t⌋ ≤ ⌊accum x (i.val + 1) + t⌋ :=
    Int.floor_mono (by rw [accum_step]; linarith [(hx i).1])
  have h₁ : ⌊accum x (i.val + 1) + t⌋ ≤ ⌊accum x i.val + t⌋ + 1 := by
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    rw [accum_step]
    linarith [(hx i).2]
  have he : ⌊accum x (i.val + 1) + t⌋ - ⌊accum x i.val + t⌋ = 0 ∨
      ⌊accum x (i.val + 1) + t⌋ - ⌊accum x i.val + t⌋ = 1 := by omega
  unfold rounded
  rcases he with he | he
  · left
    exact_mod_cast he
  · right
    exact_mod_cast he

theorem rounded_as_basis {N k : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hsum : ∑ i, x i = (k : ℝ)) (t : ℝ) :
    ∃ B : Finset (Fin N), B.card = k ∧ rounded x t = basisVec B := by
  classical
  let B := Finset.univ.filter (fun i => rounded x t i = 1)
  have hb : rounded x t = basisVec B := by
    ext i
    rcases rounded_binary x hx t i with h | h <;> simp [B, basisVec, h]
  refine ⟨B, ?_, hb⟩
  have he := rounded_accum x t N le_rfl
  rw [accum_all, accum_all, hsum, Int.floor_natCast_add, Int.cast_add,
    Int.cast_natCast, hb, basisVec_sum] at he
  exact_mod_cast (by linarith : (B.card : ℝ) = (k : ℝ))

theorem uniform_hull_of_bounds {N k : ℕ} (hk : k ≤ N) (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hsum : ∑ i, x i = (k : ℝ)) :
    x ∈ matroidPolytope (uniformMatroid k N) := by
  apply rounded_hull x _
  · apply (Set.toFinite (Set.univ : Set (Finset (Fin N)))).image basisVec |>.subset
    rintro y ⟨B, _, rfl⟩
    exact ⟨B, Set.mem_univ B, rfl⟩
  · intro t _
    obtain ⟨B, hB, hb⟩ := rounded_as_basis x hx hsum t
    exact ⟨B, (uniform_basis_iff hk B).mpr hB, hb⟩

theorem schubert_card_le {N : ℕ} (S I : Finset (Fin N))
    (hI : (schubertMatroid N S).indep I) : I.card ≤ S.card := by
  cases N with
  | zero =>
    have h : I.card ≤ 0 := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
    omega
  | succ N => simpa [schubertMatroid] using hI 0

theorem schubert_basis_of {N : ℕ} (S B : Finset (Fin N))
    (hB : (schubertMatroid N S).indep B) (hcard : B.card = S.card) :
    isBasis (schubertMatroid N S) B := by
  refine ⟨hB, ?_⟩
  intro I hI hsub
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hcard]
  exact schubert_card_le S I hI

theorem odd_tail_card (n : ℕ) (a : Fin (2 * n)) :
    ((Finset.univ.filter (fun i : Fin (2 * n) => i.val % 2 = 1)).filter
      (fun i => a ≤ i)).card = n - a.val / 2 := by
  classical
  symm
  calc
    n - a.val / 2 = (Finset.univ : Finset (Fin (n - a.val / 2))).card := by simp
    _ = _ := by
      apply Finset.card_bij
        (fun i _ => (⟨2 * (i.val + a.val / 2) + 1, by have := a.isLt; omega⟩ : Fin (2 * n)))
      · intro i _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        omega
      · intro i _ j _ he
        have hv := congrArg Fin.val he
        apply Fin.ext
        dsimp only at hv
        omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hb
        refine ⟨⟨b.val / 2 - a.val / 2, by have := b.isLt; have := a.isLt; omega⟩,
          Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp only
        omega

theorem odd_card (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * n) => i.val % 2 = 1)).card = n := by
  cases n with
  | zero => simp
  | succ n => simpa using odd_tail_card (n + 1) 0

theorem schubert_basis_card {N : ℕ} (S B : Finset (Fin N))
    (hB : isBasis (schubertMatroid N S) B) : B.card = S.card := by
  classical
  have hle := schubert_card_le S B hB.1
  by_contra he
  have hlt : B.card < S.card := by omega
  have hS : (schubertMatroid N S).indep S := fun _ => le_rfl
  obtain ⟨i, hi, hind⟩ := (schubertMatroid N S).exchange hB.1 hS hlt
  have heq := hB.2 (insert i B) hind (Finset.subset_insert i B)
  have hm := Finset.mem_insert_self i B
  rw [heq] at hm
  exact (Finset.mem_sdiff.mp hi).2 hm

theorem hull_basic_bounds {N k : ℕ} (M : FinMatroid N)
    (hcard : ∀ B, isBasis M B → B.card = k) (x : Fin N → ℝ)
    (hx : x ∈ matroidPolytope M) :
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = (k : ℝ) := by
  have hc : Convex ℝ {y : Fin N → ℝ |
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∑ i, y i = (k : ℝ)} := by
    intro y hy z hz a b ha hb hab
    constructor
    · intro i
      change 0 ≤ a * y i + b * z i ∧ a * y i + b * z i ≤ 1
      constructor
      · exact add_nonneg (mul_nonneg ha (hy.1 i).1) (mul_nonneg hb (hz.1 i).1)
      · calc
          a * y i + b * z i ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hy.1 i).2 ha)
              (mul_le_mul_of_nonneg_left (hz.1 i).2 hb)
          _ = 1 := by linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hy.2, hz.2]
      nlinarith
  apply convexHull_min (s := {y | ∃ B, isBasis M B ∧ y = basisVec B}) ?_ hc hx
  rintro y ⟨B, hB, rfl⟩
  constructor
  · intro i
    classical
    simp only [basisVec]
    split_ifs <;> norm_num
  · rw [basisVec_sum, hcard B hB]

theorem catalan_hull_of_bounds (n : ℕ) (x : Fin (2 * n) → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hsum : ∑ i, x i = (n : ℝ))
    (hbal : ∀ k ≤ n, (k : ℝ) ≤ accum x (2 * k)) :
    x ∈ matroidPolytope (catalanMatroidStd n) := by
  classical
  apply rounded_hull x _
  · apply (Set.toFinite (Set.univ : Set (Finset (Fin (2 * n))))).image basisVec |>.subset
    rintro y ⟨B, _, rfl⟩
    exact ⟨B, Set.mem_univ B, rfl⟩
  · intro t ht
    obtain ⟨B, hB, hb⟩ := rounded_as_basis x hx hsum t
    refine ⟨B, ?_, hb⟩
    apply schubert_basis_of
    · intro a
      have hk : a.val / 2 ≤ n := by have := a.isLt; omega
      have hlow : ((a.val / 2 : ℕ) : ℝ) ≤ accum (rounded x t) (2 * (a.val / 2)) := by
        rw [rounded_accum x t _ (by omega)]
        have hf : ⌊((a.val / 2 : ℕ) : ℝ) + t⌋ ≤ ⌊accum x (2 * (a.val / 2)) + t⌋ :=
          Int.floor_mono (by linarith [hbal (a.val / 2) hk])
        rw [Int.floor_natCast_add] at hf
        have hr := Int.cast_le (R := ℝ) |>.mpr hf
        simp only [Int.cast_add, Int.cast_natCast] at hr
        linarith
      have hsub : Finset.univ.filter (fun i : Fin (2 * n) => i.val < 2 * (a.val / 2)) ⊆
          Finset.univ.filter (fun i : Fin (2 * n) => i < a) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_iff_val_lt_val] at hi ⊢
        omega
      have hmono : accum (rounded x t) (2 * (a.val / 2)) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i < a), basisVec B i := by
        rw [hb]
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        simp only [basisVec]
        split_ifs <;> norm_num
      have hcnt : ((a.val / 2 : ℕ) : ℝ) ≤ ((B.filter (fun i => i < a)).card : ℝ) := by
        have hc : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i < a), basisVec B i) =
            ((B.filter (fun i => i < a)).card : ℝ) := by
          simp only [basisVec, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.filter_inter]
          congr 2
          ext i
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hc] at hmono
        exact hlow.trans hmono
      have hsplit := Finset.card_filter_add_card_filter_not (s := B) (p := fun i => i < a)
      have hsplit' : (B.filter (fun i => i < a)).card + (B.filter (fun i => a ≤ i)).card = n := by
        simpa [not_lt, hB] using hsplit
      have hcnt' : a.val / 2 ≤ (B.filter (fun i => i < a)).card := by exact_mod_cast hcnt
      change (B.filter (fun i => a ≤ i)).card ≤
        ((Finset.univ.filter (fun i : Fin (2 * n) => i.val % 2 = 1)).filter (fun i => a ≤ i)).card
      rw [odd_tail_card]
      omega
    · simpa [odd_card] using hB

def cyclic {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (r : ℕ) : Fin N → ℝ :=
  fun i => x ⟨(i.val + r) % N, Nat.mod_lt _ hN⟩

theorem cyclic_accum {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    (r : ℕ) (hr : r < N) (k : ℕ) (hk : k ≤ N) :
    accum (cyclic hN x r) k =
      if r + k < N then accum x (r + k) - accum x r
      else accum x N + accum x (r + k - N) - accum x r := by
  induction k with
  | zero => simp [accum_zero, hr]
  | succ k ih =>
    have hkN : k < N := by omega
    rw [show k + 1 = (⟨k, hkN⟩ : Fin N).val + 1 from rfl, accum_step,
      ih (by omega)]
    change (if r + k < N then accum x (r + k) - accum x r
      else accum x N + accum x (r + k - N) - accum x r) +
      x ⟨(k + r) % N, Nat.mod_lt _ hN⟩ = _
    by_cases h₀ : r + k < N
    · rw [if_pos h₀]
      have hmod : (k + r) % N = r + k := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have he : (⟨(k + r) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨r + k, h₀⟩ := Fin.ext hmod
      rw [he]
      have hstep := accum_step x (⟨r + k, h₀⟩ : Fin N)
      change accum x (r + k + 1) = accum x (r + k) + x ⟨r + k, h₀⟩ at hstep
      by_cases h₁ : r + (k + 1) < N
      · rw [if_pos h₁]
        rw [show r + (k + 1) = r + k + 1 by omega, hstep]
        ring
      · rw [if_neg h₁]
        have heq : r + k + 1 = N := by omega
        have hz : r + (k + 1) - N = 0 := by omega
        rw [hz, accum_zero]
        rw [heq] at hstep
        linarith
    · rw [if_neg h₀]
      have h₁ : ¬r + (k + 1) < N := by omega
      rw [if_neg h₁]
      have hlt : r + k - N < N := by omega
      have hmod : (k + r) % N = r + k - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have he : (⟨(k + r) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨r + k - N, hlt⟩ := Fin.ext hmod
      rw [he]
      have hstep := accum_step x (⟨r + k - N, hlt⟩ : Fin N)
      change accum x (r + k - N + 1) = accum x (r + k - N) + x ⟨r + k - N, hlt⟩ at hstep
      rw [show r + (k + 1) - N = r + k - N + 1 by omega, hstep]
      ring

theorem cyclic_sum {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    (r : ℕ) (hr : r < N) : ∑ i, cyclic hN x r i = ∑ i, x i := by
  have he := cyclic_accum hN x r hr N le_rfl
  rw [accum_all, if_neg (by omega), show r + N - N = r by omega, accum_all] at he
  linarith

theorem cyclic_bounds {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (r : ℕ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ i, 0 ≤ cyclic hN x r i ∧ cyclic hN x r i ≤ 1 := by
  intro i
  exact hx _

theorem cyclic_bounds_back {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    (r : ℕ) (hr : r < N)
    (hx : ∀ i, 0 ≤ cyclic hN x r i ∧ cyclic hN x r i ≤ 1) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  intro i
  let j : Fin N := ⟨(i.val + N - r) % N, Nat.mod_lt _ hN⟩
  have he : (j.val + r) % N = i.val := by
    dsimp only [j]
    rw [Nat.mod_add_mod]
    rw [show i.val + N - r + r = i.val + N by omega]
    simp only [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have he' : (⟨(j.val + r) % N, Nat.mod_lt _ hN⟩ : Fin N) = i := Fin.ext he
  simpa only [cyclic, he'] using hx j

theorem exists_balanced_rotation (n : ℕ) (hn : 0 < n) (x : Fin (2 * n) → ℝ)
    (hsum : ∑ i, x i = (n : ℝ)) :
    ∃ m : Fin n, ∀ k ≤ n,
      (k : ℝ) ≤ accum (cyclic (by omega : 0 < 2 * n) x (2 * m.val)) (2 * k) := by
  classical
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun i => accum x (2 * i.val) - (i.val : ℝ))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨m, ?_⟩
  intro k hk
  rw [cyclic_accum _ x (2 * m.val) (by have := m.isLt; omega) (2 * k) (by omega)]
  by_cases hmk : m.val + k < n
  · rw [if_pos (by omega)]
    have h := hm ⟨m.val + k, hmk⟩ (Finset.mem_univ _)
    simp only [Fin.val_mk, Nat.cast_add] at h
    rw [show 2 * m.val + 2 * k = 2 * (m.val + k) by omega]
    linarith
  · rw [if_neg (by omega), accum_all, hsum]
    have hlt : m.val + k - n < n := by have := m.isLt; omega
    have h := hm ⟨m.val + k - n, hlt⟩ (Finset.mem_univ _)
    simp only [Fin.val_mk] at h
    have hcast : ((m.val + k - n : ℕ) : ℝ) = (m.val : ℝ) + (k : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hcast] at h
    rw [show 2 * m.val + 2 * k - 2 * n = 2 * (m.val + k - n) by omega]
    linarith

theorem solution : Audit.A1640.claim_5 := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hN : 0 < 2 * n := by omega
  have hnk : n ≤ 2 * n := by omega
  ext x
  constructor
  · intro hx
    obtain ⟨hbound, hsum⟩ := hull_basic_bounds (uniformMatroid n (2 * n))
      (fun B hB => (uniform_basis_iff hnk B).mp hB) x hx
    obtain ⟨m, hbal⟩ := exists_balanced_rotation n hn0 x hsum
    apply Set.mem_iUnion.mpr
    refine ⟨m, ?_⟩
    change cyclic hN x (2 * m.val) ∈ matroidPolytope (catalanMatroidStd n)
    apply catalan_hull_of_bounds n _ (cyclic_bounds hN x (2 * m.val) hbound)
    · rw [cyclic_sum hN x (2 * m.val) (by have := m.isLt; omega)]
      exact hsum
    · exact hbal
  · intro hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    change cyclic hN x (2 * m.val) ∈ matroidPolytope (catalanMatroidStd n) at hm
    have hcard : ∀ B, isBasis (catalanMatroidStd n) B → B.card = n := by
      intro B hB
      have h := schubert_basis_card
        (Finset.univ.filter (fun i : Fin (2 * n) => i.val % 2 = 1)) B hB
      simpa only [odd_card] using h
    obtain ⟨hbound, hsum⟩ := hull_basic_bounds (catalanMatroidStd n) hcard _ hm
    apply uniform_hull_of_bounds hnk x
    · exact cyclic_bounds_back hN x (2 * m.val) (by have := m.isLt; omega) hbound
    · rw [cyclic_sum hN x (2 * m.val) (by have := m.isLt; omega)] at hsum
      exact hsum

end Sub.S2202
