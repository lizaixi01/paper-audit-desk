import Mathlib
import Audit.A3774

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9470

open Audit.A3774
open scoped BigOperators

theorem sum_sq_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) :
    (∑ v : β, ((Finset.univ.filter fun x => f x = v).card) ^ 2) =
      (Finset.univ.filter fun p : α × α => f p.1 = f p.2).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun p : α × α => f p.1 = f p.2)
    (t := Finset.univ) (f := fun p : α × α => f p.1) (by simp)]
  apply Finset.sum_congr rfl
  intro v _
  have hset : (Finset.univ.filter fun p : α × α => f p.1 = f p.2).filter
        (fun p => f p.1 = v) =
      (Finset.univ.filter fun x => f x = v) ×ˢ
        (Finset.univ.filter fun x => f x = v) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1.symm.trans h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2.symm, h1⟩
  rw [hset, Finset.card_product]
  ring

theorem two_ne_zero_of_card_odd {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd2 : addOrderOf (1 : F) ∣ 2 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    simp [h2]
  have hne1 : addOrderOf (1 : F) ≠ 1 := by
    intro h
    rw [AddMonoid.addOrderOf_eq_one_iff] at h
    exact one_ne_zero h
  have hpos : 0 < addOrderOf (1 : F) := addOrderOf_pos (1 : F)
  have hle : addOrderOf (1 : F) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  have hord : addOrderOf (1 : F) = 2 := by omega
  have hdvdcard : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvdcard)

theorem ringChar_ne_two_of_card_odd {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have hev := FiniteField.even_card_of_char_two h2
  exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_iff.mpr hev)

theorem pow_half_eq_chi {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (x : F) :
    x ^ ((Fintype.card F - 1) / 2) = (quadraticChar F x : F) := by
  classical
  set q := Fintype.card F with hqdef
  have hq2 : 2 ≤ q := by
    have h := Fintype.one_lt_card (α := F)
    omega
  have hq3 : 3 ≤ q := by
    rcases hodd with ⟨m, hm⟩
    omega
  by_cases hx : x = 0
  · subst hx
    simp [quadraticChar_zero, zero_pow (show (q - 1) / 2 ≠ 0 by omega)]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q - 1 := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (fun u _ => hg u)
    have hcard : Nat.card (Subgroup.zpowers g) = Fintype.card Fˣ := by
      rw [htop, Nat.card_eq_fintype_card, Fintype.card_congr Subgroup.topEquiv.toEquiv]
    rw [Nat.card_zpowers, Fintype.card_units] at hcard
    exact hcard
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
  have hsq_iff : IsSquare x ↔ Even k := by
    constructor
    · rintro ⟨y, rfl⟩
      have hy : y ≠ 0 := by
        intro hy0
        rw [hy0, mul_zero] at hx
        exact hx rfl
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy))
      have hunit : g ^ k = g ^ (2 * m) := by
        have hval : ((g ^ m : Fˣ) : F) = y := by rw [hm]; simp
        have hxval : ((g ^ k : Fˣ) : F) = y * y := by
          rw [hk]; simp
        have hyval : ((g ^ (2 * m) : Fˣ) : F) = y * y := by
          rw [show 2 * m = m + m by ring]
          simp [zpow_add, hval]
        apply Units.ext
        rw [hxval, hyval]
      have hmodeq : k ≡ 2 * m [ZMOD orderOf g] :=
        (zpow_eq_zpow_iff_modEq).mp hunit
      rw [hord] at hmodeq
      have heven_ord : Even ((q - 1 : ℕ) : ℤ) := by
        rcases hodd with ⟨t, ht⟩
        use t
        simp [ht]
        omega
      have : Even (k - 2 * m) := by
        have h := Int.modEq_iff_dvd.mp hmodeq.symm
        obtain ⟨t, ht⟩ := h
        obtain ⟨s, hs⟩ := heven_ord
        use s * t
        rw [ht, hs]
        ring
      obtain ⟨t, ht⟩ := this
      use m + t
      omega
    · rintro ⟨m, rfl⟩
      refine ⟨((g ^ m : Fˣ) : F), ?_⟩
      have hval : ((g ^ (2 * m) : Fˣ) : F) = x := by
        rw [show 2 * m = m + m by ring, hk]; simp
      rw [← hval, show 2 * m = m + m by ring]
      simp [zpow_add, sq]
  have hchi : quadraticChar F x = if Even k then 1 else -1 := by
    by_cases hk_even : Even k
    · rw [if_pos hk_even]
      exact (quadraticChar_one_iff_isSquare hx).mpr (hsq_iff.mpr hk_even)
    · rw [if_neg hk_even]
      exact quadraticChar_neg_one_iff_not_isSquare.mpr
        (fun hs => hk_even (hsq_iff.mp hs))
  have hgz : g ^ ((q - 1) / 2) = -1 := by
    have hsq : (g ^ ((q - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have hmul : (q - 1) / 2 * 2 = q - 1 := by
        rcases hodd with ⟨t, ht⟩
        omega
      rw [hmul, ← hord, pow_orderOf_eq_one]
    have hne : g ^ ((q - 1) / 2) ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ (q - 1) / 2 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hpos : 0 < (q - 1) / 2 := by omega
      have hlt : (q - 1) / 2 < q - 1 := by omega
      exact not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd)
    have hval_sq : ((g ^ ((q - 1) / 2) : Fˣ) : F) ^ 2 = 1 := by
      have h := congrArg Units.val hsq
      simpa using h
    rcases (sq_eq_one_iff.mp hval_sq) with h1 | h1
    · exfalso
      apply hne
      apply Units.ext
      simpa using h1
    · apply Units.ext
      simpa using h1
  have hpow : x ^ ((q - 1) / 2) = if Even k then (1 : F) else -1 := by
    have hunit : (Units.mk0 x hx) ^ ((q - 1) / 2) =
        (-1 : Fˣ) ^ k := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm k (((q - 1) / 2 : ℕ) : ℤ),
        zpow_mul, zpow_natCast, hgz]
    have hval := congrArg Units.val hunit
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hval
    rw [hval]
    by_cases hk_even : Even k
    · rw [if_pos hk_even, hk_even.neg_one_zpow]
      simp
    · rw [if_neg hk_even, (Int.not_even_iff_odd.mp hk_even).neg_one_zpow]
      simp
  rw [hpow, hchi]
  by_cases hk_even : Even k <;> simp [hk_even]

theorem s_eq_chi_mul {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (x : F) :
    x ^ ((Fintype.card F + 1) / 2) = (quadraticChar F x : F) * x := by
  set q := Fintype.card F with hqdef
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := by
      have h := Fintype.one_lt_card (α := F)
      omega
    rcases hodd with ⟨m, hm⟩
    omega
  have hexp : (q + 1) / 2 = (q - 1) / 2 + 1 := by
    rcases hodd with ⟨m, hm⟩
    omega
  rw [hexp, pow_succ, pow_half_eq_chi hodd]

theorem chi_sum_rest {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    (∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F x) = -1 ∧
    (∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F (x - 1)) =
      -quadraticChar F (-1) ∧
    (∑ x ∈ Finset.univ \ {0, 1},
      quadraticChar F x * quadraticChar F (x - 1)) = -1 := by
  classical
  have hsum : ∑ x : F, quadraticChar F x = 0 :=
    quadraticChar_sum_zero (ringChar_ne_two_of_card_odd hodd)
  have hchi1 : quadraticChar F (1 : F) = 1 := by
    exact (quadraticChar_one_iff_isSquare one_ne_zero).mpr ⟨1, by simp⟩
  have hrest : (∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F x) = -1 := by
    have hsplit : (∑ x : F, quadraticChar F x) =
        quadraticChar F 0 + quadraticChar F 1 +
          ∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F x := by
      rw [← Finset.sum_sdiff (Finset.subset_univ {0, 1})]
      simp [Finset.sum_pair (show (0 : F) ≠ 1 by exact zero_ne_one)]
    rw [hsum, quadraticChar_zero, hchi1] at hsplit
    omega
  refine ⟨hrest, ?_, ?_⟩
  · have hbij : (∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F (x - 1)) =
        ∑ y ∈ Finset.univ \ {-1, 0}, quadraticChar F y := by
      apply Finset.sum_bij (fun x _ => x - 1)
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx ⊢
        constructor
        · intro h
          apply hx.1
          have : x = 0 := by linear_combination h
          exact this
        · intro h
          apply hx.2
          have : x = 1 := by linear_combination h
          exact this
      · intro x _ y _ hxy
        have : x = y := by linear_combination hxy
        exact this
      · intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy
        refine ⟨y + 1, ?_, by ring⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro h
          apply hy.1
          have : y = -1 := by linear_combination h
          exact this
        · intro h
          apply hy.2
          have : y = 0 := by linear_combination h
          exact this
      · intro x _
        rfl
    rw [hbij]
    have hsplit : (∑ x : F, quadraticChar F x) =
        quadraticChar F (-1) + quadraticChar F 0 +
          ∑ y ∈ Finset.univ \ {-1, 0}, quadraticChar F y := by
      rw [← Finset.sum_sdiff (Finset.subset_univ {-1, 0})]
      have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      simp [Finset.sum_pair hne]
    rw [hsum, quadraticChar_zero] at hsplit
    omega
  · have hterm : ∀ x ∈ Finset.univ \ ({0, 1} : Finset F),
        quadraticChar F x * quadraticChar F (x - 1) =
          quadraticChar F (1 - x⁻¹) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx
      have hx0 : x ≠ 0 := hx.1
      have hx1 : x ≠ 1 := hx.2
      have hfact : 1 - x⁻¹ = (x - 1) * x⁻¹ := by
        field_simp
      rw [hfact, map_mul]
      have hchi_inv : quadraticChar F x⁻¹ = quadraticChar F x := by
        have hprod : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hx0, hchi1]
        rcases quadraticChar_dichotomy hx0 with h | h <;> rw [h] at hprod ⊢ <;> omega
      rw [hchi_inv]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hbij : (∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F (1 - x⁻¹)) =
        ∑ y ∈ Finset.univ \ {0, 1}, quadraticChar F y := by
      apply Finset.sum_bij (fun x _ => 1 - x⁻¹)
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx ⊢
        constructor
        · intro h
          apply hx.2
          have hinv : x⁻¹ = 1 := by linear_combination -h
          have : x = 1 := by
            rw [← inv_eq_one] at hinv
            simpa using hinv
          exact this
        · intro h
          apply hx.1
          have hinv : x⁻¹ = 0 := by linear_combination -h
          exact inv_eq_zero.mp hinv
      · intro x hx y hy hxy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx hy
        have hinv : x⁻¹ = y⁻¹ := by linear_combination -hxy
        exact inv_injective hinv
      · intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy
        refine ⟨(1 - y)⁻¹, ?_, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · exact inv_ne_zero (sub_ne_zero.mpr (Ne.symm hy.2))
          · intro h
            apply hy.1
            have h1 : (1 - y)⁻¹ = 1 := h
            rw [inv_eq_one] at h1
            have : y = 0 := by linear_combination -h1
            exact this
        · have hne : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.2)
          rw [inv_inv]
          ring
      · intro x _
        rfl
    rw [hbij, hrest]

theorem type_count {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {ε δ : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    (((Finset.univ \ {0, 1}).filter
      (fun x => quadraticChar F x = ε ∧ quadraticChar F (x - 1) = δ)).card : ℚ) =
      ((Fintype.card F : ℚ) - 2 - ε - δ * quadraticChar F (-1) - ε * δ) / 4 := by
  classical
  obtain ⟨hsum1, hsum2, hsum3⟩ := chi_sum_rest hodd
  have hcard_rest : ((Finset.univ \ ({0, 1} : Finset F)).card : ℚ) =
      (Fintype.card F : ℚ) - 2 := by
    have h01 : ({0, 1} : Finset F).card = 2 := by
      rw [Finset.card_pair zero_ne_one]
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ ({0, 1} : Finset F))
    rw [Finset.card_univ, h01] at h
    have hq2 : 2 ≤ Fintype.card F := by
      have hlt := Fintype.one_lt_card (α := F)
      omega
    have hcast : (((Finset.univ \ ({0, 1} : Finset F)).card : ℚ)) =
        (Fintype.card F : ℚ) - 2 := by
      have hnat : (Finset.univ \ ({0, 1} : Finset F)).card + 2 = Fintype.card F := by
        omega
      have := congrArg (fun n : ℕ => (n : ℚ)) hnat
      simp at this
      linarith
    exact hcast
  have hindicator : ∀ x ∈ Finset.univ \ ({0, 1} : Finset F),
      (if quadraticChar F x = ε ∧ quadraticChar F (x - 1) = δ then (1 : ℚ) else 0) =
        (1 + (ε : ℚ) * (quadraticChar F x : ℚ)) *
          (1 + (δ : ℚ) * (quadraticChar F (x - 1) : ℚ)) / 4 := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    have hx0 : x ≠ 0 := hx.1
    have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2
    rcases quadraticChar_dichotomy hx0 with h1 | h1 <;>
      rcases quadraticChar_dichotomy hx1 with h2 | h2 <;>
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      simp [h1, h2] <;> push_cast <;> norm_num
  have hcount : (((Finset.univ \ {0, 1}).filter
        (fun x => quadraticChar F x = ε ∧ quadraticChar F (x - 1) = δ)).card : ℚ) =
      ∑ x ∈ Finset.univ \ {0, 1},
        (1 + (ε : ℚ) * (quadraticChar F x : ℚ)) *
          (1 + (δ : ℚ) * (quadraticChar F (x - 1) : ℚ)) / 4 := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    rw [hindicator x hx]
  rw [hcount]
  have hexpand : ∀ x : F,
      (1 + (ε : ℚ) * (quadraticChar F x : ℚ)) *
          (1 + (δ : ℚ) * (quadraticChar F (x - 1) : ℚ)) / 4 =
        (1 + (ε : ℚ) * (quadraticChar F x : ℚ) +
          (δ : ℚ) * (quadraticChar F (x - 1) : ℚ) +
          ((ε * δ : ℤ) : ℚ) *
            ((quadraticChar F x : ℚ) * (quadraticChar F (x - 1) : ℚ))) / 4 := by
    intro x
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun x _ => hexpand x), ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_const : (∑ _x ∈ Finset.univ \ ({0, 1} : Finset F), (1 : ℚ)) =
      (Fintype.card F : ℚ) - 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_rest]
  have hsum_eps : (∑ x ∈ Finset.univ \ ({0, 1} : Finset F),
      (ε : ℚ) * quadraticChar F x) = -ε := by
    rw [← Finset.mul_sum]
    have hcast : ((∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F x : ℤ) : ℚ) = -1 := by
      rw [hsum1]
      norm_num
    rw [Int.cast_sum] at hcast
    rw [hcast]
    ring
  have hsum_delta : (∑ x ∈ Finset.univ \ ({0, 1} : Finset F),
      (δ : ℚ) * quadraticChar F (x - 1)) = -δ * quadraticChar F (-1) := by
    rw [← Finset.mul_sum]
    have hcast : ((∑ x ∈ Finset.univ \ {0, 1}, quadraticChar F (x - 1) : ℤ) : ℚ) =
        -(quadraticChar F (-1) : ℚ) := by
      rw [hsum2]
      push_cast
      ring
    rw [Int.cast_sum] at hcast
    rw [hcast]
    ring
  have hsum_prod : (∑ x ∈ Finset.univ \ ({0, 1} : Finset F),
      ((ε * δ : ℤ) : ℚ) *
        ((quadraticChar F x : ℚ) * (quadraticChar F (x - 1) : ℚ))) =
      -(ε * δ) := by
    rw [← Finset.mul_sum]
    have hcast : ((∑ x ∈ Finset.univ \ {0, 1},
        quadraticChar F x * quadraticChar F (x - 1) : ℤ) : ℚ) = -1 := by
      rw [hsum3]
      norm_num
    rw [Int.cast_sum] at hcast
    simp only [Int.cast_mul] at hcast
    rw [hcast]
    push_cast
    ring
  rw [hsum_const, hsum_eps, hsum_delta, hsum_prod]
  push_cast
  ring

theorem f_value_cases {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x ^ ((Fintype.card F + 1) / 2) + (x - 1) ^ ((Fintype.card F + 1) / 2) = 1 ↔
      quadraticChar F x = 1 ∧ quadraticChar F (x - 1) = -1) ∧
    (x ^ ((Fintype.card F + 1) / 2) + (x - 1) ^ ((Fintype.card F + 1) / 2) = -1 ↔
      quadraticChar F x = -1 ∧ quadraticChar F (x - 1) = 1) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_odd hodd
  rw [s_eq_chi_mul hodd x, s_eq_chi_mul hodd (x - 1)]
  rcases quadraticChar_dichotomy hx0 with h1 | h1 <;>
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx1) with h2c | h2c <;>
    rw [h1, h2c] <;> simp only [Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, mul_one] <;>
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exfalso
    apply hx1
    have h2x : (2 : F) * x = 2 * 1 := by linear_combination h
    exact mul_left_cancel₀ h2 h2x
  · omega
  · exfalso
    apply hx0
    have h2x : (2 : F) * x = 2 * 0 := by linear_combination h
    exact mul_left_cancel₀ h2 h2x
  · omega
  · simp
  · ring
  · exfalso
    apply h2
    linear_combination h
  · omega
  · exfalso
    apply h2
    linear_combination -h
  · omega
  · simp
  · ring
  · exfalso
    apply hx0
    have h2x : (2 : F) * x = 2 * 0 := by linear_combination -h
    exact mul_left_cancel₀ h2 h2x
  · omega
  · exfalso
    apply hx1
    have h2x : (2 : F) * x = 2 * 1 := by linear_combination -h
    exact mul_left_cancel₀ h2 h2x
  · omega

def sFun {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) : F :=
  (quadraticChar F x : F) * x

def fFun {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) : F :=
  sFun x + sFun (x - 1)

theorem sFun_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    sFun (0 : F) = 0 := by
  simp [sFun, quadraticChar_zero]

theorem sFun_one {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    sFun (1 : F) = 1 := by
  have hchi : quadraticChar F (1 : F) = 1 :=
    (quadraticChar_one_iff_isSquare one_ne_zero).mpr ⟨1, by simp⟩
  simp [sFun, hchi]

theorem sFun_eq_zero_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {x : F} : sFun x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rcases quadraticChar_dichotomy hx with hchi | hchi <;>
      simp [sFun, hchi] at h <;> exact hx h
  · intro h
    rw [h, sFun_zero]

theorem chi_neg_mul {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (x : F) : quadraticChar F (-x) = quadraticChar F (-1) * quadraticChar F x := by
  have h : (-x) = (-1) * x := by ring
  rw [h, map_mul]

theorem sFun_neg {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (x : F) : sFun (-x) = -(quadraticChar F (-1) : F) * sFun x := by
  show (quadraticChar F (-x) : F) * (-x) =
    -(quadraticChar F (-1) : F) * ((quadraticChar F x : F) * x)
  rw [chi_neg_mul]
  push_cast
  ring

theorem sFun_mul {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (t x : F) : sFun (t * x) = ((quadraticChar F t : F) * t) * sFun x := by
  simp only [sFun, map_mul]
  push_cast
  ring

theorem sFun_eq_of_type {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {x : F} {ε : ℤ} (h : quadraticChar F x = ε) :
    sFun x = (ε : F) * x := by
  simp [sFun, h]

theorem fFun_eq_of_type {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {x : F} {ε δ : ℤ} (h1 : quadraticChar F x = ε)
    (h2 : quadraticChar F (x - 1) = δ) :
    fFun x = (ε : F) * x + (δ : F) * (x - 1) := by
  simp [fFun, sFun_eq_of_type h1, sFun_eq_of_type h2]

theorem fFun_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    fFun (0 : F) = -(quadraticChar F (-1) : F) := by
  have h : sFun (-1 : F) = (quadraticChar F (-1) : F) * (-1) := by
    simp [sFun]
  simp [fFun, sFun_zero, h]

theorem fFun_one {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    fFun (1 : F) = 1 := by
  simp [fFun, sFun_one, sFun_zero]

theorem sFun_eq_imp {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {x y : F} (h : sFun x = sFun y) : y = x ∨ y = -x := by
  by_cases hx : x = 0
  · subst hx
    rw [sFun_zero] at h
    exact Or.inl (sFun_eq_zero_iff.mp h.symm)
  by_cases hy : y = 0
  · subst hy
    rw [sFun_zero] at h
    exact absurd (sFun_eq_zero_iff.mp h) hx
  rcases quadraticChar_dichotomy hx with h1 | h1 <;>
    rcases quadraticChar_dichotomy hy with h2 | h2 <;>
    rw [sFun_eq_of_type h1, sFun_eq_of_type h2] at h
  · left
    have : x = y := by
      have h' : (1 : F) * x = (1 : F) * y := by exact_mod_cast h
      simpa using h'
    exact this.symm
  · right
    have h' : (1 : F) * x = (-1 : F) * y := by exact_mod_cast h
    have : x = -y := by linear_combination h'
    linear_combination this
  · right
    have h' : (-1 : F) * x = (1 : F) * y := by exact_mod_cast h
    have : y = -x := by linear_combination -h'
    exact this
  · left
    have h' : (-1 : F) * x = (-1 : F) * y := by exact_mod_cast h
    have : x = y := by linear_combination -h'
    exact this.symm

theorem card_filter_q {α : Type} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    ((Finset.univ.filter p).card : ℚ) =
      ∑ x : α, (if p x then (1 : ℚ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

theorem fFun_eq_one_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    fFun x = 1 ↔ quadraticChar F x = 1 ∧ quadraticChar F (x - 1) = -1 := by
  have h := (f_value_cases hodd hx0 hx1).1
  have hfun : fFun x = x ^ ((Fintype.card F + 1) / 2) +
      (x - 1) ^ ((Fintype.card F + 1) / 2) := by
    simp only [fFun, sFun, ← s_eq_chi_mul hodd x, ← s_eq_chi_mul hodd (x - 1)]
  rw [hfun]
  exact h

theorem fFun_eq_neg_one_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    fFun x = -1 ↔ quadraticChar F x = -1 ∧ quadraticChar F (x - 1) = 1 := by
  have h := (f_value_cases hodd hx0 hx1).2
  have hfun : fFun x = x ^ ((Fintype.card F + 1) / 2) +
      (x - 1) ^ ((Fintype.card F + 1) / 2) := by
    simp only [fFun, sFun, ← s_eq_chi_mul hodd x, ← s_eq_chi_mul hodd (x - 1)]
  rw [hfun]
  exact h

theorem type_card_q {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    (((Finset.univ \ {0, 1}).filter
      (fun x => quadraticChar F x = ε ∧ quadraticChar F (x - 1) = δ)).card : ℚ) =
      ∑ x : F, (if quadraticChar F x = ε ∧ quadraticChar F (x - 1) = δ
        then (1 : ℚ) else 0) := by
  classical
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hxnot
  by_cases hcond : quadraticChar F x = ε ∧ quadraticChar F (x - 1) = δ
  · exfalso
    have hx01 : x = 0 ∨ x = 1 := by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · have himp : ¬x = 0 → x = 1 := by simpa using hxnot
        exact Or.inr (himp h0)
    rcases hx01 with hx0 | hx1
    · rw [hx0, quadraticChar_zero] at hcond
      rcases hε with h | h <;> omega
    · rw [hx1] at hcond
      simp at hcond
      rcases hδ with h | h <;> omega
  · rw [if_neg hcond]

theorem card_fFun_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    ((Finset.univ.filter (fun x : F => fFun x = 1)).card : ℚ) =
      1 + (((Finset.univ \ {0, 1}).filter
        (fun x => quadraticChar F x = 1 ∧
          quadraticChar F (x - 1) = -1)).card : ℚ) +
        (if quadraticChar F (-1) = -1 then (1 : ℚ) else 0) := by
  classical
  have hc : quadraticChar F (-1) = 1 ∨ quadraticChar F (-1) = -1 :=
    quadraticChar_dichotomy (show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero)
  have hne : (-1 : F) ≠ 1 := by
    intro h
    have h2 := two_ne_zero_of_card_odd hodd
    apply h2
    linear_combination -h
  rw [card_filter_q, type_card_q (Or.inl rfl) (Or.inr rfl)]
  have hpoint : ∀ x : F, (if fFun x = 1 then (1 : ℚ) else 0) =
      (if x = 1 then (1 : ℚ) else 0) +
        (if quadraticChar F x = 1 ∧ quadraticChar F (x - 1) = -1
          then (1 : ℚ) else 0) +
        (if x = 0 ∧ quadraticChar F (-1) = -1 then (1 : ℚ) else 0) := by
    intro x
    by_cases hx1 : x = 1
    · subst hx1
      simp [fFun_one, quadraticChar_zero]
    by_cases hx0 : x = 0
    · subst hx0
      rcases hc with h | h <;> simp [fFun_zero, h, quadraticChar_zero, hne]
    · have hiff := fFun_eq_one_iff hodd hx0 hx1
      by_cases hcond : quadraticChar F x = 1 ∧ quadraticChar F (x - 1) = -1 <;>
        simp [hx0, hx1, hcond, hiff]
  rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hone : (∑ x : F, (if x = 1 then (1 : ℚ) else 0)) = 1 := by simp
  have hzero : (∑ x : F,
      (if x = 0 ∧ quadraticChar F (-1) = -1 then (1 : ℚ) else 0)) =
      (if quadraticChar F (-1) = -1 then (1 : ℚ) else 0) := by
    by_cases h : quadraticChar F (-1) = -1
    · simp only [h, and_true, if_true]
      simp
    · simp only [h, and_false, if_false]
      simp
  rw [hone, hzero]

theorem card_fFun_eq_neg_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    ((Finset.univ.filter (fun x : F => fFun x = -1)).card : ℚ) =
      (((Finset.univ \ {0, 1}).filter
        (fun x => quadraticChar F x = -1 ∧
          quadraticChar F (x - 1) = 1)).card : ℚ) +
        (if quadraticChar F (-1) = 1 then (1 : ℚ) else 0) := by
  classical
  have hc : quadraticChar F (-1) = 1 ∨ quadraticChar F (-1) = -1 :=
    quadraticChar_dichotomy (show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_odd hodd
  have hne : (-1 : F) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  rw [card_filter_q, type_card_q (Or.inr rfl) (Or.inl rfl)]
  have hpoint : ∀ x : F, (if fFun x = -1 then (1 : ℚ) else 0) =
      (if quadraticChar F x = -1 ∧ quadraticChar F (x - 1) = 1
        then (1 : ℚ) else 0) +
        (if x = 0 ∧ quadraticChar F (-1) = 1 then (1 : ℚ) else 0) := by
    intro x
    by_cases hx1 : x = 1
    · subst hx1
      have hne : (1 : F) ≠ -1 := by
        intro h
        apply h2
        linear_combination h
      simp [fFun_one, hne, quadraticChar_zero]
    by_cases hx0 : x = 0
    · subst hx0
      rcases hc with h | h <;> simp [fFun_zero, h, quadraticChar_zero, Ne.symm hne]
    · have hiff := fFun_eq_neg_one_iff hodd hx0 hx1
      by_cases hcond : quadraticChar F x = -1 ∧ quadraticChar F (x - 1) = 1 <;>
        simp [hx0, hx1, hcond, hiff]
  rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_add_distrib]
  have hzero : (∑ x : F,
      (if x = 0 ∧ quadraticChar F (-1) = 1 then (1 : ℚ) else 0)) =
      (if quadraticChar F (-1) = 1 then (1 : ℚ) else 0) := by
    by_cases h : quadraticChar F (-1) = 1
    · simp only [h, and_true, if_true]
      simp
    · simp only [h, and_false, if_false]
      simp
  rw [hzero]

theorem card_fFun_eq_two_mul_sub_one {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (hodd : Odd (Fintype.card F)) {u : F}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ((Finset.univ.filter (fun x : F => fFun x = 2 * u - 1)).card : ℚ) =
      (if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
        then (1 : ℚ) else 0) +
        (if quadraticChar F (1 - u) = -1 ∧ quadraticChar F ((1 - u) - 1) = -1
          then (1 : ℚ) else 0) := by
  classical
  have hc : quadraticChar F (-1) = 1 ∨ quadraticChar F (-1) = -1 :=
    quadraticChar_dichotomy (show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_odd hodd
  rw [card_filter_q]
  have hpoint : ∀ x : F, (if fFun x = 2 * u - 1 then (1 : ℚ) else 0) =
      (if x = u ∧ quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
        then (1 : ℚ) else 0) +
        (if x = 1 - u ∧ quadraticChar F (1 - u) = -1 ∧
            quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hne : fFun (0 : F) ≠ 2 * u - 1 := by
        rw [fFun_zero]
        rcases hc with h | h <;> rw [h] <;> intro heq
        · apply hu0
          have heq' : (-1 : F) = 2 * u - 1 := by exact_mod_cast heq
          have h2u : (2 : F) * u = 2 * 0 := by linear_combination -heq'
          exact mul_left_cancel₀ h2 h2u
        · apply hu1
          have heq' : (1 : F) = 2 * u - 1 := by
            have hcast : (-((-1 : ℤ) : F)) = 1 := by norm_num
            rw [hcast] at heq
            exact heq
          have h2u : (2 : F) * u = 2 * 1 := by linear_combination -heq'
          exact mul_left_cancel₀ h2 h2u
      have h1u : (0 : F) ≠ 1 - u := by
        intro h
        apply hu1
        linear_combination h
      rw [if_neg hne, if_neg (by simp [Ne.symm hu0]), if_neg (by simp [h1u])]
      norm_num
    by_cases hx1 : x = 1
    · subst hx1
      have hne : fFun (1 : F) ≠ 2 * u - 1 := by
        rw [fFun_one]
        intro heq
        apply hu1
        have h2u : (2 : F) * u = 2 * 1 := by linear_combination -heq
        exact mul_left_cancel₀ h2 h2u
      have h1u : (1 : F) ≠ 1 - u := by
        intro h
        apply hu0
        linear_combination h
      rw [if_neg hne, if_neg (by simp [Ne.symm hu1]), if_neg (by simp [h1u])]
      norm_num
    rcases quadraticChar_dichotomy hx0 with hchi1 | hchi1 <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx1) with hchi2 | hchi2
    · have hf : fFun x = 2 * x - 1 := by
        rw [fFun_eq_of_type hchi1 hchi2]
        push_cast
        ring
      have hiff : fFun x = 2 * u - 1 ↔ x = u := by
        rw [hf]
        constructor
        · intro h
          have h2x : 2 * x = 2 * u := by linear_combination h
          exact mul_left_cancel₀ h2 h2x
        · intro h
          rw [h]
      have hsecond : ¬ (x = 1 - u ∧ quadraticChar F (1 - u) = -1 ∧
          quadraticChar F ((1 - u) - 1) = -1) := by
        rintro ⟨h1, h2c, -⟩
        rw [← h1, hchi1] at h2c
        omega
      by_cases hx : x = u
      · rw [if_pos (hiff.mpr hx),
          if_pos ⟨hx, by rw [← hx]; exact hchi1, by rw [← hx]; exact hchi2⟩,
          if_neg hsecond]
        norm_num
      · rw [if_neg (fun h => hx (hiff.mp h)), if_neg (by simp [hx]),
          if_neg hsecond]
        norm_num
    · have hf : fFun x = 1 := by
        rw [fFun_eq_of_type hchi1 hchi2]
        push_cast
        ring
      have hne : fFun x ≠ 2 * u - 1 := by
        rw [hf]
        intro h
        apply hu1
        have h2u : (2 : F) * u = 2 * 1 := by linear_combination -h
        exact mul_left_cancel₀ h2 h2u
      have hfirst : ¬ (x = u ∧ quadraticChar F u = 1 ∧
          quadraticChar F (u - 1) = 1) := by
        rintro ⟨h1, -, h2c⟩
        rw [← h1, hchi2] at h2c
        omega
      have hsecond : ¬ (x = 1 - u ∧ quadraticChar F (1 - u) = -1 ∧
          quadraticChar F ((1 - u) - 1) = -1) := by
        rintro ⟨h1, h2c, -⟩
        rw [← h1, hchi1] at h2c
        omega
      rw [if_neg hne, if_neg hfirst, if_neg hsecond]
      norm_num
    · have hf : fFun x = -1 := by
        rw [fFun_eq_of_type hchi1 hchi2]
        push_cast
        ring
      have hne : fFun x ≠ 2 * u - 1 := by
        rw [hf]
        intro h
        apply hu0
        have h2u : (2 : F) * u = 2 * 0 := by linear_combination -h
        exact mul_left_cancel₀ h2 h2u
      have hfirst : ¬ (x = u ∧ quadraticChar F u = 1 ∧
          quadraticChar F (u - 1) = 1) := by
        rintro ⟨h1, h2c, -⟩
        rw [← h1, hchi1] at h2c
        omega
      have hsecond : ¬ (x = 1 - u ∧ quadraticChar F (1 - u) = -1 ∧
          quadraticChar F ((1 - u) - 1) = -1) := by
        rintro ⟨h1, -, h2c⟩
        have harg : (1 - u) - 1 = x - 1 := by rw [← h1]
        rw [harg, hchi2] at h2c
        omega
      rw [if_neg hne, if_neg hfirst, if_neg hsecond]
      norm_num
    · have hf : fFun x = 1 - 2 * x := by
        rw [fFun_eq_of_type hchi1 hchi2]
        push_cast
        ring
      have hiff : fFun x = 2 * u - 1 ↔ x = 1 - u := by
        rw [hf]
        constructor
        · intro h
          have h2x : 2 * x = 2 * (1 - u) := by linear_combination -h
          exact mul_left_cancel₀ h2 h2x
        · intro h
          rw [h]
          ring
      have hfirst : ¬ (x = u ∧ quadraticChar F u = 1 ∧
          quadraticChar F (u - 1) = 1) := by
        rintro ⟨h1, h2c, -⟩
        rw [← h1, hchi1] at h2c
        omega
      by_cases hx : x = 1 - u
      · rw [if_pos (hiff.mpr hx), if_neg hfirst,
          if_pos ⟨hx, by rw [← hx]; exact hchi1, by rw [← hx]; exact hchi2⟩]
        norm_num
      · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hfirst,
          if_neg (by simp [hx])]
        norm_num
  rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_add_distrib]
  have hsum1 : (∑ x : F, (if x = u ∧ quadraticChar F u = 1 ∧
        quadraticChar F (u - 1) = 1 then (1 : ℚ) else 0)) =
      (if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
        then (1 : ℚ) else 0) := by
    by_cases h : quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
    · simp only [h, and_true, if_true]
      simp
    · simp only [h, and_false, if_false]
      simp
  have hsum2 : (∑ x : F, (if x = 1 - u ∧ quadraticChar F (1 - u) = -1 ∧
        quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0)) =
      (if quadraticChar F (1 - u) = -1 ∧
          quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0) := by
    by_cases h : quadraticChar F (1 - u) = -1 ∧
        quadraticChar F ((1 - u) - 1) = -1
    · simp only [h, and_true, if_true]
      simp
    · simp only [h, and_false, if_false]
      simp
  rw [hsum1, hsum2]

theorem sum_fFun_sq_rest {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    (∑ w ∈ Finset.univ \ ({1, -1} : Finset F),
        ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2) =
      (((Finset.univ \ {0, 1}).filter
        (fun x => quadraticChar F x = 1 ∧
          quadraticChar F (x - 1) = 1)).card : ℚ) +
        (((Finset.univ \ {0, 1}).filter
          (fun x => quadraticChar F x = -1 ∧
            quadraticChar F (x - 1) = -1)).card : ℚ) +
        (if quadraticChar F (-1) = -1 then
          2 * (((Finset.univ \ {0, 1}).filter
            (fun x => quadraticChar F x = 1 ∧
              quadraticChar F (x - 1) = 1)).card : ℚ) else 0) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_odd hodd
  have hreindex : (∑ w ∈ Finset.univ \ ({1, -1} : Finset F),
        ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2) =
      ∑ u ∈ Finset.univ \ ({0, 1} : Finset F),
        ((Finset.univ.filter (fun x : F => fFun x = 2 * u - 1)).card : ℚ) ^ 2 := by
    symm
    apply Finset.sum_bij (fun u _ => 2 * u - 1)
    · intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hu ⊢
      constructor
      · intro h
        apply hu.2
        have h2u : (2 : F) * u = 2 * 1 := by linear_combination h
        exact mul_left_cancel₀ h2 h2u
      · intro h
        apply hu.1
        have h2u : (2 : F) * u = 2 * 0 := by linear_combination h
        exact mul_left_cancel₀ h2 h2u
    · intro u _ v _ h
      have h2uv : 2 * u = 2 * v := by linear_combination h
      exact mul_left_cancel₀ h2 h2uv
    · intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw
      refine ⟨(w + 1) / 2, ?_, ?_⟩
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro h
          apply hw.2
          field_simp at h
          linear_combination h
        · intro h
          apply hw.1
          field_simp at h
          linear_combination h
      · field_simp
        ring
    · intro u _
      rfl
  rw [hreindex]
  have hterm : ∀ u ∈ Finset.univ \ ({0, 1} : Finset F),
      ((Finset.univ.filter (fun x : F => fFun x = 2 * u - 1)).card : ℚ) ^ 2 =
        (if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
          then (1 : ℚ) else 0) +
          (if quadraticChar F (1 - u) = -1 ∧
              quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0) +
          2 * ((if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
            then (1 : ℚ) else 0) *
            (if quadraticChar F (1 - u) = -1 ∧
              quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0)) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hu
    rw [card_fFun_eq_two_mul_sub_one hodd hu.1 hu.2,
      show ((1 - u) - 1 : F) = -u by ring]
    by_cases ha : quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1 <;>
      by_cases hb : quadraticChar F (1 - u) = -1 ∧
        quadraticChar F (-u) = -1
    · rw [if_pos ha, if_pos hb]; norm_num
    · rw [if_pos ha, if_neg hb]; norm_num
    · rw [if_neg ha, if_pos hb]; norm_num
    · rw [if_neg ha, if_neg hb]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_a : (∑ u ∈ Finset.univ \ ({0, 1} : Finset F),
        (if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
          then (1 : ℚ) else 0)) =
      (((Finset.univ \ {0, 1}).filter
        (fun x => quadraticChar F x = 1 ∧
          quadraticChar F (x - 1) = 1)).card : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : quadraticChar F x = 1 ∧ quadraticChar F (x - 1) = 1 <;>
      simp [h]
  have hsum_b : (∑ u ∈ Finset.univ \ ({0, 1} : Finset F),
        (if quadraticChar F (1 - u) = -1 ∧
            quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0)) =
      (((Finset.univ \ {0, 1}).filter
        (fun x => quadraticChar F x = -1 ∧
          quadraticChar F (x - 1) = -1)).card : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    symm
    apply Finset.sum_bij (fun u _ => 1 - u)
    · intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hu ⊢
      constructor
      · intro h
        apply hu.2
        linear_combination -h
      · intro h
        apply hu.1
        linear_combination -h
    · intro u _ v _ h
      linear_combination -h
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hv
      refine ⟨1 - v, ?_, by ring⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · intro h
        apply hv.2
        linear_combination -h
      · intro h
        apply hv.1
        linear_combination -h
    · intro u _
      by_cases h : quadraticChar F (1 - u) = -1 ∧
          quadraticChar F ((1 - u) - 1) = -1 <;> simp [h]
  have hcross_point : ∀ u ∈ Finset.univ \ ({0, 1} : Finset F),
      2 * ((if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
            then (1 : ℚ) else 0) *
          (if quadraticChar F (1 - u) = -1 ∧
            quadraticChar F ((1 - u) - 1) = -1 then (1 : ℚ) else 0)) =
        (if quadraticChar F (-1) = -1 then
          2 * (if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
            then (1 : ℚ) else 0) else 0) := by
    intro u _
    rw [show ((1 - u) - 1 : F) = -u by ring]
    have hchi_a : quadraticChar F (1 - u) =
        quadraticChar F (-1) * quadraticChar F (u - 1) := by
      have harg : (1 - u) = -(u - 1) := by ring
      rw [harg, chi_neg_mul]
    have hchi_b : quadraticChar F (-u) =
        quadraticChar F (-1) * quadraticChar F u := chi_neg_mul u
    by_cases hc : quadraticChar F (-1) = -1
    · have hequiv : (quadraticChar F (1 - u) = -1 ∧
            quadraticChar F (-u) = -1) ↔
          (quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1) := by
        constructor
        · rintro ⟨h1, h2c⟩
          rw [hchi_a, hc] at h1
          rw [hchi_b, hc] at h2c
          constructor <;> omega
        · rintro ⟨h1, h2c⟩
          constructor
          · rw [hchi_a, hc, h2c]; norm_num
          · rw [hchi_b, hc, h1]; norm_num
      by_cases ha : quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
      · rw [if_pos hc, if_pos ha, if_pos (hequiv.mpr ha)]; norm_num
      · rw [if_pos hc, if_neg ha,
          if_neg (fun hb => ha (hequiv.mp hb))]; norm_num
    · have hc1 : quadraticChar F (-1) = 1 := by
        rcases quadraticChar_dichotomy (show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero) with h | h
        · exact h
        · exact absurd h hc
      have hnot : ¬ ((quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1) ∧
          (quadraticChar F (1 - u) = -1 ∧
            quadraticChar F (-u) = -1)) := by
        rintro ⟨⟨-, ha2⟩, hb1, -⟩
        rw [hchi_a, hc1, ha2] at hb1
        omega
      by_cases ha : quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1 <;>
        by_cases hb : quadraticChar F (1 - u) = -1 ∧
          quadraticChar F (-u) = -1
      · exact absurd ⟨ha, hb⟩ hnot
      · rw [if_neg hc, if_pos ha, if_neg hb]; norm_num
      · rw [if_neg hc, if_neg ha, if_pos hb]; norm_num
      · rw [if_neg hc, if_neg ha, if_neg hb]; norm_num
  rw [Finset.sum_congr rfl hcross_point, hsum_a, hsum_b]
  have hcross_sum : (∑ u ∈ Finset.univ \ ({0, 1} : Finset F),
        (if quadraticChar F (-1) = -1 then
          2 * (if quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1
            then (1 : ℚ) else 0) else 0)) =
      (if quadraticChar F (-1) = -1 then
        2 * (((Finset.univ \ {0, 1}).filter
          (fun x => quadraticChar F x = 1 ∧
            quadraticChar F (x - 1) = 1)).card : ℚ) else 0) := by
    by_cases hc : quadraticChar F (-1) = -1
    · simp only [hc, if_true]
      rw [← Finset.mul_sum, hsum_a]
    · simp only [hc, if_false, Finset.sum_const_zero]
  rw [hcross_sum]

theorem sum_fFun_sq_split {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    (∑ w : F, ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2) =
      ((Finset.univ.filter (fun x : F => fFun x = 1)).card : ℚ) ^ 2 +
        ((Finset.univ.filter (fun x : F => fFun x = -1)).card : ℚ) ^ 2 +
        ∑ w ∈ Finset.univ \ ({1, -1} : Finset F),
          ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2 := by
  classical
  have hne : (-1 : F) ≠ 1 := by
    intro h
    have h2 := two_ne_zero_of_card_odd hodd
    apply h2
    linear_combination -h
  have herase : (Finset.univ.erase (1 : F)).erase (-1) =
      Finset.univ \ ({1, -1} : Finset F) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  rw [← Finset.add_sum_erase Finset.univ
      (fun w => ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2)
      (Finset.mem_univ 1),
    ← Finset.add_sum_erase (Finset.univ.erase (1 : F))
      (fun w => ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (-1)⟩),
    herase]
  ring

theorem sum_fFun_sq_of_chi_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hc : quadraticChar F (-1) = 1) :
    (∑ w : F, ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2) =
      2 * (((Fintype.card F : ℚ) + 3) / 4) ^ 2 +
        ((Fintype.card F : ℚ) - 3) / 2 := by
  classical
  have hcne : quadraticChar F (-1) ≠ -1 := by
    rw [hc]
    norm_num
  rw [sum_fFun_sq_split hodd, card_fFun_eq_one hodd, card_fFun_eq_neg_one hodd,
    sum_fFun_sq_rest hodd, if_neg hcne, if_neg hcne, if_pos hc,
    type_count hodd (Or.inl rfl) (Or.inr rfl),
    type_count hodd (Or.inr rfl) (Or.inl rfl),
    type_count hodd (Or.inl rfl) (Or.inl rfl),
    type_count hodd (Or.inr rfl) (Or.inr rfl), hc]
  norm_num
  ring

theorem sum_fFun_sq_of_chi_neg_one {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (hodd : Odd (Fintype.card F))
    (hc : quadraticChar F (-1) = -1) :
    (∑ w : F, ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2) =
      (((Fintype.card F : ℚ) + 5) / 4) ^ 2 +
        (((Fintype.card F : ℚ) + 1) / 4) ^ 2 +
        ((Fintype.card F : ℚ) - 3) := by
  classical
  have hcne : quadraticChar F (-1) ≠ 1 := by
    rw [hc]
    norm_num
  rw [sum_fFun_sq_split hodd, card_fFun_eq_one hodd, card_fFun_eq_neg_one hodd,
    sum_fFun_sq_rest hodd, if_pos hc, if_pos hc, if_neg hcne,
    type_count hodd (Or.inl rfl) (Or.inr rfl),
    type_count hodd (Or.inr rfl) (Or.inl rfl),
    type_count hodd (Or.inl rfl) (Or.inl rfl),
    type_count hodd (Or.inr rfl) (Or.inr rfl), hc]
  norm_num
  ring

def pairFun {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : F × F) : F × F :=
  (p.1 - p.2, sFun p.1 + sFun p.2)

theorem inner_pairFun_ne {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {t : F} (ht : t ≠ 0) :
    (∑ w : F, ((Finset.univ.filter
        (fun p : F × F => pairFun p = (t, w))).card : ℚ) ^ 2) =
      ∑ w : F, ((Finset.univ.filter (fun x : F => fFun x = w)).card : ℚ) ^ 2 := by
  classical
  set k : F := (quadraticChar F t : F) * t with hkdef
  have hk : k ≠ 0 := by
    rw [hkdef]
    apply mul_ne_zero _ ht
    rcases quadraticChar_dichotomy ht with h | h <;> simp [h]
  symm
  apply Finset.sum_bij (fun w _ => k * w)
  · intro w _
    exact Finset.mem_univ _
  · intro w _ v _ h
    exact mul_left_cancel₀ hk h
  · intro w _
    refine ⟨k⁻¹ * w, Finset.mem_univ _, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  · intro W _
    have hcard : (Finset.univ.filter
          (fun p : F × F => pairFun p = (t, k * W))).card =
        (Finset.univ.filter (fun x : F => fFun x = W)).card := by
      apply Finset.card_bij (fun p _ => p.1 / t)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hdiff : p.1 - p.2 = t := congrArg Prod.fst hp
        have hsum : sFun p.1 + sFun p.2 = k * W := congrArg Prod.snd hp
        have hs1 : sFun p.1 = k * sFun (p.1 / t) := by
          have h := sFun_mul t (p.1 / t)
          rw [mul_comm t (p.1 / t), div_mul_cancel₀ p.1 ht] at h
          rw [hkdef]
          exact h
        have hs2 : sFun p.2 = k * sFun (p.1 / t - 1) := by
          have hp2 : p.2 = t * (p.1 / t - 1) := by
            rw [mul_sub, mul_comm t (p.1 / t), div_mul_cancel₀ p.1 ht, mul_one]
            linear_combination -hdiff
          rw [hp2, sFun_mul, hkdef]
        have hmul : k * fFun (p.1 / t) = k * W := by
          rw [fFun]
          linear_combination hsum - hs1 - hs2
        exact mul_left_cancel₀ hk hmul
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        have hdiffp : p.1 - p.2 = t := congrArg Prod.fst hp
        have hdiffq : q.1 - q.2 = t := congrArg Prod.fst hq
        have h1 : p.1 = q.1 := by
          have h' : p.1 / t = q.1 / t := h
          field_simp at h'
          linear_combination h'
        apply Prod.ext h1
        linear_combination -hdiffp + hdiffq + h1
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(t * x, t * (x - 1)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Prod.ext
          · simp only [pairFun]
            ring
          · simp only [pairFun, sFun_mul, hkdef, fFun] at hx ⊢
            linear_combination ((quadraticChar F t : F) * t) * hx
        · simp only []
          field_simp
    rw [hcard]

theorem inner_pairFun_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    (∑ w : F, ((Finset.univ.filter
        (fun p : F × F => pairFun p = (0, w))).card : ℚ) ^ 2) =
      if quadraticChar F (-1) = 1 then (Fintype.card F : ℚ)
      else 2 * (Fintype.card F : ℚ) - 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_odd hodd
  have hcard_w : ∀ w : F, (Finset.univ.filter
        (fun p : F × F => pairFun p = (0, w))).card =
      (Finset.univ.filter (fun x : F => 2 * sFun x = w)).card := by
    intro w
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hdiff : p.1 - p.2 = 0 := congrArg Prod.fst hp
      have hsum : sFun p.1 + sFun p.2 = w := congrArg Prod.snd hp
      have hp2 : p.2 = p.1 := by linear_combination -hdiff
      rw [hp2] at hsum
      linear_combination hsum
    · intro p hp q hq h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hdiffp : p.1 - p.2 = 0 := congrArg Prod.fst hp
      have hdiffq : q.1 - q.2 = 0 := congrArg Prod.fst hq
      apply Prod.ext h
      linear_combination -hdiffp + hdiffq + h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x, x), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Prod.ext
      · simp only [pairFun]
        ring
      · simp only [pairFun]
        linear_combination hx
  rw [Finset.sum_congr rfl (fun w _ => by rw [hcard_w w])]
  have hfiber := sum_sq_fiber (fun x : F => 2 * sFun x)
  have hfiber_q : (∑ w : F, ((Finset.univ.filter
        (fun x => 2 * sFun x = w)).card : ℚ) ^ 2) =
      ((Finset.univ.filter
        (fun p : F × F => 2 * sFun p.1 = 2 * sFun p.2)).card : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hfiber
    push_cast at h
    exact h
  rw [hfiber_q, card_filter_q]
  have hsum_prod : (∑ p : F × F,
        (if 2 * sFun p.1 = 2 * sFun p.2 then (1 : ℚ) else 0)) =
      ∑ x : F, ∑ y : F, (if sFun y = sFun x then (1 : ℚ) else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : sFun y = sFun x
    · have h2eq : 2 * sFun x = 2 * sFun y := by rw [h]
      simp [h, h2eq]
    · have h2ne : 2 * sFun x ≠ 2 * sFun y := by
        intro h2eq
        apply h
        exact (mul_left_cancel₀ h2 h2eq).symm
      simp [h, h2ne]
  rw [hsum_prod]
  by_cases hc : quadraticChar F (-1) = 1
  · rw [if_pos hc]
    have hinner : ∀ x : F, (∑ y : F,
        (if sFun y = sFun x then (1 : ℚ) else 0)) = 1 := by
      intro x
      have hpoint : ∀ y : F, (if sFun y = sFun x then (1 : ℚ) else 0) =
          (if y = x then (1 : ℚ) else 0) := by
        intro y
        by_cases hy : y = x
        · simp [hy]
        · have hne : sFun y ≠ sFun x := by
            intro h
            rcases sFun_eq_imp h.symm with h1 | h1
            · exact hy h1
            · have hsneg : sFun (-x) = -sFun x := by
                rw [sFun_neg, hc]
                simp
              rw [h1, hsneg] at h
              have hsx : sFun x = 0 := by
                have h2s : (2 : F) * sFun x = 2 * 0 := by
                  linear_combination -h
                exact mul_left_cancel₀ h2 h2s
              have hx0 : x = 0 := sFun_eq_zero_iff.mp hsx
              apply hy
              rw [h1, hx0]
              simp
          simp [hy, hne]
      rw [Finset.sum_congr rfl (fun y _ => hpoint y)]
      simp
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hc]
    have hcneg : quadraticChar F (-1) = -1 := by
      rcases quadraticChar_dichotomy (show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero) with h | h
      · exact absurd h hc
      · exact h
    have hinner : ∀ x : F, (∑ y : F,
        (if sFun y = sFun x then (1 : ℚ) else 0)) =
        2 - (if x = 0 then (1 : ℚ) else 0) := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hpoint : ∀ y : F, (if sFun y = sFun (0 : F) then (1 : ℚ) else 0) =
            (if y = 0 then (1 : ℚ) else 0) := by
          intro y
          by_cases hy : y = 0
          · simp [hy]
          · have hne : sFun y ≠ sFun (0 : F) := by
              rw [sFun_zero]
              exact fun h => hy (sFun_eq_zero_iff.mp h)
            simp [hy, hne]
        rw [Finset.sum_congr rfl (fun y _ => hpoint y)]
        simp
        norm_num
      · have hxneg : x ≠ -x := by
          intro h
          apply hx0
          have h2x : 2 * x = 0 := by linear_combination h
          exact (mul_eq_zero.mp h2x).resolve_left h2
        have hpoint : ∀ y : F, (if sFun y = sFun x then (1 : ℚ) else 0) =
            (if y = x then (1 : ℚ) else 0) +
              (if y = -x then (1 : ℚ) else 0) := by
          intro y
          have hiff : sFun y = sFun x ↔ y = x ∨ y = -x := by
            constructor
            · intro h
              exact sFun_eq_imp h.symm
            · rintro (rfl | rfl)
              · rfl
              · rw [sFun_neg, hcneg]
                simp
          by_cases hy1 : y = x <;> by_cases hy2 : y = -x
          · exfalso
            apply hxneg
            exact hy1.symm.trans hy2
          · rw [if_pos (hiff.mpr (Or.inl hy1)), if_pos hy1, if_neg hy2]
            norm_num
          · rw [if_pos (hiff.mpr (Or.inr hy2)), if_neg hy1, if_pos hy2]
            norm_num
          · rw [if_neg (fun h => (hiff.mp h).elim hy1 hy2), if_neg hy1,
              if_neg hy2]
            norm_num
        rw [Finset.sum_congr rfl (fun y _ => hpoint y), Finset.sum_add_distrib]
        simp [hx0]
        norm_num
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hone : (∑ x : F, (if x = 0 then (1 : ℚ) else 0)) = 1 := by simp
    rw [hone]
    ring

theorem total_count {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    ((Finset.univ.filter (fun x : F × F × F × F =>
        x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
        sFun x.1 + sFun x.2.1 - sFun x.2.2.1 - sFun x.2.2.2 = 0)).card : ℚ) =
      (∑ w : F, ((Finset.univ.filter
          (fun p : F × F => pairFun p = (0, w))).card : ℚ) ^ 2) +
        ((Fintype.card F : ℚ) - 1) *
          (∑ w : F, ((Finset.univ.filter
            (fun x : F => fFun x = w)).card : ℚ) ^ 2) := by
  classical
  have hquad : (Finset.univ.filter (fun x : F × F × F × F =>
        x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
        sFun x.1 + sFun x.2.1 - sFun x.2.2.1 - sFun x.2.2.2 = 0)).card =
      (Finset.univ.filter
        (fun r : (F × F) × (F × F) => pairFun r.1 = pairFun r.2)).card := by
    apply Finset.card_bij (fun x _ => ((x.1, x.2.1), (x.2.2.2, x.2.2.1)))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      apply Prod.ext
      · simp only [pairFun]
        linear_combination hx.1
      · simp only [pairFun]
        linear_combination hx.2
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h4, h3⟩ := h
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨(r.1.1, r.1.2, r.2.2, r.2.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiff : r.1.1 - r.1.2 = r.2.1 - r.2.2 :=
          congrArg Prod.fst hr
        have hsum : sFun r.1.1 + sFun r.1.2 = sFun r.2.1 + sFun r.2.2 :=
          congrArg Prod.snd hr
        refine ⟨?_, ?_⟩
        · linear_combination hdiff
        · linear_combination hsum
      · rfl
  have hfiber := sum_sq_fiber (pairFun (F := F))
  have hfiber_q : (∑ v : F × F, ((Finset.univ.filter
        (fun p : F × F => pairFun p = v)).card : ℚ) ^ 2) =
      ((Finset.univ.filter
        (fun r : (F × F) × (F × F) => pairFun r.1 = pairFun r.2)).card : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hfiber
    push_cast at h
    exact h
  have hsplit : (∑ v : F × F, ((Finset.univ.filter
        (fun p : F × F => pairFun p = v)).card : ℚ) ^ 2) =
      (∑ w : F, ((Finset.univ.filter
          (fun p : F × F => pairFun p = (0, w))).card : ℚ) ^ 2) +
        ((Fintype.card F : ℚ) - 1) *
          (∑ w : F, ((Finset.univ.filter
            (fun x : F => fFun x = w)).card : ℚ) ^ 2) := by
    have hprod : (∑ v : F × F, ((Finset.univ.filter
          (fun p : F × F => pairFun p = v)).card : ℚ) ^ 2) =
        ∑ t : F, ∑ w : F, ((Finset.univ.filter
          (fun p : F × F => pairFun p = (t, w))).card : ℚ) ^ 2 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← Finset.add_sum_erase Finset.univ
      (fun t => ∑ w : F, ((Finset.univ.filter
        (fun p : F × F => pairFun p = (t, w))).card : ℚ) ^ 2)
      (Finset.mem_univ 0)]
    congr 1
    have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
        (∑ w : F, ((Finset.univ.filter
            (fun p : F × F => pairFun p = (t, w))).card : ℚ) ^ 2) =
          ∑ w : F, ((Finset.univ.filter
            (fun x : F => fFun x = w)).card : ℚ) ^ 2 := by
      intro t ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
      exact inner_pairFun_ne ht
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ 0), Finset.card_univ, nsmul_eq_mul]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hcast : ((Fintype.card F - 1 : ℕ) : ℚ) =
        (Fintype.card F : ℚ) - 1 := by
      rw [Nat.cast_sub hq1]
      norm_num
    rw [hcast]
  rw [hquad, ← hfiber_q, hsplit]

theorem prove_claim_3 : claim_3 := by
  intro p n hp hp2 hn F _ _ _ hcard
  classical
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two hp hp2
  have hodd : Odd (Fintype.card F) := by
    rw [hcard]
    exact hpodd.pow
  have hpow_eq : ∀ x : F, x ^ ((p ^ n + 1) / 2) = sFun x := by
    intro x
    rw [← hcard]
    exact s_eq_chi_mul hodd x
  have hfilter_eq : (Finset.univ.filter (fun x : F × F × F × F =>
        x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
        x.1 ^ ((p ^ n + 1) / 2) + x.2.1 ^ ((p ^ n + 1) / 2) -
          x.2.2.1 ^ ((p ^ n + 1) / 2) -
          x.2.2.2 ^ ((p ^ n + 1) / 2) = 0)) =
      Finset.univ.filter (fun x : F × F × F × F =>
        x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
        sFun x.1 + sFun x.2.1 - sFun x.2.2.1 - sFun x.2.2.2 = 0) := by
    apply Finset.filter_congr
    intro x _
    rw [hpow_eq, hpow_eq, hpow_eq, hpow_eq]
  have hq2 : ((p : ℚ) ^ n) ^ 2 = (p : ℚ) ^ (2 * n) := by
    rw [← pow_mul, mul_comm]
  have hq3 : ((p : ℚ) ^ n) ^ 3 = (p : ℚ) ^ (3 * n) := by
    rw [← pow_mul, mul_comm]
  have hcard_q : (Fintype.card F : ℚ) = (p : ℚ) ^ n := by
    rw [hcard]
    push_cast
    ring
  constructor
  · intro hc
    rw [hfilter_eq, total_count hodd, inner_pairFun_zero hodd, if_pos hc,
      sum_fFun_sq_of_chi_one hodd hc, hcard_q]
    rw [← hq3, ← hq2]
    ring
  · intro hc
    have hcne : quadraticChar F (-1) ≠ 1 := by
      rw [hc]
      norm_num
    rw [hfilter_eq, total_count hodd, inner_pairFun_zero hodd, if_neg hcne,
      sum_fFun_sq_of_chi_neg_one hodd hc, hcard_q]
    rw [← hq3, ← hq2]
    ring

end Sub.S9470
