import Audit.A3279

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6523

open Audit.A3279
open scoped BigOperators
open Classical

-- ============================================================
-- Part 1: Elementary Character & Bohr Set Properties
-- ============================================================

private lemma evalChar_zero {G : Type*} [AddCommGroup G] (γ : DualGroup G) :
    evalChar γ 0 = 1 := by
  simp [evalChar]

private lemma evalChar_zero_dual {G : Type*} [AddCommGroup G] (x : G) :
    evalChar (0 : DualGroup G) x = 1 := rfl

private lemma evalChar_add {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x y : G) :
    evalChar γ (x + y) = evalChar γ x * evalChar γ y := by
  simp [evalChar, AddChar.map_add_eq_mul]

private lemma evalChar_neg {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    evalChar γ (-x) = star (evalChar γ x) := by
  simp only [evalChar, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

private lemma evalChar_norm_one {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    ‖evalChar γ x‖ = 1 := by
  simp [evalChar]

private lemma evalChar_sub_one_neg {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    ‖evalChar γ (-x) - 1‖ = ‖evalChar γ x - 1‖ := by
  rw [evalChar_neg]
  have h1 : star (evalChar γ x) - (1 : ℂ) = star (evalChar γ x - 1) := by simp
  rw [h1, norm_star]

private lemma evalChar_sub_one_add {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x y : G) :
    ‖evalChar γ (x + y) - 1‖ ≤ ‖evalChar γ x - 1‖ + ‖evalChar γ y - 1‖ := by
  rw [evalChar_add]
  have h : evalChar γ x * evalChar γ y - 1 =
      evalChar γ x * (evalChar γ y - 1) + (evalChar γ x - 1) := by ring
  rw [h]
  calc ‖evalChar γ x * (evalChar γ y - 1) + (evalChar γ x - 1)‖
      ≤ ‖evalChar γ x * (evalChar γ y - 1)‖ + ‖evalChar γ x - 1‖ := norm_add_le _ _
    _ = ‖evalChar γ x‖ * ‖evalChar γ y - 1‖ + ‖evalChar γ x - 1‖ := by rw [norm_mul]
    _ = ‖evalChar γ y - 1‖ + ‖evalChar γ x - 1‖ := by rw [evalChar_norm_one, one_mul]
    _ = ‖evalChar γ x - 1‖ + ‖evalChar γ y - 1‖ := add_comm _ _

private lemma evalChar_sub_one_two_mul {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    ‖evalChar γ (x + x) - 1‖ ≤ 2 * ‖evalChar γ x - 1‖ := by
  linarith [evalChar_sub_one_add γ x x]

private lemma evalChar_sub_one_sub_eq {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x y : G) :
    ‖evalChar γ (x - y) - 1‖ = ‖evalChar γ x - evalChar γ y‖ := by
  rw [show x - y = x + -y from sub_eq_add_neg x y, evalChar_add, evalChar_neg]
  have hmul : (evalChar γ x * star (evalChar γ y) - 1) * evalChar γ y =
      evalChar γ x - evalChar γ y := by
    have hunit : star (evalChar γ y) * evalChar γ y = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, evalChar_norm_one]
      simp
    calc (evalChar γ x * star (evalChar γ y) - 1) * evalChar γ y
        = evalChar γ x * (star (evalChar γ y) * evalChar γ y) - evalChar γ y := by ring
      _ = evalChar γ x - evalChar γ y := by rw [hunit, mul_one]
  calc ‖evalChar γ x * star (evalChar γ y) - 1‖
      = ‖evalChar γ x * star (evalChar γ y) - 1‖ * ‖evalChar γ y‖ := by
          rw [evalChar_norm_one, mul_one]
    _ = ‖(evalChar γ x * star (evalChar γ y) - 1) * evalChar γ y‖ := (norm_mul _ _).symm
    _ = ‖evalChar γ x - evalChar γ y‖ := by rw [hmul]

private lemma bohr_symmetric {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) : IsSymmetric (bohrSetZModFin Γ ρ) := by
  intro x hx
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro γ hγ
  rw [evalChar_sub_one_neg]
  exact hx γ hγ

private lemma bohr_zero_mem {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ) :
    (0 : ZMod N) ∈ bohrSetZModFin Γ ρ := by
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
  intro γ hγ
  rw [evalChar_zero, sub_self, norm_zero]
  exact hρ γ hγ

private lemma bohr_card_pos {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ) :
    0 < (bohrSetZModFin Γ ρ).card :=
  Finset.card_pos.mpr ⟨0, bohr_zero_mem Γ ρ hρ⟩

private lemma bohr_mono {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ₁ ρ₂ : DualGroup (ZMod N) → ℝ) (h : ∀ γ ∈ Γ, ρ₁ γ ≤ ρ₂ γ) :
    bohrSetZModFin Γ ρ₁ ⊆ bohrSetZModFin Γ ρ₂ := by
  intro x hx
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro γ hγ
  exact lt_of_lt_of_le (hx γ hγ) (h γ hγ)

private lemma mem_sumset2_iff {G : Type*} [AddCommGroup G] (A B : Finset G) (z : G) :
    z ∈ sumset2 A B ↔ ∃ x ∈ A, ∃ y ∈ B, x + y = z := by
  unfold sumset2
  exact Finset.mem_image₂

private lemma bohr_sumset_subset {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (η : ℝ) :
    sumset2 (bohrSetZModFin Γ (fun γ => η * ρ γ)) (bohrSetZModFin Γ ρ) ⊆
      bohrSetZModFin Γ (fun γ => (1 + η) * ρ γ) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := (mem_sumset2_iff _ _ _).mp hz
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  intro γ hγ
  calc ‖evalChar γ (x + y) - 1‖
      ≤ ‖evalChar γ x - 1‖ + ‖evalChar γ y - 1‖ := evalChar_sub_one_add γ x y
    _ < η * ρ γ + ρ γ := add_lt_add (hx γ hγ) (hy γ hγ)
    _ = (1 + η) * ρ γ := by ring

private lemma bohr_regular_sumset_card {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 ≤ ρ γ) (hreg : IsRegularBohr Γ ρ)
    (η : ℝ) (hη0 : 0 ≤ η) (hη_ub : η ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹)
    (S : Finset (ZMod N)) (hS : S ⊆ bohrSetZModFin Γ (fun γ => η * ρ γ)) :
    ((sumset2 S (bohrSetZModFin Γ ρ) \ bohrSetZModFin Γ ρ).card : ℝ) ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * η * ((bohrSetZModFin Γ ρ).card : ℝ) := by
  let B := bohrSetZModFin Γ ρ
  let B1 := bohrSetZModFin Γ (fun γ => (1 + η) * ρ γ)
  have hB_sub : B ⊆ B1 := bohr_mono Γ ρ _ (fun γ hγ => by nlinarith [hρ γ hγ])
  have hSB_sub : sumset2 S B ⊆ B1 := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := (mem_sumset2_iff _ _ _).mp hz
    exact bohr_sumset_subset Γ ρ η ((mem_sumset2_iff _ _ _).mpr ⟨x, hS hx, y, hy, rfl⟩)
  have hdiff_sub : sumset2 S B \ B ⊆ B1 \ B :=
    Finset.sdiff_subset_sdiff hSB_sub (Finset.Subset.refl B)
  have hcard_nat : (sumset2 S B \ B).card ≤ B1.card - B.card := by
    rw [← Finset.card_sdiff_of_subset hB_sub]
    exact Finset.card_le_card hdiff_sub
  have hcard_le : B.card ≤ B1.card := Finset.card_le_card hB_sub
  have hcard_r : ((sumset2 S B \ B).card : ℝ) ≤ (B1.card : ℝ) - (B.card : ℝ) := by
    have h1 : ((sumset2 S B \ B).card : ℝ) ≤ ((B1.card - B.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    rwa [Nat.cast_sub hcard_le] at h1
  have hr := hreg η (by rwa [abs_of_nonneg hη0])
  rw [abs_of_nonneg hη0] at hr
  exact hcard_r.trans ((le_abs_self _).trans hr)

private lemma bohr_regular_inner_card {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 ≤ ρ γ) (hreg : IsRegularBohr Γ ρ)
    (η : ℝ) (hη0 : 0 ≤ η) (hη_ub : η ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹) :
    ((bohrSetZModFin Γ ρ \ bohrSetZModFin Γ (fun γ => (1 - η) * ρ γ)).card : ℝ) ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * η * ((bohrSetZModFin Γ ρ).card : ℝ) := by
  let B := bohrSetZModFin Γ ρ
  let B0 := bohrSetZModFin Γ (fun γ => (1 - η) * ρ γ)
  have hB0_sub : B0 ⊆ B := bohr_mono Γ _ ρ (fun γ hγ => by nlinarith [hρ γ hγ])
  have hcard_le : B0.card ≤ B.card := Finset.card_le_card hB0_sub
  have hdiff_r : ((B \ B0).card : ℝ) = (B.card : ℝ) - (B0.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hB0_sub, Nat.cast_sub hcard_le]
  have hr := hreg (-η) (by rw [abs_neg, abs_of_nonneg hη0]; exact hη_ub)
  rw [abs_neg, abs_of_nonneg hη0] at hr
  have hB0_eq : bohrSetZModFin Γ (fun γ => (1 + -η) * ρ γ) = B0 := by
    have hfun : (fun γ => (1 + -η) * ρ γ) = (fun γ => (1 - η) * ρ γ) := by funext γ; ring
    rw [hfun]
  rw [hB0_eq] at hr
  rw [hdiff_r]
  linarith [(neg_le_abs ((B0.card : ℝ) - (B.card : ℝ))).trans hr]

-- Explicit dual multiplication by a unit in ZMod N
private def mulDual {N : ℕ} (u : (ZMod N)ˣ) (γ : DualGroup (ZMod N)) : DualGroup (ZMod N) :=
  Additive.ofMul
    { toFun := fun x => Additive.toMul γ ((u : ZMod N) * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }

private lemma evalChar_mulDual {N : ℕ} (u : (ZMod N)ˣ) (γ : DualGroup (ZMod N)) (x : ZMod N) :
    evalChar (mulDual u γ) x = evalChar γ ((u : ZMod N) * x) := rfl

private lemma mulDual_mul_inv {N : ℕ} (u : (ZMod N)ˣ) (γ : DualGroup (ZMod N)) :
    mulDual u (mulDual u⁻¹ γ) = γ := by
  apply Additive.toMul.injective
  ext x
  change (((Additive.toMul γ (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * x))) : Circle) : ℂ) =
    (((Additive.toMul γ x) : Circle) : ℂ)
  rw [← mul_assoc, Units.inv_mul, one_mul]

private lemma mulDual_inv_mul {N : ℕ} (u : (ZMod N)ˣ) (γ : DualGroup (ZMod N)) :
    mulDual u⁻¹ (mulDual u γ) = γ := by
  simpa using mulDual_mul_inv u⁻¹ γ

private lemma mulDual_injective {N : ℕ} (u : (ZMod N)ˣ) :
    Function.Injective (mulDual u) := by
  intro γ₁ γ₂ h
  have := congrArg (mulDual u⁻¹) h
  rwa [mulDual_inv_mul, mulDual_inv_mul] at this

private lemma bohr_dilate_eq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ) (lam : ℝ) :
    bohrSetZModFin (Γ.image (mulDual u⁻¹)) (fun γ' => lam * ρ (mulDual u γ')) =
      (bohrSetZModFin Γ (fun γ => lam * ρ γ)).image ((u : ZMod N) * ·) := by
  ext y
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨((u⁻¹ : (ZMod N)ˣ) : ZMod N) * y, ?_, ?_⟩
    · intro γ hγ
      have hmem := hy (mulDual u⁻¹ γ) ⟨γ, hγ, rfl⟩
      rwa [evalChar_mulDual, mulDual_mul_inv] at hmem
    · rw [← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨x, hx, rfl⟩ γ' ⟨γ, hγ, rfl⟩
    rw [evalChar_mulDual, mulDual_mul_inv, ← mul_assoc, Units.inv_mul, one_mul]
    exact hx γ hγ

private lemma bohr_dilate_card {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ) (lam : ℝ) :
    (bohrSetZModFin (Γ.image (mulDual u⁻¹)) (fun γ' => lam * ρ (mulDual u γ'))).card =
      (bohrSetZModFin Γ (fun γ => lam * ρ γ)).card := by
  rw [bohr_dilate_eq, Finset.card_image_of_injective]
  intro x₁ x₂ h
  have := congrArg (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ·) h
  dsimp only at this
  rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at this

private lemma bohr_dilate_regular {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ)
    (hreg : IsRegularBohr Γ ρ) :
    IsRegularBohr (Γ.image (mulDual u⁻¹)) (fun γ' => ρ (mulDual u γ')) := by
  intro κ hκ
  have hcardΓ : (Γ.image (mulDual u⁻¹)).card = Γ.card :=
    Finset.card_image_of_injective _ (mulDual_injective u⁻¹)
  rw [hcardΓ] at hκ ⊢
  have h1 := bohr_dilate_card u Γ ρ (1 + κ)
  have h0 := bohr_dilate_card u Γ ρ 1
  simp only [one_mul] at h0
  rw [h1, h0]
  exact hreg κ hκ

-- Direct Pigeonhole Volume Lower Bound for Bohr Sets in ZMod N
private lemma coord_close {M : ℕ} (hM : 1 ≤ M) {t₁ t₂ : ℝ}
    (ht₁ : -1 ≤ t₁ ∧ t₁ ≤ 1) (ht₂ : -1 ≤ t₂ ∧ t₂ ≤ 1)
    (heq : min (M - 1) (Nat.floor (((t₁ + 1) / 2) * (M : ℝ))) =
           min (M - 1) (Nat.floor (((t₂ + 1) / 2) * (M : ℝ)))) :
    |t₁ - t₂| ≤ 2 / (M : ℝ) := by
  set u₁ := ((t₁ + 1) / 2) * (M : ℝ)
  set u₂ := ((t₂ + 1) / 2) * (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ (M : ℝ) := ⟨by dsimp [u₁]; nlinarith, by dsimp [u₁]; nlinarith⟩
  have hu₂ : 0 ≤ u₂ ∧ u₂ ≤ (M : ℝ) := ⟨by dsimp [u₂]; nlinarith, by dsimp [u₂]; nlinarith⟩
  set k := min (M - 1) (Nat.floor u₁)
  have hdiff : |u₁ - u₂| ≤ 1 := by
    by_cases hk : k < M - 1
    · have hk1 : Nat.floor u₁ = k := by
        dsimp [k] at hk ⊢; omega
      have hk2 : Nat.floor u₂ = k := by
        have : min (M - 1) (Nat.floor u₂) = k := heq.symm
        omega
      have h1a : (k : ℝ) ≤ u₁ := hk1 ▸ Nat.floor_le hu₁.1
      have h1b : u₁ < (k : ℝ) + 1 := hk1 ▸ Nat.lt_floor_add_one u₁
      have h2a : (k : ℝ) ≤ u₂ := hk2 ▸ Nat.floor_le hu₂.1
      have h2b : u₂ < (k : ℝ) + 1 := hk2 ▸ Nat.lt_floor_add_one u₂
      rw [abs_le]; constructor <;> linarith
    · have hk_eq : k = M - 1 := by dsimp [k] at hk ⊢; omega
      have h1ge : M - 1 ≤ Nat.floor u₁ := by dsimp [k] at hk_eq; omega
      have h2ge : M - 1 ≤ Nat.floor u₂ := by
        have : min (M - 1) (Nat.floor u₂) = M - 1 := heq.symm.trans hk_eq
        omega
      have h1a : (M : ℝ) - 1 ≤ u₁ := by
        have h' : ((M - 1 : ℕ) : ℝ) ≤ (Nat.floor u₁ : ℝ) := by exact_mod_cast h1ge
        rw [Nat.cast_sub hM, Nat.cast_one] at h'
        exact h'.trans (Nat.floor_le hu₁.1)
      have h2a : (M : ℝ) - 1 ≤ u₂ := by
        have h' : ((M - 1 : ℕ) : ℝ) ≤ (Nat.floor u₂ : ℝ) := by exact_mod_cast h2ge
        rw [Nat.cast_sub hM, Nat.cast_one] at h'
        exact h'.trans (Nat.floor_le hu₂.1)
      rw [abs_le]; constructor <;> linarith
  have hu_eq : u₁ - u₂ = (t₁ - t₂) * ((M : ℝ) / 2) := by dsimp [u₁, u₂]; ring
  rw [hu_eq, abs_mul, abs_of_pos (show (0 : ℝ) < (M : ℝ) / 2 by positivity)] at hdiff
  rw [le_div_iff₀ hMpos]
  linarith

private lemma bohr_card_ge {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 2) :
    (N : ℝ) * ∏ γ ∈ Γ, (ρ γ / 8) ^ 2 ≤ ((bohrSetZModFin Γ ρ).card : ℝ) := by
  let M : DualGroup (ZMod N) → ℕ := fun γ => Nat.floor (4 / ρ γ) + 1
  have hM_ge1 : ∀ γ ∈ Γ, 1 ≤ M γ := fun _ _ => Nat.le_add_left 1 _
  have hM_gt : ∀ γ ∈ Γ, 4 / ρ γ < (M γ : ℝ) := fun γ _ => by
    dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
  have hM_le : ∀ γ ∈ Γ, (M γ : ℝ) ≤ 8 / ρ γ := fun γ hγ => by
    have hpos := (hρ γ hγ).1
    have hle2 := (hρ γ hγ).2
    have h1 : (Nat.floor (4 / ρ γ) : ℝ) ≤ 4 / ρ γ := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 4 / ρ γ := by rw [le_div_iff₀ hpos]; linarith
    have h48 : 4 / ρ γ + 4 / ρ γ = 8 / ρ γ := by ring
    dsimp [M]; push_cast; linarith
  let Box := ∀ γ : Γ, Fin (M γ.1) × Fin (M γ.1)
  let boxOf : ZMod N → Box := fun x γ =>
    let z := evalChar γ.1 x
    (⟨min (M γ.1 - 1) (Nat.floor (((z.re + 1) / 2) * (M γ.1 : ℝ))), by
        have := hM_ge1 γ.1 γ.2; omega⟩,
     ⟨min (M γ.1 - 1) (Nat.floor (((z.im + 1) / 2) * (M γ.1 : ℝ))), by
        have := hM_ge1 γ.1 γ.2; omega⟩)
  -- Pigeonhole: find a box b₀ with largest fiber
  have hcard_box : Fintype.card Box = ∏ γ ∈ Γ, (M γ) ^ 2 := by
    dsimp [Box]
    rw [Fintype.card_pi]
    calc ∏ γ : Γ, Fintype.card (Fin (M γ.1) × Fin (M γ.1))
        = ∏ γ : Γ, (M γ.1) ^ 2 := by
            apply Finset.prod_congr rfl; intro γ _
            rw [Fintype.card_prod, Fintype.card_fin, sq]
      _ = ∏ γ ∈ Γ, (M γ) ^ 2 := Finset.prod_coe_sort Γ (fun γ => (M γ) ^ 2)
  have hbox_pos : 0 < Fintype.card Box := by
    rw [hcard_box]
    exact Finset.prod_pos (fun γ hγ => pow_pos (by have := hM_ge1 γ hγ; omega) 2)
  have hex_fiber : ∃ b₀ : Box,
      N ≤ (Finset.univ.filter (fun x : ZMod N => boxOf x = b₀)).card * Fintype.card Box := by
    by_contra hall; push Not at hall
    have hsum_eq : ∑ b : Box, (Finset.univ.filter (fun x : ZMod N => boxOf x = b)).card = N := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := boxOf) (s := (Finset.univ : Finset (ZMod N)))
        (t := (Finset.univ : Finset Box)) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, ZMod.card] at h1
      exact h1.symm
    have hlt_sum : ∑ b : Box, ((Finset.univ.filter (fun x : ZMod N => boxOf x = b)).card * Fintype.card Box) <
        ∑ _b : Box, N :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hbox_pos))
        (fun b _ => hall b)
    rw [← Finset.sum_mul, hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt_sum
    exact lt_irrefl _ hlt_sum
  obtain ⟨b₀, hb₀⟩ := hex_fiber
  set F := Finset.univ.filter (fun x : ZMod N => boxOf x = b₀)
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0, Finset.card_empty, zero_mul] at hb₀
    exact NeZero.ne N (Nat.eq_zero_of_le_zero hb₀)
  obtain ⟨x₀, hx₀⟩ := hFne
  have hF_le_bohr : F.card ≤ (bohrSetZModFin Γ ρ).card := by
    have hinj : Set.InjOn (fun x : ZMod N => x - x₀) F := fun a _ b _ h => sub_left_inj.mp h
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hbx : boxOf x = boxOf x₀ :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm
    simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro γ hγ
    rw [evalChar_sub_one_sub_eq]
    have hre_bnd : ∀ w : ZMod N, -1 ≤ (evalChar γ w).re ∧ (evalChar γ w).re ≤ 1 := fun w => by
      have h1 : |(evalChar γ w).re| ≤ ‖evalChar γ w‖ := Complex.abs_re_le_norm _
      rw [evalChar_norm_one] at h1; exact abs_le.mp h1
    have him_bnd : ∀ w : ZMod N, -1 ≤ (evalChar γ w).im ∧ (evalChar γ w).im ≤ 1 := fun w => by
      have h1 : |(evalChar γ w).im| ≤ ‖evalChar γ w‖ := Complex.abs_im_le_norm _
      rw [evalChar_norm_one] at h1; exact abs_le.mp h1
    have hre_eq : min (M γ - 1) (Nat.floor ((((evalChar γ x).re + 1) / 2) * (M γ : ℝ))) =
        min (M γ - 1) (Nat.floor ((((evalChar γ x₀).re + 1) / 2) * (M γ : ℝ))) :=
      congrArg (fun b : Box => (b ⟨γ, hγ⟩).1.val) hbx
    have him_eq : min (M γ - 1) (Nat.floor ((((evalChar γ x).im + 1) / 2) * (M γ : ℝ))) =
        min (M γ - 1) (Nat.floor ((((evalChar γ x₀).im + 1) / 2) * (M γ : ℝ))) :=
      congrArg (fun b : Box => (b ⟨γ, hγ⟩).2.val) hbx
    have hre_d := coord_close (hM_ge1 γ hγ) (hre_bnd x) (hre_bnd x₀) hre_eq
    have him_d := coord_close (hM_ge1 γ hγ) (him_bnd x) (him_bnd x₀) him_eq
    have h2M : 2 / (M γ : ℝ) < ρ γ / 2 := by
      have hMpos : (0 : ℝ) < (M γ : ℝ) := Nat.cast_pos.mpr (by have := hM_ge1 γ hγ; omega)
      have hgt := hM_gt γ hγ
      rw [div_lt_iff₀ (hρ γ hγ).1] at hgt
      rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hnorm_le : ‖evalChar γ x - evalChar γ x₀‖ ≤
        |(evalChar γ x).re - (evalChar γ x₀).re| + |(evalChar γ x).im - (evalChar γ x₀).im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (evalChar γ x - evalChar γ x₀)
      simpa using h1
    linarith
  have hprod_le : (∏ γ ∈ Γ, (M γ : ℝ) ^ 2) * (∏ γ ∈ Γ, (ρ γ / 8) ^ 2) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    have hterm_bnd : ∀ γ ∈ Γ, 0 ≤ (M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2 ∧
        (M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2 ≤ 1 := by
      intro γ hγ
      have hpos := (hρ γ hγ).1
      refine ⟨by positivity, ?_⟩
      have h1 : (M γ : ℝ) * (ρ γ / 8) ≤ 1 := by
        have hle := hM_le γ hγ
        rw [le_div_iff₀ hpos] at hle
        linarith
      have h2 : 0 ≤ (M γ : ℝ) * (ρ γ / 8) := by positivity
      calc (M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2 = ((M γ : ℝ) * (ρ γ / 8)) ^ 2 := by ring
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ h2 h1 2
        _ = 1 := one_pow 2
    suffices h : ∀ S : Finset (DualGroup (ZMod N)),
        (∀ γ ∈ S, 0 ≤ (M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2 ∧ (M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2 ≤ 1) →
        ∏ γ ∈ S, ((M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2) ≤ 1 from h Γ hterm_bnd
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hS
      rw [Finset.prod_insert ha]
      have ha_b := hS a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∏ γ ∈ s, ((M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2) :=
        Finset.prod_nonneg (fun γ hγ => (hS γ (Finset.mem_insert_of_mem hγ)).1)
      have hs_le : ∏ γ ∈ s, ((M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2) ≤ 1 :=
        ih (fun γ hγ => hS γ (Finset.mem_insert_of_mem hγ))
      calc ((M a : ℝ) ^ 2 * (ρ a / 8) ^ 2) * ∏ γ ∈ s, ((M γ : ℝ) ^ 2 * (ρ γ / 8) ^ 2)
          ≤ 1 * 1 := mul_le_mul ha_b.2 hs_le hs_nn (by norm_num)
        _ = 1 := one_mul 1
  have hN_le : (N : ℝ) ≤ ((bohrSetZModFin Γ ρ).card : ℝ) * ∏ γ ∈ Γ, (M γ : ℝ) ^ 2 := by
    have hnat : N ≤ (bohrSetZModFin Γ ρ).card * ∏ γ ∈ Γ, (M γ) ^ 2 := by
      rw [← hcard_box]
      exact hb₀.trans (Nat.mul_le_mul_right _ hF_le_bohr)
    have hr : (N : ℝ) ≤ (((bohrSetZModFin Γ ρ).card * ∏ γ ∈ Γ, (M γ) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_prod] using hr
  have hprod_nn : 0 ≤ ∏ γ ∈ Γ, (ρ γ / 8) ^ 2 :=
    Finset.prod_nonneg (fun γ _ => sq_nonneg _)
  calc (N : ℝ) * ∏ γ ∈ Γ, (ρ γ / 8) ^ 2
      ≤ (((bohrSetZModFin Γ ρ).card : ℝ) * ∏ γ ∈ Γ, (M γ : ℝ) ^ 2) * ∏ γ ∈ Γ, (ρ γ / 8) ^ 2 :=
        mul_le_mul_of_nonneg_right hN_le hprod_nn
    _ = ((bohrSetZModFin Γ ρ).card : ℝ) * ((∏ γ ∈ Γ, (M γ : ℝ) ^ 2) * ∏ γ ∈ Γ, (ρ γ / 8) ^ 2) := by
        ring
    _ ≤ ((bohrSetZModFin Γ ρ).card : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
    _ = ((bohrSetZModFin Γ ρ).card : ℝ) := mul_one _

-- ============================================================
-- Part 2: 3-AP Convolution Bound & Regular Bohr Averaging
-- ============================================================

private lemma conv_inner_eq_card_triples {G : Type*} [AddCommGroup G] [Fintype G]
    (A₁ A₂ A₃ : Finset G) :
    (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re =
      (((A₁ ×ˢ A₂).filter (fun q => q.1 + q.2 ∈ A₃)).card : ℝ) := by
  have h1 : innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃) =
      ∑ x ∈ A₃, ∑ y ∈ A₂, if x - y ∈ A₁ then (1 : ℂ) else 0 := by
    unfold innerCount convFun indFun
    have hfilt : Finset.univ.filter (fun x : G => x ∈ A₃) = A₃ := by ext x; simp
    calc ∑ x : G, (∑ y : G, (if x - y ∈ A₁ then (1 : ℂ) else 0) * (if y ∈ A₂ then 1 else 0)) *
          star (if x ∈ A₃ then (1 : ℂ) else 0)
        = ∑ x : G, if x ∈ A₃ then
            (∑ y : G, (if x - y ∈ A₁ then (1 : ℂ) else 0) * (if y ∈ A₂ then 1 else 0)) else 0 := by
            apply Finset.sum_congr rfl; intro x _
            split_ifs <;> simp
      _ = ∑ x ∈ A₃, ∑ y : G, (if x - y ∈ A₁ then (1 : ℂ) else 0) * (if y ∈ A₂ then 1 else 0) := by
            rw [← Finset.sum_filter, hfilt]
      _ = ∑ x ∈ A₃, ∑ y ∈ A₂, if x - y ∈ A₁ then (1 : ℂ) else 0 := by
            apply Finset.sum_congr rfl; intro x _
            have hfilt2 : Finset.univ.filter (fun y : G => y ∈ A₂) = A₂ := by ext y; simp
            calc ∑ y : G, (if x - y ∈ A₁ then (1 : ℂ) else 0) * (if y ∈ A₂ then 1 else 0)
                = ∑ y : G, if y ∈ A₂ then (if x - y ∈ A₁ then (1 : ℂ) else 0) else 0 := by
                    apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
              _ = ∑ y ∈ A₂, if x - y ∈ A₁ then (1 : ℂ) else 0 := by rw [← Finset.sum_filter, hfilt2]
  rw [h1]
  have hre : (∑ x ∈ A₃, ∑ y ∈ A₂, if x - y ∈ A₁ then (1 : ℂ) else 0).re =
      ∑ x ∈ A₃, ∑ y ∈ A₂, if x - y ∈ A₁ then (1 : ℝ) else 0 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro y _
    split_ifs <;> simp
  rw [hre]
  have hnat : ∑ x ∈ A₃, ∑ y ∈ A₂, (if x - y ∈ A₁ then (1 : ℕ) else 0) =
      ((A₁ ×ˢ A₂).filter (fun q => q.1 + q.2 ∈ A₃)).card := by
    have hL : ∑ x ∈ A₃, ∑ y ∈ A₂, (if x - y ∈ A₁ then (1 : ℕ) else 0) =
        ((A₃ ×ˢ A₂).filter (fun q => q.1 - q.2 ∈ A₁)).card := by
      rw [Finset.card_filter, Finset.sum_product]
    rw [hL]
    refine Finset.card_bij (fun q _ => (q.1 - q.2, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.2, hq.1.2⟩, by simpa using hq.1.1⟩
    · intro q₁ _ q₂ _ hEq
      obtain ⟨h1', h2⟩ := Prod.mk.inj hEq
      rw [h2] at h1'
      exact Prod.ext (sub_left_inj.mp h1') h2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨(q.1 + q.2, q.2), ⟨⟨hq.2, hq.1.2⟩, by simpa using hq.1.1⟩, ?_⟩
      ext <;> simp
  have hr : ((∑ x ∈ A₃, ∑ y ∈ A₂, if x - y ∈ A₁ then (1 : ℕ) else 0 : ℕ) : ℝ) =
      (((A₁ ×ˢ A₂).filter (fun q => q.1 + q.2 ∈ A₃)).card : ℝ) := by exact_mod_cast hnat
  simpa [Nat.cast_sum] using hr

private lemma ap3_free_conv_le {p : ℕ} [NeZero p] (hp_prime : Nat.Prime p) (hp_odd : p ≠ 2)
    (A₀ : Finset (ZMod p))
    (hfree : ∀ a ∈ A₀, ∀ b ∈ A₀, ∀ c ∈ A₀, a + c = 2 * b → a = b ∧ b = c)
    (x : ZMod p) (A₁ A₂ A₃ : Finset (ZMod p))
    (h1 : A₁ ⊆ (A₀.image (· - x)).image ((2 : ZMod p) * ·))
    (h2 : A₂ ⊆ (A₀.image (· - x)).image (- ·))
    (h3 : A₃ ⊆ A₀.image (· - x)) :
    (innerCount (ZMod p) (convFun (ZMod p) (indFun A₁) (indFun A₂)) (indFun A₃)).re ≤
      (A₁.card : ℝ) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have := hp_prime.two_le
    omega
  rw [conv_inner_eq_card_triples]
  have hcard_eq : ∀ (d₁ d₂ : DecidablePred (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ A₃)),
      (@Finset.filter _ _ d₁ (A₁ ×ˢ A₂)).card = (@Finset.filter _ _ d₂ (A₁ ×ˢ A₂)).card := by
    intro d₁ d₂; rw [Subsingleton.elim d₁ d₂]
  rw [hcard_eq _ (fun q => Finset.decidableMem _ _)]
  refine Nat.cast_le.mpr ?_
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro q hq
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  · intro q₁ hq₁ q₂ hq₂ hEq
    have hq₁' := Finset.mem_filter.mp hq₁
    have hq₂' := Finset.mem_filter.mp hq₂
    have hm1 := Finset.mem_product.mp hq₁'.1
    have hm2 := Finset.mem_product.mp hq₂'.1
    have hdet : ∀ q : ZMod p × ZMod p, q.1 ∈ A₁ → q.2 ∈ A₂ → q.1 + q.2 ∈ A₃ →
        2 * q.2 = -q.1 := by
      intro q hqa hqb hqc
      obtain ⟨w₁, hw₁, heq1⟩ := Finset.mem_image.mp (h1 hqa)
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨w₂, hw₂, heq2⟩ := Finset.mem_image.mp (h2 hqb)
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
      obtain ⟨u₃, hu₃, heq3⟩ := Finset.mem_image.mp (h3 hqc)
      have hap : u₂ + u₃ = 2 * u₁ := by
        have hsum : 2 * (u₁ - x) + -(u₂ - x) = u₃ - x := by rw [heq1, heq2, heq3]
        linear_combination -hsum
      have ⟨h21, h13⟩ := hfree u₂ hu₂ u₁ hu₁ u₃ hu₃ hap
      rw [← heq1, ← heq2, h21]; ring
    have hd1 := hdet q₁ hm1.1 hm1.2 hq₁'.2
    have hd2 := hdet q₂ hm2.1 hm2.2 hq₂'.2
    have heq2 : q₁.2 = q₂.2 := by
      apply mul_left_cancel₀ h2ne
      rw [hd1, hd2, hEq]
    exact Prod.ext hEq heq2

private lemma avg_translate_ge {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ) (hreg : IsRegularBohr Γ ρ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ_ub : δ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹)
    (A : Finset (ZMod N)) (hA : A ⊆ bohrSetZModFin Γ ρ) :
    let B := bohrSetZModFin Γ ρ
    let Bδ := bohrSetZModFin Γ (fun γ => δ * ρ γ)
    ((A.card : ℝ) / (B.card : ℝ) - (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ) * (B.card : ℝ) ≤
      ∑ x ∈ B, (((A.image (· - x)) ∩ Bδ).card : ℝ) / (Bδ.card : ℝ) := by
  intro B Bδ
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohr_card_pos Γ ρ hρ)
  have hBδpos : (0 : ℝ) < (Bδ.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ _ (fun γ hγ => mul_pos hδ0 (hρ γ hγ)))
  let B0 := bohrSetZModFin Γ (fun γ => (1 - δ) * ρ γ)
  have hsum_nat : (A ∩ B0).card * Bδ.card ≤ ∑ x ∈ B, ((A.image (· - x)) ∩ Bδ).card := by
    have hcount : ∑ x ∈ B, ((A.image (· - x)) ∩ Bδ).card =
        ∑ a ∈ A, (B.filter (fun x => a - x ∈ Bδ)).card := by
      have h1 : ∀ x ∈ B, ((A.image (· - x)) ∩ Bδ).card = (A.filter (fun a => a - x ∈ Bδ)).card := by
        intro x _
        refine Finset.card_bij (fun y _ => y + x) ?_ ?_ ?_
        · intro y hy
          obtain ⟨himg, hyB⟩ := Finset.mem_inter.mp hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp himg
          simp only [Finset.mem_filter, sub_add_cancel]
          exact ⟨ha, hyB⟩
        · intro y₁ _ y₂ _ h; exact add_right_cancel h
        · intro a ha
          obtain ⟨haA, haB⟩ := Finset.mem_filter.mp ha
          exact ⟨a - x, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, haA, rfl⟩, haB⟩, sub_add_cancel a x⟩
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcount]
    calc (A ∩ B0).card * Bδ.card
        = ∑ _a ∈ A ∩ B0, Bδ.card := by simp
      _ ≤ ∑ a ∈ A ∩ B0, (B.filter (fun x => a - x ∈ Bδ)).card := by
            apply Finset.sum_le_sum
            intro a ha
            have ha0 : a ∈ B0 := (Finset.mem_inter.mp ha).2
            refine Finset.card_le_card_of_injOn (fun z => a - z) ?_ ?_
            · intro z hz
              simp only [Finset.mem_coe, Finset.mem_filter, sub_sub_cancel]
              refine ⟨?_, hz⟩
              simp only [B, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
              intro γ hγ
              have haγ := (Finset.mem_filter.mp ha0).2 γ hγ
              have hzγ := (Finset.mem_filter.mp hz).2 γ hγ
              rw [show a - z = a + -z from sub_eq_add_neg a z]
              calc ‖evalChar γ (a + -z) - 1‖
                  ≤ ‖evalChar γ a - 1‖ + ‖evalChar γ (-z) - 1‖ := evalChar_sub_one_add γ a (-z)
                _ = ‖evalChar γ a - 1‖ + ‖evalChar γ z - 1‖ := by rw [evalChar_sub_one_neg]
                _ < (1 - δ) * ρ γ + δ * ρ γ := add_lt_add haγ hzγ
                _ = ρ γ := by ring
            · intro z₁ _ z₂ _ h; exact sub_right_inj.mp h
      _ ≤ ∑ a ∈ A, (B.filter (fun x => a - x ∈ Bδ)).card :=
            Finset.sum_le_sum_of_subset (Finset.inter_subset_left)
  have hA0_ge : (A.card : ℝ) - (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ * (B.card : ℝ) ≤ ((A ∩ B0).card : ℝ) := by
    have hsub : A \ (A ∩ B0) ⊆ B \ B0 := by
      intro a ha
      obtain ⟨haA, haNot⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨hA haA, fun h0 => haNot (Finset.mem_inter.mpr ⟨haA, h0⟩)⟩
    have hnat : A.card ≤ (A ∩ B0).card + (B \ B0).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : A ∩ B0 ⊆ A)
      have h2 := Finset.card_le_card hsub
      omega
    have hr : (A.card : ℝ) ≤ ((A ∩ B0).card : ℝ) + ((B \ B0).card : ℝ) := by exact_mod_cast hnat
    have hinner := bohr_regular_inner_card Γ ρ (fun γ hγ => (hρ γ hγ).le) hreg δ hδ0.le hδ_ub
    linarith
  rw [← Finset.sum_div, le_div_iff₀ hBδpos]
  have hsum_r : ((A ∩ B0).card : ℝ) * (Bδ.card : ℝ) ≤
      ∑ x ∈ B, (((A.image (· - x)) ∩ Bδ).card : ℝ) := by
    have h1 : (((A ∩ B0).card * Bδ.card : ℕ) : ℝ) ≤
        ((∑ x ∈ B, ((A.image (· - x)) ∩ Bδ).card : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    simpa [Nat.cast_mul, Nat.cast_sum] using h1
  have hlhs : ((A.card : ℝ) / (B.card : ℝ) - (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ) * (B.card : ℝ) =
      (A.card : ℝ) - (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ * (B.card : ℝ) := by
    field_simp [hBpos.ne']
  rw [hlhs]
  exact (mul_le_mul_of_nonneg_right hA0_ge hBδpos.le).trans hsum_r

-- ============================================================
-- Part 3: Density Increment Step (via prove_claim_16 + prove_claim_11)
-- ============================================================

private lemma calL_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    2 ≤ calL x ∧ Real.log (1 / x) + 2 ≤ calL x ∧ calL x ≤ Real.log (1 / x) + 3 := by
  unfold calL
  have hlog0 : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx0).mpr hx1)
  have hc1 : Real.log (1 / x) ≤ (⌈Real.log (1 / x)⌉ : ℝ) := Int.le_ceil _
  have hc2 : (⌈Real.log (1 / x)⌉ : ℝ) < Real.log (1 / x) + 1 := Int.ceil_lt_add_one _
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma exp_ge_linear (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb1

private lemma bloom_step_case1
    {p : ℕ} [NeZero p] (hp_prime : Nat.Prime p) (hp_odd : p ≠ 2)
    (A₀ : Finset (ZMod p))
    (hfree : ∀ a ∈ A₀, ∀ b ∈ A₀, ∀ c ∈ A₀, a + c = 2 * b → a = b ∧ b = c)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hL₀_ge3 : 3 ≤ calL α₀)
    (Γ : Finset (DualGroup (ZMod p))) (ρ : DualGroup (ZMod p) → ℝ)
    (hd_ge1 : 1 ≤ Γ.card)
    {ρ_min : ℝ} (hρmin_pos : 0 < ρ_min)
    (hρ_bnd : ∀ γ ∈ Γ, ρ_min ≤ ρ γ ∧ ρ γ ≤ 2)
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1)
    (hδ₁_exp : Real.exp (-(50 * calL α₀)) ≤ δ₁)
    (t' : ZMod p) (B' A₁ A₂ A₃ : Finset (ZMod p))
    (hA₁_sub : A₁ ⊆ B')
    (hA₁_tr : A₁ ⊆ (A₀.image (· - t')).image ((2 : ZMod p) * ·))
    (hA₂_tr : A₂ ⊆ (A₀.image (· - t')).image (- ·))
    (hA₃_tr : A₃ ⊆ A₀.image (· - t'))
    (hB'pos : (0 : ℝ) < (B'.card : ℝ))
    (hα₁_ge : α₀ / 2 ≤ (A₁.card : ℝ) / (B'.card : ℝ))
    (hα₂_ge : α₀ / 2 ≤ (A₂.card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ))
    (hα₃_ge : α₀ / 2 ≤ (A₃.card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ))
    (hmany : (2 : ℝ) ^ (-(2 : ℤ)) *
        ((A₁.card : ℝ) / (B'.card : ℝ)) *
        ((A₂.card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ)) *
        ((A₃.card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ)) *
        ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ) * (B'.card : ℝ) ≤
        (innerCount (ZMod p) (convFun (ZMod p) (indFun A₁) (indFun A₂)) (indFun A₃)).re) :
    (p : ℝ) * Real.exp (-((2 : ℝ) ^ 10 * calL α₀ ^ 3 * (Γ.card : ℝ))) *
      (ρ_min / 8) ^ (2 * Γ.card) ≤ (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ)) := by
  set L₀ := calL α₀
  have hL₀_ge3' : 3 ≤ L₀ := hL₀_ge3
  set d := Γ.card
  set B₁ := bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ _ (fun γ hγ => mul_pos hδ₁_pos (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)))
  have hle_A₁ := ap3_free_conv_le hp_prime hp_odd A₀ hfree t' A₁ A₂ A₃ hA₁_tr hA₂_tr hA₃_tr
  have hA₁_le_B' : (A₁.card : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast Finset.card_le_card hA₁_sub
  have hB₁_ub : (B₁.card : ℝ) ≤ (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ)) := by
    have hmul : (α₀ / 2) * (α₀ / 2) * (α₀ / 2) ≤
        ((A₁.card : ℝ) / (B'.card : ℝ)) *
        ((A₂.card : ℝ) / (B₁.card : ℝ)) *
        ((A₃.card : ℝ) / (B₁.card : ℝ)) :=
      mul_le_mul (mul_le_mul hα₁_ge hα₂_ge (by positivity) (by linarith)) hα₃_ge (by positivity) (by positivity)
    have hprod_ge : (2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3 ≤
        (2 : ℝ) ^ (-(2 : ℤ)) * ((A₁.card : ℝ) / (B'.card : ℝ)) *
        ((A₂.card : ℝ) / (B₁.card : ℝ)) * ((A₃.card : ℝ) / (B₁.card : ℝ)) := by
      calc (2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3 = (2 : ℝ) ^ (-(2 : ℤ)) * ((α₀ / 2) * (α₀ / 2) * (α₀ / 2)) := by
            norm_num; ring
        _ ≤ (2 : ℝ) ^ (-(2 : ℤ)) * (((A₁.card : ℝ) / (B'.card : ℝ)) *
              ((A₂.card : ℝ) / (B₁.card : ℝ)) * ((A₃.card : ℝ) / (B₁.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = _ := by ring
    have h1 : (2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3 * (B₁.card : ℝ) * (B'.card : ℝ) ≤ (B'.card : ℝ) := by
      calc (2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3 * (B₁.card : ℝ) * (B'.card : ℝ)
          ≤ (2 : ℝ) ^ (-(2 : ℤ)) * ((A₁.card : ℝ) / (B'.card : ℝ)) *
            ((A₂.card : ℝ) / (B₁.card : ℝ)) * ((A₃.card : ℝ) / (B₁.card : ℝ)) *
            (B₁.card : ℝ) * (B'.card : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_ge hB₁_pos.le) hB'pos.le
        _ ≤ (A₁.card : ℝ) := hmany.trans hle_A₁
        _ ≤ (B'.card : ℝ) := hA₁_le_B'
    have h2 : (2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3 * (B₁.card : ℝ) ≤ 1 :=
      le_of_mul_le_mul_right (by simpa [one_mul] using h1) hB'pos
    have h3 : (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ)) = 1 / ((2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3) := by
      rw [one_div, mul_inv, zpow_neg]; norm_num
    rw [h3, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(5 : ℤ)) * α₀ ^ 3)]
    linarith only [h2]
  have hB₁_lb := bohr_card_ge Γ (fun γ => δ₁ * ρ γ)
    (fun γ hγ => ⟨mul_pos hδ₁_pos (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1),
      (mul_le_of_le_one_left (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le hδ₁_le1).trans (hρ_bnd γ hγ).2⟩)
  have hprod_lb : Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (d : ℝ))) * (ρ_min / 8) ^ (2 * d) ≤
      ∏ γ ∈ Γ, (δ₁ * ρ γ / 8) ^ 2 := by
    have hterm : ∀ γ ∈ Γ, Real.exp (-(100 * L₀)) * (ρ_min / 8) ^ 2 ≤ (δ₁ * ρ γ / 8) ^ 2 := by
      intro γ hγ
      have h1 : Real.exp (-(50 * L₀)) * (ρ_min / 8) ≤ δ₁ * ρ γ / 8 := by
        rw [show δ₁ * ρ γ / 8 = δ₁ * (ρ γ / 8) by ring]
        exact mul_le_mul hδ₁_exp (div_le_div_of_nonneg_right (hρ_bnd γ hγ).1 (by norm_num))
          (by positivity) hδ₁_pos.le
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      have hexp : (2 : ℕ) * (-(50 * L₀)) = -(100 * L₀) := by push_cast; ring
      rwa [hexp] at hsq
    calc Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (d : ℝ))) * (ρ_min / 8) ^ (2 * d)
        ≤ Real.exp (-(100 * L₀) * (d : ℝ)) * (ρ_min / 8) ^ (2 * d) := by
          apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (by positivity)
          have hL2 : L₀ ≤ L₀ ^ 2 := by nlinarith only [hL₀_ge3']
          have hL3 : L₀ ≤ L₀ ^ 3 := by nlinarith only [hL2, hL₀_ge3']
          have h100 : (100 : ℝ) * L₀ ≤ (2 : ℝ) ^ 10 * L₀ ^ 3 := by nlinarith only [hL3, hL₀_ge3']
          nlinarith only [h100, hd_pos]
      _ = (Real.exp (-(100 * L₀)) * (ρ_min / 8) ^ 2) ^ d := by
          rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm 2 d]; ring_nf
      _ = ∏ _γ ∈ Γ, (Real.exp (-(100 * L₀)) * (ρ_min / 8) ^ 2) := by
          rw [Finset.prod_const]
      _ ≤ ∏ γ ∈ Γ, (δ₁ * ρ γ / 8) ^ 2 :=
          finset_prod_le_prod_real Γ _ _ (fun _ _ => by positivity) hterm
  calc (p : ℝ) * Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (d : ℝ))) * (ρ_min / 8) ^ (2 * d)
      = (p : ℝ) * (Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (d : ℝ))) * (ρ_min / 8) ^ (2 * d)) := by ring
    _ ≤ (p : ℝ) * ∏ γ ∈ Γ, (δ₁ * ρ γ / 8) ^ 2 :=
        mul_le_mul_of_nonneg_left hprod_lb (Nat.cast_nonneg p)
    _ ≤ (B₁.card : ℝ) := hB₁_lb
    _ ≤ (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ)) := hB₁_ub

private lemma bloom_step_case2_radii
    {L₀ α₀ α α' ρ_min δ₂ lam d_r Λ_r : ℝ}
    (hα₀_pos : 0 < α₀) (hL₀_ge3 : 3 ≤ L₀) (hα₀_inv_le_exp : α₀⁻¹ ≤ Real.exp L₀)
    (hd_pos : 0 < d_r) (hd_le_exp : d_r ≤ Real.exp (20 * L₀))
    (hρmin_pos : 0 < ρ_min) (hρmin_le : ρ_min ≤ 1)
    (hδ₂_exp : Real.exp (-(90 * L₀)) ≤ δ₂)
    (hα_ge : α₀ ≤ α) (hα'_ge : (2 : ℝ) ^ (-(6 : ℤ)) * α ≤ α') (hα'_le : α' ≤ (2 : ℝ) ^ (-(6 : ℤ)))
    (hL'_le : calL α' ≤ 3 * L₀)
    (hΛ_nn : 0 ≤ Λ_r) (hΛ_bound : Λ_r ≤ (2 : ℝ) ^ 27 * L₀ * α⁻¹)
    (hlam_lo : 1 / 2 ≤ lam) :
    let κ : ℝ := (2 : ℝ) ^ (-(27 : ℤ)) * d_r⁻¹ * α' * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2))
    let r₀ : ℝ := min 1 ((4 * (Λ_r + 1))⁻¹)
    ρ_min * Real.exp (-(500 * L₀ ^ 2)) ≤ lam * r₀ ∧
    ∀ ρv : ℝ, ρ_min ≤ ρv → ρ_min * Real.exp (-(500 * L₀ ^ 2)) ≤ lam * min (κ * δ₂ * ρv) r₀ := by
  intro κ r₀
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
  have hα'_pos : 0 < α' := lt_of_lt_of_le (by positivity) hα'_ge
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hlam_exp : Real.exp (-L₀) ≤ lam := by
    have h2e : Real.exp (-L₀) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp L₀, hL₀_ge3])
    linarith
  have hr₀_exp : Real.exp (-(100 * L₀)) ≤ r₀ := by
    have h1 : Real.exp (-(100 * L₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 4 * (Λ_r + 1) ≤ Real.exp (100 * L₀) := by
      have hΛ_e : Λ_r ≤ (2 : ℝ) ^ 27 * L₀ * α₀⁻¹ :=
        hΛ_bound.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hα₀_pos hα_ge) (by positivity))
      have h227 : (2 : ℝ) ^ 27 ≤ Real.exp (10 * L₀) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 27 ≤ (Real.exp 1) ^ 27 := pow_le_pow_left₀ (by norm_num) h2e 27
          _ = Real.exp 27 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (10 * L₀) := Real.exp_le_exp.mpr (by linarith)
      have hΛ_e2 : Λ_r ≤ Real.exp (12 * L₀) := by
        calc Λ_r ≤ (2 : ℝ) ^ 27 * L₀ * α₀⁻¹ := hΛ_e
          _ ≤ Real.exp (10 * L₀) * Real.exp L₀ * Real.exp L₀ :=
              mul_le_mul (mul_le_mul h227 (exp_ge_linear L₀) (by linarith) (Real.exp_pos _).le)
                hα₀_inv_le_exp (by positivity) (by positivity)
          _ = Real.exp (12 * L₀) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h1e : (1 : ℝ) ≤ Real.exp (12 * L₀) := Real.one_le_exp (by linarith)
      have h8e : (8 : ℝ) ≤ Real.exp (88 * L₀) := by linarith [Real.add_one_le_exp (88 * L₀)]
      calc 4 * (Λ_r + 1) ≤ 8 * Real.exp (12 * L₀) := by linarith
        _ ≤ Real.exp (88 * L₀) * Real.exp (12 * L₀) :=
            mul_le_mul_of_nonneg_right h8e (Real.exp_pos _).le
        _ = Real.exp (100 * L₀) := by rw [← Real.exp_add]; congr 1; ring
    exact le_min h1 (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h2)
  have hκ_exp : Real.exp (-(350 * L₀ ^ 2)) ≤ κ := by
    have hinv_d : Real.exp (-(20 * L₀)) ≤ d_r⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hd_pos hd_le_exp
    have hα'_exp : Real.exp (-(7 * L₀)) ≤ α' := by
      have h26 : Real.exp (-(6 * L₀)) ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
        have h1 : (2 : ℝ) ^ 6 ≤ Real.exp (6 * L₀) := by
          have h2e : (2 : ℝ) ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
          calc (2 : ℝ) ^ 6 ≤ (Real.exp L₀) ^ 6 := pow_le_pow_left₀ (by norm_num) h2e 6
            _ = Real.exp (6 * L₀) := by rw [← Real.exp_nat_mul]; norm_num
        rw [Real.exp_neg, show (2 : ℝ) ^ (-(6 : ℤ)) = ((2 : ℝ) ^ 6)⁻¹ by norm_num]
        exact inv_anti₀ (by positivity) h1
      have hα0_exp : Real.exp (-L₀) ≤ α₀ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hα₀_pos]; exact hα₀_inv_le_exp
      calc Real.exp (-(7 * L₀)) = Real.exp (-(6 * L₀)) * Real.exp (-L₀) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * α :=
            mul_le_mul h26 (hα0_exp.trans hα_ge) (Real.exp_pos _).le (by positivity)
        _ ≤ α' := hα'_ge
    have h227 : Real.exp (-(27 * L₀)) ≤ (2 : ℝ) ^ (-(27 : ℤ)) := by
      have h1 : (2 : ℝ) ^ 27 ≤ Real.exp (27 * L₀) := by
        have h2e : (2 : ℝ) ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
        calc (2 : ℝ) ^ 27 ≤ (Real.exp L₀) ^ 27 := pow_le_pow_left₀ (by norm_num) h2e 27
          _ = Real.exp (27 * L₀) := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, show (2 : ℝ) ^ (-(27 : ℤ)) = ((2 : ℝ) ^ 27)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) h1
    have hcal_exp : Real.exp (-(288 * L₀ ^ 2)) ≤ Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hsq : (calL α') ^ 2 ≤ (3 * L₀) ^ 2 :=
        pow_le_pow_left₀ (by linarith [(calL_bounds hα'_pos (hα'_le.trans (by norm_num))).1]) hL'_le 2
      nlinarith only [hsq]
    have hlin : -(350 * L₀ ^ 2) ≤ -(27 * L₀) + -(20 * L₀) + -(7 * L₀) + -(288 * L₀ ^ 2) := by
      nlinarith only [hL₀_ge3]
    calc Real.exp (-(350 * L₀ ^ 2))
        ≤ Real.exp (-(27 * L₀) + -(20 * L₀) + -(7 * L₀) + -(288 * L₀ ^ 2)) :=
          Real.exp_le_exp.mpr hlin
      _ = Real.exp (-(27 * L₀)) * Real.exp (-(20 * L₀)) * Real.exp (-(7 * L₀)) *
            Real.exp (-(288 * L₀ ^ 2)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ (2 : ℝ) ^ (-(27 : ℤ)) * d_r⁻¹ * α' * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) :=
          mul_le_mul (mul_le_mul (mul_le_mul h227 hinv_d (Real.exp_pos _).le (by positivity))
            hα'_exp (Real.exp_pos _).le (by positivity))
            hcal_exp (Real.exp_pos _).le (by positivity)
  refine ⟨?_, ?_⟩
  · calc ρ_min * Real.exp (-(500 * L₀ ^ 2))
        ≤ 1 * Real.exp (-L₀ + -(100 * L₀)) :=
          mul_le_mul hρmin_le (Real.exp_le_exp.mpr (by nlinarith only [hL₀_ge3]))
            (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-L₀) * Real.exp (-(100 * L₀)) := by rw [one_mul, Real.exp_add]
      _ ≤ lam * r₀ := mul_le_mul hlam_exp hr₀_exp (Real.exp_pos _).le (by linarith)
  · intro ρv hρv
    have hmin_ge : ρ_min * Real.exp (-(499 * L₀ ^ 2)) ≤ min (κ * δ₂ * ρv) r₀ := by
      apply le_min
      · calc ρ_min * Real.exp (-(499 * L₀ ^ 2))
            ≤ ρ_min * (Real.exp (-(350 * L₀ ^ 2)) * Real.exp (-(90 * L₀))) := by
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hL₀_ge3])) hρmin_pos.le
          _ = (Real.exp (-(350 * L₀ ^ 2)) * Real.exp (-(90 * L₀))) * ρ_min := mul_comm _ _
          _ ≤ (κ * δ₂) * ρv :=
              mul_le_mul (mul_le_mul hκ_exp hδ₂_exp (Real.exp_pos _).le hκ_pos.le)
                hρv hρmin_pos.le (mul_nonneg hκ_pos.le (lt_of_lt_of_le (Real.exp_pos _) hδ₂_exp).le)
      · calc ρ_min * Real.exp (-(499 * L₀ ^ 2))
            ≤ 1 * Real.exp (-(100 * L₀)) :=
              mul_le_mul hρmin_le (Real.exp_le_exp.mpr (by nlinarith only [hL₀_ge3]))
                (Real.exp_pos _).le (by norm_num)
          _ = Real.exp (-(100 * L₀)) := one_mul _
          _ ≤ r₀ := hr₀_exp
    calc ρ_min * Real.exp (-(500 * L₀ ^ 2))
        ≤ Real.exp (-L₀) * (ρ_min * Real.exp (-(499 * L₀ ^ 2))) := by
          rw [show Real.exp (-L₀) * (ρ_min * Real.exp (-(499 * L₀ ^ 2))) =
            ρ_min * Real.exp (-L₀ + -(499 * L₀ ^ 2)) by rw [Real.exp_add]; ring]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hL₀_ge3])) hρmin_pos.le
      _ ≤ lam * min (κ * δ₂ * ρv) r₀ :=
          mul_le_mul hlam_exp hmin_ge (mul_nonneg hρmin_pos.le (Real.exp_pos _).le) (by linarith)

private lemma bloom_step_case2
    {p : ℕ} [NeZero p] (hp_prime : Nat.Prime p) (h2ne : (2 : ZMod p) ≠ 0)
    (A₀ : Finset (ZMod p))
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hL₀_bnd : 2 ≤ calL α₀ ∧ Real.log (1 / α₀) + 2 ≤ calL α₀ ∧ calL α₀ ≤ Real.log (1 / α₀) + 3)
    (hL₀_ge3 : 3 ≤ calL α₀) (hα₀_inv_le_exp : α₀⁻¹ ≤ Real.exp (calL α₀))
    (Γ : Finset (DualGroup (ZMod p))) (ρ : DualGroup (ZMod p) → ℝ)
    (hd_ge1 : 1 ≤ Γ.card) (hd_le_exp : (Γ.card : ℝ) ≤ Real.exp (20 * calL α₀))
    {ρ_min : ℝ} (hρmin_pos : 0 < ρ_min) (hρmin_le : ρ_min ≤ 1)
    (hρ_bnd : ∀ γ ∈ Γ, ρ_min ≤ ρ γ ∧ ρ γ ≤ 2)
    {δ₁ δ₂ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₂_pos : 0 < δ₂) (hδ₂_le_δ₁ : δ₂ ≤ δ₁)
    (hδ₂_exp : Real.exp (-(90 * calL α₀)) ≤ δ₂)
    (hreg₁ : IsRegularBohr Γ (fun γ => δ₁ * ρ γ))
    (hreg₂ : IsRegularBohr Γ (fun γ => δ₂ * ρ γ))
    {α μ₁x α' : ℝ} (hα_ge : α₀ ≤ α) (_hα_le1 : α ≤ 1)
    (hμ₁_ge : (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α ≤ μ₁x)
    (hα'_ge : (2 : ℝ) ^ (-(6 : ℤ)) * α ≤ α') (hα'_le : α' ≤ (2 : ℝ) ^ (-(6 : ℤ)))
    (t' : ZMod p) (A₃ : Finset (ZMod p))
    (hA₃_tr : A₃ ⊆ A₀.image (· - t'))
    (hα₃_eq : (A₃.card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ) = μ₁x)
    (Λ : Finset (DualGroup (ZMod p)))
    (hΛ_card : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 19 * calL α' * α'⁻¹)
    (hΛ_inc : ∀ B'' : Finset (ZMod p),
      IsSymmetric B'' →
      HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) →
      ((sumset2 (sumset2 B'' B'') (bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)) \
          bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ) ≤
        (2 : ℝ) ^ (-(19 : ℤ)) * α' * ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ) →
      ((sumset2 B'' ((bohrSetZModFin Γ (fun γ => δ₂ * ρ γ)).image ((2 : ZMod p) * ·)) \
          ((bohrSetZModFin Γ (fun γ => δ₂ * ρ γ)).image ((2 : ZMod p) * ·))).card : ℝ) ≤
        (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) *
          (((bohrSetZModFin Γ (fun γ => δ₂ * ρ γ)).image ((2 : ZMod p) * ·)).card : ℝ) →
      ∃ y : ZMod p,
        (1 + (2 : ℝ) ^ (-(18 : ℤ))) *
            (((A₃.image (- ·)).card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ)) *
            (B''.card : ℝ) ≤ ((((A₃.image (- ·)).image (· - y)) ∩ B'').card : ℝ) ∨
        (1 + (2 : ℝ) ^ (-(18 : ℤ))) *
            ((A₃.card : ℝ) / ((bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)).card : ℝ)) *
            (B''.card : ℝ) ≤ (((A₃.image (· - y)) ∩ B'').card : ℝ)) :
    ∃ (Γ' : Finset (DualGroup (ZMod p))) (ρ' : DualGroup (ZMod p) → ℝ) (A_next : Finset (ZMod p)),
      1 ≤ Γ'.card ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + (2 : ℝ) ^ 27 * calL α₀ * α⁻¹ ∧
      (∀ γ ∈ Γ', ρ_min * Real.exp (-(500 * calL α₀ ^ 2)) ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
      IsRegularBohr Γ' ρ' ∧
      A_next ⊆ bohrSetZModFin Γ' ρ' ∧
      (∃ t'' : ZMod p, A_next ⊆ A₀.image (· - t'')) ∧
      (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α ≤
        (A_next.card : ℝ) / ((bohrSetZModFin Γ' ρ').card : ℝ) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  set L₀ := calL α₀
  set d := Γ.card
  set u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  set B₁ := bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)
  set B₂ := bohrSetZModFin Γ (fun γ => δ₂ * ρ γ)
  set B' := B₂.image ((2 : ZMod p) * ·)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
  have hα'_pos : 0 < α' := lt_of_lt_of_le (by positivity) hα'_ge
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ _ (fun γ hγ => mul_pos hδ₁_pos (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)))
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ _ (fun γ hγ => mul_pos hδ₂_pos (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)))
  have hB'_card : B'.card = B₂.card :=
    Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ h2ne h)
  have hA₂_card : (A₃.image (- ·)).card = A₃.card :=
    Finset.card_image_of_injective _ neg_injective
  have hL'_le : calL α' ≤ 3 * L₀ := by
    have h1 := calL_bounds hα'_pos (hα'_le.trans (by norm_num))
    have hlog_le : Real.log (1 / α') ≤ Real.log (1 / α₀) + 5 := by
      have hdiv : 1 / α' ≤ (2 : ℝ) ^ 6 * (1 / α₀) := by
        have hlow : (2 : ℝ) ^ (-(6 : ℤ)) * α₀ ≤ α' :=
          (mul_le_mul_of_nonneg_left hα_ge (by positivity)).trans hα'_ge
        rw [div_le_iff₀ hα'_pos]
        have hcalc : (2 : ℝ) ^ 6 * (1 / α₀) * α' = ((2 : ℝ) ^ 6 * α') / α₀ := by ring
        rw [hcalc, one_le_div hα₀_pos]
        have h26 : (2 : ℝ) ^ 6 * ((2 : ℝ) ^ (-(6 : ℤ)) * α₀) = α₀ := by rw [← mul_assoc]; norm_num
        nlinarith only [h26, hlow]
      calc Real.log (1 / α')
          ≤ Real.log ((2 : ℝ) ^ 6 * (1 / α₀)) := Real.log_le_log (by positivity) hdiv
        _ = Real.log ((2 : ℝ) ^ 6) + Real.log (1 / α₀) := Real.log_mul (by positivity) (by positivity)
        _ ≤ 5 + Real.log (1 / α₀) := by
            have h26 : (2 : ℝ) ^ 6 ≤ Real.exp 5 := by
              have h5 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 6
              norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h5
              linarith
            have hlog6 : Real.log ((2 : ℝ) ^ 6) ≤ 5 := by
              rw [Real.log_le_iff_le_exp (by positivity)]; exact h26
            exact add_le_add hlog6 le_rfl
        _ = Real.log (1 / α₀) + 5 := add_comm _ _
    linarith [h1.2.2, hL₀_bnd.2.1, hL₀_ge3]
  have hΛ_bound : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 27 * L₀ * α⁻¹ := by
    have hα'_inv : α'⁻¹ ≤ (2 : ℝ) ^ 6 * α⁻¹ := by
      rw [inv_le_comm₀ hα'_pos (by positivity)]
      have : ((2 : ℝ) ^ 6 * α⁻¹)⁻¹ = (2 : ℝ) ^ (-(6 : ℤ)) * α := by
        rw [mul_inv, inv_inv]; norm_num
      rwa [this]
    calc (Λ.card : ℝ)
        ≤ (2 : ℝ) ^ 19 * calL α' * α'⁻¹ := hΛ_card
      _ ≤ (2 : ℝ) ^ 19 * (3 * L₀) * ((2 : ℝ) ^ 6 * α⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL'_le (by positivity))
            hα'_inv (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ 27 * L₀ * α⁻¹ := by
          have hnn : (0 : ℝ) ≤ L₀ * α⁻¹ := by positivity
          have hcoef : (2 : ℝ) ^ 19 * 3 * (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 27 := by norm_num
          nlinarith only [hnn, hcoef]
  -- Define Γ₀ = Γ ∪ Λ.image (mulDual u2) and radii ρ₀
  let κ : ℝ := (2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * α' * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2))
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_le : κ ≤ (2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * α' := by
    dsimp [κ]
    have hexp1 : Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (calL α')])
    exact mul_le_of_le_one_right (by positivity) hexp1
  have hκ_ub : 4 * κ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (d : ℝ)⁻¹ := by
    have h1 : α' ≤ 1 := hα'_le.trans (by norm_num)
    calc 4 * κ ≤ 4 * ((2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * α') := by linarith
      _ ≤ 4 * ((2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * 1) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
      _ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (d : ℝ)⁻¹ := by
          have hc : (4 : ℝ) * (2 : ℝ) ^ (-(27 : ℤ)) ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by norm_num
          nlinarith only [hc, show (0 : ℝ) < (d : ℝ)⁻¹ by positivity]
  let r₀ : ℝ := min 1 ((4 * ((Λ.card : ℝ) + 1))⁻¹)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let Γ₀ : Finset (DualGroup (ZMod p)) := Γ ∪ Λ.image (mulDual u2)
  let ρ₀ : DualGroup (ZMod p) → ℝ := fun γ =>
    if γ ∈ Γ then min (κ * δ₂ * ρ γ) r₀ else r₀
  have hρ₀_bnd : ∀ γ ∈ Γ₀, 0 ≤ ρ₀ γ ∧ ρ₀ γ ≤ 2 := by
    intro γ _
    dsimp only [ρ₀]
    split_ifs with hγ
    · exact ⟨le_min (mul_nonneg (mul_nonneg hκ_pos.le hδ₂_pos.le)
          (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le) hr₀_pos.le,
        (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))⟩
    · exact ⟨hr₀_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  obtain ⟨lam, hlam_lo, hlam_hi, hreg₀⟩ := prove_claim_11 p hp_prime Γ₀ ρ₀ hρ₀_bnd
  let Γ'' := Γ₀.image (mulDual u2⁻¹)
  let ρ'' : DualGroup (ZMod p) → ℝ := fun γ' => lam * ρ₀ (mulDual u2 γ')
  let B₀ := bohrSetZModFin Γ₀ (fun γ => lam * ρ₀ γ)
  let B'' := bohrSetZModFin Γ'' ρ''
  have hB''_eq : B'' = B₀.image ((2 : ZMod p) * ·) := by
    simpa [B'', B₀, Γ'', ρ'', u2] using bohr_dilate_eq u2 Γ₀ ρ₀ lam
  have hreg'' : IsRegularBohr Γ'' ρ'' :=
    bohr_dilate_regular u2 Γ₀ (fun γ => lam * ρ₀ γ) hreg₀
  have hsym'' : IsSymmetric B'' := bohr_symmetric Γ'' ρ''
  have hctrl'' : HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) := by
    intro y hy γ hγ
    rw [hB''_eq] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hγ₀ : mulDual u2 γ ∈ Γ₀ :=
      Finset.mem_union_right Γ (Finset.mem_image.mpr ⟨γ, hγ, rfl⟩)
    have hzγ := (Finset.mem_filter.mp hz).2 (mulDual u2 γ) hγ₀
    rw [evalChar_mulDual] at hzγ
    have hρ₀_le_r₀ : ρ₀ (mulDual u2 γ) ≤ r₀ := by
      dsimp only [ρ₀]; split_ifs <;> [exact min_le_right _ _; exact le_rfl]
    have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨γ, hγ⟩)
    have hr₀_le : r₀ ≤ (4 * (Λ.card : ℝ))⁻¹ :=
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (by linarith))
    rw [norm_sub_rev]
    exact le_of_lt <| by
      calc ‖evalChar γ ((u2 : ZMod p) * z) - 1‖
          < lam * ρ₀ (mulDual u2 γ) := hzγ
        _ ≤ 1 * r₀ := mul_le_mul hlam_hi hρ₀_le_r₀ (hρ₀_bnd _ hγ₀).1 (by norm_num)
        _ = r₀ := one_mul _
        _ ≤ (4 * (Λ.card : ℝ))⁻¹ := hr₀_le
  have hB''_in_B₁ : sumset2 B'' B'' ⊆ bohrSetZModFin Γ (fun γ => (4 * κ) * (δ₁ * ρ γ)) := by
    intro w hw
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := (mem_sumset2_iff _ _ _).mp hw
    rw [hB''_eq] at hy₁ hy₂
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hy₂
    simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro γ hγ
    have hγ₀ : γ ∈ Γ₀ := Finset.mem_union_left _ hγ
    have h1 := (Finset.mem_filter.mp hz₁).2 γ hγ₀
    have h2 := (Finset.mem_filter.mp hz₂).2 γ hγ₀
    have hρ₀_le : ρ₀ γ ≤ κ * δ₂ * ρ γ := by simp only [ρ₀, ite_eq_left, hγ, min_le_left]
    have hstep_b : ∀ z : ZMod p, ‖evalChar γ z - 1‖ < lam * ρ₀ γ →
        ‖evalChar γ (2 * z) - 1‖ < 2 * (κ * δ₁ * ρ γ) := fun z hz => by
      calc ‖evalChar γ (2 * z) - 1‖ = ‖evalChar γ (z + z) - 1‖ := by rw [two_mul]
        _ ≤ 2 * ‖evalChar γ z - 1‖ := evalChar_sub_one_two_mul γ z
        _ < 2 * (lam * ρ₀ γ) := mul_lt_mul_of_pos_left hz (by norm_num)
        _ ≤ 2 * (1 * (κ * δ₂ * ρ γ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hlam_hi hρ₀_le (hρ₀_bnd _ hγ₀).1 (by norm_num)) (by norm_num)
        _ ≤ 2 * (κ * δ₁ * ρ γ) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₂_le_δ₁ hκ_pos.le)
                (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le) (by norm_num)
    calc ‖evalChar γ (2 * z₁ + 2 * z₂) - 1‖
        ≤ ‖evalChar γ (2 * z₁) - 1‖ + ‖evalChar γ (2 * z₂) - 1‖ := evalChar_sub_one_add γ _ _
      _ < 2 * (κ * δ₁ * ρ γ) + 2 * (κ * δ₁ * ρ γ) := add_lt_add (hstep_b z₁ h1) (hstep_b z₂ h2)
      _ = (4 * κ) * (δ₁ * ρ γ) := by ring
  have hdiff_B₁ : ((sumset2 (sumset2 B'' B'') B₁ \ B₁).card : ℝ) ≤
      (2 : ℝ) ^ (-(19 : ℤ)) * α' * (B₁.card : ℝ) := by
    have hreg_b := bohr_regular_sumset_card Γ (fun γ => δ₁ * ρ γ)
      (fun γ hγ => mul_nonneg hδ₁_pos.le (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le)
      hreg₁ (4 * κ) (by positivity) hκ_ub (sumset2 B'' B'') hB''_in_B₁
    have hcoef : (2 : ℝ) ^ 6 * (d : ℝ) * (4 * κ) ≤ (2 : ℝ) ^ (-(19 : ℤ)) * α' := by
      have hcalc : ((2 : ℝ) ^ 6 * (d : ℝ) * 4) * ((2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * α') =
          (2 : ℝ) ^ (-(19 : ℤ)) * α' := by
        rw [show ((2 : ℝ) ^ 6 * (d : ℝ) * 4) * ((2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * α') =
            ((2 : ℝ) ^ 6 * 4 * (2 : ℝ) ^ (-(27 : ℤ))) * ((d : ℝ) * (d : ℝ)⁻¹) * α' by ring,
            mul_inv_cancel₀ hd_pos.ne', mul_one,
            show (2 : ℝ) ^ 6 * 4 * (2 : ℝ) ^ (-(27 : ℤ)) = (2 : ℝ) ^ (-(19 : ℤ)) by norm_num]
      have hmul := mul_le_mul_of_nonneg_left hκ_le (show (0 : ℝ) ≤ (2 : ℝ) ^ 6 * (d : ℝ) * 4 by positivity)
      have hassoc : (2 : ℝ) ^ 6 * (d : ℝ) * (4 * κ) = ((2 : ℝ) ^ 6 * (d : ℝ) * 4) * κ := by ring
      rw [hassoc]
      exact hmul.trans hcalc.le
    exact hreg_b.trans (mul_le_mul_of_nonneg_right hcoef hB₁_pos.le)
  have hdiff_B' : ((sumset2 B'' B' \ B').card : ℝ) ≤
      (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) * (B'.card : ℝ) := by
    have hB₀_in : B₀ ⊆ bohrSetZModFin Γ (fun γ => κ * (δ₂ * ρ γ)) := by
      intro z hz
      simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
      intro γ hγ
      have h1 := (Finset.mem_filter.mp hz).2 γ (Finset.mem_union_left _ hγ)
      have hρ₀_le : ρ₀ γ ≤ κ * δ₂ * ρ γ := by simp only [ρ₀, ite_eq_left, hγ, min_le_left]
      calc ‖evalChar γ z - 1‖ < lam * ρ₀ γ := h1
        _ ≤ 1 * (κ * δ₂ * ρ γ) := mul_le_mul hlam_hi hρ₀_le (hρ₀_bnd _ (Finset.mem_union_left _ hγ)).1 (by norm_num)
        _ = κ * (δ₂ * ρ γ) := by ring
    have hcard_eq : (sumset2 B'' B' \ B').card = (sumset2 B₀ B₂ \ B₂).card := by
      have himg_eq : sumset2 B'' B' \ B' = (sumset2 B₀ B₂ \ B₂).image ((2 : ZMod p) * ·) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_image, mem_sumset2_iff, hB''_eq, B']
        constructor
        · rintro ⟨⟨a, ⟨z₁, hz₁, rfl⟩, b, ⟨z₂, hz₂, rfl⟩, rfl⟩, hnot⟩
          refine ⟨z₁ + z₂, ⟨⟨z₁, hz₁, z₂, hz₂, rfl⟩, fun hmem => hnot ⟨z₁ + z₂, hmem, mul_add _ _ _⟩⟩,
            mul_add 2 z₁ z₂⟩
        · rintro ⟨w, ⟨⟨z₁, hz₁, z₂, hz₂, rfl⟩, hnot⟩, rfl⟩
          refine ⟨⟨2 * z₁, ⟨z₁, hz₁, rfl⟩, 2 * z₂, ⟨z₂, hz₂, rfl⟩, (mul_add _ _ _).symm⟩, ?_⟩
          rintro ⟨z, hz, heq⟩
          exact hnot ((mul_left_cancel₀ h2ne heq) ▸ hz)
      rw [himg_eq, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ h2ne h)]
    rw [hcard_eq, hB'_card]
    have hreg_b := bohr_regular_sumset_card Γ (fun γ => δ₂ * ρ γ)
      (fun γ hγ => mul_nonneg hδ₂_pos.le (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le)
      hreg₂ κ hκ_pos.le (by linarith only [hκ_ub, hκ_pos]) B₀ hB₀_in
    have hcoef : (2 : ℝ) ^ 6 * (d : ℝ) * κ ≤
        (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) := by
      have hcalc : (2 : ℝ) ^ 6 * (d : ℝ) * κ =
          (2 : ℝ) ^ (-(21 : ℤ)) * α' * Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) := by
        dsimp [κ]
        rw [show (2 : ℝ) ^ 6 * (d : ℝ) * ((2 : ℝ) ^ (-(27 : ℤ)) * (d : ℝ)⁻¹ * α' *
              Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2))) =
            ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(27 : ℤ))) * ((d : ℝ) * (d : ℝ)⁻¹) * α' *
              Real.exp (-((2 : ℝ) ^ 5 * (calL α') ^ 2)) by ring,
            mul_inv_cancel₀ hd_pos.ne', mul_one,
            show (2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(27 : ℤ)) = (2 : ℝ) ^ (-(21 : ℤ)) by norm_num]
      rw [hcalc]
      have h1 : (2 : ℝ) ^ (-(21 : ℤ)) * α' ≤ (2 : ℝ) ^ (-(4 : ℤ)) := by
        have hα'1 : α' ≤ 1 := hα'_le.trans (by norm_num)
        have hc : (2 : ℝ) ^ (-(21 : ℤ)) ≤ (2 : ℝ) ^ (-(4 : ℤ)) := by norm_num
        exact (mul_le_of_le_one_right (by positivity) hα'1).trans hc
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact hreg_b.trans (mul_le_mul_of_nonneg_right hcoef hB₂_pos.le)
  -- Apply hΛ_inc to B''!
  obtain ⟨y, hy_inc⟩ := hΛ_inc B'' hsym'' hctrl'' hdiff_B₁ hdiff_B'
  have hΓ''_card : Γ''.card = Γ₀.card :=
    Finset.card_image_of_injective _ (mulDual_injective u2⁻¹)
  have hΓ''_ge1 : 1 ≤ Γ''.card := by
    rw [hΓ''_card]
    exact le_trans hd_ge1 (Finset.card_le_card Finset.subset_union_left)
  have hΓ''_le : (Γ''.card : ℝ) ≤ (d : ℝ) + (2 : ℝ) ^ 27 * L₀ * α⁻¹ := by
    rw [hΓ''_card]
    have h1 : Γ₀.card ≤ d + Λ.card :=
      (Finset.card_union_le Γ _).trans (Nat.add_le_add_left Finset.card_image_le d)
    have h1r : (Γ₀.card : ℝ) ≤ (d : ℝ) + (Λ.card : ℝ) := by exact_mod_cast h1
    linarith only [h1r, hΛ_bound]
  have hrad := bloom_step_case2_radii hα₀_pos hL₀_ge3 hα₀_inv_le_exp hd_pos hd_le_exp
    hρmin_pos hρmin_le hδ₂_exp hα_ge hα'_ge hα'_le hL'_le (Nat.cast_nonneg _) hΛ_bound hlam_lo
  have hρ''_bnd : ∀ γ' ∈ Γ'', ρ_min * Real.exp (-(500 * L₀ ^ 2)) ≤ ρ'' γ' ∧ ρ'' γ' ≤ 2 := by
    intro γ' hγ'
    obtain ⟨γ, hγ₀, rfl⟩ := Finset.mem_image.mp hγ'
    dsimp only [ρ'']
    rw [mulDual_mul_inv]
    refine ⟨?_, (mul_le_of_le_one_left (hρ₀_bnd γ hγ₀).1 hlam_hi).trans (hρ₀_bnd γ hγ₀).2⟩
    dsimp only [ρ₀]
    by_cases hγ : γ ∈ Γ
    · simp only [hγ, ↓reduceIte]; exact hrad.2 (ρ γ) (hρ_bnd γ hγ).1
    · simp only [hγ, ↓reduceIte]; exact hrad.1
  have hB''_pos : (0 : ℝ) < (B''.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ'' ρ'' (fun γ' hγ' => lt_of_lt_of_le (by positivity) (hρ''_bnd γ' hγ').1))
  have hinc_coef : (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α ≤ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * μ₁x := by
    have h1 : (1 + (2 : ℝ) ^ (-(20 : ℤ))) ≤ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * (1 - (2 : ℝ) ^ (-(19 : ℤ))) := by
      norm_num
    calc (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α
        ≤ ((1 + (2 : ℝ) ^ (-(18 : ℤ))) * (1 - (2 : ℝ) ^ (-(19 : ℤ)))) * α :=
          mul_le_mul_of_nonneg_right h1 hα_pos.le
      _ = (1 + (2 : ℝ) ^ (-(18 : ℤ))) * ((1 - (2 : ℝ) ^ (-(19 : ℤ))) * α) := by ring
      _ ≤ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * μ₁x :=
          mul_le_mul_of_nonneg_left hμ₁_ge (by norm_num)
  rcases hy_inc with hy₂ | hy₃
  · let A_next := (A₃.image (· + y)) ∩ B''
    have hcard_neg : (((A₃.image (- ·)).image (· - y)) ∩ B'').card ≤ A_next.card := by
      refine Finset.card_le_card_of_injOn (fun w => -w) ?_ (fun a _ b _ h => neg_injective h)
      intro w hw
      obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hwA
      obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.mp ha₂
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a₃, ha₃, by ring⟩, hsym'' _ hwB⟩
    refine ⟨Γ'', ρ'', A_next, hΓ''_ge1, hΓ''_le, hρ''_bnd, hreg'', Finset.inter_subset_right, ?_, ?_⟩
    · refine ⟨t' - y, fun w hw => ?_⟩
      obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (hA₃_tr ha₃)
      exact Finset.mem_image.mpr ⟨a₀, ha₀, by ring⟩
    · rw [le_div_iff₀ hB''_pos]
      have h1 : (1 + (2 : ℝ) ^ (-(18 : ℤ))) * μ₁x * (B''.card : ℝ) ≤ (A_next.card : ℝ) := by
        have hcard_r : ((((A₃.image (- ·)).image (· - y)) ∩ B'').card : ℝ) ≤ (A_next.card : ℝ) := by
          exact_mod_cast hcard_neg
        rw [hA₂_card, hα₃_eq] at hy₂
        exact hy₂.trans hcard_r
      exact (mul_le_mul_of_nonneg_right hinc_coef hB''_pos.le).trans h1
  · let A_next := (A₃.image (· - y)) ∩ B''
    refine ⟨Γ'', ρ'', A_next, hΓ''_ge1, hΓ''_le, hρ''_bnd, hreg'', Finset.inter_subset_right, ?_, ?_⟩
    · refine ⟨t' + y, fun w hw => ?_⟩
      obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (hA₃_tr ha₃)
      exact Finset.mem_image.mpr ⟨a₀, ha₀, by ring⟩
    · rw [le_div_iff₀ hB''_pos]
      have h1 : (1 + (2 : ℝ) ^ (-(18 : ℤ))) * μ₁x * (B''.card : ℝ) ≤ (A_next.card : ℝ) := by
        rw [hα₃_eq] at hy₃; exact hy₃
      exact (mul_le_mul_of_nonneg_right hinc_coef hB''_pos.le).trans h1

private lemma bloom_make_narrowings
    {p : ℕ} [NeZero p] (hp_prime : Nat.Prime p)
    {α₀ α ρ_min : ℝ} (hα₀_pos : 0 < α₀) (hα_ge : α₀ ≤ α) (hα_le1 : α ≤ 1)
    (hL₀_ge3 : 3 ≤ calL α₀) (hα₀_inv_le_exp : α₀⁻¹ ≤ Real.exp (calL α₀))
    (Γ : Finset (DualGroup (ZMod p))) (ρ : DualGroup (ZMod p) → ℝ)
    (hd_ge1 : 1 ≤ Γ.card) (hd_le_exp : (Γ.card : ℝ) ≤ Real.exp (20 * calL α₀))
    (hρmin_pos : 0 < ρ_min) (hρ_bnd : ∀ γ ∈ Γ, ρ_min ≤ ρ γ ∧ ρ γ ≤ 2) :
    ∃ (δ₁ δ₂ : ℝ),
      0 < δ₁ ∧ δ₁ ≤ 1 ∧ δ₁ ≤ (2 : ℝ) ^ (-(28 : ℤ)) * (Γ.card : ℝ)⁻¹ * α ∧
      Real.exp (-(50 * calL α₀)) ≤ δ₁ ∧ IsRegularBohr Γ (fun γ => δ₁ * ρ γ) ∧
      0 < δ₂ ∧ δ₂ ≤ δ₁ ∧ 2 * δ₂ ≤ (2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α * δ₁ ∧
      Real.exp (-(90 * calL α₀)) ≤ δ₂ ∧ IsRegularBohr Γ (fun γ => δ₂ * ρ γ) := by
  set L₀ := calL α₀
  set d := Γ.card
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
  have hinv_d : Real.exp (-(20 * L₀)) ≤ (d : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hd_pos hd_le_exp
  have hα_exp : Real.exp (-L₀) ≤ α := by
    calc Real.exp (-L₀) = (Real.exp L₀)⁻¹ := Real.exp_neg L₀
      _ ≤ α₀ := by rw [inv_le_comm₀ (Real.exp_pos _) hα₀_pos]; exact hα₀_inv_le_exp
      _ ≤ α := hα_ge
  let η₁ : ℝ := (2 : ℝ) ^ (-(28 : ℤ)) * (d : ℝ)⁻¹ * α
  have hη₁_pos : 0 < η₁ := by dsimp [η₁]; positivity
  have hη₁_le1 : η₁ ≤ 1 := by
    have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd_ge1)
    have h2 : (2 : ℝ) ^ (-(28 : ℤ)) ≤ 1 := by norm_num
    exact mul_le_one_of_le_one (mul_le_one_of_le_one h2 (by positivity) hd1) hα_pos.le hα_le1
  obtain ⟨lam₁, hlam₁_lo, hlam₁_hi, hreg₁⟩ := prove_claim_11 p hp_prime Γ (fun γ => η₁ * ρ γ)
    (fun γ hγ => ⟨mul_nonneg hη₁_pos.le (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le,
      (mul_le_of_le_one_left (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le hη₁_le1).trans (hρ_bnd γ hγ).2⟩)
  let δ₁ : ℝ := lam₁ * η₁
  have hδ₁_eq : (fun γ => lam₁ * (η₁ * ρ γ)) = (fun γ => δ₁ * ρ γ) := by
    funext γ; dsimp [δ₁]; ring
  rw [hδ₁_eq] at hreg₁
  have hδ₁_pos : 0 < δ₁ := mul_pos (by linarith) hη₁_pos
  have hδ₁_ub : δ₁ ≤ (2 : ℝ) ^ (-(28 : ℤ)) * (d : ℝ)⁻¹ * α :=
    mul_le_of_le_one_left hη₁_pos.le hlam₁_hi
  have hδ₁_le1 : δ₁ ≤ 1 := mul_le_one_of_le_one hlam₁_hi hη₁_pos.le hη₁_le1
  have hδ₁_lb : (2 : ℝ) ^ (-(29 : ℤ)) * (d : ℝ)⁻¹ * α ≤ δ₁ := by
    have h1 : (1 / 2 : ℝ) * η₁ ≤ δ₁ := mul_le_mul_of_nonneg_right hlam₁_lo hη₁_pos.le
    have h2 : (1 / 2 : ℝ) * η₁ = (2 : ℝ) ^ (-(29 : ℤ)) * (d : ℝ)⁻¹ * α := by
      dsimp [η₁]
      rw [show (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(28 : ℤ)) * (d : ℝ)⁻¹ * α) =
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(28 : ℤ))) * (d : ℝ)⁻¹ * α by ring,
          show (1 / 2 : ℝ) * (2 : ℝ) ^ (-(28 : ℤ)) = (2 : ℝ) ^ (-(29 : ℤ)) by norm_num]
    linarith only [h1, h2]
  have hδ₁_exp : Real.exp (-(50 * L₀)) ≤ δ₁ := by
    have h229 : Real.exp (-(29 * L₀)) ≤ (2 : ℝ) ^ (-(29 : ℤ)) := by
      have h1 : (2 : ℝ) ^ 29 ≤ Real.exp (29 * L₀) := by
        have h2e : (2 : ℝ) ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
        calc (2 : ℝ) ^ 29 ≤ (Real.exp L₀) ^ 29 := pow_le_pow_left₀ (by norm_num) h2e 29
          _ = Real.exp (29 * L₀) := by rw [← Real.exp_nat_mul]; norm_num
      rw [show (2 : ℝ) ^ (-(29 : ℤ)) = ((2 : ℝ) ^ 29)⁻¹ by norm_num, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    calc Real.exp (-(50 * L₀))
        = Real.exp (-(29 * L₀)) * Real.exp (-(20 * L₀)) * Real.exp (-L₀) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(29 : ℤ)) * (d : ℝ)⁻¹ * α := by
            apply mul_le_mul (mul_le_mul h229 hinv_d (Real.exp_pos _).le (by positivity))
              hα_exp (Real.exp_pos _).le (by positivity)
      _ ≤ δ₁ := hδ₁_lb
  let η₂ : ℝ := (2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α
  have hη₂_pos : 0 < η₂ := by dsimp [η₂]; positivity
  have hη₂_le1 : η₂ ≤ 1 := by
    have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd_ge1)
    have h2 : (2 : ℝ) ^ (-(18 : ℤ)) ≤ 1 := by norm_num
    exact mul_le_one_of_le_one (mul_le_one_of_le_one h2 (by positivity) hd1) hα_pos.le hα_le1
  obtain ⟨lam₂, hlam₂_lo, hlam₂_hi, hreg₂⟩ := prove_claim_11 p hp_prime Γ (fun γ => (η₂ * δ₁) * ρ γ)
    (fun γ hγ => ⟨mul_nonneg (mul_nonneg hη₂_pos.le hδ₁_pos.le)
        (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le,
      (mul_le_of_le_one_left (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le
        (mul_le_one_of_le_one hη₂_le1 hδ₁_pos.le hδ₁_le1)).trans (hρ_bnd γ hγ).2⟩)
  let δ₂ : ℝ := lam₂ * (η₂ * δ₁)
  have hδ₂_eq : (fun γ => lam₂ * (η₂ * δ₁ * ρ γ)) = (fun γ => δ₂ * ρ γ) := by
    funext γ; dsimp [δ₂]; ring
  rw [hδ₂_eq] at hreg₂
  have hδ₂_pos : 0 < δ₂ := mul_pos (by linarith) (mul_pos hη₂_pos hδ₁_pos)
  have hδ₂_le_δ₁ : δ₂ ≤ δ₁ := by
    have h1 : lam₂ * η₂ ≤ 1 := mul_le_one_of_le_one hlam₂_hi hη₂_pos.le hη₂_le1
    calc δ₂ = (lam₂ * η₂) * δ₁ := by dsimp [δ₂]; ring
      _ ≤ δ₁ := mul_le_of_le_one_left hδ₁_pos.le h1
  have h2δ₂_ub : 2 * δ₂ ≤ (2 : ℝ) ^ (-(17 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁ := by
    have h1 : δ₂ ≤ η₂ * δ₁ := mul_le_of_le_one_left (mul_pos hη₂_pos hδ₁_pos).le hlam₂_hi
    have h2 : 2 * (η₂ * δ₁) = (2 : ℝ) ^ (-(17 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁ := by
      dsimp [η₂]
      rw [show 2 * ((2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁) =
          (2 * (2 : ℝ) ^ (-(18 : ℤ))) * (d : ℝ)⁻¹ * α * δ₁ by ring,
          show 2 * (2 : ℝ) ^ (-(18 : ℤ)) = (2 : ℝ) ^ (-(17 : ℤ)) by norm_num]
    linarith only [h1, h2]
  have hδ₂_exp : Real.exp (-(90 * L₀)) ≤ δ₂ := by
    have h219 : Real.exp (-(19 * L₀)) ≤ (2 : ℝ) ^ (-(19 : ℤ)) := by
      have h1 : (2 : ℝ) ^ 19 ≤ Real.exp (19 * L₀) := by
        have h2e : (2 : ℝ) ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
        calc (2 : ℝ) ^ 19 ≤ (Real.exp L₀) ^ 19 := pow_le_pow_left₀ (by norm_num) h2e 19
          _ = Real.exp (19 * L₀) := by rw [← Real.exp_nat_mul]; norm_num
      rw [show (2 : ℝ) ^ (-(19 : ℤ)) = ((2 : ℝ) ^ 19)⁻¹ by norm_num, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have hδ₂_lb : (2 : ℝ) ^ (-(19 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁ ≤ δ₂ := by
      have h1 : (1 / 2 : ℝ) * (η₂ * δ₁) ≤ δ₂ :=
        mul_le_mul_of_nonneg_right hlam₂_lo (mul_pos hη₂_pos hδ₁_pos).le
      have h2 : (1 / 2 : ℝ) * (η₂ * δ₁) = (2 : ℝ) ^ (-(19 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁ := by
        dsimp [η₂]
        rw [show (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁) =
            ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(18 : ℤ))) * (d : ℝ)⁻¹ * α * δ₁ by ring,
            show (1 / 2 : ℝ) * (2 : ℝ) ^ (-(18 : ℤ)) = (2 : ℝ) ^ (-(19 : ℤ)) by norm_num]
      linarith only [h1, h2]
    calc Real.exp (-(90 * L₀))
        = Real.exp (-(19 * L₀)) * Real.exp (-(20 * L₀)) * Real.exp (-L₀) * Real.exp (-(50 * L₀)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(19 : ℤ)) * (d : ℝ)⁻¹ * α * δ₁ := by
            apply mul_le_mul
              (mul_le_mul (mul_le_mul h219 hinv_d (Real.exp_pos _).le (by positivity))
                hα_exp (Real.exp_pos _).le (by positivity))
              hδ₁_exp (Real.exp_pos _).le (by positivity)
      _ ≤ δ₂ := hδ₂_lb
  exact ⟨δ₁, δ₂, hδ₁_pos, hδ₁_le1, hδ₁_ub, hδ₁_exp, hreg₁,
    hδ₂_pos, hδ₂_le_δ₁, h2δ₂_ub, hδ₂_exp, hreg₂⟩

private lemma bloom_density_increment_step
    {p : ℕ} [NeZero p] (hp_prime : Nat.Prime p) (hp_odd : p ≠ 2)
    (A₀ : Finset (ZMod p))
    (hfree : ∀ a ∈ A₀, ∀ b ∈ A₀, ∀ c ∈ A₀, a + c = 2 * b → a = b ∧ b = c)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 2)
    (Γ : Finset (DualGroup (ZMod p))) (ρ : DualGroup (ZMod p) → ℝ)
    (hd_ge1 : 1 ≤ Γ.card)
    (hd_le : (Γ.card : ℝ) ≤ (2 : ℝ) ^ 49 * calL α₀ * α₀⁻¹)
    {ρ_min : ℝ} (hρmin_pos : 0 < ρ_min) (hρmin_le : ρ_min ≤ 1)
    (hρ_bnd : ∀ γ ∈ Γ, ρ_min ≤ ρ γ ∧ ρ γ ≤ 2)
    (hreg : IsRegularBohr Γ ρ)
    (A_cur : Finset (ZMod p)) (hA_sub : A_cur ⊆ bohrSetZModFin Γ ρ)
    (hA_trans : ∃ t : ZMod p, A_cur ⊆ A₀.image (· - t))
    (hα_ge : α₀ ≤ (A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ)) :
    let L₀ := calL α₀
    let α := (A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ)
    (p : ℝ) * Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (Γ.card : ℝ))) *
      (ρ_min / 8) ^ (2 * Γ.card) ≤ (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ)) ∨
    ∃ (Γ' : Finset (DualGroup (ZMod p))) (ρ' : DualGroup (ZMod p) → ℝ) (A_next : Finset (ZMod p)),
      1 ≤ Γ'.card ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + (2 : ℝ) ^ 27 * L₀ * α⁻¹ ∧
      (∀ γ ∈ Γ', ρ_min * Real.exp (-(500 * L₀ ^ 2)) ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
      IsRegularBohr Γ' ρ' ∧
      A_next ⊆ bohrSetZModFin Γ' ρ' ∧
      (∃ t' : ZMod p, A_next ⊆ A₀.image (· - t')) ∧
      (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α ≤
        (A_next.card : ℝ) / ((bohrSetZModFin Γ' ρ').card : ℝ) := by
  intro L₀ α
  have : Fact p.Prime := ⟨hp_prime⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have := hp_prime.two_le; omega
  have hd_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < ((bohrSetZModFin Γ ρ).card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ ρ (fun γ hγ => lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1))
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hB_pos]; exact_mod_cast Finset.card_le_card hA_sub
  have hL₀_bnd := calL_bounds hα₀_pos (by linarith)
  have hL₀_ge3 : 3 ≤ L₀ := by
    have hlog2 : (0 : ℝ) < Real.log (1 / α₀) :=
      Real.log_pos (by rw [lt_div_iff₀ hα₀_pos]; linarith)
    unfold L₀ calL
    have h1 : (1 : ℤ) ≤ ⌈Real.log (1 / α₀)⌉ := Int.one_le_ceil_iff.mpr hlog2
    have h1r : (1 : ℝ) ≤ (⌈Real.log (1 / α₀)⌉ : ℝ) := by exact_mod_cast h1
    linarith
  have hα₀_inv_le_exp : α₀⁻¹ ≤ Real.exp L₀ := by
    have h1 : Real.log (1 / α₀) ≤ L₀ := by linarith [hL₀_bnd.2.1]
    calc α₀⁻¹ = 1 / α₀ := (one_div α₀).symm
      _ = Real.exp (Real.log (1 / α₀)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp L₀ := Real.exp_le_exp.mpr h1
  have hd_le_exp : (Γ.card : ℝ) ≤ Real.exp (20 * L₀) := by
    have hL₀_exp : L₀ ≤ Real.exp L₀ := exp_ge_linear L₀
    have h249 : (2 : ℝ) ^ 49 ≤ Real.exp (18 * L₀) := by
      calc (2 : ℝ) ^ 49 ≤ Real.exp 54 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (2 : ℝ) ^ 49 ≤ (Real.exp 1) ^ 49 := pow_le_pow_left₀ (by norm_num) h2e 49
              _ = Real.exp 49 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp 54 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ Real.exp (18 * L₀) := Real.exp_le_exp.mpr (by linarith)
    calc (Γ.card : ℝ) ≤ (2 : ℝ) ^ 49 * L₀ * α₀⁻¹ := hd_le
      _ ≤ Real.exp (18 * L₀) * Real.exp L₀ * Real.exp L₀ := by
          apply mul_le_mul (mul_le_mul h249 hL₀_exp (by linarith) (Real.exp_pos _).le)
            hα₀_inv_le_exp (by positivity) (by positivity)
      _ = Real.exp (20 * L₀) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- Obtain fresh regular narrowing factors δ₁, δ₂
  obtain ⟨δ₁, δ₂, hδ₁_pos, hδ₁_le1, hδ₁_ub, hδ₁_exp, hreg₁,
      hδ₂_pos, hδ₂_le_δ₁, h2δ₂_ub, hδ₂_exp, hreg₂⟩ :=
    bloom_make_narrowings hp_prime hα₀_pos hα_ge hα_le1 hL₀_ge3 hα₀_inv_le_exp
      Γ ρ hd_ge1 hd_le_exp hρmin_pos hρ_bnd
  set B := bohrSetZModFin Γ ρ
  set B₁ := bohrSetZModFin Γ (fun γ => δ₁ * ρ γ)
  set B₂ := bohrSetZModFin Γ (fun γ => δ₂ * ρ γ)
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ _ (fun γ hγ => mul_pos hδ₁_pos (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)))
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ _ (fun γ hγ => mul_pos hδ₂_pos (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)))
  -- Case A: some translate of B₁ or B₂ already achieves density >= (1 + 2^-20) α
  by_cases hCaseA :
      (∃ x ∈ B, (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α ≤ (((A_cur.image (· - x)) ∩ B₁).card : ℝ) / (B₁.card : ℝ)) ∨
      (∃ x ∈ B, (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α ≤ (((A_cur.image (· - x)) ∩ B₂).card : ℝ) / (B₂.card : ℝ))
  · right
    rcases hCaseA with ⟨x, _, hx⟩ | ⟨x, _, hx⟩
    · refine ⟨Γ, fun γ => δ₁ * ρ γ, (A_cur.image (· - x)) ∩ B₁, hd_ge1,
        by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 27 * L₀ * α⁻¹ by positivity], ?_, hreg₁,
        Finset.inter_subset_right, ?_, hx⟩
      · intro γ hγ
        refine ⟨?_, (mul_le_of_le_one_left (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le hδ₁_le1).trans (hρ_bnd γ hγ).2⟩
        calc ρ_min * Real.exp (-(500 * L₀ ^ 2))
            ≤ ρ_min * Real.exp (-(50 * L₀)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hL₀_ge3])) hρmin_pos.le
          _ ≤ ρ γ * δ₁ := mul_le_mul (hρ_bnd γ hγ).1 hδ₁_exp (Real.exp_pos _).le
              (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le
          _ = δ₁ * ρ γ := mul_comm _ _
      · obtain ⟨t, ht⟩ := hA_trans
        refine ⟨t + x, fun z hz => ?_⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (ht ha)
        exact Finset.mem_image.mpr ⟨a₀, ha₀, by ring⟩
    · refine ⟨Γ, fun γ => δ₂ * ρ γ, (A_cur.image (· - x)) ∩ B₂, hd_ge1,
        by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 27 * L₀ * α⁻¹ by positivity], ?_, hreg₂,
        Finset.inter_subset_right, ?_, hx⟩
      · intro γ hγ
        refine ⟨?_, (mul_le_of_le_one_left (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le
            (hδ₂_le_δ₁.trans hδ₁_le1)).trans (hρ_bnd γ hγ).2⟩
        calc ρ_min * Real.exp (-(500 * L₀ ^ 2))
            ≤ ρ_min * Real.exp (-(90 * L₀)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hL₀_ge3])) hρmin_pos.le
          _ ≤ ρ γ * δ₂ := mul_le_mul (hρ_bnd γ hγ).1 hδ₂_exp (Real.exp_pos _).le
              (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le
          _ = δ₂ * ρ γ := mul_comm _ _
      · obtain ⟨t, ht⟩ := hA_trans
        refine ⟨t + x, fun z hz => ?_⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (ht ha)
        exact Finset.mem_image.mpr ⟨a₀, ha₀, by ring⟩
  -- Case B: no translate of B₁ or B₂ reaches (1 + 2^-20) α => find good simultaneous x ∈ B
  push Not at hCaseA
  obtain ⟨hno₁, hno₂⟩ := hCaseA
  have hδ₁_reg_ub : δ₁ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := by
    calc δ₁ ≤ (2 : ℝ) ^ (-(28 : ℤ)) * (Γ.card : ℝ)⁻¹ * α := hδ₁_ub
      _ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hd_pos.le))
            hα_le1 hα_pos.le (by positivity)
      _ = (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := mul_one _
  have havg₁ := avg_translate_ge Γ ρ (fun γ hγ => lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)
    hreg δ₁ hδ₁_pos hδ₁_reg_ub A_cur hA_sub
  have havg₂ := avg_translate_ge Γ ρ (fun γ hγ => lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1)
    hreg δ₂ hδ₂_pos (hδ₂_le_δ₁.trans hδ₁_reg_ub) A_cur hA_sub
  have h6d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 6 * (Γ.card : ℝ) := mul_nonneg (by norm_num) hd_pos.le
  have h6dδ₁ : (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ₁ ≤ (2 : ℝ) ^ (-(22 : ℤ)) * α := by
    have hmul := mul_le_mul_of_nonneg_left hδ₁_ub h6d_nn
    have hcalc : (2 : ℝ) ^ 6 * (Γ.card : ℝ) * ((2 : ℝ) ^ (-(28 : ℤ)) * (Γ.card : ℝ)⁻¹ * α) =
        (2 : ℝ) ^ (-(22 : ℤ)) * α := by
      rw [show (2 : ℝ) ^ 6 * (Γ.card : ℝ) * ((2 : ℝ) ^ (-(28 : ℤ)) * (Γ.card : ℝ)⁻¹ * α) =
          ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(28 : ℤ))) * ((Γ.card : ℝ) * (Γ.card : ℝ)⁻¹) * α by ring,
          mul_inv_cancel₀ hd_pos.ne', mul_one,
          show (2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(28 : ℤ)) = (2 : ℝ) ^ (-(22 : ℤ)) by norm_num]
    exact hmul.trans hcalc.le
  have h6dδ₂ : (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ₂ ≤ (2 : ℝ) ^ (-(22 : ℤ)) * α :=
    (mul_le_mul_of_nonneg_left hδ₂_le_δ₁ h6d_nn).trans h6dδ₁
  -- Find x ∈ B with μ₁(x) + μ₂(x) ≥ 2 (1 - 2^-22) α
  let μ₁ : ZMod p → ℝ := fun x => (((A_cur.image (· - x)) ∩ B₁).card : ℝ) / (B₁.card : ℝ)
  let μ₂ : ZMod p → ℝ := fun x => (((A_cur.image (· - x)) ∩ B₂).card : ℝ) / (B₂.card : ℝ)
  have hex_x : ∃ x ∈ B, 2 * (1 - (2 : ℝ) ^ (-(22 : ℤ))) * α ≤ μ₁ x + μ₂ x := by
    by_contra hall; push Not at hall
    have hlt : ∑ x ∈ B, (μ₁ x + μ₂ x) < ∑ _x ∈ B, (2 * (1 - (2 : ℝ) ^ (-(22 : ℤ))) * α) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.cast_pos.mp hB_pos)) hall
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
    have h1 : (1 - (2 : ℝ) ^ (-(22 : ℤ))) * α * (B.card : ℝ) ≤ ∑ x ∈ B, μ₁ x := by
      have h' : (1 - (2 : ℝ) ^ (-(22 : ℤ))) * α ≤ α - (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ₁ := by
        linarith only [h6dδ₁]
      exact (mul_le_mul_of_nonneg_right h' hB_pos.le).trans havg₁
    have h2 : (1 - (2 : ℝ) ^ (-(22 : ℤ))) * α * (B.card : ℝ) ≤ ∑ x ∈ B, μ₂ x := by
      have h' : (1 - (2 : ℝ) ^ (-(22 : ℤ))) * α ≤ α - (2 : ℝ) ^ 6 * (Γ.card : ℝ) * δ₂ := by
        linarith only [h6dδ₂]
      exact (mul_le_mul_of_nonneg_right h' hB_pos.le).trans havg₂
    linarith only [hlt, h1, h2]
  obtain ⟨x, hxB, hx_sum⟩ := hex_x
  have hμ₁_ge : (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α ≤ μ₁ x := by
    have h2 : μ₂ x < (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α := hno₂ x hxB
    have hc : (2 : ℝ) ^ (-(20 : ℤ)) + 2 * (2 : ℝ) ^ (-(22 : ℤ)) ≤ (2 : ℝ) ^ (-(19 : ℤ)) := by norm_num
    nlinarith only [hx_sum, h2, hα_pos, hc]
  have hμ₂_ge : (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α ≤ μ₂ x := by
    have h1 : μ₁ x < (1 + (2 : ℝ) ^ (-(20 : ℤ))) * α := hno₁ x hxB
    have hc : (2 : ℝ) ^ (-(20 : ℤ)) + 2 * (2 : ℝ) ^ (-(22 : ℤ)) ≤ (2 : ℝ) ^ (-(19 : ℤ)) := by norm_num
    nlinarith only [hx_sum, h1, hα_pos, hc]
  -- Define B' = 2 • B₂ and sets A₁ ⊆ B', A₂ ⊆ B₁, A₃ ⊆ B₁ for prove_claim_16
  set B' : Finset (ZMod p) := B₂.image ((2 : ZMod p) * ·)
  have h2δ₂_div_ub : (2 * δ₂) / δ₁ ≤ (2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α := by
    rw [div_le_iff₀ hδ₁_pos]; exact h2δ₂_ub
  have h2δ₂_le_δ₁ : 2 * δ₂ ≤ δ₁ := by
    have hd1 : (Γ.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd_ge1)
    have h3 : (Γ.card : ℝ)⁻¹ * α ≤ 1 := mul_le_one_of_le_one hd1 hα_pos.le hα_le1
    have hc : (2 : ℝ) ^ (-(17 : ℤ)) ≤ 1 := by norm_num
    have h4 : (2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α ≤ 1 := by
      calc (2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α
          = (2 : ℝ) ^ (-(17 : ℤ)) * ((Γ.card : ℝ)⁻¹ * α) := by ring
        _ ≤ 1 := mul_le_one_of_le_one hc (by positivity) h3
    exact h2δ₂_ub.trans (mul_le_of_le_one_left hδ₁_pos.le h4)
  have hB'_sub_B₁ : B' ⊆ B₁ := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    simp only [B₁, B₂, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro γ hγ
    calc ‖evalChar γ (2 * z) - 1‖ = ‖evalChar γ (z + z) - 1‖ := by rw [two_mul]
      _ ≤ 2 * ‖evalChar γ z - 1‖ := evalChar_sub_one_two_mul γ z
      _ < 2 * (δ₂ * ρ γ) := mul_lt_mul_of_pos_left (hz γ hγ) (by norm_num)
      _ = (2 * δ₂) * ρ γ := by ring
      _ ≤ δ₁ * ρ γ := mul_le_mul_of_nonneg_right h2δ₂_le_δ₁ (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le
  have hB'_card : B'.card = B₂.card :=
    Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ h2ne h)
  set A₁ : Finset (ZMod p) := ((A_cur.image (· - x)) ∩ B₂).image ((2 : ZMod p) * ·)
  set A₃ : Finset (ZMod p) := (A_cur.image (· - x)) ∩ B₁
  set A₂ : Finset (ZMod p) := A₃.image (- ·)
  have hA₁_sub : A₁ ⊆ B' := Finset.image_subset_image Finset.inter_subset_right
  have hA₃_sub : A₃ ⊆ B₁ := Finset.inter_subset_right
  have hA₂_sub : A₂ ⊆ B₁ := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact bohr_symmetric Γ _ z (hA₃_sub hz)
  have hA₁_card : A₁.card = ((A_cur.image (· - x)) ∩ B₂).card :=
    Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ h2ne h)
  have hA₂_card : A₂.card = A₃.card := Finset.card_image_of_injective _ neg_injective
  have hα₁_eq : (A₁.card : ℝ) / (B'.card : ℝ) = μ₂ x := by dsimp [μ₂]; rw [hA₁_card, hB'_card]
  have hα₂_eq : (A₂.card : ℝ) / (B₁.card : ℝ) = μ₁ x := by dsimp [μ₁, A₃]; rw [hA₂_card]
  have hα₃_eq : (A₃.card : ℝ) / (B₁.card : ℝ) = μ₁ x := rfl
  set α' : ℝ := (2 : ℝ)⁻¹ * min ((2 : ℝ) ^ (-(5 : ℤ)))
    (min ((A₁.card : ℝ) / (B'.card : ℝ)) (min ((A₂.card : ℝ) / (B₁.card : ℝ)) ((A₃.card : ℝ) / (B₁.card : ℝ))))
  have hα'_ge : (2 : ℝ) ^ (-(6 : ℤ)) * α ≤ α' := by
    have hc : (2 : ℝ) ^ (-(5 : ℤ)) ≤ 1 - (2 : ℝ) ^ (-(19 : ℤ)) := by norm_num
    have h1 : (2 : ℝ) ^ (-(5 : ℤ)) * α ≤ (2 : ℝ) ^ (-(5 : ℤ)) := mul_le_of_le_one_right (by positivity) hα_le1
    have h2 : (2 : ℝ) ^ (-(5 : ℤ)) * α ≤ (A₁.card : ℝ) / (B'.card : ℝ) := by
      rw [hα₁_eq]; exact (mul_le_mul_of_nonneg_right hc hα_pos.le).trans hμ₂_ge
    have h3 : (2 : ℝ) ^ (-(5 : ℤ)) * α ≤ (A₂.card : ℝ) / (B₁.card : ℝ) := by
      rw [hα₂_eq]; exact (mul_le_mul_of_nonneg_right hc hα_pos.le).trans hμ₁_ge
    have h4 : (2 : ℝ) ^ (-(5 : ℤ)) * α ≤ (A₃.card : ℝ) / (B₁.card : ℝ) := by
      rw [hα₃_eq]; exact (mul_le_mul_of_nonneg_right hc hα_pos.le).trans hμ₁_ge
    have hmin := le_min h1 (le_min h2 (le_min h3 h4))
    have hhalf : (2 : ℝ) ^ (-(6 : ℤ)) * α = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(5 : ℤ)) * α) := by norm_num; ring
    rw [hhalf]; exact mul_le_mul_of_nonneg_left hmin (by norm_num)
  have hα'_le : α' ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
    have h1 : min ((2 : ℝ) ^ (-(5 : ℤ)))
        (min ((A₁.card : ℝ) / (B'.card : ℝ)) (min ((A₂.card : ℝ) / (B₁.card : ℝ)) ((A₃.card : ℝ) / (B₁.card : ℝ)))) ≤
        (2 : ℝ) ^ (-(5 : ℤ)) := min_le_left _ _
    have hhalf : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(5 : ℤ)) = (2 : ℝ) ^ (-(6 : ℤ)) := by norm_num
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hhalf.le
  -- Verify sumset hypothesis for prove_claim_16: |(B' + B₁) \ B₁| ≤ 2^-2 * α' * |B₁|
  have hB'_in_ratio : B' ⊆ bohrSetZModFin Γ (fun γ => ((2 * δ₂) / δ₁) * (δ₁ * ρ γ)) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    simp only [B₂, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro γ hγ
    calc ‖evalChar γ (2 * z) - 1‖ = ‖evalChar γ (z + z) - 1‖ := by rw [two_mul]
      _ ≤ 2 * ‖evalChar γ z - 1‖ := evalChar_sub_one_two_mul γ z
      _ < 2 * (δ₂ * ρ γ) := mul_lt_mul_of_pos_left (hz γ hγ) (by norm_num)
      _ = ((2 * δ₂) / δ₁) * (δ₁ * ρ γ) := by field_simp [hδ₁_pos.ne']
  have hratio_ub : (2 * δ₂) / δ₁ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := by
    calc (2 * δ₂) / δ₁ ≤ (2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α := h2δ₂_div_ub
      _ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hd_pos.le))
            hα_le1 hα_pos.le (by positivity)
      _ = (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := mul_one _
  have hdiff_B'B₁ : ((sumset2 B' B₁ \ B₁).card : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α' * (B₁.card : ℝ) := by
    have hreg_b := bohr_regular_sumset_card Γ (fun γ => δ₁ * ρ γ)
      (fun γ hγ => mul_nonneg hδ₁_pos.le (lt_of_lt_of_le hρmin_pos (hρ_bnd γ hγ).1).le)
      hreg₁ ((2 * δ₂) / δ₁) (by positivity) hratio_ub B' hB'_in_ratio
    have hcoef : (2 : ℝ) ^ 6 * (Γ.card : ℝ) * ((2 * δ₂) / δ₁) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α' := by
      have h1 : (2 : ℝ) ^ 6 * (Γ.card : ℝ) * ((2 * δ₂) / δ₁) ≤ (2 : ℝ) ^ (-(11 : ℤ)) * α := by
        have hmul := mul_le_mul_of_nonneg_left h2δ₂_div_ub h6d_nn
        have hcalc : (2 : ℝ) ^ 6 * (Γ.card : ℝ) * ((2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α) =
            (2 : ℝ) ^ (-(11 : ℤ)) * α := by
          rw [show (2 : ℝ) ^ 6 * (Γ.card : ℝ) * ((2 : ℝ) ^ (-(17 : ℤ)) * (Γ.card : ℝ)⁻¹ * α) =
              ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(17 : ℤ))) * ((Γ.card : ℝ) * (Γ.card : ℝ)⁻¹) * α by ring,
              mul_inv_cancel₀ hd_pos.ne', mul_one,
              show (2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(17 : ℤ)) = (2 : ℝ) ^ (-(11 : ℤ)) by norm_num]
        exact hmul.trans hcalc.le
      have h2 : (2 : ℝ) ^ (-(11 : ℤ)) * α ≤ (2 : ℝ) ^ (-(2 : ℤ)) * ((2 : ℝ) ^ (-(6 : ℤ)) * α) := by
        have hc : (2 : ℝ) ^ (-(11 : ℤ)) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(6 : ℤ)) := by norm_num
        calc (2 : ℝ) ^ (-(11 : ℤ)) * α
            ≤ ((2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(6 : ℤ))) * α := mul_le_mul_of_nonneg_right hc hα_pos.le
          _ = (2 : ℝ) ^ (-(2 : ℤ)) * ((2 : ℝ) ^ (-(6 : ℤ)) * α) := by ring
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hα'_ge (by norm_num)))
    exact hreg_b.trans (mul_le_mul_of_nonneg_right hcoef hB₁_pos.le)
  -- Translation containment
  obtain ⟨t, ht⟩ := hA_trans
  have hA₃_tr : A₃ ⊆ A₀.image (· - (t + x)) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (ht ha)
    exact Finset.mem_image.mpr ⟨a₀, ha₀, by ring⟩
  -- Apply Audit.A3279.prove_claim_16!
  have h16 := prove_claim_16 (ZMod p) B₁ B' A₁ A₂ A₃ hB'_sub_B₁ hA₁_sub hA₂_sub hA₃_sub (by convert hdiff_B'B₁)
  rcases h16 with hmany | ⟨Λ, hΛ_card, hΛ_inc⟩
  · left
    have hA₁_tr : A₁ ⊆ (A₀.image (· - (t + x))).image ((2 : ZMod p) * ·) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (ht ha)
      exact Finset.mem_image.mpr ⟨a₀ - (t + x), Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩, by ring⟩
    have hA₂_tr : A₂ ⊆ (A₀.image (· - (t + x))).image (- ·) := Finset.image_subset_image hA₃_tr
    have hB'pos : (0 : ℝ) < (B'.card : ℝ) := by rw [hB'_card]; exact hB₂_pos
    have hhalf_c : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(19 : ℤ)) := by norm_num
    have hα₁_ge : α₀ / 2 ≤ (A₁.card : ℝ) / (B'.card : ℝ) := by
      rw [hα₁_eq]
      exact (show α₀ / 2 ≤ (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α by
        calc α₀ / 2 = (1 / 2 : ℝ) * α₀ := by ring
          _ ≤ (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α := mul_le_mul hhalf_c hα_ge hα₀_pos.le (by norm_num)).trans hμ₂_ge
    have hα₂_ge : α₀ / 2 ≤ (A₂.card : ℝ) / (B₁.card : ℝ) := by
      rw [hα₂_eq]
      exact (show α₀ / 2 ≤ (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α by
        calc α₀ / 2 = (1 / 2 : ℝ) * α₀ := by ring
          _ ≤ (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α := mul_le_mul hhalf_c hα_ge hα₀_pos.le (by norm_num)).trans hμ₁_ge
    have hα₃_ge : α₀ / 2 ≤ (A₃.card : ℝ) / (B₁.card : ℝ) := by
      rw [hα₃_eq]
      exact (show α₀ / 2 ≤ (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α by
        calc α₀ / 2 = (1 / 2 : ℝ) * α₀ := by ring
          _ ≤ (1 - (2 : ℝ) ^ (-(19 : ℤ))) * α := mul_le_mul hhalf_c hα_ge hα₀_pos.le (by norm_num)).trans hμ₁_ge
    exact bloom_step_case1 hp_prime hp_odd A₀ hfree hα₀_pos hL₀_ge3 Γ ρ hd_ge1
      hρmin_pos hρ_bnd hδ₁_pos hδ₁_le1 hδ₁_exp (t + x) B' A₁ A₂ A₃
      hA₁_sub hA₁_tr hA₂_tr hA₃_tr hB'pos hα₁_ge hα₂_ge hα₃_ge hmany
  · right
    refine bloom_step_case2 hp_prime h2ne A₀ hα₀_pos hL₀_bnd hL₀_ge3 hα₀_inv_le_exp
      Γ ρ hd_ge1 hd_le_exp hρmin_pos hρmin_le hρ_bnd hδ₁_pos hδ₂_pos hδ₂_le_δ₁ hδ₂_exp
      hreg₁ hreg₂ hα_ge hα_le1 hμ₁_ge hα'_ge hα'_le (t + x) A₃ hA₃_tr hα₃_eq
      Λ hΛ_card (fun B'' hsym hctrl h1 h2 => ?_)
    obtain ⟨y, hy⟩ := hΛ_inc B'' hsym hctrl (by convert h1) (by convert h2)
    refine ⟨y, ?_⟩
    rcases hy with h | h
    · left; convert h
    · right; convert h

-- ============================================================
-- Part 4: Density Increment Iteration & Proof of Audit.A3279.claim_23
-- ============================================================

private lemma bloom_iteration_bound
    {p : ℕ} [NeZero p] (hp_prime : Nat.Prime p) (hp_odd : p ≠ 2)
    (A₀ : Finset (ZMod p))
    (hfree : ∀ a ∈ A₀, ∀ b ∈ A₀, ∀ c ∈ A₀, a + c = 2 * b → a = b ∧ b = c)
    (hA₀_ne : A₀.Nonempty) (hA₀_half : (A₀.card : ℝ) / (p : ℝ) ≤ 1 / 2) :
    let α₀ := (A₀.card : ℝ) / (p : ℝ)
    let L₀ := calL α₀
    (p : ℝ) ≤ Real.exp (((2 : ℝ) ^ 28) ^ 3 * L₀ ^ 4 * α₀⁻¹) := by
  intro α₀ L₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hα₀_pos : 0 < α₀ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₀_ne)) hp_pos
  have hL₀_bnd := calL_bounds hα₀_pos (by linarith)
  have hL₀_ge3 : 3 ≤ L₀ := by
    have hlog2 : (0 : ℝ) < Real.log (1 / α₀) :=
      Real.log_pos (by rw [lt_div_iff₀ hα₀_pos]; linarith)
    unfold L₀ calL
    have h1 : (1 : ℤ) ≤ ⌈Real.log (1 / α₀)⌉ := Int.one_le_ceil_iff.mpr hlog2
    have h1r : (1 : ℝ) ≤ (⌈Real.log (1 / α₀)⌉ : ℝ) := by exact_mod_cast h1
    linarith
  by_contra hbig
  push Not at hbig
  -- Induction invariant: for every k, there exists a regular Bohr set with density >= (1+2^-20)^k α₀
  let Kmax : ℕ := Nat.ceil ((2 : ℝ) ^ 21 * L₀)
  have hKmax_le : (Kmax : ℝ) ≤ (2 : ℝ) ^ 21 * L₀ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  let Inv : ℕ → Prop := fun k =>
    ∃ (Γ : Finset (DualGroup (ZMod p))) (ρ : DualGroup (ZMod p) → ℝ) (A_cur : Finset (ZMod p)),
      1 ≤ Γ.card ∧
      (Γ.card : ℝ) + (2 : ℝ) ^ 48 * L₀ * α₀⁻¹ * (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ (-(k : ℤ)) ≤
        (2 : ℝ) ^ 49 * L₀ * α₀⁻¹ ∧
      (∀ γ ∈ Γ, Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) ≤ ρ γ ∧ ρ γ ≤ 2) ∧
      IsRegularBohr Γ ρ ∧
      A_cur ⊆ bohrSetZModFin Γ ρ ∧
      (∃ t : ZMod p, A_cur ⊆ A₀.image (· - t)) ∧
      (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ k * α₀ ≤
        (A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ)
  have hbase : Inv 0 := by
    refine ⟨{0}, fun _ => 1, A₀, by simp, ?_, ?_, ?_, ?_, ⟨0, by simp⟩, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      rw [show (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ (-((0 : ℕ) : ℤ)) = 1 by simp, mul_one]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 48 * L₀ * α₀⁻¹ := by
        have h248 : (1 : ℝ) ≤ (2 : ℝ) ^ 48 := one_le_pow₀ (by norm_num)
        have hinv : (2 : ℝ) ≤ α₀⁻¹ := by rw [le_inv_comm₀ (by norm_num) hα₀_pos]; linarith
        have hmul1 : (1 : ℝ) * 3 ≤ (2 : ℝ) ^ 48 * L₀ := mul_le_mul h248 hL₀_ge3 (by norm_num) (by positivity)
        have hmul2 := mul_le_mul hmul1 hinv (by norm_num) (by positivity)
        linarith only [hmul2]
      linarith
    · intro γ _; exact ⟨by norm_num, by norm_num⟩
    · intro κ hκ
      have hpos : 0 < (1 + κ) * 1 := by
        simp only [Finset.card_singleton, Nat.cast_one, inv_one, mul_one] at hκ
        norm_num at hκ
        linarith only [(abs_le.mp hκ).1]
      have hB1 : bohrSetZModFin ({0} : Finset (DualGroup (ZMod p))) (fun _ => (1 + κ) * 1) = Finset.univ := by
        ext x
        simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
          forall_eq, evalChar_zero_dual, sub_self, norm_zero, iff_true]
        exact hpos
      have hB0 : bohrSetZModFin ({0} : Finset (DualGroup (ZMod p))) (fun _ => 1) = Finset.univ := by
        ext x
        simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
          forall_eq, evalChar_zero_dual, sub_self, norm_zero, iff_true]
        norm_num
      rw [hB1, hB0, sub_self, abs_zero]
      positivity
    · intro x _; simp [bohrSetZModFin, evalChar_zero_dual]
    · have hB0 : bohrSetZModFin ({0} : Finset (DualGroup (ZMod p))) (fun _ => 1) = Finset.univ := by
        ext x
        simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
          forall_eq, evalChar_zero_dual, sub_self, norm_zero, iff_true]
        norm_num
      rw [hB0, Finset.card_univ, ZMod.card, pow_zero, one_mul]
  have hstep : ∀ k ≤ Kmax, Inv k → Inv (k + 1) := by
    intro k hk ⟨Γ, ρ, A_cur, hd1, hpot, hρ_bnd, hreg, hAsub, hAtrans, hαk⟩
    have hd_le : (Γ.card : ℝ) ≤ (2 : ℝ) ^ 49 * L₀ * α₀⁻¹ := by
      have : 0 ≤ (2 : ℝ) ^ 48 * L₀ * α₀⁻¹ * (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ (-(k : ℤ)) := by positivity
      linarith
    have hα_ge_α₀ : α₀ ≤ (A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ k := one_le_pow₀ (by norm_num)
      calc α₀ = 1 * α₀ := (one_mul α₀).symm
        _ ≤ (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ k * α₀ := mul_le_mul_of_nonneg_right h1 hα₀_pos.le
        _ ≤ _ := hαk
    have hρmin_le : Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg L₀])
    have hres := bloom_density_increment_step hp_prime hp_odd A₀ hfree hα₀_pos hA₀_half
      Γ ρ hd1 hd_le (Real.exp_pos _) hρmin_le hρ_bnd hreg A_cur hAsub hAtrans hα_ge_α₀
    rcases hres with hterm | ⟨Γ', ρ', A_next, hd1', hd_ub', hρ'_bnd, hreg', hA'sub, hA'trans, hα'⟩
    · -- Contradiction with hbig: p > exp(2^82 * L₀^4 * α₀⁻¹)!
      exfalso
      have hk_r : (k : ℝ) ≤ (2 : ℝ) ^ 21 * L₀ + 1 :=
        le_trans (by exact_mod_cast hk) hKmax_le
      have hρ_div8 : Real.exp (-(2 : ℝ) ^ 31 * L₀ ^ 3) ≤
          Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) / 8 := by
        have h8 : (8 : ℝ) ≤ Real.exp L₀ := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 5
          norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          exact (by linarith : (8 : ℝ) ≤ Real.exp 3).trans (Real.exp_le_exp.mpr hL₀_ge3)
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
        calc Real.exp (-(2 : ℝ) ^ 31 * L₀ ^ 3) * 8
            ≤ Real.exp (-(2 : ℝ) ^ 31 * L₀ ^ 3) * Real.exp L₀ :=
              mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
          _ = Real.exp (-(2 : ℝ) ^ 31 * L₀ ^ 3 + L₀) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) := by
              apply Real.exp_le_exp.mpr
              have h1 : 500 * (k : ℝ) * L₀ ^ 2 ≤ 500 * ((2 : ℝ) ^ 21 * L₀ + 1) * L₀ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_r (by norm_num)) (sq_nonneg L₀)
              nlinarith only [h1, hL₀_ge3]
      have hpow_ge : Real.exp (-(2 : ℝ) ^ 32 * L₀ ^ 3 * (Γ.card : ℝ)) ≤
          (Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) / 8) ^ (2 * Γ.card) := by
        calc Real.exp (-(2 : ℝ) ^ 32 * L₀ ^ 3 * (Γ.card : ℝ))
            = (Real.exp (-(2 : ℝ) ^ 31 * L₀ ^ 3)) ^ (2 * Γ.card) := by
              rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
          _ ≤ (Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) / 8) ^ (2 * Γ.card) :=
              pow_le_pow_left₀ (Real.exp_pos _).le hρ_div8 (2 * Γ.card)
      have hlhs_ge : (p : ℝ) * Real.exp (-((2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹)) ≤
          (p : ℝ) * Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (Γ.card : ℝ))) *
            (Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) / 8) ^ (2 * Γ.card) := by
        rw [mul_assoc (p : ℝ)]
        apply mul_le_mul_of_nonneg_left _ hp_pos.le
        calc Real.exp (-((2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹))
            ≤ Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (Γ.card : ℝ)) + -(2 : ℝ) ^ 32 * L₀ ^ 3 * (Γ.card : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have h1 : ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * L₀ ^ 3 * (Γ.card : ℝ) ≤
                  ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * L₀ ^ 3 * ((2 : ℝ) ^ 49 * L₀ * α₀⁻¹) :=
                mul_le_mul_of_nonneg_left hd_le (by positivity)
              have h2 : ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * (2 : ℝ) ^ 49 ≤ (2 : ℝ) ^ 82 := by
                have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 32 := pow_le_pow_right₀ (by norm_num) (by norm_num)
                have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 49 := by positivity
                calc ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * (2 : ℝ) ^ 49
                    ≤ ((2 : ℝ) ^ 32 + (2 : ℝ) ^ 32) * (2 : ℝ) ^ 49 :=
                      mul_le_mul_of_nonneg_right (by linarith only [h10]) hnn
                  _ = (2 : ℝ) ^ 1 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 49 := by rw [pow_one]; ring
                  _ = (2 : ℝ) ^ 82 := by rw [← pow_add, ← pow_add]
              have h3 : ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * (2 : ℝ) ^ 49 * (L₀ ^ 4 * α₀⁻¹) ≤
                  (2 : ℝ) ^ 82 * (L₀ ^ 4 * α₀⁻¹) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
              have h4 : ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * L₀ ^ 3 * ((2 : ℝ) ^ 49 * L₀ * α₀⁻¹) =
                  ((2 : ℝ) ^ 10 + (2 : ℝ) ^ 32) * (2 : ℝ) ^ 49 * (L₀ ^ 4 * α₀⁻¹) := by ring
              have h5 : (2 : ℝ) ^ 82 * (L₀ ^ 4 * α₀⁻¹) = (2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹ := by ring
              linarith only [h1, h3, h4, h5]
          _ = Real.exp (-((2 : ℝ) ^ 10 * L₀ ^ 3 * (Γ.card : ℝ))) *
                Real.exp (-(2 : ℝ) ^ 32 * L₀ ^ 3 * (Γ.card : ℝ)) := Real.exp_add _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos _).le
      have hrhs_le : (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ)) ≤ Real.exp ((2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹) := by
        have hα₀_inv : α₀⁻¹ ≤ Real.exp L₀ := by
          calc α₀⁻¹ = 1 / α₀ := (one_div α₀).symm
            _ = Real.exp (Real.log (1 / α₀)) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp L₀ := Real.exp_le_exp.mpr (by linarith [hL₀_bnd.2.1])
        have h3 : α₀ ^ (-(3 : ℤ)) ≤ Real.exp (3 * L₀) := by
          have heq : α₀ ^ (-(3 : ℤ)) = (α₀⁻¹) ^ 3 := by rw [zpow_neg, inv_pow]; rfl
          rw [heq]
          calc (α₀⁻¹) ^ 3 ≤ (Real.exp L₀) ^ 3 := pow_le_pow_left₀ (by positivity) hα₀_inv 3
            _ = Real.exp (3 * L₀) := by rw [← Real.exp_nat_mul]; norm_num
        have h25 : (2 : ℝ) ^ 5 ≤ Real.exp (5 * L₀) := by
          have h2e : (2 : ℝ) ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
          calc (2 : ℝ) ^ 5 ≤ (Real.exp L₀) ^ 5 := pow_le_pow_left₀ (by norm_num) h2e 5
            _ = Real.exp (5 * L₀) := by rw [← Real.exp_nat_mul]; norm_num
        calc (2 : ℝ) ^ 5 * α₀ ^ (-(3 : ℤ))
            ≤ Real.exp (5 * L₀) * Real.exp (3 * L₀) :=
              mul_le_mul h25 h3 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (8 * L₀) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹) := by
              apply Real.exp_le_exp.mpr
              have hinv2 : (2 : ℝ) ≤ α₀⁻¹ := by rw [le_inv_comm₀ (by norm_num) hα₀_pos]; linarith
              have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ 82 := by
                calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
                  _ ≤ (2 : ℝ) ^ 82 := pow_le_pow_right₀ (by norm_num) (by norm_num)
              have hL2 : L₀ ≤ L₀ ^ 2 := by nlinarith only [hL₀_ge3]
              have hL4 : L₀ ≤ L₀ ^ 4 := by
                have h4 : L₀ ^ 2 ≤ L₀ ^ 4 := by
                  have hsq : L₀ ^ 4 = (L₀ ^ 2) ^ 2 := by ring
                  rw [hsq]; nlinarith only [hL2, hL₀_ge3]
                linarith only [hL2, h4]
              have hstep1 : 8 * L₀ ≤ (2 : ℝ) ^ 82 * L₀ ^ 4 :=
                mul_le_mul h8 hL4 (by linarith) (by positivity)
              have hstep2 : (2 : ℝ) ^ 82 * L₀ ^ 4 ≤ (2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹ :=
                le_mul_of_one_le_right (by positivity) (by linarith only [hinv2])
              linarith only [hstep1, hstep2]
      have hcomb := hlhs_ge.trans (hterm.trans hrhs_le)
      have hp_le : (p : ℝ) ≤ Real.exp (((2 : ℝ) ^ 28) ^ 3 * L₀ ^ 4 * α₀⁻¹) := by
        have h1 := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos ((2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹)).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at h1
        have h284 : (2 : ℝ) ^ 82 + (2 : ℝ) ^ 82 ≤ ((2 : ℝ) ^ 28) ^ 3 := by
          rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ 82 = (2 : ℝ) ^ 83 by rw [← pow_succ'], ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        have hexp_le : (2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹ + (2 : ℝ) ^ 82 * L₀ ^ 4 * α₀⁻¹ ≤
            ((2 : ℝ) ^ 28) ^ 3 * L₀ ^ 4 * α₀⁻¹ := by
          have hmul := mul_le_mul_of_nonneg_right h284 (show (0 : ℝ) ≤ L₀ ^ 4 * α₀⁻¹ by positivity)
          linarith only [hmul]
        exact h1.trans (Real.exp_le_exp.mpr hexp_le)
      linarith only [hp_le, hbig]
    · -- Advance invariant from k to k + 1
      refine ⟨Γ', ρ', A_next, hd1', ?_, ?_, hreg', hA'sub, hA'trans, ?_⟩
      · -- Potential invariant
        let β := (1 + (2 : ℝ) ^ (-(20 : ℤ)))
        have hβ_pos : 0 < β := by dsimp [β]; norm_num
        have hα_inv_le : ((A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ))⁻¹ ≤
            α₀⁻¹ * β ^ (-(k : ℤ)) := by
          have h1 : β ^ k * α₀ ≤ (A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ) := hαk
          have hpos : 0 < β ^ k * α₀ := by positivity
          have h2 := inv_anti₀ hpos h1
          rw [mul_inv, mul_comm] at h2
          simpa [zpow_neg] using h2
        have hadd : (2 : ℝ) ^ 27 * L₀ * ((A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ))⁻¹ ≤
            (2 : ℝ) ^ 48 * L₀ * α₀⁻¹ * (β ^ (-(k : ℤ)) - β ^ (-((k + 1 : ℕ) : ℤ))) := by
          have hdiff : β ^ (-(k : ℤ)) - β ^ (-((k + 1 : ℕ) : ℤ)) =
              β ^ (-(k : ℤ)) * (1 - β⁻¹) := by
            have h1 : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) := by push_cast; ring
            rw [h1, zpow_add₀ hβ_pos.ne', zpow_neg_one]; ring
          have h1m : (2 : ℝ) ^ (-(21 : ℤ)) ≤ 1 - β⁻¹ := by
            dsimp [β]; norm_num
          rw [hdiff]
          calc (2 : ℝ) ^ 27 * L₀ * ((A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ))⁻¹
              ≤ (2 : ℝ) ^ 27 * L₀ * (α₀⁻¹ * β ^ (-(k : ℤ))) :=
                mul_le_mul_of_nonneg_left hα_inv_le (by positivity)
            _ = (2 : ℝ) ^ 48 * L₀ * α₀⁻¹ * (β ^ (-(k : ℤ)) * (2 : ℝ) ^ (-(21 : ℤ))) := by
                norm_num; ring
            _ ≤ (2 : ℝ) ^ 48 * L₀ * α₀⁻¹ * (β ^ (-(k : ℤ)) * (1 - β⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1m (by positivity)) (by positivity)
        linarith only [hd_ub', hpot, hadd]
      · intro γ hγ
        have h1 := hρ'_bnd γ hγ
        refine ⟨?_, h1.2⟩
        have heq : Real.exp (-(500 * ((k + 1 : ℕ) : ℝ) * L₀ ^ 2)) =
            Real.exp (-(500 * (k : ℝ) * L₀ ^ 2)) * Real.exp (-(500 * L₀ ^ 2)) := by
          rw [← Real.exp_add]; push_cast; congr 1; ring
        rw [heq]; exact h1.1
      · calc (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ (k + 1) * α₀
            = (1 + (2 : ℝ) ^ (-(20 : ℤ))) * ((1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ k * α₀) := by
              rw [pow_succ']; ring
          _ ≤ (1 + (2 : ℝ) ^ (-(20 : ℤ))) * ((A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hαk (by norm_num)
          _ ≤ _ := hα'
  -- Reach k = Kmax and contradict density <= 1!
  have hall : ∀ k ≤ Kmax, Inv k := by
    intro k
    induction k with
    | zero => intro _; exact hbase
    | succ m ih => intro hm; exact hstep m (by omega) (ih (by omega))
  obtain ⟨Γ, ρ, A_cur, _, _, hρ_bnd, _, hAsub, _, hαK⟩ := hall Kmax le_rfl
  have hBpos : (0 : ℝ) < ((bohrSetZModFin Γ ρ).card : ℝ) :=
    Nat.cast_pos.mpr (bohr_card_pos Γ ρ (fun γ hγ => lt_of_lt_of_le (Real.exp_pos _) (hρ_bnd γ hγ).1))
  have hdens_le1 : (A_cur.card : ℝ) / ((bohrSetZModFin Γ ρ).card : ℝ) ≤ 1 := by
    rw [div_le_one hBpos]; exact_mod_cast Finset.card_le_card hAsub
  have hdens_gt1 : 1 < (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ Kmax * α₀ := by
    have hstep_exp : Real.exp ((2 : ℝ) ^ (-(21 : ℤ))) ≤ 1 + (2 : ℝ) ^ (-(20 : ℤ)) := by
      have hx : |(2 : ℝ) ^ (-(21 : ℤ))| ≤ 1 := by norm_num
      have h1 := Real.exp_bound hx (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        zero_add] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2 ⊢
      linarith
    have hpow_ge : Real.exp L₀ ≤ (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ Kmax := by
      have hK_ge : (2 : ℝ) ^ 21 * L₀ ≤ (Kmax : ℝ) := Nat.le_ceil _
      calc Real.exp L₀ ≤ Real.exp ((Kmax : ℝ) * (2 : ℝ) ^ (-(21 : ℤ))) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(21 : ℤ)) by positivity)
            have heq : (2 : ℝ) ^ 21 * L₀ * (2 : ℝ) ^ (-(21 : ℤ)) = L₀ := by
              rw [show (2 : ℝ) ^ 21 * L₀ * (2 : ℝ) ^ (-(21 : ℤ)) =
                ((2 : ℝ) ^ 21 * (2 : ℝ) ^ (-(21 : ℤ))) * L₀ by ring]
              norm_num
            linarith only [hmul, heq]
        _ = (Real.exp ((2 : ℝ) ^ (-(21 : ℤ)))) ^ Kmax := by rw [Real.exp_nat_mul]
        _ ≤ (1 + (2 : ℝ) ^ (-(20 : ℤ))) ^ Kmax :=
            pow_le_pow_left₀ (Real.exp_pos _).le hstep_exp Kmax
    have hgt : 1 / α₀ < Real.exp L₀ := by
      have h1 : Real.log (1 / α₀) < L₀ := by linarith [hL₀_bnd.2.1]
      calc 1 / α₀ = Real.exp (Real.log (1 / α₀)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp L₀ := Real.exp_lt_exp.mpr h1
    have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hgt hpow_ge) hα₀_pos
    rwa [div_mul_cancel₀ _ hα₀_pos.ne'] at hmul
  exact not_lt.mpr (hαK.trans hdens_le1) hdens_gt1

theorem solution : Audit.A3279.claim_23 := by
  refine ⟨4 * ((2 : ℝ) ^ 30) ^ 3, Nat.ceil (Real.exp (Real.exp 50)), by positivity, ?_, ?_⟩
  · have h1 : (3 : ℝ) ≤ Real.exp (Real.exp 50) := by
      have h50 : (50 : ℝ) ≤ Real.exp 50 := exp_ge_linear 50
      linarith [exp_ge_linear (Real.exp 50)]
    have : ((3 : ℕ) : ℝ) ≤ (Nat.ceil (Real.exp (Real.exp 50)) : ℝ) := by
      simpa using h1.trans (Nat.le_ceil _)
    exact_mod_cast this
  · intro N hN A hA_sub hA_free
    have hN_ge_exp : Real.exp (Real.exp 50) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_ge_exp
    have hlogN_ge : Real.exp 50 ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le hN_pos]; exact hN_ge_exp
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogN_ge
    have hllN_ge : (50 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      rw [Real.le_log_iff_exp_le hlogN_pos]; exact hlogN_ge
    have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    by_cases hA_empty : A = ∅
    · rw [hA_empty, Finset.card_empty, Nat.cast_zero]; positivity
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
    -- Bertrand prime p with 2N < p ≤ 4N
    have h2N_ne : 2 * N ≠ 0 := by
      have : (1 : ℝ) ≤ (N : ℝ) := le_trans (by linarith [exp_ge_linear (Real.exp 50), exp_ge_linear 50]) hN_ge_exp
      have : 1 ≤ N := by exact_mod_cast this
      omega
    obtain ⟨p, hp_prime, h2N_lt_p, hp_le_4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) h2N_ne
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hp_odd : p ≠ 2 := by
      have : 1 ≤ N := by omega
      omega
    -- Embed A into ZMod p
    let A₀ : Finset (ZMod p) := A.image (Nat.cast : ℕ → ZMod p)
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) A := by
      intro x hx y hy hEq
      have hx_lt : x < p := by have := (Finset.mem_Icc.mp (hA_sub hx)).2; omega
      have hy_lt : y < p := by have := (Finset.mem_Icc.mp (hA_sub hy)).2; omega
      have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp hEq
      rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hmod
      exact hmod
    have hA₀_card : A₀.card = A.card := Finset.card_image_of_injOn hinj
    have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by rw [hA₀_card]; exact Finset.card_pos.mpr hAne)
    have hA₀_free : ∀ a ∈ A₀, ∀ b ∈ A₀, ∀ c ∈ A₀, a + c = 2 * b → a = b ∧ b = c := by
      intro a ha b hb c hc hap
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have hxI := Finset.mem_Icc.mp (hA_sub hx)
      have hyI := Finset.mem_Icc.mp (hA_sub hy)
      have hzI := Finset.mem_Icc.mp (hA_sub hz)
      have hcast : ((x + z : ℕ) : ZMod p) = ((2 * y : ℕ) : ZMod p) := by
        simpa [Nat.cast_add, Nat.cast_mul] using hap
      have hmod := (ZMod.natCast_eq_natCast_iff' (x + z) (2 * y) p).mp hcast
      have hxz_lt : x + z < p := by omega
      have h2y_lt : 2 * y < p := by omega
      rw [Nat.mod_eq_of_lt hxz_lt, Nat.mod_eq_of_lt h2y_lt] at hmod
      obtain ⟨hxy, hyz⟩ := hA_free x hx y hy z hz hmod
      exact ⟨by rw [hxy], by rw [hyz]⟩
    have hA₀_half : (A₀.card : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      have hA_le_N : A.card ≤ N := (Finset.card_le_card hA_sub).trans (by simp)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      rw [div_le_iff₀ hp_pos, hA₀_card]
      have h1 : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hA_le_N
      have h2 : 2 * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2N_lt_p.le
      linarith
    have hiter := bloom_iteration_bound hp_prime hp_odd A₀ hA₀_free hA₀_ne hA₀_half
    -- Finish by contradiction if A.card > 4 * (2^30)^3 * ((log log N)^4 / log N) * N
    by_contra hgt
    push Not at hgt
    let α₀ : ℝ := (A₀.card : ℝ) / (p : ℝ)
    have hp_le_4N_r : (p : ℝ) ≤ 4 * (N : ℝ) := by
      have h4 : p ≤ 4 * N := by omega
      exact_mod_cast h4
    have hp_gt_N : (N : ℝ) < (p : ℝ) := by
      have : (2 * N : ℝ) < (p : ℝ) := by exact_mod_cast h2N_lt_p
      linarith
    set c0 : ℝ := ((2 : ℝ) ^ 30) ^ 3
    have hc0_pos : 0 < c0 := by positivity
    set c1 : ℝ := ((2 : ℝ) ^ 28) ^ 3
    have hc1_pos : 0 < c1 := by positivity
    have hα₀_gt : c0 * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) < α₀ := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      dsimp [α₀]
      rw [lt_div_iff₀ hp_pos, hA₀_card]
      calc c0 * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * (p : ℝ)
          ≤ c0 * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * (4 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hp_le_4N_r (by positivity)
        _ = 4 * c0 * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * (N : ℝ) := by ring
        _ < (A.card : ℝ) := hgt
    have hα₀_pos : 0 < α₀ := lt_trans (by positivity) hα₀_gt
    have hinv_lt : 1 / α₀ < Real.log (N : ℝ) := by
      rw [div_lt_iff₀ hα₀_pos]
      have h1 : (1 : ℝ) < c0 * (Real.log (Real.log (N : ℝ))) ^ 4 := by
        have hc0_gt1 : (1 : ℝ) < c0 := by dsimp [c0]; norm_num
        have hll1 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 4 := one_le_pow₀ (by linarith)
        nlinarith only [hc0_gt1, hll1]
      calc (1 : ℝ) < c0 * (Real.log (Real.log (N : ℝ))) ^ 4 := h1
        _ = c0 * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
            field_simp [hlogN_pos.ne']
        _ < α₀ * Real.log (N : ℝ) := mul_lt_mul_of_pos_right hα₀_gt hlogN_pos
        _ = Real.log (N : ℝ) * α₀ := mul_comm _ _
    have hL₀_le : calL α₀ ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have hb := (calL_bounds hα₀_pos (hA₀_half.trans (by norm_num))).2.2
      have hlog_lt : Real.log (1 / α₀) < Real.log (Real.log (N : ℝ)) :=
        Real.log_lt_log (by positivity) hinv_lt
      linarith
    have hlogp_le : Real.log (N : ℝ) < c1 * (calL α₀) ^ 4 * α₀⁻¹ := by
      have h1 : (N : ℝ) < Real.exp (c1 * (calL α₀) ^ 4 * α₀⁻¹) := lt_of_lt_of_le hp_gt_N hiter
      rwa [Real.log_lt_iff_lt_exp hN_pos]
    have hbound : c1 * (calL α₀) ^ 4 * α₀⁻¹ < Real.log (N : ℝ) := by
      have hL4 : (calL α₀) ^ 4 ≤ 16 * (Real.log (Real.log (N : ℝ))) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by linarith [(calL_bounds hα₀_pos (hA₀_half.trans (by norm_num))).1]) hL₀_le 4
        have h2 : (2 * Real.log (Real.log (N : ℝ))) ^ 4 = 16 * (Real.log (Real.log (N : ℝ))) ^ 4 := by ring
        linarith
      have hinv_ub : α₀⁻¹ < Real.log (N : ℝ) / (c0 * (Real.log (Real.log (N : ℝ))) ^ 4) := by
        rw [inv_eq_one_div, div_lt_div_iff₀ hα₀_pos (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hα₀_gt hlogN_pos
        have heq : c0 * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * Real.log (N : ℝ) =
            c0 * (Real.log (Real.log (N : ℝ))) ^ 4 := by field_simp [hlogN_pos.ne']
        rw [heq] at hmul
        linarith
      have hratio : c1 * 16 / c0 < 1 := by
        have hc0_eq : c0 = 64 * c1 := by
          dsimp [c0, c1]
          have h30 : (2 : ℝ) ^ 30 = 4 * (2 : ℝ) ^ 28 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
          rw [h30]; ring
        rw [hc0_eq, div_lt_one (by positivity)]
        linarith only [hc1_pos]
      calc c1 * (calL α₀) ^ 4 * α₀⁻¹
          ≤ c1 * (16 * (Real.log (Real.log (N : ℝ))) ^ 4) * α₀⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 hc1_pos.le) (inv_nonneg.mpr hα₀_pos.le)
        _ < c1 * (16 * (Real.log (Real.log (N : ℝ))) ^ 4) *
              (Real.log (N : ℝ) / (c0 * (Real.log (Real.log (N : ℝ))) ^ 4)) :=
            mul_lt_mul_of_pos_left hinv_ub (by positivity)
        _ = (c1 * 16 / c0) * Real.log (N : ℝ) := by
            field_simp [hc0_pos.ne', pow_ne_zero 4 hllN_pos.ne']
        _ < 1 * Real.log (N : ℝ) := mul_lt_mul_of_pos_right hratio hlogN_pos
        _ = Real.log (N : ℝ) := one_mul _
    linarith only [hlogp_le, hbound]

end Sub.S6523
