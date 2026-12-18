import Audit.A3777

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6550

open Audit.A3777
open scoped BigOperators
open Classical

-- ============================================================
-- Part 1: Monomial Expansion & Coefficient Extraction
-- ============================================================

private noncomputable def mon4 {m n : ℕ} (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (Fin m ⊕ Fin n) →₀ ℕ :=
  Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inl i₂) 1 +
  Finsupp.single (Sum.inr j₁) 1 + Finsupp.single (Sum.inr j₂) 1

private lemma cellMon_mul_cellMon {m n : ℕ} (c₁ c₂ : Fin m × Fin n) :
    cellMon c₁ * cellMon c₂ = MvPolynomial.monomial (mon4 c₁.1 c₂.1 c₁.2 c₂.2) (1 : ℝ) := by
  unfold cellMon mon4
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
  congr 1
  abel

private lemma pair_indicator_eq {α : Type*} [DecidableEq α] {u₁ u₂ v₁ v₂ : α}
    (hall : ∀ x : α, (if u₁ = x then (1 : ℕ) else 0) + (if u₂ = x then 1 else 0) =
      (if v₁ = x then 1 else 0) + (if v₂ = x then 1 else 0)) :
    (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
  have h1 := hall u₁
  simp only [↓reduceIte] at h1
  have hor : v₁ = u₁ ∨ v₂ = u₁ := by
    by_contra h
    push Not at h
    simp [h.1, h.2] at h1
  rcases hor with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have h2 := hall u₂
    have h2' : (if u₂ = u₂ then (1 : ℕ) else 0) = (if v₂ = u₂ then 1 else 0) := by omega
    by_contra hne
    simp [Ne.symm hne] at h2'
  · right
    refine ⟨rfl, ?_⟩
    have h2 := hall u₂
    have h2' : (if u₂ = u₂ then (1 : ℕ) else 0) = (if v₁ = u₂ then 1 else 0) := by omega
    by_contra hne
    simp [Ne.symm hne] at h2'

private lemma mon4_eq_iff {m n : ℕ} (i₁ i₂ a₁ a₂ : Fin m) (j₁ j₂ b₁ b₂ : Fin n) :
    mon4 i₁ i₂ j₁ j₂ = mon4 a₁ a₂ b₁ b₂ ↔
      ((i₁ = a₁ ∧ i₂ = a₂) ∨ (i₁ = a₂ ∧ i₂ = a₁)) ∧
      ((j₁ = b₁ ∧ j₂ = b₂) ∨ (j₁ = b₂ ∧ j₂ = b₁)) := by
  constructor
  · intro h
    have hL : ∀ x : Fin m, (if i₁ = x then (1 : ℕ) else 0) + (if i₂ = x then 1 else 0) =
        (if a₁ = x then 1 else 0) + (if a₂ = x then 1 else 0) := by
      intro x
      have hx := congrArg (fun f : (Fin m ⊕ Fin n) →₀ ℕ => f (Sum.inl x)) h
      simp [mon4, Finsupp.single_apply] at hx
      exact hx
    have hR : ∀ y : Fin n, (if j₁ = y then (1 : ℕ) else 0) + (if j₂ = y then 1 else 0) =
        (if b₁ = y then 1 else 0) + (if b₂ = y then 1 else 0) := by
      intro y
      have hy := congrArg (fun f : (Fin m ⊕ Fin n) →₀ ℕ => f (Sum.inr y)) h
      simp [mon4, Finsupp.single_apply] at hy
      exact hy
    exact ⟨pair_indicator_eq hL, pair_indicator_eq hR⟩
  · rintro ⟨hi | hi, hj | hj⟩
    · rcases hi with ⟨rfl, rfl⟩; rcases hj with ⟨rfl, rfl⟩; rfl
    · rcases hi with ⟨rfl, rfl⟩; rcases hj with ⟨rfl, rfl⟩; unfold mon4; abel
    · rcases hi with ⟨rfl, rfl⟩; rcases hj with ⟨rfl, rfl⟩; unfold mon4; abel
    · rcases hi with ⟨rfl, rfl⟩; rcases hj with ⟨rfl, rfl⟩; unfold mon4; abel

private lemma bilin_sq_eq {m n : ℕ} (a : Fin m → Fin n → ℝ) :
    (bilin a) ^ 2 =
      ∑ c₁ : Fin m × Fin n, ∑ c₂ : Fin m × Fin n,
        MvPolynomial.monomial (mon4 c₁.1 c₂.1 c₁.2 c₂.2) (a c₁.1 c₁.2 * a c₂.1 c₂.2) := by
  have hbil : bilin a = ∑ c : Fin m × Fin n, MvPolynomial.C (a c.1 c.2) * cellMon c := by
    unfold bilin; rw [Fintype.sum_prod_type]
  rw [sq, hbil, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c₂ _
  calc (MvPolynomial.C (a c₁.1 c₁.2) * cellMon c₁) * (MvPolynomial.C (a c₂.1 c₂.2) * cellMon c₂)
      = MvPolynomial.C (a c₁.1 c₁.2 * a c₂.1 c₂.2) * (cellMon c₁ * cellMon c₂) := by
          rw [map_mul]; ring
    _ = MvPolynomial.monomial (mon4 c₁.1 c₂.1 c₁.2 c₂.2) (a c₁.1 c₁.2 * a c₂.1 c₂.2) := by
          rw [cellMon_mul_cellMon, MvPolynomial.C_mul_monomial, mul_one]

private lemma coeffHom_monomial {m n : ℕ} (d₁ d₂ : (Fin m ⊕ Fin n) →₀ ℕ) (a : ℝ) :
    MvPolynomial.coeffAddMonoidHom d₁ (MvPolynomial.monomial d₂ a) = if d₂ = d₁ then a else 0 :=
  MvPolynomial.coeff_monomial d₁ d₂ a

private lemma sum_bilin_sq_coeff {m n r : ℕ} (a : Fin r → Fin m → Fin n → ℝ)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂) (∑ p : Fin r, (bilin (a p)) ^ 2) =
      ∑ c₁ : Fin m × Fin n, ∑ c₂ : Fin m × Fin n,
        if mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i₁ i₂ j₁ j₂ then
          ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2
        else 0 := by
  rw [map_sum]
  have h1 : ∀ p : Fin r,
      MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂) ((bilin (a p)) ^ 2) =
      ∑ c₁ : Fin m × Fin n, ∑ c₂ : Fin m × Fin n,
        if mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i₁ i₂ j₁ j₂ then
          a p c₁.1 c₁.2 * a p c₂.1 c₂.2
        else 0 := by
    intro p
    rw [bilin_sq_eq, map_sum]
    apply Finset.sum_congr rfl; intro c₁ _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro c₂ _
    rw [coeffHom_monomial]
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c₂ _
  split_ifs <;> simp

private lemma sum_bilin_sq_coeff_diag {m n r : ℕ} (a : Fin r → Fin m → Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    MvPolynomial.coeffAddMonoidHom (mon4 i i j j) (∑ p : Fin r, (bilin (a p)) ^ 2) =
      ∑ p : Fin r, (a p i j) ^ 2 := by
  rw [sum_bilin_sq_coeff]
  have hcond : ∀ c₁ c₂ : Fin m × Fin n,
      (mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i i j j) ↔ (c₁ = (i, j) ∧ c₂ = (i, j)) := by
    intro c₁ c₂
    rw [mon4_eq_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
    · rintro ⟨rfl, rfl⟩; simp
  have hrew : ∀ c₁ c₂ : Fin m × Fin n,
      (if mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i i j j then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) =
      (if c₁ = (i, j) ∧ c₂ = (i, j) then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) :=
    fun c₁ c₂ => if_congr (hcond c₁ c₂) rfl rfl
  simp_rw [hrew]
  rw [Finset.sum_eq_single (i, j)]
  · rw [Finset.sum_eq_single (i, j)]
    · simp [sq]
    · intro c₂ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c₁ _ hne
    apply Finset.sum_eq_zero; intro c₂ _; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_bilin_sq_coeff_same_row {m n r : ℕ} (a : Fin r → Fin m → Fin n → ℝ)
    (i : Fin m) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    MvPolynomial.coeffAddMonoidHom (mon4 i i j₁ j₂) (∑ p : Fin r, (bilin (a p)) ^ 2) =
      2 * ∑ p : Fin r, a p i j₁ * a p i j₂ := by
  rw [sum_bilin_sq_coeff]
  have hcond : ∀ c₁ c₂ : Fin m × Fin n,
      (mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i i j₁ j₂) ↔
        ((c₁ = (i, j₁) ∧ c₂ = (i, j₂)) ∨ (c₁ = (i, j₂) ∧ c₂ = (i, j₁))) := by
    intro c₁ c₂
    rw [mon4_eq_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hrew : ∀ c₁ c₂ : Fin m × Fin n,
      (if mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i i j₁ j₂ then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) =
      (if (c₁ = (i, j₁) ∧ c₂ = (i, j₂)) ∨ (c₁ = (i, j₂) ∧ c₂ = (i, j₁)) then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) :=
    fun c₁ c₂ => if_congr (hcond c₁ c₂) rfl rfl
  simp_rw [hrew]
  have hpair : ({(i, j₁), (i, j₂)} : Finset (Fin m × Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (by intro h; exact hj (congrArg Prod.snd h))]
    have h1 : (∑ c₂ : Fin m × Fin n,
        if (i, j₁) = (i, j₁) ∧ c₂ = (i, j₂) ∨ (i, j₁) = (i, j₂) ∧ c₂ = (i, j₁) then
          ∑ p : Fin r, a p i j₁ * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i j₁ * a p i j₂ := by
      rw [Finset.sum_eq_single (i, j₂)]
      · simp
      · intro c₂ _ hne; simp [hne, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ c₂ : Fin m × Fin n,
        if (i, j₂) = (i, j₁) ∧ c₂ = (i, j₂) ∨ (i, j₂) = (i, j₂) ∧ c₂ = (i, j₁) then
          ∑ p : Fin r, a p i j₂ * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i j₁ * a p i j₂ := by
      rw [Finset.sum_eq_single (i, j₁)]
      · simp [mul_comm]
      · intro c₂ _ hne; simp [hne, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; ring
  · intro c₁ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply Finset.sum_eq_zero; intro c₂ _
    simp [hnot.1, hnot.2]

private lemma sum_bilin_sq_coeff_same_col {m n r : ℕ} (a : Fin r → Fin m → Fin n → ℝ)
    {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂) (j : Fin n) :
    MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j j) (∑ p : Fin r, (bilin (a p)) ^ 2) =
      2 * ∑ p : Fin r, a p i₁ j * a p i₂ j := by
  rw [sum_bilin_sq_coeff]
  have hcond : ∀ c₁ c₂ : Fin m × Fin n,
      (mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i₁ i₂ j j) ↔
        ((c₁ = (i₁, j) ∧ c₂ = (i₂, j)) ∨ (c₁ = (i₂, j) ∧ c₂ = (i₁, j))) := by
    intro c₁ c₂
    rw [mon4_eq_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hrew : ∀ c₁ c₂ : Fin m × Fin n,
      (if mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i₁ i₂ j j then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) =
      (if (c₁ = (i₁, j) ∧ c₂ = (i₂, j)) ∨ (c₁ = (i₂, j) ∧ c₂ = (i₁, j)) then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) :=
    fun c₁ c₂ => if_congr (hcond c₁ c₂) rfl rfl
  simp_rw [hrew]
  have hpair : ({(i₁, j), (i₂, j)} : Finset (Fin m × Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (by intro h; exact hi (congrArg Prod.fst h))]
    have h1 : (∑ c₂ : Fin m × Fin n,
        if (i₁, j) = (i₁, j) ∧ c₂ = (i₂, j) ∨ (i₁, j) = (i₂, j) ∧ c₂ = (i₁, j) then
          ∑ p : Fin r, a p i₁ j * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i₁ j * a p i₂ j := by
      rw [Finset.sum_eq_single (i₂, j)]
      · simp
      · intro c₂ _ hne; simp [hne, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ c₂ : Fin m × Fin n,
        if (i₂, j) = (i₁, j) ∧ c₂ = (i₂, j) ∨ (i₂, j) = (i₂, j) ∧ c₂ = (i₁, j) then
          ∑ p : Fin r, a p i₂ j * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i₁ j * a p i₂ j := by
      rw [Finset.sum_eq_single (i₁, j)]
      · simp [mul_comm]
      · intro c₂ _ hne; simp [hne, hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; ring
  · intro c₁ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply Finset.sum_eq_zero; intro c₂ _
    simp [hnot.1, hnot.2]

private lemma sum_bilin_sq_coeff_rect {m n r : ℕ} (a : Fin r → Fin m → Fin n → ℝ)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂) (∑ p : Fin r, (bilin (a p)) ^ 2) =
      2 * (∑ p : Fin r, a p i₁ j₁ * a p i₂ j₂) + 2 * (∑ p : Fin r, a p i₁ j₂ * a p i₂ j₁) := by
  rw [sum_bilin_sq_coeff]
  have hcond : ∀ c₁ c₂ : Fin m × Fin n,
      (mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i₁ i₂ j₁ j₂) ↔
        ((c₁ = (i₁, j₁) ∧ c₂ = (i₂, j₂)) ∨ (c₁ = (i₂, j₂) ∧ c₂ = (i₁, j₁)) ∨
         (c₁ = (i₁, j₂) ∧ c₂ = (i₂, j₁)) ∨ (c₁ = (i₂, j₁) ∧ c₂ = (i₁, j₂))) := by
    intro c₁ c₂
    rw [mon4_eq_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; right; left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; right; right; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
      · right; left; exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hrew : ∀ c₁ c₂ : Fin m × Fin n,
      (if mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 i₁ i₂ j₁ j₂ then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) =
      (if (c₁ = (i₁, j₁) ∧ c₂ = (i₂, j₂)) ∨ (c₁ = (i₂, j₂) ∧ c₂ = (i₁, j₁)) ∨
          (c₁ = (i₁, j₂) ∧ c₂ = (i₂, j₁)) ∨ (c₁ = (i₂, j₁) ∧ c₂ = (i₁, j₂))
        then ∑ p : Fin r, a p c₁.1 c₁.2 * a p c₂.1 c₂.2 else 0) :=
    fun c₁ c₂ => if_congr (hcond c₁ c₂) rfl rfl
  simp_rw [hrew]
  let S : Finset (Fin m × Fin n) := {(i₁, j₁), (i₂, j₂), (i₁, j₂), (i₂, j₁)}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hnd1 : (i₁, j₁) ∉ ({(i₂, j₂), (i₁, j₂), (i₂, j₁)} : Finset (Fin m × Fin n)) := by
      simp [hi, hj]
    have hnd2 : (i₂, j₂) ∉ ({(i₁, j₂), (i₂, j₁)} : Finset (Fin m × Fin n)) := by
      simp [hi.symm, hj.symm]
    have hnd3 : (i₁, j₂) ≠ (i₂, j₁) := by simp [hi]
    dsimp only [S]
    rw [Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_pair hnd3]
    have ht1 : (∑ c₂ : Fin m × Fin n,
        if (i₁, j₁) = (i₁, j₁) ∧ c₂ = (i₂, j₂) ∨ (i₁, j₁) = (i₂, j₂) ∧ c₂ = (i₁, j₁) ∨
           (i₁, j₁) = (i₁, j₂) ∧ c₂ = (i₂, j₁) ∨ (i₁, j₁) = (i₂, j₁) ∧ c₂ = (i₁, j₂) then
          ∑ p : Fin r, a p i₁ j₁ * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i₁ j₁ * a p i₂ j₂ := by
      rw [Finset.sum_eq_single (i₂, j₂)]
      · simp
      · intro c₂ _ hne; simp [hne, hi, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht2 : (∑ c₂ : Fin m × Fin n,
        if (i₂, j₂) = (i₁, j₁) ∧ c₂ = (i₂, j₂) ∨ (i₂, j₂) = (i₂, j₂) ∧ c₂ = (i₁, j₁) ∨
           (i₂, j₂) = (i₁, j₂) ∧ c₂ = (i₂, j₁) ∨ (i₂, j₂) = (i₂, j₁) ∧ c₂ = (i₁, j₂) then
          ∑ p : Fin r, a p i₂ j₂ * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i₁ j₁ * a p i₂ j₂ := by
      rw [Finset.sum_eq_single (i₁, j₁)]
      · simp [mul_comm]
      · intro c₂ _ hne; simp [hne, hi.symm, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht3 : (∑ c₂ : Fin m × Fin n,
        if (i₁, j₂) = (i₁, j₁) ∧ c₂ = (i₂, j₂) ∨ (i₁, j₂) = (i₂, j₂) ∧ c₂ = (i₁, j₁) ∨
           (i₁, j₂) = (i₁, j₂) ∧ c₂ = (i₂, j₁) ∨ (i₁, j₂) = (i₂, j₁) ∧ c₂ = (i₁, j₂) then
          ∑ p : Fin r, a p i₁ j₂ * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i₁ j₂ * a p i₂ j₁ := by
      rw [Finset.sum_eq_single (i₂, j₁)]
      · simp
      · intro c₂ _ hne; simp [hne, hi, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht4 : (∑ c₂ : Fin m × Fin n,
        if (i₂, j₁) = (i₁, j₁) ∧ c₂ = (i₂, j₂) ∨ (i₂, j₁) = (i₂, j₂) ∧ c₂ = (i₁, j₁) ∨
           (i₂, j₁) = (i₁, j₂) ∧ c₂ = (i₂, j₁) ∨ (i₂, j₁) = (i₂, j₁) ∧ c₂ = (i₁, j₂) then
          ∑ p : Fin r, a p i₂ j₁ * a p c₂.1 c₂.2 else 0) =
        ∑ p : Fin r, a p i₁ j₂ * a p i₂ j₁ := by
      rw [Finset.sum_eq_single (i₁, j₂)]
      · simp [mul_comm]
      · intro c₂ _ hne; simp [hne, hi.symm, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ht1, ht2, ht3, ht4]; ring
  · intro c₁ _ hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply Finset.sum_eq_zero; intro c₂ _
    simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

-- ============================================================
-- Part 2: BSR(m, n) Upper Bound (sosRank P ≤ m * n) via Spectral Theorem
-- ============================================================

private lemma sosRank_le_mul {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (hs : ∃ s, IsSumOfSquaresOfBilin P s) :
    sosRank P ≤ m * n := by
  obtain ⟨s, a, hP⟩ := hs
  let ι := Fin m × Fin n
  let M : Matrix ι ι ℝ := fun c₁ c₂ => ∑ p : Fin s, a p c₁.1 c₁.2 * a p c₂.1 c₂.2
  have hH : M.IsHermitian := by
    ext c₁ c₂
    rw [Matrix.conjTranspose_apply, star_trivial]
    dsimp only [M]
    apply Finset.sum_congr rfl; intro p _; ring
  have hPSD : M.PosSemidef := by
    refine ⟨hH, fun x => ?_⟩
    have hquad : (x.sum fun c₁ x₁ => x.sum fun c₂ x₂ => star x₁ * M c₁ c₂ * x₂) =
        ∑ p : Fin s, (x.sum fun c xc => xc * a p c.1 c.2) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, M, Finset.mul_sum, Finset.sum_mul, sq]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext c₁
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro c₁ _
      apply Finset.sum_congr rfl; intro c₂ _
      ring
    rw [hquad]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hH.eigenvalues
  have hev_nn : ∀ k : ι, 0 ≤ ev k := hPSD.eigenvalues_nonneg
  have hspec := hH.spectral_theorem
  have hM_eq : ∀ c₁ c₂ : ι, M c₁ c₂ = ∑ k : ι, (U c₁ k * Real.sqrt (ev k)) * (U c₂ k * Real.sqrt (ev k)) := by
    intro c₁ c₂
    have h1 := congrFun (congrFun hspec c₁) c₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, RCLike.ofReal_real_eq_id, Function.comp_apply,
      id_eq, Unitary.conjStarAlgAut_apply] at h1
    rw [h1]
    have hinner : ∀ x : ι, (∑ k : ι, U c₁ k * (if k = x then ev k else 0)) * U c₂ x =
        (U c₁ x * Real.sqrt (ev x)) * (U c₂ x * Real.sqrt (ev x)) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have hsq : Real.sqrt (ev x) * Real.sqrt (ev x) = ev x := Real.mul_self_sqrt (hev_nn x)
        calc U c₁ x * ev x * U c₂ x = U c₁ x * U c₂ x * (Real.sqrt (ev x) * Real.sqrt (ev x)) := by
              rw [hsq]; ring
          _ = (U c₁ x * Real.sqrt (ev x)) * (U c₂ x * Real.sqrt (ev x)) := by ring
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Finset.sum_congr rfl (fun x _ => hinner x)
  let e : Fin (m * n) ≃ ι := finProdFinEquiv.symm
  let b : Fin (m * n) → Fin m → Fin n → ℝ := fun idx i j => U (i, j) (e idx) * Real.sqrt (ev (e idx))
  have hsum_b : P = ∑ idx : Fin (m * n), (bilin (b idx)) ^ 2 := by
    rw [hP]
    have hexp : ∀ {r : ℕ} (f : Fin r → Fin m → Fin n → ℝ),
        ∑ p : Fin r, (bilin (f p)) ^ 2 =
        ∑ c₁ : ι, ∑ c₂ : ι, MvPolynomial.monomial (mon4 c₁.1 c₂.1 c₁.2 c₂.2)
          (∑ p : Fin r, f p c₁.1 c₁.2 * f p c₂.1 c₂.2) := by
      intro r f
      simp_rw [bilin_sq_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c₂ _
      rw [map_sum]
    rw [hexp a, hexp b]
    apply Finset.sum_congr rfl; intro c₁ _
    apply Finset.sum_congr rfl; intro c₂ _
    congr 1
    calc ∑ p : Fin s, a p c₁.1 c₁.2 * a p c₂.1 c₂.2
        = M c₁ c₂ := rfl
      _ = ∑ k : ι, (U c₁ k * Real.sqrt (ev k)) * (U c₂ k * Real.sqrt (ev k)) := hM_eq c₁ c₂
      _ = ∑ idx : Fin (m * n), b idx c₁.1 c₁.2 * b idx c₂.1 c₂.2 :=
          (Equiv.sum_comp e (fun k => (U c₁ k * Real.sqrt (ev k)) * (U c₂ k * Real.sqrt (ev k)))).symm
  exact Nat.sInf_le ⟨b, hsum_b⟩

private lemma bsr_bddAbove (m n : ℕ) :
    BddAbove { r : ℕ | ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      (∃ s, IsSumOfSquaresOfBilin P s) ∧ sosRank P = r } := by
  refine ⟨m * n, ?_⟩
  rintro r ⟨P, hs, rfl⟩
  exact sosRank_le_mul P hs

-- ============================================================
-- Part 3: Proof of Theorem 2.3 (sosRank (PG E₁ E₂) = |E₁| + |E₂|)
-- ============================================================

private lemma sym2_ne_of_not_isDiag {α : Type*} {a b : α} (h : ¬ s(a, b).IsDiag) : a ≠ b :=
  fun heq => h (by subst heq; exact rfl)

private lemma sym2_exists_mem {α : Type*} (e : Sym2 α) : ∃ x : α, x ∈ e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, by simp⟩

private lemma PG_isSOS {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (E₂ : Finset (Sym2 (Fin m × Fin n))) :
    IsSumOfSquaresOfBilin (PG E₁ E₂) (E₁.card + E₂.card) := by
  let e1 : Fin E₁.card ≃ E₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe E₁)).symm
  let e2 : Fin E₂.card ≃ E₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe E₂)).symm
  let edgeBilin : Sym2 (Fin m × Fin n) → (Fin m → Fin n → ℝ) :=
    Sym2.lift ⟨fun c d i j => (if (i, j) = c then 1 else 0) + (if (i, j) = d then 1 else 0),
      fun c d => by funext i j; ring⟩
  have hbil : ∀ (a : Fin m → Fin n → ℝ),
      bilin a = ∑ c : Fin m × Fin n, MvPolynomial.C (a c.1 c.2) * cellMon c := by
    intro a; unfold bilin; rw [Fintype.sum_prod_type]
  have hadd : ∀ (A B : Fin m → Fin n → ℝ),
      bilin (fun i j => A i j + B i j) = bilin A + bilin B := by
    intro A B; unfold bilin; simp only [map_add, add_mul, Finset.sum_add_distrib]
  have hcell_bilin : ∀ c : Fin m × Fin n,
      bilin (fun i j => if (i, j) = c then (1 : ℝ) else 0) = cellMon c := by
    intro c
    rw [hbil, Finset.sum_eq_single c]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hedge_bilin : ∀ e : Sym2 (Fin m × Fin n), (bilin (edgeBilin e)) ^ 2 = twoEdgeSq e := by
    intro e
    induction e using Sym2.ind with
    | _ c d =>
      have hb : bilin (edgeBilin s(c, d)) = cellMon c + cellMon d := by
        change bilin (fun i j => (if (i, j) = c then (1 : ℝ) else 0) + (if (i, j) = d then (1 : ℝ) else 0)) = _
        rw [hadd, hcell_bilin c, hcell_bilin d]
      rw [hb]; rfl
  refine ⟨fun p =>
    if h : p.val < E₁.card then
      fun i j => if (i, j) = (e1 ⟨p.val, h⟩).1 then 1 else 0
    else
      edgeBilin (e2 ⟨p.val - E₁.card, by omega⟩).1, ?_⟩
  rw [Fin.sum_univ_add]
  unfold PG
  congr 1
  · calc ∑ c ∈ E₁, cellMon c ^ 2
        = ∑ c : E₁, cellMon c.1 ^ 2 := (Finset.sum_coe_sort E₁ (fun c => cellMon c ^ 2)).symm
      _ = ∑ k : Fin E₁.card, cellMon (e1 k).1 ^ 2 := (Equiv.sum_comp e1 (fun c : E₁ => cellMon c.1 ^ 2)).symm
      _ = ∑ k : Fin E₁.card, (bilin (if h : (Fin.castAdd E₂.card k).val < E₁.card then
            fun i j => if (i, j) = (e1 ⟨(Fin.castAdd E₂.card k).val, h⟩).1 then 1 else 0
            else edgeBilin (e2 ⟨(Fin.castAdd E₂.card k).val - E₁.card, by omega⟩).1)) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          simp only [Fin.val_castAdd, k.isLt, ↓reduceDIte, Fin.eta, hcell_bilin]
  · calc ∑ e ∈ E₂, twoEdgeSq e
        = ∑ e : E₂, twoEdgeSq e.1 := (Finset.sum_coe_sort E₂ twoEdgeSq).symm
      _ = ∑ k : Fin E₂.card, twoEdgeSq (e2 k).1 := (Equiv.sum_comp e2 (fun e : E₂ => twoEdgeSq e.1)).symm
      _ = ∑ k : Fin E₂.card, (bilin (if h : (Fin.natAdd E₁.card k).val < E₁.card then
            fun i j => if (i, j) = (e1 ⟨(Fin.natAdd E₁.card k).val, h⟩).1 then 1 else 0
            else edgeBilin (e2 ⟨(Fin.natAdd E₁.card k).val - E₁.card, by omega⟩).1)) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          have hnot : ¬ (E₁.card + k.val < E₁.card) := by omega
          simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hedge_bilin]

private lemma PG_coeff_diag {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (E₂ : Finset (Sym2 (Fin m × Fin n))) (haug : isAugGraph E₁ E₂) (c : Fin m × Fin n) :
    MvPolynomial.coeffAddMonoidHom (mon4 c.1 c.1 c.2 c.2) (PG E₁ E₂) =
      if (c ∈ E₁ ∨ ∃ e ∈ E₂, c ∈ e) then 1 else 0 := by
  unfold PG
  rw [map_add, map_sum, map_sum]
  have h1 : (∑ d ∈ E₁, MvPolynomial.coeffAddMonoidHom (mon4 c.1 c.1 c.2 c.2) (cellMon d ^ 2)) =
      if c ∈ E₁ then 1 else 0 := by
    have hterm : ∀ d : Fin m × Fin n,
        MvPolynomial.coeffAddMonoidHom (mon4 c.1 c.1 c.2 c.2) (cellMon d ^ 2) = if d = c then 1 else 0 := by
      intro d
      rw [sq, cellMon_mul_cellMon, coeffHom_monomial]
      have heq : mon4 d.1 d.1 d.2 d.2 = mon4 c.1 c.1 c.2 c.2 ↔ d = c := by
        rw [mon4_eq_iff]; constructor
        · rintro ⟨h1 | h1, h2 | h2⟩ <;> exact Prod.ext h1.1 h2.1
        · rintro rfl; simp
      simp only [heq]
    simp only [hterm, Finset.sum_ite_eq']
  have h2 : (∑ e ∈ E₂, MvPolynomial.coeffAddMonoidHom (mon4 c.1 c.1 c.2 c.2) (twoEdgeSq e)) =
      if ∃ e ∈ E₂, c ∈ e then 1 else 0 := by
    have hterm : ∀ e ∈ E₂,
        MvPolynomial.coeffAddMonoidHom (mon4 c.1 c.1 c.2 c.2) (twoEdgeSq e) = if c ∈ e then 1 else 0 := by
      intro e he
      have hnd := haug.2.1 e he
      induction e using Sym2.ind with
      | _ c₁ c₂ =>
        have hne : c₁ ≠ c₂ := sym2_ne_of_not_isDiag hnd
        have hexp : twoEdgeSq s(c₁, c₂) =
            MvPolynomial.monomial (mon4 c₁.1 c₁.1 c₁.2 c₁.2) 1 +
            MvPolynomial.monomial (mon4 c₂.1 c₂.1 c₂.2 c₂.2) 1 +
            MvPolynomial.monomial (mon4 c₁.1 c₂.1 c₁.2 c₂.2) 2 := by
          change (cellMon c₁ + cellMon c₂) ^ 2 = _
          have hsq : (cellMon c₁ + cellMon c₂) ^ 2 =
              cellMon c₁ * cellMon c₁ + cellMon c₂ * cellMon c₂ + 2 * (cellMon c₁ * cellMon c₂) := by ring
          rw [hsq, cellMon_mul_cellMon, cellMon_mul_cellMon, cellMon_mul_cellMon,
            show (2 : MvPolynomial (Fin m ⊕ Fin n) ℝ) = MvPolynomial.C 2 by rw [map_ofNat],
            MvPolynomial.C_mul_monomial, mul_one]
        rw [hexp, map_add, map_add, coeffHom_monomial, coeffHom_monomial,
          coeffHom_monomial]
        have heq1 : mon4 c₁.1 c₁.1 c₁.2 c₁.2 = mon4 c.1 c.1 c.2 c.2 ↔ c₁ = c := by
          rw [mon4_eq_iff]; constructor
          · rintro ⟨h1 | h1, h2 | h2⟩ <;> exact Prod.ext h1.1 h2.1
          · rintro rfl; simp
        have heq2 : mon4 c₂.1 c₂.1 c₂.2 c₂.2 = mon4 c.1 c.1 c.2 c.2 ↔ c₂ = c := by
          rw [mon4_eq_iff]; constructor
          · rintro ⟨h1 | h1, h2 | h2⟩ <;> exact Prod.ext h1.1 h2.1
          · rintro rfl; simp
        have heq3 : ¬ (mon4 c₁.1 c₂.1 c₁.2 c₂.2 = mon4 c.1 c.1 c.2 c.2) := by
          rw [mon4_eq_iff]; rintro ⟨h1 | h1, h2 | h2⟩ <;>
            exact hne (Prod.ext (h1.1.trans h1.2.symm) (h2.1.trans h2.2.symm))
        simp only [heq1, heq2, heq3, ↓reduceIte, add_zero, Sym2.mem_iff]
        by_cases hc1 : c₁ = c
        · subst hc1; simp [hne.symm]
        · by_cases hc2 : c₂ = c
          · subst hc2; simp [hc1]
          · simp [hc1, hc2, Ne.symm hc1, Ne.symm hc2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hex : ∃ e ∈ E₂, c ∈ e
    · obtain ⟨e₀, he₀, hce₀⟩ := hex
      rw [if_pos ⟨e₀, he₀, hce₀⟩, Finset.sum_eq_single e₀]
      · simp [hce₀]
      · intro e he hne
        have hnot : c ∉ e := haug.2.2.2 e₀ he₀ e he hne.symm c hce₀
        simp [hnot]
      · intro h; exact absurd he₀ h
    · rw [if_neg hex]
      apply Finset.sum_eq_zero; intro e he
      have hnot : c ∉ e := fun hc => hex ⟨e, he, hc⟩
      simp [hnot]
  rw [h1, h2]
  by_cases hc1 : c ∈ E₁
  · have hnot2 : ¬ ∃ e ∈ E₂, c ∈ e := by
      rintro ⟨e, he, hce⟩; exact haug.2.2.1 e he c hce hc1
    simp [hc1, hnot2]
  · simp [hc1]

private lemma PG_coeff_offdiag {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (E₂ : Finset (Sym2 (Fin m × Fin n))) (haug : isAugGraph E₁ E₂)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂) (PG E₁ E₂) =
      (if s((i₁, j₁), (i₂, j₂)) ∈ E₂ then 2 else 0) +
      (if i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ s((i₁, j₂), (i₂, j₁)) ∈ E₂ then 2 else 0) := by
  unfold PG
  rw [map_add, map_sum, map_sum]
  have hdiag : ∀ d : Fin m × Fin n, ¬ (mon4 d.1 d.1 d.2 d.2 = mon4 i₁ i₂ j₁ j₂) := by
    intro d; rw [mon4_eq_iff]
    rintro ⟨⟨h1a, h1b⟩ | ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩
    · exact hne (Prod.ext (h1a.symm.trans h1b) (h2a.symm.trans h2b))
    · exact hne (Prod.ext (h1a.symm.trans h1b) (h2b.symm.trans h2a))
    · exact hne (Prod.ext (h1b.symm.trans h1a) (h2a.symm.trans h2b))
    · exact hne (Prod.ext (h1b.symm.trans h1a) (h2b.symm.trans h2a))
  have h1 : (∑ d ∈ E₁, MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂) (cellMon d ^ 2)) = 0 := by
    apply Finset.sum_eq_zero; intro d _
    rw [sq, cellMon_mul_cellMon, coeffHom_monomial, if_neg (hdiag d)]
  rw [h1, zero_add]
  have hterm : ∀ e ∈ E₂,
      MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂) (twoEdgeSq e) =
        if e = s((i₁, j₁), (i₂, j₂)) ∨ (i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ e = s((i₁, j₂), (i₂, j₁))) then 2 else 0 := by
    intro e he
    have hnd := haug.2.1 e he
    induction e using Sym2.ind with
    | _ c₁ c₂ =>
      have hcne : c₁ ≠ c₂ := sym2_ne_of_not_isDiag hnd
      have hexp : twoEdgeSq s(c₁, c₂) =
          MvPolynomial.monomial (mon4 c₁.1 c₁.1 c₁.2 c₁.2) 1 +
          MvPolynomial.monomial (mon4 c₂.1 c₂.1 c₂.2 c₂.2) 1 +
          MvPolynomial.monomial (mon4 c₁.1 c₂.1 c₁.2 c₂.2) 2 := by
        change (cellMon c₁ + cellMon c₂) ^ 2 = _
        have hsq : (cellMon c₁ + cellMon c₂) ^ 2 =
            cellMon c₁ * cellMon c₁ + cellMon c₂ * cellMon c₂ + 2 * (cellMon c₁ * cellMon c₂) := by ring
        rw [hsq, cellMon_mul_cellMon, cellMon_mul_cellMon, cellMon_mul_cellMon,
          show (2 : MvPolynomial (Fin m ⊕ Fin n) ℝ) = MvPolynomial.C 2 by rw [map_ofNat],
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hexp, map_add, map_add, coeffHom_monomial, coeffHom_monomial,
        coeffHom_monomial]
      rw [if_neg (hdiag c₁), if_neg (hdiag c₂), zero_add, zero_add]
      congr 1
      rw [propext_iff, mon4_eq_iff]
      constructor
      · rintro ⟨ha | ha, hb | hb⟩
        · left; rw [Sym2.eq_iff]; left; exact ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩
        · by_cases hi : i₁ = i₂
          · left; rw [Sym2.eq_iff]; right; exact ⟨Prod.ext (ha.1.trans hi) hb.1, Prod.ext (ha.2.trans hi.symm) hb.2⟩
          · by_cases hj : j₁ = j₂
            · left; rw [Sym2.eq_iff]; left; exact ⟨Prod.ext ha.1 (hb.1.trans hj.symm), Prod.ext ha.2 (hb.2.trans hj)⟩
            · right; refine ⟨hi, hj, ?_⟩; rw [Sym2.eq_iff]; left; exact ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩
        · by_cases hi : i₁ = i₂
          · left; rw [Sym2.eq_iff]; left; exact ⟨Prod.ext (ha.1.trans hi.symm) hb.1, Prod.ext (ha.2.trans hi) hb.2⟩
          · by_cases hj : j₁ = j₂
            · left; rw [Sym2.eq_iff]; right; exact ⟨Prod.ext ha.1 (hb.1.trans hj), Prod.ext ha.2 (hb.2.trans hj.symm)⟩
            · right; refine ⟨hi, hj, ?_⟩; rw [Sym2.eq_iff]; right; exact ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩
        · left; rw [Sym2.eq_iff]; right; exact ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩
      · rintro (heq | ⟨_, _, heq⟩)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [Finset.sum_congr rfl hterm]
  have hdisj : ∀ e : Sym2 (Fin m × Fin n),
      (if e = s((i₁, j₁), (i₂, j₂)) ∨ (i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ e = s((i₁, j₂), (i₂, j₁))) then (2 : ℝ) else 0) =
      (if e = s((i₁, j₁), (i₂, j₂)) then 2 else 0) +
      (if i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ e = s((i₁, j₂), (i₂, j₁)) then 2 else 0) := by
    intro e
    by_cases hA : e = s((i₁, j₁), (i₂, j₂))
    · have hnotB : ¬ (i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ e = s((i₁, j₂), (i₂, j₁))) := by
        rintro ⟨hi, hj, hB⟩
        have hEq := hA.symm.trans hB
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hL, _⟩ | ⟨hL, _⟩
        · exact hj (congrArg Prod.snd hL)
        · exact hi (congrArg Prod.fst hL)
      rw [if_pos (Or.inl hA), if_pos hA, if_neg hnotB, add_zero]
    · simp [hA]
  rw [Finset.sum_congr rfl (fun e _ => hdisj e), Finset.sum_add_distrib]
  congr 1
  · simp [Finset.sum_ite_eq]
  · by_cases hij : i₁ ≠ i₂ ∧ j₁ ≠ j₂
    · simp [hij.1, hij.2, Finset.sum_ite_eq]
    · rcases not_and_or.mp hij with hnot | hnot
      · simp [hnot]
      · simp [hnot]

private lemma sosRank_PG_eq {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n)))
    (haug : isAugGraph E₁ E₂) (hnoC4 : ¬ hasGenC4 E₁ E₂) :
    sosRank (PG E₁ E₂) = E₁.card + E₂.card := by
  apply le_antisymm
  · exact Nat.sInf_le (PG_isSOS E₁ E₂)
  · apply le_csInf ⟨E₁.card + E₂.card, PG_isSOS E₁ E₂⟩
    rintro r ⟨a, hP⟩
    let occ : Fin m × Fin n → Prop := fun c => c ∈ E₁ ∨ ∃ e ∈ E₂, c ∈ e
    let v : Fin m × Fin n → (Fin r → ℝ) := fun c p => a p c.1 c.2
    let dot : (Fin r → ℝ) → (Fin r → ℝ) → ℝ := fun u w => ∑ p : Fin r, u p * w p
    -- 1. Norms of v c
    have hnorm : ∀ c : Fin m × Fin n, dot (v c) (v c) = if occ c then 1 else 0 := by
      intro c
      have h1 := congrArg (MvPolynomial.coeffAddMonoidHom (mon4 c.1 c.1 c.2 c.2)) hP
      rw [PG_coeff_diag E₁ E₂ haug c, sum_bilin_sq_coeff_diag] at h1
      simpa [dot, v, sq, occ] using h1.symm
    have hzero_unocc : ∀ c : Fin m × Fin n, ¬ occ c → v c = 0 := by
      intro c hnot
      have h0 : ∑ p : Fin r, (v c p) ^ 2 = 0 := by
        simpa [dot, sq, hnot] using hnorm c
      funext p
      have hsq : (v c p) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (v c q))).mp h0 p (Finset.mem_univ p)
      exact sq_eq_zero_iff.mp hsq
    -- 2. Same-row and same-column inner products
    have hdot_row : ∀ (i : Fin m) {j₁ j₂ : Fin n}, j₁ ≠ j₂ →
        dot (v (i, j₁)) (v (i, j₂)) = if s((i, j₁), (i, j₂)) ∈ E₂ then 1 else 0 := by
      intro i j₁ j₂ hj
      have h1 := congrArg (MvPolynomial.coeffAddMonoidHom (mon4 i i j₁ j₂)) hP
      rw [PG_coeff_offdiag E₁ E₂ haug i i j₁ j₂ (by simp [hj]),
        sum_bilin_sq_coeff_same_row a i hj] at h1
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h1
      split_ifs at h1 ⊢ <;> linarith
    have hdot_col : ∀ {i₁ i₂ : Fin m} (j : Fin n), i₁ ≠ i₂ →
        dot (v (i₁, j)) (v (i₂, j)) = if s((i₁, j), (i₂, j)) ∈ E₂ then 1 else 0 := by
      intro i₁ i₂ j hi
      have h1 := congrArg (MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j j)) hP
      rw [PG_coeff_offdiag E₁ E₂ haug i₁ i₂ j j (by simp [hi]),
        sum_bilin_sq_coeff_same_col a hi j] at h1
      simp only [ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, add_zero] at h1
      split_ifs at h1 ⊢ <;> linarith
    -- 3. Rectangle inner product relation
    have hdot_rect : ∀ {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}, i₁ ≠ i₂ → j₁ ≠ j₂ →
        dot (v (i₁, j₁)) (v (i₂, j₂)) + dot (v (i₁, j₂)) (v (i₂, j₁)) =
          (if s((i₁, j₁), (i₂, j₂)) ∈ E₂ then 1 else 0) +
          (if s((i₁, j₂), (i₂, j₁)) ∈ E₂ then 1 else 0) := by
      intro i₁ i₂ j₁ j₂ hi hj
      have h1 := congrArg (MvPolynomial.coeffAddMonoidHom (mon4 i₁ i₂ j₁ j₂)) hP
      rw [PG_coeff_offdiag E₁ E₂ haug i₁ i₂ j₁ j₂ (by simp [hi]),
        sum_bilin_sq_coeff_rect a hi hj] at h1
      simp only [hi, hj, ne_eq, not_false_eq_true, true_and] at h1
      split_ifs at h1 ⊢ <;> linarith
    -- 4. Equal vectors on every 2-edge in E₂
    have hedge_eq : ∀ {c₁ c₂ : Fin m × Fin n}, s(c₁, c₂) ∈ E₂ → v c₁ = v c₂ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ he
      have hc1 : occ (i₁, j₁) := Or.inr ⟨s((i₁, j₁), (i₂, j₂)), he, by simp⟩
      have hc2 : occ (i₂, j₂) := Or.inr ⟨s((i₁, j₁), (i₂, j₂)), he, by simp⟩
      have hne : (i₁, j₁) ≠ (i₂, j₂) := sym2_ne_of_not_isDiag (haug.2.1 _ he)
      have hdot1 : dot (v (i₁, j₁)) (v (i₂, j₂)) = 1 := by
        by_cases hi : i₁ = i₂
        · subst hi
          have hj : j₁ ≠ j₂ := fun hj => hne (Prod.ext rfl hj)
          have h := hdot_row i₁ hj
          simpa [he] using h
        · by_cases hj : j₁ = j₂
          · subst hj
            have h := hdot_col j₁ hi
            simpa [he] using h
          · -- Condition 2 of ¬ hasGenC4: at least one of (i₁, j₂) or (i₂, j₁) is unoccupied!
            have hnot_both : ¬ (occ (i₁, j₂) ∧ occ (i₂, j₁)) := by
              intro ⟨ho1, ho2⟩
              exact hnoC4 (Or.inr (Or.inl ⟨i₁, i₂, j₁, j₂, hi, hj, he, ho1, ho2⟩))
            have hcross0 : dot (v (i₁, j₂)) (v (i₂, j₁)) = 0 := by
              by_cases ho1 : occ (i₁, j₂)
              · have ho2 : ¬ occ (i₂, j₁) := fun h => hnot_both ⟨ho1, h⟩
                simp [dot, hzero_unocc _ ho2]
              · simp [dot, hzero_unocc _ ho1]
            have hnotE2 : s((i₁, j₂), (i₂, j₁)) ∉ E₂ := by
              intro hmem
              exact hnot_both ⟨Or.inr ⟨_, hmem, by simp⟩, Or.inr ⟨_, hmem, by simp⟩⟩
            have hr := hdot_rect hi hj
            simp only [he, hnotE2, ↓reduceIte, hcross0, add_zero] at hr
            exact hr
      have hsq0 : ∑ p : Fin r, (v (i₁, j₁) p - v (i₂, j₂) p) ^ 2 = 0 := by
        have h1 : dot (v (i₁, j₁)) (v (i₁, j₁)) = 1 := by simp [hnorm, hc1]
        have h2 : dot (v (i₂, j₂)) (v (i₂, j₂)) = 1 := by simp [hnorm, hc2]
        have hexp : ∑ p : Fin r, (v (i₁, j₁) p - v (i₂, j₂) p) ^ 2 =
            dot (v (i₁, j₁)) (v (i₁, j₁)) - 2 * dot (v (i₁, j₁)) (v (i₂, j₂)) + dot (v (i₂, j₂)) (v (i₂, j₂)) := by
          simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro p _; ring
        linarith
      funext p
      have hsub := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (v (i₁, j₁) q - v (i₂, j₂) q))).mp
          hsq0 p (Finset.mem_univ p))
      linarith
    -- 5. Orthogonality of distinct non-paired occupied cells!
    have horth : ∀ {c₁ c₂ : Fin m × Fin n}, occ c₁ → occ c₂ → c₁ ≠ c₂ → s(c₁, c₂) ∉ E₂ →
        dot (v c₁) (v c₂) = 0 := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ho1 ho2 hne hnotE2
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun hj => hne (Prod.ext rfl hj)
        have h := hdot_row i₁ hj
        simpa [hnotE2] using h
      · by_cases hj : j₁ = j₂
        · subst hj
          have h := hdot_col j₁ hi
          simpa [hnotE2] using h
        · by_contra hdot_ne
          -- From rectangle equation, (i₁, j₂) and (i₂, j₁) must BOTH be occupied!
          have hnot_diagE2 : s((i₁, j₂), (i₂, j₁)) ∉ E₂ := by
            intro hmem
            exact hnoC4 (Or.inr (Or.inl ⟨i₁, i₂, j₂, j₁, hi, Ne.symm hj, hmem, ho1, ho2⟩))
          have hrect := hdot_rect hi hj
          simp only [hnotE2, hnot_diagE2, ↓reduceIte, add_zero] at hrect
          have hcross_ne : dot (v (i₁, j₂)) (v (i₂, j₁)) ≠ 0 := by
            intro h0; exact hdot_ne (by linarith)
          have ho3 : occ (i₁, j₂) := by
            by_contra hnot; exact hcross_ne (by simp [dot, hzero_unocc _ hnot])
          have ho4 : occ (i₂, j₁) := by
            by_contra hnot; exact hcross_ne (by simp [dot, hzero_unocc _ hnot])
          -- Helper: if ANY one of the 4 cells (i,j), (k,l), (i,l), (k,j) belongs to a 2-edge
          -- and its opposite corner (k,l) has nonzero dot product with it, derive Condition 3!
          have hkill : ∀ (i k : Fin m) (j l : Fin n),
              i ≠ k → j ≠ l →
              occ (k, l) → occ (k, j) → occ (i, l) →
              dot (v (i, j)) (v (k, l)) ≠ 0 →
              s((i, j), (k, l)) ∉ E₂ →
              (∃ e ∈ E₂, (i, j) ∈ e) → False := by
            intro i k j l hik hjl hokl hokj hoil hdne hnot_ik ⟨e, he, hij_e⟩
            induction e using Sym2.ind with
            | _ u w =>
              have hcases : (i, j) = u ∨ (i, j) = w := Sym2.mem_iff.mp hij_e
              have hex_other : ∃ pq : Fin m × Fin n, s((i, j), pq) ∈ E₂ := by
                rcases hcases with rfl | rfl
                · exact ⟨w, he⟩
                · exact ⟨u, by simpa [Sym2.eq_swap] using he⟩
              obtain ⟨⟨p, q⟩, he_pq⟩ := hex_other
              have hij_ne_pq : (i, j) ≠ (p, q) := sym2_ne_of_not_isDiag (haug.2.1 _ he_pq)
              have hvpq : v (p, q) = v (i, j) := (hedge_eq he_pq).symm
              have hdpq : dot (v (p, q)) (v (k, l)) ≠ 0 := by rwa [hvpq]
              have hpq_ne_kl : (p, q) ≠ (k, l) := by
                intro hEq; rw [hEq] at he_pq; exact hnot_ik he_pq
              have hpq_notE2 : s((p, q), (k, l)) ∉ E₂ := by
                intro hmem
                have hsame : s((p, q), (k, l)) = s((i, j), (p, q)) := by
                  by_contra hdiff
                  exact haug.2.2.2 _ hmem _ he_pq hdiff (p, q) (by simp) (by simp)
                rw [Sym2.eq_iff] at hsame
                rcases hsame with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hij_ne_pq h1.symm
                · exact hik (congrArg Prod.fst h2).symm
              have hpk : p ≠ k := by
                intro rfl
                have hql : q ≠ l := fun h => hpq_ne_kl (Prod.ext rfl h)
                have h := hdot_row p hql
                simp [hpq_notE2] at h
                exact hdpq h
              have hql : q ≠ l := by
                intro rfl
                have h := hdot_col q hpk
                simp [hpq_notE2] at h
                exact hdpq h
              have hnot_diag2 : s((p, l), (k, q)) ∉ E₂ := by
                intro hmem
                have hopq : occ (p, q) := Or.inr ⟨_, he_pq, by simp⟩
                exact hnoC4 (Or.inr (Or.inl ⟨p, k, l, q, hpk, hql.symm, hmem, hopq, hokl⟩))
              have hr2 := hdot_rect hpk hql
              simp only [hpq_notE2, hnot_diag2, ↓reduceIte, add_zero] at hr2
              have hc2_ne : dot (v (p, l)) (v (k, q)) ≠ 0 := fun h0 => hdpq (by linarith)
              have hopl : occ (p, l) := by
                by_contra hnot; exact hc2_ne (by simp [dot, hzero_unocc _ hnot])
              have hokq : occ (k, q) := by
                by_contra hnot; exact hc2_ne (by simp [dot, hzero_unocc _ hnot])
              -- Contradicts Condition 3 of ¬ hasGenC4!
              refine hnoC4 (Or.inr (Or.inr ⟨i, p, k, j, q, l, he_pq,
                hik.symm, hpk.symm, hjl.symm, hql.symm,
                hokl, hokj, hokq, hoil, hopl, ?_⟩))
              rintro ⟨hip, hjq⟩
              simp [hik.symm, hpk.symm, hjl.symm, hql.symm, hip, hjq]
          -- Not all 4 corners can be in E₁ (by ¬ hasC4 E₁)
          by_cases h1E : (i₁, j₁) ∈ E₁
          · by_cases h2E : (i₂, j₂) ∈ E₁
            · by_cases h3E : (i₁, j₂) ∈ E₁
              · by_cases h4E : (i₂, j₁) ∈ E₁
                · exact haug.1 ⟨i₁, i₂, j₁, j₂, hi, hj, h1E, h3E, h4E, h2E⟩
                · exact hkill i₂ i₁ j₁ j₂ (Ne.symm hi) hj ho3 ho1 ho2
                    (by rw [show dot (v (i₂, j₁)) (v (i₁, j₂)) =
                      dot (v (i₁, j₂)) (v (i₂, j₁)) by
                        simp only [dot]; apply Finset.sum_congr rfl; intro p _; ring]
                        exact hcross_ne)
                    (by simpa [Sym2.eq_swap] using hnot_diagE2)
                    (ho4.resolve_left h4E)
              · exact hkill i₁ i₂ j₂ j₁ hi (Ne.symm hj) ho4 ho2 ho1 hcross_ne hnot_diagE2
                  (ho3.resolve_left h3E)
            · exact hkill i₂ i₁ j₂ j₁ (Ne.symm hi) (Ne.symm hj) ho1 ho3 ho4
                (by rw [show dot (v (i₂, j₂)) (v (i₁, j₁)) =
                  dot (v (i₁, j₁)) (v (i₂, j₂)) by
                    simp only [dot]; apply Finset.sum_congr rfl; intro p _; ring]
                    exact hdot_ne)
                (by simpa [Sym2.eq_swap] using hnotE2)
                (ho2.resolve_left h2E)
          · exact hkill i₁ i₂ j₁ j₂ hi hj ho2 ho4 ho3 hdot_ne hnotE2 (ho1.resolve_left h1E)
    -- 6. Build E₁.card + E₂.card orthonormal vectors in (Fin r → ℝ) ⇒ E₁.card + E₂.card ≤ r!
    let rep : {x // x ∈ E₁} ⊕ {e // e ∈ E₂} → Fin m × Fin n := fun z =>
      match z with
      | Sum.inl c => c.1
      | Sum.inr e => (sym2_exists_mem e.1).choose
    have hrep_occ : ∀ z, occ (rep z) := by
      rintro (⟨c, hc⟩ | ⟨e, he⟩)
      · exact Or.inl hc
      · exact Or.inr ⟨e, he, (sym2_exists_mem e).choose_spec⟩
    have hrep_orth : ∀ z₁ z₂, dot (v (rep z₁)) (v (rep z₂)) = if z₁ = z₂ then 1 else 0 := by
      intro z₁ z₂
      by_cases heq : z₁ = z₂
      · subst heq; simp [hnorm, hrep_occ]
      · simp only [heq, ↓reduceIte]
        have hne_c : rep z₁ ≠ rep z₂ := by
          rcases z₁ with ⟨c₁, hc₁⟩ | ⟨e₁, he₁⟩ <;> rcases z₂ with ⟨c₂, hc₂⟩ | ⟨e₂, he₂⟩
          · intro h; exact heq (congrArg Sum.inl (Subtype.ext h))
          · intro h
            dsimp only [rep] at h
            have hmem : c₁ ∈ e₂ := h ▸ (sym2_exists_mem e₂).choose_spec
            exact haug.2.2.1 e₂ he₂ c₁ hmem hc₁
          · intro h
            dsimp only [rep] at h
            have hmem : c₂ ∈ e₁ := h.symm ▸ (sym2_exists_mem e₁).choose_spec
            exact haug.2.2.1 e₁ he₁ c₂ hmem hc₂
          · intro h
            dsimp only [rep] at h
            have he_ne : e₁ ≠ e₂ := fun h' => heq (congrArg Sum.inr (Subtype.ext h'))
            have h1 := (sym2_exists_mem e₁).choose_spec
            have h2 := (sym2_exists_mem e₂).choose_spec
            exact haug.2.2.2 e₁ he₁ e₂ he₂ he_ne _ h1 (h ▸ h2)
        have hnotE2 : s(rep z₁, rep z₂) ∉ E₂ := by
          intro hmem
          rcases z₁ with ⟨c₁, hc₁⟩ | ⟨e₁, he₁⟩
          · exact haug.2.2.1 _ hmem c₁ (by simp [rep]) hc₁
          · rcases z₂ with ⟨c₂, hc₂⟩ | ⟨e₂, he₂⟩
            · exact haug.2.2.1 _ hmem c₂ (by simp [rep]) hc₂
            · have he_ne : e₁ ≠ e₂ := fun h' => heq (congrArg Sum.inr (Subtype.ext h'))
              have h1 := (sym2_exists_mem e₁).choose_spec
              have h2 := (sym2_exists_mem e₂).choose_spec
              have hsame1 : s(rep (Sum.inr ⟨e₁, he₁⟩), rep (Sum.inr ⟨e₂, he₂⟩)) = e₁ := by
                by_contra hdiff
                exact haug.2.2.2 _ hmem e₁ he₁ hdiff _ (by simp [rep]) h1
              have hsame2 : s(rep (Sum.inr ⟨e₁, he₁⟩), rep (Sum.inr ⟨e₂, he₂⟩)) = e₂ := by
                by_contra hdiff
                exact haug.2.2.2 _ hmem e₂ he₂ hdiff _ (by simp [rep]) h2
              exact he_ne (hsame1.symm.trans hsame2)
        exact horth (hrep_occ z₁) (hrep_occ z₂) hne_c hnotE2
    have hli : LinearIndependent ℝ (fun z : {x // x ∈ E₁} ⊕ {e // e ∈ E₂} => v (rep z)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg z₀
      have hdot0 : dot (∑ z, g z • v (rep z)) (v (rep z₀)) = 0 := by
        rw [hg]; simp [dot]
      have hdot_expand : dot (∑ z, g z • v (rep z)) (v (rep z₀)) = g z₀ := by
        calc dot (∑ z, g z • v (rep z)) (v (rep z₀))
            = ∑ p : Fin r, (∑ z, g z * v (rep z) p) * v (rep z₀) p := by
                simp [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ = ∑ z, g z * dot (v (rep z)) (v (rep z₀)) := by
                simp_rw [Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro z _
                rw [← Finset.mul_sum]
          _ = ∑ z, g z * (if z = z₀ then 1 else 0) := by
                apply Finset.sum_congr rfl; intro z _; rw [hrep_orth]
          _ = g z₀ := by simp
      linarith
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_coe, Module.finrank_fin_fun] at hcard
    exact hcard

-- ============================================================
-- Part 4: Proof of Audit.A3777.claim_2
-- ============================================================

private lemma exists_extremal_C4_free (m n : ℕ) :
    ∃ E₁ : Finset (Fin m × Fin n), ¬ hasC4 E₁ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 := by
  by_cases h0 : SimpleGraph.zarankiewicz m n 2 2 = 0
  · refine ⟨∅, ?_, by simp [h0]⟩
    rintro ⟨_, _, _, _, _, _, h, _, _, _⟩; simp at h
  · have hlt : ¬ (SimpleGraph.zarankiewicz m n 2 2 ≤ SimpleGraph.zarankiewicz m n 2 2 - 1) := by omega
    rw [thm3_1_aux1] at hlt
    push Not at hlt
    obtain ⟨E₁, hnoC4, hgt⟩ := hlt
    have hle := zar_ge E₁ hnoC4
    exact ⟨E₁, hnoC4, by omega⟩

theorem solution : Audit.A3777.claim_2 := by
  intro m n _ _
  have hS_A_bdd : BddAbove { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
      isAugGraph E₁ E₂ ∧ ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    refine ⟨Fintype.card (Fin m × Fin n) + Fintype.card (Sym2 (Fin m × Fin n)), ?_⟩
    rintro k ⟨E₁, E₂, _, _, rfl⟩
    exact Nat.add_le_add (Finset.card_le_univ E₁) (Finset.card_le_univ E₂)
  obtain ⟨E₁₀, hnoC4₀, hcard₀⟩ := exists_extremal_C4_free m n
  have haug₀ : isAugGraph E₁₀ ∅ := ⟨hnoC4₀, by simp, by simp, by simp⟩
  have hgen₀ : ¬ hasGenC4 E₁₀ ∅ := by
    rintro (hc4 | ⟨_, _, _, _, _, _, h, _, _⟩ | ⟨_, _, _, _, _, _, h, _⟩)
    · exact hnoC4₀ hc4
    · simp at h
    · simp at h
  have hzar_le_zL : SimpleGraph.zarankiewicz m n 2 2 ≤ zL m n := by
    have h := zL_ge E₁₀ ∅ haug₀ hcard₀ hgen₀
    simpa [hcard₀] using h
  have hzL_le_zA : zL m n ≤ zA m n := by
    unfold zL zA
    apply csSup_le_csSup hS_A_bdd
    · exact ⟨E₁₀.card, E₁₀, ∅, haug₀, hcard₀, hgen₀, by simp⟩
    · rintro k ⟨E₁, E₂, haug, _, hgen, hk⟩
      exact ⟨E₁, E₂, haug, hgen, hk⟩
  have hzA_le_BSR : zA m n ≤ BSR m n := by
    unfold zA BSR
    apply csSup_le
    · exact ⟨E₁₀.card, E₁₀, ∅, haug₀, hgen₀, by simp⟩
    · rintro k ⟨E₁, E₂, haug, hgen, rfl⟩
      exact le_csSup (bsr_bddAbove m n)
        ⟨PG E₁ E₂, ⟨E₁.card + E₂.card, PG_isSOS E₁ E₂⟩, sosRank_PG_eq E₁ E₂ haug hgen⟩
  exact ⟨hzA_le_BSR, hzL_le_zA, hzar_le_zL⟩

end Sub.S6550
